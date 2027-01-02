/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
import TauCeti.Algebra.TemperleyLieb.Category.Augmentation
import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Restrict
import TauCeti.Algebra.TemperleyLieb.Category.CornerDrag
import TauCeti.Algebra.TemperleyLieb.Category.EpiMono
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.ClebschGordan
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Coefficients
import TauCeti.Algebra.TemperleyLieb.Category.Rigid
import TauCeti.CategoryTheory.Monoidal.Epi
import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant

/-!
# Branching of the Temperley–Lieb cell forms

A half-diagram on `n + 1` points with `k + 1` defects either ends in a defect, and is then a
half-diagram on `n` points with `k` defects next to a straight strand, or its last point is joined
to an earlier one, and it is then a half-diagram on `n` points with `k + 2` defects whose last
defect is joined to the new point. We compute the determinant of the matrix `G_(n+1,k+1)` of the
cell form by this branching.

Suppose that `[1], …, [k + 2]` are units, and replace every half-diagram of the second kind by the
morphism in which the Jones–Wenzl projection `f_(k+2)` is inserted before the last cap. The change
of basis is unitriangular, because the other terms of `f_(k+2)` go through fewer than `k + 2`
points. The new vectors are orthogonal to the half-diagrams of the first kind, and their Gram matrix
is `([k + 3] / [k + 2]) G_(n,k+2)`, by the partial trace of `f_(k+2)`. So

`det G_(n+1,k+1) = det G_(n,k) * ([k + 3] / [k + 2]) ^ halfCount n (k + 2) * det G_(n,k+2)`.

Without defects only the second kind occurs, and `det G_(n+1,0) = δ ^ halfCount n 1 * det G_(n,1)`.

## Main definitions

* `TauCeti.TLCat.halfGram δ n k`: the matrix of the cell form in the basis of half-diagrams, for all
  natural numbers `n` and `k`. For `k ≤ n` it is the Gram matrix of the cellular basis
  (`TauCeti.TLAlg.gramMatrix_cellularBasis_eq_halfGram`), and for `n < k` it is empty.

## Main results

* `TauCeti.TLCat.det_halfGram_succ_zero`: the recursion for half-diagrams without defects.
* `TauCeti.TLCat.det_halfGram_succ_succ_of_forall_isUnit`: the recursion for half-diagrams with
  defects, when `[1], …, [k + 2]` are units. Only `[k + 2]` has to be a unit, see
  `TauCeti.TLCat.det_halfGram_succ_succ` in
  `TauCeti.Algebra.TemperleyLieb.Category.Cellular.ProductFormula`.

## References

* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, §4.
* B. W. Westbury, *The representation theory of the Temperley–Lieb algebras*, Math. Z. 219 (1995),
  539–565.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

/-! ### Half-diagrams on one more point -/

namespace HalfDiagram

variable {n k : ℕ}

/-- The matchings of `n + k` points with `k` through strands, by their bottom halves: the top half
is the identity. -/
private def throughIdEquiv (n k : ℕ) :
    {x : PlanarMatching (n + k) // (TLDiagram.mk x 0).through = k} ≃ HalfDiagram n k :=
  (PlanarMatching.throughEquivHalfDiagrams n k k).trans (Equiv.prodUnique _ _)

private theorem throughIdEquiv_symm_apply_val (t : HalfDiagram n k) :
    ((throughIdEquiv n k).symm t).val = t.glue (HalfDiagram.id k) :=
  (PlanarMatching.throughEquivHalfDiagrams_symm_apply_val _).trans
    (congrArg t.glue (Subsingleton.elim _ _))

private theorem throughIdEquiv_glue_id
    (x : {x : PlanarMatching (n + k) // (TLDiagram.mk x 0).through = k}) :
    (throughIdEquiv n k x).glue (HalfDiagram.id k) = x.val := by
  rw [← throughIdEquiv_symm_apply_val, Equiv.symm_apply_apply]

-- A basis diagram over `ℤ` is an epimorphism exactly when all its top points lie on through
-- strands. So dragging the last of them to the bottom leaves as many through strands as top points.
private theorem through_dragRight_symm (t : HalfDiagram n (k + 1)) :
    (TLDiagram.mk ((TLDiagram.dragRight n k).symm
      ⟨t.glue (HalfDiagram.id (k + 1)), 0⟩).matching 0).through = k := by
  have : Epi (TLCat.diagBasis (.of n : TLCat ℤ 1) (.of (k + 1))
      (t.glue (HalfDiagram.id (k + 1)))) :=
    TLCat.epi_diagBasis_of_through_eq (t.through_glue _)
  refine (TLCat.epi_diagBasis_iff (R := ℤ) (δ := 1) (X := .of (n + 1)) (Y := .of k)).1 ?_
  have h := TLCat.dragRight_symm_diagBasis (R := ℤ) (δ := 1) n k (t.glue (HalfDiagram.id (k + 1)))
  rw [TLCat.dragRight_symm_apply] at h
  rw [TLDiagram.matching_dragRight_symm]
  exact h ▸ inferInstance

/-- A half-diagram with a new last defect is the old one with a straight strand on the right. -/
private theorem lastDefectEquiv_symm_glue_id (t : HalfDiagram n k) :
    ((lastDefectEquiv n k).symm t).val.glue (HalfDiagram.id (k + 1)) =
      (TLDiagram.tensor ⟨t.glue (HalfDiagram.id k), 0⟩ (TLDiagram.id 1)).matching := by
  rw [← TLDiagram.mk_glue_lastDefectEquiv_symm]
  exact congrArg _ (Subsingleton.elim _ _)

/-- A half-diagram whose last defect is joined to a new last point is the old one with its last top
point dragged to the bottom. In the proof, the partners in `t` and in the new half-diagram `D` are
those in `G`, cut after `n` and after `n + 1` points. -/
private theorem lastArcEquiv_symm_glue_id (t : HalfDiagram n (k + 1)) :
    ((lastArcEquiv n k).symm t).val.glue (HalfDiagram.id k) =
      ((TLDiagram.dragRight n k).symm ⟨t.glue (HalfDiagram.id (k + 1)), 0⟩).matching := by
  let G : PlanarMatching (n + (k + 1)) := t.glue (HalfDiagram.id (k + 1))
  let D : HalfDiagram (n + 1) k := throughIdEquiv (n + 1) k ⟨_, through_dragRight_symm t⟩
  have hG : D.glue (HalfDiagram.id k) = PlanarMatching.cast (Nat.add_right_comm n 1 k).symm G :=
    (throughIdEquiv_glue_id _).trans (TLDiagram.matching_dragRight_symm _)
  have ht (i : Fin n) : (t.val i : ℕ) = if (G.val.val (i.castAdd (k + 1)) : ℕ) < n then
      (G.val.val (i.castAdd (k + 1)) : ℕ) else i := by
    rw [← t.bottomHalf_glue_val (HalfDiagram.id (k + 1)) (c := 0), TLDiagram.bottomHalf_apply,
      apply_dite Fin.val, dite_eq_ite]
  have hD (i : Fin (n + 1)) : (D.val i : ℕ) = if (G.val.val ⟨i, by omega⟩ : ℕ) < n + 1 then
      (G.val.val ⟨i, by omega⟩ : ℕ) else i := by
    have h := congrArg Fin.val (TLDiagram.bottomHalf_apply ⟨D.glue (HalfDiagram.id k), 0⟩ i)
    rw [bottomHalf_glue_val, apply_dite Fin.val, dite_eq_ite, hG] at h
    dsimp only at h
    have e : ((PlanarMatching.cast (Nat.add_right_comm n 1 k).symm G).val.val (i.castAdd k) : ℕ) =
        G.val.val ⟨i, by omega⟩ := PlanarMatching.coe_cast_val_apply_mk _ _ _ _
    rw [e] at h
    exact h.trans (congrArg (fun m : ℕ ↦ if (G.val.val ⟨i, by omega⟩ : ℕ) < n + 1 then m else i) e)
  have hn : (G.val.val ⟨n, by omega⟩ : ℕ) < n := by
    have h := glue_apply_top t (HalfDiagram.id (k + 1)) (Fin.last k)
    rw [dite_eq_left (HalfDiagram.id_apply _ _)] at h
    have e : (⟨n, by omega⟩ : Fin (n + (k + 1))) =
        ⟨n + (k + 1) - 1 - Fin.last k, by omega⟩ := Fin.ext (by simp)
    rw [e, h, Fin.val_castAdd]
    exact Fin.isLt _
  have h : D.val (Fin.last n) ≠ Fin.last n := fun h ↦ by
    have h₁ := hD (Fin.last n)
    rw [h] at h₁
    simp only [Fin.val_last] at h₁
    split_ifs at h₁ <;> omega
  have hDt : lastArcEquiv n k ⟨D, h⟩ = t := by
    ext i
    have h₁ := hD i.castSucc
    have h₂ := ht i
    have h₃ : (G.val.val ⟨i.castSucc, by omega⟩ : ℕ) = G.val.val (i.castAdd (k + 1)) := rfl
    rw [h₃, Fin.val_castSucc] at h₁
    by_cases hi : D.val i.castSucc = Fin.last n
    · have hi' : (D.val (Fin.last n)).castPred h = i := Fin.castSucc_injective _ <| by
        rw [Fin.castSucc_castPred, ← hi, (Equiv.Perm.isHalfDiagram_iff.1 D.property.1).1]
      have h₄ := lastArcEquiv_apply_castPred ⟨D, h⟩
      rw [hi'] at h₄
      rw [h₄, h₂]
      rw [hi, Fin.val_last] at h₁
      split_ifs at h₁ ⊢ <;> omega
    · have h₄ := congrArg Fin.val (lastArcEquiv_apply_castSucc ⟨D, h⟩ hi)
      rw [Fin.val_castSucc] at h₄
      have h₅ : (D.val i.castSucc : ℕ) ≠ n := fun h ↦ hi (Fin.ext h)
      rw [h₄, h₂]
      split_ifs at h₁ ⊢ <;> omega
  rw [(Equiv.symm_apply_eq _).2 hDt.symm]
  exact throughIdEquiv_glue_id _

/-- Half-diagrams without defects on `n + 1` points, by the partner of the last point. -/
private def branchZero (n : ℕ) : HalfDiagram n 1 ≃ HalfDiagram (n + 1) 0 :=
  (lastArcEquiv n 0).symm.trans <| Equiv.subtypeUnivEquiv fun D ↦
    Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp D.property.2) (Finset.mem_univ _)

private theorem branchZero_apply (t : HalfDiagram n 1) :
    branchZero n t = ((lastArcEquiv n 0).symm t).val :=
  (rfl)

/-- Half-diagrams with `k + 1` defects on `n + 1` points, by the last point. -/
private def branchSucc (n k : ℕ) :
    HalfDiagram n k ⊕ HalfDiagram n (k + 2) ≃ HalfDiagram (n + 1) (k + 1) :=
  ((lastDefectEquiv n k).symm.sumCongr (lastArcEquiv n (k + 1)).symm).trans (Equiv.sumCompl _)

private theorem branchSucc_inl (t : HalfDiagram n k) :
    branchSucc n k (.inl t) = ((lastDefectEquiv n k).symm t).val :=
  (rfl)

private theorem branchSucc_inr (t : HalfDiagram n (k + 2)) :
    branchSucc n k (.inr t) = ((lastArcEquiv n (k + 1)).symm t).val :=
  (rfl)

end HalfDiagram

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R} {n m k : ℕ}

/-! ### The cell form on morphisms -/

variable (δ) in
/-- The matrix of the cell form on the half-diagrams on `n` points with `k` defects: the entry at
`t` and `u` is `δ ^ e` when the reflection of `u` followed by `t` keeps all `k` through strands and
closes `e` circles, and `0` when it has fewer through strands. -/
def halfGram (n k : ℕ) : Matrix (HalfDiagram n k) (HalfDiagram n k) R :=
  Matrix.of fun t u ↦
    if ((⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp
        ⟨t.glue (HalfDiagram.id k), 0⟩).through = k then
      δ ^ ((⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp
        ⟨t.glue (HalfDiagram.id k), 0⟩).circles
    else 0

theorem halfGram_apply (t u : HalfDiagram n k) :
    halfGram δ n k t u =
      if ((⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp
          ⟨t.glue (HalfDiagram.id k), 0⟩).through = k then
        δ ^ ((⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp
          ⟨t.glue (HalfDiagram.id k), 0⟩).circles
      else 0 :=
  (rfl)

/-- A ring homomorphism maps the matrix of the cell form at `δ` to the one at the image of `δ`. -/
theorem map_halfGram {S : Type*} [CommRing S] (φ : R →+* S) (n k : ℕ) :
    (halfGram δ n k).map φ = halfGram (φ δ) n k := by
  ext t u
  rw [Matrix.map_apply, halfGram_apply, halfGram_apply, apply_ite φ, map_pow, map_zero]

/-- The Gram matrix of the cell with `k` through strands is the matrix of the cell form on
half-diagrams. -/
theorem _root_.TauCeti.TLAlg.gramMatrix_cellularBasis_eq_halfGram (k : Fin (n + 1)) :
    (TLAlg.cellularBasis R δ n).gramMatrix k = halfGram δ n k := by
  ext t u
  rw [TLAlg.gramMatrix_cellularBasis, halfGram_apply]

/-- A new last defect of both half-diagrams does not change their entry. -/
private theorem halfGram_lastDefectEquiv_symm (t u : HalfDiagram n k) :
    halfGram δ (n + 1) (k + 1) ((HalfDiagram.lastDefectEquiv n k).symm t).val
        ((HalfDiagram.lastDefectEquiv n k).symm u).val = halfGram δ n k t u := by
  have h := TLAlg.gramMatrix_cellularBasis_lastDefectEquiv_symm (R := R) (δ := δ)
    ⟨k, Nat.lt_succ_of_le t.defects_le⟩ t u
  rw [TLAlg.gramMatrix_cellularBasis_eq_halfGram, TLAlg.gramMatrix_cellularBasis_eq_halfGram] at h
  exact h

variable (δ) in
/-- A half-diagram, read as a string-surjective diagram. -/
private noncomputable def halfHom (t : HalfDiagram n k) : (of n : TLCat R δ) ⟶ of k :=
  diagBasis (of n) (of k) (t.glue (HalfDiagram.id k))

/-- The Jones–Wenzl projection absorbs an endomorphism after it, up to the coefficient of the
identity diagram. -/
private theorem jonesWenzlHom_comp_eq_coeff_smul (h : ∀ j ∈ Finset.Icc 1 k, IsUnit (qInt R δ j))
    (g : (of k : TLCat R δ) ⟶ of k) :
    jonesWenzlHom δ k ≫ g = g.coeff (PlanarMatching.nested k) • jonesWenzlHom δ k := by
  rw [jonesWenzlHom_comp h, TemperleyLieb.aug_presentedTLEquiv_symm]

variable (R δ n k) in
/-- The cell form on all morphisms from `n` to `k` points: the coefficient of the identity in the
closure `dagger y ≫ x`. -/
private noncomputable def closureForm : LinearMap.BilinForm R ((of n : TLCat R δ) ⟶ of k) :=
  LinearMap.mk₂ R (fun x y ↦ (dagger y ≫ x).coeff (PlanarMatching.nested k))
    (fun x x' y ↦ by simp) (fun r x y ↦ by simp)
    (fun x y y' ↦ by simp [DaggerPreadditive.dagger_add])
    (fun r x y ↦ by simp)

private theorem closureForm_apply (x y : (of n : TLCat R δ) ⟶ of k) :
    closureForm R δ n k x y = (dagger y ≫ x).coeff (PlanarMatching.nested k) :=
  LinearMap.mk₂_apply _ _ _ _

private theorem halfGram_eq_closureForm (t u : HalfDiagram n k) :
    halfGram δ n k t u = closureForm R δ n k (halfHom δ t) (halfHom δ u) := by
  rw [closureForm_apply, halfHom, halfHom, dagger_diagBasis_glue, diagBasis_eq_linearize_map,
    diagBasis_eq_linearize_map]
  have h := coeff_linearize_map_nested (R := R) (δ := δ)
    ((TLDiagCat.Hom.mk ⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagCat.of k ⟶ .of n) ≫
      TLDiagCat.Hom.mk ⟨t.glue (HalfDiagram.id k), 0⟩)
  rw [Functor.map_comp, TLDiagCat.diagram_comp] at h
  exact (halfGram_apply t u).trans h.symm

/-- The cell form does not change when both morphisms are followed by the Jones–Wenzl projection. -/
private theorem closureForm_comp_jonesWenzlHom (x y : (of n : TLCat R δ) ⟶ of k) :
    closureForm R δ n k (x ≫ jonesWenzlHom δ k) (y ≫ jonesWenzlHom δ k) =
      closureForm R δ n k x y := by
  have hc {X : TLCat R δ} (f g : X ⟶ X) := coeff_comp_nested f g
  rw [closureForm_apply, closureForm_apply, dagger_comp,
    dagger_eq_verticalReflectHom (jonesWenzlHom δ k), verticalReflectHom_jonesWenzlHom,
    Category.assoc, hc, ← Category.assoc, hc, coeff_jonesWenzlHom_nested, one_mul, mul_one]

/-! ### The two kinds of half-diagrams as morphisms -/

private theorem halfHom_lastDefectEquiv_symm (t : HalfDiagram n k) :
    halfHom δ ((HalfDiagram.lastDefectEquiv n k).symm t).val = halfHom δ t ▷ of 1 := by
  rw [halfHom, halfHom, diagBasis_whiskerRight]
  exact congrArg (diagBasis (of (n + 1) : TLCat R δ) (of (k + 1)))
    t.lastDefectEquiv_symm_glue_id

private theorem halfHom_lastArcEquiv_symm (t : HalfDiagram n (k + 1)) :
    halfHom δ ((HalfDiagram.lastArcEquiv n k).symm t).val =
      halfHom δ t ▷ of 1 ≫ (of k ◁ cap : (of (k + 2) : TLCat R δ) ⟶ of k) := by
  have h₁ : halfHom δ ((HalfDiagram.lastArcEquiv n k).symm t).val =
      (dragRight n k).symm (halfHom δ t) := by
    rw [halfHom, halfHom, dragRight_symm_diagBasis]
    exact congrArg (diagBasis (of (n + 1) : TLCat R δ) (of k))
      (t.lastArcEquiv_symm_glue_id.trans (TLDiagram.matching_dragRight_symm _))
  rw [h₁, dragRight_symm_apply, rightUnitor_hom, eqToHom_refl]
  -- The identity passes through `of k ⊗ of 0`, which is `of k` by definition.
  exact congrArg (halfHom δ t ▷ of 1 ≫ ·) (Category.comp_id _)

/-! ### The change of basis -/

variable (R δ n k) in
/-- The span of the half-diagrams ending in a defect, followed by the Jones–Wenzl projection. -/
private noncomputable def defectSpan : Submodule R ((of (n + 1) : TLCat R δ) ⟶ of (k + 1)) :=
  Submodule.span R (Set.range fun t : HalfDiagram n k ↦
    halfHom δ t ▷ of 1 ≫ jonesWenzlHom δ (k + 1))

private theorem whiskerRight_comp_mem_defectSpan
    (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) (g : (of n : TLCat R δ) ⟶ of k) :
    (g ▷ of 1 ≫ jonesWenzlHom δ (k + 1) : (of (n + 1) : TLCat R δ) ⟶ _) ∈
      defectSpan R δ n k := by
  induction g using hom_induction with
  | zero => simp
  | add f g hf hg =>
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
    exact add_mem hf hg
  | smul r f hf =>
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    exact Submodule.smul_mem _ r hf
  | basis x =>
    by_cases hx : (⟨x, 0⟩ : TLDiagram n k).through = k
    · refine Submodule.subset_span ⟨HalfDiagram.throughIdEquiv n k ⟨x, hx⟩, ?_⟩
      exact congrArg (fun y ↦ (diagBasis (of n : TLCat R δ) (of k) y) ▷ of 1 ≫
        jonesWenzlHom δ (k + 1)) (HalfDiagram.throughIdEquiv_glue_id ⟨x, hx⟩)
    · -- The diagram factors through its through strands, of which there are fewer than `k`.
      let D : TLDiagram n k := ⟨x, 0⟩
      let b : (of D.through : TLCat R δ) ⟶ of k :=
        diagBasis _ _ ((HalfDiagram.id D.through).glue D.topHalf)
      have hab : diagBasis (of n) (of D.through) (D.bottomHalf.glue (HalfDiagram.id D.through)) ≫
          b = diagBasis (of n) (of k) x := by
        rw [diagBasis_glue_id_comp_diagBasis_id_glue, TLDiagram.glue_bottomHalf_topHalf]
      have h₀ : (b ▷ of 1 : (of (D.through + 1) : TLCat R δ) ⟶ of (k + 1)) ≫
          jonesWenzlHom δ (k + 1) = 0 :=
        comp_jonesWenzlHom_eq_zero h
          (Nat.add_lt_add_right (lt_of_le_of_ne D.through_le_top hx) 1) _
      rw [← hab, comp_whiskerRight, Category.assoc]
      exact (congrArg (_ ▷ of 1 ≫ ·) h₀).trans Limits.comp_zero ▸ Submodule.zero_mem _

/-- A morphism that factors through fewer than `k + 2` points, followed by the last cap and by the
Jones–Wenzl projection, is a combination of half-diagrams ending in a defect. -/
private theorem comp_whiskerRight_comp_cap_mem
    (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) {j : ℕ} (hj : j < k + 2)
    (y : (of n : TLCat R δ) ⟶ of j) (b : (of j : TLCat R δ) ⟶ of (k + 2)) :
    ((y ≫ b) ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
      jonesWenzlHom δ (k + 1) : (of (n + 1) : TLCat R δ) ⟶ _) ∈ defectSpan R δ n k := by
  let c : (of (j + 1) : TLCat R δ) ⟶ of (k + 1) :=
    b ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1))
  have e : ((y ≫ b) ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
      jonesWenzlHom δ (k + 1) : (of (n + 1) : TLCat R δ) ⟶ _) =
        y ▷ of 1 ≫ c ≫ jonesWenzlHom δ (k + 1) := by
    rw [comp_whiskerRight]
    exact (Category.assoc _ _ _).trans (congrArg (y ▷ of 1 ≫ ·) (Category.assoc _ _ _).symm)
  rw [e]
  obtain hlt | rfl | rfl : j < k ∨ j = k ∨ j = k + 1 := by omega
  · exact (congrArg (y ▷ of 1 ≫ ·) (comp_jonesWenzlHom_eq_zero h (by omega) c)).trans
      Limits.comp_zero ▸ Submodule.zero_mem _
  · refine ((congrArg (y ▷ of 1 ≫ ·) ((comp_jonesWenzlHom h c).trans (congrArg (· • _)
      (TemperleyLieb.aug_presentedTLEquiv_symm _)))).trans (Linear.comp_smul _ _ _ _ _ _)) ▸ ?_
    exact Submodule.smul_mem _ _ (whiskerRight_comp_mem_defectSpan h y)
  · -- There is no nonzero morphism from `k + 1` to `k + 2` points.
    have hb : b = 0 := hom_eq_zero_of_not_even (by simp only [Nat.even_iff]; omega) b
    simp [c, hb]

/-- Up to half-diagrams ending in a defect, an endomorphism inserted before the last cap acts by its
coefficient at the identity. -/
private theorem comp_whiskerRight_comp_cap_sub_mem
    (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) (x : (of n : TLCat R δ) ⟶ of (k + 2))
    (g : (of (k + 2) : TLCat R δ) ⟶ of (k + 2)) :
    ((x ≫ g) ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
        jonesWenzlHom δ (k + 1) -
      g.coeff (PlanarMatching.nested (k + 2)) •
        (x ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
          jonesWenzlHom δ (k + 1)) : (of (n + 1) : TLCat R δ) ⟶ _) ∈ defectSpan R δ n k := by
  let L : ((of (k + 2) : TLCat R δ) ⟶ of (k + 2)) →+ ((of (n + 1) : TLCat R δ) ⟶ of (k + 1)) :=
    AddMonoidHom.mk' (fun g ↦ (x ≫ g) ▷ of 1 ≫
      (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫ jonesWenzlHom δ (k + 1))
      fun f g ↦ by
        rw [Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight]
        exact Preadditive.add_comp _ _ _ _ _ _
  have hle := (ObjectProperty.factorIdeal_hom_le_iff (P := fun Z : TLCat R δ ↦ Z.as < k + 2)
    (S := (defectSpan R δ n k).toAddSubgroup.comap L)).2 fun {Z} hZ i p ↦ by
      have := comp_whiskerRight_comp_cap_mem h hZ (x ≫ i) p
      rw [Category.assoc] at this
      exact this
  have hmem : L (g - g.coeff (PlanarMatching.nested (k + 2)) • 𝟙 _) ∈ defectSpan R δ n k :=
    hle (sub_coeff_nested_smul_id_mem_factorIdeal g)
  have he : L (g.coeff (PlanarMatching.nested (k + 2)) • 𝟙 _) =
      g.coeff (PlanarMatching.nested (k + 2)) • (x ▷ of 1 ≫
        (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫ jonesWenzlHom δ (k + 1)) := by
    refine (congrArg (fun y : (of n : TLCat R δ) ⟶ of (k + 2) ↦ y ▷ of 1 ≫
      (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫ jonesWenzlHom δ (k + 1))
      ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (_ • ·) (Category.comp_id x)))).trans ?_
    rw [MonoidalLinear.smul_whiskerRight]
    exact Linear.smul_comp _ _ _ _ _ _
  rw [map_sub, he] at hmem
  exact hmem

/-- The half-diagrams on `n + 1` points, with the Jones–Wenzl projection inserted before the last
cap of those whose last point is not a defect. -/
private noncomputable def newVector :
    HalfDiagram n k ⊕ HalfDiagram n (k + 2) → ((of (n + 1) : TLCat R δ) ⟶ of (k + 1)) :=
  Sum.elim (fun s ↦ halfHom δ s ▷ of 1 ≫ jonesWenzlHom δ (k + 1))
    fun t ↦ halfHom δ t ▷ of 1 ≫ fusionCap δ (k + 1)

private theorem exists_newVector_eq_sum (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) :
    ∃ C : Matrix (HalfDiagram n k) (HalfDiagram n (k + 2)) R, ∀ i,
      newVector i = ∑ j, Matrix.fromBlocks 1 C 0 1 j i •
        (halfHom δ (HalfDiagram.branchSucc n k j) ≫ jonesWenzlHom δ (k + 1)) := by
  have key (t : HalfDiagram n (k + 2)) : ∃ c : HalfDiagram n k → R,
      ∑ s, c s • (halfHom δ s ▷ of 1 ≫ jonesWenzlHom δ (k + 1) :
        (of (n + 1) : TLCat R δ) ⟶ of (k + 1)) =
      halfHom δ t ▷ of 1 ≫ fusionCap δ (k + 1) -
        halfHom δ (HalfDiagram.branchSucc n k (.inr t)) ≫ jonesWenzlHom δ (k + 1) := by
    refine (Submodule.mem_span_range_iff_exists_fun R).1 ?_
    have hmem := comp_whiskerRight_comp_cap_sub_mem h (halfHom δ t) (jonesWenzlHom δ (k + 2))
    rw [coeff_jonesWenzlHom_nested, one_smul] at hmem
    have e₁ : fusionCap δ (k + 1) = jonesWenzlHom δ (k + 2) ▷ of 1 ≫
        (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫ jonesWenzlHom δ (k + 1) := by
      rw [← fusionCap_comp_jonesWenzlHom (isUnit_qInt_of_le (Nat.sub_le _ _) h), fusionCap_def]
      exact Category.assoc _ _ _
    have e₂ : halfHom δ t ▷ of 1 ≫ fusionCap δ (k + 1) =
        (halfHom δ t ≫ jonesWenzlHom δ (k + 2)) ▷ of 1 ≫
          (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
            jonesWenzlHom δ (k + 1) := by
      rw [e₁, comp_whiskerRight]
      exact (Category.assoc _ _ _).symm
    have e₃ : halfHom δ (HalfDiagram.branchSucc n k (.inr t)) ≫ jonesWenzlHom δ (k + 1) =
        halfHom δ t ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
          jonesWenzlHom δ (k + 1) := by
      rw [HalfDiagram.branchSucc_inr, halfHom_lastArcEquiv_symm]
      exact Category.assoc _ _ _
    rw [e₂, e₃]
    exact hmem
  choose C hC using key
  refine ⟨Matrix.of fun s t ↦ C t s, fun i ↦ ?_⟩
  rw [Fintype.sum_sum_type]
  obtain s | t := i
  · simp [newVector, HalfDiagram.branchSucc_inl, Matrix.one_apply, halfHom_lastDefectEquiv_symm]
  · have := hC t
    simp only [newVector, HalfDiagram.branchSucc_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, halfHom_lastDefectEquiv_symm]
    rw [this, sub_add_cancel]

/-! ### The Gram matrix of the new vectors -/

/-- Inserting an endomorphism into the partial trace of the Jones–Wenzl projection multiplies it by
the coefficient at the identity. -/
private theorem fusionCup_comp_whiskerRight (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j))
    (g : (of (k + 1) : TLCat R δ) ⟶ of (k + 1)) :
    fusionCup δ k ≫ g ▷ of 1 = g.coeff (PlanarMatching.nested (k + 1)) • fusionCup δ k := by
  rw [fusionCup_def, Category.assoc, ← comp_whiskerRight, jonesWenzlHom_comp_eq_coeff_smul h,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

/-- The form of two morphisms with a straight strand on the right, followed by `p` and `q`. -/
private theorem closureForm_whiskerRight_comp {j l : ℕ} (x : (of n : TLCat R δ) ⟶ of j)
    (y : (of n : TLCat R δ) ⟶ of l) (p : (of j ⊗ of 1 : TLCat R δ) ⟶ of k)
    (q : (of l ⊗ of 1 : TLCat R δ) ⟶ of k) :
    closureForm R δ (n + 1) k (x ▷ of 1 ≫ p) (y ▷ of 1 ≫ q) =
      (dagger q ≫ (dagger y ≫ x) ▷ of 1 ≫ p).coeff (PlanarMatching.nested k) := by
  rw [closureForm_apply]
  refine congrArg (fun g : (of k : TLCat R δ) ⟶ of k ↦ g.coeff (PlanarMatching.nested k)) ?_
  rw [comp_whiskerRight, ← DaggerMonoidalCategory.dagger_whiskerRight, Category.assoc]
  exact (congrArg (· ≫ x ▷ of 1 ≫ p) (dagger_comp (y ▷ of 1) q)).trans (Category.assoc _ _ _)

private theorem closureForm_newVector (h : ∀ j ∈ Finset.Icc 1 (k + 2), IsUnit (qInt R δ j)) :
    Matrix.of (fun i j ↦ closureForm R δ (n + 1) (k + 1) (newVector i) (newVector j)) =
      Matrix.fromBlocks (halfGram δ n k) 0 0
        ((qInt R δ (k + 3) * Ring.inverse (qInt R δ (k + 2))) • halfGram δ n (k + 2)) := by
  ext (s | t) (s' | t')
  · -- Two half-diagrams ending in a defect.
    refine (closureForm_comp_jonesWenzlHom _ _).trans ?_
    rw [← halfHom_lastDefectEquiv_symm, ← halfHom_lastDefectEquiv_symm, ← halfGram_eq_closureForm,
      halfGram_lastDefectEquiv_symm, Matrix.fromBlocks_apply₁₁]
  · -- A half-diagram ending in a defect and one with the projection inserted.
    refine (closureForm_whiskerRight_comp _ _ _ _).trans ?_
    have h₀ : fusionCup δ (k + 1) ≫ (dagger (halfHom δ t') ≫ halfHom δ s) ▷ of 1 = 0 := by
      rw [fusionCup_def, Category.assoc, ← comp_whiskerRight,
        jonesWenzlHom_comp_eq_zero h (by omega), MonoidalPreadditive.zero_whiskerRight,
        Limits.comp_zero]
    rw [dagger_fusionCap, ← Category.assoc, h₀, Limits.zero_comp]
    simp
  · -- The same two in the other order.
    refine (closureForm_whiskerRight_comp _ _ _ _).trans ?_
    have h₀ : (dagger (halfHom δ s') ≫ halfHom δ t) ▷ of 1 ≫ fusionCap δ (k + 1) = 0 := by
      rw [fusionCap_def, ← Category.assoc, ← comp_whiskerRight,
        comp_jonesWenzlHom_eq_zero h (by omega), MonoidalPreadditive.zero_whiskerRight,
        Limits.zero_comp]
    rw [h₀, Limits.comp_zero]
    simp
  · -- Two half-diagrams with the projection inserted.
    refine (closureForm_whiskerRight_comp _ _ _ _).trans ?_
    rw [dagger_fusionCap, ← Category.assoc, fusionCup_comp_whiskerRight h, Linear.smul_comp,
      fusionCup_comp_fusionCap h, coeff_smul, smul_apply, coeff_smul, smul_apply,
      coeff_jonesWenzlHom_nested, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
      halfGram_eq_closureForm, closureForm_apply]
    simp only [smul_eq_mul, mul_one]
    exact mul_comm _ _

/-! ### The recursion -/

variable (δ) in
/-- **The recursion for the Gram determinants without defects**: joining the last point of a
half-diagram to its defect closes one more circle in every pairing. -/
theorem det_halfGram_succ_zero (n : ℕ) :
    (halfGram δ (n + 1) 0).det = δ ^ halfCount n 1 * (halfGram δ n 1).det := by
  rw [← Matrix.det_submatrix_equiv_self (HalfDiagram.branchZero n), ← card_halfDiagram,
    ← Matrix.det_smul]
  congr 1
  ext t u
  rw [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, halfGram_eq_closureForm,
    halfGram_eq_closureForm, HalfDiagram.branchZero_apply, HalfDiagram.branchZero_apply,
    halfHom_lastArcEquiv_symm, halfHom_lastArcEquiv_symm]
  refine (closureForm_whiskerRight_comp _ _ _ _).trans ?_
  rw [closureForm_apply, end_one_eq_smul_id (dagger (halfHom δ u) ≫ halfHom δ t)]
  have hd : dagger (of 0 ◁ cap : (of 2 : TLCat R δ) ⟶ of 0) = of 0 ◁ cup :=
    (DaggerMonoidalCategory.dagger_whiskerLeft _ cap).trans (congrArg (of 0 ◁ ·)
      ((dagger_eq_verticalReflectHom _).trans verticalReflectHom_cap))
  have hc : ((of 0 ◁ cup : (of 0 : TLCat R δ) ⟶ of 2) ≫ of 0 ◁ cap).coeff
      (PlanarMatching.nested 0) = δ := by
    rw [whiskerLeft_cup_comp_whiskerLeft_cap]
    simp
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, hd, Linear.comp_smul,
    coeff_smul, smul_apply, smul_eq_mul]
  refine (congrArg (fun g : (of 0 : TLCat R δ) ⟶ of 0 ↦
    _ * g.coeff (PlanarMatching.nested 0))
    (congrArg (of 0 ◁ cup ≫ ·) (Category.id_comp _))).trans ?_
  rw [hc, mul_comm, ← end_one_eq_smul_id]

/-- The recursion for the Gram determinants with defects, when `[1], …, [k + 2]` are units, so that
the Jones–Wenzl projection on `k + 2` strands exists. In `TauCeti.TLCat.det_halfGram_succ_succ` only
`[k + 2]` is assumed to be a unit. -/
theorem det_halfGram_succ_succ_of_forall_isUnit (n : ℕ)
    (h : ∀ j ∈ Finset.Icc 1 (k + 2), IsUnit (qInt R δ j)) :
    (halfGram δ (n + 1) (k + 1)).det = (halfGram δ n k).det *
      ((qInt R δ (k + 3) * Ring.inverse (qInt R δ (k + 2))) ^ halfCount n (k + 2) *
        (halfGram δ n (k + 2)).det) := by
  have hk₁ : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j) := isUnit_qInt_of_le (by omega) h
  obtain ⟨C, hC⟩ := exists_newVector_eq_sum (n := n) hk₁
  have hV : (closureForm R δ (n + 1) (k + 1)).gramDet (fun j ↦
      halfHom δ (HalfDiagram.branchSucc n k j) ≫ jonesWenzlHom δ (k + 1)) =
      (halfGram δ (n + 1) (k + 1)).det := by
    rw [LinearMap.BilinForm.gramDet_def,
      ← Matrix.det_submatrix_equiv_self (HalfDiagram.branchSucc n k) (halfGram δ (n + 1) (k + 1))]
    congr 1
    ext i j
    rw [Matrix.of_apply, closureForm_comp_jonesWenzlHom, Matrix.submatrix_apply,
      halfGram_eq_closureForm]
  -- The change of basis is unitriangular.
  have hW : (closureForm R δ (n + 1) (k + 1)).gramDet newVector =
      (halfGram δ (n + 1) (k + 1)).det := by
    rw [funext hC, LinearMap.BilinForm.gramDet_sum_smul, hV, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_one, one_mul, map_one, one_pow, one_mul]
  rw [← hW, LinearMap.BilinForm.gramDet_def, closureForm_newVector h, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, card_halfDiagram]

end TLCat

end TauCeti
