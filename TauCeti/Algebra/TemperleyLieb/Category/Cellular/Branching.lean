/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
import TauCeti.Algebra.TemperleyLieb.Category.Augmentation
import TauCeti.Algebra.TemperleyLieb.Category.CornerDrag
import TauCeti.Algebra.TemperleyLieb.Category.EpiMono
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.ClebschGordan
import TauCeti.Algebra.TemperleyLieb.Category.Rigid
import TauCeti.CategoryTheory.Monoidal.Epi
import TauCeti.Combinatorics.PlanarMatching.CornerDrag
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

/-- A string-surjective diagram without circles is glued from its bottom half and the identity. -/
private theorem exists_mk_glue_id_eq {D : TLDiagram n k} (h : D.through = k)
    (hc : D.circles = 0) : ∃ t : HalfDiagram n k, ⟨t.glue (HalfDiagram.id k), 0⟩ = D := by
  refine ⟨⟨D.bottomHalf.val, D.bottomHalf.property.1, D.bottomHalf.property.2.trans h⟩,
    TLDiagram.ext_halves ?_ ?_ hc.symm⟩
  · rw [HalfDiagram.bottomHalf_glue_val]
  · rw [HalfDiagram.topHalf_glue_val, HalfDiagram.id_val, HalfDiagram.val_eq_one_iff.mpr h]

private theorem mk_glue_id_injective :
    Function.Injective fun t : HalfDiagram n k ↦
      (⟨t.glue (HalfDiagram.id k), 0⟩ : TLDiagram n k) := fun s t h ↦ by
  have := TLDiagram.bottomHalf_val_eq_of_matching_eq (congrArg TLDiagram.matching h)
  rw [HalfDiagram.bottomHalf_glue_val, HalfDiagram.bottomHalf_glue_val] at this
  exact Subtype.ext this

/-- A diagram gives an epimorphism over `ℤ` only if all its top points lie on through strands. -/
private theorem through_eq_of_epi {D : TLDiagram n k}
    (h : Epi ((TLCat.linearize ℤ 1).map (TLDiagCat.Hom.mk D : TLDiagCat.of n ⟶ .of k))) :
    D.through = k :=
  (TLCat.epi_linearize_map_iff.1 h).1

private theorem epi_linearize_map_half (t : HalfDiagram n k) :
    Epi ((TLCat.linearize ℤ 1).map
      (TLDiagCat.Hom.mk ⟨t.glue (HalfDiagram.id k), 0⟩ : TLDiagCat.of n ⟶ .of k)) :=
  TLCat.epi_linearize_map_iff.2 ⟨t.through_glue _, by simp⟩

private theorem through_tensor_id_one (t : HalfDiagram n k) :
    (TLDiagram.tensor ⟨t.glue (HalfDiagram.id k), 0⟩ (TLDiagram.id 1)).through = k + 1 := by
  have := epi_linearize_map_half t
  refine through_eq_of_epi ?_
  have h := TLCat.linearize_map_whiskerRight (R := ℤ) (δ := 1)
    (TLDiagCat.Hom.mk ⟨t.glue (HalfDiagram.id k), 0⟩ : TLDiagCat.of n ⟶ .of k) (.of 1)
  exact h ▸ inferInstanceAs (Epi ((TLCat.linearize ℤ 1).map _ ▷ TLCat.of 1))

private theorem through_dragRight_symm (t : HalfDiagram n (k + 1)) :
    ((TLDiagram.dragRight n k).symm ⟨t.glue (HalfDiagram.id (k + 1)), 0⟩).through = k := by
  have := epi_linearize_map_half t
  refine through_eq_of_epi ?_
  have h := TLCat.dragRight_symm_linearize_map (R := ℤ) (δ := 1) n k
    (TLDiagCat.Hom.mk ⟨t.glue (HalfDiagram.id (k + 1)), 0⟩ : TLDiagCat.of n ⟶ .of (k + 1))
  rw [TLCat.dragRight_symm_apply] at h
  exact h ▸ inferInstance

/- The bijections `lastDefectEquiv` and `lastArcEquiv` describe a half-diagram by the partners of
its points. Below, the new half-diagrams are needed as string-surjective diagrams, a tensor product
with a strand and a dragged corner, which are morphisms in `TLCat`. So they are defined by these
diagrams, and no partner is computed. -/

/-- The half-diagram `t` with a new last point that is a defect. -/
private noncomputable def addDefect (t : HalfDiagram n k) : HalfDiagram (n + 1) (k + 1) :=
  (exists_mk_glue_id_eq (through_tensor_id_one t) (by simp)).choose

private theorem mk_addDefect_glue_id (t : HalfDiagram n k) :
    (⟨t.addDefect.glue (HalfDiagram.id (k + 1)), 0⟩ : TLDiagram (n + 1) (k + 1)) =
      TLDiagram.tensor ⟨t.glue (HalfDiagram.id k), 0⟩ (TLDiagram.id 1) :=
  (exists_mk_glue_id_eq (through_tensor_id_one t) (by simp)).choose_spec

/-- The half-diagram `t` with a new last point, joined to its last defect. -/
private noncomputable def addArc (t : HalfDiagram n (k + 1)) : HalfDiagram (n + 1) k :=
  (exists_mk_glue_id_eq (through_dragRight_symm t) (by simp)).choose

private theorem mk_addArc_glue_id (t : HalfDiagram n (k + 1)) :
    (⟨t.addArc.glue (HalfDiagram.id k), 0⟩ : TLDiagram (n + 1) k) =
      (TLDiagram.dragRight n k).symm ⟨t.glue (HalfDiagram.id (k + 1)), 0⟩ :=
  (exists_mk_glue_id_eq (through_dragRight_symm t) (by simp)).choose_spec

private theorem addDefect_injective : Function.Injective (addDefect (n := n) (k := k)) :=
  fun s t h ↦ mk_glue_id_injective <| (TLDiagram.tensor_left_inj (TLDiagram.id 1)).1 <| by
    rw [← mk_addDefect_glue_id, ← mk_addDefect_glue_id, h]

private theorem addArc_injective : Function.Injective (addArc (n := n) (k := k)) :=
  fun s t h ↦ mk_glue_id_injective <| (TLDiagram.dragRight n k).symm.injective <| by
    rw [← mk_addArc_glue_id, ← mk_addArc_glue_id, h]

private theorem addDefect_ne_addArc (s : HalfDiagram n k) (t : HalfDiagram n (k + 2)) :
    s.addDefect ≠ t.addArc := fun h ↦ by
  -- Otherwise `t` factors through `k` points.
  have h₁ : (⟨t.glue (HalfDiagram.id (k + 2)), 0⟩ : TLDiagram n (k + 2)) =
      TLDiagram.comp ⟨s.glue (HalfDiagram.id k), 0⟩ ((TLDiagram.id k).tensor TLDiagram.cup) := by
    apply (TLDiagram.dragRight n (k + 1)).symm.injective
    rw [TLDiagram.dragRight_symm_comp, ← TLDiagram.dragRight_id, Equiv.symm_apply_apply,
      TLDiagram.comp_id, ← mk_addArc_glue_id, ← h, mk_addDefect_glue_id]
  have h₂ := congrArg TLDiagram.through h₁
  rw [HalfDiagram.through_glue] at h₂
  have h₃ := h₂.trans_le ((TLDiagram.through_comp_le_left _ _).trans (TLDiagram.through_le_top _))
  omega

/-- Half-diagrams without defects on `n + 1` points, by the partner of the last point. -/
private noncomputable def branchZero (n : ℕ) : HalfDiagram n 1 ≃ HalfDiagram (n + 1) 0 :=
  Equiv.ofBijective addArc <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨addArc_injective, by rw [card_halfDiagram, card_halfDiagram, halfCount_succ_zero]⟩

/-- Half-diagrams with `k + 1` defects on `n + 1` points, by the last point. -/
private noncomputable def branchSucc (n k : ℕ) :
    HalfDiagram n k ⊕ HalfDiagram n (k + 2) ≃ HalfDiagram (n + 1) (k + 1) :=
  Equiv.ofBijective (Sum.elim addDefect addArc) <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨addDefect_injective.sumElim addArc_injective addDefect_ne_addArc, by
      rw [Fintype.card_sum, card_halfDiagram, card_halfDiagram, card_halfDiagram,
        halfCount_succ_succ]⟩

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

variable (δ) in
/-- A half-diagram, read as a string-surjective diagram. -/
private noncomputable def halfHom (t : HalfDiagram n k) : (of n : TLCat R δ) ⟶ of k :=
  diagBasis (of n) (of k) (t.glue (HalfDiagram.id k))

/-- The coefficient of the identity diagram. -/
private def idCoeff (g : (of k : TLCat R δ) ⟶ of k) : R := g.coeff (PlanarMatching.nested k)

private theorem idCoeff_smul (r : R) (g : (of k : TLCat R δ) ⟶ of k) :
    idCoeff (r • g) = r * idCoeff g := by
  simp [idCoeff]

private theorem idCoeff_comp (f g : (of k : TLCat R δ) ⟶ of k) :
    idCoeff (f ≫ g) = idCoeff f * idCoeff g :=
  coeff_comp_nested f g

/-- The coefficient of the identity in an endomorphism diagram: a power of `δ` if all strands go
through, and zero otherwise. -/
private theorem idCoeff_linearize_map (D : TLDiagram k k) :
    idCoeff ((linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of k ⟶ .of k)) =
      if D.through = k then δ ^ D.circles else 0 := by
  classical
  rw [idCoeff, linearize_map, coeff_smul, smul_apply, smul_eq_mul]
  refine (congrArg (δ ^ D.circles * ·) ((DFunLike.congr_fun (coeff_diagBasis (R := R) (δ := δ)
    (X := of k) (Y := of k) D.matching) _).trans (Finsupp.single_apply))).trans ?_
  by_cases h : D.through = k
  · exact (congrArg (δ ^ D.circles * ·)
      (ite_eq_left (TLDiagram.matching_eq_nested_of_through_eq h).symm)).trans
        ((mul_one _).trans (ite_eq_left h).symm)
  · exact (congrArg (δ ^ D.circles * ·) (ite_eq_right fun e ↦
      h (TLDiagram.matching_eq_nested_iff_through_eq.1 e.symm))).trans
        ((mul_zero _).trans (ite_eq_right h).symm)

private theorem idCoeff_jonesWenzlHom (k : ℕ) : idCoeff (jonesWenzlHom δ k) = 1 := by
  rw [idCoeff, ← asHom_toTLAlg_jonesWenzl, ← TLAlg.aug_apply, TLAlg.aug_toTLAlg,
    TemperleyLieb.aug_jonesWenzl]

private theorem idCoeff_dagger (g : (of k : TLCat R δ) ⟶ of k) :
    idCoeff (dagger g) = idCoeff g := by
  induction g using hom_induction with
  | zero => rw [← zero_smul R (𝟙 (of k)), dagger_smul_eq_smul_dagger, idCoeff_smul, idCoeff_smul,
      zero_mul, zero_mul]
  | add f g hf hg =>
    rw [DaggerPreadditive.dagger_add]
    simpa [idCoeff] using congrArg₂ (· + ·) hf hg
  | smul r f hf => rw [dagger_smul_eq_smul_dagger, idCoeff_smul, idCoeff_smul, hf]
  | basis x =>
    rw [diagBasis_eq_linearize_map, dagger_eq_verticalReflectHom, verticalReflectHom_linearize_map]
    refine (idCoeff_linearize_map _).trans ((idCoeff_linearize_map _).trans ?_).symm
    simp only [TLDiagram.through_verticalReflect, TLDiagram.circles_verticalReflect]

private theorem jonesWenzlHom_comp_eq_idCoeff (h : ∀ j ∈ Finset.Icc 1 k, IsUnit (qInt R δ j))
    (g : (of k : TLCat R δ) ⟶ of k) :
    jonesWenzlHom δ k ≫ g = idCoeff g • jonesWenzlHom δ k := by
  have h₁ := jonesWenzlHom_comp h g
  have h₂ := congrArg idCoeff h₁
  rw [idCoeff_comp, idCoeff_smul, idCoeff_jonesWenzlHom, one_mul, mul_one] at h₂
  rw [h₁, h₂]

private theorem comp_jonesWenzlHom_eq_idCoeff (h : ∀ j ∈ Finset.Icc 1 k, IsUnit (qInt R δ j))
    (g : (of k : TLCat R δ) ⟶ of k) :
    g ≫ jonesWenzlHom δ k = idCoeff g • jonesWenzlHom δ k := by
  have h₁ := comp_jonesWenzlHom h g
  have h₂ := congrArg idCoeff h₁
  rw [idCoeff_comp, idCoeff_smul, idCoeff_jonesWenzlHom, mul_one, mul_one] at h₂
  rw [h₁, h₂]

/-- The Jones–Wenzl projection is fixed by the vertical reflection. -/
private theorem dagger_jonesWenzlHom (h : ∀ j ∈ Finset.Icc 1 k, IsUnit (qInt R δ j)) :
    dagger (jonesWenzlHom δ k) = jonesWenzlHom δ k := by
  have h₁ := jonesWenzlHom_comp_eq_idCoeff h (dagger (jonesWenzlHom δ k))
  rw [idCoeff_dagger, idCoeff_jonesWenzlHom, one_smul] at h₁
  have h₂ := congrArg dagger h₁
  rw [dagger_comp, dagger_dagger] at h₂
  exact h₂.symm.trans h₁

private theorem dagger_cap : dagger (cap : (of 2 : TLCat R δ) ⟶ of 0) = cup := by
  rw [← linearize_map_cap, ← linearize_map_cup]
  exact (verticalReflectHom_linearize_map 2 0 TLDiagCat.cap).trans
    (congrArg (linearize R δ).map (TLDiagCat.hom_ext (by simp)))

private theorem dagger_fusionCap (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) :
    dagger (fusionCap δ k) = fusionCup δ k := by
  rw [fusionCap_def, fusionCup_def, dagger_comp, DaggerMonoidalCategory.dagger_whiskerRight,
    dagger_jonesWenzlHom h]
  exact congrArg (· ≫ jonesWenzlHom δ (k + 1) ▷ of 1)
    ((DaggerMonoidalCategory.dagger_whiskerLeft _ cap).trans
      (congrArg (of k ◁ ·) dagger_cap))

variable (R δ n k) in
/-- The cell form on all morphisms from `n` to `k` points: the coefficient of the identity in the
closure `dagger y ≫ x`. -/
private noncomputable def closureForm : LinearMap.BilinForm R ((of n : TLCat R δ) ⟶ of k) :=
  LinearMap.mk₂ R (fun x y ↦ idCoeff (dagger y ≫ x))
    (fun x x' y ↦ by simp [idCoeff]) (fun r x y ↦ by simp [idCoeff])
    (fun x y y' ↦ by simp [idCoeff, DaggerPreadditive.dagger_add])
    (fun r x y ↦ by simp [idCoeff])

private theorem closureForm_apply (x y : (of n : TLCat R δ) ⟶ of k) :
    closureForm R δ n k x y = idCoeff (dagger y ≫ x) :=
  LinearMap.mk₂_apply _ _ _ _

private theorem halfGram_eq_closureForm (t u : HalfDiagram n k) :
    halfGram δ n k t u = closureForm R δ n k (halfHom δ t) (halfHom δ u) := by
  rw [closureForm_apply, halfHom, halfHom, dagger_diagBasis_glue, diagBasis_eq_linearize_map,
    diagBasis_eq_linearize_map]
  exact (halfGram_apply t u).trans (((congrArg idCoeff
    ((linearize R δ).map_comp (TLDiagCat.Hom.mk ⟨(HalfDiagram.id k).glue u, 0⟩ :
      TLDiagCat.of k ⟶ .of n) (TLDiagCat.Hom.mk ⟨t.glue (HalfDiagram.id k), 0⟩)).symm).trans
    (idCoeff_linearize_map _)).symm)

/-- The cell form does not change when both morphisms are followed by the Jones–Wenzl projection. -/
private theorem closureForm_comp_jonesWenzlHom (h : ∀ j ∈ Finset.Icc 1 k, IsUnit (qInt R δ j))
    (x y : (of n : TLCat R δ) ⟶ of k) :
    closureForm R δ n k (x ≫ jonesWenzlHom δ k) (y ≫ jonesWenzlHom δ k) =
      closureForm R δ n k x y := by
  rw [closureForm_apply, closureForm_apply, dagger_comp, dagger_jonesWenzlHom h, Category.assoc,
    idCoeff_comp, ← Category.assoc, idCoeff_comp, idCoeff_jonesWenzlHom, one_mul, mul_one]

/-! ### The two kinds of half-diagrams as morphisms -/

private theorem halfHom_addDefect (t : HalfDiagram n k) :
    halfHom δ t.addDefect = halfHom δ t ▷ of 1 := by
  rw [halfHom, halfHom, diagBasis_whiskerRight]
  exact congrArg (diagBasis (of (n + 1) : TLCat R δ) (of (k + 1)))
    (congrArg TLDiagram.matching t.mk_addDefect_glue_id)

private theorem halfHom_addArc (t : HalfDiagram n (k + 1)) :
    halfHom δ t.addArc =
      halfHom δ t ▷ of 1 ≫ (of k ◁ cap : (of (k + 2) : TLCat R δ) ⟶ of k) := by
  have h₁ : halfHom δ t.addArc = (dragRight n k).symm (halfHom δ t) := by
    rw [halfHom, halfHom, dragRight_symm_diagBasis]
    exact congrArg (diagBasis (of (n + 1) : TLCat R δ) (of k))
      ((congrArg TLDiagram.matching t.mk_addArc_glue_id).trans
        (TLDiagram.matching_dragRight_symm _))
  rw [h₁, dragRight_symm_apply, rightUnitor_hom, eqToHom_refl]
  -- The identity passes through `of k ⊗ of 0`, which is `of k` by definition.
  exact congrArg (halfHom δ t ▷ of 1 ≫ ·) (Category.comp_id _)

/-! ### The change of basis -/

/-- A diagram that does not have `k` through strands factors through fewer than `k` points, of the
same parity. -/
private theorem exists_comp_eq_diagBasis {x : PlanarMatching (m + k)}
    (hx : (⟨x, 0⟩ : TLDiagram m k).through ≠ k) :
    ∃ (j : ℕ) (a : (of m : TLCat R δ) ⟶ of j) (b : (of j : TLCat R δ) ⟶ of k),
      j < k ∧ Even (k - j) ∧ a ≫ b = diagBasis (of m) (of k) x := by
  set D : TLDiagram m k := ⟨x, 0⟩
  refine ⟨D.through, (linearize R δ).map (TLDiagCat.Hom.mk D.surjFactor : TLDiagCat.of m ⟶ .of _),
    (linearize R δ).map (TLDiagCat.Hom.mk D.injFactor : TLDiagCat.of _ ⟶ .of k),
    lt_of_le_of_ne D.through_le_top hx, D.even_top_sub_through, ?_⟩
  refine ((linearize R δ).map_comp _ _).symm.trans ?_
  exact (congrArg (fun E ↦ (linearize R δ).map (TLDiagCat.Hom.mk E : TLDiagCat.of m ⟶ .of k))
    D.surjFactor_comp_injFactor).trans (diagBasis_eq_linearize_map (X := of m) (Y := of k) x).symm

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
    · obtain ⟨t, ht⟩ := HalfDiagram.exists_mk_glue_id_eq hx rfl
      refine Submodule.subset_span ⟨t, ?_⟩
      exact congrArg (fun y ↦ (diagBasis (of n : TLCat R δ) (of k) y) ▷ of 1 ≫
        jonesWenzlHom δ (k + 1)) (congrArg TLDiagram.matching ht)
    · obtain ⟨j, a, b, hj, -, hab⟩ := exists_comp_eq_diagBasis (R := R) (δ := δ) hx
      have h₀ : (b ▷ of 1 : (of (j + 1) : TLCat R δ) ⟶ of (k + 1)) ≫ jonesWenzlHom δ (k + 1) = 0 :=
        comp_jonesWenzlHom_eq_zero h (Nat.add_lt_add_right hj 1) _
      rw [← hab, comp_whiskerRight, Category.assoc]
      exact (congrArg (a ▷ of 1 ≫ ·) h₀).trans Limits.comp_zero ▸ Submodule.zero_mem _

/-- Up to half-diagrams ending in a defect, an endomorphism inserted before the last cap acts by its
coefficient at the identity. -/
private theorem comp_whiskerRight_comp_cap_sub_mem
    (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) (x : (of n : TLCat R δ) ⟶ of (k + 2))
    (g : (of (k + 2) : TLCat R δ) ⟶ of (k + 2)) :
    ((x ≫ g) ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
        jonesWenzlHom δ (k + 1) -
      idCoeff g • (x ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
        jonesWenzlHom δ (k + 1)) : (of (n + 1) : TLCat R δ) ⟶ _) ∈ defectSpan R δ n k := by
  induction g using hom_induction with
  | zero => simp [idCoeff]
  | add f g hf hg =>
    convert add_mem hf hg using 1
    simp only [idCoeff, coeff_add, add_apply, add_smul, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
    abel
  | smul r f hf =>
    convert Submodule.smul_mem _ r hf using 1
    simp only [idCoeff_smul, mul_smul, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, smul_sub]
  | basis y =>
    by_cases hy : (⟨y, 0⟩ : TLDiagram (k + 2) (k + 2)).through = k + 2
    · obtain rfl : y = PlanarMatching.nested (k + 2) :=
        TLDiagram.matching_eq_nested_of_through_eq (D := ⟨y, 0⟩) hy
      have hid : idCoeff (𝟙 (of (k + 2) : TLCat R δ)) = 1 := by simp [idCoeff]
      rw [← id_eq_diagBasis (of (k + 2)), hid, one_smul, Category.comp_id, sub_self]
      exact Submodule.zero_mem _
    · obtain ⟨j, a, b, hj, hjk, hab⟩ := exists_comp_eq_diagBasis (R := R) (δ := δ) hy
      have h₀ : idCoeff (diagBasis (of (k + 2) : TLCat R δ) (of (k + 2)) y) = 0 := by
        rw [diagBasis_eq_linearize_map]
        exact (idCoeff_linearize_map _).trans (ite_eq_right hy)
      rw [h₀, zero_smul, sub_zero, ← hab]
      have e : ((x ≫ a ≫ b) ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
          jonesWenzlHom δ (k + 1) : (of (n + 1) : TLCat R δ) ⟶ _) = (x ≫ a) ▷ of 1 ≫
            b ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
              jonesWenzlHom δ (k + 1) := by
        rw [← Category.assoc x, comp_whiskerRight]
        exact Category.assoc _ _ _
      let c : (of (j + 1) : TLCat R δ) ⟶ of (k + 1) :=
        b ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1))
      have hc : (b ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
          jonesWenzlHom δ (k + 1) : (of (j + 1) : TLCat R δ) ⟶ _) =
          c ≫ jonesWenzlHom δ (k + 1) := (Category.assoc _ _ _).symm
      obtain hlt | rfl : j < k ∨ j = k := by grind
      · have h₁ := hc.trans (comp_jonesWenzlHom_eq_zero h (by omega) c)
        refine (congrArg (· ∈ defectSpan R δ n k) (e.trans
          ((congrArg ((x ≫ a) ▷ of 1 ≫ ·) h₁).trans Limits.comp_zero))).mpr ?_
        exact Submodule.zero_mem _
      · have h₁ := hc.trans (comp_jonesWenzlHom_eq_idCoeff h c)
        refine (congrArg (· ∈ defectSpan R δ n j) (e.trans
          ((congrArg ((x ≫ a) ▷ of 1 ≫ ·) h₁).trans (Linear.comp_smul _ _ _ _ _ _)))).mpr ?_
        exact Submodule.smul_mem _ _ (whiskerRight_comp_mem_defectSpan h (x ≫ a))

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
        halfHom δ t.addArc ≫ jonesWenzlHom δ (k + 1) := by
    refine (Submodule.mem_span_range_iff_exists_fun R).1 ?_
    have hmem := comp_whiskerRight_comp_cap_sub_mem h (halfHom δ t) (jonesWenzlHom δ (k + 2))
    rw [idCoeff_jonesWenzlHom, one_smul] at hmem
    have e₁ : fusionCap δ (k + 1) = jonesWenzlHom δ (k + 2) ▷ of 1 ≫
        (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫ jonesWenzlHom δ (k + 1) := by
      rw [← fusionCap_comp_jonesWenzlHom h, fusionCap_def]
      exact Category.assoc _ _ _
    have e₂ : halfHom δ t ▷ of 1 ≫ fusionCap δ (k + 1) =
        (halfHom δ t ≫ jonesWenzlHom δ (k + 2)) ▷ of 1 ≫
          (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫
            jonesWenzlHom δ (k + 1) := by
      rw [e₁, comp_whiskerRight]
      exact (Category.assoc _ _ _).symm
    have e₃ : halfHom δ t.addArc ≫ jonesWenzlHom δ (k + 1) = halfHom δ t ▷ of 1 ≫
        (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫ jonesWenzlHom δ (k + 1) := by
      rw [halfHom_addArc]
      exact Category.assoc _ _ _
    rw [e₂, e₃]
    exact hmem
  choose C hC using key
  refine ⟨Matrix.of fun s t ↦ C t s, fun i ↦ ?_⟩
  rw [Fintype.sum_sum_type]
  obtain s | t := i
  · simp [newVector, HalfDiagram.branchSucc, Matrix.one_apply, halfHom_addDefect]
  · have := hC t
    simp only [newVector, HalfDiagram.branchSucc, Sum.elim_inr, Sum.elim_inl,
      Equiv.ofBijective_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, halfHom_addDefect]
    rw [this, sub_add_cancel]

/-! ### The Gram matrix of the new vectors -/

/-- Inserting an endomorphism into the partial trace of the Jones–Wenzl projection multiplies it by
the coefficient at the identity. -/
private theorem fusionCup_comp_whiskerRight (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j))
    (g : (of (k + 1) : TLCat R δ) ⟶ of (k + 1)) :
    fusionCup δ k ≫ g ▷ of 1 = idCoeff g • fusionCup δ k := by
  rw [fusionCup_def, Category.assoc, ← comp_whiskerRight, jonesWenzlHom_comp_eq_idCoeff h,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

private theorem idCoeff_whiskerRight (h : ∀ j ∈ Finset.Icc 1 k, IsUnit (qInt R δ j))
    (g : (of k : TLCat R δ) ⟶ of k) :
    idCoeff (g ▷ of 1 : (of (k + 1) : TLCat R δ) ⟶ of (k + 1)) = idCoeff g := by
  have hf := jonesWenzlHom_comp_jonesWenzlHom_whiskerRight h
  have h₁ : jonesWenzlHom δ (k + 1) ≫ (g ▷ of 1 : (of (k + 1) : TLCat R δ) ⟶ of (k + 1)) =
      idCoeff g • jonesWenzlHom δ (k + 1) := by
    conv_lhs => rw [← hf]
    conv_rhs => rw [← hf]
    rw [Category.assoc]
    refine (congrArg (jonesWenzlHom δ (k + 1) ≫ ·) ((comp_whiskerRight _ _ (of 1)).symm.trans
      ((congrArg (· ▷ of 1) (jonesWenzlHom_comp_eq_idCoeff h g)).trans
        (MonoidalLinear.smul_whiskerRight _ _ _)))).trans ?_
    exact Linear.comp_smul _ _ _ _ _ _
  have h₂ := congrArg idCoeff h₁
  rwa [idCoeff_comp, idCoeff_smul, idCoeff_jonesWenzlHom, one_mul, mul_one] at h₂

/-- The form of two morphisms with a straight strand on the right, followed by `p` and `q`. -/
private theorem closureForm_whiskerRight_comp {j l : ℕ} (x : (of n : TLCat R δ) ⟶ of j)
    (y : (of n : TLCat R δ) ⟶ of l) (p : (of j ⊗ of 1 : TLCat R δ) ⟶ of k)
    (q : (of l ⊗ of 1 : TLCat R δ) ⟶ of k) :
    closureForm R δ (n + 1) k (x ▷ of 1 ≫ p) (y ▷ of 1 ≫ q) =
      idCoeff (dagger q ≫ (dagger y ≫ x) ▷ of 1 ≫ p) := by
  rw [closureForm_apply]
  refine congrArg idCoeff ?_
  rw [comp_whiskerRight, ← DaggerMonoidalCategory.dagger_whiskerRight, Category.assoc]
  exact (congrArg (· ≫ x ▷ of 1 ≫ p) (dagger_comp (y ▷ of 1) q)).trans (Category.assoc _ _ _)

private theorem closureForm_newVector (h : ∀ j ∈ Finset.Icc 1 (k + 2), IsUnit (qInt R δ j)) :
    Matrix.of (fun i j ↦ closureForm R δ (n + 1) (k + 1) (newVector i) (newVector j)) =
      Matrix.fromBlocks (halfGram δ n k) 0 0
        ((qInt R δ (k + 3) * Ring.inverse (qInt R δ (k + 2))) • halfGram δ n (k + 2)) := by
  have hk₁ : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j) := isUnit_qInt_of_le (by omega) h
  ext (s | t) (s' | t')
  · -- Two half-diagrams ending in a defect.
    refine (closureForm_comp_jonesWenzlHom hk₁ _ _).trans ?_
    rw [Matrix.fromBlocks_apply₁₁, halfGram_eq_closureForm, closureForm_apply, closureForm_apply]
    refine Eq.trans ?_ (idCoeff_whiskerRight (isUnit_qInt_of_le (by omega) h) _)
    exact congrArg idCoeff ((congrArg (· ≫ halfHom δ s ▷ of 1)
      (DaggerMonoidalCategory.dagger_whiskerRight _ _)).trans (comp_whiskerRight _ _ _).symm)
  · -- A half-diagram ending in a defect and one with the projection inserted.
    refine (closureForm_whiskerRight_comp _ _ _ _).trans ?_
    have h₀ : fusionCup δ (k + 1) ≫ (dagger (halfHom δ t') ≫ halfHom δ s) ▷ of 1 = 0 := by
      rw [fusionCup_def, Category.assoc, ← comp_whiskerRight,
        jonesWenzlHom_comp_eq_zero h (by omega), MonoidalPreadditive.zero_whiskerRight,
        Limits.comp_zero]
    rw [dagger_fusionCap h, ← Category.assoc, h₀, Limits.zero_comp]
    simp [idCoeff]
  · -- The same two in the other order.
    refine (closureForm_whiskerRight_comp _ _ _ _).trans ?_
    have h₀ : (dagger (halfHom δ s') ≫ halfHom δ t) ▷ of 1 ≫ fusionCap δ (k + 1) = 0 := by
      rw [fusionCap_def, ← Category.assoc, ← comp_whiskerRight,
        comp_jonesWenzlHom_eq_zero h (by omega), MonoidalPreadditive.zero_whiskerRight,
        Limits.zero_comp]
    rw [h₀, Limits.comp_zero]
    simp [idCoeff]
  · -- Two half-diagrams with the projection inserted.
    refine (closureForm_whiskerRight_comp _ _ _ _).trans ?_
    rw [dagger_fusionCap h, ← Category.assoc, fusionCup_comp_whiskerRight h, Linear.smul_comp,
      fusionCup_comp_fusionCap h, idCoeff_smul, idCoeff_smul, idCoeff_jonesWenzlHom,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, halfGram_eq_closureForm, closureForm_apply,
      smul_eq_mul, mul_one, mul_comm]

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
    halfGram_eq_closureForm, HalfDiagram.branchZero, Equiv.ofBijective_apply,
    Equiv.ofBijective_apply, halfHom_addArc, halfHom_addArc]
  refine (closureForm_whiskerRight_comp _ _ _ _).trans ?_
  rw [closureForm_apply, end_one_eq_smul_id (dagger (halfHom δ u) ≫ halfHom δ t)]
  have hd : dagger (of 0 ◁ cap : (of 2 : TLCat R δ) ⟶ of 0) = of 0 ◁ cup :=
    (DaggerMonoidalCategory.dagger_whiskerLeft _ cap).trans (congrArg (of 0 ◁ ·) dagger_cap)
  have hc : idCoeff ((of 0 ◁ cup : (of 0 : TLCat R δ) ⟶ of 2) ≫ of 0 ◁ cap) = δ := by
    rw [whiskerLeft_cup_comp_whiskerLeft_cap, idCoeff_smul]
    simp [idCoeff]
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, hd, Linear.comp_smul,
    idCoeff_smul]
  refine (congrArg (_ * idCoeff ·) (congrArg (of 0 ◁ cup ≫ ·) (Category.id_comp _))).trans ?_
  rw [hc, mul_comm, ← end_one_eq_smul_id]
  rfl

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
    rw [Matrix.of_apply, closureForm_comp_jonesWenzlHom hk₁, Matrix.submatrix_apply,
      halfGram_eq_closureForm]
  -- The change of basis is unitriangular.
  have hW : (closureForm R δ (n + 1) (k + 1)).gramDet newVector =
      (halfGram δ (n + 1) (k + 1)).det := by
    rw [funext hC, LinearMap.BilinForm.gramDet_sum_smul, hV, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_one, one_mul, map_one, one_pow, one_mul]
  rw [← hW, LinearMap.BilinForm.gramDet_def, closureForm_newVector h, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, card_halfDiagram]

end TLCat

namespace TLAlg

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- The Gram matrix of the cell with `k` through strands is the matrix of the cell form on
half-diagrams. -/
theorem gramMatrix_cellularBasis_eq_halfGram (k : Fin (n + 1)) :
    (cellularBasis R δ n).gramMatrix k = TLCat.halfGram δ n k := by
  ext t u
  rw [gramMatrix_cellularBasis, TLCat.halfGram_apply]

end TLAlg

end TauCeti
