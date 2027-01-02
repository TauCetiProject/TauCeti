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
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.ClebschGordan
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Coefficients
import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.DragRight
import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
import TauCeti.QuantumGroups.QuantumInteger.Indeterminate
import Mathlib.RingTheory.Localization.FractionRing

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

With the denominator cleared, this is an identity between integral polynomials in the loop value, so
it holds over every commutative ring, and with the quotient as soon as `[k + 2]` is a unit.

Without defects only the second kind occurs, and `det G_(n+1,0) = δ ^ halfCount n 1 * det G_(n,1)`.

The objects `of a ⊗ of b` and `of (a + b)` agree by definition (`TauCeti.TLCat.tensorObj_of`), but
they occur in the types of the morphisms, so rewriting does not identify them. Where a composite
passes through both forms, lemmas are therefore applied as terms. To keep these places few, the
morphisms on `n + 1` points are typed with source `of n ⊗ of 1`, and the last cap followed by the
projection is one private definition.

## Main definitions

* `TauCeti.TLCat.halfGram δ n k`: the matrix of the cell form in the basis of half-diagrams, for all
  natural numbers `n` and `k`. For `k ≤ n` it is the Gram matrix of the cellular basis
  (`TauCeti.TLAlg.gramMatrix_cellularBasis_eq_halfGram`), and for `n < k` it is empty.

## Main results

* `TauCeti.TLCat.det_halfGram_succ_zero`: the recursion for half-diagrams without defects.
* `TauCeti.TLCat.qInt_pow_mul_det_halfGram_succ_succ`: the recursion for half-diagrams with
  defects, with its denominator cleared, over every commutative ring.
* `TauCeti.TLCat.det_halfGram_succ_succ`: the recursion for half-diagrams with defects, solved for
  the larger determinant, when `[k + 2]` is a unit.
* `TauCeti.TLCat.det_halfGram_self`, `TauCeti.TLCat.det_halfGram_of_lt`,
  `TauCeti.TLCat.det_halfGram_of_odd`: the determinant is `1` for `n` defects on `n` points, and
  when there are no half-diagrams.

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

/-- The cell form on the half-diagram all of whose points are defects is `1`. -/
@[simp]
theorem halfGram_self_apply (s t : HalfDiagram n n) : halfGram δ n n s t = 1 := by
  have h := TLAlg.gramMatrix_cellularBasis_last δ s t
  rw [TLAlg.gramMatrix_cellularBasis_eq_halfGram] at h
  exact h

-- Not a `simp` lemma: `simp` combines `Matrix.det_unique` with `halfGram_self_apply`.
variable (δ) in
/-- The Gram determinant with as many defects as points is `1`. -/
theorem det_halfGram_self (n : ℕ) : (halfGram δ n n).det = 1 := by
  simp

private theorem det_halfGram_of_halfCount_eq_zero (h : halfCount n k = 0) :
    (halfGram δ n k).det = 1 := by
  have : IsEmpty (HalfDiagram n k) := Fintype.card_eq_zero_iff.mp ((card_halfDiagram n k).trans h)
  exact Matrix.det_isEmpty

variable (δ) in
/-- With more defects than points there are no half-diagrams, and the Gram determinant is `1`. -/
theorem det_halfGram_of_lt (h : n < k) : (halfGram δ n k).det = 1 :=
  det_halfGram_of_halfCount_eq_zero (halfCount_eq_zero_of_lt h)

variable (δ) in
/-- When the numbers of points and of defects have different parities there are no half-diagrams,
and the Gram determinant is `1`. -/
theorem det_halfGram_of_odd (h : Odd (n + k)) : (halfGram δ n k).det = 1 :=
  det_halfGram_of_halfCount_eq_zero (halfCount_eq_zero_of_odd h)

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
  -- The right side is over `of n ⊗ of 1` and `of k ⊗ of 1`, see the module docstring.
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

variable (δ k) in
/-- The cap on the last two points followed by the Jones–Wenzl projection, as a morphism from
`of (k + 2) ⊗ of 1`. -/
private noncomputable def capProj : (of (k + 2) ⊗ of 1 : TLCat R δ) ⟶ of (k + 1) :=
  (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)) ≫ jonesWenzlHom δ (k + 1)

-- The cap in `capProj` has source `of (k + 1) ⊗ of 2`, and its other factors live on
-- `of (k + 2) ⊗ of 1`. Both are `of (k + 3)` by definition, see the module docstring. So
-- associativity is applied as a term in the next three lemmas.
private theorem halfHom_lastArcEquiv_symm_comp (t : HalfDiagram n (k + 2)) :
    halfHom δ ((HalfDiagram.lastArcEquiv n (k + 1)).symm t).val ≫ jonesWenzlHom δ (k + 1) =
      halfHom δ t ▷ of 1 ≫ capProj δ k := by
  rw [halfHom_lastArcEquiv_symm]
  exact Category.assoc _ _ _

private theorem jonesWenzlHom_whiskerRight_comp_capProj
    (h : ∀ j ∈ Finset.Icc 1 k, IsUnit (qInt R δ j)) :
    jonesWenzlHom δ (k + 2) ▷ of 1 ≫ capProj δ k = fusionCap δ (k + 1) := by
  rw [← fusionCap_comp_jonesWenzlHom (n := k + 1) h, fusionCap_def]
  exact (Category.assoc _ _ _).symm

/-- A morphism to `k + 2` points next to a straight strand, followed by `capProj`, is a morphism to
`k + 1` points followed by the Jones–Wenzl projection. -/
private theorem exists_whiskerRight_comp_capProj_eq {j : ℕ} (b : (of j : TLCat R δ) ⟶ of (k + 2)) :
    ∃ c : (of (j + 1) : TLCat R δ) ⟶ of (k + 1),
      b ▷ of 1 ≫ capProj δ k = c ≫ jonesWenzlHom δ (k + 1) :=
  ⟨b ▷ of 1 ≫ (of (k + 1) ◁ cap : (of (k + 3) : TLCat R δ) ⟶ of (k + 1)),
    (Category.assoc _ _ _).symm⟩

/-! ### The change of basis -/

variable (R δ n k) in
/-- The span of the half-diagrams ending in a defect, followed by the Jones–Wenzl projection. -/
private noncomputable def defectSpan : Submodule R ((of n ⊗ of 1 : TLCat R δ) ⟶ of (k + 1)) :=
  Submodule.span R (Set.range fun t : HalfDiagram n k ↦
    halfHom δ t ▷ of 1 ≫ jonesWenzlHom δ (k + 1))

private theorem whiskerRight_comp_mem_defectSpan
    (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) (g : (of n : TLCat R δ) ⟶ of k) :
    g ▷ of 1 ≫ jonesWenzlHom δ (k + 1) ∈ defectSpan R δ n k := by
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
    · obtain ⟨B, hB⟩ := TLDiagram.exists_eq_mk_glue_id_of_through_eq hx
      obtain rfl : x = B.glue (HalfDiagram.id k) := congrArg TLDiagram.matching hB
      exact Submodule.subset_span ⟨B, rfl⟩
    · -- The diagram factors through its through strands, of which there are fewer than `k`.
      let D : TLDiagram n k := ⟨x, 0⟩
      let b : (of D.through : TLCat R δ) ⟶ of k :=
        diagBasis _ _ ((HalfDiagram.id D.through).glue D.topHalf)
      have hab : diagBasis (of n) (of D.through) (D.bottomHalf.glue (HalfDiagram.id D.through)) ≫
          b = diagBasis (of n) (of k) x := by
        rw [diagBasis_glue_id_comp_diagBasis_id_glue, TLDiagram.glue_bottomHalf_topHalf]
      have h₀ : b ▷ of 1 ≫ jonesWenzlHom δ (k + 1) = 0 :=
        comp_jonesWenzlHom_eq_zero h
          (Nat.add_lt_add_right (lt_of_le_of_ne D.through_le_top hx) 1)
          (b ▷ of 1 : (of (D.through + 1) : TLCat R δ) ⟶ of (k + 1))
      rw [← hab, comp_whiskerRight, Category.assoc, h₀, Limits.comp_zero]
      exact Submodule.zero_mem _

/-- A morphism that factors through fewer than `k + 2` points, followed by the last cap and by the
Jones–Wenzl projection, is a combination of half-diagrams ending in a defect. -/
private theorem comp_whiskerRight_comp_capProj_mem
    (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) {j : ℕ} (hj : j < k + 2)
    (y : (of n : TLCat R δ) ⟶ of j) (b : (of j : TLCat R δ) ⟶ of (k + 2)) :
    (y ≫ b) ▷ of 1 ≫ capProj δ k ∈ defectSpan R δ n k := by
  rw [comp_whiskerRight, Category.assoc]
  obtain ⟨c, hc⟩ := exists_whiskerRight_comp_capProj_eq b
  obtain hlt | rfl | rfl : j < k ∨ j = k ∨ j = k + 1 := by omega
  · have h₀ : b ▷ of 1 ≫ capProj δ k = 0 := hc.trans (comp_jonesWenzlHom_eq_zero h (by omega) c)
    rw [h₀, Limits.comp_zero]
    exact Submodule.zero_mem _
  · have h₀ : b ▷ of 1 ≫ capProj δ j =
        c.coeff (PlanarMatching.nested (j + 1)) • jonesWenzlHom δ (j + 1) :=
      hc.trans (comp_jonesWenzlHom_eq_coeff_smul h c)
    rw [h₀, Linear.comp_smul]
    exact Submodule.smul_mem _ _ (whiskerRight_comp_mem_defectSpan h y)
  · -- There is no nonzero morphism from `k + 1` to `k + 2` points.
    have hb : b = 0 := hom_eq_zero_of_not_even (by simp only [Nat.even_iff]; omega) b
    rw [hb, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
    exact Submodule.zero_mem _

/-- Up to half-diagrams ending in a defect, an endomorphism inserted before the last cap acts by its
coefficient at the identity. -/
private theorem comp_whiskerRight_comp_capProj_sub_mem
    (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) (x : (of n : TLCat R δ) ⟶ of (k + 2))
    (g : (of (k + 2) : TLCat R δ) ⟶ of (k + 2)) :
    (x ≫ g) ▷ of 1 ≫ capProj δ k -
      g.coeff (PlanarMatching.nested (k + 2)) • (x ▷ of 1 ≫ capProj δ k) ∈
        defectSpan R δ n k := by
  let L : ((of (k + 2) : TLCat R δ) ⟶ of (k + 2)) →ₗ[R] ((of n ⊗ of 1 : TLCat R δ) ⟶ of (k + 1)) :=
    { toFun g := (x ≫ g) ▷ of 1 ≫ capProj δ k
      map_add' f g := by
        rw [Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
      map_smul' r g := by
        rw [Linear.comp_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          RingHom.id_apply] }
  have hle := (ObjectProperty.factorIdeal_hom_le_iff (P := fun Z : TLCat R δ ↦ Z.as < k + 2)
    (S := (defectSpan R δ n k).toAddSubgroup.comap L.toAddMonoidHom)).2 fun {Z} hZ i p ↦ by
      have := comp_whiskerRight_comp_capProj_mem h hZ (x ≫ i) p
      rw [Category.assoc] at this
      exact this
  have hmem : L (g - g.coeff (PlanarMatching.nested (k + 2)) • 𝟙 _) ∈ defectSpan R δ n k :=
    hle (sub_coeff_nested_smul_id_mem_factorIdeal g)
  have he : L (𝟙 _) = x ▷ of 1 ≫ capProj δ k :=
    congrArg (fun y : (of n : TLCat R δ) ⟶ of (k + 2) ↦ y ▷ of 1 ≫ capProj δ k)
      (Category.comp_id x)
  rw [map_sub, map_smul, he] at hmem
  exact hmem

/-- The half-diagrams on `n + 1` points with `k + 1` defects, followed by the Jones–Wenzl projection
`f_(k+1)`. -/
private noncomputable def branchVector :
    HalfDiagram n k ⊕ HalfDiagram n (k + 2) → ((of n ⊗ of 1 : TLCat R δ) ⟶ of (k + 1)) :=
  Sum.elim (fun s ↦ halfHom δ s ▷ of 1 ≫ jonesWenzlHom δ (k + 1))
    fun t ↦ halfHom δ t ▷ of 1 ≫ capProj δ k

/-- The half-diagrams on `n + 1` points, by their last point: those ending in a defect are followed
by the Jones–Wenzl projection `f_(k+1)`, and in the others `f_(k+2)` is inserted before the last
cap. -/
private noncomputable def newVector :
    HalfDiagram n k ⊕ HalfDiagram n (k + 2) → ((of n ⊗ of 1 : TLCat R δ) ⟶ of (k + 1)) :=
  Sum.elim (fun s ↦ halfHom δ s ▷ of 1 ≫ jonesWenzlHom δ (k + 1))
    fun t ↦ halfHom δ t ▷ of 1 ≫ fusionCap δ (k + 1)

private theorem branchVector_eq (i : HalfDiagram n k ⊕ HalfDiagram n (k + 2)) :
    branchVector i = (halfHom δ (HalfDiagram.branchSucc n k i) ≫ jonesWenzlHom δ (k + 1) :
      (of (n + 1) : TLCat R δ) ⟶ of (k + 1)) := by
  obtain s | t := i
  · rw [HalfDiagram.branchSucc_inl, halfHom_lastDefectEquiv_symm]
    rfl
  · rw [HalfDiagram.branchSucc_inr, halfHom_lastArcEquiv_symm_comp]
    rfl

private theorem closureForm_branchVector (i j : HalfDiagram n k ⊕ HalfDiagram n (k + 2)) :
    closureForm R δ (n + 1) (k + 1) (branchVector i) (branchVector j) =
      halfGram δ (n + 1) (k + 1) (HalfDiagram.branchSucc n k i)
        (HalfDiagram.branchSucc n k j) := by
  rw [branchVector_eq i, branchVector_eq j, closureForm_comp_jonesWenzlHom,
    halfGram_eq_closureForm]

private theorem exists_newVector_eq_sum (h : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j)) :
    ∃ C : Matrix (HalfDiagram n k) (HalfDiagram n (k + 2)) R, ∀ i,
      newVector (δ := δ) i = ∑ j, Matrix.fromBlocks 1 C 0 1 j i • branchVector j := by
  have key (t : HalfDiagram n (k + 2)) : ∃ c : HalfDiagram n k → R,
      ∑ s, c s • (halfHom δ s ▷ of 1 ≫ jonesWenzlHom δ (k + 1)) =
        halfHom δ t ▷ of 1 ≫ fusionCap δ (k + 1) - halfHom δ t ▷ of 1 ≫ capProj δ k := by
    refine (Submodule.mem_span_range_iff_exists_fun R).1 ?_
    have hmem := comp_whiskerRight_comp_capProj_sub_mem h (halfHom δ t) (jonesWenzlHom δ (k + 2))
    rw [coeff_jonesWenzlHom_nested, one_smul, comp_whiskerRight, Category.assoc,
      jonesWenzlHom_whiskerRight_comp_capProj (isUnit_qInt_of_le k.le_succ h)] at hmem
    exact hmem
  choose C hC using key
  refine ⟨Matrix.of fun s t ↦ C t s, fun i ↦ ?_⟩
  rw [Fintype.sum_sum_type]
  obtain s | t := i
  · simp [newVector, branchVector, Matrix.one_apply]
  · have := hC t
    simp only [newVector, branchVector, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [this, sub_add_cancel]

/-! ### The Gram matrix of the new vectors -/

/-- The form of two morphisms with a straight strand on the right, followed by `p` and `q`. -/
private theorem closureForm_whiskerRight_comp {j l : ℕ} (x : (of n : TLCat R δ) ⟶ of j)
    (y : (of n : TLCat R δ) ⟶ of l) (p : (of j ⊗ of 1 : TLCat R δ) ⟶ of k)
    (q : (of l ⊗ of 1 : TLCat R δ) ⟶ of k) :
    closureForm R δ (n + 1) k (x ▷ of 1 ≫ p) (y ▷ of 1 ≫ q) =
      (dagger q ≫ (dagger y ≫ x) ▷ of 1 ≫ p).coeff (PlanarMatching.nested k) := by
  rw [closureForm_apply]
  refine congrArg (fun g : (of k : TLCat R δ) ⟶ of k ↦ g.coeff (PlanarMatching.nested k)) ?_
  rw [comp_whiskerRight, ← DaggerMonoidalCategory.dagger_whiskerRight, Category.assoc]
  -- The form is over `of (n + 1)`, and the whiskered morphisms are over `of n ⊗ of 1`.
  exact (congrArg (· ≫ x ▷ of 1 ≫ p) (dagger_comp (y ▷ of 1) q)).trans (Category.assoc _ _ _)

private theorem closureForm_newVector (h : ∀ j ∈ Finset.Icc 1 (k + 2), IsUnit (qInt R δ j)) :
    Matrix.of (fun i j ↦ closureForm R δ (n + 1) (k + 1) (newVector i) (newVector j)) =
      Matrix.fromBlocks (halfGram δ n k) 0 0
        ((qInt R δ (k + 3) * Ring.inverse (qInt R δ (k + 2))) • halfGram δ n (k + 2)) := by
  ext (s | t) (s' | t')
  · -- Two half-diagrams ending in a defect.
    refine (closureForm_branchVector (.inl s) (.inl s')).trans ?_
    rw [HalfDiagram.branchSucc_inl, HalfDiagram.branchSucc_inl, halfGram_lastDefectEquiv_symm,
      Matrix.fromBlocks_apply₁₁]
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
/-- **The recursion for the Gram determinants without defects**:
`det G_(n+1,0) = δ ^ halfCount n 1 * det G_(n,1)`, at every loop value. -/
theorem det_halfGram_succ_zero (n : ℕ) :
    (halfGram δ (n + 1) 0).det = δ ^ halfCount n 1 * (halfGram δ n 1).det := by
  -- Joining the defect of both half-diagrams to a new last point closes one more circle.
  rw [← Matrix.det_submatrix_equiv_self (HalfDiagram.branchZero n), ← card_halfDiagram,
    ← Matrix.det_smul]
  congr 1
  ext t u
  rw [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, halfGram_eq_closureForm,
    halfGram_eq_closureForm, HalfDiagram.branchZero_apply, HalfDiagram.branchZero_apply,
    halfHom_lastArcEquiv_symm, halfHom_lastArcEquiv_symm]
  refine (closureForm_whiskerRight_comp _ _ _ _).trans ?_
  rw [closureForm_apply, end_one_eq_smul_id (dagger (halfHom δ u) ≫ halfHom δ t)]
  have hd : dagger (of 0 ◁ cap : (of 2 : TLCat R δ) ⟶ of 0) = of 0 ◁ cup := dagger_whiskerLeft_cap 0
  have hc : ((of 0 ◁ cup : (of 0 : TLCat R δ) ⟶ of 2) ≫ of 0 ◁ cap).coeff
      (PlanarMatching.nested 0) = δ := by
    rw [whiskerLeft_cup_comp_whiskerLeft_cap]
    simp
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, hd, Linear.comp_smul,
    coeff_smul, smul_apply, smul_eq_mul]
  -- The identity is over `of 1 ⊗ of 1`, and the cup and the cap are over `of 2`.
  refine (congrArg (fun g : (of 0 : TLCat R δ) ⟶ of 0 ↦
    _ * g.coeff (PlanarMatching.nested 0))
    (congrArg (of 0 ◁ cup ≫ ·) (Category.id_comp _))).trans ?_
  rw [hc, mul_comm, ← end_one_eq_smul_id]

/-- The recursion for the Gram determinants with defects, when `[1], …, [k + 2]` are units, so that
the Jones–Wenzl projection on `k + 2` strands exists. It is the step from which
`det_halfGram_succ_succ` is proved, where only `[k + 2]` is assumed to be a unit. -/
private theorem det_halfGram_succ_succ_of_forall_isUnit (n : ℕ)
    (h : ∀ j ∈ Finset.Icc 1 (k + 2), IsUnit (qInt R δ j)) :
    (halfGram δ (n + 1) (k + 1)).det = (halfGram δ n k).det *
      ((qInt R δ (k + 3) * Ring.inverse (qInt R δ (k + 2))) ^ halfCount n (k + 2) *
        (halfGram δ n (k + 2)).det) := by
  have hk₁ : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (qInt R δ j) := isUnit_qInt_of_le (by omega) h
  obtain ⟨C, hC⟩ := exists_newVector_eq_sum (n := n) hk₁
  have hV : (closureForm R δ (n + 1) (k + 1)).gramDet branchVector =
      (halfGram δ (n + 1) (k + 1)).det := by
    rw [LinearMap.BilinForm.gramDet_def,
      ← Matrix.det_submatrix_equiv_self (HalfDiagram.branchSucc n k) (halfGram δ (n + 1) (k + 1))]
    congr 1
    ext i j
    rw [Matrix.of_apply, closureForm_branchVector, Matrix.submatrix_apply]
  -- The change of basis is unitriangular.
  have hW : (closureForm R δ (n + 1) (k + 1)).gramDet newVector =
      (halfGram δ (n + 1) (k + 1)).det := by
    rw [funext hC]
    refine (LinearMap.BilinForm.gramDet_sum_smul _ _ _).trans ?_
    rw [hV, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul, map_one,
      one_pow, one_mul]
  rw [← hW, LinearMap.BilinForm.gramDet_def, closureForm_newVector h, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, card_halfDiagram]

section

open Polynomial

/-- The recursion for the Gram determinants with defects at the indeterminate loop value. It is read
in the field of fractions of `ℤ[X]`, where no `[j]` with `1 ≤ j` vanishes. -/
private theorem qInt_pow_mul_det_halfGram_X (n k : ℕ) :
    qInt ℤ[X] X (k + 2) ^ halfCount n (k + 2) * (halfGram (X : ℤ[X]) (n + 1) (k + 1)).det =
      qInt ℤ[X] X (k + 3) ^ halfCount n (k + 2) *
        ((halfGram (X : ℤ[X]) n k).det * (halfGram (X : ℤ[X]) n (k + 2)).det) := by
  let φ := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hφ : Function.Injective φ := IsFractionRing.injective ℤ[X] (FractionRing ℤ[X])
  have hu {j : ℕ} (hj : j ≠ 0) : IsUnit (qInt (FractionRing ℤ[X]) (φ X) j) := by
    rw [← RingHom.map_qInt, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff φ hφ).mpr (qInt_X_ne_zero ℤ hj)
  have h := det_halfGram_succ_succ_of_forall_isUnit (δ := φ X) n (k := k) fun j hj ↦
    hu (by have := (Finset.mem_Icc.mp hj).1; omega)
  refine hφ ?_
  simp only [map_mul, map_pow, RingHom.map_qInt, RingHom.map_det, RingHom.mapMatrix_apply,
    map_halfGram]
  refine ((Ring.inverse_pow_mul_eq_iff_eq_mul _ _ (hu (by omega))).1 (Eq.trans ?_ h.symm)).symm
  ring

variable (δ) in
/-- **The recursion for the Gram determinants with defects**, with its denominator cleared:
`[k+2] ^ m * det G_(n+1,k+1) = [k+3] ^ m * (det G_(n,k) * det G_(n,k+2))` with
`m = halfCount n (k + 2)`, at every loop value. -/
theorem qInt_pow_mul_det_halfGram_succ_succ (n k : ℕ) :
    qInt R δ (k + 2) ^ halfCount n (k + 2) * (halfGram δ (n + 1) (k + 1)).det =
      qInt R δ (k + 3) ^ halfCount n (k + 2) *
        ((halfGram δ n k).det * (halfGram δ n (k + 2)).det) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ[X] →+* R, φ X = δ := ⟨eval₂RingHom (Int.castRingHom R) δ, by simp⟩
  simpa only [map_mul, map_pow, RingHom.map_qInt, RingHom.map_det, RingHom.mapMatrix_apply,
    map_halfGram, hφ] using congrArg φ (qInt_pow_mul_det_halfGram_X n k)

end

/-- **The recursion for the Gram determinants with defects**, solved for the larger determinant:
`det G_(n+1,k+1) = det G_(n,k) * ([k+3] / [k+2]) ^ halfCount n (k + 2) * det G_(n,k+2)`, when
`[k + 2]` is a unit. -/
theorem det_halfGram_succ_succ (n : ℕ) (h : IsUnit (qInt R δ (k + 2))) :
    (halfGram δ (n + 1) (k + 1)).det = (halfGram δ n k).det *
      ((qInt R δ (k + 3) * Ring.inverse (qInt R δ (k + 2))) ^ halfCount n (k + 2) *
        (halfGram δ n (k + 2)).det) := by
  rw [← (Ring.inverse_pow_mul_eq_iff_eq_mul _ _ h).2
    (qInt_pow_mul_det_halfGram_succ_succ δ n k).symm]
  ring

end TLCat

end TauCeti
