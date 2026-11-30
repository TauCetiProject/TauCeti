/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.Algebra.Star.MatrixUnits.Basic
import TauCeti.Data.Matrix.Basis

/-!
# Matrix-unit systems and star-algebra homomorphisms

When `κ` and each `n r` are finite and `R` is a nonunital `⋆`-semiring equipped with a compatible
`𝕜`-scalar structure (`Module 𝕜 R`, `IsScalarTower 𝕜 R R`, `SMulCommClass 𝕜 R R`, and
`StarModule 𝕜 R`), multi-block **systems of matrix units** `e : ∀ r : κ, n r → n r → R`
parameterize nonunital `𝕜`-`⋆`-algebra homomorphisms `(∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₙₐ[𝕜] R`
(blocks with `e r i i = 0` may vanish, and the map is injective over a field `𝕜` iff every
nonempty block has `e r i i ≠ 0`). When `R` is a unital `𝕜`-`⋆`-algebra (`Algebra 𝕜 R` and
`StarModule 𝕜 R`), unital systems (`matrixUnitSupport e = 1`, `TauCeti.IsUnitalMatrixUnitSystem`)
parameterize unital `𝕜`-`⋆`-algebra homomorphisms `(∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₐ[𝕜] R`.

## Main results

* `TauCeti.isMatrixUnitSystem_piSingle_matrixSingle`,
  `TauCeti.isUnitalMatrixUnitSystem_piSingle_matrixSingle`,
  `NonUnitalStarAlgHom.isMatrixUnitSystem`, `StarAlgHom.isUnitalMatrixUnitSystem`,
  `NonUnitalStarAlgHom.nonUnitalStarAlgHom_isMatrixUnitSystem`,
  `StarAlgHom.starAlgHom_isUnitalMatrixUnitSystem`,
  `TauCeti.IsMatrixUnitSystem.nonUnitalStarAlgHom`, `TauCeti.IsUnitalMatrixUnitSystem.starAlgHom`,
  `TauCeti.IsMatrixUnitSystem.comp_nonUnitalStarAlgHom`,
  `TauCeti.IsUnitalMatrixUnitSystem.comp_starAlgHom`,
  `TauCeti.IsMatrixUnitSystem.conjStarAlgAut_comp_nonUnitalStarAlgHom`,
  `TauCeti.IsMatrixUnitSystem.conjStarAlgAut_comp_inrNonUnitalStarAlgHom_comp_nonUnitalStarAlgHom`,
  `TauCeti.IsUnitalMatrixUnitSystem.conjStarAlgAut_comp_starAlgHom`,
  `TauCeti.IsMatrixUnitSystem.toSubmodule_range_nonUnitalStarAlgHom`,
  `TauCeti.IsUnitalMatrixUnitSystem.toSubmodule_range_starAlgHom`,
  `TauCeti.IsMatrixUnitSystem.injective_nonUnitalStarAlgHom_iff`,
  `TauCeti.IsUnitalMatrixUnitSystem.injective_starAlgHom_iff`.

## References

* B. Blackadar, *Operator Algebras*, Springer (2006), Proposition II.8.3.23.
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge Univ. Press (1998), Ch. III.
-/

public section

namespace TauCeti

variable {κ : Type*} {n : κ → Type*} {R : Type*} [∀ r, Fintype (n r)]

/-- Standard multi-block matrix units `(r, i, j) ↦ Pi.single r (Matrix.single i j 1)` in
`∀ r : κ, Matrix (n r) (n r) R` form a system of matrix units. -/
theorem isMatrixUnitSystem_piSingle_matrixSingle (R : Type*) [Semiring R] [StarRing R]
    [DecidableEq κ] [∀ r, DecidableEq (n r)] :
    IsMatrixUnitSystem (fun r (i j : n r) ↦ Pi.single r (Matrix.single i j (1 : R)) :
      ∀ r : κ, n r → n r → ∀ s : κ, Matrix (n s) (n s) R) where
  star_eq _ _ _ := by simp [Pi.star_single, Matrix.star_eq_conjTranspose]
  mul_same _ _ _ _ := by rw [← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
  mul_eq_zero_of_ne _ _ {_ _} _ hjk := by simp [← Pi.single_mul, hjk]
  mul_eq_zero_of_block_ne hrs _ _ _ _ := by simp [← Pi.single_mul_left, Pi.single_eq_of_ne hrs]

/-- Standard multi-block matrix units `(r, i, j) ↦ Pi.single r (Matrix.single i j 1)` in
`∀ r : κ, Matrix (n r) (n r) R` form a unital system of matrix units. -/
theorem isUnitalMatrixUnitSystem_piSingle_matrixSingle (R : Type*) [Semiring R] [StarRing R]
    [DecidableEq κ] [∀ r, DecidableEq (n r)] [Fintype κ] :
    IsUnitalMatrixUnitSystem (fun r (i j : n r) ↦ Pi.single r (Matrix.single i j (1 : R)) :
      ∀ r : κ, n r → n r → ∀ s : κ, Matrix (n s) (n s) R) where
  toIsMatrixUnitSystem := isMatrixUnitSystem_piSingle_matrixSingle R
  support_eq_one := by
    funext s; simp only [matrixUnitSupport_def, Pi.one_apply, Finset.sum_apply,
      ← AddMonoidHom.single_apply (f := fun r ↦ Matrix (n r) (n r) R), ← map_sum,
      Matrix.sum_single_one]; simp [AddMonoidHom.single_apply]

section HomExtension

/-- Evaluating a nonunital `𝕜`-`⋆`-algebra homomorphism out of `(∀ r : κ, Matrix (n r) (n r) 𝕜)`
on the standard matrix units yields a system of matrix units. -/
theorem _root_.NonUnitalStarAlgHom.isMatrixUnitSystem {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    [NonUnitalSemiring R] [StarRing R] [Module 𝕜 R] [DecidableEq κ] [∀ r, DecidableEq (n r)]
    (φ : (∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₙₐ[𝕜] R) :
    IsMatrixUnitSystem (fun r (i j : n r) ↦ φ (Pi.single r (Matrix.single i j 1))) :=
  (isMatrixUnitSystem_piSingle_matrixSingle 𝕜).map φ

section
variable [Fintype κ]

namespace IsMatrixUnitSystem

/-- Nonunital `𝕜`-`⋆`-algebra homomorphism `(∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₙₐ[𝕜] R` induced by
a system of matrix units `e`, sending `Pi.single r (Matrix.single i j 1)` to `e r i j`. -/
def nonUnitalStarAlgHom [NonUnitalSemiring R] [StarRing R] {e : ∀ r : κ, n r → n r → R}
    (he : IsMatrixUnitSystem e) (𝕜 : Type*) [CommSemiring 𝕜] [StarRing 𝕜]
    [Module 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [StarModule 𝕜 R] :
    (∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₙₐ[𝕜] R where
  toFun x := ∑ r : κ, ∑ i : n r, ∑ j : n r, x r i j • e r i j
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]
  map_mul' x y := by
    classical
    refine Eq.symm <| calc
      (∑ r : κ, ∑ i : n r, ∑ j : n r, x r i j • e r i j) *
          (∑ s : κ, ∑ k : n s, ∑ l : n s, y s k l • e s k l)
        = ∑ r : κ, ∑ i : n r, ∑ j : n r, ∑ s : κ, ∑ k : n s, ∑ l : n s,
            (x r i j * y s k l) • (e r i j * e s k l) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      _ = ∑ r : κ, ∑ i : n r, ∑ j : n r, ∑ l : n r,
            (x r i j * y r j l) • e r i l := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun s _ hsr ↦ by
            simp [he.mul_eq_zero_of_block_ne hsr.symm]]
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hkj ↦ by
            simp [he.mul_eq_zero_of_ne r i _ hkj.symm]]
          simp [he.mul_same]
      _ = ∑ r : κ, ∑ i : n r, ∑ l : n r, (∑ j : n r, x r i j * y r j l) • e r i l := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_smul]
      _ = ∑ r : κ, ∑ i : n r, ∑ l : n r, (x * y) r i l • e r i l := by
          simp [Pi.mul_apply, Matrix.mul_apply]
  map_star' x := by
    simp only [star_sum, star_smul, he.star_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    simp [Pi.star_apply, Matrix.star_apply]

/-- Unfold `IsMatrixUnitSystem.nonUnitalStarAlgHom`. -/
theorem nonUnitalStarAlgHom_apply [NonUnitalSemiring R] [StarRing R] {e : ∀ r : κ, n r → n r → R}
    (he : IsMatrixUnitSystem e) (𝕜 : Type*) [CommSemiring 𝕜] [StarRing 𝕜]
    [Module 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [StarModule 𝕜 R]
    (x : ∀ r : κ, Matrix (n r) (n r) 𝕜) :
    he.nonUnitalStarAlgHom 𝕜 x = ∑ r : κ, ∑ i : n r, ∑ j : n r, x r i j • e r i j := (rfl)

/-- Evaluating `he.nonUnitalStarAlgHom 𝕜` at a standard matrix unit yields `e r i j`. -/
@[simp] theorem nonUnitalStarAlgHom_piSingle_matrixSingle [NonUnitalSemiring R] [StarRing R]
    {e : ∀ r : κ, n r → n r → R} (he : IsMatrixUnitSystem e)
    (𝕜 : Type*) [CommSemiring 𝕜] [StarRing 𝕜] [Module 𝕜 R] [IsScalarTower 𝕜 R R]
    [SMulCommClass 𝕜 R R] [StarModule 𝕜 R] [DecidableEq κ] [∀ r, DecidableEq (n r)]
    (r : κ) (i j : n r) :
    he.nonUnitalStarAlgHom 𝕜 (Pi.single r (Matrix.single i j 1)) = e r i j := by
  rw [nonUnitalStarAlgHom_apply, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)
    fun s _ hsr ↦ by rw [Pi.single_eq_of_ne hsr]; simp]
  rw [Pi.single_eq_same]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun a _ har ↦ by simp [har.symm]]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun b _ hbr ↦ by simp [hbr.symm]]
  simp

/-- A nonunital `𝕜`-`⋆`-algebra homomorphism from `∀ r, Matrix (n r) (n r) 𝕜` equals
`he.nonUnitalStarAlgHom 𝕜` iff it sends every standard matrix unit to `e r i j`. -/
theorem eq_nonUnitalStarAlgHom_iff [NonUnitalSemiring R] [StarRing R] {e : ∀ r : κ, n r → n r → R}
    (he : IsMatrixUnitSystem e) {𝕜 : Type*} [CommSemiring 𝕜]
    [StarRing 𝕜] [Module 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [StarModule 𝕜 R]
    [DecidableEq κ] [∀ r, DecidableEq (n r)]
    {φ : (∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₙₐ[𝕜] R} :
    φ = he.nonUnitalStarAlgHom 𝕜 ↔ ∀ r i j, φ (Pi.single r (Matrix.single i j 1)) = e r i j :=
  ⟨fun h r i j ↦ h ▸ he.nonUnitalStarAlgHom_piSingle_matrixSingle 𝕜 r i j,
   fun h ↦ NonUnitalStarAlgHom.ext_piSingle_matrixSingle fun r i j ↦
     (h r i j).trans (he.nonUnitalStarAlgHom_piSingle_matrixSingle 𝕜 r i j).symm⟩

/-- Postcomposing `he.nonUnitalStarAlgHom 𝕜` with a nonunital `𝕜`-`⋆`-algebra homomorphism `φ`
yields the homomorphism induced by the mapped matrix-unit system `fun r i j ↦ φ (e r i j)`. -/
theorem comp_nonUnitalStarAlgHom [NonUnitalSemiring R] [StarRing R] {e : ∀ r : κ, n r → n r → R}
    (he : IsMatrixUnitSystem e) (𝕜 : Type*) [CommSemiring 𝕜] [StarRing 𝕜]
    [Module 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [StarModule 𝕜 R]
    {B : Type*} [NonUnitalSemiring B] [StarRing B] [Module 𝕜 B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [StarModule 𝕜 B]
    (φ : R →⋆ₙₐ[𝕜] B) :
    φ.comp (he.nonUnitalStarAlgHom 𝕜) = (he.map φ).nonUnitalStarAlgHom 𝕜 := by
  classical
  exact (he.map φ).eq_nonUnitalStarAlgHom_iff.mpr fun r i j ↦ by simp

/-- Entrywise unitary conjugacy `(u : A) * e r i j * star (u : A) = f r i j` transfers to
postcomposition of `he.nonUnitalStarAlgHom 𝕜` with `Unitary.conjStarAlgAut 𝕜 A u`. -/
theorem conjStarAlgAut_comp_nonUnitalStarAlgHom {A : Type*} [Ring A] [StarRing A]
    {e f : ∀ r : κ, n r → n r → A} (he : IsMatrixUnitSystem e) (hf : IsMatrixUnitSystem f)
    (𝕜 : Type*) [CommSemiring 𝕜] [StarRing 𝕜] [Algebra 𝕜 A] [StarModule 𝕜 A] {u : unitary A}
    (hconj : ∀ r i j, (u : A) * e r i j * star (u : A) = f r i j) :
    (Unitary.conjStarAlgAut 𝕜 A u).toNonUnitalStarAlgHom.comp (he.nonUnitalStarAlgHom 𝕜) =
      hf.nonUnitalStarAlgHom 𝕜 := by
  rw [he.comp_nonUnitalStarAlgHom 𝕜 (Unitary.conjStarAlgAut 𝕜 A u).toNonUnitalStarAlgHom]
  have h : (fun r i j ↦ (Unitary.conjStarAlgAut 𝕜 A u).toNonUnitalStarAlgHom (e r i j)) = f := by
    funext r i j; simpa [Unitary.conjStarAlgAut_apply] using hconj r i j
  simp only [h]

/-- Entrywise unitary conjugacy in `Unitization 𝕜 A` transfers to postcomposition of
`(Unitization.inrNonUnitalStarAlgHom 𝕜 A).comp (he.nonUnitalStarAlgHom 𝕜)` with
`Unitary.conjStarAlgAut 𝕜 (Unitization 𝕜 A) u`. -/
theorem conjStarAlgAut_comp_inrNonUnitalStarAlgHom_comp_nonUnitalStarAlgHom {A : Type*}
    [NonUnitalRing A] [StarRing A] {e f : ∀ r : κ, n r → n r → A}
    (he : IsMatrixUnitSystem e) (hf : IsMatrixUnitSystem f)
    (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [StarModule 𝕜 A] {u : unitary (Unitization 𝕜 A)}
    (hconj : ∀ r i j, (u : Unitization 𝕜 A) * (e r i j : Unitization 𝕜 A) *
      star (u : Unitization 𝕜 A) = (f r i j : Unitization 𝕜 A)) :
    (Unitary.conjStarAlgAut 𝕜 (Unitization 𝕜 A) u).toNonUnitalStarAlgHom.comp
        ((Unitization.inrNonUnitalStarAlgHom 𝕜 A).comp (he.nonUnitalStarAlgHom 𝕜)) =
      (Unitization.inrNonUnitalStarAlgHom 𝕜 A).comp (hf.nonUnitalStarAlgHom 𝕜) := by
  rw [he.comp_nonUnitalStarAlgHom 𝕜 _, hf.comp_nonUnitalStarAlgHom 𝕜 _,
    (he.map (Unitization.inrNonUnitalStarAlgHom 𝕜 A)).comp_nonUnitalStarAlgHom 𝕜 _]
  have h : (fun r i j ↦ (Unitary.conjStarAlgAut 𝕜 (Unitization 𝕜 A) u).toNonUnitalStarAlgHom
      (Unitization.inrNonUnitalStarAlgHom 𝕜 A (e r i j))) =
      fun r i j ↦ Unitization.inrNonUnitalStarAlgHom 𝕜 A (f r i j) := by
    funext r i j; simpa [Unitary.conjStarAlgAut_apply] using hconj r i j
  simp only [h]

/-- The range of `he.nonUnitalStarAlgHom 𝕜` as a `𝕜`-submodule is the span of `{e r i j}`. -/
theorem toSubmodule_range_nonUnitalStarAlgHom [NonUnitalSemiring R] [StarRing R]
    {e : ∀ r : κ, n r → n r → R} (he : IsMatrixUnitSystem e) (𝕜 : Type*) [CommSemiring 𝕜]
    [StarRing 𝕜] [Module 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [StarModule 𝕜 R] :
    (he.nonUnitalStarAlgHom 𝕜).range.toSubmodule =
      Submodule.span 𝕜 {e r i j | (r : κ) (i : n r) (j : n r)} := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro y hy
    rw [NonUnitalSubalgebra.mem_toSubmodule, NonUnitalStarSubalgebra.mem_toNonUnitalSubalgebra,
      NonUnitalStarAlgHom.mem_range] at hy
    rcases hy with ⟨x, rfl⟩
    rw [he.nonUnitalStarAlgHom_apply]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, i, j, rfl⟩)
  · rintro _ ⟨r, i, j, rfl⟩
    rw [SetLike.mem_coe, NonUnitalSubalgebra.mem_toSubmodule,
      NonUnitalStarSubalgebra.mem_toNonUnitalSubalgebra, NonUnitalStarAlgHom.mem_range]
    exact ⟨Pi.single r (Matrix.single i j 1), he.nonUnitalStarAlgHom_piSingle_matrixSingle 𝕜 r i j⟩

/-- Over a field, `he.nonUnitalStarAlgHom 𝕜` is injective iff no nonempty block vanishes. -/
theorem injective_nonUnitalStarAlgHom_iff {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    [NonUnitalSemiring R] [StarRing R] [Module 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    [StarModule 𝕜 R] {e : ∀ r : κ, n r → n r → R} (he : IsMatrixUnitSystem e) :
    Function.Injective (he.nonUnitalStarAlgHom 𝕜) ↔ ∀ r (i : n r), e r i i ≠ 0 := by
  classical
  refine ⟨fun hinj r i hzero ↦ ?_, fun hne x y hxy ↦ ?_⟩
  · have hpi : (Pi.single r (Matrix.single i i (1 : 𝕜)) : ∀ s, Matrix (n s) (n s) 𝕜) = 0 :=
      hinj ((he.nonUnitalStarAlgHom_piSingle_matrixSingle 𝕜 r i i).trans
        (hzero.trans (map_zero _).symm))
    simpa using congrFun (congrFun (congrFun hpi r) i) i
  · funext r i j
    by_contra hne_entry
    have hmul (z : ∀ r, Matrix (n r) (n r) 𝕜) :
        e r i i * he.nonUnitalStarAlgHom 𝕜 z * e r j j = z r i j • e r i j := by
      have hsingle : Pi.single r (Matrix.single i i (1 : 𝕜)) * z *
          Pi.single r (Matrix.single j j (1 : 𝕜)) =
          z r i j • Pi.single r (Matrix.single i j (1 : 𝕜)) := by
        rw [← Pi.single_mul_left, ← Pi.single_mul, Matrix.single_mul_mul_single, one_mul, mul_one,
          Matrix.single_eq_smul_single_one, Pi.single_smul]
      have h1 := congrArg (he.nonUnitalStarAlgHom 𝕜) hsingle
      simpa only [map_mul, map_smul, he.nonUnitalStarAlgHom_piSingle_matrixSingle] using h1
    have hcoeff : x r i j • e r i j = y r i j • e r i j := by
      rw [← hmul x, ← hmul y, hxy]
    have hdiff : (x r i j - y r i j) • e r i j = 0 := by
      have hadd := congrArg (· + (-y r i j) • e r i j) hcoeff
      simpa only [← add_smul, add_neg_cancel, zero_smul, ← sub_eq_add_neg] using hadd
    have hzero_entry : e r i j = 0 := by
      rw [← one_smul 𝕜 (e r i j), ← inv_mul_cancel₀ (sub_ne_zero.mpr hne_entry), mul_smul, hdiff,
        smul_zero]
    exact hne r i (by rw [← he.mul_same r i j i, hzero_entry, zero_mul])

/-- Over a field, `he.nonUnitalStarAlgHom 𝕜` is injective when every nonempty block has
`e r i i ≠ 0`. -/
theorem injective_nonUnitalStarAlgHom {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    [NonUnitalSemiring R] [StarRing R] [Module 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    [StarModule 𝕜 R] {e : ∀ r : κ, n r → n r → R} (he : IsMatrixUnitSystem e)
    (hne : ∀ r (i : n r), e r i i ≠ 0) :
    Function.Injective (he.nonUnitalStarAlgHom 𝕜) :=
  (he.injective_nonUnitalStarAlgHom_iff).mpr hne
end IsMatrixUnitSystem

/-- Reconstructing a nonunital `𝕜`-`⋆`-algebra homomorphism from its induced matrix-unit system
recovers `φ`. -/
@[simp] theorem _root_.NonUnitalStarAlgHom.nonUnitalStarAlgHom_isMatrixUnitSystem {𝕜 : Type*}
    [CommSemiring 𝕜] [StarRing 𝕜] [NonUnitalSemiring R] [StarRing R] [Module 𝕜 R]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [StarModule 𝕜 R]
    [DecidableEq κ] [∀ r, DecidableEq (n r)]
    (φ : (∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₙₐ[𝕜] R) :
    φ.isMatrixUnitSystem.nonUnitalStarAlgHom 𝕜 = φ :=
  (φ.isMatrixUnitSystem.eq_nonUnitalStarAlgHom_iff.mpr fun _ _ _ ↦ rfl).symm

/-- Evaluating a unital `𝕜`-`⋆`-algebra homomorphism out of `(∀ r : κ, Matrix (n r) (n r) 𝕜)` on
the standard matrix units yields a unital system of matrix units. -/
theorem _root_.StarAlgHom.isUnitalMatrixUnitSystem {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    [Semiring R] [StarRing R] [Algebra 𝕜 R] [DecidableEq κ] [∀ r, DecidableEq (n r)]
    (φ : (∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₐ[𝕜] R) :
    IsUnitalMatrixUnitSystem (fun r (i j : n r) ↦ φ (Pi.single r (Matrix.single i j 1))) :=
  (isUnitalMatrixUnitSystem_piSingle_matrixSingle 𝕜).map φ

namespace IsUnitalMatrixUnitSystem
/-- Unital `𝕜`-`⋆`-algebra homomorphism `(∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₐ[𝕜] R` induced by a
unital system of matrix units `e`. -/
def starAlgHom [Semiring R] [StarRing R] {e : ∀ r : κ, n r → n r → R}
    (he : IsUnitalMatrixUnitSystem e) (𝕜 : Type*) [CommSemiring 𝕜] [StarRing 𝕜]
    [Algebra 𝕜 R] [StarModule 𝕜 R] [∀ r, DecidableEq (n r)] :
    (∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₐ[𝕜] R :=
  { he.toIsMatrixUnitSystem.nonUnitalStarAlgHom 𝕜 with
    map_one' := by
      simp [IsMatrixUnitSystem.nonUnitalStarAlgHom_apply, Matrix.one_apply, ← matrixUnitSupport_def,
        he.support_eq_one]
    commutes' := fun c ↦ by
      have h1 : (he.toIsMatrixUnitSystem.nonUnitalStarAlgHom 𝕜) 1 = 1 := by
        simp [IsMatrixUnitSystem.nonUnitalStarAlgHom_apply, Matrix.one_apply,
          ← matrixUnitSupport_def, he.support_eq_one]
      rw [Algebra.algebraMap_eq_smul_one]
      exact ((he.toIsMatrixUnitSystem.nonUnitalStarAlgHom 𝕜).map_smul c 1).trans
        (by simp [h1, Algebra.algebraMap_eq_smul_one]) }

/-- Coercing `he.starAlgHom 𝕜` to a nonunital `⋆`-algebra homomorphism recovers
`he.toIsMatrixUnitSystem.nonUnitalStarAlgHom 𝕜`. -/
@[simp] theorem toNonUnitalStarAlgHom_starAlgHom {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    [Semiring R] [StarRing R] [Algebra 𝕜 R] [StarModule 𝕜 R] [∀ r, DecidableEq (n r)]
    {e : ∀ r : κ, n r → n r → R} (he : IsUnitalMatrixUnitSystem e) :
    (he.starAlgHom 𝕜).toNonUnitalStarAlgHom = he.toIsMatrixUnitSystem.nonUnitalStarAlgHom 𝕜 := by
  ext x; rfl

/-- Unfold `IsUnitalMatrixUnitSystem.starAlgHom`. -/
theorem starAlgHom_apply {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] [Semiring R] [StarRing R]
    [Algebra 𝕜 R] [StarModule 𝕜 R] [∀ r, DecidableEq (n r)]
    {e : ∀ r : κ, n r → n r → R} (he : IsUnitalMatrixUnitSystem e)
    (x : ∀ r : κ, Matrix (n r) (n r) 𝕜) :
    he.starAlgHom 𝕜 x = ∑ r : κ, ∑ i : n r, ∑ j : n r, x r i j • e r i j := (rfl)

/-- Evaluating `he.starAlgHom 𝕜` at a standard matrix unit yields `e r i j`. -/
@[simp] theorem starAlgHom_piSingle_matrixSingle {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    [Semiring R] [StarRing R] [Algebra 𝕜 R] [StarModule 𝕜 R] [DecidableEq κ]
    [∀ r, DecidableEq (n r)] {e : ∀ r : κ, n r → n r → R} (he : IsUnitalMatrixUnitSystem e)
    (r : κ) (i j : n r) :
    he.starAlgHom 𝕜 (Pi.single r (Matrix.single i j 1)) = e r i j := by
  rw [← StarAlgHom.coe_toNonUnitalStarAlgHom, he.toNonUnitalStarAlgHom_starAlgHom]
  exact he.toIsMatrixUnitSystem.nonUnitalStarAlgHom_piSingle_matrixSingle 𝕜 r i j

/-- A unital `𝕜`-`⋆`-algebra homomorphism from `∀ r, Matrix (n r) (n r) 𝕜` equals
`he.starAlgHom 𝕜` iff it sends every standard matrix unit to `e r i j`. -/
theorem eq_starAlgHom_iff {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] [Semiring R] [StarRing R]
    [Algebra 𝕜 R] [StarModule 𝕜 R] [DecidableEq κ] [∀ r, DecidableEq (n r)]
    {e : ∀ r : κ, n r → n r → R} (he : IsUnitalMatrixUnitSystem e)
    {φ : (∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₐ[𝕜] R} :
    φ = he.starAlgHom 𝕜 ↔ ∀ r i j, φ (Pi.single r (Matrix.single i j 1)) = e r i j :=
  ⟨fun h r i j ↦ h ▸ he.starAlgHom_piSingle_matrixSingle r i j,
   fun h ↦ StarAlgHom.ext_piSingle_matrixSingle fun r i j ↦
     (h r i j).trans (he.starAlgHom_piSingle_matrixSingle r i j).symm⟩

/-- Postcomposing `he.starAlgHom 𝕜` with a unital `𝕜`-`⋆`-algebra homomorphism `φ` yields the
homomorphism induced by the mapped unital matrix-unit system `fun r i j ↦ φ (e r i j)`. -/
theorem comp_starAlgHom [Semiring R] [StarRing R] [∀ r, DecidableEq (n r)]
    {e : ∀ r : κ, n r → n r → R} (he : IsUnitalMatrixUnitSystem e) (𝕜 : Type*)
    [CommSemiring 𝕜] [StarRing 𝕜] [Algebra 𝕜 R] [StarModule 𝕜 R] {B : Type*}
    [Semiring B] [StarRing B] [Algebra 𝕜 B] [StarModule 𝕜 B] (φ : R →⋆ₐ[𝕜] B) :
    φ.comp (he.starAlgHom 𝕜) = (he.map φ).starAlgHom 𝕜 := by
  classical
  exact (he.map φ).eq_starAlgHom_iff.mpr fun r i j ↦ by simp

/-- Entrywise unitary conjugacy `(u : A) * e r i j * star (u : A) = f r i j` transfers to
postcomposition of `he.starAlgHom 𝕜` with `Unitary.conjStarAlgAut 𝕜 A u`. -/
theorem conjStarAlgAut_comp_starAlgHom {A : Type*} [Semiring A] [StarRing A]
    [∀ r, DecidableEq (n r)] {e f : ∀ r : κ, n r → n r → A} (he : IsUnitalMatrixUnitSystem e)
    (hf : IsUnitalMatrixUnitSystem f) (𝕜 : Type*) [CommSemiring 𝕜] [StarRing 𝕜]
    [Algebra 𝕜 A] [StarModule 𝕜 A] {u : unitary A}
    (hconj : ∀ r i j, (u : A) * e r i j * star (u : A) = f r i j) :
    (Unitary.conjStarAlgAut 𝕜 A u).toStarAlgHom.comp (he.starAlgHom 𝕜) =
      hf.starAlgHom 𝕜 := by
  rw [he.comp_starAlgHom 𝕜 (Unitary.conjStarAlgAut 𝕜 A u).toStarAlgHom]
  have h : (fun r i j ↦ (Unitary.conjStarAlgAut 𝕜 A u).toStarAlgHom (e r i j)) = f := by
    funext r i j; simpa [Unitary.conjStarAlgAut_apply] using hconj r i j
  simp only [h]

/-- The range of `he.starAlgHom 𝕜` as a `𝕜`-submodule is the span of `{e r i j}`. -/
theorem toSubmodule_range_starAlgHom {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] [Semiring R]
    [StarRing R] [Algebra 𝕜 R] [StarModule 𝕜 R] [∀ r, DecidableEq (n r)]
    {e : ∀ r : κ, n r → n r → R} (he : IsUnitalMatrixUnitSystem e) :
    Subalgebra.toSubmodule (he.starAlgHom 𝕜).range.toSubalgebra =
      Submodule.span 𝕜 {e r i j | (r : κ) (i : n r) (j : n r)} := by
  rw [← he.toIsMatrixUnitSystem.toSubmodule_range_nonUnitalStarAlgHom 𝕜]
  ext x
  simp only [Subalgebra.mem_toSubmodule, StarSubalgebra.mem_toSubalgebra,
    StarAlgHom.range_eq_map_top, StarSubalgebra.mem_map, StarSubalgebra.mem_top, true_and,
    NonUnitalSubalgebra.mem_toSubmodule, NonUnitalStarSubalgebra.mem_toNonUnitalSubalgebra,
    NonUnitalStarAlgHom.mem_range, ← StarAlgHom.coe_toNonUnitalStarAlgHom,
    he.toNonUnitalStarAlgHom_starAlgHom]

/-- Over a field, `he.starAlgHom 𝕜` is injective iff no nonempty block vanishes. -/
theorem injective_starAlgHom_iff {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] [Semiring R] [StarRing R]
    [Algebra 𝕜 R] [StarModule 𝕜 R] [∀ r, DecidableEq (n r)]
    {e : ∀ r : κ, n r → n r → R} (he : IsUnitalMatrixUnitSystem e) :
    Function.Injective (he.starAlgHom 𝕜) ↔ ∀ r (i : n r), e r i i ≠ 0 := by
  rw [← StarAlgHom.coe_toNonUnitalStarAlgHom, he.toNonUnitalStarAlgHom_starAlgHom]
  exact he.toIsMatrixUnitSystem.injective_nonUnitalStarAlgHom_iff

/-- Over a field, `he.starAlgHom 𝕜` is injective when every nonempty block has `e r i i ≠ 0`. -/
theorem injective_starAlgHom {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] [Semiring R] [StarRing R]
    [Algebra 𝕜 R] [StarModule 𝕜 R] [∀ r, DecidableEq (n r)]
    {e : ∀ r : κ, n r → n r → R} (he : IsUnitalMatrixUnitSystem e)
    (hne : ∀ r (i : n r), e r i i ≠ 0) :
    Function.Injective (he.starAlgHom 𝕜) :=
  (he.injective_starAlgHom_iff).mpr hne
end IsUnitalMatrixUnitSystem

/-- Reconstructing a unital `𝕜`-`⋆`-algebra homomorphism from its induced unital matrix-unit
system recovers `φ`. -/
@[simp] theorem _root_.StarAlgHom.starAlgHom_isUnitalMatrixUnitSystem {𝕜 : Type*}
    [CommSemiring 𝕜] [StarRing 𝕜] [Semiring R] [StarRing R] [Algebra 𝕜 R] [StarModule 𝕜 R]
    [DecidableEq κ] [∀ r, DecidableEq (n r)]
    (φ : (∀ r : κ, Matrix (n r) (n r) 𝕜) →⋆ₐ[𝕜] R) :
    φ.isUnitalMatrixUnitSystem.starAlgHom 𝕜 = φ :=
  (φ.isUnitalMatrixUnitSystem.eq_starAlgHom_iff.mpr fun _ _ _ ↦ rfl).symm
end
end HomExtension

end TauCeti
