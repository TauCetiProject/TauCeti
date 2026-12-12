/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# Extension of unitary matrices from finitely many completions

Extending by the identity outside a finite conjugation-stable set of places lifts a unitary
matrix over the product of those completions to one over the finite adeles. The lift keeps the
entry constraints defining the Bessel unipotent and floor-fixing subgroups. This lets one
lift points of local unitary orbits without introducing nonintegral components elsewhere.

## Attribution

The lift and its compatibility with the Bessel subgroups follow the mathematical construction
in `New.Filling.exists_isIntegralOff_toPlaces_eq`, `grh/src/New/Spanning/MainTerm/FillingLevel.lean`
of lsernau/grh-lean at `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {S : Finset (HeightOneSpectrum (𝓞 E))}

section Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Matrix ι ι 𝔸ᶠ[E]}

/-- Extension by the identity preserves the adelic form precisely when the original matrix
preserves the restricted form. The adelic Gram matrix need not be constant at the places. -/
@[simp]
theorem extendGL_mem_unitaryGroupOf_iff (g : GL ι (CompletionsAt E S)) :
    extendGL S ι g ∈ unitaryGroupOf J ↔ g ∈ unitaryGroupOf (J.map (restrict S)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [map_restrict_extendGL] using map_mem_unitaryGroupOf (restrict_star (S := S)) h
  rw [mem_unitaryGroupOf_iff, star_eq_conjTranspose] at h ⊢
  let G : Matrix ι ι 𝔸ᶠ[E] := (extendGL S ι g).val
  have hre : G.map (restrict S) = g.val := by
    rw [← GeneralLinearGroup.val_map_apply, map_restrict_extendGL]
  have he : (Gᴴ * J * G).map (restrict S) = J.map (restrict S) := by
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ restrict_star, hre, h]
  refine Matrix.ext fun i j ↦ FiniteAdeleRing.ext E fun w ↦ ?_
  by_cases hw : w ∈ conjClosure S
  · simpa only [Matrix.map_apply, restrict_apply] using
      congrArg (fun A : Matrix ι ι (CompletionsAt E S) ↦ A i j ⟨w, hw⟩) he
  · have hG (v : HeightOneSpectrum (𝓞 E)) (hv : v ∉ conjClosure S) :
        G.map (FiniteAdeleRing.proj E v) = 1 := by
      simpa only [GeneralLinearGroup.val_map_apply, Units.val_one, RingHom.coe_coe,
        ContinuousAlgHom.coe_coe, G] using
        congrArg Units.val (map_proj_extendGL_eq_one_of_notMem g hv)
    have hw' : w.conjPlace ∉ conjClosure S := by
      rwa [← Set.mem_preimage, preimage_conjPlace_conjClosure]
    have hlocal : (Gᴴ * J * G).map (FiniteAdeleRing.proj E w) =
        J.map (FiniteAdeleRing.proj E w) := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_conjTranspose_proj G (valuation_complexConj w),
        hG w hw, hG w.conjPlace hw', Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    simpa only [Matrix.map_apply, FiniteAdeleRing.proj_apply] using
      congrArg (fun A : Matrix ι ι _ ↦ A i j) hlocal

/-- The extension by the identity on the unitary group of the restricted Gram matrix. -/
def extendUnitary (J : Matrix ι ι 𝔸ᶠ[E]) :
    unitaryGroupOf (J.map (restrict S)) →* unitaryGroupOf J :=
  ((extendGL S ι).comp (unitaryGroupOf (J.map (restrict S))).subtype).codRestrict _
    fun g ↦ (extendGL_mem_unitaryGroupOf_iff _).2 g.property

/-- The underlying invertible matrix is the extension by the identity. -/
@[simp]
theorem coe_extendUnitary (g : unitaryGroupOf (J.map (restrict S))) :
    (extendUnitary J g : GL ι 𝔸ᶠ[E]) = extendGL S ι g.val :=
  (rfl)

/-- Restricting the extension of a unitary matrix gives back the original matrix. -/
@[simp]
theorem map_extendUnitary (g : unitaryGroupOf (J.map (restrict S))) :
    unitaryGroupOf.map restrict_star (extendUnitary J g) = g := by
  apply Subtype.ext
  simp

end Unitary

open TauCeti in
/-- A point of a split unitary group at `T` lifts to an adelic point that is the identity away
from `T`. The lift preserves membership in the Bessel unipotent group and in each floor fixer. -/
theorem exists_lift_unitaryGroupOf_splitGram {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝔸ᶠ[E])
    (g : unitaryGroupOf (splitGram ϱ (A.map (restrict S)))) :
    ∃ x : unitaryGroupOf (splitGram ϱ A),
      GeneralLinearGroup.map (restrict S) x.val = g.val ∧
      (∀ w ∉ conjClosure S,
        GeneralLinearGroup.map (↑(FiniteAdeleRing.proj E w).toAlgHom : 𝔸ᶠ[E] →+* w.adicCompletion E)
          x.val = 1) ∧
      (g ∈ besselU ϱ (A.map (restrict S)) → x ∈ besselU ϱ A) ∧
      (∀ l, g ∈ floorFixingSubgroup ϱ (A.map (restrict S)) l → x ∈ floorFixingSubgroup ϱ A l) := by
  have hx : extendGL S _ g.val ∈ unitaryGroupOf (splitGram ϱ A) := by
    rw [extendGL_mem_unitaryGroupOf_iff, map_splitGram]
    exact g.property
  refine ⟨⟨_, hx⟩, map_restrict_extendGL _,
    fun w hw ↦ map_proj_extendGL_eq_one_of_notMem _ hw, ?_, ?_⟩
  · intro hg
    have hb := (mem_besselU ϱ _).mp hg
    apply (mem_besselU ϱ A).mpr
    apply blockUnitriangular_of_apply_eq_one_apply_of_not_lt
    intro i j hij
    apply (extendGL_apply_eq_one_apply_iff _ _ _).mpr
    rcases eq_or_lt_of_le (le_of_not_gt hij) with heq | hlt
    · exact hb.apply_of_eq heq.symm
    · have hne : i ≠ j := fun h ↦ (ne_of_lt hlt) (congrArg splitLevel h.symm)
      rw [hb.blockTriangular hlt, Matrix.one_apply_ne hne]
  · intro l hg
    exact (mem_floorFixingSubgroup ϱ A).mpr fun i j hj ↦
      (extendGL_apply_eq_one_apply_iff _ _ _).mpr ((mem_floorFixingSubgroup ϱ _).mp hg i j hj)

end NumberField.IsCMField.CompletionsAt
