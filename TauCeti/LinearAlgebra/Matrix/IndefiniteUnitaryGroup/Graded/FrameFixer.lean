/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixerReduction
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.BesselGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.OddGluedBasis

/-!
# Frame fixers of reduced Bessel groups

The smaller unitary factor of a graded Bessel group acts as the identity on the string.
In a different lattice basis, restrict to the elements that have integral matrices in that
basis before reducing. The image fixes the reductions of all integral frame vectors from
the string. The change-of-basis matrix itself need not be integral.

The application to frame fixers is `New.Filling.reducedImage_besselH_le_fixer` in
`grh/src/New/Spanning/Unfolding/Climbing.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Matrix Matrix.GeneralLinearGroup MulAction

namespace TauCeti

/-- In any ordering of the graded basis, the embedded smaller unitary factor acts
trivially on vectors supported on the string. -/
theorem range_reindex_gradedInclusion_le_fixingSubgroup
    {K X ι : Type*} [CommRing K] [StarRing K] [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] {s : ℕ} (N : K) (e : X ⊕ Fin s ≃ ι) :
    ((e.reindexGL K).toMonoidHom.comp
      ((unitaryGroupOf (gradedGram X s N)).subtype.comp (gradedInclusion X s N))).range ≤
      fixingSubgroup (GL ι K) {v : ι → K | ∀ x : X, v (e (.inl x)) = 0} := by
  rintro _ ⟨a, rfl⟩
  rw [mem_fixingSubgroup_iff]
  intro v hv
  have hmiddle : (v ∘ e) ∘ Sum.inl = 0 := funext hv
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
    Units.smul_def, Matrix.smul_eq_mulVec, Equiv.coe_reindexGL, coe_gradedInclusion]
  rw [submatrix_mulVec_equiv, Equiv.symm_symm, fromBlocks_mulVec, hmiddle]
  simp only [mulVec_zero, zero_mulVec, one_mulVec, add_zero, zero_add]
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j => simpa [Function.comp_def] using (hv j).symm
  | inr j => simp

/-- Write the smaller unitary factor in a lattice basis with change of coordinates `B`
from lattice coordinates to graded coordinates. Its integral part reduces into the fixer
of any family of integral vectors whose ambient coordinates lie on the string. The maps
`i` and `f` include and reduce coefficients, respectively; `B` need not come from `GL ι R`. -/
theorem map_comap_conj_range_gradedInclusion_le_fixingSubgroup
    {K R S X ι : Type*} [CommRing K] [StarRing K] [CommRing R] [CommRing S]
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] {s : ℕ} (N : K)
    (e : X ⊕ Fin s ≃ ι) (B : GL ι K) (i : R →+* K) (hi : Function.Injective i)
    (f : R →+* S) (V : Set (ι → R)) (hV : ∀ v ∈ V, ∀ x : X, (B • (i ∘ v)) (e (.inl x)) = 0) :
    let H := ((e.reindexGL K).toMonoidHom.comp
      ((unitaryGroupOf (gradedGram X s N)).subtype.comp (gradedInclusion X s N))).range
    (((H.map (MulAut.conj B⁻¹).toMonoidHom).comap (GeneralLinearGroup.map i)).map
      (GeneralLinearGroup.map f)) ≤ fixingSubgroup (GL ι S) ((fun v ↦ f ∘ v) '' V) := by
  dsimp only
  refine (Subgroup.map_mono (Subgroup.comap_mono ?_)).trans
    (GeneralLinearGroup.map_comap_fixingSubgroup_le i hi f V)
  rintro _ ⟨a, ha, rfl⟩
  rw [mem_fixingSubgroup_iff]
  rintro _ ⟨v, hv, rfl⟩
  have hfix := (mem_fixingSubgroup_iff (GL ι K)).mp
    (range_reindex_gradedInclusion_le_fixingSubgroup N e ha) _ (hV v hv)
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, mul_smul, mul_smul, hfix, inv_smul_smul]

/-- In the odd glued basis the integral smaller unitary factor reduces into the fixer
of the string coordinates. The shear in the last definite column does not move a vector
supported on the string out of that summand. -/
theorem map_comap_conj_oddGluedBasis_range_gradedInclusion_le_fixingSubgroup
    {K R S X : Type*} [CommRing K] [StarRing K] [CommRing R] [CommRing S]
    [Fintype X] [DecidableEq X] (r : ℕ) (u : unitary K) (π : Kˣ)
    (i : R →+* K) (hi : Function.Injective i) (f : R →+* S) :
    let e := oddGluedIndexEquiv X r
    let N := (π : K) * star (π : K)
    let B := GeneralLinearGroup.mk'' _ (isUnit_det_oddGluedBasis (X := X) r u π)
    let H := ((e.reindexGL K).toMonoidHom.comp
      ((unitaryGroupOf (gradedGram (X ⊕ Unit) (2 * r + 1) N)).subtype.comp
        (gradedInclusion (X ⊕ Unit) (2 * r + 1) N))).range
    let V := {v : SplitIndex r (X ⊕ Fin 2) → R | ∀ x : X ⊕ Unit, v (e (.inl x)) = 0}
    (((H.map (MulAut.conj B⁻¹).toMonoidHom).comap (GeneralLinearGroup.map i)).map
      (GeneralLinearGroup.map f)) ≤ fixingSubgroup _ ((fun v ↦ f ∘ v) '' V) := by
  dsimp only
  refine map_comap_conj_range_gradedInclusion_le_fixingSubgroup _ _ _ i hi f _ ?_
  intro v hv x
  have hx (y : X) : v (.inr (.inl (.inl y))) = 0 := by
    simpa only [oddGluedIndexEquiv_inl_inl] using hv (.inl y)
  have hy : v (.inr (.inl (.inr 1))) = 0 := by
    simpa only [oddGluedIndexEquiv_inl_inr] using hv (.inr ())
  rcases x with x | x
  · simp [Units.smul_def, Matrix.smul_eq_mulVec, oddGluedBasis_def, fromBlocks_mulVec,
      Function.comp_def, hx]
  · obtain rfl : x = () := Subsingleton.elim _ _
    simp [Units.smul_def, Matrix.smul_eq_mulVec, oddGluedBasis_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, hy]

end TauCeti
