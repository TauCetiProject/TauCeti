/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Height

/-!
# Moderate growth on adelic points

For a closed immersion into a general linear group, the height of any matrix
representation has moderate growth with respect to the height of the immersion.
Consequently any two closed immersions define the same growth condition. The values of regular
functions, and the idele norms of the values of rational characters, have moderate growth too.
-/

public section

open NumberField IsDedekindDomain TauCeti.GeneralLinear TauCeti.GlobalNumberFields
open scoped NumberField NNReal

namespace TauCeti.AdelicPoints

variable {K : Type*} [Field K] [NumberField K] {H : Type*} [CommRing H] [HopfAlgebra K H]
  {n m : ℕ} {φ : coordinateHopfAlgebra K n →ₐc[K] H}

/-- **Regular functions have moderate growth**: for a finite family `h` of elements of the
coordinate ring, the height of the tuple of adeles `(h j (x))_j` has moderate growth in the height
of a closed immersion. -/
theorem hasModerateGrowth_adelicTupleHeight_apply (hφ : Function.Surjective φ) {κ : Type*}
    [Fintype κ] (h : κ → H) :
    HasModerateGrowth (height φ) fun x ↦ adelicTupleHeight fun j ↦ x.ofConv (h j) := by
  obtain ⟨C, _, N, _, h⟩ := exists_adelicTupleHeight_apply_le hφ h
  refine (HasModerateGrowth.iff_nat (one_le_height φ)).mpr ⟨C, N, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (adelicTupleHeight_pos _).le]
  exact h x

/-- A closed immersion gives a height controlling the height of any representation. -/
theorem hasModerateGrowth_height (hφ : Function.Surjective φ)
    (ψ : coordinateHopfAlgebra K m →ₐc[K] H) : HasModerateGrowth (height φ) (height ψ) := by
  refine (hasModerateGrowth_adelicTupleHeight_apply hφ (entryFamily ψ)).of_norm_le fun x ↦ ?_
  rw [height_eq_adelicTupleHeight, entriesAndInv_pointsMulEquiv_mapDomain]

/-- **The norm of a rational character has moderate growth**, for the height of a closed
immersion. -/
theorem hasModerateGrowth_ideleNorm_characterValue (hφ : Function.Surjective φ)
    (χ : GroupLike K H) :
    HasModerateGrowth (height φ) fun x : AdelicPoints (𝓞 K) K H ↦
      ((ideleNorm (χ.characterValue _ x) : ℝ≥0) : ℝ) :=
  (hasModerateGrowth_adelicTupleHeight_apply hφ fun _ : Unit ↦ (χ : H)).of_norm_le fun x ↦ by
    rw [Real.norm_of_nonneg (coe_ideleNorm_pos _).le,
      Real.norm_of_nonneg (adelicTupleHeight_pos _).le]
    exact coe_ideleNorm_le_adelicTupleHeight (i := ()) (χ.val_characterValue x).symm

/-- Changing the closed immersion preserves moderate growth on the adelic group. -/
theorem hasModerateGrowth_height_change {ψ : coordinateHopfAlgebra K m →ₐc[K] H}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) {V : Type*} [Norm V]
    (f : AdelicPoints (𝓞 K) K H → V) :
    HasModerateGrowth (height φ) f ↔ HasModerateGrowth (height ψ) f :=
  HasModerateGrowth.height_change (fun x ↦ (height_pos φ x).le) (fun x ↦ (height_pos ψ x).le)
    (hasModerateGrowth_height hψ φ) (hasModerateGrowth_height hφ ψ)

end TauCeti.AdelicPoints
