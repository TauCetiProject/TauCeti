/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Height

/-!
# Moderate growth on adelic points

For a closed immersion into a general linear group, the height of any matrix
representation has moderate growth with respect to the height of the immersion.
Consequently any two closed immersions define the same growth condition.
-/

public section

open NumberField IsDedekindDomain TauCeti.GeneralLinear
open scoped NumberField

namespace TauCeti.AdelicPoints

variable {K : Type*} [Field K] [NumberField K] {H : Type*} [CommRing H] [HopfAlgebra K H]
  {n m : ℕ} {φ : coordinateHopfAlgebra K n →ₐc[K] H}

/-- A closed immersion gives a height controlling the height of any representation. -/
theorem hasModerateGrowth_height (hφ : Function.Surjective φ)
    (ψ : coordinateHopfAlgebra K m →ₐc[K] H) : HasModerateGrowth (height φ) (height ψ) := by
  obtain ⟨C, _, N, _, h⟩ := exists_height_le hφ ψ
  refine (HasModerateGrowth.iff_nat (one_le_height φ)).mpr ⟨C, N, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (height_pos ψ x).le]
  exact h x

/-- Changing the closed immersion preserves moderate growth on the adelic group. -/
theorem hasModerateGrowth_height_change {ψ : coordinateHopfAlgebra K m →ₐc[K] H}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) {V : Type*} [Norm V]
    (f : AdelicPoints (𝓞 K) K H → V) :
    HasModerateGrowth (height φ) f ↔ HasModerateGrowth (height ψ) f :=
  HasModerateGrowth.height_change (fun x ↦ (height_pos φ x).le) (fun x ↦ (height_pos ψ x).le)
    (hasModerateGrowth_height hψ φ) (hasModerateGrowth_height hφ ψ)

end TauCeti.AdelicPoints
