/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Eigenspace.KernelChain
import TauCeti.LinearAlgebra.QuadraticForm.Complex
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Isotropic kernel vectors of skew-adjoint endomorphisms

Let `f` be an endomorphism of a finite-dimensional vector space `V` that is skew-adjoint for a
left-separating (for instance nondegenerate) bilinear form `B`, `B (f x) y = -B x (f y)`. The
eigenvalue `0` of `f` is at least a double root of its characteristic polynomial as soon as the
kernel of `f` contains a nonzero vector isotropic for `B`, and over an algebraically closed field
the converse holds.

For the first statement, `-f` and `f` form an adjoint pair, so a nonzero vector in the generalized
`0`-eigenspace pairs nontrivially with itself when `0` is a simple eigenvalue
(`LinearMap.IsAdjointPair.apply_ne_zero_of_rootMultiplicity_eq_one`). For the converse, if the
kernel has no isotropic vector then a vector killed by `f²` is killed by `f`, since its image is an
isotropic kernel vector; so the generalized `0`-eigenspace is the kernel, an anisotropic space,
hence at most a line over an algebraically closed field.

## Main results

* `LinearMap.IsSkewAdjoint.X_sq_dvd_charpoly_of_apply_eq_zero_of_apply_self_eq_zero`: a nonzero
  isotropic kernel vector forces `X² ∣ χ_f`, for a left-separating `B`.
* `LinearMap.IsSkewAdjoint.X_sq_dvd_charpoly_iff_exists_apply_eq_zero_and_apply_self_eq_zero`:
  over an algebraically closed field and for a left-separating `B`, `X² ∣ χ_f` exactly when the
  kernel of `f` contains a nonzero isotropic vector.
-/

public section

open Module Polynomial

namespace LinearMap.IsSkewAdjoint

variable {K V M₂ : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup M₂] [Module K M₂] {f : Module.End K V}

/-- If an endomorphism `f`, skew-adjoint for a left-separating bilinear map `B`, kills a nonzero
vector `v` isotropic for `B`, `B v v = 0`, then `X²` divides the characteristic polynomial of `f`:
`0` is not a simple eigenvalue. -/
theorem X_sq_dvd_charpoly_of_apply_eq_zero_of_apply_self_eq_zero
    {B : V →ₗ[K] V →ₗ[K] M₂} (hB : B.SeparatingLeft) (h : B.IsSkewAdjoint f) {v : V}
    (hv₀ : v ≠ 0) (hv : f v = 0) (hvv : B v v = 0) : X ^ 2 ∣ f.charpoly := by
  have hv' : v ∈ f.maxGenEigenspace 0 :=
    (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [hv]⟩
  have hpos : 0 < f.charpoly.rootMultiplicity 0 := by
    rw [← LinearMap.finrank_maxGenEigenspace_eq]
    exact Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨v, hv', hv₀⟩)
  -- `-f` and `f` are an adjoint pair, so for a simple eigenvalue `0` we would get `B v v ≠ 0`.
  have hpair : IsAdjointPair B B ⇑(-f) ⇑f := fun x y ↦ by simp [h x y]
  have hv'' : v ∈ (-f).maxGenEigenspace 0 :=
    (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [hv]⟩
  have hne : f.charpoly.rootMultiplicity 0 ≠ 1 := fun h1 ↦
    hpair.apply_ne_zero_of_rootMultiplicity_eq_one hB h1 hv'' hv₀ hv' hv₀ hvv
  simpa using (le_rootMultiplicity_iff (charpoly_monic f).ne_zero).1
    (by omega : 2 ≤ f.charpoly.rootMultiplicity 0)

/-- **Double zero eigenvalues of skew-adjoint endomorphisms.** Over an algebraically closed field,
`X²` divides the characteristic polynomial of an endomorphism `f` skew-adjoint for a
left-separating bilinear form `B` exactly when the kernel of `f` contains a nonzero vector `v`
isotropic for `B`, `B v v = 0`. -/
theorem X_sq_dvd_charpoly_iff_exists_apply_eq_zero_and_apply_self_eq_zero [IsAlgClosed K]
    {B : LinearMap.BilinForm K V} (hB : B.SeparatingLeft) (h : B.IsSkewAdjoint f) :
    X ^ 2 ∣ f.charpoly ↔ ∃ v, v ≠ 0 ∧ f v = 0 ∧ B v v = 0 := by
  refine ⟨fun h2 ↦ ?_, fun ⟨v, hv₀, hv, hvv⟩ ↦
    h.X_sq_dvd_charpoly_of_apply_eq_zero_of_apply_self_eq_zero hB hv₀ hv hvv⟩
  by_contra! hne
  replace h2 : 2 ≤ finrank K (f.maxGenEigenspace 0) := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, le_rootMultiplicity_iff (charpoly_monic f).ne_zero]
    simpa using h2
  -- A vector killed by `f²` is killed by `f`: its image under `f` is an isotropic kernel vector.
  have hker : LinearMap.ker (f ^ 2) = LinearMap.ker f := by
    refine le_antisymm (fun w hw ↦ ?_) (by rw [sq]; exact LinearMap.ker_le_ker_comp f f)
    rw [LinearMap.mem_ker, sq, mul_apply_eq_comp] at hw
    by_contra hw₀
    exact hne _ hw₀ hw (by simp [h w (f w), hw])
  -- So the generalized `0`-eigenspace is the kernel, which is anisotropic, hence at most a line.
  have hK : finrank K (LinearMap.ker f) ≤ 1 := by
    by_contra! h2
    refine QuadraticForm.not_anisotropic_of_isAlgClosed
      (LinearMap.BilinMap.toQuadraticMap (B.domRestrict₁₂ (LinearMap.ker f) (LinearMap.ker f)))
      h2 fun w hw ↦ ?_
    by_contra hw₀
    exact hne w (by simpa using hw₀) w.property
      (by simpa [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.domRestrict₁₂_apply] using hw)
  have := Submodule.finrank_mono (f.maxGenEigenspace_zero_eq_ker_of_ker_sq_eq hker).le
  omega

end LinearMap.IsSkewAdjoint
