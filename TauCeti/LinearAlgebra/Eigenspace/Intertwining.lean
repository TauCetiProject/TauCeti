/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Eigenvalues and intertwining maps

If `X : E →ₗ[K] F` intertwines `A` on `E` with `B` on `F`, where `E` is finite-dimensional and `K`
is algebraically closed, then the range of `X` lies in the sum of the maximal generalized
eigenspaces of `B` for the eigenvalues of `A`
(`Module.End.range_le_biSup_maxGenEigenspace_of_comp_eq`). This holds over any commutative ring and
with no finiteness assumption if the maximal generalized eigenspaces of `A` span `E`
(`Module.End.range_le_biSup_maxGenEigenspace_of_iSup_eq_top`).

If instead `X` is surjective, over any commutative ring and with no finiteness assumption, and the
maximal generalized eigenspaces of `A` for the scalars in a set `S` span `E`, then those of `B` for
the scalars in `S` span `F`
(`Module.End.biSup_maxGenEigenspace_eq_top_of_surjective_of_comp_eq`).

If `X` maps a vector to an eigenvector of `B` with eigenvalue `μ`, where `E` is finite-dimensional
over an arbitrary field, then `μ` is an eigenvalue of `A`
(`Module.End.hasEigenvalue_of_comp_eq_of_hasEigenvector`).

A nonzero map `X : E →ₗ[K] F` satisfying `A (X w) = X (B w) + z • X w` forces `z` to be a
difference of spectral values of `A` and `B`, when `E` is finite-dimensional and `K` is
algebraically closed. The codomain `F` may be infinite-dimensional. This gives a spectral
obstruction to shifted intertwining, used to compute spectra of Sylvester operators
(`Module.End.exists_sub_mem_spectrum_of_intertwining`).

## References

The last result is adapted from `exists_sub_mem_spectrum_of_intertwining` in the Lean project
`lean-NASC` (https://github.com/bjbraams/lean-NASC), file
`NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`.
-/

public section

namespace Module.End

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Let a surjective linear map `X : M →ₗ[R] N` intertwine endomorphisms `A` of `M` and `B` of `N`.
If the maximal generalized eigenspaces of `A` for the scalars in a set `S` span `M`, then those of
`B` span `N`. -/
theorem biSup_maxGenEigenspace_eq_top_of_surjective_of_comp_eq {A : End R M} {B : End R N}
    {X : M →ₗ[R] N} (hX : Function.Surjective X) (h : B ∘ₗ X = X ∘ₗ A) {S : Set R}
    (hA : ⨆ μ ∈ S, A.maxGenEigenspace μ = ⊤) : ⨆ μ ∈ S, B.maxGenEigenspace μ = ⊤ := by
  rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hX, LinearMap.range_eq_map, ← hA]
  simp only [Submodule.map_iSup]
  exact iSup₂_mono fun μ _ ↦ map_genEigenspace_le X h μ ⊤

/-- Let `X : M →ₗ[R] N` intertwine an endomorphism `A` of `M`, whose maximal generalized eigenspaces
span `M`, with an endomorphism `B` of `N`. If a set `S` contains every eigenvalue of `A`, then the
range of `X` lies in the sum of the maximal generalized eigenspaces of `B` for the scalars in
`S`. -/
theorem range_le_biSup_maxGenEigenspace_of_iSup_eq_top {A : End R M} {B : End R N} {X : M →ₗ[R] N}
    (h : B ∘ₗ X = X ∘ₗ A) (hA : ⨆ μ, A.maxGenEigenspace μ = ⊤) {S : Set R}
    (hS : ∀ μ, A.HasEigenvalue μ → μ ∈ S) :
    LinearMap.range X ≤ ⨆ μ ∈ S, B.maxGenEigenspace μ := by
  rw [LinearMap.range_eq_map, ← hA, Submodule.map_iSup]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : A.maxGenEigenspace μ = ⊥
  · simp [hμ]
  · exact (map_genEigenspace_le X h μ ⊤).trans
      (le_biSup B.maxGenEigenspace (hS μ (HasUnifEigenvalue.lt zero_lt_one hμ)))

end CommRing

/-- Let `X : E →ₗ[K] F` intertwine an endomorphism `A` of a finite-dimensional vector space with an
endomorphism `B` of `F`. If the image of `X` contains an eigenvector of `B` with eigenvalue `μ`,
then `μ` is an eigenvalue of `A`. -/
theorem hasEigenvalue_of_comp_eq_of_hasEigenvector {K E F : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [AddCommGroup F] [Module K F] {A : End K E} {B : End K F}
    {X : E →ₗ[K] F} (h : B ∘ₗ X = X ∘ₗ A) {v : E} {μ : K} (hv : B.HasEigenvector μ (X v)) :
    A.HasEigenvalue μ := by
  refine hasEigenvalue_of_isRoot ?_
  -- The minimal polynomial of `A` annihilates `X v`, on which `B` acts by `μ`.
  have hpow (n : ℕ) (x : E) : X ((A ^ n) x) = (B ^ n) (X x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, ← LinearMap.comp_apply B, h,
        LinearMap.comp_apply]
  have hp (p : Polynomial K) (x : E) : X (Polynomial.aeval A p x) = Polynomial.aeval B p (X x) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a => simp [Polynomial.aeval_monomial, hpow]
  have h1 := hp (minpoly K A) v
  rw [minpoly.aeval, LinearMap.zero_apply, map_zero, aeval_apply_of_hasEigenvector hv] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right hv.2

variable {K E F : Type*} [Field K] [IsAlgClosed K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [AddCommGroup F] [Module K F]

/-- Let `X : E →ₗ[K] F` intertwine an endomorphism `A` of a finite-dimensional space over an
algebraically closed field with an endomorphism `B` of `F`. If a set `S` contains every eigenvalue
of `A`, then the range of `X` lies in the sum of the maximal generalized eigenspaces of `B` for the
scalars in `S`. -/
theorem range_le_biSup_maxGenEigenspace_of_comp_eq {A : End K E} {B : End K F} {X : E →ₗ[K] F}
    (h : B ∘ₗ X = X ∘ₗ A) {S : Set K} (hS : ∀ μ, A.HasEigenvalue μ → μ ∈ S) :
    LinearMap.range X ≤ ⨆ μ ∈ S, B.maxGenEigenspace μ :=
  range_le_biSup_maxGenEigenspace_of_iSup_eq_top h (iSup_maxGenEigenspace_eq_top A) hS

/-- Let `X : E →ₗ[K] F` be a nonzero linear map from a finite-dimensional space over an
algebraically closed field, with `A (X w) = X (B w) + z • X w` for all `w`. Then `z = a - b` for
spectral values `a` of `A` and `b` of `B`. -/
theorem exists_sub_mem_spectrum_of_intertwining (A : End K F) (B : End K E) (X : E →ₗ[K] F)
    {z : K} (hX : X ≠ 0) (h : ∀ w, A (X w) = X (B w) + z • X w) :
    ∃ a ∈ spectrum K A, ∃ b ∈ spectrum K B, z = a - b := by
  let U := LinearMap.range X
  have : Nontrivial U :=
    Submodule.nontrivial_iff_ne_bot.mpr fun he ↦ hX (LinearMap.range_eq_bot.mp he)
  have hAU : ∀ v ∈ U, A v ∈ U := by
    rintro _ ⟨w, rfl⟩
    exact ⟨B w + z • w, by rw [map_add, map_smul, h]⟩
  let A' : End K U := A.restrict hAU
  obtain ⟨a, ha⟩ := exists_eigenvalue A'
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hvA : A' v = a • v := mem_eigenspace_iff.mp hv.1
  have hne : (v : F) ≠ 0 := fun he ↦ hv.2 (Subtype.ext he)
  have ha' : A.HasEigenvector a (v : F) :=
    hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (congrArg Subtype.val hvA), hne⟩
  refine ⟨a, (hasEigenvalue_of_hasEigenvector ha').mem_spectrum, a - z, ?_, by ring⟩
  by_contra hz
  let C : End K E := algebraMap K (End K E) (a - z) - B
  let D : End K U := algebraMap K (End K U) a - A'
  have hC : Function.Surjective C := ((isUnit_iff C).mp (spectrum.notMem_iff.mp hz)).2
  have hD : Function.Surjective D := by
    rintro ⟨_, w, rfl⟩
    obtain ⟨t, rfl⟩ := hC w
    refine ⟨⟨X t, LinearMap.mem_range_self X t⟩, Subtype.ext ?_⟩
    simp only [D, C, LinearMap.sub_apply, algebraMap_end_apply, Submodule.coe_sub,
      Submodule.coe_smul, LinearMap.coe_restrict_apply, A', map_sub, map_smul, h]
    abel
  have hzero : D v = D 0 := by
    simp only [D, LinearMap.sub_apply, algebraMap_end_apply, hvA, sub_self, map_zero]
  exact hv.2 (LinearMap.injective_iff_surjective.mpr hD hzero)

end Module.End
