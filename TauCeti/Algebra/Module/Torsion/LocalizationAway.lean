/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Torsion of modules that become projective after inverting one element

Let `π` be an element of a commutative ring `R` and let `M` be a finitely presented `R`-module such
that `M[1/π]` is projective over `R[1/π]`. A splitting of a surjection `F[1/π] → M[1/π]` descends
to `M` up to a power of `π`: there is `σ : M → F` with `f ∘ σ = π ^ n`. Consequently, if `π` is a
nonzerodivisor, the torsion submodule of `M` is killed by a power of `π`, although `M` need not be
noetherian.

## Main results

* `Module.FinitePresentation.exists_comp_eq_pow_smul_id`: a surjection onto `M` splits up to a
  power of `π`.
* `Submodule.torsion_eq_ker_of_comp_eq_pow_smul_id`: such a splitting `σ : M → F` into a torsion
  free module has kernel the torsion submodule of `M`.
* `Submodule.exists_torsion_eq_torsionBy_pow`: the torsion submodule of `M` is the `π ^ n`-torsion
  for some `n`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Lemma 4.9 (ii).
-/

public section

variable {R M : Type*} [CommRing R] {π : R} [AddCommGroup M] [Module R M]

/-- **Splitting up to a power of `π`.** If `M` is finitely presented and `M[1/π]` is projective
over `R[1/π]`, then for every surjection `f : F → M` there are `n` and `σ : M → F` with
`f ∘ σ = π ^ n`. -/
theorem Module.FinitePresentation.exists_comp_eq_pow_smul_id [Module.FinitePresentation R M]
    (Rₚ : Type*) {Mₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.Away π Rₚ]
    [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ] (g : M →ₗ[R] Mₚ)
    [IsLocalizedModule (.powers π) g] [Module.Projective Rₚ Mₚ]
    {F : Type*} [AddCommGroup F] [Module R F] {f : F →ₗ[R] M} (hf : Function.Surjective f) :
    ∃ (n : ℕ) (σ : M →ₗ[R] F), f ∘ₗ σ = π ^ n • LinearMap.id := by
  -- The localized surjection splits, and the splitting comes from `σ : M → F` up to a power of `π`.
  let gF := TensorProduct.mk R Rₚ F 1
  have : IsLocalizedModule (.powers π) gF :=
    (isLocalizedModule_iff_isBaseChange (.powers π) Rₚ gF).mpr (TensorProduct.isBaseChange R F Rₚ)
  let f' := IsLocalizedModule.mapExtendScalars (.powers π) gF g Rₚ f
  have hf' : Function.Surjective f' := IsLocalizedModule.map_surjective (.powers π) gF g f hf
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f' LinearMap.id hf'
  obtain ⟨σ, ⟨_, a, rfl⟩, hσ⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    (.powers π) gF (s.restrictScalars R ∘ₗ g)
  -- So `f ∘ σ` and `π ^ a` agree in `M[1/π]`, hence in `M` after multiplying by a power of `π`.
  have h : g ∘ₗ (f ∘ₗ σ) = g ∘ₗ (π ^ a • LinearMap.id) := by
    ext x
    have h₁ : f' (gF (σ x)) = g (f (σ x)) := IsLocalizedModule.map_apply (.powers π) gF g f _
    have h₂ : gF (σ x) = π ^ a • s (g x) := congr($hσ x)
    have h₃ : f' (s (g x)) = g x := congr($hs (g x))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    rw [← h₁, h₂, LinearMap.map_smul_of_tower, h₃]
  obtain ⟨⟨_, b, rfl⟩, hb⟩ :=
    Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule (.powers π) g _ _ h
  exact ⟨b + a, π ^ b • σ, by rw [LinearMap.comp_smul, pow_add, mul_smul]; exact hb⟩

namespace Submodule

variable {F : Type*} [AddCommGroup F] [Module R F] {f : F →ₗ[R] M} {σ : M →ₗ[R] F} {n : ℕ}

/-- If `f ∘ σ = π ^ n` for a map `σ` from `M` to a torsion free module, then the kernel of `σ` is
the torsion submodule of `M`. -/
theorem torsion_eq_ker_of_comp_eq_pow_smul_id [Module.IsTorsionFree R F]
    (hπ : π ∈ nonZeroDivisors R) (hσ : f ∘ₗ σ = π ^ n • LinearMap.id) :
    torsion R M = LinearMap.ker σ := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨a, ha⟩ := (mem_torsion_iff x).mp hx
    refine (isRegular_iff_mem_nonZeroDivisors.mpr a.property).isSMulRegular ?_
    simpa [Submonoid.smul_def] using congrArg σ ha
  · refine (mem_torsion_iff x).mpr ⟨⟨π ^ n, pow_mem hπ n⟩, ?_⟩
    simpa [LinearMap.mem_ker.mp hx, Submonoid.smul_def] using congr($hσ x).symm

/-- If `f ∘ σ = π ^ n` for a map `σ` from `M` to a torsion free module, then the torsion submodule
of `M` is the `π ^ n`-torsion. -/
theorem torsion_eq_torsionBy_pow_of_comp_eq_pow_smul_id [Module.IsTorsionFree R F]
    (hπ : π ∈ nonZeroDivisors R) (hσ : f ∘ₗ σ = π ^ n • LinearMap.id) :
    torsion R M = torsionBy R M (π ^ n) := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦
    (mem_torsion_iff x).mpr ⟨⟨π ^ n, pow_mem hπ n⟩, hx⟩
  rw [torsion_eq_ker_of_comp_eq_pow_smul_id hπ hσ] at hx
  simpa [LinearMap.mem_ker.mp hx] using congr($hσ x).symm

/-- **The torsion is bounded.** Let `π` be a nonzerodivisor of `R` and `M` a finitely presented
`R`-module such that `M[1/π]` is projective over `R[1/π]`. Then the torsion submodule of `M` is the
`π ^ n`-torsion for some `n`. -/
theorem exists_torsion_eq_torsionBy_pow [Module.FinitePresentation R M]
    (hπ : π ∈ nonZeroDivisors R) (Rₚ : Type*) {Mₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ]
    [IsLocalization.Away π Rₚ] [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ]
    [IsScalarTower R Rₚ Mₚ] (g : M →ₗ[R] Mₚ) [IsLocalizedModule (.powers π) g]
    [Module.Projective Rₚ Mₚ] :
    ∃ n : ℕ, torsion R M = torsionBy R M (π ^ n) := by
  obtain ⟨_, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨n, σ, hσ⟩ := Module.FinitePresentation.exists_comp_eq_pow_smul_id (π := π) Rₚ g hf
  exact ⟨n, torsion_eq_torsionBy_pow_of_comp_eq_pow_smul_id hπ hσ⟩

end Submodule
