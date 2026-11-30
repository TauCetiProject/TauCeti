/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Support

/-!
# Maximal-ideal localizations and support

Over a commutative semiring `R`, the canonical map from an `R`-module `M` into the product of its
localizations at the maximal ideals of `R` is always injective
(`LocalizedModule.piMaximal_injective`).
When `R` is a commutative ring and `M` is an `R`-module, restricting to the maximal ideals lying in
`Module.support R M` gives an equivalent target (`LocalizedModule.piMaximalEquivSupport`), so `M`
also injects into the product over maximal ideals in its support
(`LocalizedModule.piMaximalSupport_injective`). When that support is finite, this factors through
the direct sum (`LocalizedModule.directSumMaximalSupport`).

## Main definitions

* `LocalizedModule.piMaximal`: the canonical map `M →ₗ[R] Π m : MaximalSpectrum R, M_m`.
* `LocalizedModule.piMaximalSupport`: the canonical map into the product over maximal ideals in
  `Module.support R M`.
* `LocalizedModule.piMaximalToSupport`, `LocalizedModule.piMaximalEquivSupport`: projection and
  linear equivalence omitting maximal ideals outside `Module.support R M`.
* `LocalizedModule.directSumMaximalSupport`: the canonical map into the direct sum over maximal
  ideals in `Module.support R M`.

## Main results

* `LocalizedModule.piMaximal_injective`: injectivity of `M → Π m, M_m` over any commutative
  semiring.
* `LocalizedModule.piMaximalSupport_injective`: injectivity of `M → Π m ∈ Supp M, M_m`.
-/

public section

open scoped DirectSum

namespace LocalizedModule

section Semiring

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The canonical map from a module to the product of its localizations at all maximal ideals. -/
noncomputable def piMaximal :
    M →ₗ[R] ∀ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M :=
  LinearMap.pi fun m ↦ LocalizedModule.mkLinearMap m.asIdeal.primeCompl M

@[simp]
theorem piMaximal_apply (x : M) (m : MaximalSpectrum R) :
    piMaximal R M x m = LocalizedModule.mk x 1 := by
  simp [piMaximal]

/-- Over any commutative semiring, a module injects into the product of its localizations at the
maximal ideals. -/
theorem piMaximal_injective : Function.Injective (piMaximal R M) := by
  intro x y hxy
  let I : Ideal R :=
    { carrier := {r : R | r • x = r • y}
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, add_smul] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c {r} hr ↦ by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_smul] at hr ⊢
        rw [hr] }
  have htop : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hxm := congrFun hxy ⟨m, hm⟩
    rw [piMaximal_apply, piMaximal_apply, LocalizedModule.mk_eq] at hxm
    obtain ⟨⟨s, hs⟩, hsx⟩ := hxm
    simp only [Submonoid.smul_def, one_smul] at hsx
    exact hs (hle hsx)
  have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
  simpa [I] using h1

end Semiring

section Support

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical map from a module to the product of its localizations at the maximal ideals
lying in its support. -/
noncomputable def piMaximalSupport :
    M →ₗ[R]
      ∀ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M :=
  LinearMap.pi fun m ↦ LocalizedModule.mkLinearMap m.val.asIdeal.primeCompl M

@[simp]
theorem piMaximalSupport_apply (x : M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    piMaximalSupport R M x m = LocalizedModule.mk x 1 := by
  simp [piMaximalSupport]

/-- Over any commutative ring, a module injects into the product of its localizations at the
maximal ideals in its support. -/
theorem piMaximalSupport_injective : Function.Injective (piMaximalSupport R M) := by
  intro x y hxy
  refine piMaximal_injective R M (funext fun m ↦ ?_)
  by_cases hm : m.toPrimeSpectrum ∈ Module.support R M
  · exact congrFun hxy ⟨m, hm⟩
  · have : Subsingleton (LocalizedModule m.asIdeal.primeCompl M) :=
      (Module.notMem_support_iff (p := m.toPrimeSpectrum)).mp hm
    exact Subsingleton.elim _ _

/-- Projection from the product over all maximal ideals to the product over maximal ideals in
the support of `M`. -/
noncomputable def piMaximalToSupport :
    (∀ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M) →ₗ[R]
      ∀ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M where
  toFun f m := f m.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem piMaximalToSupport_apply
    (f : ∀ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    piMaximalToSupport R M f m = f m.val := by
  simp [piMaximalToSupport]

/-- Omitting maximal ideals outside `Module.support R M` gives a linear equivalence on the product
of localizations. -/
noncomputable def piMaximalEquivSupport :
    (∀ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M) ≃ₗ[R]
      ∀ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M where
  toLinearMap := piMaximalToSupport R M
  invFun g m := by
    classical
    exact if hm : m.toPrimeSpectrum ∈ Module.support R M then g ⟨m, hm⟩ else 0
  left_inv f := by
    classical
    ext m
    by_cases hm : m.toPrimeSpectrum ∈ Module.support R M
    · simp [piMaximalToSupport, hm]
    · have : Subsingleton (LocalizedModule m.asIdeal.primeCompl M) :=
        (Module.notMem_support_iff (p := m.toPrimeSpectrum)).mp hm
      exact Subsingleton.elim _ _
  right_inv g := by
    classical
    ext m
    exact dite_eq_left m.property

@[simp]
theorem piMaximalEquivSupport_apply
    (f : ∀ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    piMaximalEquivSupport R M f m = f m.val := by
  simp [piMaximalEquivSupport]

@[simp]
theorem piMaximalEquivSupport_comp_piMaximal :
    (piMaximalEquivSupport R M).toLinearMap.comp (piMaximal R M) = piMaximalSupport R M := by
  ext x m
  simp

/-- The canonical map from a module into the direct sum of its localizations at the maximal
ideals in its support, when that support is finite. -/
noncomputable def directSumMaximalSupport
    [Finite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}] :
    M →ₗ[R]
      ⨁ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M :=
  letI := Fintype.ofFinite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}
  (DirectSum.linearEquivFunOnFintype R _ _).symm.toLinearMap.comp (piMaximalSupport R M)

@[simp]
theorem directSumMaximalSupport_apply
    [Finite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}] (x : M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    directSumMaximalSupport R M x m = LocalizedModule.mk x 1 := by
  let := Fintype.ofFinite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}
  simpa [directSumMaximalSupport] using
    congrFun ((DirectSum.linearEquivFunOnFintype R _ _).apply_symm_apply
      (piMaximalSupport R M x)) m

end Support

end LocalizedModule
