/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Archimedean.SelfDual
public import TauCeti.Topology.Algebra.PontryaginDual.Pairing
import TauCeti.Analysis.SpecialFunctions.Complex.UnitaryAddChar
import TauCeti.LinearAlgebra.BilinearForm.Transfer

/-!
# Pontryagin self-duality of `ℝ` and `ℂ`

Every continuous additive character of `ℝ` with values in the unit circle is
`x ↦ 𝐞 (a x) = exp (2πi a x)` for exactly one real `a`
(`Real.existsUnique_eq_mulShift_fourierChar`): a continuous unitary character of a
finite-dimensional real vector space is `x ↦ exp (ℓ x * i)` for a linear form `ℓ`
(`AddChar.exists_eq_exp_mul_I`). Every continuous additive character of `ℂ` is
`z ↦ ψ_ℂ (w z) = exp (2πi Tr_{ℂ/ℝ} (w z))` for exactly one `w : ℂ`
(`TauCeti.existsUnique_eq_mulShift_complexTraceChar`); this is the real case applied to `ℂ` as a
real vector space with the trace form. The two maps `a ↦ 𝐞 (a ·)` and `w ↦ ψ_ℂ (w ·)` are
isomorphisms of topological groups onto the Pontryagin duals
(`Real.fourierCharContinuousMulEquiv`, `TauCeti.complexTraceCharContinuousMulEquiv`).

More generally, for a finite-dimensional real vector space `V` with its module topology and a
real bilinear pairing `B` for which `y ↦ B (·, y)` is injective, `y ↦ 𝐞 (B (·, y))` is a
topological isomorphism of `V` onto its Pontryagin dual
(`Real.fourierCharPairingContinuousMulEquiv`), and for a finite-dimensional complex vector space
`V` with its module topology and a complex bilinear pairing `B` with the same property, so is
`y ↦ ψ_ℂ (B (·, y))` (`TauCeti.complexTraceCharPairingContinuousMulEquiv`); the latter is the
former for the real bilinear form `Tr_{ℂ/ℝ} ∘ B` (`LinearMap.compBilinForm`), whose
`y ↦ Tr_{ℂ/ℝ} B (·, y)` is injective since transfer along the nonzero trace preserves right
separation (`LinearMap.separatingRight_compBilinForm_iff`).

## References

The real and complex self-dualities are adapted from `exists_realPontryaginDualEquiv` and
`exists_pontryaginDualEquiv_of_normedField` in `RiemannMasullo/AppA_AlgebraicNT/Sec3.lean` of the
Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo, at revision
6dfe34ef2e), which deduces them from Pontryagin biduality; here they come from the lifting of
one-parameter subgroups.

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §2.2, Lemma 2.2.1.
-/

public section

noncomputable section

open Complex Function Real AddChar
open scoped FourierTransform

namespace Real

/-- **Every continuous additive character of `ℝ` is `𝐞 (a ·)`.** -/
theorem exists_eq_mulShift_fourierChar {χ : AddChar ℝ Circle} (hχ : Continuous χ) :
    ∃ a, χ = 𝐞.mulShift a := by
  obtain ⟨ℓ, hℓ⟩ := (Circle.coeHom.compAddChar χ).exists_eq_exp_mul_I
    (continuous_subtypeVal.comp hχ) fun _ ↦ Circle.norm_coe _
  refine ⟨ℓ 1 / (2 * π), DFunLike.ext _ _ fun t ↦ Circle.ext ?_⟩
  have ht : ℓ t = t * ℓ 1 := by simpa using ℓ.map_smul t 1
  have hχt : (χ t : ℂ) = Complex.exp (ℓ t * I) := hℓ t
  rw [hχt, mulShift_apply, fourierChar_apply, ht]
  congr 1
  push_cast
  field_simp

/-- **Pontryagin duality of `ℝ`, as a statement about characters**: every continuous additive
character of `ℝ` is `𝐞 (a ·)` for exactly one `a`. -/
theorem existsUnique_eq_mulShift_fourierChar {χ : AddChar ℝ Circle} (hχ : Continuous χ) :
    ∃! a, χ = 𝐞.mulShift a :=
  existsUnique_eq_mulShift_of_exists fourierChar_ne_one (exists_eq_mulShift_fourierChar hχ)

/-- **Pontryagin self-duality of a real vector space.** For a finite-dimensional real vector
space `V` with its module topology and a bilinear pairing `B` for which `y ↦ B (·, y)` is
injective, `y ↦ 𝐞 (B (·, y))` is an isomorphism of topological groups from `V` onto its Pontryagin
dual. -/
def fourierCharPairingContinuousMulEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : Injective B.flip) :
    Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  pairingContinuousMulEquivOfModuleTopology 𝐞 B continuous_fourierChar fourierChar_ne_one
    (fun _ ↦ exists_eq_mulShift_fourierChar) hB

@[simp]
theorem fourierCharPairingContinuousMulEquiv_apply_apply {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : Injective B.flip) (y x : V) :
    fourierCharPairingContinuousMulEquiv B hB (.ofAdd y) (.ofAdd x) = 𝐞 (B x y) :=
  pairingContinuousMulEquivOfModuleTopology_apply_apply ..

/-- **Pontryagin self-duality of `ℝ`**: `a ↦ 𝐞 (a ·)` is an isomorphism of topological groups from
`ℝ` onto its Pontryagin dual. -/
def fourierCharContinuousMulEquiv : Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ) :=
  pairingContinuousMulEquiv 𝐞 (LinearMap.mul ℝ ℝ) continuous_fourierChar (by fun_prop)
    fourierChar_ne_one (fun _ ↦ exists_eq_mulShift_fourierChar)
    (LinearMap.flip_mul (R := ℝ) (A := ℝ) ▸ Algebra.lmul_injective)

@[simp]
theorem fourierCharContinuousMulEquiv_apply_apply (a x : ℝ) :
    fourierCharContinuousMulEquiv (.ofAdd a) (.ofAdd x) = 𝐞 (x * a) :=
  pairingContinuousMulEquiv_apply_apply ..

end Real

namespace TauCeti

section Pairing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsModuleTopology ℂ V]
  [FiniteDimensional ℂ V]

/-! A finite-dimensional complex vector space with its module topology, viewed as a real one. -/

local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

local instance : IsModuleTopology ℝ V := IsModuleTopology.restrictScalars ℝ ℂ V

local instance : FiniteDimensional ℝ V := Module.Finite.trans ℂ V

/-- **Pontryagin self-duality of a complex vector space.** For a finite-dimensional complex vector
space `V` with its module topology and a complex bilinear pairing `B` for which `y ↦ B (·, y)` is
injective, `y ↦ ψ_ℂ (B (·, y))` is an isomorphism of topological groups from `V` onto its
Pontryagin dual. -/
def complexTraceCharPairingContinuousMulEquiv (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hB : Injective B.flip) :
    Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  Real.fourierCharPairingContinuousMulEquiv ((Algebra.trace ℝ ℂ).compBilinForm B) <| by
    rwa [← LinearMap.ker_eq_bot, ← LinearMap.separatingRight_iff_flip_ker_eq_bot,
      LinearMap.separatingRight_compBilinForm_iff (Algebra.trace_ne_zero ℝ ℂ),
      LinearMap.separatingRight_iff_flip_ker_eq_bot, LinearMap.ker_eq_bot]

@[simp]
theorem complexTraceCharPairingContinuousMulEquiv_apply_apply (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hB : Injective B.flip) (y x : V) :
    complexTraceCharPairingContinuousMulEquiv B hB (.ofAdd y) (.ofAdd x) =
      complexTraceChar (B x y) := by
  rw [complexTraceChar_apply, ← Algebra.trace_complex_apply]
  exact Real.fourierCharPairingContinuousMulEquiv_apply_apply ..

end Pairing

/-- **Pontryagin self-duality of `ℂ`**: `w ↦ ψ_ℂ (w ·)` is an isomorphism of topological groups
from `ℂ` onto its Pontryagin dual. -/
def complexTraceCharContinuousMulEquiv :
    Multiplicative ℂ ≃ₜ* PontryaginDual (Multiplicative ℂ) :=
  complexTraceCharPairingContinuousMulEquiv (LinearMap.mul ℂ ℂ)
    (LinearMap.flip_mul (R := ℂ) (A := ℂ) ▸ Algebra.lmul_injective)

@[simp]
theorem complexTraceCharContinuousMulEquiv_apply_apply (w z : ℂ) :
    complexTraceCharContinuousMulEquiv (.ofAdd w) (.ofAdd z) = complexTraceChar (z * w) :=
  complexTraceCharPairingContinuousMulEquiv_apply_apply ..

/-- **Pontryagin duality of `ℂ`, as a statement about characters**: every continuous additive
character of `ℂ` is `ψ_ℂ (w ·)` for exactly one `w`. -/
theorem existsUnique_eq_mulShift_complexTraceChar {χ : AddChar ℂ Circle} (hχ : Continuous χ) :
    ∃! w, χ = complexTraceChar.mulShift w := by
  have hne : complexTraceChar ≠ 1 := by
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 fourierChar_ne_one
    refine fun h ↦ ht ?_
    have := DFunLike.congr_fun h ((t / 2 : ℝ) : ℂ)
    simpa [complexTraceChar_apply, mul_div_cancel₀] using this
  refine existsUnique_eq_mulShift_of_exists hne ?_
  obtain ⟨w, hw⟩ := complexTraceCharContinuousMulEquiv.surjective ⟨χ.toMonoidHom, hχ⟩
  refine ⟨w.toAdd, DFunLike.ext _ _ fun z ↦ ?_⟩
  have := DFunLike.congr_fun hw (.ofAdd z)
  rw [← ofAdd_toAdd w, complexTraceCharContinuousMulEquiv_apply_apply] at this
  rw [mulShift_apply, mul_comm]
  exact this.symm

end TauCeti
