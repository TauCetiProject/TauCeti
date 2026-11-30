/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ArchimedeanSelfDual
public import TauCeti.Topology.Algebra.PontryaginDual.Pairing
import TauCeti.Geometry.Lie.Exponential.Units.Complex
public import Mathlib.RingTheory.Trace.Basic

/-!
# Pontryagin self-duality of `ℝ` and `ℂ`

Every continuous additive character of `ℝ` with values in the unit circle is
`x ↦ 𝐞 (a x) = exp (2πi a x)` for exactly one real `a`
(`Real.existsUnique_eq_mulShift_fourierChar`): a continuous homomorphism `ℝ → ℂˣ` is
`t ↦ exp (t s)` (`TauCeti.existsUnique_eq_expUnitHom_complex`) and it has modulus one exactly
when `s` is purely imaginary. Every continuous additive character of `ℂ` is
`z ↦ ψ_ℂ (w z) = exp (2πi Tr_{ℂ/ℝ} (w z))` for exactly one `w : ℂ`
(`TauCeti.existsUnique_eq_mulShift_complexTraceChar`); this is the real case applied to `ℂ` as a
real vector space with the nondegenerate trace form. The two maps `a ↦ 𝐞 (a ·)` and
`w ↦ ψ_ℂ (w ·)` are isomorphisms of topological groups onto the Pontryagin duals
(`Real.fourierCharContinuousMulEquiv`, `TauCeti.complexTraceCharContinuousMulEquiv`). This is the
first clause of AnalyticNumberTheoryPartII §5.3g at the archimedean places, for `V = F_v` and
`B (x, y) = x y`.

More generally, for a finite-dimensional real vector space `V` with a nondegenerate bilinear form
`B`, `y ↦ 𝐞 (B (·, y))` is a topological isomorphism of `V` onto its Pontryagin dual
(`Real.fourierCharPairingContinuousMulEquiv`), and for a finite-dimensional complex vector space
`V` with a nondegenerate complex bilinear form `B`, so is `y ↦ ψ_ℂ (B (·, y))`
(`TauCeti.complexTraceCharPairingContinuousMulEquiv`); the latter is the former for the real
bilinear form `Tr_{ℂ/ℝ} ∘ B`.

## References

The real and complex self-dualities are adapted from `exists_realPontryaginDualEquiv` and the
complex case of `complexTamagawaMeasure_selfDual` in `RiemannMasullo/AppA_AlgebraicNT/Sec3.lean`
of the Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo), which deduces
them from Pontryagin biduality; here they come from the lifting of one-parameter subgroups.

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §2.2, Lemma 2.2.1.
-/

@[expose] public section

noncomputable section

open Complex Function Real AddChar
open scoped FourierTransform

namespace Real

/-- **Every continuous additive character of `ℝ` is `𝐞 (a ·)`.** -/
theorem exists_eq_mulShift_fourierChar {χ : AddChar ℝ Circle} (hχ : Continuous χ) :
    ∃ a, χ = 𝐞.mulShift a := by
  -- `χ` as a continuous homomorphism into `ℂˣ` is `t ↦ exp (t s)`.
  let φ : Multiplicative ℝ →ₜ* ℂˣ :=
    { toFun t := Circle.toUnits (χ t.toAdd)
      map_one' := by simp
      map_mul' s t := by simp [AddChar.map_add_eq_mul]
      continuous_toFun := by
        have h : Continuous fun t : Multiplicative ℝ ↦ ((χ t.toAdd : Circle) : ℂ) :=
          continuous_subtypeVal.comp (hχ.comp continuous_toAdd)
        exact Units.continuous_iff.2 ⟨h, h.inv₀ fun t ↦ Circle.coe_ne_zero _⟩ }
  obtain ⟨s, hs, -⟩ := TauCeti.existsUnique_eq_expUnitHom_complex φ
  have hχs (t : ℝ) : (χ t : ℂ) = Complex.exp (t * s) := by
    have := congrArg (fun f : Multiplicative ℝ →ₜ* ℂˣ ↦ (f (.ofAdd t) : ℂ)) hs
    rw [TauCeti.coe_expUnitHom_complex] at this
    exact this
  -- The modulus `exp (t Re s)` is one, so `s` is purely imaginary.
  have hre : s.re = 0 := by
    have h := congrArg (‖·‖) (hχs 1)
    simp only [Circle.norm_coe, ofReal_one, one_mul, Complex.norm_exp] at h
    simpa using h.symm
  refine ⟨s.im / (2 * π), DFunLike.ext _ _ fun t ↦ Circle.ext ?_⟩
  have hs' : s = (s.im : ℂ) * I := Complex.ext (by simp [hre]) (by simp)
  rw [hχs, mulShift_apply, fourierChar_apply]
  congr 1
  conv_lhs => rw [hs']
  push_cast
  field_simp

/-- **Pontryagin duality of `ℝ`, as a statement about characters**: every continuous additive
character of `ℝ` is `𝐞 (a ·)` for exactly one `a`. -/
theorem existsUnique_eq_mulShift_fourierChar {χ : AddChar ℝ Circle} (hχ : Continuous χ) :
    ∃! a, χ = 𝐞.mulShift a := by
  obtain ⟨a, rfl⟩ := exists_eq_mulShift_fourierChar hχ
  exact ⟨a, rfl, fun b hb ↦ (to_mulShift_inj_of_isPrimitive
    (IsPrimitive.of_ne_one fourierChar_ne_one) hb).symm⟩

/-- **Pontryagin self-duality of a real vector space.** For a finite-dimensional real vector
space `V` and a nondegenerate bilinear form `B`, `y ↦ 𝐞 (B (·, y))` is an isomorphism of
topological groups from `V` onto its Pontryagin dual. -/
def fourierCharPairingContinuousMulEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) :
    Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  pairingContinuousMulEquiv 𝐞 B continuous_fourierChar
    (IsModuleTopology.continuous_bilinear_of_finite_left B) fourierChar_ne_one
    (fun _ ↦ exists_eq_mulShift_fourierChar) (LinearMap.BilinForm.Nondegenerate.bijective_flip hB)

/-- **Pontryagin self-duality of `ℝ`**: `a ↦ 𝐞 (a ·)` is an isomorphism of topological groups from
`ℝ` onto its Pontryagin dual. -/
def fourierCharContinuousMulEquiv : Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ) :=
  pairingContinuousMulEquiv 𝐞 (LinearMap.mul ℝ ℝ) continuous_fourierChar (by fun_prop)
    fourierChar_ne_one (fun _ ↦ exists_eq_mulShift_fourierChar) bijective_flip_mul

@[simp]
theorem fourierCharContinuousMulEquiv_apply_apply (a x : ℝ) :
    fourierCharContinuousMulEquiv (.ofAdd a) (.ofAdd x) = 𝐞 (x * a) :=
  rfl

end Real

namespace TauCeti

/-- The trace form of `ℂ / ℝ` is nondegenerate. -/
theorem traceForm_complex_nondegenerate : (Algebra.traceForm ℝ ℂ).Nondegenerate :=
  traceForm_nondegenerate ℝ ℂ

/-- `ψ_ℂ (x y)` is `𝐞` of the trace form. -/
theorem complexTraceChar_mul (x y : ℂ) :
    complexTraceChar (x * y) = 𝐞 (Algebra.traceForm ℝ ℂ x y) := by
  simp [complexTraceChar_apply, Algebra.traceForm_apply, Algebra.trace_complex_apply]

/-- **Pontryagin self-duality of `ℂ`**: `w ↦ ψ_ℂ (w ·)` is an isomorphism of topological groups
from `ℂ` onto its Pontryagin dual. It is `y ↦ 𝐞 (Tr (· y))` for the trace form of `ℂ / ℝ`. -/
def complexTraceCharContinuousMulEquiv :
    Multiplicative ℂ ≃ₜ* PontryaginDual (Multiplicative ℂ) :=
  have : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional
  pairingContinuousMulEquiv 𝐞 (Algebra.traceForm ℝ ℂ) continuous_fourierChar
    (IsModuleTopology.continuous_bilinear_of_finite_left _) fourierChar_ne_one
    (fun _ ↦ Real.exists_eq_mulShift_fourierChar)
    (LinearMap.BilinForm.Nondegenerate.bijective_flip traceForm_complex_nondegenerate)

@[simp]
theorem complexTraceCharContinuousMulEquiv_apply_apply (w z : ℂ) :
    complexTraceCharContinuousMulEquiv (.ofAdd w) (.ofAdd z) = complexTraceChar (z * w) := by
  rw [complexTraceChar_mul]
  rfl

/-- **Pontryagin duality of `ℂ`, as a statement about characters**: every continuous additive
character of `ℂ` is `ψ_ℂ (w ·)` for exactly one `w`. -/
theorem existsUnique_eq_mulShift_complexTraceChar {χ : AddChar ℂ Circle} (hχ : Continuous χ) :
    ∃! w, χ = complexTraceChar.mulShift w := by
  have hne : complexTraceChar ≠ 1 := by
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 fourierChar_ne_one
    refine fun h ↦ ht ?_
    have := DFunLike.congr_fun h ((t / 2 : ℝ) : ℂ)
    simpa [complexTraceChar_apply, mul_div_cancel₀] using this
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb ↦
    to_mulShift_inj_of_isPrimitive (IsPrimitive.of_ne_one hne) (ha.symm.trans hb)
  let χ' : PontryaginDual (Multiplicative ℂ) := ⟨χ.toMonoidHom, hχ⟩
  obtain ⟨w, hw⟩ := complexTraceCharContinuousMulEquiv.surjective χ'
  refine ⟨w.toAdd, DFunLike.ext _ _ fun z ↦ ?_⟩
  have := DFunLike.congr_fun hw (.ofAdd z)
  rw [← ofAdd_toAdd w, complexTraceCharContinuousMulEquiv_apply_apply] at this
  rw [mulShift_apply, mul_comm, this]
  rfl

section Pairing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The real bilinear form `Tr_{ℂ/ℝ} ∘ B` of a complex bilinear form `B`. -/
def complexTraceBilinForm (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) : LinearMap.BilinForm ℝ V :=
  (B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ)

omit [FiniteDimensional ℂ V] in
@[simp]
theorem complexTraceBilinForm_apply (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    complexTraceBilinForm B x y = 2 * (B x y).re := by
  simp [complexTraceBilinForm, Algebra.trace_complex_apply]

/-- If `y ↦ B (·, y)` is injective, then so is `y ↦ Tr_{ℂ/ℝ} B (·, y)`, and hence it is a
bijection onto the real dual space. -/
theorem bijective_flip_complexTraceBilinForm {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ}
    (hB : Function.Injective B.flip) : Function.Bijective (complexTraceBilinForm B).flip := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hinj : Function.Injective (complexTraceBilinForm B).flip := by
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ hB ?_
    rw [map_zero]
    ext x
    have h1 := LinearMap.congr_fun hy x
    have h2 := LinearMap.congr_fun hy (I • x)
    rw [LinearMap.BilinForm.flip_apply, complexTraceBilinForm_apply, LinearMap.zero_apply]
      at h1 h2
    rw [LinearMap.flip_apply, LinearMap.zero_apply]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at h2
    apply Complex.ext <;> simp <;> linarith
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).1 hinj⟩

/-- **Pontryagin self-duality of a complex vector space.** For a finite-dimensional complex vector
space `V` and a complex bilinear form `B` for which `y ↦ B (·, y)` is injective,
`y ↦ ψ_ℂ (B (·, y))` is an isomorphism of topological groups from `V` onto its Pontryagin dual. -/
def complexTraceCharPairingContinuousMulEquiv (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hB : Function.Injective B.flip) :
    Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  pairingContinuousMulEquiv 𝐞 (complexTraceBilinForm B) continuous_fourierChar
    (IsModuleTopology.continuous_bilinear_of_finite_left _) fourierChar_ne_one
    (fun _ ↦ Real.exists_eq_mulShift_fourierChar) (bijective_flip_complexTraceBilinForm hB)

theorem complexTraceCharPairingContinuousMulEquiv_apply_apply (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hB : Function.Injective B.flip) (y x : V) :
    complexTraceCharPairingContinuousMulEquiv B hB (.ofAdd y) (.ofAdd x) =
      complexTraceChar (B x y) := by
  rw [complexTraceChar_apply, ← complexTraceBilinForm_apply]
  rfl

end Pairing

end TauCeti
