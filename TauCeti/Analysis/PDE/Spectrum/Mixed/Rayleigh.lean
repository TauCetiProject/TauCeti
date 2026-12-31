/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax
import TauCeti.Analysis.RCLike.SesquilinearForm

/-!
# The least mixed eigenvalue is the least Rayleigh quotient

Let `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` be a divergence-form operator on an open set
`Ω ⊆ ℝⁿ` with energy form `a(u, v)`, and let `H¹_Γ(Ω)` be the space of Sobolev functions vanishing
on `Γ` (`TauCeti.W1pVanishingOn`). The least mixed eigenvalue `λ₀(Γ)`
(`TauCeti.PDE.mixedEigenvalue` with index `0`) is defined as a min–max over subspaces of
`H¹_Γ(Ω)`. This file identifies it with the infimum of the Rayleigh quotient

`a(u, u) / ‖u‖²_{L²(Ω)}`, `u ∈ H¹_Γ(Ω)`, `u ≠ 0`.

The energy form is not assumed to be coercive on `H¹_Γ(Ω)`. This matters for `-Δ` with `Γ = ∅`, the
Neumann problem on a Lipschitz domain: on a nonempty bounded `Ω` the constants have zero energy, and
`λ₀(∅) = 0` (`TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`). For a form that is coercive on
`H¹_Γ(Ω)` with no shift, `λ₀(Γ)` is `TauCeti.PDE.firstMixedEigenvalue`
(`TauCeti.PDE.mixedEigenvalue_zero_eq_firstMixedEigenvalue`), whose Rayleigh principle is
`TauCeti.PDE.isLeast_rayleighQuotient_firstMixedEigenvalue`.

Three levels of hypotheses are kept apart.

* If the form is bounded below, `m ‖u‖² ≤ a(u, u)`, then `λ₀(Γ) ‖u‖² ≤ a(u, u)` on `H¹_Γ(Ω)`, and on
  a nonempty `Ω` missed by `Γ` no larger constant has this property: `λ₀(Γ)` is the infimum of the
  Rayleigh quotient. Neither symmetry nor compactness is used.
* If the form is moreover symmetric, the functions with `a(u, u) = λ₀(Γ) ‖u‖²` are exactly the
  solutions of `a(u, v) = λ₀(Γ) ⟪u, v⟫` for every `v ∈ H¹_Γ(Ω)`: the minimizers of the Rayleigh
  quotient are the eigenfunctions of `λ₀(Γ)`. This is the Cauchy–Schwarz inequality for the
  nonnegative form `a - λ₀(Γ) ⟪·, ·⟫`.
* If moreover the form is coercive after a shift and the value map `H¹(Ω) → L²(Ω)` is compact, the
  infimum is attained. For `-Δ` this holds on every nonempty bounded Lipschitz domain, for every
  `Γ` missing `Ω`.

## Main declarations

* `TauCeti.PDE.mixedEigenvalue_zero_mul_norm_value_sq_le`: `λ₀(Γ) ‖u‖² ≤ a(u, u)`.
* `TauCeti.PDE.isGLB_rayleighQuotient_mixedEigenvalue_zero`: `λ₀(Γ)` is the infimum of the Rayleigh
  quotient.
* `TauCeti.PDE.isLeast_rayleighQuotient_mixedEigenvalue_zero`: it is the minimum, under the Rellich
  property.
* `TauCeti.PDE.forall_energyFormH1_eq_mixedEigenvalue_zero_mul_iff`: the minimizers are the
  eigenfunctions.
* `TauCeti.PDE.mixedEigenvalue_laplacian_zero_mul_norm_value_sq_le`,
  `TauCeti.PDE.isLeast_rayleighQuotient_mixedEigenvalue_laplacian_zero` and
  `TauCeti.PDE.forall_inner_gradient_eq_mixedEigenvalue_zero_mul_iff`: the case of `-Δ`.
* `TauCeti.PDE.isLeast_rayleighQuotient_mixedEigenvalue_laplacian_zero_of_isLipschitzDomain`: on a
  nonempty bounded Lipschitz domain, `λ₀(Γ)` is the least `∫_Ω |∇u|² / ∫_Ω u²`.

## References

* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Chapter VI, §1
  (the first eigenvalue as the minimum of the Rayleigh quotient, with natural boundary conditions
  where none is imposed).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 6.5.1, Theorem 2 (the Dirichlet
  case, with the identification of the minimizers).
-/

public section

namespace TauCeti

namespace PDE

open Bornology MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

/-- At `k = 0` the constants admissible in the min–max are the upper bounds of the Rayleigh
quotients of single functions, since a line is an admissible subspace. -/
private theorem mixedEigenvalue_zero_eq_sInf :
    mixedEigenvalue mu Omega Γ a b c 0 =
      sInf {C : ℝ | ∃ u : W1pVanishingOn mu Omega 2 Γ, W1p.value (u : W1p mu Omega 2) ≠ 0 ∧
        energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) /
          ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤ C} := by
  rw [mixedEigenvalue_def]
  congr 1
  ext C
  constructor
  · rintro ⟨W, hW, hCW⟩
    have hne : W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)
        (Γ := Γ)).toLinearMap ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hW
      omega
    obtain ⟨_, ⟨v, hv, rfl⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hv0' : W1p.value (v : W1p mu Omega 2) ≠ 0 := by simpa using hv0
    exact ⟨v, hv0', (div_le_iff₀ (by positivity)).2 (hCW v hv)⟩
  · rintro ⟨u, hu, hC⟩
    refine ⟨ℝ ∙ u, ?_, fun v hv ↦ ?_⟩
    · rw [Submodule.map_span, image_singleton, finrank_span_singleton (by simpa using hu)]
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [div_le_iff₀ (by positivity)] at hC
      simp only [Submodule.coe_smul, energyFormH1_smul_left, energyFormH1_smul_right, map_smul,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hC (sq_nonneg t)]

/-! ### Forms bounded below -/

section BoundedBelow

variable {m : ℝ} (hm : ∀ v : W1pVanishingOn mu Omega 2 Γ,
  m * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 ≤
    energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2))
include hm

/-- **The least mixed eigenvalue bounds the energy from below.** If the energy form is bounded
below on `H¹_Γ(Ω)`, `m ‖v‖²_{L²} ≤ a(v, v)`, then `λ₀(Γ) ‖u‖²_{L²} ≤ a(u, u)` for every
`u ∈ H¹_Γ(Ω)`. Neither symmetry nor compactness is needed. -/
theorem mixedEigenvalue_zero_mul_norm_value_sq_le (u : W1pVanishingOn mu Omega 2 Γ) :
    mixedEigenvalue mu Omega Γ a b c 0 * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤
      energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) := by
  rcases eq_or_ne (W1p.value (u : W1p mu Omega 2)) 0 with hu | hu
  · simpa [hu] using hm u
  rw [← le_div_iff₀ (by positivity), mixedEigenvalue_zero_eq_sInf]
  refine csInf_le ⟨m, ?_⟩ ⟨u, hu, le_rfl⟩
  rintro C ⟨v, hv, hC⟩
  exact ((le_div_iff₀ (by positivity)).2 (hm v)).trans hC

/-- **The least mixed eigenvalue is the infimum of the Rayleigh quotient** `a(u, u) / ‖u‖²_{L²}`
over the nonzero `u ∈ H¹_Γ(Ω)`, for an energy form bounded below on `H¹_Γ(Ω)`, on a nonempty `Ω`
and for `Γ` missing `Ω`. Neither symmetry nor compactness is needed. -/
theorem isGLB_rayleighQuotient_mixedEigenvalue_zero (hΓ : Disjoint Γ Omega)
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    IsGLB {r : ℝ | ∃ u : W1pVanishingOn mu Omega 2 Γ, W1p.value (u : W1p mu Omega 2) ≠ 0 ∧
        energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) /
          ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 = r}
      (mixedEigenvalue mu Omega Γ a b c 0) := by
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (le_div_iff₀ (by positivity)).2 (mixedEigenvalue_zero_mul_norm_value_sq_le hm u)
  · obtain ⟨u, hu⟩ :=
      DFunLike.ne_iff.1 (W1pVanishingOn.valueL_ne_zero (mu := mu) (p := 2) hΓ hOmega)
    rw [mixedEigenvalue_zero_eq_sInf]
    refine le_csInf ⟨_, u, by simpa using hu, le_rfl⟩ ?_
    rintro C ⟨v, hv, hC⟩
    exact (hr ⟨v, hv, rfl⟩).trans hC

/-- **The minimizers of the Rayleigh quotient are the eigenfunctions of the least mixed
eigenvalue.** For a symmetric energy form with essentially bounded coefficients, bounded below on
`H¹_Γ(Ω)`, a function `u ∈ H¹_Γ(Ω)` satisfies `a(u, v) = λ₀(Γ) ⟪u, v⟫_{L²}` for every
`v ∈ H¹_Γ(Ω)` exactly when `a(u, u) = λ₀(Γ) ‖u‖²_{L²}`. No compactness is needed; without it `0`
may be the only such `u`. -/
theorem forall_energyFormH1_eq_mixedEigenvalue_zero_mul_iff
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hsymm : ∀ u v : W1pVanishingOn mu Omega 2 Γ,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (u : W1pVanishingOn mu Omega 2 Γ) :
    (∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
          mixedEigenvalue mu Omega Γ a b c 0 *
            ⟪W1p.value (u : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ↔
      energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) =
        mixedEigenvalue mu Omega Γ a b c 0 * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 := by
  -- The form `a - λ₀(Γ) ⟪·, ·⟫` is symmetric and nonnegative, so its kernel is its zero set.
  have hsub (v w : W1pVanishingOn mu Omega 2 Γ) :
      (mixedForm hcoeff Γ (-mixedEigenvalue mu Omega Γ a b c 0)).toLinearMap₁₂ v w =
        energyFormH1 a b c (v : W1p mu Omega 2) (w : W1p mu Omega 2) -
          mixedEigenvalue mu Omega Γ a b c 0 *
            ⟪W1p.value (v : W1p mu Omega 2), W1p.value (w : W1p mu Omega 2)⟫_ℝ := by
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, mixedForm_apply, neg_mul,
      sub_eq_add_neg]
  have h := LinearMap.forall_apply_eq_zero_iff_re_apply_self_eq_zero
    (a := (mixedForm hcoeff Γ (-mixedEigenvalue mu Omega Γ a b c 0)).toLinearMap₁₂)
    (fun v w ↦ by rw [hsub, hsub, hsymm, real_inner_comm, star_trivial])
    (fun v ↦ by
      rw [hsub, RCLike.re_to_real, real_inner_self_eq_norm_sq, sub_nonneg]
      exact mixedEigenvalue_zero_mul_norm_value_sq_le hm v) (u := u)
  simpa only [hsub, RCLike.re_to_real, real_inner_self_eq_norm_sq, sub_eq_zero] using h

end BoundedBelow

/-! ### The minimum under the Rellich property -/

/-- **The Rayleigh principle for the least mixed eigenvalue.** Let the energy form be symmetric on
`H¹_Γ(Ω)` and coercive there after a shift by `ω`, let `Ω` be nonempty with the Rellich property,
and let `Γ` miss `Ω`. Then `λ₀(Γ)` is the minimum of the Rayleigh quotient `a(u, u) / ‖u‖²_{L²}`
over the nonzero `u ∈ H¹_Γ(Ω)`. The form itself need not be coercive: for `-Δ` and `Γ = ∅` on a
bounded `Ω` the minimum is `0`, attained at the constants. -/
theorem isLeast_rayleighQuotient_mixedEigenvalue_zero {omega : ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hB : IsCoercive (mixedForm hcoeff Γ omega)) (hΓ : Disjoint Γ Omega)
    (hsymm : ∀ u v : W1pVanishingOn mu Omega 2 Γ,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    IsLeast {r : ℝ | ∃ u : W1pVanishingOn mu Omega 2 Γ, W1p.value (u : W1p mu Omega 2) ≠ 0 ∧
        energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) /
          ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 = r}
      (mixedEigenvalue mu Omega Γ a b c 0) := by
  have hglb := isGLB_rayleighQuotient_mixedEigenvalue_zero
    (neg_mul_norm_value_sq_le_energyFormH1 hcoeff hB) hΓ hOmega
  -- The Rayleigh quotient of the coercive shifted form, which is that of `a` plus `ω`, has a
  -- minimizer `u`.
  obtain ⟨⟨u, hu, hmin⟩, hle⟩ := hB.isLeast_rayleighQuotient
    (W1pVanishingOn.isCompactOperator_valueL hK)
    (fun v w ↦ by rw [mixedForm_apply, mixedForm_apply, hsymm, real_inner_comm])
    (W1pVanishingOn.valueL_ne_zero hΓ hOmega)
  have hquot (v : W1pVanishingOn mu Omega 2 Γ) (hv : W1p.value (v : W1p mu Omega 2) ≠ 0) :
      mixedForm hcoeff Γ omega v v / ‖W1pVanishingOn.valueL v‖ ^ 2 =
        energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) /
          ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 + omega := by
    rw [mixedForm_apply, real_inner_self_eq_norm_sq, W1pVanishingOn.valueL_apply]
    field_simp
  have hu' : W1p.value (u : W1p mu Omega 2) ≠ 0 := by simpa using hu
  refine ⟨⟨u, hu', le_antisymm (hglb.2 ?_) (hglb.1 ⟨u, hu', rfl⟩)⟩, hglb.1⟩
  rintro _ ⟨v, hv, rfl⟩
  have h := hle ⟨v, by simpa using hv, rfl⟩
  rw [← hmin, hquot u hu', hquot v hv] at h
  linarith

/-! ### The mixed Laplacian -/

section Laplacian

variable [DecidableEq ι]

/-- The Dirichlet integral is bounded below by `0`. -/
private theorem zero_mul_le_energyFormH1_laplacian (v : W1pVanishingOn mu Omega 2 Γ) :
    0 * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  rw [zero_mul, energyFormH1_one_zero_zero_eq_inner]
  exact real_inner_self_nonneg

/-- **The Poincaré–Friedrichs inequality with the least mixed eigenvalue**: for every open `Ω` and
every `Γ`, `λ₀(Γ) ∫_Ω u² ≤ ∫_Ω |∇u|²` for every `u ∈ H¹_Γ(Ω)`. It has content when
`λ₀(Γ) > 0`. -/
theorem mixedEigenvalue_laplacian_zero_mul_norm_value_sq_le (u : W1pVanishingOn mu Omega 2 Γ) :
    mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 0 * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤
      ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 := by
  simpa only [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] using
    mixedEigenvalue_zero_mul_norm_value_sq_le zero_mul_le_energyFormH1_laplacian u

/-- **The eigenfunctions of the least mixed eigenvalue of `-Δ` are the Rayleigh minimizers.** For
every open `Ω` and every `Γ`, `u ∈ H¹_Γ(Ω)` satisfies `∫_Ω ∇u · ∇v = λ₀(Γ) ∫_Ω u v` for every
`v ∈ H¹_Γ(Ω)` exactly when `∫_Ω |∇u|² = λ₀(Γ) ∫_Ω u²`. -/
theorem forall_inner_gradient_eq_mixedEigenvalue_zero_mul_iff (u : W1pVanishingOn mu Omega 2 Γ) :
    (∀ v : W1pVanishingOn mu Omega 2 Γ,
        ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
          mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 0 *
            ⟪W1p.value (u : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ↔
      ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 =
        mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 0 * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 := by
  simpa only [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] using
    forall_energyFormH1_eq_mixedEigenvalue_zero_mul_iff zero_mul_le_energyFormH1_laplacian
      (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega) (1 : Matrix ι ι ℝ))
      (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) u

/-- **The least mixed eigenvalue of `-Δ` is the least Rayleigh quotient.** On a nonempty domain
with the Rellich property, for every `Γ` missing `Ω`, `λ₀(Γ)` is the minimum of
`∫_Ω |∇u|² / ∫_Ω u²` over the nonzero `u ∈ H¹_Γ(Ω)`. -/
theorem isLeast_rayleighQuotient_mixedEigenvalue_laplacian_zero (hΓ : Disjoint Γ Omega)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    IsLeast {r : ℝ | ∃ u : W1pVanishingOn mu Omega 2 Γ, W1p.value (u : W1p mu Omega 2) ≠ 0 ∧
        ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 / ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 = r}
      (mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 0) := by
  simpa only [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] using
    isLeast_rayleighQuotient_mixedEigenvalue_zero _ isCoercive_mixedForm_laplacian_one hΓ
      (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) hK hOmega

/-- **The least mixed eigenvalue of `-Δ` on a bounded Lipschitz domain is the least Rayleigh
quotient.** On a nonempty bounded Lipschitz domain `Ω ⊆ ℝⁿ`, for every `Γ` missing `Ω`, for
instance every `Γ ⊆ ∂Ω`, `λ₀(Γ)` is the minimum of `∫_Ω |∇u|² / ∫_Ω u²` over the nonzero
`u ∈ H¹_Γ(Ω)`. Neither connectedness of `Ω` nor positive surface measure of `Γ` is assumed, so the
minimum may be `0`. -/
theorem isLeast_rayleighQuotient_mixedEigenvalue_laplacian_zero_of_isLipschitzDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (hΓ : Disjoint Γ Omega) :
    IsLeast {r : ℝ | ∃ u : W1pVanishingOn mu Omega 2 Γ, W1p.value (u : W1p mu Omega 2) ≠ 0 ∧
        ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 / ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 = r}
      (mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 0) :=
  isLeast_rayleighQuotient_mixedEigenvalue_laplacian_zero hΓ
    (W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hb) hOmega

end Laplacian

end PDE

end TauCeti
