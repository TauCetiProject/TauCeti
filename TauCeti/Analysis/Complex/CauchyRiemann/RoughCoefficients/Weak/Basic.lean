/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Weak solutions of real Cauchy–Riemann equations with Sobolev coefficients

Let `Ω ⊆ ℂ` be open, write `z = s + i t`, and let `V` be a finite-dimensional real inner product
space. For coefficient fields `J, S : ℂ → (V →L[ℝ] V)` consider the real linear Cauchy–Riemann
operator

`D ξ = ∂_s ξ + J ∂_t ξ + S ξ`.

When `J` is only weakly differentiable, with weak derivative `DJ`, integration by parts against a
smooth compactly supported `φ : ℂ → V` gives the formal adjoint

`D* φ = -∂_s φ - Jᵀ ∂_t φ - (∂_t J)ᵀ φ + Sᵀ φ`,

where `ᵀ` is the Hilbert adjoint `ContinuousLinearMap.adjoint` and `∂_t J = DJ · I`. The
`∂_t J` term comes from moving `∂_t` across the rough coefficient `J`; it cannot be omitted. This
file defines `TauCeti.crFormalAdjoint` and the weak equation

`TauCeti.IsWeakCRSolution q Ω J DJ S ξ η`: `ξ` is locally `L^q`, `η` is locally integrable, and
for every test function `φ ∈ 𝓓(Ω, V)` the pairing `⟪D* φ, ξ⟫` is integrable with
`∫ ⟪D* φ, ξ⟫ = ∫ ⟪φ, η⟫`.

This is the weak formulation used for interior regularity of the real Cauchy–Riemann equation
with Sobolev coefficients (McDuff–Salamon, §B.4). The weak equation itself makes no regularity
assumption on the coefficients. The theorems consuming it take
`TauCeti.IsSobolevCRCoefficients p Ω J DJ S`: `DJ` is a weak derivative of `J` on `Ω`, and `J`,
`DJ` and `S` are locally `Lᵖ`. With a Hölder triple `1/p + 1/q = 1/r` and `1 ≤ r` every pairing
in the weak equation is then integrable. For `p > 2` and `p/(p-1) < q`, the exponents of
McDuff–Salamon's regularity theorem, `r > 1`. Neither continuity of `J` nor `J² = -1` is needed
for the statements here.

## Main results

* `TauCeti.IsSobolevCRCoefficients.integral_inner_crFormalAdjoint`: Green's formula. If `ξ` has
  a weak derivative `Dξ`, with `ξ` and `Dξ` locally `L^q`, then
  `∫ ⟪D* φ, ξ⟫ = ∫ ⟪φ, Dξ 1 + J (Dξ I) + S ξ⟫`.
* `TauCeti.IsSobolevCRCoefficients.isWeakCRSolution_iff_ae`: for such `ξ`, the weak equation
  holds exactly when `Dξ 1 + J (Dξ I) + S ξ = η` almost everywhere on `Ω` (parameterized version:
  `TauCeti.IsSobolevCRCoefficients.isWeakCRSolution_iff_ae_of_hasWeakLineDerivOn`).
* `TauCeti.IsSobolevCRCoefficients.isWeakLinearCauchyRiemannOn_iff`: the solutions of the linear
  equation in the sense of `TauCeti.IsWeakLinearCauchyRiemannOn` are exactly the continuous weak
  solutions of the homogeneous weak equation with a locally `L^q` weak derivative, and
  `TauCeti.IsWeakCauchyRiemannOn.isWeakCRSolution` extracts `IsWeakCRSolution` from a weak
  nonlinear equation with frozen coefficients.
* `TauCeti.isWeakCRSolution_iff_of_contDiffOn`: for `C¹` coefficients `J`, continuous `S`, `C¹`
  `ξ` and continuous `η`, the weak equation with `DJ = fderiv ℝ J` is the classical equation
  `∂_s ξ + J ∂_t ξ + S ξ = η` at every point of `Ω`. Its coefficients are Sobolev coefficients
  for every exponent (`TauCeti.IsSobolevCRCoefficients.of_contDiffOn`).
* `TauCeti.integrable_inner_crFormalAdjoint_of_memLpLoc`: for locally `Lᵖ` coefficients and
  `1/p + 1/q ≤ 1` the pairing `⟪D* φ, ξ⟫` is integrable for every locally `L^q` field `ξ`, with no
  relation between `J` and `DJ`.
* `TauCeti.IsSobolevCRCoefficients.memLpLoc_deriv_apply`: the directional weak derivatives
  `DJ · e` of the coefficient are locally `Lᵖ`; `TauCeti.IsSobolevCRCoefficients.of_memWkpLoc`
  packages `W^{1,p}_loc` / `Lᵖ_loc` coefficients, `TauCeti.IsSobolevCRCoefficients.memWkpLoc_coeff`
  recovers `J ∈ W^{1,p}_loc`, `TauCeti.isSobolevCRCoefficients_iff` characterizes
  `IsSobolevCRCoefficients` by these three conditions, and
  `TauCeti.IsSobolevCRCoefficients.add_zeroth` changes the zeroth-order coefficient by a locally
  `Lᵖ` field, which adds its adjoint to the formal adjoint (`TauCeti.crFormalAdjoint_add_zeroth`).
* Linearity in `(ξ, η)` (`TauCeti.IsWeakCRSolution.add`, `.const_smul`, `.neg`, `.sub`), and
  moving a locally `Lᵖ` term `A ξ` into the zeroth-order coefficient
  (`TauCeti.IsWeakCRSolution.add_zeroth`),
  restriction to open subsets (`TauCeti.IsWeakCRSolution.mono`,
  `TauCeti.IsSobolevCRCoefficients.mono`), changing the exponent
  (`TauCeti.IsWeakCRSolution.mono_exponent`, `TauCeti.IsWeakCRSolution.of_memLpLoc`),
  replacing coefficients on null subsets (`TauCeti.IsSobolevCRCoefficients.congr_ae`), and
  invariance of the weak equation under changes of `J`, `DJ`, `S`, `ξ` and `η` on null subsets of
  `Ω` (`TauCeti.isWeakCRSolution_congr_ae`).

The proofs test against vector-valued test functions through the inner-product form of the weak
derivative identity (`TauCeti.HasWeakLineDerivOn.integral_inner_lineDeriv_eq_neg`) and the
fundamental lemma (`TauCeti.ae_eq_of_forall_integral_inner_eq`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4 (Lemma B.4.6, Proposition B.4.9).
-/

public noncomputable section

open MeasureTheory TopologicalSpace Complex
open scoped InnerProductSpace ContDiff Distributions ENNReal NNReal

namespace TauCeti

/-! ### The formal adjoint and the weak equation -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω Ω' : Opens ℂ} {p q r : ℝ≥0∞}
  {J J' S S' : ℂ → V →L[ℝ] V} {DJ DJ' : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ ξ' η η' : ℂ → V}

/-- The **formal adjoint** of the real Cauchy–Riemann operator `∂_s + J ∂_t + S`, whose
coefficient `J` has (weak) derivative `DJ`, applied to `φ : ℂ → V`:

`D* φ = -∂_s φ - Jᵀ ∂_t φ - (∂_t J)ᵀ φ + Sᵀ φ`,

with `∂_s = fderiv ℝ · · 1`, `∂_t = fderiv ℝ · · I`, `∂_t J = DJ · I` and `ᵀ` the Hilbert
adjoint. It is meant for smooth `φ`; `J`, `DJ` and `S` may be arbitrary functions. -/
def crFormalAdjoint (J : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (S : ℂ → V →L[ℝ] V)
    (φ : ℂ → V) (z : ℂ) : V :=
  -fderiv ℝ φ z 1 - ContinuousLinearMap.adjoint (J z) (fderiv ℝ φ z I) -
    ContinuousLinearMap.adjoint (DJ z I) (φ z) + ContinuousLinearMap.adjoint (S z) (φ z)

/-- The pointwise defining equation of `TauCeti.crFormalAdjoint`. -/
theorem crFormalAdjoint_def (φ : ℂ → V) (z : ℂ) :
    crFormalAdjoint J DJ S φ z =
      -fderiv ℝ φ z 1 - ContinuousLinearMap.adjoint (J z) (fderiv ℝ φ z I) -
        ContinuousLinearMap.adjoint (DJ z I) (φ z) +
          ContinuousLinearMap.adjoint (S z) (φ z) := (rfl)

/-- Pairing the formal adjoint with a vector moves every adjoint to the other side. -/
theorem inner_crFormalAdjoint (φ : ℂ → V) (z : ℂ) (w : V) :
    ⟪crFormalAdjoint J DJ S φ z, w⟫_ℝ =
      -⟪fderiv ℝ φ z 1, w⟫_ℝ - ⟪fderiv ℝ φ z I, J z w⟫_ℝ - ⟪φ z, DJ z I w⟫_ℝ +
        ⟪φ z, S z w⟫_ℝ := by
  simp only [crFormalAdjoint, inner_add_left, inner_sub_left, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- Adding a field `A` to the zeroth-order coefficient adds `Aᵀ φ` to the formal adjoint. -/
theorem crFormalAdjoint_add_zeroth (A : ℂ → V →L[ℝ] V) (φ : ℂ → V) (z : ℂ) :
    crFormalAdjoint J DJ (fun z => S z + A z) φ z =
      crFormalAdjoint J DJ S φ z + ContinuousLinearMap.adjoint (A z) (φ z) := by
  rw [crFormalAdjoint_def, crFormalAdjoint_def, map_add, add_apply, add_assoc]

/-- The pairing form of `TauCeti.crFormalAdjoint_add_zeroth`. -/
theorem inner_crFormalAdjoint_add_zeroth (A : ℂ → V →L[ℝ] V) (φ : ℂ → V) (z : ℂ) (w : V) :
    ⟪crFormalAdjoint J DJ (fun z => S z + A z) φ z, w⟫_ℝ =
      ⟪crFormalAdjoint J DJ S φ z, w⟫_ℝ + ⟪φ z, A z w⟫_ℝ := by
  rw [crFormalAdjoint_add_zeroth, inner_add_left, ContinuousLinearMap.adjoint_inner_left]

/-- The formal adjoint of a function vanishes off its topological support. -/
theorem crFormalAdjoint_of_notMem_tsupport {φ : ℂ → V} {z : ℂ} (hz : z ∉ tsupport φ) :
    crFormalAdjoint J DJ S φ z = 0 := by
  simp [crFormalAdjoint, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]

/-- `IsWeakCRSolution q Ω J DJ S ξ η` says that `ξ` is a **weak solution** of
`∂_s ξ + J ∂_t ξ + S ξ = η` on the open set `Ω`, with `DJ` standing for the weak derivative of
`J`: `ξ` is locally `L^q` on `Ω`, `η` is locally integrable on `Ω`, and for every test function
`φ ∈ 𝓓(Ω, V)` the pairing `⟪D* φ, ξ⟫` is integrable with

`∫ ⟪D* φ, ξ⟫ = ∫ ⟪φ, η⟫`,

where `D*` is `TauCeti.crFormalAdjoint J DJ S`.

The integrability of `ξ`, `η` and `⟪D* φ, ξ⟫` is part of the definition, since the Bochner
integral of a non-integrable function is `0`. The coefficients are unconstrained here; the
theorems using the weak equation assume `TauCeti.IsSobolevCRCoefficients p Ω J DJ S` and the
Hölder condition `p⁻¹ + q⁻¹ ≤ 1`, under which the pairing is automatically integrable for every
locally `L^q` field `ξ` (`TauCeti.IsSobolevCRCoefficients.integrable_inner_crFormalAdjoint`). -/
def IsWeakCRSolution (q : ℝ≥0∞) (Ω : Opens ℂ) (J : ℂ → V →L[ℝ] V)
    (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (S : ℂ → V →L[ℝ] V) (ξ η : ℂ → V) : Prop :=
  MemLpLoc q Ω ξ ∧ LocallyIntegrableOn η Ω ∧
    ∀ φ : 𝓓(Ω, V), Integrable (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) ∧
      ∫ z, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ = ∫ z, ⟪(φ : ℂ → V) z, η z⟫_ℝ

/-- The constructor-and-eliminator form of `TauCeti.IsWeakCRSolution`. -/
theorem isWeakCRSolution_iff : IsWeakCRSolution q Ω J DJ S ξ η ↔
    MemLpLoc q Ω ξ ∧ LocallyIntegrableOn η Ω ∧
      ∀ φ : 𝓓(Ω, V), Integrable (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) ∧
        ∫ z, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ = ∫ z, ⟪(φ : ℂ → V) z, η z⟫_ℝ :=
  Iff.rfl

namespace IsWeakCRSolution

/-- A weak solution is locally `L^q`. -/
theorem memLpLoc (h : IsWeakCRSolution q Ω J DJ S ξ η) : MemLpLoc q Ω ξ := h.1

/-- The right-hand side of a weak equation is locally integrable. -/
theorem locallyIntegrableOn (h : IsWeakCRSolution q Ω J DJ S ξ η) :
    LocallyIntegrableOn η Ω := h.2.1

/-- The pairing of the formal adjoint of a test function with a weak solution is integrable. -/
theorem integrable_inner_crFormalAdjoint (h : IsWeakCRSolution q Ω J DJ S ξ η) (φ : 𝓓(Ω, V)) :
    Integrable (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) := (h.2.2 φ).1

/-- The integral identity defining a weak solution. -/
theorem integral_inner_crFormalAdjoint (h : IsWeakCRSolution q Ω J DJ S ξ η) (φ : 𝓓(Ω, V)) :
    ∫ z, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ = ∫ z, ⟪(φ : ℂ → V) z, η z⟫_ℝ := (h.2.2 φ).2

/-- A weak solution on `Ω` is a weak solution on every open subset of `Ω`. -/
theorem mono (h : IsWeakCRSolution q Ω J DJ S ξ η) (hΩ : Ω' ≤ Ω) :
    IsWeakCRSolution q Ω' J DJ S ξ η :=
  ⟨h.memLpLoc.mono_set hΩ, h.locallyIntegrableOn.mono_set hΩ, fun φ =>
    h.2.2 ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩⟩

/-- A weak solution for the exponent `q` is a weak solution for every smaller exponent. -/
theorem mono_exponent (h : IsWeakCRSolution q Ω J DJ S ξ η) (hrq : r ≤ q) :
    IsWeakCRSolution r Ω J DJ S ξ η :=
  ⟨h.memLpLoc.mono_exponent hrq, h.locallyIntegrableOn, h.2.2⟩

/-- A weak solution for the exponent `q` that is locally `Lʳ` is a weak solution for the
exponent `r`: only the integrability of `ξ` depends on the exponent. -/
theorem of_memLpLoc (h : IsWeakCRSolution q Ω J DJ S ξ η) (hr : MemLpLoc r Ω ξ) :
    IsWeakCRSolution r Ω J DJ S ξ η :=
  ⟨hr, h.2⟩

/-- The weak equation is homogeneous in `(ξ, η)`. -/
theorem const_smul (h : IsWeakCRSolution q Ω J DJ S ξ η) (c : ℝ) :
    IsWeakCRSolution q Ω J DJ S (c • ξ) (c • η) := by
  refine ⟨h.memLpLoc.const_smul c, h.locallyIntegrableOn.smul c, fun φ => ⟨?_, ?_⟩⟩
  · simpa only [Pi.smul_apply, inner_smul_right] using
      (h.integrable_inner_crFormalAdjoint φ).const_mul c
  · simp only [Pi.smul_apply, inner_smul_right, integral_const_mul,
      h.integral_inner_crFormalAdjoint φ]

/-- The weak equation is compatible with negation of `(ξ, η)`. -/
theorem neg (h : IsWeakCRSolution q Ω J DJ S ξ η) : IsWeakCRSolution q Ω J DJ S (-ξ) (-η) := by
  simpa using h.const_smul (-1)

end IsWeakCRSolution

/-- `ξ = 0` is a weak solution of the homogeneous equation. -/
@[simp]
theorem isWeakCRSolution_zero : IsWeakCRSolution q Ω J DJ S 0 0 :=
  ⟨memLpLoc_zero, locallyIntegrableOn_zero, fun φ => by simp⟩

/-- Replacing the coefficients, the solution or the right-hand side by functions agreeing with
them almost everywhere on `Ω` does not change the weak equation: test functions vanish off `Ω`,
so only values on `Ω` enter. -/
theorem isWeakCRSolution_congr_ae (hJ : J =ᵐ[volume.restrict Ω] J')
    (hDJ : DJ =ᵐ[volume.restrict Ω] DJ') (hS : S =ᵐ[volume.restrict Ω] S')
    (hξ : ξ =ᵐ[volume.restrict Ω] ξ') (hη : η =ᵐ[volume.restrict Ω] η') :
    IsWeakCRSolution q Ω J DJ S ξ η ↔ IsWeakCRSolution q Ω J' DJ' S' ξ' η' := by
  have hrhs (φ : 𝓓(Ω, V)) : ∫ z, ⟪(φ : ℂ → V) z, η z⟫_ℝ = ∫ z, ⟪(φ : ℂ → V) z, η' z⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hη] with z hz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz hzΩ]
    · simp [image_eq_zero_of_notMem_tsupport fun h' => hzΩ (φ.tsupport_subset h')]
  have hlhs (φ : 𝓓(Ω, V)) : (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) =ᵐ[volume]
      fun z => ⟪crFormalAdjoint J' DJ' S' φ z, ξ' z⟫_ℝ := by
    filter_upwards [ae_imp_of_ae_restrict hJ, ae_imp_of_ae_restrict hDJ,
      ae_imp_of_ae_restrict hS, ae_imp_of_ae_restrict hξ] with z hJz hDJz hSz hξz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · simp only [crFormalAdjoint, hJz hzΩ, hDJz hzΩ, hSz hzΩ, hξz hzΩ]
    · have hz : z ∉ tsupport (φ : ℂ → V) := fun h' => hzΩ (φ.tsupport_subset h')
      simp [crFormalAdjoint_of_notMem_tsupport hz]
  simp only [isWeakCRSolution_iff, hrhs, integral_congr_ae (hlhs _), integrable_congr (hlhs _)]
  exact and_congr ⟨fun h => h.congr_ae hξ, fun h => h.congr_ae hξ.symm⟩
    (and_congr ⟨fun h => h.congr hη, fun h => h.congr hη.symm⟩ Iff.rfl)

/-! ### Sobolev coefficients and Green's formula -/

/-- `IsSobolevCRCoefficients p Ω J DJ S` says that the coefficients of the real Cauchy–Riemann
operator `∂_s + J ∂_t + S` are of class `W^{1,p}` and `Lᵖ` locally on `Ω`: `DJ` is a weak
derivative of `J` on `Ω`, and `J`, `DJ` and `S` are locally `Lᵖ` on `Ω`. -/
structure IsSobolevCRCoefficients (p : ℝ≥0∞) (Ω : Opens ℂ) (J : ℂ → V →L[ℝ] V)
    (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (S : ℂ → V →L[ℝ] V) : Prop where
  /-- `DJ` is a weak derivative of `J` on `Ω`. -/
  hasWeakFDerivOn : HasWeakFDerivOn volume Ω J DJ
  /-- `J` is locally `Lᵖ` on `Ω`. -/
  memLpLoc_coeff : MemLpLoc p Ω J
  /-- The weak derivative of `J` is locally `Lᵖ` on `Ω`. -/
  memLpLoc_deriv : MemLpLoc p Ω DJ
  /-- The zeroth-order coefficient is locally `Lᵖ` on `Ω`. -/
  memLpLoc_zeroth : MemLpLoc p Ω S

omit [CompleteSpace V] in
/-- Sobolev coefficients for the exponent `p` are Sobolev coefficients for every smaller
exponent. -/
theorem IsSobolevCRCoefficients.mono_exponent (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hrp : r ≤ p) : IsSobolevCRCoefficients r Ω J DJ S :=
  ⟨hc.hasWeakFDerivOn, hc.memLpLoc_coeff.mono_exponent hrp,
    hc.memLpLoc_deriv.mono_exponent hrp, hc.memLpLoc_zeroth.mono_exponent hrp⟩

omit [CompleteSpace V] in
/-- Replacing the coefficients of `IsSobolevCRCoefficients` by functions agreeing with them almost
everywhere on `Ω` preserves Sobolev Cauchy–Riemann coefficients. -/
theorem IsSobolevCRCoefficients.congr_ae (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hJ : J =ᵐ[volume.restrict Ω] J') (hDJ : DJ =ᵐ[volume.restrict Ω] DJ')
    (hS : S =ᵐ[volume.restrict Ω] S') :
    IsSobolevCRCoefficients p Ω J' DJ' S' :=
  ⟨(hc.hasWeakFDerivOn.congr_ae hJ).congr_ae_deriv hDJ,
    hc.memLpLoc_coeff.congr_ae hJ, hc.memLpLoc_deriv.congr_ae hDJ,
    hc.memLpLoc_zeroth.congr_ae hS⟩

omit [CompleteSpace V] in
/-- Coefficients in `W^{1,p}_loc(Ω)` (for `J`) and `Lᵖ_loc(Ω)` (for `S`) form Sobolev
Cauchy–Riemann coefficients at exponent `p`. -/
theorem IsSobolevCRCoefficients.of_memWkpLoc
    (hJ : MemWkpLoc p Ω 1 J) (hDJ : HasWeakFDerivOn volume Ω J DJ) (hS : MemLpLoc p Ω S) :
    IsSobolevCRCoefficients p Ω J DJ S :=
  ⟨hDJ, hJ.memLpLoc, hJ.memLpLoc_of_hasWeakFDerivOn hDJ, hS⟩

omit [CompleteSpace V] in
/-- The leading coefficient `J` of Sobolev Cauchy–Riemann coefficients lies in
`W^{1,p}_loc(Ω)`. -/
theorem IsSobolevCRCoefficients.memWkpLoc_coeff (hc : IsSobolevCRCoefficients p Ω J DJ S) :
    MemWkpLoc p Ω 1 J :=
  memWkpLoc_succ_iff_of_isOpen.2
    ⟨hc.memLpLoc_coeff, DJ, hc.hasWeakFDerivOn, memWkpLoc_zero_iff.2 hc.memLpLoc_deriv⟩

omit [CompleteSpace V] in
/-- Coefficients are Sobolev Cauchy–Riemann coefficients at exponent `p` if and only if
`J ∈ W^{1,p}_loc(Ω)` with weak derivative `DJ` and `S ∈ Lᵖ_loc(Ω)`. -/
theorem isSobolevCRCoefficients_iff :
    IsSobolevCRCoefficients p Ω J DJ S ↔
      MemWkpLoc p Ω 1 J ∧ HasWeakFDerivOn volume Ω J DJ ∧ MemLpLoc p Ω S :=
  ⟨fun hc => ⟨hc.memWkpLoc_coeff, hc.hasWeakFDerivOn, hc.memLpLoc_zeroth⟩,
    fun ⟨hJ, hDJ, hS⟩ => .of_memWkpLoc hJ hDJ hS⟩

section Holder

omit [CompleteSpace V] in
/-- The directional weak derivatives `∂_e J = DJ · e` of the coefficient inherit local `Lᵖ`
membership from `DJ`. -/
theorem IsSobolevCRCoefficients.memLpLoc_deriv_apply
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (e : ℂ) : MemLpLoc p Ω (fun z => DJ z e) :=
  hc.memLpLoc_deriv.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) e)

omit [CompleteSpace V] in
/-- Sobolev coefficients on `Ω` are Sobolev coefficients on every open subset of `Ω`. -/
theorem IsSobolevCRCoefficients.mono (hc : IsSobolevCRCoefficients p Ω J DJ S) (hΩ : Ω' ≤ Ω) :
    IsSobolevCRCoefficients p Ω' J DJ S :=
  ⟨hc.hasWeakFDerivOn.mono hΩ, hc.memLpLoc_coeff.mono_set hΩ, hc.memLpLoc_deriv.mono_set hΩ,
    hc.memLpLoc_zeroth.mono_set hΩ⟩

omit [CompleteSpace V] in
/-- Adding a locally `Lᵖ` field to the zeroth-order coefficient preserves Sobolev coefficients. -/
theorem IsSobolevCRCoefficients.add_zeroth (hc : IsSobolevCRCoefficients p Ω J DJ S)
    {A : ℂ → V →L[ℝ] V} (hA : MemLpLoc p Ω A) :
    IsSobolevCRCoefficients p Ω J DJ (fun z => S z + A z) :=
  ⟨hc.hasWeakFDerivOn, hc.memLpLoc_coeff, hc.memLpLoc_deriv, hc.memLpLoc_zeroth.add hA⟩

omit [CompleteSpace V] in
/-- The four terms of the pairing `⟪D* φ, ξ⟫` (see `TauCeti.inner_crFormalAdjoint`) are
integrable for locally `Lᵖ` coefficients under the Hölder condition `1/p + 1/q ≤ 1`. -/
private theorem integrable_crFormalAdjoint_terms (hJ : MemLpLoc p Ω J) (hDJ : MemLpLoc p Ω DJ)
    (hS : MemLpLoc p Ω S) (hpq : p⁻¹ + q⁻¹ ≤ 1) (hξ : MemLpLoc q Ω ξ) (φ : 𝓓(Ω, V)) :
    Integrable (fun z => ⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ) ∧
      Integrable (fun z => ⟪fderiv ℝ (φ : ℂ → V) z I, J z (ξ z)⟫_ℝ) ∧
      Integrable (fun z => ⟪(φ : ℂ → V) z, DJ z I (ξ z)⟫_ℝ) ∧
      Integrable (fun z => ⟪(φ : ℂ → V) z, S z (ξ z)⟫_ℝ) := by
  have hloc := Ω.isOpen.isLocallyClosed
  exact ⟨φ.integrable_inner_fderiv
      (hξ.locallyIntegrableOn (ENNReal.inv_le_one.1 (le_add_self.trans hpq)) hloc) 1,
    φ.integrable_inner_fderiv (hJ.locallyIntegrableOn_clm_apply hξ hpq hloc) I,
    φ.integrable_inner (((hDJ.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) I))
      ).locallyIntegrableOn_clm_apply hξ hpq hloc),
    φ.integrable_inner (hS.locallyIntegrableOn_clm_apply hξ hpq hloc)⟩

/-- For locally `Lᵖ` coefficients `J`, `DJ`, `S` and the Hölder condition `1/p + 1/q ≤ 1`, the
pairing `⟪D* φ, ξ⟫` of the weak equation is integrable for every locally `L^q` field `ξ`. No weak
derivative relation between `J` and `DJ` is needed. -/
theorem integrable_inner_crFormalAdjoint_of_memLpLoc (hJ : MemLpLoc p Ω J)
    (hDJ : MemLpLoc p Ω DJ) (hS : MemLpLoc p Ω S) (hpq : p⁻¹ + q⁻¹ ≤ 1) (hξ : MemLpLoc q Ω ξ)
    (φ : 𝓓(Ω, V)) : Integrable (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := integrable_crFormalAdjoint_terms hJ hDJ hS hpq hξ φ
  simp only [inner_crFormalAdjoint]
  exact ((h₁.neg.sub h₂).sub h₃).add h₄

/-- Under Sobolev coefficients and the Hölder condition `1/p + 1/q ≤ 1`, the pairing
`⟪D* φ, ξ⟫` of the weak equation is integrable for every locally `L^q` field `ξ`. -/
theorem IsSobolevCRCoefficients.integrable_inner_crFormalAdjoint
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hξ : MemLpLoc q Ω ξ) (φ : 𝓓(Ω, V)) :
    Integrable (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) :=
  integrable_inner_crFormalAdjoint_of_memLpLoc hc.memLpLoc_coeff hc.memLpLoc_deriv
    hc.memLpLoc_zeroth hpq hξ φ

/-- The integral of `⟪D* φ, ξ⟫` splits into the integrals of its four terms. -/
theorem IsSobolevCRCoefficients.integral_inner_crFormalAdjoint_eq_terms
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hξ : MemLpLoc q Ω ξ) (φ : 𝓓(Ω, V)) :
    ∫ z, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ =
      -(∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ) - (∫ z, ⟪fderiv ℝ (φ : ℂ → V) z I, J z (ξ z)⟫_ℝ) -
        (∫ z, ⟪(φ : ℂ → V) z, DJ z I (ξ z)⟫_ℝ) + ∫ z, ⟪(φ : ℂ → V) z, S z (ξ z)⟫_ℝ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := integrable_crFormalAdjoint_terms hc.memLpLoc_coeff hc.memLpLoc_deriv
    hc.memLpLoc_zeroth hpq hξ φ
  simp only [inner_crFormalAdjoint]
  rw [integral_add _ h₄, integral_sub _ h₃, integral_sub _ h₂, integral_neg]
  exacts [h₁.neg, h₁.neg.sub h₂, (h₁.neg.sub h₂).sub h₃]

omit [CompleteSpace V] in
/-- Local integrability of `J (Dξ · I)` derived from a weak Leibniz rule for `J ξ` and local
integrability of `DJ · I ξ`. -/
private theorem IsSobolevCRCoefficients.locallyIntegrableOn_apply_I_of_hasWeakLineDerivOn
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    {Dξ : ℂ → ℂ →L[ℝ] V} (hξq : MemLpLoc q Ω ξ)
    (hJξ : HasWeakLineDerivOn volume Ω (fun z => J z (ξ z))
      (fun z => DJ z I (ξ z) + J z (Dξ z I)) I) :
    LocallyIntegrableOn (fun z => J z (Dξ z I)) Ω := by
  have hDJξ : LocallyIntegrableOn (fun z => DJ z I (ξ z)) Ω :=
    (hc.memLpLoc_deriv_apply I).locallyIntegrableOn_clm_apply hξq hpq Ω.isOpen.isLocallyClosed
  simpa only [Pi.sub_def, add_sub_cancel_left] using hJξ.locallyIntegrableOn_deriv.sub hDJξ

/-- **Green's formula from a weak Leibniz rule for `J ξ`.** Parameterized by the weak
directional derivative of `J ξ` along `I`, so both finite-exponent (`1/p + 1/q ≤ 1`) and endpoint
(`p = ∞` or `q = ∞` with continuous `J`) callers share the same integration-by-parts identity. -/
private theorem IsSobolevCRCoefficients.integral_inner_crFormalAdjoint_of_hasWeakLineDerivOn
    [FiniteDimensional ℝ V]
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    {Dξ : ℂ → ℂ →L[ℝ] V} (hξ : HasWeakFDerivOn volume Ω ξ Dξ) (hξq : MemLpLoc q Ω ξ)
    (hJξ : HasWeakLineDerivOn volume Ω (fun z => J z (ξ z))
      (fun z => DJ z I (ξ z) + J z (Dξ z I)) I) (φ : 𝓓(Ω, V)) :
    ∫ z, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ =
      ∫ z, ⟪(φ : ℂ → V) z, Dξ z 1 + J z (Dξ z I) + S z (ξ z)⟫_ℝ := by
  obtain ⟨-, -, hA, hC⟩ := integrable_crFormalAdjoint_terms hc.memLpLoc_coeff hc.memLpLoc_deriv
    hc.memLpLoc_zeroth hpq hξq φ
  have hDξ1 : LocallyIntegrableOn (fun z => Dξ z 1) Ω :=
    (hξ.hasWeakLineDerivOn 1).locallyIntegrableOn_deriv
  have hJξI : LocallyIntegrableOn (fun z => J z (Dξ z I)) Ω :=
    hc.locallyIntegrableOn_apply_I_of_hasWeakLineDerivOn hpq hξq hJξ
  have hB := φ.integrable_inner hJξI
  have hD := φ.integrable_inner hDξ1
  have hξ1 : ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ = -∫ z, ⟪(φ : ℂ → V) z, Dξ z 1⟫_ℝ := by
    have h := (hξ.hasWeakLineDerivOn 1).integral_inner_lineDeriv_eq_neg φ
    simp only [TestFunction.lineDeriv_eq_fderiv] at h
    exact h
  have hJξI' : ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z I, J z (ξ z)⟫_ℝ =
      -((∫ z, ⟪(φ : ℂ → V) z, DJ z I (ξ z)⟫_ℝ) + ∫ z, ⟪(φ : ℂ → V) z, J z (Dξ z I)⟫_ℝ) := by
    have h := hJξ.integral_inner_lineDeriv_eq_neg φ
    simp only [TestFunction.lineDeriv_eq_fderiv, inner_add_right] at h
    refine h.trans ?_
    congr 1
    exact integral_add hA hB
  have hDB : Integrable (fun z => ⟪(φ : ℂ → V) z, Dξ z 1⟫_ℝ +
      ⟪(φ : ℂ → V) z, J z (Dξ z I)⟫_ℝ) := hD.add hB
  have hrhs : ∫ z, ⟪(φ : ℂ → V) z, Dξ z 1 + J z (Dξ z I) + S z (ξ z)⟫_ℝ =
      (∫ z, ⟪(φ : ℂ → V) z, Dξ z 1⟫_ℝ) + (∫ z, ⟪(φ : ℂ → V) z, J z (Dξ z I)⟫_ℝ) +
        ∫ z, ⟪(φ : ℂ → V) z, S z (ξ z)⟫_ℝ := by
    simp only [inner_add_right]
    rw [integral_add hDB hC, integral_add hD hB]
  rw [hc.integral_inner_crFormalAdjoint_eq_terms hpq hξq φ, hrhs, hξ1, hJξI']
  ring

/-- **Weak solutions with a weak derivative from a weak Leibniz rule for `J ξ`.** Equivalence
between the weak equation and `Dξ 1 + J (Dξ I) + S ξ = η` almost everywhere on `Ω`, parameterized
by `HasWeakLineDerivOn` of `J ξ`. -/
theorem IsSobolevCRCoefficients.isWeakCRSolution_iff_ae_of_hasWeakLineDerivOn
    [FiniteDimensional ℝ V] (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    {Dξ : ℂ → ℂ →L[ℝ] V} (hξ : HasWeakFDerivOn volume Ω ξ Dξ) (hξq : MemLpLoc q Ω ξ)
    (hJξ : HasWeakLineDerivOn volume Ω (fun z => J z (ξ z))
      (fun z => DJ z I (ξ z) + J z (Dξ z I)) I) :
    IsWeakCRSolution q Ω J DJ S ξ η ↔
      ∀ᵐ z ∂volume.restrict Ω, Dξ z 1 + J z (Dξ z I) + S z (ξ z) = η z := by
  have hloc := Ω.isOpen.isLocallyClosed
  have hDξ1 : LocallyIntegrableOn (fun z => Dξ z 1) Ω :=
    (hξ.hasWeakLineDerivOn 1).locallyIntegrableOn_deriv
  have hJξI : LocallyIntegrableOn (fun z => J z (Dξ z I)) Ω :=
    hc.locallyIntegrableOn_apply_I_of_hasWeakLineDerivOn hpq hξq hJξ
  have hL : LocallyIntegrableOn (fun z => Dξ z 1 + J z (Dξ z I) + S z (ξ z)) Ω :=
    (hDξ1.add hJξI).add (hc.memLpLoc_zeroth.locallyIntegrableOn_clm_apply hξq hpq hloc)
  constructor
  · intro h
    refine ae_eq_of_forall_integral_inner_eq hL h.locallyIntegrableOn fun φ => ?_
    rw [← hc.integral_inner_crFormalAdjoint_of_hasWeakLineDerivOn hpq hξ hξq hJξ φ]
    exact h.integral_inner_crFormalAdjoint φ
  · intro haeq
    refine ⟨hξq, hL.congr haeq, fun φ => ⟨hc.integrable_inner_crFormalAdjoint hpq hξq φ, ?_⟩⟩
    rw [hc.integral_inner_crFormalAdjoint_of_hasWeakLineDerivOn hpq hξ hξq hJξ φ]
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict haeq] with z hz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz hzΩ]
    · simp [image_eq_zero_of_notMem_tsupport fun h' => hzΩ (φ.tsupport_subset h')]

/-- The weak directional derivative of `J ξ` along `I` in the finite-exponent Hölder regime. -/
private theorem IsSobolevCRCoefficients.hasWeakLineDerivOn_apply_I
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    {Dξ : ℂ → ℂ →L[ℝ] V} (hξ : HasWeakFDerivOn volume Ω ξ Dξ) (hξq : MemLpLoc q Ω ξ)
    (hDξq : MemLpLoc q Ω Dξ) :
    HasWeakLineDerivOn volume Ω (fun z => J z (ξ z))
      (fun z => DJ z I (ξ z) + J z (Dξ z I)) I := by
  have : Fact (1 ≤ p) := ⟨ENNReal.inv_le_one.1 (le_self_add.trans hpq)⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.inv_le_one.1 (le_add_self.trans hpq)⟩
  have : Fact (1 ≤ (p⁻¹ + q⁻¹)⁻¹) := ⟨ENNReal.one_le_inv.2 hpq⟩
  have : ENNReal.HolderTriple p q (p⁻¹ + q⁻¹)⁻¹ := ⟨(inv_inv _).symm⟩
  have hDξI : MemLpLoc q Ω (fun z => Dξ z I) :=
    hDξq.clm_comp (ContinuousLinearMap.apply ℝ V I)
  simpa using (hc.hasWeakFDerivOn.hasWeakLineDerivOn I).bilin_of_memLp
    (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hp hp hq hq hpq hpq hpq (hξ.hasWeakLineDerivOn I)
    (fun K hK hKΩ => memLpLoc_iff.1 hc.memLpLoc_coeff K hKΩ hK)
    (fun K hK hKΩ => memLpLoc_iff.1 (hc.memLpLoc_deriv_apply I) K hKΩ hK)
    (fun K hK hKΩ => memLpLoc_iff.1 hξq K hKΩ hK)
    (fun K hK hKΩ => memLpLoc_iff.1 hDξI K hKΩ hK)

/-- **Green's formula** for the real Cauchy–Riemann operator with Sobolev coefficients. If `ξ`
has weak derivative `Dξ` on `Ω`, with `ξ` and `Dξ` locally `L^q`, and `1/p + 1/q ≤ 1` with
finite `p, q`, then for every test function `φ`,

`∫ ⟪D* φ, ξ⟫ = ∫ ⟪φ, Dξ 1 + J (Dξ I) + S ξ⟫`.

The `∂_t J` term of `D*` cancels the derivative of `J` in the weak Leibniz rule for `J ξ`. -/
theorem IsSobolevCRCoefficients.integral_inner_crFormalAdjoint [FiniteDimensional ℝ V]
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    {Dξ : ℂ → ℂ →L[ℝ] V} (hξ : HasWeakFDerivOn volume Ω ξ Dξ) (hξq : MemLpLoc q Ω ξ)
    (hDξq : MemLpLoc q Ω Dξ) (φ : 𝓓(Ω, V)) :
    ∫ z, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ =
      ∫ z, ⟪(φ : ℂ → V) z, Dξ z 1 + J z (Dξ z I) + S z (ξ z)⟫_ℝ :=
  hc.integral_inner_crFormalAdjoint_of_hasWeakLineDerivOn hpq hξ hξq
    (hc.hasWeakLineDerivOn_apply_I hpq hp hq hξ hξq hDξq) φ

/-- **Weak solutions with a weak derivative.** If `ξ` has weak derivative `Dξ` on `Ω`, with `ξ`
and `Dξ` locally `L^q`, `1/p + 1/q ≤ 1` and `p, q` finite, then `ξ` is a weak solution of
`∂_s ξ + J ∂_t ξ + S ξ = η` exactly when `Dξ 1 + J (Dξ I) + S ξ = η` almost everywhere on
`Ω`. -/
theorem IsSobolevCRCoefficients.isWeakCRSolution_iff_ae [FiniteDimensional ℝ V]
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    {Dξ : ℂ → ℂ →L[ℝ] V} (hξ : HasWeakFDerivOn volume Ω ξ Dξ) (hξq : MemLpLoc q Ω ξ)
    (hDξq : MemLpLoc q Ω Dξ) :
    IsWeakCRSolution q Ω J DJ S ξ η ↔
      ∀ᵐ z ∂volume.restrict Ω, Dξ z 1 + J z (Dξ z I) + S z (ξ z) = η z :=
  hc.isWeakCRSolution_iff_ae_of_hasWeakLineDerivOn hpq hξ hξq
    (hc.hasWeakLineDerivOn_apply_I hpq hp hq hξ hξq hDξq)

/-- **Comparison with `TauCeti.IsWeakLinearCauchyRiemannOn`.** Under Sobolev coefficients,
`1/p + 1/q ≤ 1` and finite `p, q`, a field `ξ` solves the linear equation
`∂_s ξ + J ∂_t ξ + S ξ = 0` in the sense of `TauCeti.IsWeakLinearCauchyRiemannOn` exactly when it
is continuous on `Ω`, is a weak solution of the homogeneous weak equation, and has a locally `L^q`
weak derivative on `Ω`. -/
theorem IsSobolevCRCoefficients.isWeakLinearCauchyRiemannOn_iff [FiniteDimensional ℝ V]
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    IsWeakLinearCauchyRiemannOn q Ω J S ξ ↔ ContinuousOn ξ Ω ∧
      IsWeakCRSolution q Ω J DJ S ξ 0 ∧
        ∃ D : ℂ → ℂ →L[ℝ] V, HasWeakFDerivOn volume Ω ξ D ∧ MemLpLoc q Ω D := by
  rw [TauCeti.isWeakLinearCauchyRiemannOn_iff, Opens.interior_coe, Ω.isOpen.interior_eq]
  constructor
  · rintro ⟨hcont, hξq, D, hD, hDq, hae⟩
    exact ⟨hcont, (hc.isWeakCRSolution_iff_ae hpq hp hq hD hξq hDq).2
      (by simpa using hae), D, hD, hDq⟩
  · rintro ⟨hcont, hsol, D, hD, hDq⟩
    exact ⟨hcont, hsol.memLpLoc, D, hD, hDq, by
      simpa using (hc.isWeakCRSolution_iff_ae hpq hp hq hD hsol.memLpLoc hDq).1 hsol⟩

/-- **The frozen equation as a real Cauchy–Riemann equation.** Let `p ≥ 2` be finite. If `u` solves
`∂ₛu + A ∂ₜu = f` weakly on `Ω`, with `A ∈ W^{1,p}_loc` of weak derivative `DA`, then `u` is a
weak solution of the real Cauchy–Riemann equation with coefficients `(A, DA, 0)` and right side
`f`, in the sense of `TauCeti.IsWeakCRSolution`. -/
theorem IsWeakCauchyRiemannOn.isWeakCRSolution {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Ω : Opens ℂ} {p : ℝ≥0} (hp : 2 ≤ p)
    {A : ℂ → V →L[ℝ] V} {DA : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {f u : ℂ → V}
    (h : IsWeakCauchyRiemannOn p Ω (fun z _ => A z) (fun z _ => f z) u)
    (hc : IsSobolevCRCoefficients p Ω A DA 0) :
    IsWeakCRSolution p Ω A DA 0 u f := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨-, hu, D, hD, hDp, hae⟩ := isWeakCauchyRiemannOn_iff_of_isOpen.1 h
  have hp' : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hpp : (p : ℝ≥0∞)⁻¹ + (p : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [← ENNReal.inv_two_add_inv_two]
    exact add_le_add (ENNReal.inv_le_inv.2 hp') (ENNReal.inv_le_inv.2 hp')
  exact (hc.isWeakCRSolution_iff_ae hpp ENNReal.coe_ne_top ENNReal.coe_ne_top hD hu hDp).2
    (by simpa using hae)

end Holder

namespace IsWeakCRSolution

/-- The weak equation is additive in `(ξ, η)`. -/
theorem add (h : IsWeakCRSolution q Ω J DJ S ξ η) (h' : IsWeakCRSolution q Ω J DJ S ξ' η') :
    IsWeakCRSolution q Ω J DJ S (ξ + ξ') (η + η') := by
  refine ⟨h.memLpLoc.add h'.memLpLoc, h.locallyIntegrableOn.add h'.locallyIntegrableOn,
    fun φ => ⟨?_, ?_⟩⟩
  · simp only [Pi.add_apply, inner_add_right]
    exact (h.integrable_inner_crFormalAdjoint φ).add (h'.integrable_inner_crFormalAdjoint φ)
  · simp only [Pi.add_apply, inner_add_right]
    rw [integral_add (h.integrable_inner_crFormalAdjoint φ)
        (h'.integrable_inner_crFormalAdjoint φ),
      integral_add (φ.integrable_inner h.locallyIntegrableOn)
        (φ.integrable_inner h'.locallyIntegrableOn),
      h.integral_inner_crFormalAdjoint φ, h'.integral_inner_crFormalAdjoint φ]

/-- The weak equation is compatible with subtraction of `(ξ, η)`. -/
theorem sub (h : IsWeakCRSolution q Ω J DJ S ξ η) (h' : IsWeakCRSolution q Ω J DJ S ξ' η') :
    IsWeakCRSolution q Ω J DJ S (ξ - ξ') (η - η') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- **Moving a term into the zeroth-order coefficient.** If `ξ` is a weak solution of
`∂_s ξ + J ∂_t ξ + S ξ = η` and `A` is locally `Lᵖ` with `1/p + 1/q ≤ 1`, then `ξ` is a weak
solution of `∂_s ξ + J ∂_t ξ + (S + A) ξ = η + A ξ`. -/
theorem add_zeroth (h : IsWeakCRSolution q Ω J DJ S ξ η) {p : ℝ≥0∞} {A : ℂ → V →L[ℝ] V}
    (hA : MemLpLoc p Ω A) (hpq : p⁻¹ + q⁻¹ ≤ 1) :
    IsWeakCRSolution q Ω J DJ (fun z => S z + A z) ξ (fun z => η z + A z (ξ z)) := by
  have hAξ := hA.locallyIntegrableOn_clm_apply h.memLpLoc hpq Ω.isOpen.isLocallyClosed
  refine ⟨h.memLpLoc, h.locallyIntegrableOn.add hAξ, fun φ => ⟨?_, ?_⟩⟩
  · simp only [inner_crFormalAdjoint_add_zeroth]
    exact (h.integrable_inner_crFormalAdjoint φ).add (φ.integrable_inner hAξ)
  · simp only [inner_crFormalAdjoint_add_zeroth, inner_add_right]
    rw [integral_add (h.integrable_inner_crFormalAdjoint φ) (φ.integrable_inner hAξ),
      integral_add (φ.integrable_inner h.locallyIntegrableOn) (φ.integrable_inner hAξ),
      h.integral_inner_crFormalAdjoint φ]

end IsWeakCRSolution

/-! ### Comparison with the classical equation -/

/-- **`C¹` coefficients are Sobolev coefficients.** A field `J` of class `C¹` on `Ω` and a
continuous zeroth-order term `S` form Sobolev coefficients for every exponent `p`, with weak
derivative the classical derivative `fderiv ℝ J`. -/
theorem IsSobolevCRCoefficients.of_contDiffOn (hJ : ContDiffOn ℝ 1 J Ω)
    (hS : ContinuousOn S Ω) (p : ℝ≥0∞) : IsSobolevCRCoefficients p Ω J (fderiv ℝ J) S := by
  have hJ' : ContinuousOn (fderiv ℝ J) Ω := hJ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  exact ⟨hJ.hasWeakFDerivOn_fderiv, hJ.continuousOn.memLpLoc, hJ'.memLpLoc, hS.memLpLoc⟩

/-- **Classical solutions.** For `C¹` coefficients `J` on `Ω`, with `DJ = fderiv ℝ J`, continuous
`S`, a `C¹` field `ξ` and a continuous right-hand side `η`, the weak equation is the classical
equation `∂_s ξ + J ∂_t ξ + S ξ = η` at every point of `Ω`, for every exponent `q`. -/
theorem isWeakCRSolution_iff_of_contDiffOn [FiniteDimensional ℝ V] (hJ : ContDiffOn ℝ 1 J Ω)
    (hS : ContinuousOn S Ω) (hξ : ContDiffOn ℝ 1 ξ Ω) (hη : ContinuousOn η Ω) :
    IsWeakCRSolution q Ω J (fderiv ℝ J) S ξ η ↔
      ∀ z ∈ (Ω : Set ℂ), fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + S z (ξ z) = η z := by
  have hξ' : ContinuousOn (fderiv ℝ ξ) Ω := hξ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hc := IsSobolevCRCoefficients.of_contDiffOn hJ hS 2
  have hξw : HasWeakFDerivOn volume Ω ξ (fderiv ℝ ξ) := hξ.hasWeakFDerivOn_fderiv
  have hL : ContinuousOn (fun z => fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + S z (ξ z)) Ω :=
    ((hξ'.clm_apply continuousOn_const).add
      (hJ.continuousOn.clm_apply (hξ'.clm_apply continuousOn_const))).add
      (hS.clm_apply hξ.continuousOn)
  have key : IsWeakCRSolution q Ω J (fderiv ℝ J) S ξ η ↔
      IsWeakCRSolution 2 Ω J (fderiv ℝ J) S ξ η := by
    simp only [isWeakCRSolution_iff, hξ.continuousOn.memLpLoc, true_and]
  rw [key, hc.isWeakCRSolution_iff_ae (by simp [ENNReal.inv_two_add_inv_two]) (by simp) (by simp)
    hξw hξ.continuousOn.memLpLoc hξ'.memLpLoc]
  exact ⟨fun h => Measure.eqOn_open_of_ae_eq h Ω.isOpen hL hη, fun h =>
    (ae_restrict_iff' Ω.isOpen.measurableSet).2 (.of_forall h)⟩

end TauCeti
