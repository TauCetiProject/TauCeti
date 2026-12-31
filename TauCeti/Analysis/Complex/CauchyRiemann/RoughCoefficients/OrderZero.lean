/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Weak
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Complex.Wirtinger.DivergenceLaplace.Basic
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
import TauCeti.Analysis.Sobolev.Mollification.DivergenceForm
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Order-zero regularity for real Cauchy–Riemann equations with Sobolev coefficients

Let `Ω ⊆ ℂ` be open, write `z = s + i t`, and let `V` be a finite-dimensional real inner product
space. For coefficients `J ∈ W^{1,p}_loc(Ω; End V)` with `J² = -1` and `S ∈ Lᵖ_loc(Ω; End V)`,
`p > 2`, consider a weak solution `ξ ∈ L^q_loc` of

`∂_s ξ + J ∂_t ξ + S ξ = η`

in the sense of `TauCeti.IsWeakCRSolution`. This file proves the order-zero step of interior
regularity (McDuff–Salamon, Lemma B.4.6): if `η ∈ Lʳ_loc` with `1 < r < ∞` and
`1/p + 1/q ≤ 1/r`, then `ξ ∈ W^{1,r}_loc(Ω)` (`TauCeti.IsWeakCRSolution.memWkpLoc_one`). No
derivative of `ξ` is assumed. In McDuff–Salamon's proof of interior regularity this step is
iterated along the exponent ladder `TauCeti.exists_finite_sobolev_exponent_ladder`, with Sobolev
embedding between the steps.

The proof rewrites the first-order equation as a divergence-form Laplace equation for `ξ` with
locally `Lʳ` data and applies `TauCeti.memWkpLoc_one_of_forall_integral_laplacian_smul_eq`. For a
real test function `φ` and a vector `v`, test the weak equation against

`ψ = ∂_s φ • v - ∂_t φ • Jᵀ v`.

Since `J² = -1`, the formal adjoint turns `ψ` into `-Δφ • v` plus terms with at most one
derivative on `φ`, and one obtains `Δξ = ∂_s f + ∂_t g` weakly, with

* `f = η + (∂_t J) ξ - S ξ`,
* `g = J S ξ - J η - (∂_s J) ξ - (∂_t J) J ξ - J (∂_t J) ξ`.

These are locally `Lʳ` by Hölder's inequality, because `J` is locally bounded by Morrey's
embedding (`TauCeti.IsSobolevCRCoefficients.memLpLoc_top_coeff`).

The test field `ψ` is not smooth: it is only as regular as `J`. So the weak equation is first
extended from smooth test functions to bounded compactly supported test fields with a weak
derivative in `Lˢ`, `1/s + 1/q ≤ 1`
(`TauCeti.IsWeakCRSolution.integral_inner_eq_of_hasWeakFDerivOn`). In divergence form it reads
`-∂_s ξ - ∂_t (J ξ) = S ξ - (∂_t J) ξ - η`, and the extension is that of general weak equations in
divergence form (`TauCeti.HasWeakFDerivOn.sum_setIntegral_inner_eq_of_forall_testFunction`).

## Main results

* `TauCeti.IsWeakCRSolution.integral_inner_eq_of_hasWeakFDerivOn`: the weak equation holds
  against bounded compactly supported Sobolev test fields.
* `TauCeti.IsSobolevCRCoefficients.memLpLoc_top_coeff`: for `p > 2` a `W^{1,p}_loc` coefficient
  `J` is locally bounded.
* `TauCeti.IsWeakCRSolution.memWkpLoc_one`: order-zero interior regularity.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4, Lemma B.4.6 and its proof.
-/

public section

open MeasureTheory TopologicalSpace Complex Set
open scoped InnerProductSpace ContDiff Distributions ENNReal
open Laplacian LineDeriv

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {p q s : ℝ≥0∞}
  {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}

/-! ### Sobolev test fields -/

/-- The weak equation `∂_s ξ + J ∂_t ξ + S ξ = η` in divergence form,
`-∂_s ξ - ∂_t (J ξ) = S ξ - (∂_t J) ξ - η`, tested with a test function. -/
private theorem IsWeakCRSolution.sum_setIntegral_inner_fderiv_eq
    (h : IsWeakCRSolution q Ω J DJ S ξ η) (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (φ : 𝓓(Ω, V)) :
    (∫ z in Ω, ⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ) +
        ∫ z in Ω, ⟪fderiv ℝ (φ : ℂ → V) z I, J z (ξ z)⟫_ℝ =
      ∫ z in Ω, ⟪φ z, S z (ξ z) - DJ z I (ξ z) - η z⟫_ℝ := by
  have hloc := Ω.isOpen.isLocallyClosed
  have h₃ := φ.integrable_inner
    ((hc.memLpLoc_deriv_apply I).locallyIntegrableOn_clm_apply h.memLpLoc hpq hloc)
  have h₄ := φ.integrable_inner
    (hc.memLpLoc_zeroth.locallyIntegrableOn_clm_apply h.memLpLoc hpq hloc)
  have hout {z : ℂ} (hz : z ∉ (Ω : Set ℂ)) : z ∉ tsupport (φ : ℂ → V) :=
    fun h' => hz (φ.tsupport_subset h')
  have heq := (hc.integral_inner_crFormalAdjoint_eq_terms hpq h.memLpLoc φ).symm.trans
    (h.integral_inner_crFormalAdjoint φ)
  -- All integrands vanish off `Ω`, so the integrals may be taken over the whole plane.
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [fderiv_of_notMem_tsupport ℝ (hout hz)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [fderiv_of_notMem_tsupport ℝ (hout hz)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport (hout hz)]]
  simp only [inner_sub_right]
  rw [integral_sub _ (φ.integrable_inner h.locallyIntegrableOn), integral_sub h₄ h₃]
  · linarith
  · exact h₄.sub h₃

/-- **The weak equation for Sobolev test fields.** Let `ξ` be a weak solution of
`∂_s ξ + J ∂_t ξ + S ξ = η` on `Ω` with Sobolev coefficients, `1/p + 1/q ≤ 1`, and `J` locally
bounded on `Ω`. Then the weak equation also holds against every bounded compactly supported test
field `ψ` with support in `Ω` and a weak derivative `Dψ ∈ Lˢ(Ω)`, `1/s + 1/q ≤ 1`, in place of
the classical derivative of a smooth test function: the pairing
`⟪D* ψ, ξ⟫ = -⟪∂_s ψ, ξ⟫ - ⟪∂_t ψ, J ξ⟫ - ⟪ψ, (∂_t J) ξ⟫ + ⟪ψ, S ξ⟫` is integrable on `Ω` with
integral `∫_Ω ⟪ψ, η⟫`. -/
theorem IsWeakCRSolution.integral_inner_eq_of_hasWeakFDerivOn
    (h : IsWeakCRSolution q Ω J DJ S ξ η) (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hJ : MemLpLoc ⊤ Ω J) {ψ : ℂ → V} {Dψ : ℂ → ℂ →L[ℝ] V}
    (hψ : HasWeakFDerivOn volume Ω ψ Dψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψb : MemLp ψ ⊤) (hDψ : MemLp Dψ s (volume.restrict Ω)) (hsq : s⁻¹ + q⁻¹ ≤ 1) :
    IntegrableOn (fun z => -⟪Dψ z 1, ξ z⟫_ℝ - ⟪Dψ z I, J z (ξ z)⟫_ℝ -
        ⟪ψ z, DJ z I (ξ z)⟫_ℝ + ⟪ψ z, S z (ξ z)⟫_ℝ) Ω ∧
      ∫ z in Ω, (-⟪Dψ z 1, ξ z⟫_ℝ - ⟪Dψ z I, J z (ξ z)⟫_ℝ -
        ⟪ψ z, DJ z I (ξ z)⟫_ℝ + ⟪ψ z, S z (ξ z)⟫_ℝ) = ∫ z in Ω, ⟪ψ z, η z⟫_ℝ := by
  have hloc := Ω.isOpen.isLocallyClosed
  have hJξ : MemLpLoc q Ω fun z => J z (ξ z) := hJ.clm_apply h.memLpLoc
  have hDJξ := (hc.memLpLoc_deriv_apply I).locallyIntegrableOn_clm_apply h.memLpLoc hpq hloc
  have hSξ := hc.memLpLoc_zeroth.locallyIntegrableOn_clm_apply h.memLpLoc hpq hloc
  -- Every pairing in the equation converges.
  have h₁ := hψ.integrableOn_inner_apply hψc hψΩ hDψ h.memLpLoc hsq 1
  have h₂ := hψ.integrableOn_inner_apply hψc hψΩ hDψ hJξ hsq I
  have hψi {w : ℂ → V} (hw : LocallyIntegrableOn w Ω) : IntegrableOn (fun z => ⟪ψ z, w z⟫_ℝ) Ω :=
    (hw.integrable_inner_left_of_memLp_top hψb hψc hψΩ).integrableOn
  have h₃ := hψi hDJξ
  have h₄ := hψi hSξ
  -- The equation in divergence form is `-∂_s ξ - ∂_t (J ξ) = S ξ - (∂_t J) ξ - η`.
  have key := hψ.sum_setIntegral_inner_eq_of_forall_testFunction (v := ![1, I])
    (G := ![ξ, fun z => J z (ξ z)]) (Fin.forall_fin_two.2 ⟨h.memLpLoc, hJξ⟩) hsq
    ((hSξ.sub hDJξ).sub h.locallyIntegrableOn)
    (fun φ => by simpa using h.sum_setIntegral_inner_fderiv_eq hc hpq φ) hψc hψΩ hψb hDψ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
    inner_sub_right] at key
  have h₄₃ : IntegrableOn (fun z => ⟪ψ z, S z (ξ z)⟫_ℝ - ⟪ψ z, DJ z I (ξ z)⟫_ℝ) Ω := h₄.sub h₃
  rw [integral_sub h₄₃ (hψi h.locallyIntegrableOn), integral_sub h₄ h₃] at key
  refine ⟨((h₁.neg.sub h₂).sub h₃).add h₄, ?_⟩
  rw [integral_add _ h₄, integral_sub _ h₃, integral_sub _ h₂, integral_neg]
  · linarith
  exacts [h₁.neg, h₁.neg.sub h₂, (h₁.neg.sub h₂).sub h₃]

/-! ### Order-zero regularity -/

omit [CompleteSpace V] in
/-- **Sobolev coefficients are locally bounded.** For `p > 2`, a coefficient `J` of class
`W^{1,p}_loc` agrees almost everywhere with a continuous map, by Morrey's embedding, so it is
locally bounded on `Ω`. -/
theorem IsSobolevCRCoefficients.memLpLoc_top_coeff
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hp : 2 < p) : MemLpLoc ⊤ Ω J :=
  (memWkpLoc_succ_iff_of_isOpen.2 ⟨hc.memLpLoc_coeff, DJ, hc.hasWeakFDerivOn,
    memWkpLoc_zero_iff.2 hc.memLpLoc_deriv⟩ : MemWkpLoc p Ω (0 + 1) J).memLpLoc_top hp

/-- `M ↦ Mᵀ v`, as a continuous linear map. -/
private noncomputable def adjointApply (v : V) : (V →L[ℝ] V) →L[ℝ] V :=
  (ContinuousLinearMap.apply ℝ V v).comp (ContinuousLinearMap.adjointRealCLM (𝕜 := ℝ))

private theorem inner_adjointApply (v : V) (M : V →L[ℝ] V) (w : V) :
    ⟪adjointApply v M, w⟫_ℝ = ⟪v, M w⟫_ℝ := by
  simp [adjointApply, ContinuousLinearMap.adjoint_inner_left]

/-- The coefficient `f = η + (∂_t J) ξ - S ξ` of `∂_s` in the divergence-form Laplace equation
`Δξ = ∂_s f + ∂_t g`. -/
private noncomputable def orderZeroS (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (S : ℂ → V →L[ℝ] V)
    (ξ η : ℂ → V) (z : ℂ) : V :=
  η z + DJ z I (ξ z) - S z (ξ z)

/-- The coefficient `g = J S ξ - J η - (∂_s J) ξ - (∂_t J) J ξ - J (∂_t J) ξ` of `∂_t` in the
divergence-form Laplace equation `Δξ = ∂_s f + ∂_t g`. -/
private noncomputable def orderZeroT (J : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V)
    (S : ℂ → V →L[ℝ] V) (ξ η : ℂ → V) (z : ℂ) : V :=
  J z (S z (ξ z)) - J z (η z) - DJ z 1 (ξ z) - DJ z I (J z (ξ z)) - J z (DJ z I (ξ z))

/-- The coefficients `f` and `g` are locally `Lʳ` when `1/p + 1/q ≤ 1/r` and `η` is. -/
private theorem memLpLoc_orderZero (h : IsWeakCRSolution q Ω J DJ S ξ η)
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hJb : MemLpLoc ⊤ Ω J) {r : ℝ≥0∞}
    (hpqr : p⁻¹ + q⁻¹ ≤ r⁻¹) (hη : MemLpLoc r Ω η) :
    MemLpLoc r Ω (orderZeroS DJ S ξ η) ∧ MemLpLoc r Ω (orderZeroT J DJ S ξ η) := by
  have : ENNReal.HolderTriple p q (p⁻¹ + q⁻¹)⁻¹ := ENNReal.HolderTriple.of p q
  have hrr : r ≤ (p⁻¹ + q⁻¹)⁻¹ := by rw [← ENNReal.inv_le_inv, inv_inv]; exact hpqr
  have happly : ∀ {A : ℂ → V →L[ℝ] V} {w : ℂ → V}, MemLpLoc p Ω A → MemLpLoc q Ω w →
      MemLpLoc r Ω (fun z => A z (w z)) := fun hA hw => (hA.clm_apply hw).mono_exponent hrr
  have hDJ : ∀ c : ℂ, MemLpLoc p Ω (fun z => DJ z c) := fun c =>
    hc.memLpLoc_deriv.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) c)
  have hJr : ∀ {w : ℂ → V}, MemLpLoc r Ω w → MemLpLoc r Ω (fun z => J z (w z)) := fun hw =>
    hJb.clm_apply hw
  exact ⟨(hη.add (happly (hDJ I) h.memLpLoc)).sub (happly hc.memLpLoc_zeroth h.memLpLoc),
    ((((hJr (happly hc.memLpLoc_zeroth h.memLpLoc)).sub (hJr hη)).sub
      (happly (hDJ 1) h.memLpLoc)).sub (happly (hDJ I) (hJb.clm_apply h.memLpLoc))).sub
        (hJr (happly (hDJ I) h.memLpLoc))⟩

/-- Off the support of `φ`, a directional derivative of `φ` vanishes together with its
derivative. -/
private theorem lineDerivOp_eq_zero_of_notMem (φ : 𝓓(Ω, ℝ)) (c : ℂ) {z : ℂ}
    (hz : z ∉ tsupport (φ : ℂ → ℝ)) :
    (∂_{c} φ : 𝓓(Ω, ℝ)) z = 0 ∧ fderiv ℝ (∂_{c} φ : 𝓓(Ω, ℝ)) z = 0 :=
  have hz' : z ∉ tsupport (∂_{c} φ : 𝓓(Ω, ℝ)) :=
    fun h' => hz (TestFunction.tsupport_lineDerivOp_subset φ c h')
  ⟨image_eq_zero_of_notMem_tsupport hz', fderiv_of_notMem_tsupport ℝ hz'⟩

/-- The test field `ψ = ∂_s φ • v - ∂_t φ • Jᵀ v`. -/
private noncomputable def crTestField (J : ℂ → V →L[ℝ] V) (φ : 𝓓(Ω, ℝ)) (v : V) (z : ℂ) : V :=
  (∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) z • v - (∂_{I} φ : 𝓓(Ω, ℝ)) z • adjointApply v (J z)

/-- The weak derivative of the test field `TauCeti.crTestField`. -/
private noncomputable def crTestFieldDeriv (J : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V)
    (φ : 𝓓(Ω, ℝ)) (v : V) (z : ℂ) : ℂ →L[ℝ] V :=
  (fderiv ℝ (∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) z).smulRight v -
    ((∂_{I} φ : 𝓓(Ω, ℝ)) z • (adjointApply v).comp (DJ z) +
      (fderiv ℝ (∂_{I} φ : 𝓓(Ω, ℝ)) z).smulRight (adjointApply v (J z)))

private theorem crTestField_eq_zero (φ : 𝓓(Ω, ℝ)) (v : V) {z : ℂ}
    (hz : z ∉ tsupport (φ : ℂ → ℝ)) :
    crTestField J φ v z = 0 ∧ crTestFieldDeriv J DJ φ v z = 0 := by
  obtain ⟨ha, hda⟩ := lineDerivOp_eq_zero_of_notMem φ 1 hz
  obtain ⟨hb, hdb⟩ := lineDerivOp_eq_zero_of_notMem φ I hz
  simp [crTestField, crTestFieldDeriv, ha, hda, hb, hdb]

/-- The test field `TauCeti.crTestField` and its weak derivative satisfy the hypotheses of
`TauCeti.IsWeakCRSolution.integral_inner_eq_of_hasWeakFDerivOn`, with `s = p`. -/
private theorem crTestField_props (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hJb : MemLpLoc ⊤ Ω J) (φ : 𝓓(Ω, ℝ)) (v : V) :
    HasWeakFDerivOn volume Ω (crTestField J φ v) (crTestFieldDeriv J DJ φ v) ∧
      HasCompactSupport (crTestField J φ v) ∧ tsupport (crTestField J φ v) ⊆ Ω ∧
      MemLp (crTestField J φ v) ⊤ ∧ MemLp (crTestFieldDeriv J DJ φ v) p (volume.restrict Ω) := by
  set a : 𝓓(Ω, ℝ) := ∂_{(1 : ℂ)} φ
  set b : 𝓓(Ω, ℝ) := ∂_{I} φ
  set A := adjointApply v
  have hs : Function.support (crTestField J φ v) ⊆ tsupport φ := fun z hz =>
    by_contra fun h' => hz (crTestField_eq_zero (DJ := DJ) φ v h').1
  have hw : HasWeakFDerivOn volume Ω (fun z => a z • v) (fun z => (fderiv ℝ a z).smulRight v) :=
    (((a.contDiff.smul contDiff_const).contDiffOn.of_le (by simp) :
      ContDiffOn ℝ 1 (fun z => a z • v) Ω).hasWeakFDerivOn_fderiv (μ := volume)).congr_ae_deriv
        (.of_forall fun z => fderiv_smul_const (a.contDiff.differentiable (by simp) z) v)
  refine ⟨hw.sub ((hc.hasWeakFDerivOn.clm_comp A).contDiff_smul b.contDiff),
    φ.hasCompactSupport.mono' hs,
    (closure_minimal hs (isClosed_tsupport _)).trans φ.tsupport_subset,
    MemLpLoc.memLp_of_forall_notMem_eq_zero ?_ φ.hasCompactSupport φ.tsupport_subset
      fun z hz => (crTestField_eq_zero (DJ := DJ) φ v hz).1,
    (MemLpLoc.memLp_of_forall_notMem_eq_zero ?_ φ.hasCompactSupport φ.tsupport_subset
      fun z hz => (crTestField_eq_zero φ v hz).2).restrict _⟩
  · exact (a.contDiff.smul contDiff_const).continuous.continuousOn.memLpLoc.sub
      ((hJb.clm_comp A).continuousOn_smul b.contDiff.continuous.continuousOn)
  · have h1 : ContinuousOn (fun z => (fderiv ℝ a z).smulRight v) Ω :=
      (((StrongDual.smulRightL ℝ ℂ V).flip v).continuous.comp
        (a.contDiff.continuous_fderiv (by simp))).continuousOn
    have h2 : MemLpLoc p Ω (fun z => b z • A.comp (DJ z)) :=
      (hc.memLpLoc_deriv.clm_comp
        (ContinuousLinearMap.compL ℝ ℂ (V →L[ℝ] V) V A)).continuousOn_smul
          b.contDiff.continuous.continuousOn
    have h3 : MemLpLoc ⊤ Ω (fun z => (fderiv ℝ b z).smulRight (A (J z))) :=
      (hJb.clm_comp ((StrongDual.smulRightL ℝ ℂ V).flip.comp A)).clm_apply_continuousOn
        (b.contDiff.continuous_fderiv (by simp)).continuousOn
    exact h1.memLpLoc.sub (h2.add (h3.mono_exponent le_top))

/-- **The pointwise identity behind the order-zero lemma.** Where `J² = -1`, the pairing of the
formal adjoint with the test field `ψ = ∂_s φ • v - ∂_t φ • Jᵀ v`, minus `⟪ψ, η⟫`, is
`-⟪v, Δφ • ξ + ∂_s φ • f + ∂_t φ • g⟫`. -/
private theorem inner_crTestField_eq (φ : 𝓓(Ω, ℝ)) (v : V) (z : ℂ)
    (hJJ : z ∈ tsupport (φ : ℂ → ℝ) → J z (J z (ξ z)) = -ξ z) :
    ⟪v, Δ (φ : ℂ → ℝ) z • ξ z⟫_ℝ + ⟪v, fderiv ℝ (φ : ℂ → ℝ) z 1 • orderZeroS DJ S ξ η z +
      fderiv ℝ (φ : ℂ → ℝ) z I • orderZeroT J DJ S ξ η z⟫_ℝ =
      -((-⟪crTestFieldDeriv J DJ φ v z 1, ξ z⟫_ℝ - ⟪crTestFieldDeriv J DJ φ v z I, J z (ξ z)⟫_ℝ -
        ⟪crTestField J φ v z, DJ z I (ξ z)⟫_ℝ + ⟪crTestField J φ v z, S z (ξ z)⟫_ℝ) -
          ⟪crTestField J φ v z, η z⟫_ℝ) := by
  -- `Δφ = ∂_s (∂_s φ) + ∂_t (∂_t φ)`, and `∂_s (∂_t φ) = ∂_t (∂_s φ)`.
  have hΔ : Δ (φ : ℂ → ℝ) z = fderiv ℝ (∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) z 1 +
      fderiv ℝ (∂_{I} φ : 𝓓(Ω, ℝ)) z I := by
    rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z),
      show ((∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) : ℂ → ℝ) = fun w => fderiv ℝ (φ : ℂ → ℝ) w 1 from
        funext (TestFunction.lineDerivOp_apply_eq_fderiv φ 1),
      show ((∂_{I} φ : 𝓓(Ω, ℝ)) : ℂ → ℝ) = fun w => fderiv ℝ (φ : ℂ → ℝ) w I from
        funext (TestFunction.lineDerivOp_apply_eq_fderiv φ I)]
  have hsymm : fderiv ℝ (∂_{I} φ : 𝓓(Ω, ℝ)) z 1 = fderiv ℝ (∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) z I := by
    simpa only [TestFunction.lineDerivOp_apply_eq_fderiv] using
      congrArg (fun χ : 𝓓(Ω, ℝ) => χ z) (TestFunction.lineDerivOp_comm φ 1 I)
  rw [hΔ, ← TestFunction.lineDerivOp_apply_eq_fderiv φ 1,
    ← TestFunction.lineDerivOp_apply_eq_fderiv φ I]
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · simp only [crTestField, crTestFieldDeriv, orderZeroS, orderZeroT, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, real_inner_smul_left,
      inner_smul_right, inner_adjointApply, hJJ hz, inner_neg_right, hsymm]
    ring
  · obtain ⟨ha, hda⟩ := lineDerivOp_eq_zero_of_notMem φ 1 hz
    obtain ⟨hb, hdb⟩ := lineDerivOp_eq_zero_of_notMem φ I hz
    obtain ⟨hψ, hDψ⟩ := crTestField_eq_zero (J := J) (DJ := DJ) φ v hz
    simp [ha, hda, hb, hdb, hψ, hDψ]

/-- **Order-zero interior regularity for real Cauchy–Riemann equations with Sobolev
coefficients** (McDuff–Salamon, Lemma B.4.6). Let `V` be finite-dimensional, `p > 2`, and let
`J ∈ W^{1,p}_loc(Ω)` with `J² = -1` almost everywhere and `S ∈ Lᵖ_loc(Ω)`, in the sense of
`TauCeti.IsSobolevCRCoefficients`. If `ξ ∈ L^q_loc` is a weak solution of
`∂_s ξ + J ∂_t ξ + S ξ = η` on `Ω`, and `η ∈ Lʳ_loc` with `1 < r < ∞` and `1/p + 1/q ≤ 1/r`,
then `ξ ∈ W^{1,r}_loc(Ω)`. -/
theorem IsWeakCRSolution.memWkpLoc_one [FiniteDimensional ℝ V]
    (h : IsWeakCRSolution q Ω J DJ S ξ η) (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1) {r : ℝ≥0∞} (hr : 1 < r)
    (hr_top : r ≠ ⊤) (hpqr : p⁻¹ + q⁻¹ ≤ r⁻¹) (hη : MemLpLoc r Ω η) :
    MemWkpLoc r Ω 1 ξ := by
  have hpq : p⁻¹ + q⁻¹ ≤ 1 := hpqr.trans (ENNReal.inv_le_one.2 hr.le)
  have hloc := Ω.isOpen.isLocallyClosed
  have hJb := hc.memLpLoc_top_coeff hp
  obtain ⟨hfr, hgr⟩ := memLpLoc_orderZero h hc hJb hpqr hη
  have hξloc : LocallyIntegrableOn ξ Ω volume :=
    h.memLpLoc.locallyIntegrableOn (ENNReal.inv_le_one.1 (le_add_self.trans hpq)) hloc
  refine memWkpLoc_one_of_forall_integral_laplacian_smul_eq hr hr_top hξloc hfr hgr fun φ => ?_
  have hI1 : Integrable (fun z => Δ (φ : ℂ → ℝ) z • ξ z) := by
    simpa only [TestFunction.laplacianCLM_apply] using
      (laplacianCLM ℝ ℂ 𝓓(Ω, ℝ) φ).integrable_smul hξloc
  have hI2 : Integrable (fun z => fderiv ℝ (φ : ℂ → ℝ) z 1 • orderZeroS DJ S ξ η z +
      fderiv ℝ (φ : ℂ → ℝ) z I • orderZeroT J DJ S ξ η z) :=
    (integrable_fderiv_smul_of_locallyIntegrableOn (hfr.locallyIntegrableOn hr.le hloc) φ 1).add
      (integrable_fderiv_smul_of_locallyIntegrableOn (hgr.locallyIntegrableOn hr.le hloc) φ I)
  refine ext_inner_left ℝ fun v => ?_
  rw [← integral_inner hI1, inner_neg_right, ← integral_inner hI2]
  -- Test the weak equation against `ψ = ∂_s φ • v - ∂_t φ • Jᵀ v`.
  obtain ⟨hψw, hψc, hψΩ, hψb, hDψp⟩ := crTestField_props (DJ := DJ) hc hJb φ v
  obtain ⟨hPΩ, hPeq⟩ :=
    h.integral_inner_eq_of_hasWeakFDerivOn hc hpq hJb hψw hψc hψΩ hψb hDψp hpq
  have hΩT : ∀ z ∉ (Ω : Set ℂ), z ∉ tsupport (φ : ℂ → ℝ) :=
    fun z hz h' => hz (φ.tsupport_subset h')
  have hP0 : ∀ z ∉ (Ω : Set ℂ), -⟪crTestFieldDeriv J DJ φ v z 1, ξ z⟫_ℝ -
      ⟪crTestFieldDeriv J DJ φ v z I, J z (ξ z)⟫_ℝ - ⟪crTestField J φ v z, DJ z I (ξ z)⟫_ℝ +
        ⟪crTestField J φ v z, S z (ξ z)⟫_ℝ = 0 := fun z hz => by
    obtain ⟨hψ, hDψ⟩ := crTestField_eq_zero (J := J) (DJ := DJ) φ v (hΩT z hz)
    simp [hψ, hDψ]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hP0,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [(crTestField_eq_zero (J := J) (DJ := DJ) φ v (hΩT z hz)).1]] at hPeq
  have hψη : Integrable (fun z => ⟪crTestField J φ v z, η z⟫_ℝ) := by
    have h1 := (integrable_fderiv_smul_of_locallyIntegrableOn
      (hη.locallyIntegrableOn hr.le hloc) φ 1).const_inner (𝕜 := ℝ) v
    have h2 := (integrable_fderiv_smul_of_locallyIntegrableOn
      ((hJb.clm_apply hη).locallyIntegrableOn hr.le hloc) φ I).const_inner (𝕜 := ℝ) v
    refine (h1.sub h2).congr (.of_forall fun z => ?_)
    simp only [Pi.sub_apply, crTestField, TestFunction.lineDerivOp_apply_eq_fderiv,
      inner_sub_left, real_inner_smul_left, inner_smul_right, inner_adjointApply]
  -- `J² = -1` almost everywhere on the support of `φ`.
  have hJJ : ∀ᵐ z ∂volume, z ∈ tsupport (φ : ℂ → ℝ) → J z (J z (ξ z)) = -ξ z := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hJ2] with z hz hzT
    simpa using congrArg (fun M : V →L[ℝ] V => M (ξ z)) (hz (φ.tsupport_subset hzT))
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← integral_add (hI1.const_inner (𝕜 := ℝ) v) (hI2.const_inner (𝕜 := ℝ) v),
    integral_congr_ae (hJJ.mono fun z hz => inner_crTestField_eq φ v z hz), integral_neg,
    integral_sub (hPΩ.integrable_of_forall_notMem_eq_zero hP0) hψη, hPeq, sub_self, neg_zero]

end TauCeti
