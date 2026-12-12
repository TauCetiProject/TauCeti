/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
public import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
public import TauCeti.MeasureTheory.Function.Jacobian
public import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
public import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Change of variables in `W^{1,p}`

Let `U` and `V` be open subsets of a finite-dimensional real inner product space `E` and let
`Φ : E → E` map `U` injectively into `V`. Suppose that `Φ` is differentiable on `U`, that its
derivative is bounded, `‖DΦ‖ ≤ L` on `U`, and that its Jacobian is bounded below,
`c ≤ |det DΦ|` on `U` with `c > 0`. Then for `1 ≤ p < ∞`, precomposition with `Φ` maps
`W^{1,p}(V)` to `W^{1,p}(U)`, with the chain rule

`∇(u ∘ Φ)(x) = DΦ(x)* (∇u)(Φ x)` almost everywhere on `U`,

where `DΦ(x)*` is the adjoint of the derivative. It is a bounded linear operator
`TauCeti.W1p.compL`, of norm at most `max 1 L * c ^ (-1/p)`.

The Jacobian bound makes precomposition bounded on `Lᵖ`
(`MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn`,
`MeasureTheory.eLpNorm_comp_le_of_map_le_smul`), and with the bound on `DΦ` the pair
`(u ∘ Φ, DΦ* (∇u ∘ Φ))` is a bounded linear function of the value-gradient jet `(u, ∇u)`. For `u`
smooth on `V` this pair is the classical value and gradient of `u ∘ Φ`, so it lies in
`W^{1,p}(U)`. Since `W^{1,p}(U)` is closed in the space of jets and the smooth elements are dense
in `W^{1,p}(V)` (Meyers–Serrin, `TauCeti.Wkp.dense_contDiffOn_representatives` at order one),
the same holds for every `u ∈ W^{1,p}(V)`. Neither continuity of `DΦ` nor differentiability of
the inverse map is needed. When `U = Φ⁻¹(V)` and `Φ` is proper, for instance a homeomorphism,
precomposition also preserves zero boundary values: a test function on `V` composed with `Φ`
vanishes off the compact set `Φ⁻¹(tsupport φ) ⊆ U`.

A linear automorphism `e` needs no density argument, so precomposition with it is bounded on
`W^{1,p}` for every exponent `1 ≤ p ≤ ∞`, including `p = ∞`: the weak chain rule
`TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv_of_isAddHaarMeasure` gives the weak gradient
`e* (∇u ∘ e)` directly, and `e` multiplies `Lᵖ` norms by `|det e| ^ (-1/p)`.

The same change of variables at exponent one, applied on small balls, gives the chain rule for
weak derivatives under a `C¹` map `Φ` with invertible derivative on `U` and mapping it into `V`,
with no bound on `DΦ` or on the Jacobian and no injectivity: if `Du` is a weak derivative of `u`
on `V`, then `x ↦ Du(Φ x) ∘ DΦ(x)` is one of `u ∘ Φ` on `U`, for any complete codomain. By the
inverse function theorem `Φ` is injective on a small ball around each point of `U`; on such a ball
whose closure lies in `U` the derivative of `Φ` is bounded and its Jacobian is bounded below, so
`TauCeti.W1p.compL` applies to each scalar component `ℓ ∘ u`; the local identities glue
(`TauCeti.hasWeakFDerivOn_iff_locally`) and continuous linear functionals detect the
vector-valued identity (`TauCeti.hasWeakFDerivOn_of_forall_strongDual`). The chain rule needs no
inner product on the source: a linear equivalence with a Euclidean space of the same dimension
carries weak derivatives for any pair of additive Haar measures
(`TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv_of_isAddHaarMeasure`), so it holds on every
finite-dimensional real normed space with an additive Haar measure.

Such changes of variables are the standard tool for flattening the boundary of a domain that is
locally the region above a graph, which reduces trace and extension problems there to the
half-space, where `TauCeti.W1p.halfSpaceTrace` and `TauCeti.W1p.extendByReflectionL` apply.

## Main declarations

* `TauCeti.W1p.compL`: precomposition with `Φ` as a bounded operator
  `W^{1,p}(V) →L[ℝ] W^{1,p}(U)`.
* `TauCeti.W1p.value_compL_ae`, `TauCeti.W1p.gradient_compL_ae`: its value is `u ∘ Φ` and its
  weak gradient is `DΦ* (∇u ∘ Φ)`, almost everywhere on `U`.
* `TauCeti.W1p.norm_compL_le`, `TauCeti.W1p.opNorm_compL_le`: the norm bound.
* `TauCeti.W1p.norm_value_compL_inv_smul`, `TauCeti.W1p.norm_gradient_compL_inv_smul`: for the
  dilation `x ↦ r⁻¹ • x` from `U = r • V` onto `V`, the norms of the value and of the gradient
  are multiplied exactly by `|r| ^ (n / p)` and `|r| ^ (n / p - 1)`, where `n` is the dimension.
* `TauCeti.W1p.compL_mem_w1p0Submodule`: precomposition maps `W^{1,p}_0(V)` into `W^{1,p}_0(U)`.
* `TauCeti.W1p.compContinuousLinearEquivL`: precomposition with a linear automorphism `e`, for
  every exponent `1 ≤ p ≤ ∞`, with the norm bound
  `TauCeti.W1p.opNorm_compContinuousLinearEquivL_le`. For `p < ∞` it agrees with
  `TauCeti.W1p.compL` (`TauCeti.W1p.compContinuousLinearEquivL_eq_compL`).
* `TauCeti.W1p.norm_value_compContinuousLinearEquivL`,
  `TauCeti.W1p.norm_gradient_compContinuousLinearEquivL_le`: the `Lᵖ` norm of the value scales by
  `|det e| ^ (-1/p)`, and that of the gradient by at most `‖e‖ |det e| ^ (-1/p)`.
* `TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo`: the chain rule for weak derivatives under a
  `C¹` change of variables, on every finite-dimensional real normed source.
* `TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv_add`: its affine case `x ↦ A x + b`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.6, which assumes `Φ` to be a `C¹` diffeomorphism with bounded Jacobian matrices.
* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.4, proof of Theorem 1, where such a
  change of variables flattens the boundary.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff InnerProductSpace Pointwise Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
  {U V : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {Φ : E → E} {L c : ℝ}

/-! ### The pullback of value-gradient jets -/

/-- The action of a linear map `A` on a value-gradient jet: the value is kept and the gradient is
mapped by the adjoint `A*`. At `A = DΦ(x)` it records the chain rule for `u ∘ Φ`. -/
private def adjointJet (A : E →L[ℝ] E) (J : Sobolev1Jet E) : Sobolev1Jet E :=
  WithLp.toLp 2 (J.fst, A.adjoint J.snd)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem adjointJet_fst (A : E →L[ℝ] E) (J : Sobolev1Jet E) :
    (adjointJet A J).fst = J.fst :=
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem adjointJet_snd (A : E →L[ℝ] E) (J : Sobolev1Jet E) :
    (adjointJet A J).snd = A.adjoint J.snd :=
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem adjointJet_add (A : E →L[ℝ] E) (J K : Sobolev1Jet E) :
    adjointJet A (J + K) = adjointJet A J + adjointJet A K := by
  simp only [adjointJet, WithLp.add_fst, WithLp.add_snd, map_add, ← WithLp.toLp_add,
    Prod.mk_add_mk]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem adjointJet_smul (A : E →L[ℝ] E) (a : ℝ) (J : Sobolev1Jet E) :
    adjointJet A (a • J) = a • adjointJet A J := by
  simp only [adjointJet, WithLp.smul_fst, WithLp.smul_snd, map_smul, ← WithLp.toLp_smul,
    Prod.smul_mk]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_adjointJet :
    Continuous fun q : (E →L[ℝ] E) × Sobolev1Jet E => adjointJet q.1 q.2 := by
  unfold adjointJet
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_adjointJet_le {A : E →L[ℝ] E} (hA : ‖A‖ ≤ L) (J : Sobolev1Jet E) :
    ‖adjointJet A J‖ ≤ max 1 L * ‖J‖ := by
  have hM : 0 ≤ max 1 L := zero_le_one.trans (le_max_left _ _)
  have hsnd : ‖A.adjoint J.snd‖ ≤ max 1 L * ‖J.snd‖ := by
    refine (A.adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact hA.trans (le_max_right _ _)
  have hfst : ‖J.fst‖ ≤ max 1 L * ‖J.fst‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM (norm_nonneg _)) ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hfst 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hsnd 2
  rw [mul_pow] at h1 h2 ⊢
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 J, adjointJet_fst,
    adjointJet_snd]
  linarith

/-! ### The pullback operator on `Lᵖ` jets -/

section Operator

variable {C : ENNReal} (hm : AEMeasurable Φ (mu.restrict U))
  (hmap : (mu.restrict U).map Φ ≤ C • mu.restrict V) (hC : C ≠ ⊤)
  (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)

omit [Fact (1 ≤ p)] in
include hm hmap hL in
private theorem eLpNorm_adjointJet_comp_le (J : Sobolev1JetLp mu V p) :
    eLpNorm (fun x => adjointJet (fderiv ℝ Φ x) (J (Φ x))) p (mu.restrict U) ≤
      ENNReal.ofReal (max 1 L) * (C ^ (1 / p).toReal * eLpNorm J p (mu.restrict V)) := by
  have hJ := (Lp.aestronglyMeasurable J).comp_aemeasurable_of_map_absolutelyContinuous hm
    (Measure.absolutelyContinuous_of_le_smul hmap)
  have hmeas : AEStronglyMeasurable (fun x => adjointJet (fderiv ℝ Φ x) (J (Φ x)))
      (mu.restrict U) := continuous_adjointJet.comp_aestronglyMeasurable
    ((measurable_fderiv ℝ Φ).aestronglyMeasurable.prodMk hJ)
  calc eLpNorm (fun x => adjointJet (fderiv ℝ Φ x) (J (Φ x))) p (mu.restrict U)
      ≤ ENNReal.ofReal (max 1 L) * eLpNorm (fun x => J (Φ x)) p (mu.restrict U) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas ((ae_restrict_mem U.isOpen.measurableSet).mono
          fun x hx => norm_adjointJet_le (hL x hx) _) p
    _ ≤ ENNReal.ofReal (max 1 L) * (C ^ (1 / p).toReal * eLpNorm J p (mu.restrict V)) := by
        gcongr
        exact eLpNorm_comp_le_of_map_le_smul hm hmap p

include hm hmap hC hL in
private theorem memLp_adjointJet_comp (J : Sobolev1JetLp mu V p) :
    MemLp (fun x => adjointJet (fderiv ℝ Φ x) (J (Φ x))) p (mu.restrict U) :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2 <|
  (eLpNorm_adjointJet_comp_le hm hmap hL J).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hC)
      (Lp.eLpNorm_lt_top J)))

/-- The pullback `(a, g) ↦ (a ∘ Φ, DΦ* (g ∘ Φ))` of `Lᵖ` value-gradient jets on `V` to jets on
`U`, a bounded linear operator. -/
private def pullbackJetL : Sobolev1JetLp mu V p →L[ℝ] Sobolev1JetLp mu U p :=
  LinearMap.mkContinuous
    { toFun := fun J => (memLp_adjointJet_comp hm hmap hC hL J).toLp _
      map_add' := fun J K => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_comp_of_map_absolutelyContinuous hm
          (Measure.absolutelyContinuous_of_le_smul hmap) (Lp.coeFn_add J K)] with x hx
        rw [hx, Pi.add_apply, adjointJet_add, Pi.add_apply]
      map_smul' := fun a J => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_comp_of_map_absolutelyContinuous hm
          (Measure.absolutelyContinuous_of_le_smul hmap) (Lp.coeFn_smul a J)] with x hx
        rw [hx, Pi.smul_apply, adjointJet_smul, Pi.smul_apply] }
    (max 1 L * (C ^ (1 / p).toReal).toReal) fun J => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, mul_assoc, Lp.norm_def,
        ← ENNReal.toReal_mul, ← ENNReal.toReal_ofReal (zero_le_one.trans (le_max_left 1 L)),
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC) (Lp.eLpNorm_ne_top J)))
        (eLpNorm_adjointJet_comp_le hm hmap hL J)

private theorem norm_pullbackJetL_le (J : Sobolev1JetLp mu V p) :
    ‖pullbackJetL hm hmap hC hL J‖ ≤ max 1 L * (C ^ (1 / p).toReal).toReal * ‖J‖ :=
  (pullbackJetL hm hmap hC hL).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _
    (by positivity) _) J

private theorem pullbackJetL_ae (J : Sobolev1JetLp mu V p) :
    pullbackJetL hm hmap hC hL J =ᵐ[mu.restrict U]
      fun x => adjointJet (fderiv ℝ Φ x) (J (Φ x)) :=
  (memLp_adjointJet_comp hm hmap hC hL J).coeFn_toLp

variable [mu.IsAddHaarMeasure]

/-- The smooth case: if the value of `u ∈ W^{1,p}(V)` is represented by a `C¹` function `f` on
`V`, the pulled-back jet is the classical value and gradient of `f ∘ Φ`, so it lies in
`W^{1,p}(U)`. -/
private theorem pullbackJetL_mem_of_contDiffOn (hΦ : DifferentiableOn ℝ Φ U)
    (hmaps : MapsTo Φ U V) (u : W1p mu V p) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f V)
    (hu : (W1p.value u : E → ℝ) =ᵐ[mu.restrict V] f) :
    pullbackJetL hm hmap hC hL (u : Sobolev1JetLp mu V p) ∈ w1pSubmodule mu U p := by
  set T := pullbackJetL hm hmap hC hL (u : Sobolev1JetLp mu V p)
  have hac := Measure.absolutelyContinuous_of_le_smul hmap
  have hΦx : ∀ x ∈ (U : Set E), DifferentiableAt ℝ Φ x := fun x hx =>
    (hΦ x hx).differentiableAt (U.isOpen.mem_nhds hx)
  have hfy : ∀ y ∈ (V : Set E), DifferentiableAt ℝ f y := fun y hy =>
    (hf.differentiableOn one_ne_zero y hy).differentiableAt (V.isOpen.mem_nhds hy)
  -- The weak gradient of `u` is the classical derivative of `f`.
  have hgrad : ∀ᵐ y ∂mu.restrict V, innerSL ℝ (W1p.gradient u y) = fderiv ℝ f y :=
    ((W1p.hasWeakFDerivOn u).congr_ae hu).ae_eq_fderiv
      ((hf.continuousOn_fderiv_of_isOpen V.isOpen le_rfl).locallyIntegrableOn
        V.isOpen.measurableSet) hfy
  have hval : Sobolev1JetLp.value T =ᵐ[mu.restrict U] f ∘ Φ := by
    filter_upwards [Sobolev1JetLp.value_apply_ae T,
      pullbackJetL_ae hm hmap hC hL (u : Sobolev1JetLp mu V p),
      ae_comp_of_map_absolutelyContinuous hm hac (W1p.value_apply_ae u),
      ae_comp_of_map_absolutelyContinuous hm hac hu] with x h1 h2 h3 h4
    rw [h1, h2, adjointJet_fst, ← h3, Function.comp_apply, h4]
  have hder : Sobolev1JetLp.candidateWeakFDeriv T =ᵐ[mu.restrict U] fderiv ℝ (f ∘ Φ) := by
    filter_upwards [Sobolev1JetLp.gradient_apply_ae T,
      pullbackJetL_ae hm hmap hC hL (u : Sobolev1JetLp mu V p),
      ae_comp_of_map_absolutelyContinuous hm hac (W1p.gradient_apply_ae u),
      ae_comp_of_map_absolutelyContinuous hm hac hgrad,
      ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 h3 h4 hx
    ext v
    rw [Sobolev1JetLp.candidateWeakFDeriv_apply, h1, h2, adjointJet_snd, ← h3,
      ContinuousLinearMap.adjoint_inner_right, fderiv_comp x (hfy _ (hmaps hx)) (hΦx x hx),
      ContinuousLinearMap.comp_apply, ← h4, innerSL_apply_apply, real_inner_comm]
  have hTloc : LocallyIntegrableOn (Sobolev1JetLp.candidateWeakFDeriv T) U mu := by
    rw [funext (Sobolev1JetLp.candidateWeakFDeriv_def T)]
    exact (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).locallyIntegrableOn_comp
      (Lp.locallyIntegrableOn (Sobolev1JetLp.gradient T) Fact.out)
  rw [mem_w1pSubmodule_iff_hasWeakFDerivOn]
  exact ((hasWeakFDerivOn_of_differentiableOn ((locallyIntegrableOn_congr hder).1 hTloc)
    fun x hx => (hfy _ (hmaps hx)).comp x (hΦx x hx)).congr_ae hval.symm).congr_ae_deriv
      hder.symm

/-- For `p < ∞` the pulled-back jet of every `u ∈ W^{1,p}(V)` lies in `W^{1,p}(U)`: the set of
`u` for which it does is closed, and contains the smooth elements, which are dense. -/
private theorem pullbackJetL_mem (hp : p ≠ ⊤) (hΦ : DifferentiableOn ℝ Φ U)
    (hmaps : MapsTo Φ U V) (u : W1p mu V p) :
    pullbackJetL hm hmap hC hL (u : Sobolev1JetLp mu V p) ∈ w1pSubmodule mu U p := by
  have hclosed : IsClosed {u : W1p mu V p |
      pullbackJetL hm hmap hC hL (u : Sobolev1JetLp mu V p) ∈ w1pSubmodule mu U p} :=
    (w1pSubmodule mu U p).isClosed.preimage
      ((pullbackJetL hm hmap hC hL).continuous.comp continuous_subtypeVal)
  refine closure_minimal ?_ hclosed (Wkp.dense_contDiffOn_representatives hp 1 u)
  rintro (v : Wkp mu V p 1) ⟨f, hf, hv⟩
  rw [Wkp.value_one] at hv
  exact pullbackJetL_mem_of_contDiffOn hm hmap hC hL hΦ hmaps v (hf.of_le (by simp)) hv

end Operator

/-! ### Precomposition with a change of variables -/

section ChangeOfVariables

variable [mu.IsAddHaarMeasure]

variable (Φ) (hp : p ≠ ⊤) (hΦ : DifferentiableOn ℝ Φ U) (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V)
  (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L) (hc : 0 < c)
  (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)

/-- **Change of variables in `W^{1,p}`.** Let `Φ` be differentiable and injective on `U`, mapping
`U` into `V`, with `‖DΦ‖ ≤ L` and `c ≤ |det DΦ|` on `U` for some `c > 0`. For `1 ≤ p < ∞`,
precomposition with `Φ` is a bounded linear operator `W^{1,p}(V) →L[ℝ] W^{1,p}(U)`, with value
`u ∘ Φ` (`TauCeti.W1p.value_compL_ae`) and weak gradient `DΦ* (∇u ∘ Φ)`
(`TauCeti.W1p.gradient_compL_ae`). -/
def W1p.compL : W1p mu V p →L[ℝ] W1p mu U p :=
  ContinuousLinearMap.codRestrict
    ((pullbackJetL (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne') hL).comp
        (w1pSubmodule mu V p).toSubmodule.subtypeL)
    (w1pSubmodule mu U p).toSubmodule
    (fun u => pullbackJetL_mem (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne') hL hp hΦ hmaps u)

/-- The ambient jet of `W1p.compL Φ … u` is the pulled-back jet of `u`. -/
private theorem coe_compL (u : W1p mu V p) :
    ((W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u : W1p mu U p) : Sobolev1JetLp mu U p) =
      pullbackJetL (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
        (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet)
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne') hL (u : Sobolev1JetLp mu V p) :=
  rfl

private theorem coe_compL_ae (u : W1p mu V p) :
    ((W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u : W1p mu U p) : Sobolev1JetLp mu U p)
      =ᵐ[mu.restrict U] fun x =>
        adjointJet (fderiv ℝ Φ x) ((u : Sobolev1JetLp mu V p) (Φ x)) :=
  pullbackJetL_ae (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
    (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne') hL _

/-- The value of `W1p.compL Φ … u` is `u ∘ Φ`, almost everywhere on `U`. -/
theorem W1p.value_compL_ae (u : W1p mu V p) :
    W1p.value (W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u) =ᵐ[mu.restrict U]
      fun x => W1p.value u (Φ x) := by
  filter_upwards [W1p.value_apply_ae (W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u),
    coe_compL_ae Φ hp hΦ hinj hmaps hL hc hdet u,
    ae_comp_of_map_absolutelyContinuous (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet))
      (W1p.value_apply_ae u)]
    with x h1 h2 h3
  rw [h1, h2, adjointJet_fst, h3]

/-- **The chain rule for weak gradients.** The weak gradient of `W1p.compL Φ … u` is
`DΦ(x)* (∇u)(Φ x)`, almost everywhere on `U`. -/
theorem W1p.gradient_compL_ae (u : W1p mu V p) :
    W1p.gradient (W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u) =ᵐ[mu.restrict U]
      fun x => (fderiv ℝ Φ x).adjoint (W1p.gradient u (Φ x)) := by
  filter_upwards [W1p.gradient_apply_ae (W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u),
    coe_compL_ae Φ hp hΦ hinj hmaps hL hc hdet u,
    ae_comp_of_map_absolutelyContinuous (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet))
      (W1p.gradient_apply_ae u)]
    with x h1 h2 h3
  rw [h1, h2, adjointJet_snd, h3]

/-- Pointwise norm bound: `‖W1p.compL Φ … u‖ ≤ max 1 L * c ^ (-1/p) * ‖u‖`. -/
theorem W1p.norm_compL_le (u : W1p mu V p) :
    ‖W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u‖ ≤ max 1 L * c⁻¹ ^ (1 / p).toReal * ‖u‖ := by
  have h := norm_pullbackJetL_le (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
    (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne') hL (u : Sobolev1JetLp mu V p)
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le] at h
  rwa [← Submodule.norm_coe, coe_compL, ← Submodule.norm_coe u]

/-- `W1p.compL Φ …` has operator norm at most `max 1 L * c ^ (-1/p)`. -/
theorem W1p.opNorm_compL_le :
    ‖(W1p.compL Φ hp hΦ hinj hmaps hL hc hdet : W1p mu V p →L[ℝ] W1p mu U p)‖ ≤
      max 1 L * c⁻¹ ^ (1 / p).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (W1p.norm_compL_le Φ hp hΦ hinj hmaps hL hc hdet)

/-- **Zero boundary values are preserved.** If `Φ` is proper and `U = Φ⁻¹(V)`, then
precomposition with `Φ` maps `W^{1,p}_0(V)` into `W^{1,p}_0(U)`. -/
theorem W1p.compL_mem_w1p0Submodule (hΦp : IsProperMap Φ) (hUV : (U : Set E) = Φ ⁻¹' V)
    {u : W1p mu V p} (hu : u ∈ w1p0Submodule mu V p) :
    W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u ∈ w1p0Submodule mu U p := by
  refine w1p0Submodule_subset_of_isClosed (p := p)
    ((w1p0Submodule mu U p).isClosed.preimage
      (W1p.compL Φ hp hΦ hinj hmaps hL hc hdet).continuous)
    (fun φ => ?_) hu
  -- A test function `φ` on `V` composed with `Φ` vanishes off the compact `Φ⁻¹(tsupport φ) ⊆ U`.
  have hK : IsCompact (Φ ⁻¹' tsupport φ) := hΦp.isCompact_preimage φ.hasCompactSupport.isCompact
  have hKU : Φ ⁻¹' tsupport φ ⊆ U := hUV ▸ preimage_mono φ.tsupport_subset
  refine W1p.mem_w1p0Submodule_of_isCompact hp hK hKU ?_
  filter_upwards [W1p.value_compL_ae Φ hp hΦ hinj hmaps hL hc hdet _,
    ae_comp_of_map_absolutelyContinuous (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet))
      (W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) φ)] with x h1 h2 hxK
  rw [h1, h2]
  exact image_eq_zero_of_notMem_tsupport hxK

/-- **Zero boundary values are preserved by a change of variables with a continuous inverse.** If a
map `Ψ`, continuous on `V` and mapping `V` into `U`, is a left inverse of `Φ` on `U`, then
precomposition with `Φ` maps `W^{1,p}_0(V)` into `W^{1,p}_0(U)`. Unlike
`TauCeti.W1p.compL_mem_w1p0Submodule`, nothing is assumed about `Φ` outside `U`. -/
theorem W1p.compL_mem_w1p0Submodule_of_leftInvOn {Ψ : E → E} (hΨ : ContinuousOn Ψ V)
    (hΨmaps : MapsTo Ψ V U) (hΨΦ : LeftInvOn Ψ Φ U) {u : W1p mu V p}
    (hu : u ∈ w1p0Submodule mu V p) :
    W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u ∈ w1p0Submodule mu U p := by
  refine w1p0Submodule_subset_of_isClosed (p := p)
    ((w1p0Submodule mu U p).isClosed.preimage
      (W1p.compL Φ hp hΦ hinj hmaps hL hc hdet).continuous)
    (fun φ => ?_) hu
  -- On `U`, a test function `φ` on `V` composed with `Φ` vanishes off the compact `Ψ(tsupport φ)`.
  have hK : IsCompact (Ψ '' tsupport φ) :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn (hΨ.mono φ.tsupport_subset)
  refine W1p.mem_w1p0Submodule_of_isCompact hp hK
    (hΨmaps.mono_left φ.tsupport_subset).image_subset ?_
  filter_upwards [W1p.value_compL_ae Φ hp hΦ hinj hmaps hL hc hdet _,
    ae_comp_of_map_absolutelyContinuous (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet))
      (W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) φ),
    ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 hxU hxK
  rw [h1, h2]
  exact image_eq_zero_of_notMem_tsupport fun hx => hxK ⟨Φ x, hx, hΨΦ hxU⟩

/-- If `Ψ` is a change of variables from `V` into `U` with `Ψ ∘ Φ = id` on `U`, precomposing with
`Ψ` and then with `Φ` is the identity of `W^{1,p}(U)`. -/
theorem W1p.compL_compL_of_leftInvOn {Ψ : E → E} {L' c' : ℝ} (hΨ : DifferentiableOn ℝ Ψ V)
    (hΨinj : InjOn Ψ V) (hΨmaps : MapsTo Ψ V U) (hΨL : ∀ y ∈ (V : Set E), ‖fderiv ℝ Ψ y‖ ≤ L')
    (hc' : 0 < c') (hΨdet : ∀ y ∈ (V : Set E), c' ≤ |(fderiv ℝ Ψ y).det|)
    (hΨΦ : LeftInvOn Ψ Φ U) (u : W1p mu U p) :
    W1p.compL Φ hp hΦ hinj hmaps hL hc hdet (W1p.compL Ψ hp hΨ hΨinj hΨmaps hΨL hc' hΨdet u) =
      u := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compL_ae Φ hp hΦ hinj hmaps hL hc hdet _,
    ae_comp_of_map_absolutelyContinuous (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet))
      (W1p.value_compL_ae Ψ hp hΨ hΨinj hΨmaps hΨL hc' hΨdet u),
    ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 hx
  rw [h1, h2, hΨΦ hx]

end ChangeOfVariables

/-! ### Linear changes of variables -/

section LinearChangeOfVariables

variable [mu.IsAddHaarMeasure] (e : E ≃L[ℝ] E) (hUV : (U : Set E) = e ⁻¹' V)

include hUV in
/-- The value `u ∘ e` lies in `Lᵖ(U)`. -/
private theorem memLp_value_comp_continuousLinearEquiv (u : W1p mu V p) :
    MemLp (fun x => W1p.value u (e x)) p (mu.restrict U) := by
  rw [hUV]
  exact (Lp.memLp (W1p.value u)).comp_continuousLinearEquiv_restrict_preimage e

include hUV in
/-- The transported gradient `e* (∇u ∘ e)` lies in `Lᵖ(U)`. -/
private theorem memLp_adjoint_gradient_comp_continuousLinearEquiv (u : W1p mu V p) :
    MemLp (fun x => (e : E →L[ℝ] E).adjoint (W1p.gradient u (e x))) p (mu.restrict U) := by
  rw [hUV]
  exact (e : E →L[ℝ] E).adjoint.comp_memLp'
    ((Lp.memLp (W1p.gradient u)).comp_continuousLinearEquiv_restrict_preimage e)

/-- The element `u ∘ e` of `W^{1,p}(U)`, before linearity and boundedness are proved. -/
private def compContinuousLinearEquivAux (u : W1p mu V p) : W1p mu U p :=
  W1p.mk ((memLp_value_comp_continuousLinearEquiv e hUV u).toLp _)
    ((memLp_adjoint_gradient_comp_continuousLinearEquiv e hUV u).toLp _) <| by
      refine (((W1p.hasWeakFDerivOn u).comp_continuousLinearEquiv_of_isAddHaarMeasure e
        (hUV ▸ mapsTo_preimage e V)).congr_ae
          (memLp_value_comp_continuousLinearEquiv e hUV u).coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [(memLp_adjoint_gradient_comp_continuousLinearEquiv e hUV u).coeFn_toLp]
        with x hx
      ext v
      simp [hx, ContinuousLinearMap.adjoint_inner_left]

private theorem value_compContinuousLinearEquivAux_ae (u : W1p mu V p) :
    W1p.value (compContinuousLinearEquivAux e hUV u) =ᵐ[mu.restrict U]
      fun x => W1p.value u (e x) := by
  rw [compContinuousLinearEquivAux, W1p.value_mk]
  exact MemLp.coeFn_toLp _

private theorem gradient_compContinuousLinearEquivAux_ae (u : W1p mu V p) :
    W1p.gradient (compContinuousLinearEquivAux e hUV u) =ᵐ[mu.restrict U]
      fun x => (e : E →L[ℝ] E).adjoint (W1p.gradient u (e x)) := by
  rw [compContinuousLinearEquivAux, W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-- The norm bound behind `TauCeti.W1p.compContinuousLinearEquivL`: pointwise the jet of `u ∘ e`
is at most `max 1 ‖e‖` times the jet of `u` at `e x`, and the change of variables `e` multiplies
`Lᵖ` norms by `|det e| ^ (-1/p)`. -/
private theorem norm_compContinuousLinearEquivAux_le (u : W1p mu V p) :
    ‖compContinuousLinearEquivAux e hUV u‖ ≤
      max 1 ‖(e : E →L[ℝ] E)‖ * |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal * ‖u‖ := by
  have hqmp := e.quasiMeasurePreserving_restrict mu (hUV ▸ mapsTo_preimage e V)
  have h := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage mu
    (u : Sobolev1JetLp mu V p) e p (s := V)
  rw [← hUV] at h
  have hle : eLpNorm (compContinuousLinearEquivAux e hUV u : Sobolev1JetLp mu U p) p
      (mu.restrict U) ≤ ENNReal.ofReal (max 1 ‖(e : E →L[ℝ] E)‖) *
        eLpNorm ((u : Sobolev1JetLp mu V p) ∘ e) p (mu.restrict U) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) ?_ p
    filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (compContinuousLinearEquivAux e hUV u),
      value_compContinuousLinearEquivAux_ae e hUV u,
      gradient_compContinuousLinearEquivAux_ae e hUV u,
      hqmp.ae (W1p.coe_ae_eq_toLp_value_gradient u)] with x h1 h2 h3 h4
    rw [Function.comp_apply, h1, h4, h2, h3]
    exact Sobolev1Jet.norm_toLp_le_max_one_mul _
      (((e : E →L[ℝ] E).adjoint.le_opNorm _).trans_eq (by simp))
  rw [h] at hle
  rw [← Submodule.norm_coe, ← Submodule.norm_coe u, Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _), mul_assoc]

/-- **Linear changes of variables in `W^{1,p}`.** For every exponent `1 ≤ p ≤ ∞`, precomposition
with a continuous linear automorphism `e` of `E` is a bounded operator from `W^{1,p}(V)` to
`W^{1,p}(U)` for `U = e⁻¹(V)`, with value `u ∘ e`
(`TauCeti.W1p.value_compContinuousLinearEquivL_ae`) and weak gradient `e* (∇u ∘ e)`
(`TauCeti.W1p.gradient_compContinuousLinearEquivL_ae`). -/
def W1p.compContinuousLinearEquivL : W1p mu V p →L[ℝ] W1p mu U p :=
  LinearMap.mkContinuous
    { toFun := compContinuousLinearEquivAux e hUV
      map_add' u v := by
        have hqmp := e.quasiMeasurePreserving_restrict mu (hUV ▸ mapsTo_preimage e V)
        refine W1p.ext_value (Lp.ext ?_)
        filter_upwards [value_compContinuousLinearEquivAux_ae e hUV (u + v),
          W1p.value_add_ae (compContinuousLinearEquivAux e hUV u)
            (compContinuousLinearEquivAux e hUV v),
          value_compContinuousLinearEquivAux_ae e hUV u,
          value_compContinuousLinearEquivAux_ae e hUV v, hqmp.ae (W1p.value_add_ae u v)]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' a u := by
        have hqmp := e.quasiMeasurePreserving_restrict mu (hUV ▸ mapsTo_preimage e V)
        refine W1p.ext_value (Lp.ext ?_)
        filter_upwards [value_compContinuousLinearEquivAux_ae e hUV (a • u),
          W1p.value_smul_ae a (compContinuousLinearEquivAux e hUV u),
          value_compContinuousLinearEquivAux_ae e hUV u, hqmp.ae (W1p.value_smul_ae a u)]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    _ (norm_compContinuousLinearEquivAux_le e hUV)

/-- The value of `W1p.compContinuousLinearEquivL e hUV u` is `u ∘ e`, almost everywhere on `U`. -/
theorem W1p.value_compContinuousLinearEquivL_ae (u : W1p mu V p) :
    W1p.value (W1p.compContinuousLinearEquivL e hUV u) =ᵐ[mu.restrict U]
      fun x => W1p.value u (e x) :=
  value_compContinuousLinearEquivAux_ae e hUV u

/-- The weak gradient of `W1p.compContinuousLinearEquivL e hUV u` is `e* (∇u ∘ e)`, almost
everywhere on `U`. -/
theorem W1p.gradient_compContinuousLinearEquivL_ae (u : W1p mu V p) :
    W1p.gradient (W1p.compContinuousLinearEquivL e hUV u) =ᵐ[mu.restrict U]
      fun x => (e : E →L[ℝ] E).adjoint (W1p.gradient u (e x)) :=
  gradient_compContinuousLinearEquivAux_ae e hUV u

/-- Precomposition with a linear automorphism multiplies the `W^{1,p}` norm by at most
`max 1 ‖e‖ |det e| ^ (-1/p)`. -/
theorem W1p.opNorm_compContinuousLinearEquivL_le :
    ‖(W1p.compContinuousLinearEquivL e hUV : W1p mu V p →L[ℝ] W1p mu U p)‖ ≤
      max 1 ‖(e : E →L[ℝ] E)‖ * |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- For `p < ∞`, precomposition with a linear automorphism `e` is the change of variables
`W1p.compL` along `e`, with the bounds `‖De‖ ≤ ‖e‖` and `|det e| ≤ |det De|`. -/
theorem W1p.compContinuousLinearEquivL_eq_compL (hp : p ≠ ⊤) :
    W1p.compContinuousLinearEquivL (mu := mu) e hUV =
      W1p.compL e hp (L := ‖(e : E →L[ℝ] E)‖) (c := |(e : E →L[ℝ] E).det|)
        e.differentiable.differentiableOn e.injective.injOn (hUV ▸ mapsTo_preimage e V)
        (fun x _ => by rw [e.fderiv])
        (abs_pos.2 (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero)
        (fun x _ => by rw [e.fderiv]) := by
  ext u : 1
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compContinuousLinearEquivL_ae e hUV u,
    W1p.value_compL_ae e hp _ _ _ _ _ _ u] with x h1 h2
  rw [h1, h2]

open scoped Distributions in
/-- Precomposition with a linear automorphism maps `W^{1,p}_0(V)` into `W^{1,p}_0(U)`, for every
exponent `1 ≤ p ≤ ∞`: the composite `φ ∘ e` of a test function is again a test function. -/
theorem W1p.compContinuousLinearEquivL_mem_w1p0Submodule {u : W1p mu V p}
    (hu : u ∈ w1p0Submodule mu V p) :
    W1p.compContinuousLinearEquivL e hUV u ∈ w1p0Submodule mu U p := by
  refine w1p0Submodule_subset_of_isClosed (p := p)
    ((w1p0Submodule mu U p).isClosed.preimage
      (W1p.compContinuousLinearEquivL (mu := mu) (p := p) e hUV).continuous)
    (fun φ => ?_) hu
  let ψ : 𝓓(U, ℝ) := φ.compOfIsProperMap e.contDiff.contDiffOn e.toHomeomorph.isProperMap hUV.ge
  have heq : W1p.compContinuousLinearEquivL e hUV (W1p.ofTestFunctionₗ mu V p φ) =
      W1p.ofTestFunctionₗ mu U p ψ := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_compContinuousLinearEquivL_ae (p := p) e hUV _,
      (e.quasiMeasurePreserving_restrict mu (hUV ▸ mapsTo_preimage e V)).ae
        (testFunctionLp_apply_ae (mu := mu) p φ),
      testFunctionLp_apply_ae (mu := mu) p ψ] with x h1 h2 h3
    rw [h1, W1p.value_ofTestFunctionₗ, h2, W1p.value_ofTestFunctionₗ, h3]
    exact (congrFun (TestFunction.compOfIsProperMap_apply _ _ _ _) x).symm
  rw [Set.mem_preimage, heq]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ

/-- **Linear changes of variables scale the `Lᵖ` norm.** For a linear automorphism `e` of `E` and
`U = e⁻¹(V)`, the value of `u ∘ e` has `Lᵖ(U)` norm `|det e| ^ (-1/p)` times the `Lᵖ(V)` norm of
the value of `u`. -/
theorem W1p.norm_value_compContinuousLinearEquivL (u : W1p mu V p) :
    ‖W1p.value (W1p.compContinuousLinearEquivL e hUV u)‖ =
      |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal * ‖W1p.value u‖ := by
  have h := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage mu (W1p.value u) e p
    (s := V)
  rw [← hUV] at h
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (W1p.value_compContinuousLinearEquivL_ae e hUV u), ← Function.comp_def, h,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- **Linear changes of variables and the weak gradient.** For a linear automorphism `e` of `E`
and `U = e⁻¹(V)`, the weak gradient of `u ∘ e` has `Lᵖ(U)` norm at most `‖e‖ |det e| ^ (-1/p)`
times the `Lᵖ(V)` norm of the weak gradient of `u`. -/
theorem W1p.norm_gradient_compContinuousLinearEquivL_le (u : W1p mu V p) :
    ‖W1p.gradient (W1p.compContinuousLinearEquivL e hUV u)‖ ≤
      ‖(e : E →L[ℝ] E)‖ *
        (|(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal * ‖W1p.gradient u‖) := by
  have h := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage mu (W1p.gradient u) e p
    (s := V)
  rw [← hUV] at h
  -- Pointwise, `∇(u ∘ e) = e* (∇u ∘ e)` and `‖e*‖ = ‖e‖`.
  have hle : eLpNorm (W1p.gradient (W1p.compContinuousLinearEquivL e hUV u)) p
      (mu.restrict U) ≤ ENNReal.ofReal ‖(e : E →L[ℝ] E)‖ * eLpNorm (W1p.gradient u ∘ e) p
        (mu.restrict U) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) ?_ p
    filter_upwards [W1p.gradient_compContinuousLinearEquivL_ae e hUV u] with x hx
    rw [hx]
    exact ((e : E →L[ℝ] E).adjoint.le_opNorm _).trans_eq (by simp)
  rw [h] at hle
  rw [Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
    (Lp.eLpNorm_ne_top _))) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]

end LinearChangeOfVariables

/-! ### Dilations -/

section Dilation

variable [mu.IsAddHaarMeasure] (hp : p ≠ ⊤) {r : ℝ}
  (hΦ : DifferentiableOn ℝ (fun x : E => r⁻¹ • x) U) (hinj : InjOn (fun x : E => r⁻¹ • x) U)
  (hmaps : MapsTo (fun x : E => r⁻¹ • x) U V)
  (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ (fun x : E => r⁻¹ • x) x‖ ≤ L) (hc : 0 < c)
  (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ (fun x : E => r⁻¹ • x) x).det|)

/-- **Dilation scaling of the value.** If `U = r • V` with `r ≠ 0`, the dilate `u (r⁻¹ • ·)` of
`u ∈ W^{1,p}(V)` has `‖u (r⁻¹ • ·)‖_{Lᵖ(U)} = |r| ^ (n / p) * ‖u‖_{Lᵖ(V)}`, where `n` is the
dimension of `E`. The regularity hypotheses of `TauCeti.W1p.compL` are arguments, since they
appear in the statement; each holds for every such dilation. -/
theorem W1p.norm_value_compL_inv_smul (hr : r ≠ 0) (hUV : (U : Set E) = r • (V : Set E))
    (u : W1p mu V p) :
    ‖W1p.value (W1p.compL (fun x : E => r⁻¹ • x) hp hΦ hinj hmaps hL hc hdet u)‖ =
      |r| ^ ((Module.finrank ℝ E : ℝ) / p.toReal) * ‖W1p.value u‖ := by
  have he : eLpNorm (W1p.value (W1p.compL _ hp hΦ hinj hmaps hL hc hdet u)) p (mu.restrict U) =
      ENNReal.ofReal (|r| ^ ((Module.finrank ℝ E : ℝ) / p.toReal)) *
        eLpNorm (W1p.value u) p (mu.restrict V) := by
    rw [eLpNorm_congr_ae (W1p.value_compL_ae _ hp hΦ hinj hmaps hL hc hdet u), hUV,
      Measure.eLpNorm_comp_inv_smul_restrict_smul mu _ hr]
  rw [Lp.norm_def, Lp.norm_def, he]
  simp [ENNReal.toReal_mul, Real.rpow_nonneg (abs_nonneg r)]

/-- **Dilation scaling of the gradient.** If `U = r • V` with `r ≠ 0`, the dilate `u (r⁻¹ • ·)` of
`u ∈ W^{1,p}(V)` has `‖∇(u (r⁻¹ • ·))‖_{Lᵖ(U)} = |r| ^ (n / p - 1) * ‖∇u‖_{Lᵖ(V)}`, where `n` is
the dimension of `E`: the chain rule contributes the factor `r⁻¹`. -/
theorem W1p.norm_gradient_compL_inv_smul (hr : r ≠ 0) (hUV : (U : Set E) = r • (V : Set E))
    (u : W1p mu V p) :
    ‖W1p.gradient (W1p.compL (fun x : E => r⁻¹ • x) hp hΦ hinj hmaps hL hc hdet u)‖ =
      |r| ^ ((Module.finrank ℝ E : ℝ) / p.toReal - 1) * ‖W1p.gradient u‖ := by
  -- The chain rule contributes the factor `r⁻¹`, and the dilation law the factor `|r| ^ (n / p)`.
  have h := W1p.gradient_compL_ae _ hp hΦ hinj hmaps hL hc hdet u
  simp only [fderiv_const_smul_id, map_smulₛₗ, ContinuousLinearMap.adjoint_id, conj_trivial,
    smul_apply, ContinuousLinearMap.id_apply] at h
  have he : eLpNorm (W1p.gradient (W1p.compL _ hp hΦ hinj hmaps hL hc hdet u)) p (mu.restrict U) =
      ‖r⁻¹‖ₑ * (ENNReal.ofReal (|r| ^ ((Module.finrank ℝ E : ℝ) / p.toReal)) *
        eLpNorm (W1p.gradient u) p (mu.restrict V)) := by
    rw [eLpNorm_congr_ae h, hUV, ← Measure.eLpNorm_comp_inv_smul_restrict_smul mu _ hr]
    exact eLpNorm_const_smul _ _ _ _
  -- It remains to compute the real factor `|r|⁻¹ * |r| ^ (n / p) = |r| ^ (n / p - 1)`.
  rw [Lp.norm_def, Lp.norm_def, he]
  simp [ENNReal.toReal_mul, Real.rpow_nonneg (abs_nonneg r), Real.rpow_sub_one (abs_ne_zero.2 hr)]
  ring

end Dilation

/-! ### The chain rule for weak derivatives under a `C¹` change of variables -/

section ChainRule

variable [mu.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A real-valued function with a weak derivative on `V` gives, on an open set `V'` with compact
closure in `V`, an element of `W^{1,1}(V')` whose value is `u` and whose weak gradient represents
`Du` almost everywhere. -/
private theorem exists_w1p_one_ae_eq {u : E → ℝ} {Du : E → E →L[ℝ] ℝ}
    (hu : HasWeakFDerivOn mu V u Du) {V' : Opens E} (hV'V : closure (V' : Set E) ⊆ V)
    (hV'c : IsCompact (closure (V' : Set E))) :
    ∃ w : W1p mu V' 1, W1p.value w =ᵐ[mu.restrict V'] u ∧
      ∀ᵐ y ∂mu.restrict V', innerSL ℝ (W1p.gradient w y) = Du y := by
  set g : E → E := fun y => (InnerProductSpace.toDual ℝ E).symm (Du y)
  have hg : ∀ y, innerSL ℝ (g y) = Du y := fun y => by
    ext v
    simp [g, InnerProductSpace.toDual_symm_apply]
  have hu1 : MemLp u 1 (mu.restrict V') := memLp_one_iff_integrable.2
    ((hu.locallyIntegrableOn.integrableOn_compact_subset hV'V hV'c).mono_set subset_closure)
  have hDu1 : MemLp Du 1 (mu.restrict V') := memLp_one_iff_integrable.2
    ((hu.locallyIntegrableOn_deriv.integrableOn_compact_subset hV'V hV'c).mono_set subset_closure)
  have hg1 : MemLp g 1 (mu.restrict V') :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      hDu1
  have hw : HasWeakFDerivOn mu V' (hu1.toLp u) (fun y => innerSL ℝ (hg1.toLp g y)) := by
    refine ((hu.mono (subset_closure.trans hV'V)).congr_ae hu1.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg1.coeFn_toLp] with y hy
    rw [hy, hg]
  refine ⟨W1p.mk (hu1.toLp u) (hg1.toLp g) hw, ?_, ?_⟩
  · rw [W1p.value_mk]
    exact hu1.coeFn_toLp
  · filter_upwards [hg1.coeFn_toLp] with y hy
    rw [W1p.gradient_mk, hy, hg]

/-- The scalar chain rule on a ball whose closure lies in `U` and on which `Φ` is injective, from
the first-order change of variables `TauCeti.W1p.compL` at exponent one. -/
private theorem hasWeakFDerivOn_comp_ball {u : E → ℝ} {Du : E → E →L[ℝ] ℝ}
    (hu : HasWeakFDerivOn mu V u Du) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : MapsTo Φ U V) {x : E} {r : ℝ}
    (hr : Metric.closedBall x r ⊆ U) (hinj : InjOn Φ (Metric.ball x r)) :
    HasWeakFDerivOn mu ⟨Metric.ball x r, Metric.isOpen_ball⟩ (fun y => u (Φ y))
      (fun y => (Du (Φ y)).comp (fderiv ℝ Φ y)) := by
  set B : Opens E := ⟨Metric.ball x r, Metric.isOpen_ball⟩
  have hK : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
  have hBU : (B : Set E) ⊆ U := Metric.ball_subset_closedBall.trans hr
  obtain ⟨c, L, hc, hcK, hLK⟩ :=
    exists_det_bounds_of_isCompact U.isOpen hΦ hK hr fun y hy => hdet y (hr hy)
  -- An open neighbourhood `V'` of `Φ (closedBall x r)` with compact closure in `V`.
  have hΦK : IsCompact (Φ '' Metric.closedBall x r) :=
    hK.image_of_continuousOn (hΦ.continuousOn.mono hr)
  obtain ⟨W, hWo, hKW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hΦK V.isOpen
    ((image_mono hr).trans hmaps.image_subset)
  set V' : Opens E := ⟨W, hWo⟩
  have hmaps' : MapsTo Φ B V' := fun y hy => hKW ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
  have hΦB : DifferentiableOn ℝ Φ B := (hΦ.differentiableOn one_ne_zero).mono hBU
  have hcB : ∀ y ∈ (B : Set E), c ≤ |(fderiv ℝ Φ y).det| := fun y hy =>
    hcK y (Metric.ball_subset_closedBall hy)
  have hLB : ∀ y ∈ (B : Set E), ‖fderiv ℝ Φ y‖ ≤ L := fun y hy =>
    hLK y (Metric.ball_subset_closedBall hy)
  obtain ⟨w, hwu, hwg⟩ := exists_w1p_one_ae_eq (V' := V') hu hWV hWc
  have hcomp := W1p.hasWeakFDerivOn
    (W1p.compL Φ ENNReal.one_ne_top hΦB hinj hmaps' hLB hc hcB w)
  -- Almost-everywhere statements on `V'` pull back to `B` along `Φ`.
  have hpull : ∀ {P : E → Prop}, (∀ᵐ z ∂mu.restrict V', P z) → ∀ᵐ y ∂mu.restrict B, P (Φ y) :=
    fun h => ae_comp_of_map_absolutelyContinuous
      (hΦB.continuousOn.aemeasurable B.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn mu B.isOpen hΦB hinj hmaps' hc hcB)) h
  refine (hcomp.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [W1p.value_compL_ae Φ ENNReal.one_ne_top hΦB hinj hmaps' hLB hc hcB w,
      hpull hwu] with y h1 h2
    rw [h1, h2]
  · filter_upwards [W1p.gradient_compL_ae Φ ENNReal.one_ne_top hΦB hinj hmaps' hLB hc hcB w,
      hpull hwg] with y h1 h2
    rw [h1, ← h2]
    ext v
    simp [ContinuousLinearMap.adjoint_inner_left]

/-- The chain rule for weak derivatives under a `C¹` change of variables on an inner product
space; `TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo` transfers it to every finite-dimensional
normed source. -/
private theorem hasWeakFDerivOn_comp_contDiffOn_diffeo_of_inner {u : E → F} {Du : E → E →L[ℝ] F}
    (hu : HasWeakFDerivOn mu V u Du) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : MapsTo Φ U V) :
    HasWeakFDerivOn mu U (fun x => u (Φ x)) (fun x => (Du (Φ x)).comp (fderiv ℝ Φ x)) := by
  have := hu.completeSpace
  have hDloc := hu.locallyIntegrableOn_deriv.comp_fderiv_contDiffOn_diffeo U.isOpen hΦ hdet hmaps
  refine hasWeakFDerivOn_of_forall_strongDual
    (hu.locallyIntegrableOn.comp_contDiffOn_diffeo U.isOpen hΦ hdet hmaps)
    (fun v => by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hDloc) fun ℓ => ?_
  refine hasWeakFDerivOn_iff_locally.2 fun x hx => ?_
  -- Near `x` the map `Φ` is injective, by the inverse function theorem.
  obtain ⟨W, hW, hinj⟩ := (hΦ.contDiffAt (U.isOpen.mem_nhds hx)).exists_mem_nhds_injOn
    one_ne_zero ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hdet x hx)⟩
  obtain ⟨r, hr, hrUW⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (U.isOpen.mem_nhds hx) hW)
  refine ⟨⟨Metric.ball x r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, ?_⟩
  simpa only [ContinuousLinearMap.comp_assoc] using
    hasWeakFDerivOn_comp_ball (hu.clm_comp ℓ) hΦ hdet hmaps (hrUW.trans inter_subset_left)
      (hinj.mono (Metric.ball_subset_closedBall.trans (hrUW.trans inter_subset_right)))

end ChainRule

/-! ### The chain rule on a finite-dimensional normed source -/

/-- **The chain rule for weak derivatives under a `C¹` change of variables.** Let `Φ` be `C¹` on
an open subset `U` of a finite-dimensional real normed space, with invertible derivative there,
mapping `U` into an open set `V`. If `Du` is a weak derivative of `u` on `V`, then
`x ↦ Du(Φ x) ∘ DΦ(x)` is a weak derivative of `u ∘ Φ` on `U`, for every additive Haar measure.
The map `Φ` need not be injective, its derivative need not be bounded on `U`, nor its Jacobian
bounded below, the source carries no inner product, and the codomain may be any complete real
normed space. -/
theorem HasWeakFDerivOn.comp_contDiffOn_diffeo {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Opens E} {Φ : E → E} {u : E → F} {Du : E → E →L[ℝ] F}
    (hu : HasWeakFDerivOn μ V u Du) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : MapsTo Φ U V) :
    HasWeakFDerivOn μ U (fun x => u (Φ x)) (fun x => (Du (Φ x)).comp (fderiv ℝ Φ x)) := by
  -- Transport `Φ` to a Euclidean space of the same dimension, which has an inner product.
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let U₀ : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ⟨e.symm ⁻¹' U, U.isOpen.preimage e.symm.continuous⟩
  let V₀ : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ⟨e.symm ⁻¹' V, V.isOpen.preimage e.symm.continuous⟩
  have hfd : ∀ y, fderiv ℝ (fun y => e (Φ (e.symm y))) y =
      (e : E →L[ℝ] _).comp ((fderiv ℝ Φ (e.symm y)).comp (e.symm : _ →L[ℝ] E)) := fun y => by
    rw [show (fun y => e (Φ (e.symm y))) = e ∘ (Φ ∘ e.symm) from rfl, e.comp_fderiv,
      e.symm.comp_right_fderiv]
  have hv := hu.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := volume) (U := V₀) e.symm
    fun y hy => hy
  have h₀ := hasWeakFDerivOn_comp_contDiffOn_diffeo_of_inner (U := U₀) hv
    (Φ := fun y => e (Φ (e.symm y)))
    (e.contDiff.comp_contDiffOn (hΦ.comp e.symm.contDiff.contDiffOn fun y hy => hy))
    (fun y hy => by
      rw [hfd, ContinuousLinearMap.det]
      exact (LinearMap.det_conj (fderiv ℝ Φ (e.symm y) : E →ₗ[ℝ] E) e.toLinearEquiv).trans_ne
        (hdet _ hy))
    fun y hy => by simpa [V₀] using hmaps hy
  have h₁ := h₀.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := μ) e
    fun x hx => by simpa [U₀] using hx
  convert h₁ using 1
  · ext x
    simp
  · ext x v
    simp [hfd]

/-- **Affine changes of variables.** For `A : E ≃L[ℝ] E` and `b : E` with `x ↦ A x + b` mapping `U`
into `V`, a weak derivative `Du` of `u` on `V` gives the weak derivative `x ↦ Du (A x + b) ∘ A` of
`x ↦ u (A x + b)` on `U`. -/
theorem HasWeakFDerivOn.comp_continuousLinearEquiv_add {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}
    (hu : HasWeakFDerivOn μ V u Du) (A : E ≃L[ℝ] E) (b : E)
    (hmaps : MapsTo (fun x => A x + b) U V) :
    HasWeakFDerivOn μ U (fun x => u (A x + b)) (fun x => (Du (A x + b)).comp (A : E →L[ℝ] E)) := by
  simpa only [fderiv_add_const, A.fderiv] using hu.comp_contDiffOn_diffeo (Φ := fun x => A x + b)
    (A.contDiff.add contDiff_const).contDiffOn
    (fun x _ => by rw [fderiv_add_const, A.fderiv]; exact A.toLinearEquiv.isUnit_det'.ne_zero)
    hmaps

end TauCeti
