/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.FreeEndpoint
public import TauCeti.Analysis.ODE.TrajectoryOperator.CutoffChange

/-!
# Changing the cutoffs of free endpoint variables over a common domain

Let `ι : D →L[ℝ] H` embed a Banach space `D` into a Banach space `H`, and let `A(s) : D →L[ℝ] H`.
Over the common domain `Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)` of
`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.FreeEndpoint`, the extended operator

`D_extended (ξ, v) = D_{A - w' ι} ξ + ∑ i, exp w • D_A (χ i • v i)`,

`(familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)`, adjoins free endpoint
variables `v i ∈ K i ⊆ D`, extended into the line by cutoffs `χ i`. This file shows that it does
not depend on the cutoffs, up to an explicit bounded isomorphism of its domain: only the behaviour
of the cutoffs near the ends matters. This is the counterpart, for an operator `A` unbounded on
`H` such as the asymptotic operator `-J ∂ₜ - S` of a Floer cylinder at a degenerate end, of
`TauCeti.Analysis.ODE.TrajectoryOperator.CutoffChange`, which treats `D = H` and `ι = id`.

Let `χ' i` be other `C¹` cutoffs with `χ i - χ' i` compactly supported, and `w` a `C¹` weight.
The **change-of-cutoff path** `g = exp w • ∑ i, (χ i - χ' i) • v i` (`TauCeti.cutoffChangePath`)
is a compactly supported `C¹` path in `D`, so it lies in `Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)`, linearly in
`v` (`TauCeti.WeakDerivStep.domainCutoffChangeL`). Its image under the weighted trajectory
operator is the difference of the end tails of `v` for the two families of cutoffs
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_domainCutoffChangeL`), so the shear
`(ξ, v) ↦ (ξ + g, v)` (`TauCeti.WeakDerivStep.domainCutoffChangeEquiv`) carries the extended
operator for the cutoffs `χ'` to the one for `χ`
(`TauCeti.WeakDerivStep.coprod_endTailL_comp_domainCutoffChangeEquiv`). Consequently the two
extended operators have the same range, isomorphic kernels and the same index, and one is Fredholm
exactly when the other is.

## Main declarations

* `TauCeti.WeakDerivStep.domainCutoffChangeL`: the change-of-cutoff path as a continuous linear
  map from the free variables to `Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)`, characterized by
  `TauCeti.WeakDerivStep.prev_domainCutoffChangeL_ae_eq`.
* `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_domainCutoffChangeL`: its image under the
  weighted trajectory operator is the difference of the end tails.
* `TauCeti.WeakDerivStep.domainCutoffChangeEquiv`: the shear `(ξ, v) ↦ (ξ + g, v)`, with
  `domainCutoffChangeEquiv_self`, `domainCutoffChangeEquiv_trans` and
  `domainCutoffChangeEquiv_symm`.
* `TauCeti.WeakDerivStep.coprod_endTailL_comp_domainCutoffChangeEquiv`: the shear intertwines the
  extended operators of the two families of cutoffs.
* In the namespace `TauCeti.WeakDerivStep`,
  `range_familyDomainTrajectoryOperator_coprod_endTailL_eq_of_hasCompactSupport_sub`,
  `map_ker_coprod_endTailL_domainCutoffChangeEquiv`,
  `index_familyDomainTrajectoryOperator_coprod_endTailL_eq_of_hasCompactSupport_sub` and
  `isFredholm_familyDomainTrajectoryOperator_coprod_endTailL_iff_of_hasCompactSupport_sub`: the
  range, the kernel, the index and Fredholmness do not depend on the cutoffs.

## References

* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447 (weighted spaces with asymptotic
  kernel elements adjoined).
* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (Fredholm theory for Morse–Bott asymptotics, with free asymptotic variables).
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace Set
open scoped ENNReal Topology

namespace TauCeti.WeakDerivStep

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {w : ℝ → ℝ} {ι : D →L[ℝ] H} {A : ℝ → D →L[ℝ] H}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : Type*} [Fintype κ] {χ χ' χ'' : κ → ℝ → ℝ}
  {K : κ → Submodule ℝ D} [∀ i, FiniteDimensional ℝ (K i)]

local notation "μ⊤" => volume.restrict ((⊤ : Opens ℝ) : Set ℝ)

section Path

omit [CompleteSpace H] [Fact (1 ≤ p)] [∀ i, FiniteDimensional ℝ (K i)]

variable (p) in
/-- The change-of-cutoff path lies in `Lᵖ(ℝ, D)`. -/
private theorem memLp_cutoffChangePath (hw : ContDiff ℝ 1 w) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hχ' : ∀ i, ContDiff ℝ 1 (χ' i)) (hsupp : ∀ i, HasCompactSupport (χ i - χ' i))
    (v : Π i, K i) : MemLp (cutoffChangePath w χ χ' v) p μ⊤ :=
  ((contDiff_cutoffChangePath hw hχ hχ' v).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_cutoffChangePath hsupp v)).restrict _

variable (ι p) in
/-- The embedded derivative of the change-of-cutoff path lies in `Lᵖ(ℝ, H)`. -/
private theorem memLp_deriv_cutoffChangePath (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hχ' : ∀ i, ContDiff ℝ 1 (χ' i))
    (hsupp : ∀ i, HasCompactSupport (χ i - χ' i)) (v : Π i, K i) :
    MemLp (fun s ↦ ι (deriv (cutoffChangePath w χ χ' v) s)) p μ⊤ :=
  ((ι.continuous.comp ((contDiff_cutoffChangePath hw hχ hχ' v).continuous_deriv le_rfl)
    ).memLp_of_hasCompactSupport
      ((hasCompactSupport_cutoffChangePath hsupp v).deriv.comp_left (map_zero ι))).restrict _

end Path

omit [∀ i, FiniteDimensional ℝ (K i)] in
/-- The embedded change-of-cutoff path has, as weak derivative, the embedding of its classical
derivative. -/
private theorem hasWeakLineDerivOn_compLpL_cutoffChangePath (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hχ' : ∀ i, ContDiff ℝ 1 (χ' i))
    (hsupp : ∀ i, HasCompactSupport (χ i - χ' i)) (v : Π i, K i) :
    HasWeakLineDerivOn volume ⊤
      (ι.compLpL p μ⊤ ((memLp_cutoffChangePath p hw hχ hχ' hsupp v).toLp _))
      ((memLp_deriv_cutoffChangePath ι p hw hχ hχ' hsupp v).toLp _) 1 := by
  have hg := contDiff_cutoffChangePath hw hχ hχ' v
  have h : HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (cutoffChangePath w χ χ' v s))
      (fun s ↦ ι (deriv (cutoffChangePath w χ χ' v) s)) 1 :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((ι.continuous.comp hg.continuous).locallyIntegrable.locallyIntegrableOn _)
      ((ι.continuous.comp (hg.continuous_deriv le_rfl)).locallyIntegrable.locallyIntegrableOn _)
      fun s _ ↦ by
        simpa [Function.comp_def] using (ι.hasFDerivAt.comp_hasDerivAt s
          ((hg.differentiable one_ne_zero s).hasDerivAt)).hasFDerivAt.hasLineDerivAt 1
  refine (h.congr_ae ?_).congr_ae_deriv (memLp_deriv_cutoffChangePath ι p hw hχ hχ' hsupp v
    ).coeFn_toLp.symm
  filter_upwards [ι.coeFn_compLpL ((memLp_cutoffChangePath p hw hχ hχ' hsupp v).toLp _),
    (memLp_cutoffChangePath p hw hχ hχ' hsupp v).coeFn_toLp] with s hs hs'
  rw [hs, hs']

/-- The change-of-cutoff path of `v` as an element of `Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)`. -/
private def cutoffChangeStep (hw : ContDiff ℝ 1 w) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hχ' : ∀ i, ContDiff ℝ 1 (χ' i)) (hsupp : ∀ i, HasCompactSupport (χ i - χ' i))
    (v : Π i, K i) : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) :=
  mkLine _ _ _ (hasWeakLineDerivOn_compLpL_cutoffChangePath hw hχ hχ' hsupp v)

variable (ι) in
/-- The **change of cutoffs** on the free endpoint variables over a common domain: the continuous
linear map sending `v` to the change-of-cutoff path `exp w • ∑ i, (χ i - χ' i) • v i`, as an
element of `Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)` (`TauCeti.WeakDerivStep.prev_domainCutoffChangeL_ae_eq`). -/
def domainCutoffChangeL (hw : ContDiff ℝ 1 w) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hχ' : ∀ i, ContDiff ℝ 1 (χ' i)) (hsupp : ∀ i, HasCompactSupport (χ i - χ' i)) :
    (Π i, K i) →L[ℝ] WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) :=
  LinearMap.toContinuousLinearMap
    { toFun := cutoffChangeStep hw hχ hχ' hsupp
      map_add' v v' := by
        ext1
        simp only [cutoffChangeStep, prev_add, prev_mkLine, ← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun s ↦ by rw [cutoffChangePath_add])
      map_smul' c v := by
        ext1
        simp only [cutoffChangeStep, RingHom.id_apply, prev_smul, prev_mkLine,
          ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun s ↦ by rw [cutoffChangePath_smul]) }

variable {hw : ContDiff ℝ 1 w} {hχ : ∀ i, ContDiff ℝ 1 (χ i)} {hχ' : ∀ i, ContDiff ℝ 1 (χ' i)}
  {hχ'' : ∀ i, ContDiff ℝ 1 (χ'' i)} {hsupp : ∀ i, HasCompactSupport (χ i - χ' i)}

/-- The `Lᵖ(ℝ, D)` component of the change of cutoffs is the class of the change-of-cutoff
path. -/
private theorem prev_domainCutoffChangeL (v : Π i, K i) :
    prev (ι.compLpL p μ⊤) (domainCutoffChangeL ι hw hχ hχ' hsupp v) =
      (memLp_cutoffChangePath p hw hχ hχ' hsupp v).toLp _ := by
  rw [domainCutoffChangeL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, cutoffChangeStep, prev_mkLine]

/-- The change of cutoffs is represented by the change-of-cutoff path. -/
theorem prev_domainCutoffChangeL_ae_eq (v : Π i, K i) :
    ⇑(prev (ι.compLpL p μ⊤) (domainCutoffChangeL ι hw hχ hχ' hsupp v)) =ᵐ[μ⊤]
      cutoffChangePath w χ χ' v := by
  rw [prev_domainCutoffChangeL]
  exact (memLp_cutoffChangePath p hw hχ hχ' hsupp v).coeFn_toLp

/-- An element of `Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)` is the change of cutoffs of `v` as soon as it is
represented by the change-of-cutoff path. -/
theorem domainCutoffChangeL_eq_of_prev_ae_eq {v : Π i, K i}
    {u : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤)}
    (hu : ⇑(prev (ι.compLpL p μ⊤) u) =ᵐ[μ⊤] cutoffChangePath w χ χ' v) :
    domainCutoffChangeL ι hw hχ hχ' hsupp v = u := by
  ext1
  exact Lp.ext ((prev_domainCutoffChangeL_ae_eq v).trans hu.symm)

/-- The change of cutoffs from a family of cutoffs to itself vanishes. -/
@[simp]
theorem domainCutoffChangeL_self {hsupp : ∀ i, HasCompactSupport (χ i - χ i)} :
    domainCutoffChangeL (p := p) (K := K) ι hw hχ hχ hsupp = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ domainCutoffChangeL_eq_of_prev_ae_eq ?_
  rw [zero_apply, prev_zero, cutoffChangePath_self]
  exact Lp.coeFn_zero ..

/-- Changes of cutoffs add up. -/
theorem domainCutoffChangeL_add_domainCutoffChangeL
    {hsupp' : ∀ i, HasCompactSupport (χ' i - χ'' i)}
    {hsupp'' : ∀ i, HasCompactSupport (χ i - χ'' i)} :
    domainCutoffChangeL (p := p) (K := K) ι hw hχ hχ' hsupp +
        domainCutoffChangeL ι hw hχ' hχ'' hsupp' =
      domainCutoffChangeL ι hw hχ hχ'' hsupp'' := by
  refine ContinuousLinearMap.ext fun v ↦ (domainCutoffChangeL_eq_of_prev_ae_eq ?_).symm
  rw [add_apply, prev_add, ← cutoffChangePath_add_cutoffChangePath]
  exact (Lp.coeFn_add _ _).trans
    ((prev_domainCutoffChangeL_ae_eq v).add (prev_domainCutoffChangeL_ae_eq v))

/-- The negative of a change of cutoffs is the change of cutoffs back. -/
theorem neg_domainCutoffChangeL {hsupp' : ∀ i, HasCompactSupport (χ' i - χ i)} :
    -domainCutoffChangeL (p := p) (K := K) ι hw hχ hχ' hsupp =
      domainCutoffChangeL ι hw hχ' hχ hsupp' := by
  refine ContinuousLinearMap.ext fun v ↦ (domainCutoffChangeL_eq_of_prev_ae_eq ?_).symm
  rw [neg_apply, ← prevL_apply, map_neg, prevL_apply, cutoffChangePath_symm]
  exact (Lp.coeFn_neg _).trans (prev_domainCutoffChangeL_ae_eq v).neg

/-- **The weighted trajectory operator of the change of cutoffs.** For `AL` the class of
`A - deriv w • ι`, the change of cutoffs of `v` is sent to the difference of the end tails of
`v` for the cutoffs `χ` and `χ'`. -/
theorem familyDomainTrajectoryOperator_domainCutoffChangeL {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
    (hmem' : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ' i) ι A v) p) (v : Π i, K i) :
    familyDomainTrajectoryOperator ι AL (domainCutoffChangeL ι hw hχ hχ' hsupp v) =
      endTailL w χ ι A hmem v - endTailL w χ' ι A hmem' v := by
  have hg := contDiff_cutoffChangePath hw hχ hχ' v
  -- The classical derivative of `ι ∘ g` is the difference of the end tails minus `(A - w' ι) g`.
  have hderiv (s : ℝ) : ι (deriv (cutoffChangePath w χ χ' v) s) =
      ∑ i, endTail w (χ i) ι A (v i) s - ∑ i, endTail w (χ' i) ι A (v i) s -
        (A s - deriv w s • ι) (cutoffChangePath w χ χ' v s) :=
    (ι.hasFDerivAt.comp_hasDerivAt s (hg.differentiable one_ne_zero s).hasDerivAt).unique
      (hasDerivAt_map_cutoffChangePath ι (hw.differentiable one_ne_zero s).hasDerivAt
        (fun i ↦ (hχ i).differentiable one_ne_zero s)
        (fun i ↦ (hχ' i).differentiable one_ne_zero s) v)
  rw [familyDomainTrajectoryOperator_eq_iff_hasWeakLineDerivOn, prev_domainCutoffChangeL]
  refine (hasWeakLineDerivOn_compLpL_cutoffChangePath hw hχ hχ' hsupp v).congr_ae_deriv ?_
  filter_upwards [(memLp_deriv_cutoffChangePath ι p hw hχ hχ' hsupp v).coeFn_toLp,
    Lp.coeFn_sub (endTailL w χ ι A hmem v) (endTailL w χ' ι A hmem' v),
    endTailL_apply_ae hmem v, endTailL_apply_ae hmem' v, hAL,
    (memLp_cutoffChangePath p hw hχ hχ' hsupp v).coeFn_toLp] with s hd h₁ h₂ h₃ hA hg'
  rw [hd, hderiv, h₁, Pi.sub_apply, h₂, h₃, hA, hg']

/-- The **change of cutoffs** on the domain `(Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)) × ∏ i, K i` of the extended
trajectory operator: the shear `(ξ, v) ↦ (ξ + g, v)`, with `g` the change-of-cutoff path of `v`. It
carries the extended operator for the cutoffs `χ'` to the one for `χ`
(`TauCeti.WeakDerivStep.coprod_endTailL_comp_domainCutoffChangeEquiv`). -/
def domainCutoffChangeEquiv (ι : D →L[ℝ] H) (hw : ContDiff ℝ 1 w) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hχ' : ∀ i, ContDiff ℝ 1 (χ' i)) (hsupp : ∀ i, HasCompactSupport (χ i - χ' i)) :
    (WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) × Π i, K i) ≃L[ℝ]
      (WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) × Π i, K i) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (.id ℝ _ + (ContinuousLinearMap.inl ℝ _ _).comp
      ((domainCutoffChangeL ι hw hχ hχ' hsupp).comp (ContinuousLinearMap.snd ℝ _ _)))
    (.id ℝ _ - (ContinuousLinearMap.inl ℝ _ _).comp
      ((domainCutoffChangeL ι hw hχ hχ' hsupp).comp (ContinuousLinearMap.snd ℝ _ _)))
    (ContinuousLinearMap.ext fun x ↦ by simp) (ContinuousLinearMap.ext fun x ↦ by simp)

theorem domainCutoffChangeEquiv_apply
    (x : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) × Π i, K i) :
    domainCutoffChangeEquiv ι hw hχ hχ' hsupp x =
      (x.1 + domainCutoffChangeL ι hw hχ hχ' hsupp x.2, x.2) := by
  simp [domainCutoffChangeEquiv, Prod.ext_iff]

theorem domainCutoffChangeEquiv_symm_apply
    (x : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) × Π i, K i) :
    (domainCutoffChangeEquiv ι hw hχ hχ' hsupp).symm x =
      (x.1 - domainCutoffChangeL ι hw hχ hχ' hsupp x.2, x.2) := by
  simp [domainCutoffChangeEquiv, Prod.ext_iff]

/-- The change of cutoffs from a family of cutoffs to itself is the identity. -/
@[simp]
theorem domainCutoffChangeEquiv_self {hsupp : ∀ i, HasCompactSupport (χ i - χ i)} :
    domainCutoffChangeEquiv (p := p) (K := K) ι hw hχ hχ hsupp =
      ContinuousLinearEquiv.refl ℝ _ := by
  refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
  rw [domainCutoffChangeEquiv_apply, domainCutoffChangeL_self]
  simp

/-- Changes of cutoffs compose. -/
theorem domainCutoffChangeEquiv_trans {hsupp' : ∀ i, HasCompactSupport (χ' i - χ'' i)}
    {hsupp'' : ∀ i, HasCompactSupport (χ i - χ'' i)} :
    (domainCutoffChangeEquiv (p := p) (K := K) ι hw hχ hχ' hsupp).trans
        (domainCutoffChangeEquiv ι hw hχ' hχ'' hsupp') =
      domainCutoffChangeEquiv ι hw hχ hχ'' hsupp'' := by
  refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
  simp only [ContinuousLinearEquiv.trans_apply, domainCutoffChangeEquiv_apply]
  rw [add_assoc, ← domainCutoffChangeL_add_domainCutoffChangeL (hχ' := hχ') (hsupp := hsupp)
    (hsupp' := hsupp'), add_apply]

/-- The inverse of a change of cutoffs is the change of cutoffs back. -/
theorem domainCutoffChangeEquiv_symm {hsupp' : ∀ i, HasCompactSupport (χ' i - χ i)} :
    (domainCutoffChangeEquiv (p := p) (K := K) ι hw hχ hχ' hsupp).symm =
      domainCutoffChangeEquiv ι hw hχ' hχ hsupp' := by
  refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
  rw [domainCutoffChangeEquiv_symm_apply, domainCutoffChangeEquiv_apply, sub_eq_add_neg,
    ← neg_domainCutoffChangeL (hsupp := hsupp), neg_apply]

/-- **The extended operator does not depend on the cutoffs.** Let `AL` be the class of
`A - deriv w • ι`, and `χ`, `χ'` two families of `C¹` cutoffs with `χ i - χ' i` compactly
supported. The extended operator for the cutoffs `χ'`, composed with the shear
`(ξ, v) ↦ (ξ + g, v)`, is the extended operator for the cutoffs `χ`. -/
theorem coprod_endTailL_comp_domainCutoffChangeEquiv {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
    (hmem' : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ' i) ι A v) p) :
    ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ' ι A hmem')).comp
        (domainCutoffChangeEquiv ι hw hχ hχ' hsupp).toContinuousLinearMap =
      (familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    domainCutoffChangeEquiv_apply]
  simp only [ContinuousLinearMap.coprod_apply, map_add,
    familyDomainTrajectoryOperator_domainCutoffChangeL hAL hmem hmem']
  abel

section Consequences

variable {AL : Lp (D →L[ℝ] H) ∞ μ⊤} (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
  (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
  (hmem' : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ' i) ι A v) p)

include hAL

/-- **The range of the extended operator does not depend on the cutoffs**, as long as they differ
on a compact set. -/
theorem range_familyDomainTrajectoryOperator_coprod_endTailL_eq_of_hasCompactSupport_sub
    (hw : ContDiff ℝ 1 w) (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hχ' : ∀ i, ContDiff ℝ 1 (χ' i))
    (hsupp : ∀ i, HasCompactSupport (χ i - χ' i)) :
    ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).range =
      ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ' ι A hmem')).range := by
  rw [← coprod_endTailL_comp_domainCutoffChangeEquiv (hw := hw) (hχ := hχ) (hχ' := hχ')
    (hsupp := hsupp) hAL hmem hmem']
  exact LinearEquiv.range_comp (domainCutoffChangeEquiv ι hw hχ hχ' hsupp).toLinearEquiv _

/-- **The kernels of the extended operators correspond under the change of cutoffs**: the shear
`(ξ, v) ↦ (ξ + g, v)` maps the kernel for the cutoffs `χ` onto the kernel for the cutoffs `χ'`. -/
theorem map_ker_coprod_endTailL_domainCutoffChangeEquiv :
    ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).ker.map
        (domainCutoffChangeEquiv ι hw hχ hχ' hsupp).toLinearEquiv.toLinearMap =
      ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ' ι A hmem')).ker := by
  rw [← coprod_endTailL_comp_domainCutoffChangeEquiv (hw := hw) (hχ := hχ) (hχ' := hχ')
    (hsupp := hsupp) hAL hmem hmem', ContinuousLinearMap.toLinearMap_comp, LinearMap.ker_comp]
  exact Submodule.map_comap_eq_of_surjective
    (domainCutoffChangeEquiv ι hw hχ hχ' hsupp).surjective _

/-- **The index of the extended operator does not depend on the cutoffs**, as long as they differ
on a compact set. -/
theorem index_familyDomainTrajectoryOperator_coprod_endTailL_eq_of_hasCompactSupport_sub
    (hw : ContDiff ℝ 1 w) (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hχ' : ∀ i, ContDiff ℝ 1 (χ' i))
    (hsupp : ∀ i, HasCompactSupport (χ i - χ' i)) :
    ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).index =
      ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ' ι A hmem')).index := by
  rw [← coprod_endTailL_comp_domainCutoffChangeEquiv (hw := hw) (hχ := hχ) (hχ' := hχ')
    (hsupp := hsupp) hAL hmem hmem', ContinuousLinearMap.index_comp_equiv]

/-- **Fredholmness of the extended operator does not depend on the cutoffs**, as long as they
differ on a compact set. -/
theorem isFredholm_familyDomainTrajectoryOperator_coprod_endTailL_iff_of_hasCompactSupport_sub
    (hw : ContDiff ℝ 1 w) (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hχ' : ∀ i, ContDiff ℝ 1 (χ' i))
    (hsupp : ∀ i, HasCompactSupport (χ i - χ' i)) :
    ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).IsFredholm ↔
      ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ' ι A hmem')).IsFredholm := by
  rw [← coprod_endTailL_comp_domainCutoffChangeEquiv (hw := hw) (hχ := hχ) (hχ' := hχ')
    (hsupp := hsupp) hAL hmem hmem', ContinuousLinearMap.isFredholm_comp_equiv]

end Consequences

end TauCeti.WeakDerivStep
