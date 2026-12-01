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

Let `ι : D →L[ℝ] H` embed a Banach space `D` into a Banach space `H`, as the Sobolev space `H¹` of
the circle embeds into `L²` for Floer cylinders, and let `A(s) : D →L[ℝ] H`. The extended
trajectory operator of `TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.FreeEndpoint`,

`D_extended (ξ, v) = D_{A - w' ι} ξ + ∑ i, exp w • D_A (χ i • v i)`,

on `(Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)) × ∏ i, K i`, adjoins free endpoint variables `v i ∈ K i ⊆ D` to the
weighted trajectory operator, extended into the line by cutoffs `χ i`. This file shows that it does
not depend on the cutoffs, up to an explicit bounded isomorphism of its domain which fixes the
weighted paths and the free variables; this is what makes the identification of its determinant
line with `det D_{A - w' ι} ⊗ det (∏ i, K i)` independent of the cutoffs. It is the common-domain
counterpart of
`TauCeti.Analysis.ODE.TrajectoryOperator.CutoffChange`, which treats `D = H` and `ι = id`.

Let `χ' i` be other cutoffs with `χ i - χ' i` compactly supported, and let `w` be a `C¹` weight. The
change-of-cutoff path `g = exp w • ∑ i, (χ i - χ' i) • v i` (`TauCeti.cutoffChangePath`) is a `C¹`
path in `D` with compact support, so it lies in `Lᵖ(ℝ, D)` and `ι ∘ g` has the weak derivative
`(ι ∘ g)'`. This makes it an element of the domain of the trajectory operator, depending linearly
on `v` (`TauCeti.WeakDerivStep.domainCutoffChangeL`), whose image under the weighted trajectory
operator is the difference of the end tails of `v` for the two families of cutoffs
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_domainCutoffChangeL`). So the shear

`(ξ, v) ↦ (ξ + g, v)` (`ContinuousLinearMap.shearEquiv` of
`TauCeti.WeakDerivStep.domainCutoffChangeL`)

carries the extended operator for the cutoffs `χ'` to the one for `χ`
(`TauCeti.WeakDerivStep.coprod_endTailL_comp_shearEquiv_domainCutoffChangeL`). The two extended
operators therefore have isomorphic kernels and the same index, and one is Fredholm exactly when
the other is. As in the finite-dimensional case, the shears are coherent: by
`TauCeti.WeakDerivStep.domainCutoffChangeL_self`,
`TauCeti.WeakDerivStep.domainCutoffChangeL_add_domainCutoffChangeL` and
`TauCeti.WeakDerivStep.neg_domainCutoffChangeL` with `ContinuousLinearMap.shearEquiv_zero`,
`ContinuousLinearMap.shearEquiv_trans_shearEquiv` and `ContinuousLinearMap.shearEquiv_symm`, the
shear from a family of cutoffs to itself is the identity, shears compose, and the inverse of a shear
is the shear back.

Like every shear, it fixes the weighted paths `(ξ, 0)` and does not change the free variables
(`ContinuousLinearMap.shearEquiv_comp_inl`, `ContinuousLinearMap.snd_comp_shearEquiv`). These are
the hypotheses of
`ContinuousLinearMap.detLineCoprodCongr_trans_detLineCoprodTensorEquiv` and
`ContinuousLinearMap.detLineCoprodCongr_trans_detLineCoprodPiTensorEquiv`: the isomorphism
`det D_extended(χ) ≃ det D_extended(χ')` of determinant lines induced by the shear
(`ContinuousLinearMap.detLineCoprodCongr`) carries the identification
`det D_extended(χ) ≃ det D_{A - w' ι} ⊗ det (∏ i, K i)` of the five-term exact sequence of the
extension, and its ordered version `det D_extended(χ) ≃ det D_{A - w' ι} ⊗ ⨂ i, det (K i)` for any
enumeration of the ends, to the identifications for the cutoffs `χ'`. An orientation of the
weighted operator and of the spaces of free variables thus orients the extended operator,
independently of the cutoffs.

## Main declarations

* `TauCeti.WeakDerivStep.domainCutoffChangeL`: the change-of-cutoff path as a continuous linear
  map from the free variables to `Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)`.
* `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_domainCutoffChangeL`: its image under the
  weighted trajectory operator is the difference of the end tails.
* `TauCeti.WeakDerivStep.domainCutoffChangeL_self`,
  `TauCeti.WeakDerivStep.domainCutoffChangeL_add_domainCutoffChangeL` and
  `TauCeti.WeakDerivStep.neg_domainCutoffChangeL`: the changes of cutoffs are coherent.
* `TauCeti.WeakDerivStep.coprod_endTailL_comp_shearEquiv_domainCutoffChangeL`: the shear
  `(ξ, v) ↦ (ξ + g, v)` along the change of cutoffs intertwines the extended operators of the two
  families of cutoffs.
* `index_familyDomainTrajectoryOperator_coprod_endTailL_eq_of_hasCompactSupport_sub` and
  `isFredholm_familyDomainTrajectoryOperator_coprod_endTailL_iff_of_hasCompactSupport_sub`, in the
  namespace `TauCeti.WeakDerivStep`: the index and Fredholmness do not depend on the cutoffs.

## References

* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447 (weighted spaces with asymptotic
  kernel elements adjoined).
* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (Fredholm theory for Morse–Bott asymptotics, with free asymptotic variables).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix A.2 (determinant lines of exact sequences).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped ENNReal

namespace TauCeti

namespace WeakDerivStep

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {ι : D →L[ℝ] H} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {κ : Type*} [Fintype κ] {K : κ → Submodule ℝ D} [∀ i, FiniteDimensional ℝ (K i)]
  {w : ℝ → ℝ} {A : ℝ → D →L[ℝ] H} {χ χ' χ'' : κ → ℝ → ℝ}

local notation "μ⊤" => volume.restrict ((⊤ : Opens ℝ) : Set ℝ)

section CutoffChangeL

variable (hw : ContDiff ℝ 1 w) (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hχ' : ∀ i, ContDiff ℝ 1 (χ' i))
  (hsupp : ∀ i, HasCompactSupport (χ i - χ' i))

include hw hχ hχ' hsupp

omit [CompleteSpace H] [Fact (1 ≤ p)] [∀ i, FiniteDimensional ℝ (K i)] in
/-- The change-of-cutoff path lies in `Lᵖ(ℝ, D)`. -/
private theorem memLp_cutoffChangePath (v : Π i, K i) :
    MemLp (cutoffChangePath w χ χ' v) p μ⊤ :=
  ((contDiff_cutoffChangePath hw hχ hχ' v).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_cutoffChangePath hsupp v)).restrict _

omit [CompleteSpace H] [Fact (1 ≤ p)] [∀ i, FiniteDimensional ℝ (K i)] in
/-- The derivative of the image of the change-of-cutoff path in `H` lies in `Lᵖ(ℝ, H)`. -/
private theorem memLp_deriv_cutoffChangePath (v : Π i, K i) :
    MemLp (deriv fun s ↦ ι (cutoffChangePath w χ χ' v s)) p μ⊤ :=
  (((ι.contDiff.comp (contDiff_cutoffChangePath hw hχ hχ' v)).continuous_deriv le_rfl)
    |>.memLp_of_hasCompactSupport
      ((hasCompactSupport_cutoffChangePath hsupp v).comp_left (map_zero ι)).deriv).restrict _

omit [∀ i, FiniteDimensional ℝ (K i)] in
/-- The image in `H` of the class of the change-of-cutoff path has the weak derivative
`(ι ∘ g)'`. -/
private theorem hasWeakLineDerivOn_cutoffChangePath (v : Π i, K i) :
    HasWeakLineDerivOn volume ⊤
      (ι.compLpL p μ⊤ (memLp_cutoffChangePath (p := p) hw hχ hχ' hsupp v).toLp)
      (memLp_deriv_cutoffChangePath (p := p) (ι := ι) hw hχ hχ' hsupp v).toLp 1 := by
  have h := ((ι.contDiff.comp (contDiff_cutoffChangePath hw hχ hχ' v)).contDiffOn
    (s := ((⊤ : Opens ℝ) : Set ℝ))).hasWeakFDerivOn_fderiv (μ := volume) |>.hasWeakLineDerivOn 1
  refine (h.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ι.coeFn_compLpL (memLp_cutoffChangePath (p := p) hw hχ hχ' hsupp v).toLp,
      (memLp_cutoffChangePath (p := p) hw hχ hχ' hsupp v).coeFn_toLp] with s h₁ h₂
    rw [h₁, h₂, Function.comp_apply]
  · filter_upwards [(memLp_deriv_cutoffChangePath (p := p) (ι := ι) hw hχ hχ' hsupp v).coeFn_toLp]
      with s hs
    rw [hs, fderiv_apply_one_eq_deriv, Function.comp_def]

variable (ι) in
/-- The **change of cutoffs** on the free endpoint variables over a common domain: the continuous
linear map sending `v` to the change-of-cutoff path `exp w • ∑ i, (χ i - χ' i) • v i`, as an
element of `Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)` (`TauCeti.WeakDerivStep.prev_domainCutoffChangeL_ae_eq`). -/
def domainCutoffChangeL : (Π i, K i) →L[ℝ] WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤) :=
  LinearMap.toContinuousLinearMap
    { toFun v := mkLine (ι.compLpL p μ⊤) (memLp_cutoffChangePath (p := p) hw hχ hχ' hsupp v).toLp _
        (hasWeakLineDerivOn_cutoffChangePath hw hχ hχ' hsupp v)
      map_add' v v' := by
        ext1
        rw [prev_add, prev_mkLine, prev_mkLine, prev_mkLine, ← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun s ↦ by rw [cutoffChangePath_add])
      map_smul' c v := by
        ext1
        rw [RingHom.id_apply, prev_smul, prev_mkLine, prev_mkLine, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun s ↦ by rw [cutoffChangePath_smul]) }

private theorem prev_domainCutoffChangeL (v : Π i, K i) :
    prev (ι.compLpL p μ⊤) (domainCutoffChangeL ι hw hχ hχ' hsupp v) =
      (memLp_cutoffChangePath (p := p) hw hχ hχ' hsupp v).toLp :=
  prev_mkLine _ _ _ _

/-- The change of cutoffs is represented by the change-of-cutoff path. -/
theorem prev_domainCutoffChangeL_ae_eq (v : Π i, K i) :
    ⇑(prev (ι.compLpL p μ⊤) (domainCutoffChangeL ι hw hχ hχ' hsupp v)) =ᵐ[μ⊤]
      cutoffChangePath w χ χ' v := by
  rw [prev_domainCutoffChangeL]
  exact (memLp_cutoffChangePath (p := p) hw hχ hχ' hsupp v).coeFn_toLp

/-- An element of `Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)` is the change of cutoffs of `v` as soon as it is
represented by the change-of-cutoff path. -/
theorem domainCutoffChangeL_eq_of_prev_ae_eq {v : Π i, K i}
    {u : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤)}
    (hu : ⇑(prev (ι.compLpL p μ⊤) u) =ᵐ[μ⊤] cutoffChangePath w χ χ' v) :
    domainCutoffChangeL ι hw hχ hχ' hsupp v = u := by
  ext1
  exact Lp.ext ((prev_domainCutoffChangeL_ae_eq hw hχ hχ' hsupp v).trans hu.symm)

/-- **The weighted trajectory operator of the change of cutoffs.** For `AL` the class of
`A - deriv w • ι`, the change of cutoffs of `v` is sent to the difference of the end tails of `v`
for the cutoffs `χ` and `χ'`. -/
theorem familyDomainTrajectoryOperator_domainCutoffChangeL {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
    (hmem' : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ' i) ι A v) p) (v : Π i, K i) :
    familyDomainTrajectoryOperator ι AL (domainCutoffChangeL ι hw hχ hχ' hsupp v) =
      endTailL w χ ι A hmem v - endTailL w χ' ι A hmem' v := by
  rw [familyDomainTrajectoryOperator_eq_iff_hasWeakLineDerivOn, prev_domainCutoffChangeL]
  refine (hasWeakLineDerivOn_cutoffChangePath hw hχ hχ' hsupp v).congr_ae_deriv ?_
  -- The classical derivative of `ι ∘ g` is the difference of the end tails minus `(A - w' ι) g`.
  have hderiv (s : ℝ) := (hasDerivAt_cutoffChangePath (j := ι) (A := A)
    ((hw.differentiable one_ne_zero s).hasDerivAt) (fun i ↦ (hχ i).differentiable one_ne_zero s)
    (fun i ↦ (hχ' i).differentiable one_ne_zero s) v).deriv
  filter_upwards [(memLp_deriv_cutoffChangePath (p := p) (ι := ι) hw hχ hχ' hsupp v).coeFn_toLp,
    (memLp_cutoffChangePath (p := p) hw hχ hχ' hsupp v).coeFn_toLp,
    Lp.coeFn_sub (endTailL w χ ι A hmem v) (endTailL w χ' ι A hmem' v),
    endTailL_apply_ae hmem v, endTailL_apply_ae hmem' v, hAL] with s hd hg hsub h₁ h₂ hA
  rw [hd, hderiv, hsub, Pi.sub_apply, h₁, h₂, hA, hg]

end CutoffChangeL

variable {hw : ContDiff ℝ 1 w} {hχ : ∀ i, ContDiff ℝ 1 (χ i)} {hχ' : ∀ i, ContDiff ℝ 1 (χ' i)}
  {hχ'' : ∀ i, ContDiff ℝ 1 (χ'' i)} {hsupp : ∀ i, HasCompactSupport (χ i - χ' i)}

/-- The change of cutoffs from a family of cutoffs to itself vanishes. -/
@[simp]
theorem domainCutoffChangeL_self {hsupp : ∀ i, HasCompactSupport (χ i - χ i)} :
    domainCutoffChangeL (p := p) (K := K) ι hw hχ hχ hsupp = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ domainCutoffChangeL_eq_of_prev_ae_eq _ _ _ _ ?_
  rw [zero_apply, prev_zero, cutoffChangePath_self]
  exact Lp.coeFn_zero ..

/-- Changes of cutoffs add up. -/
theorem domainCutoffChangeL_add_domainCutoffChangeL
    {hsupp' : ∀ i, HasCompactSupport (χ' i - χ'' i)}
    {hsupp'' : ∀ i, HasCompactSupport (χ i - χ'' i)} :
    domainCutoffChangeL (p := p) (K := K) ι hw hχ hχ' hsupp +
        domainCutoffChangeL ι hw hχ' hχ'' hsupp' =
      domainCutoffChangeL ι hw hχ hχ'' hsupp'' := by
  refine ContinuousLinearMap.ext fun v ↦
    (domainCutoffChangeL_eq_of_prev_ae_eq _ _ _ _ ?_).symm
  rw [add_apply, prev_add, ← cutoffChangePath_add_cutoffChangePath]
  exact (Lp.coeFn_add _ _).trans ((prev_domainCutoffChangeL_ae_eq _ _ _ _ v).add
    (prev_domainCutoffChangeL_ae_eq _ _ _ _ v))

/-- The negative of a change of cutoffs is the change of cutoffs back. -/
theorem neg_domainCutoffChangeL {hsupp' : ∀ i, HasCompactSupport (χ' i - χ i)} :
    -domainCutoffChangeL (p := p) (K := K) ι hw hχ hχ' hsupp =
      domainCutoffChangeL ι hw hχ' hχ hsupp' := by
  refine ContinuousLinearMap.ext fun v ↦
    (domainCutoffChangeL_eq_of_prev_ae_eq _ _ _ _ ?_).symm
  rw [neg_apply, ← prevL_apply, map_neg, prevL_apply, cutoffChangePath_symm]
  exact (Lp.coeFn_neg _).trans (prev_domainCutoffChangeL_ae_eq _ _ _ _ v).neg

/-- **The extended operator over a common domain does not depend on the cutoffs.** Let `AL` be the
class of `A - deriv w • ι`, and `χ`, `χ'` two families of `C¹` cutoffs with `χ i - χ' i` compactly
supported. The extended operator for the cutoffs `χ'`, composed with the shear
`(ξ, v) ↦ (ξ + g, v)` of `(Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)) × ∏ i, K i` along the change of cutoffs
(`ContinuousLinearMap.shearEquiv`), is the extended operator for the cutoffs `χ`. -/
theorem coprod_endTailL_comp_shearEquiv_domainCutoffChangeL {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
    (hmem' : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ' i) ι A v) p) :
    ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ' ι A hmem')).comp
        (domainCutoffChangeL ι hw hχ hχ' hsupp).shearEquiv.toContinuousLinearMap =
      (familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem) := by
  rw [ContinuousLinearMap.coprod_comp_shearEquiv]
  congr 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [add_apply, ContinuousLinearMap.comp_apply,
    familyDomainTrajectoryOperator_domainCutoffChangeL hw hχ hχ' hsupp hAL hmem hmem',
    add_sub_cancel]

section Consequences

variable {AL : Lp (D →L[ℝ] H) ∞ μ⊤} (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
  (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
  (hmem' : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ' i) ι A v) p)

include hAL

/-- **The kernels of the extended operators over a common domain correspond under the change of
cutoffs**: the shear `(ξ, v) ↦ (ξ + g, v)` maps the kernel for the cutoffs `χ` onto the kernel for
the cutoffs `χ'`. -/
theorem map_ker_coprod_endTailL_shearEquiv_domainCutoffChangeL :
    ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).ker.map
        (domainCutoffChangeL ι hw hχ hχ' hsupp).shearEquiv.toLinearEquiv.toLinearMap =
      ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ' ι A hmem')).ker := by
  rw [← coprod_endTailL_comp_shearEquiv_domainCutoffChangeL hAL hmem hmem',
    ContinuousLinearMap.toLinearMap_comp, LinearMap.ker_comp]
  exact Submodule.map_comap_eq_of_surjective
    (domainCutoffChangeL (p := p) (K := K) ι hw hχ hχ' hsupp).shearEquiv.surjective _

/-- **The index of the extended operator over a common domain does not depend on the cutoffs**, as
long as they differ on a compact set. -/
theorem index_familyDomainTrajectoryOperator_coprod_endTailL_eq_of_hasCompactSupport_sub
    (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hχ' : ∀ i, ContDiff ℝ 1 (χ' i))
    (hsupp : ∀ i, HasCompactSupport (χ i - χ' i)) :
    ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).index =
      ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ' ι A hmem')).index := by
  rw [← coprod_endTailL_comp_shearEquiv_domainCutoffChangeL (hw := hw) (hχ := hχ) (hχ' := hχ')
    (hsupp := hsupp) hAL hmem hmem', ContinuousLinearMap.index_comp_equiv]

/-- **Fredholmness of the extended operator over a common domain does not depend on the cutoffs**,
as long as they differ on a compact set. -/
theorem isFredholm_familyDomainTrajectoryOperator_coprod_endTailL_iff_of_hasCompactSupport_sub
    (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hχ' : ∀ i, ContDiff ℝ 1 (χ' i))
    (hsupp : ∀ i, HasCompactSupport (χ i - χ' i)) :
    ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem)).IsFredholm ↔
      ((familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ' ι A hmem')).IsFredholm := by
  rw [← coprod_endTailL_comp_shearEquiv_domainCutoffChangeL (hw := hw) (hχ := hχ) (hχ' := hχ')
    (hsupp := hsupp) hAL hmem hmem', ContinuousLinearMap.isFredholm_comp_equiv]

end Consequences

end WeakDerivStep

end TauCeti
