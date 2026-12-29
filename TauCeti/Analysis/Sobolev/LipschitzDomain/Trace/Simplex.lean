/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Simplex
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Geometry.Euclidean.Altitude
public import TauCeti.Geometry.Euclidean.Volume.Simplex
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Locality
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq

/-!
# Sobolev traces on simplex facets

The trace on the closed facet of a full-dimensional simplex is a bounded linear
map from the first-order Sobolev space of its interior into the facet's Lᵖ space
for normalized Hausdorff measure. This gives the face values used in averaged
finite element interpolation, without requiring pointwise values of a Sobolev
function on the boundary. For functions that are `C¹` on the closed simplex its boundedness is the
trace inequality `∫_F |f| ≤ C ∫_K (|f| + ‖Df‖)`
(`Affine.Simplex.exists_setIntegral_faceOpposite_norm_le`).

The facet trace commutes with multiplication by smooth functions
(`Affine.Simplex.facetTrace_contDiffSMul_ae`) and is local
(`Affine.Simplex.facetTrace_ae_eq_of_value_ae_eq_inter`). A Sobolev function on an open set has no
jump across facets inside it: its traces from two simplices agree on the common part of their facets
(`Affine.Simplex.facetTrace_restrictL_ae_eq_facetTrace_restrictL`). This is what lets polynomial
approximations on neighbouring cells of a mesh be compared through their common facet.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Theorem 1.5.1.3.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace TauCeti
open scoped ENNReal Distributions ContDiff Gradient

namespace Affine.Simplex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n : ℕ}

variable [MeasurableSpace F] [BorelSpace F]
  {μ : Measure F} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The trace onto a closed facet of a full-dimensional simplex of dimension n + 1,
for 1 ≤ p < ∞, using normalized Hausdorff measure on the facet. -/
def facetTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) :
    W1p μ K.cellOpen p →L[ℝ]
      Lp ℝ p ((μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior) :=
  letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  letI := nontrivial_of_finrank_eq_succ hF
  (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    ((K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i).trans_eq
      (one_smul _ _).symm)).comp
    (W1p.frontierTraceOfIsLipschitzDomain (E := EuclideanSpace ℝ (Fin n)) hp
      (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
      (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior))

/-- The facet trace is the frontier trace transported to the intrinsic measure on the facet. -/
theorem facetTrace_def (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) :
    letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
    letI := nontrivial_of_finrank_eq_succ hF
    K.facetTrace (μ := μ) hF hp i =
      (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
        ((K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i).trans_eq
          (one_smul _ _).symm)).comp
        (W1p.frontierTraceOfIsLipschitzDomain (E := EuclideanSpace ℝ (Fin n)) hp
          (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
          (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior)) := by
  rw [facetTrace]

/-- A Sobolev trace is integrable for surface measure on each closed facet. -/
theorem integrableOn_facetTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) (u : W1p μ K.cellOpen p) :
    IntegrableOn (K.facetTrace hF hp i u) (K.faceOpposite i).closedInterior μHE[n] := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := nontrivial_of_finrank_eq_succ hF
  have : IsFiniteMeasure
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (K.cellOpen : Set F))) := by
    rw [coe_cellOpen]
    exact isFiniteMeasure_restrict.mpr
      ((K.isLipschitzDomain_interior_closedInterior hF).euclideanHausdorffMeasure_frontier_lt_top
        (K.isBounded_interior_closedInterior.closure.subset frontier_subset_closure)).ne
  have := isFiniteMeasure_of_le _
    (K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i)
  exact (Lp.memLp _).integrable Fact.out

/-- On the closed facet, the facet trace agrees almost everywhere with the trace on the
frontier of the open cell. -/
theorem coeFn_facetTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) (u : W1p μ K.cellOpen p) :
    letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
    letI := nontrivial_of_finrank_eq_succ hF
    K.facetTrace hF hp i u =ᵐ[(μHE[n] : Measure F).restrict
      (K.faceOpposite i).closedInterior]
      W1p.frontierTraceOfIsLipschitzDomain (E := EuclideanSpace ℝ (Fin n)) hp
        (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
        (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior) u := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := nontrivial_of_finrank_eq_succ hF
  rw [facetTrace_def, ContinuousLinearMap.comp_apply]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

/-- The facet trace of a Sobolev function represented by a continuous function up to the
boundary of the cell agrees almost everywhere on the facet with that function, for 1 ≤ p < ∞. -/
theorem facetTrace_ae_eq_of_continuousOn (K : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) (i : Fin (n + 2))
    {u : W1p μ K.cellOpen p} {f : F → ℝ}
    (hf : ContinuousOn f (closure (K.cellOpen : Set F)))
    (hu : W1p.value u =ᵐ[μ.restrict (K.cellOpen : Set F)] f) :
    K.facetTrace hF hp i u =ᵐ[(μHE[n] : Measure F).restrict
      (K.faceOpposite i).closedInterior] f := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := nontrivial_of_finrank_eq_succ hF
  have htrace := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn
    (E := EuclideanSpace ℝ (Fin n)) hp
    (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
    (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior) (u := u)
    hf hu
  exact (K.coeFn_facetTrace hF hp i u).trans
    (ae_mono (K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i) htrace)

/-- **Trace inequality on the facets of a simplex, for `C¹` functions.** For a full-dimensional
simplex `K` there is a constant `C` with `∫_F |f| ≤ C ∫_K (|f| + ‖Df‖)` for every facet `F` of `K`
and every real function `f` that is `C¹` on the closed simplex. -/
theorem exists_setIntegral_faceOpposite_norm_le {d : ℕ} [NeZero d] (K : Simplex ℝ F d)
    (hF : finrank ℝ F = d)
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : F → ℝ, (∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 f x) → ∀ i,
      ∫ x in (K.faceOpposite i).closedInterior, ‖f x‖ ∂μHE[d - 1] ≤
        C * ∫ x in K.closedInterior, (‖f x‖ + ‖fderiv ℝ f x‖) ∂μ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne d)
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let T (i : Fin (n + 2)) := K.facetTrace (μ := μ) hF ENNReal.one_ne_top i
  have hT : 0 ≤ ∑ j, ‖T j‖ := Finset.sum_nonneg fun j _ ↦ (T j).opNorm_nonneg
  refine ⟨∑ j, ‖T j‖, hT, fun f hf i ↦ ?_⟩
  have hsub := K.cellOpen_subset_closedInterior
  have hU : IsOpen {x | ContDiffAt ℝ 1 f x} := isOpen_setOf_contDiffAt (by simp)
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := μ)
    (p := 1) hU (fun x hx ↦ ContDiffAt.contDiffWithinAt hx) K.isCompact_closedInterior
    hsub hf
  have hcont : ContinuousOn f K.closedInterior := fun x hx ↦
    (hf x hx).continuousAt.continuousWithinAt
  have hdcont : ContinuousOn (fderiv ℝ f) K.closedInterior := fun x hx ↦
    ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have ht := K.facetTrace_ae_eq_of_continuousOn hF ENNReal.one_ne_top i
    (hcont.mono (closure_minimal hsub K.isClosed_closedInterior)) hv
  have hvi := hcont.norm.integrableOn_compact (μ := μ) K.isCompact_closedInterior
  have hgi := hdcont.norm.integrableOn_compact (μ := μ) K.isCompact_closedInterior
  calc ∫ x in (K.faceOpposite i).closedInterior, ‖f x‖ ∂μHE[n]
      = ‖T i v‖ := by
        rw [L1.norm_eq_integral_norm]
        exact integral_congr_ae (ht.symm.fun_comp norm)
    _ ≤ (∑ j, ‖T j‖) * (‖W1p.value v‖ + ‖W1p.gradient v‖) :=
        ((T i).le_opNorm v).trans (mul_le_mul
          (Finset.single_le_sum (f := fun j ↦ ‖T j‖) (fun j _ ↦ (T j).opNorm_nonneg)
            (Finset.mem_univ i))
          (W1p.norm_le_norm_value_add_norm_gradient v) (norm_nonneg _) hT)
    _ ≤ _ := by
        gcongr
        have hv' : ‖W1p.value v‖ = ∫ x in K.cellOpen, ‖f x‖ ∂μ := by
          rw [L1.norm_eq_integral_norm]
          exact integral_congr_ae (hv.fun_comp norm)
        have hg' : ‖W1p.gradient v‖ = ∫ x in K.cellOpen, ‖fderiv ℝ f x‖ ∂μ := by
          simp only [← norm_gradient_eq_norm_fderiv]
          rw [L1.norm_eq_integral_norm]
          exact integral_congr_ae (hg.fun_comp norm)
        rw [hv', hg', integral_add hvi hgi]
        exact add_le_add
          (setIntegral_mono_set hvi (.of_forall fun _ ↦ norm_nonneg _)
            (ae_of_all _ hsub))
          (setIntegral_mono_set hgi (.of_forall fun _ ↦ norm_nonneg _)
            (ae_of_all _ hsub))

/-- The squared L² error between a facet trace and a continuous representative of
another Sobolev function equals the squared trace norm of the difference. -/
theorem integral_facetTrace_sub_sq (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (i : Fin (n + 2)) {u v : W1p μ K.cellOpen 2} {f : F → ℝ}
    (hf : ContinuousOn f (closure (K.cellOpen : Set F)))
    (hv : W1p.value v =ᵐ[μ.restrict (K.cellOpen : Set F)] f) :
    (∫ x in (K.faceOpposite i).closedInterior,
      (K.facetTrace hF ENNReal.ofNat_ne_top i u x - f x) ^ 2 ∂μHE[n]) =
      ‖K.facetTrace hF ENNReal.ofNat_ne_top i (u - v)‖ ^ 2 := by
  rw [map_sub]
  symm
  apply L2.norm_sq_eq_integral_sq_of_ae_eq
  filter_upwards [Lp.coeFn_sub (K.facetTrace hF ENNReal.ofNat_ne_top i u)
    (K.facetTrace hF ENNReal.ofNat_ne_top i v),
    K.facetTrace_ae_eq_of_continuousOn hF ENNReal.ofNat_ne_top i hf hv] with x h₁ h₂
  rw [h₁, Pi.sub_apply, h₂]

variable [FiniteDimensional ℝ F]

/-- The trace of the outward normal derivative on a simplex facet, obtained by
taking the facet trace of the weak derivative in its outward unit normal direction. -/
def normalDerivTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) {m : ℕ} :
    Wkp μ K.cellOpen p (m + 2) →L[ℝ]
      Lp ℝ p ((μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior) :=
  (K.facetTrace hF hp i).comp <| (Wkp.firstOrderL m).comp <|
    Wkp.lineDerivL (K.facetNormal i) (m + 1)

/-- Evaluate the normal derivative trace via the first-order facet trace. -/
theorem normalDerivTrace_apply (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) {m : ℕ} (u : Wkp μ K.cellOpen p (m + 2)) :
    K.normalDerivTrace hF hp i u =
      K.facetTrace hF hp i (Wkp.firstOrder m (Wkp.lineDerivL (K.facetNormal i) (m + 1) u)) := by
  simp only [normalDerivTrace, ContinuousLinearMap.comp_apply]
  rw [Wkp.firstOrderL_apply]

/-- A bounded facet trace agreeing with the restrictions of ambient test functions is unique. -/
theorem eq_facetTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2))
    (T : W1p μ K.cellOpen p →L[ℝ]
      Lp ℝ p ((μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior))
    (hT : ∀ φ : 𝓓((⊤ : Opens F), ℝ),
      T (W1p.restrictL (le_top : K.cellOpen ≤ ⊤)
        (W1p.ofTestFunctionₗ μ ⊤ p φ)) =ᵐ[
          (μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior] φ) :
    T = K.facetTrace hF hp i := by
  let := nontrivial_of_finrank_eq_succ hF
  refine DFunLike.coe_injective <|
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
      (E := EuclideanSpace ℝ (Fin n)) hp
      (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
      (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior)).equalizer
      T.continuous (K.facetTrace hF hp i).continuous (funext fun φ ↦ ?_)
  have hv := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := μ) (p := p)
    (le_top : K.cellOpen ≤ ⊤) φ
  exact Lp.ext ((hT φ).trans
    (K.facetTrace_ae_eq_of_continuousOn hF hp i φ.continuous.continuousOn hv).symm)

/-- If the open cell lies in an open domain and a closed facet lies in the domain's frontier,
the facet trace of the restriction of any zero-boundary Sobolev function on the domain vanishes,
for 1 ≤ p < ∞. -/
theorem facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule (K : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) (i : Fin (n + 2)) {Ω : Opens F}
    (hK : K.cellOpen ≤ Ω)
    (hface : (K.faceOpposite i).closedInterior ⊆ frontier (Ω : Set F))
    {u : W1p μ Ω p} (hu : u ∈ w1p0Submodule μ Ω p) :
    K.facetTrace hF hp i (W1p.restrictL hK u) = 0 := by
  let T := (K.facetTrace (μ := μ) hF hp i).comp (W1p.restrictL hK)
  have hT : ∀ (v : W1p μ Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value v =ᵐ[μ.restrict (Ω : Set F)] f →
      T v =ᵐ[(μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior] f := by
    intro v f hf hv
    have hs : (K.cellOpen : Set F) ⊆ (Ω : Set F) := SetLike.coe_subset_coe.mpr hK
    simp only [T, ContinuousLinearMap.comp_apply]
    have hvalue := W1p.value_restrictL_ae hK v
    exact K.facetTrace_ae_eq_of_continuousOn hF hp i (hf.mono (closure_mono hs))
      (hvalue.trans (ae_restrict_of_ae_restrict_of_subset hs hv))
  have hker := W1p.w1p0Submodule_le_ker_of_ae_mem_frontier
    ((ae_restrict_mem (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet).mono
      fun _ hx ↦ hface hx) hT hu
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, T,
    ContinuousLinearMap.comp_apply] using hker

/-- **The facet trace commutes with smooth multiplication.** For `1 ≤ p < ∞` and a smooth `ψ`
bounded together with its gradient on the open cell, the facet trace of `ψ u` is `ψ` times the
facet trace of `u`. -/
theorem facetTrace_contDiffSMul_ae (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) {ψ : F → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ K.cellOpen, |ψ x| ≤ M) (hgM : ∀ x ∈ K.cellOpen, ‖∇ ψ x‖ ≤ M)
    (u : W1p μ K.cellOpen p) :
    K.facetTrace hF hp i (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[
      (μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior]
      fun x => ψ x * K.facetTrace hF hp i u x := by
  let := nontrivial_of_finrank_eq_succ hF
  -- Transport the corresponding statement for the trace on the frontier of the open cell.
  filter_upwards [K.coeFn_facetTrace hF hp i (W1p.contDiffSMul ψ hψ hM hψM hgM u),
    K.coeFn_facetTrace hF hp i u,
    ae_mono (K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i)
      (W1p.frontierTraceOfIsLipschitzDomain_contDiffSMul_ae (E := EuclideanSpace ℝ (Fin n)) hp
        (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
        (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior) hψ hM hψM hgM u)]
    with x h₁ h₂ h₃
  rw [h₁, h₃, h₂]

omit [FiniteDimensional ℝ F] in
/-- **The facet trace is local.** If two Sobolev functions on the open cell agree almost everywhere
on its intersection with an open set `U`, their facet traces agree almost everywhere on the part of
the facet in `U`, for `1 ≤ p < ∞`. -/
theorem facetTrace_ae_eq_of_value_ae_eq_inter (K : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) (i : Fin (n + 2)) {U : Set F} (hU : IsOpen U)
    {u v : W1p μ K.cellOpen p}
    (huv : W1p.value u =ᵐ[μ.restrict ((K.cellOpen : Set F) ∩ U)] W1p.value v) :
    K.facetTrace hF hp i u =ᵐ[((μHE[n] : Measure F).restrict
      (K.faceOpposite i).closedInterior).restrict U] K.facetTrace hF hp i v := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := nontrivial_of_finrank_eq_succ hF
  have h := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq_inter
    (E := EuclideanSpace ℝ (Fin n)) hp
    (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
    (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior) hU huv
  filter_upwards [ae_restrict_of_ae (K.coeFn_facetTrace hF hp i u),
    ae_restrict_of_ae (K.coeFn_facetTrace hF hp i v), ae_mono (Measure.restrict_mono_measure
      (K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i) U) h] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- The facet traces from two simplices of a Sobolev function on the whole space agree almost
everywhere on the common part of the facets. -/
private theorem facetTrace_restrictL_top_ae_eq (K K' : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) (i i' : Fin (n + 2)) (w : W1p μ ⊤ p) :
    K.facetTrace hF hp i (W1p.restrictL le_top w) =ᵐ[(μHE[n] : Measure F).restrict
      ((K.faceOpposite i).closedInterior ∩ (K'.faceOpposite i').closedInterior)]
      K'.facetTrace hF hp i' (W1p.restrictL le_top w) := by
  set S := (K.faceOpposite i).closedInterior ∩ (K'.faceOpposite i').closedInterior
  have hS : (μHE[n] : Measure F).restrict S ≤
      (1 : ℝ≥0∞) • (μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior :=
    (Measure.restrict_mono_set _ inter_subset_left).trans_eq (one_smul _ _).symm
  have hS' : (μHE[n] : Measure F).restrict S ≤
      (1 : ℝ≥0∞) • (μHE[n] : Measure F).restrict (K'.faceOpposite i').closedInterior :=
    (Measure.restrict_mono_set _ inter_subset_right).trans_eq (one_smul _ _).symm
  let T := (Lp.LpToLpOfMeasureLeSMul (p := p) ENNReal.one_ne_top hS).comp
    ((K.facetTrace (μ := μ) hF hp i).comp (W1p.restrictL le_top))
  let T' := (Lp.LpToLpOfMeasureLeSMul (p := p) ENNReal.one_ne_top hS').comp
    ((K'.facetTrace (μ := μ) hF hp i').comp (W1p.restrictL le_top))
  have hT (v : W1p μ ⊤ p) : T v =ᵐ[(μHE[n] : Measure F).restrict S]
      K.facetTrace hF hp i (W1p.restrictL le_top v) := Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
  have hT' (v : W1p μ ⊤ p) : T' v =ᵐ[(μHE[n] : Measure F).restrict S]
      K'.facetTrace hF hp i' (W1p.restrictL le_top v) := Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
  -- Both traces of a test function are its restriction, and test functions are dense.
  have hTT' : ⇑T = T' := (W1p.denseRange_ofTestFunctionₗ_top hp).equalizer T.continuous
    T'.continuous <| funext fun φ ↦ Lp.ext <| by
      have h := ae_mono (Measure.restrict_mono_set (μHE[n] : Measure F)
        (inter_subset_left : S ⊆ _)) (K.facetTrace_ae_eq_of_continuousOn hF hp i
          φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := μ) le_top φ))
      have h' := ae_mono (Measure.restrict_mono_set (μHE[n] : Measure F)
        (inter_subset_right : S ⊆ _)) (K'.facetTrace_ae_eq_of_continuousOn hF hp i'
          φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := μ) le_top φ))
      exact ((hT _).trans h).trans ((hT' _).trans h').symm
  exact (hT w).symm.trans (hTT' ▸ hT' w)

/-- **Sobolev functions have no jump across a facet.** Let `u ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`, and let
`K` and `K'` be full-dimensional simplices whose open cells lie in `Ω`. The traces of `u` from `K`
and from `K'` agree almost everywhere on the part of the intersection of a facet of `K` and a facet
of `K'` that lies in the open set `Ω`. On the frontier of `Ω` the two traces may differ. -/
theorem facetTrace_restrictL_ae_eq_facetTrace_restrictL (K K' : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) (i i' : Fin (n + 2)) {Ω : Opens F}
    (hK : K.cellOpen ≤ Ω) (hK' : K'.cellOpen ≤ Ω) (u : W1p μ Ω p) :
    K.facetTrace hF hp i (W1p.restrictL hK u) =ᵐ[(μHE[n] : Measure F).restrict
      ((K.faceOpposite i).closedInterior ∩ (K'.faceOpposite i').closedInterior ∩ Ω)]
      K'.facetTrace hF hp i' (W1p.restrictL hK' u) := by
  set G := (K.faceOpposite i).closedInterior
  set G' := (K'.faceOpposite i').closedInterior
  have hG : MeasurableSet G := (K.faceOpposite i).isClosed_closedInterior.measurableSet
  have hG' : MeasurableSet G' := (K'.faceOpposite i').isClosed_closedInterior.measurableSet
  rw [Filter.EventuallyEq, ae_restrict_iff' ((hG.inter hG').inter Ω.isOpen.measurableSet), ae_iff]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  -- Near `x`, `u` is a Sobolev function `w` on the whole space.
  obtain ⟨S, hS, hxS, hSΩ⟩ := exists_compact_subset Ω.isOpen hx.1.2
  obtain ⟨w, hw, -⟩ := W1p.exists_top_value_gradient_ae_eq_on_of_isCompact hp u hS hSΩ
  have hloc {L : Simplex ℝ F (n + 1)} (hL : L.cellOpen ≤ Ω) :
      W1p.value (W1p.restrictL hL u) =ᵐ[μ.restrict ((L.cellOpen : Set F) ∩ interior S)]
        W1p.value (W1p.restrictL (le_top : L.cellOpen ≤ ⊤) w) := by
    have hsub : (L.cellOpen : Set F) ∩ interior S ⊆ L.cellOpen := inter_subset_left
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (W1p.value_restrictL_ae hL u),
      ae_restrict_of_ae_restrict_of_subset hsub
        (W1p.value_restrictL_ae (le_top : L.cellOpen ≤ ⊤) w), ae_restrict_of_ae hw,
      ae_restrict_mem (L.cellOpen.isOpen.inter isOpen_interior).measurableSet] with y h₁ h₂ h₃ hy
    rw [h₁, h₂, h₃ (interior_subset hy.2)]
  have h₁ := K.facetTrace_ae_eq_of_value_ae_eq_inter hF hp i isOpen_interior (hloc hK)
  have h₂ := K'.facetTrace_ae_eq_of_value_ae_eq_inter hF hp i' isOpen_interior (hloc hK')
  have h₃ := K.facetTrace_restrictL_top_ae_eq K' hF hp i i' w
  rw [Measure.restrict_restrict isOpen_interior.measurableSet, Filter.EventuallyEq,
    ae_restrict_iff' (isOpen_interior.measurableSet.inter hG)] at h₁
  rw [Measure.restrict_restrict isOpen_interior.measurableSet, Filter.EventuallyEq,
    ae_restrict_iff' (isOpen_interior.measurableSet.inter hG')] at h₂
  rw [Filter.EventuallyEq, ae_restrict_iff' (hG.inter hG')] at h₃
  refine ⟨_, inter_mem_nhdsWithin _ (isOpen_interior.mem_nhds hxS), ?_⟩
  refine measure_mono_null ?_ (ae_iff.1 (h₁.and (h₂.and h₃)))
  rintro y ⟨hy, hyS⟩ ⟨h₁, h₂, h₃⟩
  simp only [mem_ofPred_eq, Classical.not_imp] at hy
  exact hy.2 (((h₁ ⟨hyS, hy.1.1.1⟩).trans (h₃ hy.1.1)).trans (h₂ ⟨hyS, hy.1.1.2⟩).symm)

end Affine.Simplex
