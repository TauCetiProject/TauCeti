/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Coordinate.Metric
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Limit
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Calculus.IteratedFDeriv.PointwiseConvergence
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Coordinate metric compatibility under smooth transition limits

Convergent coordinate changes preserve metric pullback identities. When the limiting
transitions are smooth and mutually inverse, they give a diffeomorphism between the
open coordinate domains that pulls back the bundled target metric to the source metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 5.6 and 5.11.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter Set Bundle TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} [l.NeBot]
  {U : Set E} {V : Set F}

/-- The coordinate metric identity passes to the limit under coefficient and first derivative
convergence, including at the moving target points. -/
theorem pullback_bilin_eq_of_tendsto
    {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {A₀ : E → E →L[ℝ] E →L[ℝ] ℝ}
    {B : ι → F → F →L[ℝ] F →L[ℝ] ℝ} {B₀ : F → F →L[ℝ] F →L[ℝ] ℝ}
    {f : ι → E → F} {f₀ : E → F}
    (hA : ∀ x ∈ U, ∀ v w, Tendsto (fun i ↦ A i x v w) l (𝓝 (A₀ x v w)))
    (hB : TendstoLocallyUniformlyOn B B₀ l V) (hBc : ContinuousOn B₀ V)
    (hfV : MapsTo f₀ U V) (hf : ∀ x ∈ U, Tendsto (fun i ↦ f i x) l (𝓝[V] f₀ x))
    (hD : ∀ x ∈ U, ∀ v, Tendsto (fun i ↦ fderiv ℝ (f i) x v) l (𝓝 (fderiv ℝ f₀ x v)))
    (hmetric : ∀ x ∈ U, ∀ᶠ i in l, ∀ v w,
      B i (f i x) (fderiv ℝ (f i) x v) (fderiv ℝ (f i) x w) = A i x v w) :
    ∀ x ∈ U, ∀ v w, B₀ (f₀ x) (fderiv ℝ f₀ x v) (fderiv ℝ f₀ x w) = A₀ x v w := by
  intro x hx v w
  have hcoeff := hB.tendsto_comp (hBc _ (hfV hx)) (hfV hx) (hf x hx)
  have hfirst := isBoundedBilinearMap_apply.continuous.tendsto
    (B₀ (f₀ x), fderiv ℝ f₀ x v) |>.comp (hcoeff.prodMk_nhds (hD x hx v))
  have hvalue := isBoundedBilinearMap_apply.continuous.tendsto
    (B₀ (f₀ x) (fderiv ℝ f₀ x v), fderiv ℝ f₀ x w) |>.comp
      (hfirst.prodMk_nhds (hD x hx w))
  exact tendsto_nhds_unique hvalue
    ((hA x hx v w).congr' ((hmetric x hx).mono fun _ hi ↦ (hi v w).symm))

/-- Compact-uniform convergence of metric coefficients and the first derivatives of coordinate
maps implies the limit metric pullback formula. -/
theorem pullback_bilin_eq_of_tendstoUniformlyOn_iteratedFDeriv
    [LocallyCompactSpace E] [LocallyCompactSpace F]
    (hU : IsOpen U) (hV : IsOpen V)
    {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {A₀ : E → E →L[ℝ] E →L[ℝ] ℝ}
    {B : ι → F → F →L[ℝ] F →L[ℝ] ℝ} {B₀ : F → F →L[ℝ] F →L[ℝ] ℝ}
    {f : ι → E → F} {f₀ : E → F}
    (hA : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ 0 (A i)) (iteratedFDeriv ℝ 0 A₀) l K)
    (hB : ∀ K, IsCompact K → K ⊆ V → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ 0 (B i)) (iteratedFDeriv ℝ 0 B₀) l K)
    (hf : ∀ m : ℕ, m ≤ 1 → ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ m (f i)) (iteratedFDeriv ℝ m f₀) l K)
    (hBc : ContinuousOn B₀ V) (hfV : MapsTo f₀ U V)
    (hmetric : ∀ x ∈ U, ∀ᶠ i in l, ∀ v w,
      B i (f i x) (fderiv ℝ (f i) x v) (fderiv ℝ (f i) x w) = A i x v w) :
    ∀ x ∈ U, ∀ v w, B₀ (f₀ x) (fderiv ℝ f₀ x v) (fderiv ℝ f₀ x w) = A₀ x v w := by
  have hAlim : TendstoLocallyUniformlyOn A A₀ l U :=
    tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero hU hA
  have hBlim : TendstoLocallyUniformlyOn B B₀ l V :=
    tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero hV hB
  have hflim : TendstoLocallyUniformlyOn f f₀ l U :=
    tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero hU (hf 0 (by simp))
  refine pullback_bilin_eq_of_tendsto ?_ hBlim hBc hfV ?_ ?_ hmetric
  · intro x hx v w
    exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.tendsto _).comp
        (hAlim.tendsto_at hx))
  · intro x hx
    exact hflim.tendsto_nhdsWithin_of_mapsTo hV hfV hx
  · intro x hx v
    exact ((hf 1 le_rfl {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
      (mem_singleton x)).fderiv_apply_of_iteratedFDeriv_one v

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [LocallyCompactSpace F]
  {l : Filter ι} [l.NeBot] {U : Opens E} {V : Opens F}

/-- Smooth coordinate transition limits identify the two bundled limit metrics by a
diffeomorphism of the coordinate domains. Only convergence through order one of the
transitions and order zero of the coefficients is needed for the metric identity. -/
theorem exists_diffeomorph_preserving_inner_of_tendstoUniformlyOn_iteratedFDeriv
    (a : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (b : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (TangentSpace 𝓘(ℝ, F) : V → Type _))
    {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {A₀ : E → E →L[ℝ] E →L[ℝ] ℝ}
    {B : ι → F → F →L[ℝ] F →L[ℝ] ℝ} {B₀ : F → F →L[ℝ] F →L[ℝ] ℝ}
    (ha : ∀ x : U, a.inner x = A₀ x) (hb : ∀ y : V, b.inner y = B₀ y)
    {f : ι → E → F} {f₀ : E → F} {g : ι → F → E} {g₀ : F → E}
    (hf₀ : ContDiffOn ℝ ∞ f₀ U) (hg₀ : ContDiffOn ℝ ∞ g₀ V)
    (hfV : MapsTo f₀ U V) (hgU : MapsTo g₀ V U)
    (hA : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ 0 (A i)) (iteratedFDeriv ℝ 0 A₀) l K)
    (hB : ∀ K, IsCompact K → K ⊆ V → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ 0 (B i)) (iteratedFDeriv ℝ 0 B₀) l K)
    (hf : ∀ m : ℕ, m ≤ 1 → ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ m (f i)) (iteratedFDeriv ℝ m f₀) l K)
    (hg : TendstoLocallyUniformlyOn g g₀ l V)
    (hleft : ∀ x ∈ U, ∀ᶠ i in l, g i (f i x) = x)
    (hright : ∀ y ∈ V, ∀ᶠ i in l, f i (g i y) = y)
    (hmetric : ∀ x ∈ U, ∀ᶠ i in l, ∀ v w,
      B i (f i x) (fderiv ℝ (f i) x v) (fderiv ℝ (f i) x w) = A i x v w) :
    ∃ d : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) U V ∞,
      (∀ x : U, (d x : F) = f₀ x) ∧ (∀ y : V, (d.symm y : E) = g₀ y) ∧
      ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
        b.inner (d x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) d x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) d x w) = a.inner x v w := by
  have hflim : TendstoLocallyUniformlyOn f f₀ l U :=
    TauCeti.tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero U.isOpen
      (hf 0 (by simp))
  obtain ⟨e, heU, heV, hef, heg⟩ := TauCeti.exists_partialDiffeomorph_of_tendstoLocallyUniformlyOn
    U.isOpen V.isOpen hf₀ hg₀ hfV hgU hflim hg hleft hright
  have hUe : (⟨e.source, e.open_source⟩ : Opens E) = U := Opens.ext heU
  have hVe : (⟨e.target, e.open_target⟩ : Opens F) = V := Opens.ext heV
  have hlim := TauCeti.pullback_bilin_eq_of_tendstoUniformlyOn_iteratedFDeriv
    U.isOpen V.isOpen hA hB hf (b.contDiffOn_of_inner_eq hb).continuousOn hfV hmetric
  subst U
  subst V
  let d := e.toDiffeomorphSourceTarget
  have hd (x) : (d x : F) = f₀ x :=
    (e.toDiffeomorphSourceTarget_apply_coe x).trans (congrFun hef x)
  have hds (y) : (d.symm y : E) = g₀ y :=
    (e.toDiffeomorphSourceTarget_symm_apply_coe y).trans (congrFun heg y)
  refine ⟨d, hd, hds, fun x v w ↦ ?_⟩
  have hcomp : Subtype.val ∘ d = f₀ ∘ Subtype.val := funext hd
  have hmf (u : TangentSpace 𝓘(ℝ, E) x) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) d x u = fderiv ℝ f₀ x u := by
    rw [TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq hcomp, mfderiv_eq_fderiv]
    -- Tangent spaces for the model with corners, at both the subtype and ambient points,
    -- reduce to the same model space, so the vector argument is unchanged.
    rfl
  rw [hmf v, hmf w, ha, hb, hd x]
  exact hlim x x.property v w

end Bundle.ContMDiffRiemannianMetric
