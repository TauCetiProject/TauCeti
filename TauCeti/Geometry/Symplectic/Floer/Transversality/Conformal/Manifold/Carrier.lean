/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Parametric
public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier.ContMDiff
import TauCeti.Analysis.Sobolev.Conformal.Superposition
import TauCeti.Analysis.Sobolev.QuasilinearSection.Parametric
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.TestFunction
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Frame
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.ChainRule
import TauCeti.Topology.Algebra.Module.FiniteDimension.DenseRange
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FiberChart.ZeroSection
import all TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Parametric

/-!
# Local transversality over a Banach space of Hamiltonian perturbations, in a manifold

Let `U ⊆ ℝ × ℝ` be a connected open set with a conformal weight `ρ` of bounded geometry, and let
`u₀ : U → M` solve the Floer equation of data `(J, K_s, K_t)` in a manifold with a nondegenerate
two-form `ω`. By `TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Parametric`,
the solutions near `u₀` become regular after a generic perturbation of `K_s` in a finite-dimensional
space of Hamiltonians. That space depends on `u₀`, so the perturbations found for different `u₀`
cannot be compared. In this file the perturbations come from one separable Banach space, chosen
independently of `u₀`, and the perturbations to be avoided form a nowhere dense subset of it. By
the Baire category theorem, countably many such conditions can be imposed at the same time.

The Banach space is the carrier `TauCeti.SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C` of smooth functions
`h` supported in a compact set `C ⊆ U × V`, where `e : M → V` is a smooth embedding in a
vector space. The function `h` perturbs `K_s` by the Hamiltonians `h(z, e x)`, which are smooth in
`h`, `z` and `x` together (`TauCeti.contMDiff_supportedInCarrierMap_comp`). Their Hamiltonian vector
fields are combinations of those of the coordinates of `e`, with coefficients the partial
derivatives of `h(z, ·)` (`TauCeti.SmoothTwoForm.hamiltonianVectorField_comp_eq_sum`). If `M` is
compact and boundaryless, there are `e` and `C` which serve all maps `u₀` at the same time
(`TauCeti.exists_isSmoothEmbedding_compacts_forall_mem_interior`).

## Main results

* `exists_isNowhereDense_supportedInCarrier_forall_exists_linearization_eq`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: suppose that the graph of `e ∘ u₀` meets the interior of
  `C`, that the coefficients of the equation in a fibre chart along `u₀` are uniformly `C^m`, and
  that the linearized operator at `u₀` is Fredholm of index less than `m` on `W^{1,p}_0(U, F)`,
  `2 < p < ∞`. Then for `h` near `0` outside a nowhere dense subset of the carrier, every solution
  near `u₀` of the equation of `(J, K_s + h(·, e ·), K_t)` is regular.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuousLinearMap_hamiltonianVariation`: along a
  fixed map `u : U → M`, the resulting variation of the equation is a continuous linear map from the
  smooth functions supported in `C` to `Lᵖ`.
* `contDiffOn_inverse_hamiltonianVectorField_supportedInCarrierMap`, in the same namespace: the
  Hamiltonian vector field of `h(z, e ·)`, read in the chart, is smooth in `h`, `z` and the fibre
  variable together.
* `contMDiffAt_add_perturbationOfComponents_comp`, in the namespace `TauCeti.SmoothTwoForm`: smooth
  data stay smooth when they are perturbed by `h(z, e x) ds`.

**Proof.** Read in the chart, the perturbation is a superposition operator
`N : W^{1,p}_0(U, F) × Λ → Lᵖ`, where `Λ` is the carrier. It is `C^m`
(`TauCeti.ConformalSobolev.exists_contDiffAt_superposition`), because the evaluation
`(h, z, v) ↦ h(z, v)` is smooth. The Hamiltonian variations supported near the graph of `u₀` span
the cokernel of the linearized operator `D`
(`sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem`). Each of them is the
restriction to `M` of a smooth function supported in `C`
(`Manifold.IsSmoothEmbedding.exists_contDiffMapSupportedIn_comp_eq`), and the carrier is dense among
these. So
the range of `D` and the variations by the carrier have a dense sum, which is all of `Lᵖ` since the
range of `D` is closed of finite codimension. The Sard-Smale theorem for quasilinear equations
(`TauCeti.exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_add_eq`) then applies.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space) and Section 8.1
  (perturbed pseudoholomorphic curves).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775–813 (separable Banach spaces of smooth perturbations).
-/

public section

noncomputable section

open Bundle Function MeasureTheory Metric Set Filter TopologicalSpace TauCeti.ConformalSobolev
  TauCeti.Floer
open scoped Distributions ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : M → V} {C : Compacts ((ℝ × ℝ) × V)}

section Variation

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian vector fields of the slices of a function supported in `C` vanish at the
parameters off the projection of `C`. -/
private theorem hamiltonianVectorField_comp_eq_zero (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) {z : ℝ × ℝ}
    (hz : z ∉ Prod.fst '' (C : Set ((ℝ × ℝ) × V))) (x : M) :
    ω.hamiltonianVectorField (fun x ↦ h (z, e x)) x = 0 :=
  hamiltonianVectorField_eq_zero_of_eventuallyEq (c := 0) <| .of_forall fun _ ↦
    h.zero_on_compl fun hC ↦ hz ⟨_, hC, rfl⟩

include hω in
/-- **Hamiltonian variations from an embedding are jointly smooth in a fibre chart.** Let `Φ` be a
`C^(m+1)` fibre chart on `U × B(0, r)` with invertible frame and `e : M → V` a smooth map. For `h`
in the separable Banach carrier of the smooth functions on `(ℝ × ℝ) × V` supported in `C`, the
Hamiltonian vector field of `h(z, e ·)` read in the chart at `(z, y)` is a `C^m` function of `h`,
`z ∈ U` and `y ∈ B(0, r)` together. -/
theorem IsNondegenerate.contDiffOn_inverse_hamiltonianVectorField_supportedInCarrierMap
    {Φ : ℝ × ℝ → F → M} {r : ℝ} {m : ℕ} (hU : IsOpen U)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (m + 1) (uncurry Φ) (U ×ˢ ball 0 r))
    (hi : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
    (he : ContMDiff I 𝓘(ℝ, V) (⊤ : ℕ∞) e) :
    ContDiffOn ℝ m (fun q : (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C × (ℝ × ℝ)) × F ↦
      (fiberChartFrame I Φ q.1.2 q.2).inverse (ω.hamiltonianVectorField
        (fun x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q.1.1 (q.1.2, e x)) (Φ q.1.2 q.2)))
      ((univ ×ˢ U) ×ˢ ball 0 r) := by
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  intro q hq
  have hp : ContDiff ℝ (m + 1)
      fun q : (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C × (ℝ × ℝ)) × F ↦ (q.1.2, q.2) :=
    contDiff_fst.snd.prodMk contDiff_snd
  have hΦq := hΦ.contMDiffAt ((hU.prod isOpen_ball).mem_nhds (x := (q.1.2, q.2)) ⟨hq.1.2, hq.2⟩)
  have hΦq' := hΦq.comp q hp.contDiffAt.contMDiffAt
  refine (ContMDiffAt.contDiffAt ?_).contDiffWithinAt
  refine ContMDiffAt.inverse_frame_apply (V := TangentSpace I) (IB := I)
    (b := fun q : (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C × (ℝ × ℝ)) × F ↦ Φ q.1.2 q.2)
    (Φ := fun q ↦ fiberChartFrame I Φ q.1.2 q.2) (s := fun q ↦ ω.hamiltonianVectorField
      (fun x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q.1.1 (q.1.2, e x)) (Φ q.1.2 q.2)) ?_
    (fun v ↦ (contMDiffAt_fiberChartFrame_apply hΦq le_rfl v).comp q
      (hp.of_le (by simp)).contDiffAt.contMDiffAt) (hi _ hq.1.2 _ hq.2)
  exact (hω.contMDiffAt_hamiltonianVectorField_uncurry (n := m) (by simp)
    ((contMDiff_supportedInCarrierMap_comp (P := ℝ × ℝ) (C := C) he _).of_le
      (by exact_mod_cast le_top))).comp q
        (contDiffAt_fst.contMDiffAt.prodMk (hΦq'.of_le (by simp)))

variable {u : ℝ × ℝ → M} {Ψ : ∀ z, F →L[ℝ] TangentSpace I (u z)}
  (hΨ : ∀ v, ContinuousOn (fun z ↦ (⟨u z, Ψ z v⟩ : TangentBundle I M)) U)
  (hΨi : ∀ z ∈ U, (Ψ z).IsInvertible)

include hω hΨ hΨi

/-- **Hamiltonian variations from an embedding as a continuous linear map.** Let `u : U → M` be a
map with a continuous invertible frame `Ψ`, and `C` a compact subset of `U × V`. The class in
`Lᵖ(U, ρ ds dt; F)` of the field `-ρ^(-1/2) X_{h(z, e ·)}(u z)`, read in the frame, is a continuous
linear function of the smooth function `h` supported in `C`. -/
theorem IsNondegenerate.exists_continuousLinearMap_hamiltonianVariation
    (hu : ContinuousOn u U) (he : ContMDiff I 𝓘(ℝ, V) (⊤ : ℕ∞) e) (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ T : 𝓓_{C}((ℝ × ℝ) × V, ℝ) →L[ℝ] Lp F p (areaMeasure U ρ), ∀ h,
      T h =ᵐ[areaMeasure U ρ] fun z ↦ -((√(ρ z))⁻¹ • (Ψ z).inverse
        (ω.hamiltonianVectorField (fun x ↦ h (z, e x)) (u z))) := by
  -- If `V` is infinite-dimensional, only `h = 0` has compact support.
  by_cases! hV : ¬ FiniteDimensional ℝ V
  · refine ⟨0, fun h ↦ (Lp.coeFn_zero F p (areaMeasure U ρ)).trans (.of_forall fun z ↦ ?_)⟩
    simp [(h.hasCompactSupport.eq_zero_or_finiteDimensional ℝ h.contDiff.continuous).resolve_right
      fun _ ↦ hV (.of_surjective (LinearMap.snd ℝ (ℝ × ℝ) V) LinearMap.snd_surjective),
      hamiltonianVectorField_const]
  set K := Prod.fst '' (C : Set ((ℝ × ℝ) × V))
  have hKU : K ⊆ U := image_subset_iff.2 fun _ h ↦ (hCU h).1
  have : CompactSpace K := isCompact_iff_compactSpace.1 (C.isCompact.image continuous_fst)
  let b := Module.finBasis ℝ V
  have hb (i) : ContMDiff I 𝓘(ℝ) 1 fun x ↦ b.repr (e x) i :=
    (LinearMap.toContinuousLinearMap (b.coord i)).contMDiff.comp (he.of_le (by simp))
  -- The fields of the coordinates of `e`, read in the frame.
  let X (i) : C(K, F) := ⟨fun z ↦ (Ψ z).inverse
    (ω.hamiltonianVectorField (fun x ↦ b.repr (e x) i) (u z)),
    ((hω.continuousOn_inverse_apply_hamiltonianVectorField (K := fun _ x ↦ b.repr (e x) i) hΨ hΨi
      ((hb i).comp contMDiff_snd)).mono hKU).domRestrict⟩
  have hX (i) (z : K) : X i z = (Ψ z).inverse
    (ω.hamiltonianVectorField (fun x ↦ b.repr (e x) i) (u z)) := rfl
  -- By the chain rule, the field of `h` is the image of the derivative of `h` along the graph of
  -- `e ∘ u` under a family `L` of linear maps.
  let c (i) : (((ℝ × ℝ) × V) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ × ℝ), b i)
  let L : C(K, (((ℝ × ℝ) × V) →L[ℝ] ℝ) →L[ℝ] F) := ∑ i, ⟨fun z ↦ (c i).smulRight (X i z),
    (StrongDual.smulRightL ℝ (((ℝ × ℝ) × V) →L[ℝ] ℝ) F (c i)).continuous.comp (X i).continuous⟩
  let G : C(K, (ℝ × ℝ) × V) := ⟨fun z ↦ (z, e (u z)), continuous_subtypeVal.prodMk
    (he.continuous.comp (hu.mono hKU).domRestrict)⟩
  let D : 𝓓_{C}((ℝ × ℝ) × V, ℝ) →L[ℝ] C(K, ((ℝ × ℝ) × V) →L[ℝ] ℝ) :=
    ((ContinuousMap.linearIsometryBoundedOfCompact K (((ℝ × ℝ) × V) →L[ℝ] ℝ)
      ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((BoundedContinuousFunction.compContinuousCLM _ ℝ G).comp
          ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ).comp
            (ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤)))
  have hD (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) (z : K) : D h z = fderiv ℝ h (z, e (u z)) := by
    simp [D, G]
  refine ⟨-(invSqrtSmulExtendZeroL p hρ hKU).comp
    ((ContinuousMap.applyContinuousLinearMap L).comp D), fun h ↦ ?_⟩
  filter_upwards [Lp.coeFn_neg (invSqrtSmulExtendZeroL p hρ hKU
    (ContinuousMap.applyContinuousLinearMap L (D h))), coeFn_invSqrtSmulExtendZeroL (p := p) hρ hKU
      (ContinuousMap.applyContinuousLinearMap L (D h))] with z h₁ h₂
  refine h₁.trans ?_
  rw [Pi.neg_apply, h₂]
  by_cases hz : z ∈ K
  · have hs : HasFDerivAt (fun y ↦ h (z, y)) ((fderiv ℝ h (z, e (u z))).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) V)) (e (u z)) :=
      (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
    rw [ContinuousMap.extendZero_of_mem _ hz, ω.hamiltonianVectorField_comp_eq_sum b
      hs.differentiableAt (he.mdifferentiable (by simp) _), hs.fderiv, map_sum]
    simp [c, hX, hD, map_smul]
  · rw [ContinuousMap.extendZero_of_notMem _ hz, hamiltonianVectorField_comp_eq_zero h hz, map_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] hω hΨ in
/-- **The carrier sees the cokernel.** Let `R` be a closed subspace of `Lᵖ(U, ρ ds dt; F)` of finite
codimension that spans it together with the Hamiltonian variations along `u` supported where
`(z, e x)` is in the interior of `C`, for a smooth embedding `e : M → V`. Then `R` also spans it
together with the variations by the Hamiltonians `h(z, e x)`, for `h` in the separable Banach
carrier of the smooth functions supported in `C`: the carrier is dense among these. -/
private theorem sup_range_comp_supportedInCarrierMap_eq_top [I.Boundaryless]
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) (⊤ : ℕ∞) e) (hU : MeasurableSet U) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {T : 𝓓_{C}((ℝ × ℝ) × V, ℝ) →L[ℝ] Lp F p (areaMeasure U ρ)}
    (hT : ∀ h, T h =ᵐ[areaMeasure U ρ] fun z ↦ -((√(ρ z))⁻¹ • (Ψ z).inverse
      (ω.hamiltonianVectorField (fun x ↦ h (z, e x)) (u z))))
    {R : Submodule ℝ (Lp F p (areaMeasure U ρ))}
    (hRc : IsClosed (R : Set (Lp F p (areaMeasure U ρ)))) (hRf : R.CoFG) {W : Set ((ℝ × ℝ) × M)}
    (hW : W ⊆ {q | (q.1, e q.2) ∈ interior (C : Set ((ℝ × ℝ) × V))})
    (hR : R ⊔ Submodule.span ℝ (ω.conformalFrameHamiltonianVariationsOn U ρ p Ψ W) = ⊤) :
    R ⊔ (T.comp (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C)).range = ⊤ := by
  have : FiniteDimensional ℝ (_ ⧸ R) := hRf
  refine Submodule.sup_range_comp_eq_top_of_denseRange hRc
    (denseRange_supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C)
    (top_le_iff.1 (hR ▸ sup_le_sup_left (Submodule.span_le.2 fun g hg ↦ ?_) R))
  -- Every variation is the restriction to `M` of a function supported in `C`.
  obtain ⟨δK, hδK, hc, hs, hae⟩ := mem_conformalFrameHamiltonianVariationsOn_iff.1 hg
  obtain ⟨h, hh⟩ := he.exists_contDiffMapSupportedIn_comp_eq hδK hc fun q hq ↦ hW (hs hq)
  refine ⟨h, show T h = g from Lp.ext ?_⟩
  filter_upwards [hae, hT h, ae_areaMeasure_mem hU] with z h₁ h₂ hz
  refine (hΨi z hz).injective ?_
  rw [h₁, h₂, funext (hh z), map_neg, map_smul, (hΨi z hz).self_apply_inverse]

end Variation

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- Perturbing `C^n` data by a `C^n` function on `(ℝ × ℝ) × V`, pulled back along a `C^n` map
`e : M → V`, gives `C^n` data. -/
theorem contMDiffAt_add_perturbationOfComponents_comp {n : WithTop ℕ∞} {K : ℂ → M → ℂ →L[ℝ] ℝ}
    (he : ContMDiff I 𝓘(ℝ, V) n e) {h : (ℝ × ℝ) × V → ℝ} (hh : ContDiff ℝ n h) {z : ℝ × ℝ} {x : M}
    {v : ℂ} (hK : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x)) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ (K (Complex.equivRealProdCLM.symm z) x + perturbationOfComponents
        (fun z x ↦ h (z, e x)) 0 (Complex.equivRealProdCLM.symm z) x) v) (z, x) := by
  have hv : (fun z x ↦ (K (Complex.equivRealProdCLM.symm z) x + perturbationOfComponents
      (fun z x ↦ h (z, e x)) 0 (Complex.equivRealProdCLM.symm z) x) v) =
        fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v + v.re * h (z, e x) := by
    ext z x
    simp
  rw [hv]
  exact hK.add (contMDiffAt_const.mul (hh.contMDiff.comp
    (contMDiff_fst.prodMk_space (he.comp contMDiff_snd))).contMDiffAt)

section Transversality

attribute [local instance] InnerProductSpace.complexToReal

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (hρ : HasBoundedGeometry U ρ)
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {Ks Kt : ℝ × ℝ → M → ℝ} {Φ : ℝ × ℝ → F → M} {r : ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] in
/-- The zeroth-order term of the data perturbed by a function on `(ℝ × ℝ) × V`, in the orthonormal
frame. -/
private theorem inv_sqrt_smul_fiberChartZerothOrder_add
    (he : ContMDiff I 𝓘(ℝ, V) (⊤ : ℕ∞) e) (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) {z : ℝ × ℝ} {y : F}
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks z) (Φ z y)) :
    (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J (fun w x ↦ Ks w x + h (w, e x)) Kt Φ z y =
      (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y + (√(ρ z))⁻¹ • -(fiberChartFrame I Φ z
        y).inverse (ω.hamiltonianVectorField (fun x ↦ h (z, e x)) (Φ z y)) := by
  have hd : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ h (z, e x)) (Φ z y) :=
    (((h.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff (f := fun v ↦ h (z, v))).comp
      he).mdifferentiableAt (by simp)
  have := ω.fiberChartZerothOrder_add_sum_mul J Ks Kt (Φ := Φ) (ι := Unit)
    (δK := fun _ w x ↦ h (w, e x)) hKs (fun _ ↦ hd) fun _ ↦ 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, one_smul] at this
  rw [this, smul_sub, smul_neg, sub_eq_add_neg]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] in
/-- The fibre derivative of the zeroth-order term of the data perturbed by a function on
`(ℝ × ℝ) × V`, in the orthonormal frame. -/
private theorem fderiv_inv_sqrt_smul_fiberChartZerothOrder_add
    (he : ContMDiff I 𝓘(ℝ, V) (⊤ : ℕ∞) e) (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) {z : ℝ × ℝ}
    (hKs : ∀ y ∈ ball 0 r, MDifferentiableAt I 𝓘(ℝ) (Ks z) (Φ z y)) {y : F} (hy : y ∈ ball 0 r)
    (hG : DifferentiableAt ℝ (fun y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y) y)
    (hg : DifferentiableAt ℝ (fun y ↦ -(fiberChartFrame I Φ z y).inverse
      (ω.hamiltonianVectorField (fun x ↦ h (z, e x)) (Φ z y))) y) :
    fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ •
        ω.fiberChartZerothOrder J (fun w x ↦ Ks w x + h (w, e x)) Kt Φ z y) y =
      fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y) y +
        (√(ρ z))⁻¹ • fderiv ℝ (fun y ↦ -(fiberChartFrame I Φ z y).inverse
          (ω.hamiltonianVectorField (fun x ↦ h (z, e x)) (Φ z y))) y := by
  refine ((hG.hasFDerivAt.fun_add (hg.hasFDerivAt.const_smul _)).congr_of_eventuallyEq ?_).fderiv
  filter_upwards [isOpen_ball.mem_nhds hy] with y hy
  exact inv_sqrt_smul_fiberChartZerothOrder_add he h (hKs y hy)

omit hρ in
include hω in
/-- **The universal family of variations.** For `ξ ∈ W^{1,p}_0(U, F)` with values in the ball of the
chart and `h` in the carrier, the class `N(ξ, h) ∈ Lᵖ` of the field `-ρ^(-1/2) X_{h(z, e ·)}` along
`Φ(z, ξ z)`, read in the chart, is a `C^m` function of `(ξ, h)`. Its derivative in `h` at `(0, 0)`
spans `Lᵖ` together with the range `R` of the linearized operator. -/
private theorem exists_variation [I.Boundaryless] (hρ : HasBoundedGeometry U ρ)
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) (⊤ : ℕ∞) e)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    (hC : ∃ z ∈ U, (z, e (Φ z 0)) ∈ interior (C : Set ((ℝ × ℝ) × V)))
    (hr : 0 < r) (hi : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞) (hUc : IsPreconnected U)
    {m : ℕ} (hm : m ≠ 0)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (m + 1) (uncurry Φ) (U ×ˢ ball 0 r))
    (hM : MemLp (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt (fun z ↦ Φ z 0)
      (fun z ↦ fiberChartFrame I Φ z 0)) ∞ (areaMeasure U ρ))
    (hD : ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt
      (fun z ↦ Φ z 0) (fun z ↦ fiberChartFrame I Φ z 0))).comp
        (W1p F U ρ p).subtypeL).IsFredholm) :
    ∃ N : W1p F U ρ p × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C → Lp F p (areaMeasure U ρ),
      ContDiffAt ℝ m N 0 ∧ (∀ᶠ ξ in 𝓝 0, N (ξ, 0) = 0) ∧
      ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt
        (fun z ↦ Φ z 0) (fun z ↦ fiberChartFrame I Φ z 0))).comp (W1p F U ρ p).subtypeL).range ⊔
          ((fderiv ℝ N 0).comp (ContinuousLinearMap.inr ℝ _ _)).range = ⊤ ∧
      ∀ ξ h, ‖continuousValue p hρ ξ‖ < r →
        let g := fun z y ↦ -(fiberChartFrame I Φ z y).inverse (ω.hamiltonianVectorField
          (fun x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x)) (Φ z y))
        N (ξ, h) =ᵐ[areaMeasure U ρ] (fun z ↦ (√(ρ z))⁻¹ • g z (continuousValue p hρ ξ z)) ∧
        ∀ k, fderiv ℝ N (ξ, h) (k, 0) =ᵐ[areaMeasure U ρ] fun z ↦
          (√(ρ z))⁻¹ • fderiv ℝ (g z) (continuousValue p hρ ξ z) (continuousValue p hρ k z) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : T2Space M := he.isEmbedding.t2Space
  have hUo := hρ.isWeight.isOpen
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hr
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hfr := continuousOn_fiberChartFrame_apply (I := I) hUo isOpen_ball (hΦ.of_le (by simp)) h0
  have hu : ContinuousOn (fun z ↦ Φ z 0) U := hΦ.continuousOn.comp (f := fun z ↦ (z, (0 : F)))
    (by fun_prop) fun z hz ↦ ⟨hz, h0⟩
  obtain ⟨N, hN⟩ := exists_contDiffAt_superposition (p := p) (n := m)
    (g := fun (h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) z y ↦ -(fiberChartFrame I Φ z y).inverse
      (ω.hamiltonianVectorField
        (fun x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x)) (Φ z y)))
    hρ.isWeight (C.isCompact.image continuous_fst) (image_subset_iff.2 fun _ h ↦ (hCU h).1)
    (continuousValue (V := F) p hρ) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm)
    (hω.contDiffOn_inverse_hamiltonianVectorField_supportedInCarrierMap hUo hΦ hi he.contMDiff).neg
    fun h z hz y _ ↦ by rw [hamiltonianVectorField_comp_eq_zero _ hz, map_zero, neg_zero]
  have hN0 (h) := hN 0 h (by simpa using hr)
  refine ⟨N, (hN0 0).1, ?_, ?_, fun ξ h hξ ↦ (hN ξ h hξ).2⟩
  · filter_upwards [eventually_norm_continuousValue_lt hρ hr] with ξ hξ
    refine Lp.eq_zero_iff_ae_eq_zero.2 ((hN ξ 0 hξ).2.1.trans (.of_forall fun z ↦ ?_))
    simp [hamiltonianVectorField_const]
  -- The derivative in the perturbation at `(0, 0)` is the variation along the reference map.
  obtain ⟨T, hT⟩ := hω.exists_continuousLinearMap_hamiltonianVariation hfr
    (fun z hz ↦ hi z hz 0 h0) hu he.contMDiff hρ.isWeight hCU p
  have hNT (h) : N (0, h) = T (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h) := by
    refine Lp.ext ((hN0 h).2.1.trans (.trans (.of_forall fun z ↦ ?_) (hT _).symm))
    have hz : continuousValue p hρ (0 : W1p F U ρ p) z = 0 := by simp
    exact (congrArg (fun y ↦ (√(ρ z))⁻¹ • -(fiberChartFrame I Φ z y).inverse
      (ω.hamiltonianVectorField (fun x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x))
        (Φ z y))) hz).trans (smul_neg _ _)
  have hd : (fderiv ℝ N 0).comp (ContinuousLinearMap.inr ℝ _ _) =
      T.comp (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C) :=
    ((((hN0 0).1.differentiableAt (by exact_mod_cast hm)).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right 0 0)).congr_of_eventuallyEq
        (.of_forall fun h ↦ (hNT h).symm)).unique
          (T.comp (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C)).hasFDerivAt
  rw [hd]
  -- The graph of the reference map lies over the interior of `C` over an open set `O`.
  have hO := (continuousOn_id.prodMk (he.contMDiff.continuous.comp_continuousOn
    hu)).isOpen_inter_preimage hUo (isOpen_interior (s := (C : Set ((ℝ × ℝ) × V))))
  have hW : IsOpen {q : (ℝ × ℝ) × M | (q.1, e q.2) ∈ interior (C : Set ((ℝ × ℝ) × V))} :=
    isOpen_interior.preimage (continuous_fst.prodMk (he.contMDiff.continuous.comp continuous_snd))
  exact sup_range_comp_supportedInCarrierMap_eq_top (fun z hz ↦ hi z hz 0 h0) he hUo.measurableSet
    hT hD.isClosed_range hD.finite_coker subset_rfl
    (hω.sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem hM hO hC
      inter_subset_left (fun v ↦ (hfr v).mono inter_subset_left) (fun z hz ↦ hi z hz.1 0 h0)
      (fun z hz ↦ hW.mem_nhds hz.2) hp hpt hρ.isWeight hUo hUc subset_rfl (by simp)
      hD.isClosed_range hD.finite_coker fun ξ _ ↦ LinearMap.mem_range_self _ _)

include hω htor in
/-- **Local transversality over a Banach space of Hamiltonian perturbations, in a manifold.** Let
`U` be a connected open set with a weight `ρ` of bounded geometry, `2 < p < ∞`, and let `Φ` be a
fibre chart with invertible frame on `U × B(0, r)`, along a solution `z ↦ Φ z 0` of the Floer
equation of data `(J, K_s, K_t)`, whose frame at `y = 0` is complex linear. Let the coefficients
`A(z, y)` and `G(z, y)` of the equation in the chart and the orthonormal frame of `ρ (ds² + dt²)` be
uniformly `C^m`, and let the linearized operator at `z ↦ Φ z 0` be Fredholm of index less than `m`
on `W^{1,p}_0(U, F)`. Let `e : M → V` be a smooth embedding in a normed space and
`C ⊆ U × V` a compact set whose interior contains `(z, e (Φ z 0))` for some `z ∈ U`.

Then there are a neighbourhood `U'` of `(0, 0)` in the product of `W^{1,p}_0(U, F)` and the
separable Banach carrier of the smooth functions supported in `C`, and a nowhere dense subset `N` of
the carrier, with the following property. For `(ξ, h) ∈ U'` the values of `ξ` lie in `B(0, r)`, and
if `ξ` solves the Floer equation of the data `(J, K_s + h(·, e ·), K_t)` in the chart and `h ∉ N`,
then for every `φ ∈ Lᵖ` there is `k ∈ W^{1,p}_0(U, F)` with
`k_s + A(z, ξ) k_t + (∂_y A(z, ξ) k) ξ_t + ∂_y G_h(z, ξ) k = φ`, where `G_h` is the zeroth-order
term of the perturbed data. -/
theorem IsNondegenerate.exists_isNowhereDense_supportedInCarrier_forall_exists_linearization_eq
    [I.Boundaryless] (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) (⊤ : ℕ∞) e)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    (hC : ∃ z ∈ U, (z, e (Φ z 0)) ∈ interior (C : Set ((ℝ × ℝ) × V)))
    (hr : 0 < r) (hi : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
    (hJ : ∀ z ∈ U, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (Φ z 0))
    (hXs : ∀ z ∈ U, MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (Φ z 0))
    (hXt : ∀ z ∈ U, MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (Φ z 0))
    (hF : ∀ z ∈ U, ω.floerOperator J Ks Kt (fun w ↦ Φ w 0) z = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) (hUc : IsPreconnected U)
    {m : ℕ} (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (m + 1) (uncurry Φ) (U ×ˢ ball 0 r))
    (hA : IsUniformlyContDiffOn m U (ball 0 r) (fiberChartStructure J Φ))
    (hG : IsUniformlyContDiffOn m U (ball 0 r)
      fun z y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y)
    (hJΦ : ∀ z ∈ U, ∀ v,
      J z (Φ z 0) (fiberChartFrame I Φ z 0 v) = fiberChartFrame I Φ z 0 (Complex.I • v))
    (hKs : ∀ z ∈ U, ∀ y ∈ ball 0 r, MDifferentiableAt I 𝓘(ℝ) (Ks z) (Φ z y))
    (hD : ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt
      (fun z ↦ Φ z 0) (fun z ↦ fiberChartFrame I Φ z 0))).comp (W1p F U ρ p).subtypeL).IsFredholm)
    (hind : ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt
      (fun z ↦ Φ z 0) (fun z ↦ fiberChartFrame I Φ z 0))).comp
        (W1p F U ρ p).subtypeL).index.toNat < m) :
    ∃ U' ∈ 𝓝 (0 : W1p F U ρ p × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C),
      ∃ N : Set (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C), IsNowhereDense N ∧
        ∀ ξ h, (ξ, h) ∈ U' → (∀ z, ‖continuousValue p hρ ξ z‖ < r) ∧
          let x := (ξ : Lp (F × F × F) p (areaMeasure U ρ))
          let G := fun z y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J (fun w x ↦ Ks w x +
            supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (w, e x)) Kt Φ z y
          ((∀ᵐ z ∂areaMeasure U ρ, (x z).2.1 +
              fiberChartStructure J Φ z (continuousValue p hρ ξ z) (x z).2.2 +
                G z (continuousValue p hρ ξ z) = 0) →
            h ∉ N → ∀ φ : Lp F p (areaMeasure U ρ), ∃ k : W1p F U ρ p,
              ∀ᵐ z ∂areaMeasure U ρ,
                ((k : Lp (F × F × F) p (areaMeasure U ρ)) z).2.1 +
                  fiberChartStructure J Φ z (continuousValue p hρ ξ z)
                    ((k : Lp (F × F × F) p (areaMeasure U ρ)) z).2.2 +
                  fderiv ℝ (fiberChartStructure J Φ z) (continuousValue p hρ ξ z)
                    (continuousValue p hρ k z) (x z).2.2 +
                  fderiv ℝ (G z) (continuousValue p hρ ξ z) (continuousValue p hρ k z) = φ z) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hr
  have hUo := hρ.isWeight.isOpen
  have hUm := hUo.measurableSet
  have hm : m ≠ 0 := Nat.ne_zero_of_lt hind
  have hecd : ContMDiff I 𝓘(ℝ, V) (⊤ : ℕ∞) e := he.contMDiff
  have hΦ₂ := hΦ.of_le (n := m + 1) (m := 2) (by exact_mod_cast Nat.succ_le_succ hm.bot_lt)
  have hG₁ := hG.isUniformlyC1On hm
  have hM := memLp_floerFrameConformalJetCoeff_fiberChart htor hρ.isWeight hr hi hJ hXs hXt hF
    hΦ₂ hG₁
  obtain ⟨N, hN, hN0, hspan, hNx⟩ := exists_variation hω hρ he hCU hC hr hi
    (ENNReal.one_lt_two.trans hp) hpt hUc hm hΦ hM hD
  obtain ⟨U', hU', Z, hZ, hreg⟩ :=
    exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_add_eq
      (C := 1) (e := continuousValue p hρ) (fst_ae_eq_continuousValue hρ hp hpt)
      (ae_areaMeasure_mem hUm) hr hA
      (fun z hz ↦ norm_fiberChartStructure_zero_le_one (hi z hz 0 h0) (hJΦ z hz))
      hG (fun z hz ↦ inv_sqrt_smul_fiberChartZerothOrder_zero (hi z hz 0 h0) (hF z hz))
      hN hN0 (coeFn_jetOperator_floerFrameConformalJetCoeff_fiberChart htor hρ hr hi hJ hXs hXt hF
        hΦ₂ hG₁ fun z hz ↦ fiberChartStructure_zero_apply (hi z hz 0 h0) (hJΦ z hz)) hD hind hspan
  have hVo : ∀ᶠ q : W1p F U ρ p × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C in 𝓝 0,
      ‖continuousValue p hρ q.1‖ < r :=
    (continuous_fst.tendsto' 0 0 rfl).eventually (eventually_norm_continuousValue_lt hρ hr)
  refine ⟨_, inter_mem hU' hVo, Z, hZ, fun ξ h hξh ↦ ⟨(hreg ξ h hξh.1).1, fun hsol hhZ φ ↦ ?_⟩⟩
  have hmem (z : ℝ × ℝ) := mem_ball_zero_iff.2 ((hreg ξ h hξh.1).1 z)
  obtain ⟨hNξ, hNξ'⟩ := hNx ξ h hξh.2
  obtain ⟨k, hk⟩ := (hreg ξ h hξh.1).2 (by
    filter_upwards [hsol, hNξ, ae_areaMeasure_mem hUm] with z h₁ h₂ hz
    rw [h₂, ← h₁, inv_sqrt_smul_fiberChartZerothOrder_add hecd _ (hKs z hz _ (hmem z)),
      add_assoc]) hhZ φ
  refine ⟨k, ?_⟩
  filter_upwards [hk, hNξ' k, ae_areaMeasure_mem hUm] with z h₁ h₂ hz
  rw [← h₁, h₂, fderiv_inv_sqrt_smul_fiberChartZerothOrder_add hecd _ (hKs z hz) (hmem z)
    (hG₁.differentiableAt z hz _ (hmem z)) ?_]
  · simp [add_assoc]
  · have hc := hω.contDiffOn_inverse_hamiltonianVectorField_supportedInCarrierMap (C := C) hUo hΦ hi
      hecd
    exact (((hc.contDiffAt (((isOpen_univ.prod hUo).prod isOpen_ball).mem_nhds
      (x := ((h, z), continuousValue p hρ ξ z)) ⟨⟨mem_univ _, hz⟩, hmem z⟩)).differentiableAt
        (by exact_mod_cast hm)).comp (continuousValue p hρ ξ z) (f := fun y : F ↦ ((h, z), y))
          (by fun_prop)).neg

end Transversality

end TauCeti.SmoothTwoForm
