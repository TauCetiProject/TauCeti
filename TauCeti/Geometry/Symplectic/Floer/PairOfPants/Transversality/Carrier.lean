/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Chart
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Existence
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Carrier

/-!
# Transversality near a Floer pair of pants over a fixed Banach space of perturbations

Let `(M, σ)` be a closed symplectic manifold and `(K, J)` smooth Floer data on the pair of pants
`S = ℂ ∖ {0, 1}`. A smooth embedding `e : M → V` in a finite-dimensional vector space and a compact
set `C ⊆ S × V` give a separable Banach space of perturbations of `K`: the forms `h(z, e x) ds`, for
`h` in the carrier `TauCeti.SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C` of the smooth functions
supported in `C`. They vanish near the punctures, so all perturbed data have the same asymptotic
Hamiltonians.

`exists_isNowhereDense_supportedInCarrier_forall_exists_linearization_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`, concerns a Floer pair of pants `u` of index at most `0`
for the data perturbed by some `h₀` in this space, such that the graph of `e ∘ u` meets the interior
of `C`. It says that for `h` near `h₀` outside a nowhere dense set, all solutions near `u` for the
data perturbed by `h` are regular. The space of perturbations does not depend on `u`, `h₀` or the
asymptotic orbits, and there are `e` and `C` for which the condition on the graph holds for every
map `u : S → M` (`TauCeti.exists_isSmoothEmbedding_compacts_forall_mem_interior`). So countably many
of these local statements can be combined by the Baire category theorem. In the theorem of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Parametric` the perturbations are more
localized, but lie in a finite-dimensional space that depends on `u`.

**Proof.** The data perturbed by `h₀` are smooth and agree with `(K, J)` high up in the ends, so
there is a chart along `u` with uniform coefficients in which the linearized operator is Fredholm of
index the index of `u` (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.exists_isFloerPairOfPantsChart`).
The theorem for general domains
(`exists_isNowhereDense_supportedInCarrier_forall_exists_linearization_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`) applies to these data and the perturbation `h - h₀`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (transversality) and Section 8.1 (perturbed
  pseudoholomorphic curves).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Function MeasureTheory Metric Module Set TopologicalSpace
  AlgebraicTopology HomotopyGroup TauCeti.ConformalSobolev TauCeti.Floer
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Distributions ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : M → V}
  {C : Compacts ((ℝ × ℝ) × V)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- Perturbing smooth data by a smooth function on `(ℝ × ℝ) × V`, pulled back along a smooth map
`e : M → V`, gives smooth data. -/
private theorem contMDiffAt_add_perturbationOfComponents
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (he : ContMDiff I 𝓘(ℝ, V) (⊤ : ℕ∞) e) (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) (z : ℝ × ℝ)
    (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ (K (equivRealProdCLM.symm z) x + perturbationOfComponents
        (fun z x ↦ h (z, e x)) 0 (equivRealProdCLM.symm z) x) v) (z, x) := by
  have hv : (fun z x ↦ (K (equivRealProdCLM.symm z) x + perturbationOfComponents
      (fun z x ↦ h (z, e x)) 0 (equivRealProdCLM.symm z) x) v) =
        fun z x ↦ K (equivRealProdCLM.symm z) x v + v.re * h (z, e x) := by
    ext z x
    simp
  rw [hv]
  exact (hK z hz x v).add (contMDiffAt_const.mul (h.contDiff.contMDiff.comp
    (contMDiff_fst.prodMk_space (he.comp contMDiff_snd))).contMDiffAt)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- The perturbations of the data by the functions supported in a compact set `C ⊆ S × V` agree
with the unperturbed data beyond a common height on the ends. -/
private theorem exists_forall_add_perturbationOfComponents_comp_eq
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hCS : (C : Set ((ℝ × ℝ) × V)) ⊆ thricePuncturedSphereReal ×ˢ univ) (e : M → V) :
    ∃ T₁ ≥ T₀, ∀ (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) q w y, T₁ ≤ q.endSign * (q.endCoord w).re →
      K w y + perturbationOfComponents (fun z x ↦ h (z, e x)) 0 w y =
        H q (q.endCoord w).im y • q.endAngularForm w := by
  obtain ⟨T₁, hT, hT₁⟩ := exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm hKH
    ((C.isCompact.image continuous_fst).prod isCompact_univ)
    (prod_mono (image_subset_iff.2 fun _ h ↦ (hCS h).1) subset_rfl)
  exact ⟨T₁, hT, fun h ↦ hT₁ (fun q ↦ h (q.1, e q.2)) fun q hq ↦
    h.zero_on_compl fun hqC ↦ hq ⟨⟨_, hqC, rfl⟩, mem_univ _⟩⟩

/-- **Local transversality for Floer pairs of pants over a fixed Banach space of perturbations.**
Let `(M, σ)` be a closed symplectic manifold, `F` a complex inner product space of the real
dimension of `M`, and `2 < p < ∞`. Let `K` and `J` be smooth Floer data on the pair of pants `S`,
equal beyond the height `T₀` on every end `q` to `H_q(t) dt` for smooth one-periodic Hamiltonians
`H_q` and, in the positive end chart, to `J_q(t)`, with `J` compatible with `σ`. Let `e : M → V` be
a smooth embedding in a normed space and `C ⊆ S × V` a compact set. For `h` in
the separable Banach carrier of the smooth functions supported in `C`, let
`K_h = K + h(z, e x) ds`.

Let `u` be a Floer pair of pants for the data `(K_{h₀}, J)`, with contractible asymptotic orbits
`x_q`, nondegenerate as fixed points of the time-one maps, of index
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`) at most `0`, such that `(z, e (u z))` is in the
interior of `C` for some `z ∈ S`.

Then there are a chart `Φ` along `u` with uniform coefficients for `(K_{h₀}, J)`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart`), a neighbourhood `U'` of `(0, h₀)` in the product
of `W^{1,p}_0(S, F)` and the carrier, and a nowhere dense subset `N` of the carrier with the
following property. For `(ξ, h) ∈ U'` the values of `ξ` lie in the ball of the chart, and if `ξ`
solves the Floer equation of the data `(K_h, J)` in the chart and `h ∉ N`, then the linearization of
this equation at `ξ` is onto: for every `φ ∈ Lᵖ` there is `k ∈ W^{1,p}_0(S, F)` with
`k_s + A(z, ξ) k_t + (∂_y A(z, ξ) k) ξ_t + ∂_y G_h(z, ξ) k = φ`, where `A` is the structure `J` in
the chart and `G_h` is the zeroth-order term of `(K_h, J)`, scaled by `ρ^(-1/2)` for the cylindrical
weight `ρ`.

The equations are stated almost everywhere, for the weak derivatives of `ξ` and `k` in the
orthonormal frame of the cylindrical metric. By
`TauCeti.SmoothTwoForm.IsFloerPairOfPantsChart.ae_equation_of_isFloerPairOfPants` they hold for the
Floer pairs of pants `z ↦ Φ z (ξ z)` of the data `(K_h, J)`. -/
theorem IsFloerPairOfPants.exists_isNowhereDense_supportedInCarrier_forall_exists_linearization_eq
    {h₀ : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C}
    (hu : IsFloerPairOfPants σ (fun w x ↦ K w x + perturbationOfComponents
      (fun z x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h₀ (z, e x)) 0 w x) J
      (fun q t ↦ (x q).val (q.endSign * t)) u)
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) (⊤ : ℕ∞) e)
    (hCS : (C : Set ((ℝ × ℝ) × V)) ⊆ thricePuncturedSphereReal ×ˢ univ)
    (hC : ∃ z ∈ thricePuncturedSphereReal, (z, e (u z)) ∈ interior (C : Set ((ℝ × ℝ) × V)))
    (hσ : σ.IsSymplectic)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hF : finrank ℝ F = finrank ℝ E)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Compatible (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) (hind : hu.index hσ hc hHs κ ≤ 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ),
      IsFloerPairOfPantsChart σ (fun w x ↦ K w x + perturbationOfComponents
        (fun z x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h₀ (z, e x)) 0 w x) J u Φ r ∧
      ∃ U' ∈ 𝓝 ((0, h₀) : ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p ×
        SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C),
      ∃ N : Set (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C), IsNowhereDense N ∧ ∀ ξ h, (ξ, h) ∈ U' →
        let v := continuousValue p hasBoundedGeometry_cylindricalWeight
        let μ := areaMeasure thricePuncturedSphereReal cylindricalWeight
        let A := fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ
        let G := fun z y ↦ (√(cylindricalWeight z))⁻¹ • σ.fiberChartZerothOrder
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1 +
            supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x))
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y
        let x := (ξ : Lp (F × F × F) p μ)
        (∀ z, ‖v ξ z‖ < r) ∧
          ((∀ᵐ z ∂μ, (x z).2.1 + A z (v ξ z) (x z).2.2 + G z (v ξ z) = 0) →
            h ∉ N → ∀ φ : Lp F p μ,
            ∃ k : ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p,
              ∀ᵐ z ∂μ, ((k : Lp (F × F × F) p μ) z).2.1 +
                A z (v ξ z) ((k : Lp (F × F × F) p μ) z).2.2 +
                fderiv ℝ (A z) (v ξ z) (v k z) (x z).2.2 +
                fderiv ℝ (G z) (v ξ z) (v k z) = φ z) := by
  set f : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C →L[ℝ] 𝓓_{C}((ℝ × ℝ) × V, ℝ) :=
    supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C
  set K₀ : ℂ → M → ℂ →L[ℝ] ℝ := fun w x ↦ K w x +
    perturbationOfComponents (fun z x ↦ f h₀ (z, e x)) 0 w x
  have hK₀s := contMDiffAt_add_perturbationOfComponents hK he.contMDiff (f h₀)
  obtain ⟨T₁, hT, hK₀H⟩ := exists_forall_add_perturbationOfComponents_comp_eq hKH hCS e
  obtain ⟨Φ, r, hΦ, hfred⟩ := hu.exists_isFloerPairOfPantsChart (F := F) hσ hc hF hK₀s
    (hK₀H (f h₀)) hH hHs hJ hJc (fun q s t x hs ↦ hJe q s t x (hT.trans hs)) hx κ
  refine ⟨Φ, r, hΦ, ?_⟩
  obtain ⟨cov, _, htor⟩ := exists_contMDiffCovariantDerivative_isTorsionFree I M
  obtain ⟨hD, hDind⟩ := hfred cov htor hp.le hpt
  have hslice (z : ℝ × ℝ) (y : M) : ContMDiffAt I (𝓘(ℝ, ℝ × ℝ).prod I) (⊤ : ℕ∞)
      (fun y : M ↦ (z, y)) y := contMDiffAt_const.prodMk contMDiffAt_id
  have hσ' := hσ.isNondegenerate
  obtain ⟨U', hU', N, hN, hreg⟩ :=
    hσ'.exists_isNowhereDense_supportedInCarrier_forall_exists_linearization_eq
      htor hasBoundedGeometry_cylindricalWeight he hCS (by
        obtain ⟨z, hz, hzC⟩ := hC
        exact ⟨z, hz, by rwa [hΦ.apply_zero z hz]⟩) hΦ.pos hΦ.isInvertible
      (fun z hz ↦ (contMDiffAt_mk_apply_of_contDiffOn_almostComplexInChartAt (n := 1)
        ((hJ _).of_le (by simp)) hz).mdifferentiableAt one_ne_zero)
      (fun z hz ↦ hσ'.mdifferentiableAt_hamiltonianVectorField_perturbation
        ((hK₀s z hz _ 1).of_le (by simp)))
      (fun z hz ↦ hσ'.mdifferentiableAt_hamiltonianVectorField_perturbation
        ((hK₀s z hz _ Complex.I).of_le (by simp)))
      (hΦ.floerOperator_eq_zero hu)
      hp hpt isConnected_thricePuncturedSphereReal.isPreconnected (m := 1) (hΦ.contMDiffOn.of_le
        (by simp)) (isUniformlyContDiffOn_one_iff.2 hΦ.isUniformlyC1On_structure)
      (isUniformlyContDiffOn_one_iff.2 hΦ.isUniformlyC1On_zerothOrder) hΦ.apply_I_smul
      (fun z hz y _ ↦ ((hK₀s z hz _ 1).comp _ (hslice z _)).mdifferentiableAt (by simp)) hD
      ((Int.toNat_eq_zero.2 (hDind.trans_le hind)).trans_lt one_pos)
  -- Translate from perturbations `h - h₀` of `K₀` to perturbations `h` of `K`.
  have hKs (h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
      (fun z x ↦ K₀ (equivRealProdCLM.symm z) x 1 + f (h - h₀) (z, e x)) =
        fun z x ↦ K (equivRealProdCLM.symm z) x 1 + f h (z, e x) := by
    ext z x
    simp [K₀]
  have hKt : (fun z x ↦ K₀ (equivRealProdCLM.symm z) x Complex.I) =
      fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I := by
    ext z x
    simp [K₀]
  refine ⟨(fun q ↦ (q.1, q.2 - h₀)) ⁻¹' U', ContinuousAt.preimage_mem_nhds (by fun_prop)
    (by simpa only [sub_self, Prod.mk_zero_zero] using hU'), Homeomorph.subRight h₀ ⁻¹' N, ?_,
    fun ξ h hξh ↦ ?_⟩
  · rw [IsNowhereDense, ← Homeomorph.preimage_closure, ← Homeomorph.preimage_interior, hN,
      preimage_empty]
  · have := hreg ξ (h - h₀) hξh
    rw [hKs h, hKt] at this
    exact this

end TauCeti.SmoothTwoForm
