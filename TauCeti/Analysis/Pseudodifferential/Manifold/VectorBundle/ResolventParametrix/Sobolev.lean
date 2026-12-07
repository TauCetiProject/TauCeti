/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix
public import TauCeti.LinearAlgebra.Complex.Complexification.Basis

/-!
# Seeley's resolvent parametrix on the Sobolev scale of a vector bundle

Let `P : Γ(V) → Γ(V)` be a real differential operator of order at most `2` on the smooth sections
of a real vector bundle `V` over a compact manifold `M` modelled on `ℝⁿ`, whose geometric principal
symbol is a negative scalar at every nonzero covector, such as an operator of Laplace type
`1 + ∇*∇`, acting on the sections of the complexification `ℂ ⊗ V` by complexification. Seeley's
resolvent parametrix of `P - z` is a sum over charts `eᵢ`, frames `tᵢ` of `V` and cutoffs of local
parametrices, `G(z) u = ∑ᵢ (the pullback through θᵢ of ψᵢ · Op(Bᵢ(z)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹)))`, with
`(P - z) G(z) = 1 + V(z)` on smooth sections and remainders `V(z)` gaining `N` orders, uniformly in
the spectral parameter `z` down to `z = 0`, in the namespace `TauCeti`:
`exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`.
The symbols `Bᵢ(z)` take values in the matrices on `ℂ^ι`, read in the frame `tᵢ` along a basis `b`
of the model fibre `F` and with the real and imaginary parts of a section taken separately. This
file extends these operators to the Sobolev spaces `H^r(M; ℂ ⊗ V)`, as chart quantizations on the
Sobolev scale of a complex vector bundle (`TauCeti.sectionChartSobolevQuantization`): the bundle
form of `TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add` for
functions.

**Complexified frames.** The sections of `ℂ ⊗ V` are read in a chart in two ways: through the real
frame `t` along `b`, with real and imaginary parts
(`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`,
`OpenPartialHomeomorph.sectionComplexCutoffPullback`), and through the complexified frame `t_ℂ`
along the complexified basis `b_ℂ` of `F_ℂ` (`Module.Basis.complexification`), as for any complex
bundle. The coordinates of `x + i y` along `b_ℂ` are `b*(x) + i b*(y)`, so the two readings agree:

* the reading through `ψ₀` of the cut-off coefficient `ρ b_k*(t_ℂ u)` is the `k`-th component of
  the reading of `u` in `ℂ^ι` when `ρ = 1` where it is read
  (`OpenPartialHomeomorph.cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification`);
* the pullback of `h : ℝⁿ → ℂ^ι` through `θ` is the combination of the cut-off frame sections
  `ρ t_ℂ⁻¹ b_l` with the coefficients `θ h_l` when `ρ = 1` on `e⁻¹(supp θ)`
  (`OpenPartialHomeomorph.sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection`).

A matrix symbol `A` on `ℂ^ι` is transported to `F_ℂ` by the coordinates along `b_ℂ`, and the
entries of the transported symbol along `b_ℂ` are those of `A`
(`TauCeti.sum_quantizeSchwartzValue_map_entryMap_complexification`). Hence the chart quantization on
the Sobolev scale of the transported symbols, through the complexified frames, is on smooth sections
the operator `u ↦ ∑ᵢ (the pullback through θᵢ of Op(Aᵢ) (ψ₀ᵢ · tᵢ(u ∘ eᵢ⁻¹)))` built from the real
frames (`TauCeti.sectionChartSobolevQuantization_map_toSectionChartSobolevSpace`).

**The parametrix on the Sobolev scale**, in the namespace `TauCeti`:
`exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`.
Read the Sobolev spaces through any chart and frame data whose cutoffs add up to `1`, with the basis
`b_ℂ`. Then Seeley's parametrix `G(z) : H^r(M; ℂ ⊗ V) → H^{r + 2}(M; ℂ ⊗ V)` and its remainder
`V(z) : H^r(M; ℂ ⊗ V) → H^{r + N}(M; ℂ ⊗ V)` satisfy `(P - z) G(z) = 1 + V(z)` for every real `r`,
by density of the smooth sections. The remainders are bounded uniformly in `z`, and `G(z)`, as an
operator `H^r(M; ℂ ⊗ V) → H^{r + 1}(M; ℂ ⊗ V)`, depends continuously on `z`. These are the
hypotheses on right parametrices of Balakrishnan's formula for the negative powers of the
realization of an elliptic operator on a Hermitian bundle, in the namespace
`TauCeti.IsSectionClassicalElliptic`: `exists_negPow_eq_integral_sub_of_sub_smul_eq_add`.

## Main results

* `OpenPartialHomeomorph.cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification`,
  `OpenPartialHomeomorph.sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection`: the
  readings and pullbacks of sections of `ℂ ⊗ V` in the real frames, in terms of the complexified
  frames.
* `TauCeti.sectionChartSobolevQuantization_map_toSectionChartSobolevSpace`: the chart quantization
  on the Sobolev scale of transported matrix symbols, on smooth sections of `ℂ ⊗ V`.
* Seeley's resolvent parametrix on the Sobolev scale of `ℂ ⊗ V`, in the namespace `TauCeti`:
  `exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§9–11 (the resolvent parametrix and the complex powers).
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace OpenPartialHomeomorph TauCeti
open scoped ContDiff Manifold Topology Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

/-- The isomorphism `ℂ^ι ≃ F_ℂ` of the coordinates along the complexified basis `b`. -/
local notation "𝔟" => b.complexification.equivFunL.symm

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr 𝔟 𝔟 :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

/-! ### Frame coefficients of sections of `ℂ ⊗ V` -/

namespace OpenPartialHomeomorph

section Frame

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
  (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.complexification.baseSet)

omit [T2Space M] [FiniteDimensional ℝ F] in
/-- In the complexified frame, the real part of the coordinates of a vector of `ℂ ⊗ Vₓ` is the
coordinate of its real part. -/
private theorem re_continuousLinearMapAt_complexification {x : M} (hx : x ∈ t.baseSet)
    (w : ℂ ⊗[ℝ] V x) :
    (t.complexification.continuousLinearMapAt ℂ x w).re =
      t.continuousLinearMapAt ℝ x (realPart (V x) w) := by
  simp [Trivialization.continuousLinearMapAt_apply, hx]

omit [T2Space M] [FiniteDimensional ℝ F] in
/-- In the complexified frame, the imaginary part of the coordinates of a vector of `ℂ ⊗ Vₓ` is
the coordinate of its imaginary part. -/
private theorem im_continuousLinearMapAt_complexification {x : M} (hx : x ∈ t.baseSet)
    (w : ℂ ⊗[ℝ] V x) :
    (t.complexification.continuousLinearMapAt ℂ x w).im =
      t.continuousLinearMapAt ℝ x (imaginaryPart (V x) w) := by
  simp [Trivialization.continuousLinearMapAt_apply, hx]

omit [T2Space M] in
/-- **Readings of frame coefficients.** If `ρ = 1` on `e⁻¹(supp ψ₀)`, the reading through `ψ₀`
of the cut-off coefficient `ρ b_k*(t_ℂ u)` of a section `u` of `ℂ ⊗ V` along the complexified
basis is the `k`-th component of the reading `ψ₀ · t(u ∘ e⁻¹)` of `u` in `ℂ^ι`. -/
theorem cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification
    (ψ₀ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hρψ₀ : ∀ y ∈ tsupport ψ₀, ρ (e.symm y) = 1)
    (u : Γℂ) (k : ι) :
    e.cutoffPushforwardSchwartz he ψ₀ (t.complexification.cutoffFrameCoeff ρ hρ
        (b.complexification.coord k).toContinuousLinearMap u) =
      (e.sectionComplexCutoffPushforwardSchwartz he t ht b ψ₀ u).postcompCLM
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) k) := by
  ext y
  simp only [cutoffPushforwardSchwartz_apply, Trivialization.cutoffFrameCoeff_apply,
    SchwartzMap.postcompCLM_apply, ContinuousLinearMap.proj_apply,
    sectionComplexCutoffPushforwardSchwartz_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.complexification_coord_apply]
  by_cases hψ : ψ₀ y = 0
  · simp [hψ]
  have hy : e.symm y ∈ t.baseSet := ht (e.map_target (ψ₀.tsupport_subset (subset_tsupport _ hψ)))
  rw [hρψ₀ y (subset_tsupport _ hψ), re_continuousLinearMapAt_complexification t hy,
    im_continuousLinearMapAt_complexification t hy]
  simp only [Complex.real_smul, Complex.ofReal_one, one_mul, Complex.ofReal_mul]
  ring

omit [FiniteDimensional ℝ F] in
/-- **Frame sections of `ℂ ⊗ V`.** If `ρ = 1` on `e⁻¹(supp θ)`, the pullback through `θ` of a
smooth function `h : ℝⁿ → ℂ^ι` is, at a point `x` of the chart source, the combination
`∑ₗ θ(e x) h_l(e x) ρ(x) t_ℂ⁻¹ b_l` of the cut-off frame sections along the complexified basis. -/
theorem sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hρθ : ∀ y ∈ tsupport θ, ρ (e.symm y) = 1)
    (h : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ι → ℂ), ι → ℂ⟯) {x : M}
    (hx : x ∈ e.source) :
    e.sectionComplexCutoffPullback he t ht b θ h x =
      ∑ l, ((θ (e x) : ℂ) * h (e x) l) •
        t.complexification.cutoffFrameSection ρ hρ (b.complexification l) x := by
  have hxt : x ∈ t.baseSet := ht hx
  have hxt' : x ∈ t.complexification.baseSet := by simpa using hxt
  by_cases hθ : θ (e x) = 0
  · have h0 : e.sectionComplexCutoffPullback he t ht b θ h x = 0 := by
      refine complexification_ext ?_ ?_
      · rw [realPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx]
        rw [hθ]
        simp
      · rw [imaginaryPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx, hθ]
        simp
    simp [h0, hθ]
  have hρx : ρ x = 1 := by simpa [e.left_inv hx] using hρθ (e x) (subset_tsupport _ hθ)
  refine (t.complexification.continuousLinearEquivAt ℂ x hxt').injective ?_
  simp only [Trivialization.coe_continuousLinearEquivAt_eq, map_sum, map_smul,
    Trivialization.cutoffFrameSection_apply_eq_symmL _ _ _ _ hxt',
    Trivialization.continuousLinearMapAt_symmL _ hxt', hρx, Complex.ofReal_one, one_smul,
    Module.Basis.complexification_apply]
  ext
  · rw [re_continuousLinearMapAt_complexification t hxt,
      realPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx,
      Trivialization.continuousLinearMapAt_symmL t hxt]
    rw [← Complexification.reLm_apply, map_sum]
    simp [Complexification.smul_re]
  · rw [im_continuousLinearMapAt_complexification t hxt,
      imaginaryPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx,
      Trivialization.continuousLinearMapAt_symmL t hxt]
    rw [← Complexification.imLm_apply, map_sum]
    simp [Complexification.smul_im]

end Frame

end OpenPartialHomeomorph

namespace TauCeti

/-! ### Entries of transported symbols -/

omit [T2Space M] in
/-- The scalar quantizations of the entries along the complexified basis of a matrix symbol
transported to `F_ℂ`, applied to the components of `f`, add up to the components of the
quantization of the matrix symbol on `f`. -/
theorem sum_quantizeSchwartzValue_map_entryMap_complexification {m : ℝ}
    (A : Symbol n (ι → ℂ) (ι → ℂ) m) (f : 𝓢(CoordinateSpace n, ι → ℂ)) (y : CoordinateSpace n)
    (l : ι) :
    ∑ k, quantizeSchwartzValue ((A.map Φ).map (Symbol.entryMap
        (b.complexification.coord l).toContinuousLinearMap (b.complexification k))).coefficient
      (f.postcompCLM (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) k)) y =
      quantizeSchwartzValue A.coefficient f y l := by
  classical
  have hf (k : ι) : f.postcompCLM (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) k) =
      (f.postcompCLM (𝔟 : (ι → ℂ) →L[ℂ] Complexification F)).postcompCLM
        (b.complexification.coord k).toContinuousLinearMap := by
    ext z
    simp [Finsupp.single_apply, apply_ite Complex.ofReal]
  simp only [hf]
  rw [← Symbol.apply_quantizeSchwartzValue_eq_sum, Symbol.coefficient_map_arrowCongr,
    quantizeSchwartzValue_arrowCongr]
  simp [Finsupp.single_apply, apply_ite Complex.ofReal]

/-! ### Chart quantizations of transported symbols on smooth sections -/

section Smooth

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : γ → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  (ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)

/-- **Chart quantizations of matrix symbols on the sections of `ℂ ⊗ V`.** Read `H^r(M; ℂ ⊗ V)`
through chart and frame data whose cutoffs add up to `1`. Let `Aᵢ` be symbols with values in
matrices `ℂ^ι → ℂ^ι` and compact spatial support in charts `eᵢ`, over whose sources `V` has frames
`tᵢ`, and let `ρᵢ` be supported in the base set of `tᵢ` and equal to `1` on `eᵢ⁻¹(supp θᵢ)` and
`eᵢ⁻¹(supp ψ₀ᵢ)`. Transported to `F_ℂ` by the coordinates along the complexified basis `b`, their
chart quantization on the Sobolev scale through `θᵢ`, `ψ₀ᵢ` and the complexified frames sends a
smooth section `u` of `ℂ ⊗ V` to the sum over `i` of the pullbacks through `θᵢ` of
`Op(Aᵢ) (ψ₀ᵢ · tᵢ(u ∘ eᵢ⁻¹))`, read with the real frames `tᵢ`
(`OpenPartialHomeomorph.sectionComplexCutoffPullback`). -/
theorem sectionChartSobolevQuantization_map_toSectionChartSobolevSpace
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    (θ ψ₀ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1)
    (hρψ₀ : ∀ i, ∀ y ∈ tsupport (ψ₀ i), ρ i ((e i).symm y) = 1) {m : ℝ}
    (A : γ → Symbol n (ι → ℂ) (ι → ℂ) m) (hA : ∀ i, (A i).HasCompactSpatialSupport) (r : ℝ)
    (u : Γℂ) :
    sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ ψ₀
        (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ (A i).map Φ) (fun i ↦ (hA i).map Φ) r
        (toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification r u) =
      toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (r - m)
        (∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
          (ContMDiffMap.ofContDiff (quantizeSchwartzValue (A i).coefficient
            ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (ψ₀ i) u))
            (Symbol.contDiff_quantizeSchwartzValue _ _))) := by
  rw [sectionChartSobolevQuantization_toSectionChartSobolevSpace he₀ t₀ hρ₀ b.complexification he₀
    φ₀ t₀ ρ₀ hρ₀ b.complexification
    he θ ψ₀ _ ρ _ _ ρ _ hφ₀ hρ₀φ₀]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext x
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ (e i).source
  · rw [sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection b (he i) (t i) (ht i)
      (ρ i) (Trivialization.subset_baseSet_complexification t hρ i) (θ i) (hρθ i) _ hx]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [complexCutoffPullback_apply_of_mem _ _ _ hx, ContMDiffMap.coe_ofContDiff,
      cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification b (he i) (t i) (ht i) (ρ i)
        (Trivialization.subset_baseSet_complexification t hρ i) (ψ₀ i) (hρψ₀ i), ← Finset.sum_smul,
      ← Finset.mul_sum,
      sum_quantizeSchwartzValue_map_entryMap_complexification, Complex.real_smul]
  · simp [complexCutoffPullback_apply_of_notMem _ _ _ hx,
      sectionComplexCutoffPullback_apply_of_notMem _ _ _ _ _ _ hx]

end Smooth

/-! ### Seeley's resolvent parametrix on the Sobolev scale -/

section Parametrix

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2} [DecidableEq ι]

omit [DecidableEq ι] in
/-- **From smooth sections to the Sobolev scale.** An identity `P ∘ G - z G = 1 + V` between
operators on the smooth sections of `ℂ ⊗ V`, with `G` and `V` sums over charts of pullbacks of
quantizations of symbols `Qᵢ` of order `-2` and `Tᵢ` of order `-N` and `P` the complexification of
a real differential operator, holds between their extensions to `H^r(M; ℂ ⊗ V)` for every real
`r`. -/
private theorem sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {N : ℕ}
    {Q : γ → Symbol n (ι → ℂ) (ι → ℂ) (0 + -2)} (hQ : ∀ i, (Q i).HasCompactSpatialSupport)
    {T : γ → Symbol n (ι → ℂ) (ι → ℂ) (-N)} (hT : ∀ i, (T i).HasCompactSpatialSupport) {z : ℂ}
    (h : ∀ u : Γℂ,
      ContMDiffSection.complexifyLinearMap P.val (∑ i, (e i).sectionComplexCutoffPullback (he i)
        (t i) (ht i) b (θ i) (ContMDiffMap.ofContDiff (quantizeSchwartzValue (Q i).coefficient
          ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) -
        z • ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
          (ContMDiffMap.ofContDiff (quantizeSchwartzValue (Q i).coefficient
            ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
            (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      u + ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i).coefficient
          ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (ψ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) (r : ℝ) :
    sectionChartSobolevExtension he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification (ContMDiffSection.complexifyLinearMap P.val) (r - (0 + -2)) r ∘L
        sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
          b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q i).map Φ)
          (fun i ↦ (hQ i).map Φ) r -
      z • (sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (by norm_num) ∘L
        sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
          b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q i).map Φ)
          (fun i ↦ (hQ i).map Φ) r) =
    1 + sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (by simp) ∘L
      sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ ψ (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (T i).map Φ)
        (fun i ↦ (hT i).map Φ) r := by
  -- `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)` and on `eᵢ⁻¹(supp φᵢ)`, which lie in `eᵢ⁻¹(supp θᵢ)`.
  have hρψ (i : γ) (y : CoordinateSpace n) (hy : y ∈ tsupport (ψ i)) : ρ i ((e i).symm y) = 1 :=
    hρθ i y (subset_tsupport _ (by rw [Function.mem_support, hθψ i y hy]; exact one_ne_zero))
  have hρφ (i : γ) (y : CoordinateSpace n) (hy : y ∈ tsupport (φ i)) : ρ i ((e i).symm y) = 1 :=
    hρψ i y (subset_tsupport _ (by
      rw [Function.mem_support, (hφψ i).self_of_nhdsSet y hy]
      exact one_ne_zero))
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self]
  rw [sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he₀ hρ₀ he t ht ρ hρ hφ₀
      hρ₀φ₀ θ φ hρθ hρφ Q hQ,
    sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he₀ hρ₀ he t ht ρ hρ hφ₀
      hρ₀φ₀ θ ψ hρθ hρψ T hT,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hφ₀ hρ₀φ₀ (by norm_num)]
  simp only [LinearMap.rangeClosureMap_toRangeClosure]
  rw [← map_smul, ← map_sub, h u, map_add]

open ParameterSymbol in
/-- **Seeley's resolvent parametrix on the Sobolev scale of a vector bundle.** Let `P` be a real
differential operator of order at most `2` on the smooth sections of `V` whose geometric principal
symbol is a negative scalar at every nonzero covector, as for an operator of Laplace type such as
`1 + ∇*∇`, and let it act on the sections of `ℂ ⊗ V` by complexification. Let `φᵢ` be cutoffs in
charts `eᵢ`, over whose sources `V` has frames `tᵢ`, whose readings on `M` add up to `1`, `ψᵢ`, `θᵢ`
cutoffs as in the Seeley parametrix on smooth sections (in the namespace `TauCeti`,
`exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`),
`b` a basis of the model fibre, and `ρᵢ` functions supported in the base sets of the `tᵢ` and equal
to `1` on `eᵢ⁻¹(supp θᵢ)`. Read the Sobolev spaces `H^r(M; ℂ ⊗ V)` through any chart and frame data
whose cutoffs add up to `1`, with the complexified basis `b_ℂ`. On every open set `Λ` of spectral
parameters in a half plane `Re z ≤ r₀` as there, and for every `N ≥ 1`, let `Qᵢ(z)` be the symbols
`ψᵢ Bₙ,ᵢ(z)` of the local Seeley parametrices and `G(z) : H^r(M; ℂ ⊗ V) → H^{r + 2}(M; ℂ ⊗ V)`
their chart quantization through the `φᵢ`, the `θᵢ` and the complexified frames
(`TauCeti.sectionChartSobolevQuantization`), the matrices on `ℂ^ι` acting on the model fibre
`F_ℂ` through the coordinates along `b_ℂ`. Then there are symbols `Tᵢ(z)` of order `-N` with
compact spatial support such that, with `V(z) : H^r(M; ℂ ⊗ V) → H^{r + N}(M; ℂ ⊗ V)` their chart
quantization through the `ψᵢ` and `θᵢ`, for every real `r`:

* `(P - z) G(z) = 1 + V(z)` for `z ∈ Λ`, where `P : H^{r + 2}(M; ℂ ⊗ V) → H^r(M; ℂ ⊗ V)` is the
  extension of `P`;
* the operators `V(z)` are bounded uniformly in `z ∈ Λ`;
* `G(z)`, as an operator `H^r(M; ℂ ⊗ V) → H^{r + 1}(M; ℂ ⊗ V)`, depends continuously on `z ∈ Λ`.

The local operators of Laplace type whose parametrices are used are the same for all `N`. This is
the bundle form of the parametrix on the Sobolev scale of functions, in the namespace `TauCeti`:
`exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`. -/
theorem exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : γ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic,
          ∀ {N : ℕ}, N ≠ 0 →
          ∃ (Q : ℂ → γ → Symbol n (ι → ℂ) (ι → ℂ) (0 + -2))
            (hQ : ∀ z i, (Q z i).HasCompactSpatialSupport)
            (T : ℂ → γ → Symbol n (ι → ℂ) (ι → ℂ) (-N))
            (hT : ∀ z i, (T z i).HasCompactSpatialSupport),
          (∀ z i, Q z i = ((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
            ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
              (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z) ∧
          (∀ r : ℝ, ∃ C, ∀ z ∈ Λ,
            ‖sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
              b.complexification he θ ψ (fun i ↦ (t i).complexification) ρ
              (Trivialization.subset_baseSet_complexification t hρ)
              (fun i ↦ (t i).complexification) ρ
              (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (T z i).map Φ)
              (fun i ↦ (hT z i).map Φ) r‖ ≤ C) ∧
          (∀ r : ℝ, ContinuousOn (fun z ↦
            sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
                (by norm_num : r - -1 ≤ r - (0 + -2)) ∘L
              sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q z i).map Φ)
                (fun i ↦ (hQ z i).map Φ) r) Λ) ∧
          ∀ r : ℝ, ∀ z ∈ Λ,
            sectionChartSobolevExtension he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
                b.complexification (ContMDiffSection.complexifyLinearMap P.val) (r - (0 + -2)) r ∘L
                sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                  hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ)
                  (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q z i).map Φ)
                  (fun i ↦ (hQ z i).map Φ) r -
              z • (sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
                  (by norm_num) ∘L
                sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                  hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ)
                  (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q z i).map Φ)
                  (fun i ↦ (hQ z i).map Φ) r) =
            1 + sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (by simp) ∘L
              sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                hρ₀ b.complexification he θ ψ (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (T z i).map Φ)
                (fun i ↦ (hT z i).map Φ) r := by
  obtain ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq
      b hP he t ht hφ hφψ hθψ
  refine ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ ↦ ?_⟩
  obtain ⟨he', hR⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', fun {N} hN ↦ ?_⟩
  obtain ⟨T, hTψ, hTb, hT⟩ := hR hN
  set B : γ → ParameterSymbol n Λ (ι → ℂ) (ι → ℂ) (0 + -2) := fun i ↦
    (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
      ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
        (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N) with hB
  -- The supports of the `ψᵢ` are compact, so symbols vanishing at the positions outside them have
  -- compact spatial support.
  set Kψ : γ → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hcs {k : ℝ} (i : γ) {a : Symbol n (ι → ℂ) (ι → ℂ) k}
      (ha : ∀ x ∉ tsupport (ψ i), ∀ ξ, a.coefficient (x, ξ) = 0) : a.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (Kψ i).isCompact, ha⟩
  -- The symbols of `Bᵢ` vanish at the positions outside the support of `ψᵢ`.
  have hBψ (i : γ) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : ((B i).toSymbol z).coefficient (x, ξ) = 0 := by
    by_cases hz : z ∈ Λ
    · simp [hB, hz, image_eq_zero_of_notMem_tsupport hx]
    · simp [(B i).toSymbol_of_notMem hz]
  have hQ (z : ℂ) (i : γ) : ((B i).toSymbol z).HasCompactSpatialSupport := hcs i (hBψ i z)
  -- Outside `Λ` the remainder symbols are replaced by `0`, so that they always have compact
  -- spatial support.
  classical
  set T' : ℂ → γ → Symbol n (ι → ℂ) (ι → ℂ) (-N) := fun z i ↦ if z ∈ Λ then T i z else 0
    with hT'
  have hT'ψ (i : γ) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : (T' z i).coefficient (x, ξ) = 0 := by
    by_cases hz : z ∈ Λ <;> simp [hT', hz, hTψ i z, hx]
  have hTc (z : ℂ) (i : γ) : (T' z i).HasCompactSpatialSupport := hcs i (hT'ψ i z)
  refine ⟨fun z i ↦ (B i).toSymbol z, hQ, T', hTc, fun z i ↦ rfl, fun r ↦ ?_, fun r ↦ ?_,
    fun r z hz ↦ ?_⟩
  · -- The operators `Op(Tᵢ(z))` are bounded uniformly in `z ∈ Λ`, by the seminorms of `Tᵢ(z)`.
    refine exists_forall_norm_sectionChartSobolevQuantization_map_le he₀ φ₀ t₀ ρ₀ hρ₀
      b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ ψ _ ρ _ _ ρ _ Φ hTc Kψ
      (fun z _ i ↦ hT'ψ i z) (fun i β ↦ ?_) r
    obtain ⟨C, hC⟩ := hTb i (Kψ i) β []
    exact ⟨C, by
      rintro _ ⟨z, hz, rfl⟩
      simpa only [hT', ite_eq_left (show z ∈ Λ from hz)] using hC ⟨⟨z, hz⟩, rfl⟩⟩
  · exact
      continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_map_toSymbol
      he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ _ ρ _ _ ρ _ Φ B
      (by norm_num) hQ Kψ hBψ r
  · -- On smooth sections this is the parametrix identity on `M`.
    have hTz : T' z = fun i ↦ T i z := funext fun i ↦ by simp [hT', hz]
    simp only [hTz]
    exact sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add b he₀
      hρ₀ he ht hρ hφ₀ hρ₀φ₀ hφψ hθψ hρθ (hQ z) (fun i ↦ hcs i (hTψ i z hz)) (hT z hz) r

end Parametrix

end TauCeti
