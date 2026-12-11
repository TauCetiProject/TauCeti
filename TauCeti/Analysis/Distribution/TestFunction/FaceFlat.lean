/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Analysis.Distribution.TestFunction.WeightedENorm
public import TauCeti.Analysis.Normed.Module.Exhaustion

/-!
# Face-flat separable Banach carriers of smooth functions

Perturbations used for transversality on moduli spaces with corners must not disturb the true
faces, where the perturbation data is already fixed: they have to vanish there to all orders, at a
rate controlled by weights that blow up at the faces. This file constructs a separable Banach space
of such perturbations, in the manner of Floer's space `C_ε`, for `C^n` functions supported in a
compact set `K` of a normed space `E`, with the free interior an open set `U` whose complement
contains the faces.

**Weighted extended norms.** The carrier is controlled by the weighted extended norms
`f.weightedENorm W j = ⨆ x, W x * ‖∇ʲ f x‖ₑ` of
`TauCeti.Analysis.Distribution.TestFunction.WeightedENorm`, for weights `W : E → ℝ≥0∞` that may
take the value `∞`. Typical weights are the collar weights `G x * x₁⁻ᵐ ⋯ xₖ⁻ᵐ` of a product collar,
with `G ≥ 1` locally bounded, and the face-distance weights `x ↦ (infEDist x Uᶜ)⁻¹ ^ m`, infinite on
the faces. For `j ≤ n`, finiteness of the weighted extended norm for a weight infinite at `x`
forces the `j`-th derivative to vanish at `x`, and finiteness for the weight `ρ⁻ᵐ` makes it
`O(ρᵐ)`.

**The carrier.** Fix a sequence of weights `W i`, each bounded on every compact subset of `U`; the
face-distance weights qualify, by `IsCompact.exists_forall_inv_infEDist_le` and
`pow_le_pow_left₀`. The testing
elements (`TauCeti.faceFlatTest`) are dense sequences of the spaces `𝓓^{n}_{K_k}(E, F)` of
functions supported in the compact sets `K_k = K ∩ TauCeti.filledExhaustion U k` of points at
distance at least `(k + 1)⁻¹` from the faces (`TauCeti.faceFlatCompact`), which vanish on their
own neighbourhoods of the faces and together reach every compact subset of `U ∩ K`. Every weighted
extended norm of a testing element is finite. The weighted synthesis of
`TauCeti.Analysis.LocallyConvex.WeightedSynthesis`, with bounds dominating both the defining
seminorms of `𝓓^{n}_{K}(E, F)` and the weighted extended norms `f.weightedENorm (W i) j` of the
weights `W i` bounded on the compact subsets of `U` (an infinite weighted extended norm contributes
`0`), gives the separable Banach space `TauCeti.FaceFlatCarrier E F n K U W` with a continuous
injective linear map into `𝓓^{n}_{K}(E, F)` (`TauCeti.faceFlatCarrierMap_injective`). Lower
semicontinuity carries the bounds on the testing elements to the carrier:

* every weighted extended norm `f.weightedENorm (W i) j` is bounded on the carrier by a multiple of
  its norm (`TauCeti.exists_weightedENorm_faceFlatCarrierMap_le`), and so is every pointwise
  weighted bound `W i y * ‖∇ʲ f y‖ₑ`
  (`TauCeti.exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le`), as is every defining seminorm
  (`TauCeti.exists_seminorm_faceFlatCarrierMap_le`);
* so the elements of the carrier are flat on the faces: their derivatives of every order `j ≤ n`
  vanish wherever one of the weights is infinite, as the face-distance weights are on the faces
  (`TauCeti.iteratedFDeriv_faceFlatCarrierMap_eq_zero`), and are `O(ρᵐ)` when one of the weights
  dominates `ρ⁻ᵐ` (`TauCeti.exists_eNorm_iteratedFDeriv_faceFlatCarrierMap_le`);
* every function of `𝓓^{n}_{K}(E, F)` supported in `U` is a limit of elements of the carrier
  (`TauCeti.mem_closure_range_faceFlatCarrierMap`).

The weights are arbitrary beyond their local boundedness on `U`, so that weights produced by
gluing estimates on collars, extended to the whole space as `1 + ϑ (G - 1)` by a cut-off `ϑ`, can
be included alongside the face-distance weights.

## Main definitions

* `TauCeti.FaceFlatCarrier E F n K U W`: the separable Banach carrier of `C^n` functions, flat on
  the faces for the weights `W i` bounded on the compact subsets of `U`.
* `TauCeti.faceFlatCarrierMap E F n K U W`: its continuous injective linear map into
  `𝓓^{n}_{K}(E, F)`.

## Main results

* `TauCeti.exists_weightedENorm_faceFlatCarrierMap_le`,
  `TauCeti.exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le`: the weighted extended norms,
  and so the pointwise weighted bounds, are bounded on the carrier.
* `TauCeti.iteratedFDeriv_faceFlatCarrierMap_eq_zero`,
  `TauCeti.exists_eNorm_iteratedFDeriv_faceFlatCarrierMap_le`: face flatness of the carrier.
* `TauCeti.mem_closure_range_faceFlatCarrierMap`: the carrier approximates every function
  supported in the free interior.

## References

* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775–813, Section 5 (the space `C_ε` of smooth perturbations).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.2.
-/

public section

open Metric Set TopologicalSpace
open scoped Distributions NNReal ENNReal

namespace TauCeti

section Compact

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The compact set `K ∩ TauCeti.filledExhaustion U k` of the points of `K` of norm at most `k + 1`
at distance at least `(k + 1)⁻¹` from the faces `Uᶜ`. These compact sets exhaust the compact
subsets of `U ∩ K` when `U` is open (`TauCeti.exists_subset_faceFlatCompact`). -/
noncomputable def faceFlatCompact (K : Compacts E) (U : Set E) (k : ℕ) : Compacts E :=
  ⟨(K : Set E) ∩ filledExhaustion U k, K.isCompact.inter_right (isClosed_filledExhaustion U k)⟩

variable {K : Compacts E} {U : Set E}

@[simp]
theorem coe_faceFlatCompact (K : Compacts E) (U : Set E) (k : ℕ) :
    (faceFlatCompact K U k : Set E) = (K : Set E) ∩ filledExhaustion U k := (rfl)

theorem faceFlatCompact_le (k : ℕ) : faceFlatCompact K U k ≤ K :=
  SetLike.coe_subset_coe.1 inter_subset_left

theorem faceFlatCompact_subset (k : ℕ) : (faceFlatCompact K U k : Set E) ⊆ U :=
  inter_subset_right.trans (filledExhaustion_subset U k)

/-- A compact subset of `K` inside the open set `U` lies inside one of the compact sets
`TauCeti.faceFlatCompact K U k`. -/
theorem exists_subset_faceFlatCompact (hU : IsOpen U) {L : Set E} (hL : IsCompact L)
    (hLU : L ⊆ U) (hLK : L ⊆ K) : ∃ k, L ⊆ faceFlatCompact K U k := by
  obtain ⟨k, hk⟩ := hU.exists_subset_filledExhaustion hL hLU
  exact ⟨k, subset_inter hLK hk⟩

end Compact

section Test

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [SecondCountableTopology F] (n : ℕ∞) (K : Compacts E) (U : Set E)
  (W : ℕ → E → ℝ≥0∞)

/-- The testing elements of the face-flat carrier: for `(k, μ) = Nat.unpair ν`, the `μ`-th term of
the dense sequence of the functions supported in `TauCeti.faceFlatCompact K U k`, viewed in
`𝓓^{n}_{K}(E, F)`. Each is supported at a positive distance from the faces `Uᶜ`. -/
noncomputable def faceFlatTest (ν : ℕ) : 𝓓^{n}_{K}(E, F) :=
  ContDiffMapSupportedIn.monoCLM ℝ
    (denseSeq 𝓓^{n}_{faceFlatCompact K U ν.unpair.1}(E, F) ν.unpair.2)

/-- The bounds on the testing elements in the weighted synthesis of the face-flat carrier: the
larger of the `m`-th defining seminorm of `𝓓^{n}_{K}(E, F)` and the weighted extended norm of the
weight `W i` and order `j`, for `(i, j) = Nat.unpair m`. A weighted extended norm that is infinite
contributes `0`; none is infinite when `W i` is bounded on the compact subsets of `U`
(`TauCeti.weightedENorm_faceFlatTest_le`). -/
noncomputable def faceFlatBound (m ν : ℕ) : ℝ≥0 :=
  max (ContDiffMapSupportedIn.seminorm ℝ E F n K m (faceFlatTest E F n K U ν)).toNNReal
    ((faceFlatTest E F n K U ν).weightedENorm (W m.unpair.1) m.unpair.2).toNNReal

theorem seminorm_faceFlatTest_le (m ν : ℕ) :
    ContDiffMapSupportedIn.seminorm ℝ E F n K m (faceFlatTest E F n K U ν) ≤
      faceFlatBound E F n K U W m ν :=
  (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_max_left _ _))

variable {E F n K U W}

theorem faceFlatTest_pair (k μ : ℕ) :
    faceFlatTest E F n K U (Nat.pair k μ) =
      ContDiffMapSupportedIn.monoCLM ℝ (denseSeq 𝓓^{n}_{faceFlatCompact K U k}(E, F) μ) := by
  -- `rw [Nat.unpair_pair]` cannot be used: `(Nat.pair k μ).unpair.1` also occurs in the type
  -- `𝓓^{n}_{faceFlatCompact K U _}(E, F)` of the dense sequence, so the rewrite motive is not
  -- type correct. Instead, generalise the pair and substitute it.
  unfold faceFlatTest
  have key : ∀ p : ℕ × ℕ, p = (k, μ) →
      (ContDiffMapSupportedIn.monoCLM ℝ (denseSeq 𝓓^{n}_{faceFlatCompact K U p.1}(E, F) p.2) :
        𝓓^{n}_{K}(E, F)) =
      ContDiffMapSupportedIn.monoCLM ℝ (denseSeq 𝓓^{n}_{faceFlatCompact K U k}(E, F) μ) := by
    rintro _ rfl
    rfl
  exact key _ (Nat.unpair_pair k μ)

theorem coe_faceFlatTest (ν : ℕ) : (faceFlatTest E F n K U ν : E → F) =
    denseSeq 𝓓^{n}_{faceFlatCompact K U ν.unpair.1}(E, F) ν.unpair.2 := by
  simp [faceFlatTest, ContDiffMapSupportedIn.monoCLM_apply, faceFlatCompact_le]

theorem tsupport_faceFlatTest_subset (ν : ℕ) :
    tsupport (faceFlatTest E F n K U ν) ⊆ faceFlatCompact K U ν.unpair.1 := by
  rw [coe_faceFlatTest]
  exact ContDiffMapSupportedIn.tsupport_subset _

/-- If the weight `W i` is bounded on each compact subset of `U`, its weighted extended norms of the
testing elements are finite, hence bounded by the corresponding bounds of the testing elements. -/
theorem weightedENorm_faceFlatTest_le {i : ℕ}
    (hW : ∀ L, IsCompact L → L ⊆ U → ∃ C : ℝ≥0, ∀ x ∈ L, W i x ≤ C) (j ν : ℕ) :
    (faceFlatTest E F n K U ν).weightedENorm (W i) j ≤
      faceFlatBound E F n K U W (Nat.pair i j) ν := by
  obtain ⟨C, hC⟩ := hW _ (faceFlatCompact K U ν.unpair.1).isCompact (faceFlatCompact_subset _)
  have hfin : (faceFlatTest E F n K U ν).weightedENorm (W i) j ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top])
      (ContDiffMapSupportedIn.weightedENorm_le_of_tsupport_subset
        (tsupport_faceFlatTest_subset ν) hC j)
  rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe, faceFlatBound, Nat.unpair_pair]
  exact le_max_right _ _

end Test

section Carrier

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F] (n : ℕ∞) (K : Compacts E)
  (U : Set E) (W : ℕ → E → ℝ≥0∞)

/-- **The face-flat carrier.** The separable Banach space of `C^n` functions supported in `K`
obtained by weighted synthesis (`TauCeti.SynthesisCarrier`) from the testing elements
`TauCeti.faceFlatTest`, dense sequences of the functions supported at a positive distance from
the faces `Uᶜ`, with bounds dominating the defining seminorms of `𝓓^{n}_{K}(E, F)` and, for each
weight `W i` bounded on the compact subsets of `U` and each order `j`, the weighted suprema
`f.weightedENorm (W i) j` (`TauCeti.weightedENorm_faceFlatTest_le`); an infinite weighted extended
norm of a testing element contributes `0` to the bounds. -/
def FaceFlatCarrier : Type :=
  SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K)
    (seminorm_faceFlatTest_le E F n K U W)

noncomputable instance : NormedAddCommGroup (FaceFlatCarrier E F n K U W) :=
  inferInstanceAs <| NormedAddCommGroup <|
    SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K)
      (seminorm_faceFlatTest_le E F n K U W)

noncomputable instance : NormedSpace ℝ (FaceFlatCarrier E F n K U W) :=
  inferInstanceAs <| NormedSpace ℝ <|
    SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K)
      (seminorm_faceFlatTest_le E F n K U W)

instance : CompleteSpace (FaceFlatCarrier E F n K U W) :=
  inferInstanceAs <| CompleteSpace <|
    SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K)
      (seminorm_faceFlatTest_le E F n K U W)

instance : SeparableSpace (FaceFlatCarrier E F n K U W) :=
  inferInstanceAs <| SeparableSpace <|
    SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K)
      (seminorm_faceFlatTest_le E F n K U W)

/-- The continuous injective linear map from the face-flat carrier into `𝓓^{n}_{K}(E, F)`. -/
noncomputable def faceFlatCarrierMap : FaceFlatCarrier E F n K U W →L[ℝ] 𝓓^{n}_{K}(E, F) :=
  synthesisCarrierMap (ContDiffMapSupportedIn.withSeminorms ℝ E F n K)
    (seminorm_faceFlatTest_le E F n K U W)

/-- The face-flat carrier maps injectively into `𝓓^{n}_{K}(E, F)`. -/
theorem faceFlatCarrierMap_injective : Function.Injective (faceFlatCarrierMap E F n K U W) :=
  synthesisCarrierMap_injective _ _

/-- Every testing element lies in the range of the face-flat carrier. -/
theorem exists_faceFlatCarrierMap_eq_faceFlatTest (ν : ℕ) :
    ∃ x, faceFlatCarrierMap E F n K U W x = faceFlatTest E F n K U ν :=
  exists_synthesisCarrierMap_eq _ _ ν

/-- Each defining seminorm of `𝓓^{n}_{K}(E, F)` is bounded on the face-flat carrier by a multiple
of its norm. -/
theorem exists_seminorm_faceFlatCarrierMap_le (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x : FaceFlatCarrier E F n K U W,
      ContDiffMapSupportedIn.seminorm ℝ E F n K m (faceFlatCarrierMap E F n K U W x) ≤ C * ‖x‖ :=
  ⟨_, seminorm_synthesisCarrierMap_le _ _ m⟩

variable {E F n K U W}

/-- **Weighted extended norms are bounded on the face-flat carrier.** If the weight `W i` is
bounded on each compact subset of `U`, then for every order `j` the weighted extended norm
`f.weightedENorm (W i) j` of the image of an element `x` of the carrier is at most a constant times
`‖x‖ₑ`. -/
theorem exists_weightedENorm_faceFlatCarrierMap_le {i : ℕ}
    (hW : ∀ L, IsCompact L → L ⊆ U → ∃ C : ℝ≥0, ∀ x ∈ L, W i x ≤ C) (j : ℕ) :
    ∃ C : ℝ≥0, ∀ x : FaceFlatCarrier E F n K U W,
      (faceFlatCarrierMap E F n K U W x).weightedENorm (W i) j ≤ C * ‖x‖ₑ := by
  refine ⟨synthesisBound (faceFlatBound E F n K U W) (Nat.pair i j), fun x ↦ ?_⟩
  exact apply_synthesisCarrierMap_le (ContDiffMapSupportedIn.withSeminorms ℝ E F n K)
    (seminorm_faceFlatTest_le E F n K U W)
    (ContDiffMapSupportedIn.lowerSemicontinuous_weightedENorm (W i) j)
    (fun f g ↦ ContDiffMapSupportedIn.weightedENorm_add_le f g (W i) j)
    (fun r f ↦ (ContDiffMapSupportedIn.weightedENorm_smul r f (W i) j).le)
    (weightedENorm_faceFlatTest_le hW j) x

/-- **Pointwise weighted bounds on the face-flat carrier.** If one of the weights, `W i`, is
bounded on the compact subsets of `U`, then for every order `j ≤ n` the elements `x` of the carrier
satisfy `W i y * ‖∇ʲ x y‖ₑ ≤ C * ‖x‖ₑ` at every point `y`, with `C` independent of `x` and `y`. -/
theorem exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le {i j : ℕ}
    (hW : ∀ L, IsCompact L → L ⊆ U → ∃ C : ℝ≥0, ∀ x ∈ L, W i x ≤ C) (hj : j ≤ n) :
    ∃ C : ℝ≥0, ∀ (x : FaceFlatCarrier E F n K U W) (y : E),
      W i y * ‖iteratedFDeriv ℝ j (faceFlatCarrierMap E F n K U W x) y‖ₑ ≤ C * ‖x‖ₑ := by
  obtain ⟨C, hC⟩ := exists_weightedENorm_faceFlatCarrierMap_le (F := F) (n := n) (K := K) hW j
  exact ⟨C, fun x y ↦
    (ContDiffMapSupportedIn.mul_eNorm_iteratedFDeriv_le_weightedENorm hj _ _ y).trans (hC x)⟩

/-- **Elements of the face-flat carrier vanish to every order `j ≤ n` on the faces.** If one of
the weights, `W i`, is bounded on the compact subsets of `U` and infinite at `y`, as the
face-distance weight `(infEDist x Uᶜ)⁻¹ ^ m` is at every point off `U` for `m ≥ 1`, then every
derivative of order `j ≤ n` of every element of the carrier vanishes at `y`. -/
theorem iteratedFDeriv_faceFlatCarrierMap_eq_zero {i j : ℕ}
    (hW : ∀ L, IsCompact L → L ⊆ U → ∃ C : ℝ≥0, ∀ x ∈ L, W i x ≤ C) (hj : j ≤ n)
    (x : FaceFlatCarrier E F n K U W) {y : E} (hy : W i y = ∞) :
    iteratedFDeriv ℝ j (faceFlatCarrierMap E F n K U W x) y = 0 := by
  obtain ⟨C, hC⟩ := exists_weightedENorm_faceFlatCarrierMap_le (F := F) (n := n) (K := K) hW j
  exact ContDiffMapSupportedIn.iteratedFDeriv_eq_zero_of_weightedENorm_ne_top hj
    (ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) (hC x)) hy

/-- **Elements of the face-flat carrier are flat to order `m` at the faces.** If one of the
weights, `W i`, is bounded on the compact subsets of `U` and dominates `ρ⁻ᵐ`, for instance with `ρ`
the distance `infEDist · Uᶜ` to the faces or a product of collar coordinates, then the derivatives
of order `j ≤ n` of the elements `x` of the carrier are bounded by a constant times
`‖x‖ₑ * ρ ^ m`. -/
theorem exists_eNorm_iteratedFDeriv_faceFlatCarrierMap_le {i j : ℕ}
    (hW : ∀ L, IsCompact L → L ⊆ U → ∃ C : ℝ≥0, ∀ x ∈ L, W i x ≤ C) (hj : j ≤ n)
    {ρ : E → ℝ≥0∞} {m : ℕ} (hWi : ∀ y, (ρ y)⁻¹ ^ m ≤ W i y) :
    ∃ C : ℝ≥0, ∀ (x : FaceFlatCarrier E F n K U W) (y : E), ρ y ≠ ∞ →
      ‖iteratedFDeriv ℝ j (faceFlatCarrierMap E F n K U W x) y‖ₑ ≤ C * ‖x‖ₑ * ρ y ^ m := by
  obtain ⟨C, hC⟩ := exists_weightedENorm_faceFlatCarrierMap_le (F := F) (n := n) (K := K) hW j
  exact ⟨C, fun x y hy ↦
    ContDiffMapSupportedIn.eNorm_iteratedFDeriv_le_of_weightedENorm_inv_pow_le hj
      ((ContDiffMapSupportedIn.weightedENorm_mono hWi _ j).trans (hC x))
      (by simp [ENNReal.mul_eq_top]) hy⟩

/-- **The face-flat carrier approximates every function supported in the free interior.** For an
open set `U`, every `f ∈ 𝓓^{n}_{K}(E, F)` whose support is contained in `U` is a limit of images
of elements of the carrier. -/
theorem mem_closure_range_faceFlatCarrierMap (hU : IsOpen U) {f : 𝓓^{n}_{K}(E, F)}
    (hf : tsupport f ⊆ U) : f ∈ closure (range (faceFlatCarrierMap E F n K U W)) := by
  obtain ⟨k, hk⟩ := exists_subset_faceFlatCompact hU f.hasCompactSupport.isCompact hf
    f.tsupport_subset
  -- Read `f` as a function supported in `faceFlatCompact K U k`, a limit of the dense sequence
  -- there, whose terms are testing elements.
  let g : 𝓓^{n}_{faceFlatCompact K U k}(E, F) :=
    ContDiffMapSupportedIn.of_support_subset f.contDiff ((subset_tsupport f).trans hk)
  have hgf : ContDiffMapSupportedIn.monoCLM ℝ g = f := by
    ext x
    simp [g, ContDiffMapSupportedIn.monoCLM_apply, faceFlatCompact_le]
  rw [← hgf]
  refine map_mem_closure (ContDiffMapSupportedIn.monoCLM ℝ).continuous
    (denseRange_denseSeq _ g) ?_
  rintro _ ⟨μ, rfl⟩
  obtain ⟨x, hx⟩ := exists_faceFlatCarrierMap_eq_faceFlatTest E F n K U W (Nat.pair k μ)
  exact ⟨x, hx.trans (faceFlatTest_pair k μ)⟩

end Carrier

end TauCeti
