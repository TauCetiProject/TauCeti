/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Analysis.Normed.Module.Exhaustion

/-!
# Face-flat separable Banach carriers of smooth functions

Perturbations used for transversality on moduli spaces with corners must not disturb the true
faces, where the perturbation data is already fixed: they have to vanish there to all orders, at a
rate controlled by weights that blow up at the faces. This file constructs a separable Banach space
of such perturbations, in the manner of Floer's space `C_ε`, for `C^n` functions supported in a
compact set `K` of a normed space `E`, with the free interior an open set `U` whose complement
contains the faces.

**Weighted extended norms.** For a weight `W : E → ℝ≥0∞` and an order `j`, the weighted extended
norm of `f ∈ 𝓓^{n}_{K}(E, F)` is

`f.weightedENorm W j = ⨆ x, W x * ‖∇ʲ f x‖ₑ`

(`ContDiffMapSupportedIn.weightedENorm`), read through Mathlib's structure maps, so that it is `0`
when `j > n`. Weights may take the value `∞`: in `ℝ≥0∞`, `∞ * 0 = 0`. Typical weights are the
collar weights `G x * x₁⁻ᵐ ⋯ xₖ⁻ᵐ` of a product collar, with `G ≥ 1` locally bounded, and the
face-distance weights `x ↦ (infEDist x Uᶜ)⁻¹ ^ m`, infinite on the faces. A weighted extended norm
is a lower semicontinuous (`ContDiffMapSupportedIn.lowerSemicontinuous_weightedENorm`),
subadditive and absolutely homogeneous function of `f`, possibly infinite, as a supremum of
continuous functions. Unlike the best-constant seminorm `Seminorm.weightedSup`, which takes the junk
value `⊥` on unbounded families, it keeps the value `∞`, as lower semicontinuous controls of a
weighted synthesis must. Finiteness of the weighted extended norm for a weight infinite at `x`
forces the `j`-th derivative to vanish at `x`
(`ContDiffMapSupportedIn.iteratedFDeriv_eq_zero_of_weightedENorm_ne_top`), and finiteness for the
weight `ρ⁻ᵐ` makes it `O(ρᵐ)`
(`ContDiffMapSupportedIn.eNorm_iteratedFDeriv_le_of_weightedENorm_inv_pow_le`).

**The carrier.** Fix a sequence of weights `W i`, each bounded on every compact subset of `U`; the
face-distance weights qualify (`IsCompact.exists_forall_inv_infEDist_compl_pow_le`). The testing
elements (`TauCeti.faceFlatTest`) are dense sequences of the spaces `𝓓^{n}_{K_k}(E, F)` of
functions supported in the compact sets `K_k = K ∩ TauCeti.filledExhaustion U k` of points at
distance at least `(k + 1)⁻¹` from the faces (`TauCeti.faceFlatCompact`), which vanish on their
own neighbourhoods of the faces and together reach every compact subset of `U ∩ K`. Every weighted
extended norm of a testing element is finite. The weighted synthesis of
`TauCeti.Analysis.LocallyConvex.WeightedSynthesis`, with bounds dominating both the defining
seminorms of `𝓓^{n}_{K}(E, F)` and all the weighted extended norms `f.weightedENorm (W i) j`, gives
the separable Banach space `TauCeti.FaceFlatCarrier E F n K U W` with a continuous injective linear
map into `𝓓^{n}_{K}(E, F)` (`TauCeti.faceFlatCarrierMap_injective`). Lower semicontinuity carries
the bounds on the testing elements to the carrier:

* every weighted extended norm `f.weightedENorm (W i) j` is bounded on the carrier by a multiple of
  its norm (`TauCeti.exists_weightedENorm_faceFlatCarrierMap_le`), as is every defining seminorm
  (`TauCeti.exists_seminorm_faceFlatCarrierMap_le`);
* so the elements of the carrier are flat on the faces: their derivatives of every order `j ≤ n`
  vanish off `U` as soon as one of the weights is infinite there
  (`TauCeti.iteratedFDeriv_faceFlatCarrierMap_eq_zero`), and are `O(ρᵐ)` when one of the weights
  dominates `ρ⁻ᵐ` (`TauCeti.eNorm_iteratedFDeriv_faceFlatCarrierMap_le`);
* every function of `𝓓^{n}_{K}(E, F)` supported in `U` is a limit of elements of the carrier
  (`TauCeti.mem_closure_range_faceFlatCarrierMap`).

The weights are arbitrary beyond their local boundedness on `U`, so that weights produced by
gluing estimates on collars, extended to the whole space as `1 + ϑ (G - 1)` by a cut-off `ϑ`, can
be included alongside the face-distance weights.

## Main definitions

* `ContDiffMapSupportedIn.weightedENorm`: the weighted extended norm `⨆ x, W x * ‖∇ʲ f x‖ₑ`.
* `TauCeti.FaceFlatCarrier E F n K U W`: the separable Banach carrier of face-flat `C^n`
  functions.
* `TauCeti.faceFlatCarrierMap E F n K U W`: its continuous injective linear map into
  `𝓓^{n}_{K}(E, F)`.

## Main results

* `ContDiffMapSupportedIn.lowerSemicontinuous_weightedENorm`: weighted extended norms are lower
  semicontinuous.
* `TauCeti.exists_weightedENorm_faceFlatCarrierMap_le`: the weighted extended norms are bounded on
  the carrier.
* `TauCeti.iteratedFDeriv_faceFlatCarrierMap_eq_zero`,
  `TauCeti.eNorm_iteratedFDeriv_faceFlatCarrierMap_le`: face flatness of the carrier.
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

namespace ContDiffMapSupportedIn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ∞} {K : Compacts E} {f g : 𝓓^{n}_{K}(E, F)} {W W' : E → ℝ≥0∞} {j : ℕ}

/-- The **weighted extended norm** `⨆ x, W x * ‖∇ʲ f x‖ₑ` of the `j`-th derivative of
`f ∈ 𝓓^{n}_{K}(E, F)` for a weight `W : E → ℝ≥0∞`. The derivative is read through Mathlib's
structure map `ContDiffMapSupportedIn.structureMapCLM`, so that it is the iterated derivative when
`j ≤ n` (`ContDiffMapSupportedIn.weightedENorm_eq_iSup`) and `0` otherwise. The weight may be
infinite, where it forces the derivative to vanish. -/
noncomputable def weightedENorm (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  ⨆ x, W x * ‖structureMapCLM ℝ n j f x‖ₑ

theorem weightedENorm_def (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) (j : ℕ) :
    f.weightedENorm W j = ⨆ x, W x * ‖structureMapCLM ℝ n j f x‖ₑ := (rfl)

/-- Up to the order `n`, the weighted extended norm is the weighted supremum of the iterated
derivative. -/
theorem weightedENorm_eq_iSup (hj : j ≤ n) (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) :
    f.weightedENorm W j = ⨆ x, W x * ‖iteratedFDeriv ℝ j f x‖ₑ := by
  simp [weightedENorm_def, hj]

/-- Above the order `n`, every weighted extended norm vanishes. -/
theorem weightedENorm_of_lt (hj : n < j) (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) :
    f.weightedENorm W j = 0 := by
  simp [weightedENorm_def, not_le.2 hj, eNorm_zero (E := E [×j]→L[ℝ] F)]

/-- The weighted extended norm bounds the weighted `j`-th derivative at every point. -/
theorem mul_eNorm_iteratedFDeriv_le_weightedENorm (hj : j ≤ n) (f : 𝓓^{n}_{K}(E, F))
    (W : E → ℝ≥0∞) (x : E) : W x * ‖iteratedFDeriv ℝ j f x‖ₑ ≤ f.weightedENorm W j := by
  rw [weightedENorm_eq_iSup hj]
  exact le_iSup (fun x ↦ W x * ‖iteratedFDeriv ℝ j f x‖ₑ) x

/-- The weighted extended norm is the least bound of the weighted `j`-th derivative. -/
theorem weightedENorm_le_iff (hj : j ≤ n) {c : ℝ≥0∞} :
    f.weightedENorm W j ≤ c ↔ ∀ x, W x * ‖iteratedFDeriv ℝ j f x‖ₑ ≤ c := by
  rw [weightedENorm_eq_iSup hj, iSup_le_iff]

/-- The weighted extended norm is monotone in the weight. -/
theorem weightedENorm_mono (hW : W ≤ W') (f : 𝓓^{n}_{K}(E, F)) (j : ℕ) :
    f.weightedENorm W j ≤ f.weightedENorm W' j :=
  iSup_mono fun x ↦ by gcongr; exact hW x

@[simp]
theorem weightedENorm_zero (W : E → ℝ≥0∞) (j : ℕ) :
    (0 : 𝓓^{n}_{K}(E, F)).weightedENorm W j = 0 := by
  simp [weightedENorm_def, eNorm_zero (E := E [×j]→L[ℝ] F)]

/-- The weighted extended norm is subadditive. -/
theorem weightedENorm_add_le (f g : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) (j : ℕ) :
    (f + g).weightedENorm W j ≤ f.weightedENorm W j + g.weightedENorm W j := by
  refine iSup_le fun x ↦ ?_
  calc W x * ‖structureMapCLM ℝ n j (f + g) x‖ₑ
      ≤ W x * ‖structureMapCLM ℝ n j f x‖ₑ + W x * ‖structureMapCLM ℝ n j g x‖ₑ := by
        rw [map_add, FunLike.coe_add, Pi.add_apply, ← mul_add]
        gcongr
        exact eNorm_add_le (E := E [×j]→L[ℝ] F) _ _
    _ ≤ f.weightedENorm W j + g.weightedENorm W j :=
        add_le_add (le_iSup (fun x ↦ W x * ‖structureMapCLM ℝ n j f x‖ₑ) x)
          (le_iSup (fun x ↦ W x * ‖structureMapCLM ℝ n j g x‖ₑ) x)

/-- The weighted extended norm is absolutely homogeneous. -/
@[simp]
theorem weightedENorm_smul (r : ℝ) (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) (j : ℕ) :
    (r • f).weightedENorm W j = ‖r‖ₑ * f.weightedENorm W j := by
  simp_rw [weightedENorm_def, ENNReal.mul_iSup, map_smul, FunLike.coe_smul,
    Pi.smul_apply, eNorm_smul, mul_left_comm]

/-- **Weighted extended norms are lower semicontinuous** on `𝓓^{n}_{K}(E, F)`: each is the
supremum over the points `x` and the natural numbers `N` of the continuous functions
`f ↦ min (W x) N * ‖∇ʲ f x‖ₑ`. -/
theorem lowerSemicontinuous_weightedENorm (W : E → ℝ≥0∞) (j : ℕ) :
    LowerSemicontinuous fun f : 𝓓^{n}_{K}(E, F) ↦ f.weightedENorm W j := by
  have h (x : E) (t : ℝ≥0∞) : W x * t = ⨆ N : ℕ, min (W x) N * t := by
    rw [← ENNReal.iSup_mul, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  simp_rw [weightedENorm_def, h]
  refine lowerSemicontinuous_iSup fun x ↦ lowerSemicontinuous_iSup fun N ↦ ?_
  refine Continuous.lowerSemicontinuous ?_
  exact (ENNReal.continuous_const_mul (min_lt_of_right_lt (ENNReal.natCast_lt_top N)).ne).comp
    (continuous_eNorm.comp ((continuous_eval_const x).comp (structureMapCLM ℝ n j).continuous))

/-- A function supported in a set `L` on which the weight is at most `C` has weighted extended norm
at most `C` times its `j`-th defining seminorm. -/
theorem weightedENorm_le_of_tsupport_subset {L : Set E} (hf : tsupport f ⊆ L) {C : ℝ≥0}
    (hW : ∀ x ∈ L, W x ≤ C) (j : ℕ) :
    f.weightedENorm W j ≤ C * ENNReal.ofReal (ContDiffMapSupportedIn.seminorm ℝ E F n K j f) := by
  refine iSup_le fun x ↦ ?_
  by_cases hx : x ∈ L
  · rw [ContDiffMapSupportedIn.seminorm_apply, ← ofReal_norm]
    gcongr
    · exact hW x hx
    · exact BoundedContinuousFunction.norm_coe_le_norm _ x
  · have hzero : structureMapCLM ℝ n j f x = 0 := by
      by_cases hj : j ≤ n
      · simp only [structureMapCLM_apply, hj, ↓reduceIte]
        exact Function.notMem_support.1 fun h ↦ hx (hf (support_iteratedFDeriv_subset j h))
      · simp [structureMapCLM_apply, hj]
    simp [hzero, eNorm_zero (E := E [×j]→L[ℝ] F)]

/-- If the weighted extended norm is finite, the `j`-th derivative vanishes wherever the weight is
infinite. -/
theorem iteratedFDeriv_eq_zero_of_weightedENorm_ne_top (hj : j ≤ n) (h : f.weightedENorm W j ≠ ∞)
    {x : E} (hx : W x = ∞) : iteratedFDeriv ℝ j f x = 0 := by
  have hle := mul_eNorm_iteratedFDeriv_le_weightedENorm hj f W x
  rw [hx] at hle
  by_contra hne
  have hne' : ‖iteratedFDeriv ℝ j f x‖ₑ ≠ 0 := by
    rw [eNorm_eq_nnNorm]
    exact ENNReal.coe_ne_zero.2 (nnNorm_ne_zero_iff.2 hne)
  rw [ENNReal.top_mul hne', top_le_iff] at hle
  exact h hle

/-- A bound `B < ∞` on the weighted extended norm for the weight `ρ⁻ᵐ` makes the `j`-th derivative
`O(ρᵐ)`: `‖∇ʲ f x‖ₑ ≤ B * ρ x ^ m` wherever `ρ x < ∞`. -/
theorem eNorm_iteratedFDeriv_le_of_weightedENorm_inv_pow_le (hj : j ≤ n) {ρ : E → ℝ≥0∞} {m : ℕ}
    {B : ℝ≥0∞} (h : f.weightedENorm (fun y ↦ (ρ y)⁻¹ ^ m) j ≤ B) (hB : B ≠ ∞) {x : E}
    (hx : ρ x ≠ ∞) : ‖iteratedFDeriv ℝ j f x‖ₑ ≤ B * ρ x ^ m := by
  have hle := mul_eNorm_iteratedFDeriv_le_weightedENorm hj f (fun y ↦ (ρ y)⁻¹ ^ m) x
  rcases eq_or_ne (ρ x ^ m) 0 with h0 | h0
  · -- At a zero of `ρ ^ m` the weight is infinite, so the derivative vanishes.
    have hinf : (ρ x)⁻¹ ^ m = ∞ := by rw [← ENNReal.inv_pow, h0, ENNReal.inv_zero]
    rw [iteratedFDeriv_eq_zero_of_weightedENorm_ne_top hj (ne_top_of_le_ne_top hB h) hinf,
      eNorm_zero (E := E [×j]→L[ℝ] F)]
    exact zero_le
  · have hfin : ρ x ^ m ≠ ∞ := ENNReal.pow_ne_top hx
    calc ‖iteratedFDeriv ℝ j f x‖ₑ
        = (ρ x)⁻¹ ^ m * ‖iteratedFDeriv ℝ j f x‖ₑ * ρ x ^ m := by
          rw [mul_comm, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel h0 hfin, one_mul]
      _ ≤ B * ρ x ^ m := by gcongr; exact hle.trans h

end ContDiffMapSupportedIn

/-- The face-distance weights are bounded on compact subsets of the free interior: on a compact
set `L` inside an open set `U`, the weight `(infEDist x Uᶜ)⁻¹ ^ m` is bounded. -/
theorem IsCompact.exists_forall_inv_infEDist_compl_pow_le {E : Type*} [PseudoEMetricSpace E]
    {L U : Set E} (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x ∈ L, (infEDist x Uᶜ)⁻¹ ^ m ≤ C := by
  obtain ⟨r, hr, hrL⟩ :=
    exists_pos_forall_lt_edist hL hU.isClosed_compl (disjoint_compl_right.mono_left hLU)
  refine ⟨r⁻¹ ^ m, fun x hx ↦ ?_⟩
  have hle : (r : ℝ≥0∞) ≤ infEDist x Uᶜ := le_infEDist.2 fun y hy ↦ (hrL x hx y hy).le
  rw [ENNReal.coe_pow, ENNReal.coe_inv hr.ne']
  exact pow_le_pow_left₀ zero_le (ENNReal.inv_le_inv.2 hle) m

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
the faces `Uᶜ`, with bounds dominating the defining seminorms of `𝓓^{n}_{K}(E, F)` and the weighted
suprema `f.weightedENorm (W i) j` of all weights `W i` and orders `j`. -/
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

/-- **Elements of the face-flat carrier vanish to all orders on the faces.** If one of the weights,
`W i`, is bounded on the compact subsets of `U` and infinite off `U`, as the face-distance weight
`(infEDist x Uᶜ)⁻¹ ^ m` is for `m ≥ 1`, then every derivative of order `j ≤ n` of every element of
the carrier vanishes off `U`. -/
theorem iteratedFDeriv_faceFlatCarrierMap_eq_zero {i j : ℕ}
    (hW : ∀ L, IsCompact L → L ⊆ U → ∃ C : ℝ≥0, ∀ x ∈ L, W i x ≤ C) (hj : j ≤ n)
    (hWi : ∀ y ∉ U, W i y = ∞) (x : FaceFlatCarrier E F n K U W) {y : E} (hy : y ∉ U) :
    iteratedFDeriv ℝ j (faceFlatCarrierMap E F n K U W x) y = 0 := by
  obtain ⟨C, hC⟩ := exists_weightedENorm_faceFlatCarrierMap_le (F := F) (n := n) (K := K) hW j
  exact ContDiffMapSupportedIn.iteratedFDeriv_eq_zero_of_weightedENorm_ne_top hj
    (ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) (hC x)) (hWi y hy)

/-- **Elements of the face-flat carrier are flat to order `m` at the faces.** If one of the
weights, `W i`, is bounded on the compact subsets of `U` and dominates `ρ⁻ᵐ`, for instance with `ρ`
the distance `infEDist · Uᶜ` to the faces or a product of collar coordinates, then the derivatives
of order `j ≤ n` of the elements `x` of the carrier are bounded by a constant times
`‖x‖ₑ * ρ ^ m`. -/
theorem eNorm_iteratedFDeriv_faceFlatCarrierMap_le {i j : ℕ}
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
