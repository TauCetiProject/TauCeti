/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Coercive
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic

/-!
# Weight independence of the compactness property

Let `d₀ : E →ₗ.[𝕜] F` and `d₁ : F →ₗ.[𝕜] G` be partial linear maps between Hilbert spaces, with
`d₀` densely defined, `d₁` closed and `range d₀ ≤ ker d₁`. A **weight** on `F` is a bounded
operator `ε` with `c ‖u‖² ≤ re ⟪ε u, u⟫` for some `c > 0`; when `ε` is self-adjoint, `⟪ε ·, ·⟫`
is an inner product on `F` equivalent to the given one, and the adjoint of `d₀` for it is
`d₀† ∘ ε`. The compactness property `LinearPMap.CompactProperty d₀ d₁ ε` with weight `ε` is the
compactness of `dom d₁ ∩ dom (d₀† ∘ ε)`, with its graph norm, in `F`.

This file proves that the compactness property does not depend on the weight
(`LinearPMap.compactProperty_iff_of_coercive`): it holds for one weight exactly when it holds for
any other, in particular for `ε = id` (`LinearPMap.compactProperty_iff_compactProperty_id`), where
the consequences of `TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic` apply:
closed ranges, Poincaré inequalities and a finite-dimensional harmonic space. Self-adjointness of
the weights is not needed. In Picard's proof of his compactness theorem for the `L²` de Rham
complex on a bounded Lipschitz domain, a bi-Lipschitz change of variables turns the codifferential
into a weighted one, and this result removes the weight.

The proof compares the decompositions `F = K ⊕ ker (d₀† ∘ ε)` for the two weights, where
`K = closure (range d₀)` lies in `ker d₁` and `ker (d₀† ∘ ε)` is the preimage of `Kᗮ` under `ε`.
Each decomposition is Lax–Milgram for the compression of the weight to `K`
(`ContinuousLinearMap.exists_mem_sub_mem_orthogonal_of_coercive`). The component of a bounded
sequence in `ker (d₀† ∘ ε')` differs by an element of `K` from a sequence bounded in the graph norm
of weight `ε`, and determines it continuously; the component in `K` is the solution of a
Lax–Milgram problem whose data are again bounded in that graph norm.

## Main results

* `LinearPMap.CompactProperty.exists_tendsto_subseq`: under the compactness property, sequences
  bounded in the graph norm, by any constant, have convergent subsequences.
* `LinearPMap.CompactProperty.of_coercive`: the compactness property passes from one weight to
  another.
* `LinearPMap.compactProperty_iff_of_coercive` and
  `LinearPMap.compactProperty_iff_compactProperty_id`: the compactness property is independent of
  the weight.

## References

* R. Picard, *An elementary proof for a compact imbedding result in generalized electromagnetic
  theory*, Math. Z. 187 (1984), 151–164, Lemma 2.
* Z. Lim, T. Sprekeler, M. Waurick, *Revisiting Picard's proof of the Picard–Weber–Weck selection
  theorem*, arXiv:2608.31054, Theorem 2.11.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G} {ε ε' : F →L[𝕜] F}

/-- **The compactness property for sequences bounded in the graph norm.** If `d₀`, `d₁` have the
compactness property with weight `ε`, every sequence `u` in `dom d₁` with `ε u ∈ dom d₀†` along
which `‖u‖`, `‖d₁ u‖` and `‖d₀† (ε u)‖` are bounded by some `M` has a convergent subsequence. -/
theorem CompactProperty.exists_tendsto_subseq (h : CompactProperty d₀ d₁ ε) {M : ℝ} {u : ℕ → F}
    (hu : ∀ i, u i ∈ d₁.domain) (hε : ∀ i, ε (u i) ∈ d₀†.domain) (hM₀ : ∀ i, ‖u i‖ ≤ M)
    (hM₁ : ∀ i, ‖d₁ ⟨u i, hu i⟩‖ ≤ M) (hM₂ : ∀ i, ‖d₀† ⟨ε (u i), hε i⟩‖ ≤ M) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) := by
  -- Rescale by `s = r⁻¹`, with `r = max M 1`, into the unit ball of the graph norm.
  set r : ℝ := max M 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right M 1)
  set s : 𝕜 := ((r⁻¹ : ℝ) : 𝕜)
  have hs : ∀ y : ℝ, y ≤ M → ‖s‖ * y ≤ 1 := fun y hy ↦ by
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr, mul_one]
    exact hy.trans (le_max_left M 1)
  have hsu : ∀ i, s • u i ∈ d₁.domain := fun i ↦ d₁.domain.smul_mem s (hu i)
  have hsε : ∀ i, ε (s • u i) ∈ d₀†.domain := fun i ↦ by
    rw [_root_.map_smul]
    exact d₀†.domain.smul_mem s (hε i)
  have hb : ∀ i, ‖s • u i‖ ≤ 1 ∧ ‖d₁ ⟨s • u i, hsu i⟩‖ ≤ 1 ∧
      ‖d₀† ⟨ε (s • u i), hsε i⟩‖ ≤ 1 := fun i ↦ by
    have h₀ : d₀† ⟨ε (s • u i), hsε i⟩ = s • d₀† ⟨ε (u i), hε i⟩ := by
      rw [← d₀†.map_smul]
      congr 1
      exact Subtype.ext (_root_.map_smul ε s (u i))
    have h₁ : d₁ ⟨s • u i, hsu i⟩ = s • d₁ ⟨u i, hu i⟩ := d₁.map_smul s ⟨u i, hu i⟩
    rw [norm_smul, h₁, norm_smul, h₀, norm_smul]
    exact ⟨hs _ (hM₀ i), hs _ (hM₁ i), hs _ (hM₂ i)⟩
  obtain ⟨a, φ, hφ, hlim⟩ :=
    (compactProperty_iff_tendsto_subseq d₀ d₁ ε).1 h (fun i ↦ s • u i) hsu hsε hb
  have hrs : (r : 𝕜) * s = 1 := by simp [s, hr.ne']
  exact ⟨(r : 𝕜) • a, φ, hφ, (hlim.const_smul (r : 𝕜)).congr fun i ↦ by
    simp [smul_smul, hrs]⟩

variable {K : Submodule 𝕜 F}

/-- The solution `x ∈ K` of `N x - L w ⟂ K`, for a weight `N`, is bounded by `‖L‖ ‖w‖ / c`. -/
private theorem norm_le_of_sub_mem_orthogonal {N L : F →L[𝕜] F} {c B : ℝ} (hc : 0 < c)
    (hN : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) {x w : F} (hx : x ∈ K)
    (hxw : N x - L w ∈ Kᗮ) (hw : ‖w‖ ≤ B) : ‖x‖ ≤ ‖L‖ * B / c := by
  rw [le_div_iff₀ hc, mul_comm]
  exact (N.mul_norm_le_norm_of_coercive_of_sub_mem_orthogonal hN hx hxw).trans
    ((L.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg L)))

/-- The solutions `x i ∈ K` of `N (x i) - L (w i) ⟂ K`, for a weight `N`, converge when the data
`w i` converge. -/
private theorem exists_tendsto_of_sub_mem_orthogonal [CompleteSpace K] {N L : F →L[𝕜] F}
    {c : ℝ} (hc : 0 < c) (hN : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) {x w : ℕ → F} {w₀ : F}
    (hx : ∀ i, x i ∈ K) (hxw : ∀ i, N (x i) - L (w i) ∈ Kᗮ) (hw : Tendsto w atTop (𝓝 w₀)) :
    ∃ x₀, Tendsto x atTop (𝓝 x₀) := by
  obtain ⟨x₀, hx₀, hxw₀⟩ := N.exists_mem_sub_mem_orthogonal_of_coercive K hc hN (L w₀)
  have hbound : ∀ i, ‖x i - x₀‖ ≤ ‖L (w i) - L w₀‖ / c := fun i ↦ by
    rw [le_div_iff₀ hc, mul_comm]
    refine N.mul_norm_le_norm_of_coercive_of_sub_mem_orthogonal hN (K.sub_mem (hx i) hx₀) ?_
    rw [_root_.map_sub, sub_sub_sub_comm]
    exact Kᗮ.sub_mem (hxw i) hxw₀
  have hlim : Tendsto (fun i ↦ ‖L (w i) - L w₀‖ / c) atTop (𝓝 0) := by
    simpa using ((((L.continuous.tendsto w₀).comp hw).sub_const (L w₀)).norm).div_const c
  exact ⟨x₀, tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim)⟩

/-- The component of the decomposition for the weight `ε'` outside `K`: under the compactness
property with weight `ε`, a sequence `y` of `dom d₁` with `ε' y ⟂ K`, bounded together with
`d₁ y`, has a convergent subsequence. -/
private theorem exists_tendsto_subseq_of_mem_orthogonal [CompleteSpace K]
    (h : CompactProperty d₀ d₁ ε) (hKker : K ≤ d₁.ker) (hKo : Kᗮ = d₀†.ker) {c c' : ℝ}
    (hc : 0 < c) (hε : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜) (hc' : 0 < c')
    (hε' : ∀ z, c' * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε' z, z⟫_𝕜) {B : ℝ} {y : ℕ → F}
    (hy : ∀ i, y i ∈ d₁.domain) (hyo : ∀ i, ε' (y i) ∈ Kᗮ) (hB₀ : ∀ i, ‖y i‖ ≤ B)
    (hB₁ : ∀ i, ‖d₁ ⟨y i, hy i⟩‖ ≤ B) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 a) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hB₀ 0)
  -- Split `y = a + (y - a)` with `a ∈ K` and `ε (y - a) ⟂ K`, so that `y - a` is bounded in the
  -- graph norm of weight `ε`, where `d₀† (ε (y - a)) = 0`.
  choose a haK hao using fun i ↦ ε.exists_mem_sub_mem_orthogonal_of_coercive K hc hε (ε (y i))
  have hbo : ∀ i, ε (y i - a i) ∈ d₀†.ker := fun i ↦ by
    rw [← hKo, _root_.map_sub, ← neg_sub]
    exact Kᗮ.neg_mem (hao i)
  have hb₁ : ∀ i, y i - a i ∈ d₁.domain := fun i ↦
    d₁.domain.sub_mem (hy i) (d₁.ker_le_domain (hKker (haK i)))
  have hb₀ : ∀ i, ε (y i - a i) ∈ d₀†.domain := fun i ↦ d₀†.ker_le_domain (hbo i)
  have ha : ∀ i, ‖a i‖ ≤ ‖ε‖ * B / c := fun i ↦
    norm_le_of_sub_mem_orthogonal hc hε (haK i) (hao i) (hB₀ i)
  have hBM : B ≤ B + ‖ε‖ * B / c := le_add_of_nonneg_right (by positivity)
  obtain ⟨b₀, φ, hφ, hb⟩ := h.exists_tendsto_subseq hb₁ hb₀
    (fun i ↦ (norm_sub_le _ _).trans (add_le_add (hB₀ i) (ha i)))
    (fun i ↦ by
      have hd : y i - (y i - a i) ∈ d₁.ker := by
        rw [sub_sub_cancel]
        exact hKker (haK i)
      rw [← (sub_mem_ker_iff (x := ⟨_, hy i⟩) (y := ⟨_, hb₁ i⟩)).1 hd]
      exact (hB₁ i).trans hBM)
    (fun i ↦ by
      rw [(coe_mem_ker_iff (x := ⟨_, hb₀ i⟩)).1 (hbo i), norm_zero]
      exact hB.trans hBM)
  -- `-a ∈ K` solves `ε' (-a) - ε' (y - a) = -ε' y ⟂ K`, so it converges with `y - a`.
  have hao' : ∀ i, ε' (-a i) - ε' (y i - a i) ∈ Kᗮ := fun i ↦ by
    have : ε' (-a i) - ε' (y i - a i) = -ε' (y i) := by
      rw [_root_.map_neg, _root_.map_sub]
      abel
    rw [this]
    exact Kᗮ.neg_mem (hyo i)
  obtain ⟨a₀, ha₀⟩ := exists_tendsto_of_sub_mem_orthogonal hc' hε' (x := fun i ↦ -a (φ i))
    (w := fun i ↦ y (φ i) - a (φ i)) (fun i ↦ K.neg_mem (haK _)) (fun i ↦ hao' _) hb
  exact ⟨b₀ - a₀, φ, hφ, (hb.sub ha₀).congr fun i ↦ by simp⟩

/-- The component of the decomposition for the weight `ε'` in `K`: under the compactness property
with weight `ε`, a sequence `x` of `K` with `ε' x ∈ dom d₀†`, bounded together with `d₀† (ε' x)`,
has a convergent subsequence. -/
private theorem exists_tendsto_subseq_of_mem [CompleteSpace K] (h : CompactProperty d₀ d₁ ε)
    (hKker : K ≤ d₁.ker) (hKo : Kᗮ = d₀†.ker) {c c' : ℝ} (hc : 0 < c)
    (hε : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜) (hc' : 0 < c')
    (hε' : ∀ z, c' * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε' z, z⟫_𝕜) {B : ℝ} {x : ℕ → F}
    (hxK : ∀ i, x i ∈ K) (hx₀ : ∀ i, ε' (x i) ∈ d₀†.domain) (hB₀ : ∀ i, ‖x i‖ ≤ B)
    (hB₂ : ∀ i, ‖d₀† ⟨ε' (x i), hx₀ i⟩‖ ≤ B) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hB₀ 0)
  -- Solve for `z ∈ K` with `ε z - ε' x ⟂ K`: then `d₁ z = 0` and `d₀† (ε z) = d₀† (ε' x)`, so `z`
  -- is bounded in the graph norm of weight `ε`.
  choose z hzK hzo using fun i ↦ ε.exists_mem_sub_mem_orthogonal_of_coercive K hc hε (ε' (x i))
  have hzo' : ∀ i, ε' (x i) - ε (z i) ∈ Kᗮ := fun i ↦ by
    rw [← neg_sub]
    exact Kᗮ.neg_mem (hzo i)
  have hz₁ : ∀ i, z i ∈ d₁.domain := fun i ↦ d₁.ker_le_domain (hKker (hzK i))
  have hz₀ : ∀ i, ε (z i) ∈ d₀†.domain := fun i ↦ by
    have := d₀†.domain.sub_mem (hx₀ i) (d₀†.ker_le_domain (hKo ▸ hzo' i))
    rwa [sub_sub_cancel] at this
  have hBM : B ≤ max (‖ε'‖ * B / c) B := le_max_right _ _
  obtain ⟨z₀, φ, hφ, hz⟩ := h.exists_tendsto_subseq hz₁ hz₀
    (fun i ↦ (norm_le_of_sub_mem_orthogonal hc hε (hzK i) (hzo i) (hB₀ i)).trans
      (le_max_left _ _))
    (fun i ↦ by
      rw [(coe_mem_ker_iff (x := ⟨_, hz₁ i⟩)).1 (hKker (hzK i)), norm_zero]
      exact hB.trans hBM)
    (fun i ↦ by
      rw [← (sub_mem_ker_iff (x := ⟨_, hx₀ i⟩) (y := ⟨_, hz₀ i⟩)).1 (hKo ▸ hzo' i)]
      exact (hB₂ i).trans hBM)
  -- `x ∈ K` solves `ε' x - ε z ⟂ K`, so it converges with `z`.
  obtain ⟨x₀, hx⟩ := exists_tendsto_of_sub_mem_orthogonal hc' hε' (x := x ∘ φ)
    (fun i ↦ hxK _) (fun i ↦ hzo' _) hz
  exact ⟨x₀, φ, hφ, hx⟩

/-- **The compactness property passes between weights.** Let `d₀` be densely defined, `d₁`
closed and `range d₀ ≤ ker d₁`. If the pair has the compactness property with a weight `ε`, it
has it with every weight `ε'`; both weights are bounded with `c ‖u‖² ≤ re ⟪ε u, u⟫` for some
`c > 0`. -/
theorem CompactProperty.of_coercive [CompleteSpace F] (h : CompactProperty d₀ d₁ ε)
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hε : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜)
    (hε' : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε' z, z⟫_𝕜) : CompactProperty d₀ d₁ ε' := by
  obtain ⟨c, hc, hcε⟩ := hε
  obtain ⟨c', hc', hcε'⟩ := hε'
  set K := (LinearMap.range d₀.toFun).topologicalClosure
  have hKker : K ≤ d₁.ker := topologicalClosure_range_le_ker hc₁ hcomplex
  have hKo : Kᗮ = d₀†.ker := by
    rw [Submodule.orthogonal_closure, orthogonal_range_eq_ker_adjoint hd₀]
  refine (compactProperty_iff_tendsto_subseq d₀ d₁ ε').2 fun u hu hu₀ hb ↦ ?_
  -- Split `u = x + (u - x)` with `x ∈ K` and `ε' (u - x) ⟂ K`.
  choose x hxK hxo using fun i ↦ ε'.exists_mem_sub_mem_orthogonal_of_coercive K hc' hcε' (ε' (u i))
  have hyo : ∀ i, ε' (u i - x i) ∈ Kᗮ := fun i ↦ by
    rw [_root_.map_sub, ← neg_sub]
    exact Kᗮ.neg_mem (hxo i)
  have hx : ∀ i, ‖x i‖ ≤ ‖ε'‖ * 1 / c' := fun i ↦
    norm_le_of_sub_mem_orthogonal hc' hcε' (hxK i) (hxo i) (hb i).1
  have hy₁ : ∀ i, u i - x i ∈ d₁.domain := fun i ↦
    d₁.domain.sub_mem (hu i) (d₁.ker_le_domain (hKker (hxK i)))
  have hεx : ∀ i, ε' (x i) = ε' (u i) - ε' (u i - x i) := fun i ↦ by
    rw [_root_.map_sub, sub_sub_cancel]
  have hx₀ : ∀ i, ε' (x i) ∈ d₀†.domain := fun i ↦ by
    rw [hεx]
    exact d₀†.domain.sub_mem (hu₀ i) (d₀†.ker_le_domain (hKo ▸ hyo i))
  have hC : 0 ≤ ‖ε'‖ * 1 / c' := by positivity
  obtain ⟨y₀, φ, hφ, hy⟩ := exists_tendsto_subseq_of_mem_orthogonal h hKker hKo hc hcε hc' hcε'
    hy₁ hyo (fun i ↦ (norm_sub_le _ _).trans (add_le_add (hb i).1 (hx i))) fun i ↦ by
      have hd : u i - (u i - x i) ∈ d₁.ker := by
        rw [sub_sub_cancel]
        exact hKker (hxK i)
      rw [← (sub_mem_ker_iff (x := ⟨_, hu i⟩) (y := ⟨_, hy₁ i⟩)).1 hd]
      exact (hb i).2.1.trans (le_add_of_nonneg_right hC)
  obtain ⟨x₀, ψ, hψ, hxlim⟩ := exists_tendsto_subseq_of_mem h hKker hKo hc hcε hc' hcε'
    (x := fun i ↦ x (φ i)) (fun i ↦ hxK _) (fun i ↦ hx₀ _)
    (fun i ↦ (hx _).trans (le_add_of_nonneg_right zero_le_one)) fun i ↦ by
      have hd : ε' (u (φ i)) - ε' (x (φ i)) ∈ d₀†.ker := by
        rw [← _root_.map_sub]
        exact hKo ▸ hyo (φ i)
      rw [← (sub_mem_ker_iff (x := ⟨_, hu₀ (φ i)⟩) (y := ⟨_, hx₀ (φ i)⟩)).1 hd]
      exact (hb _).2.2.trans (le_add_of_nonneg_left hC)
  exact ⟨x₀ + y₀, φ ∘ ψ, hφ.comp hψ, (hxlim.add (hy.comp hψ.tendsto_atTop)).congr fun i ↦ by
    simp⟩

/-- **Weight independence of the compactness property.** For `d₀` densely defined, `d₁` closed
and `range d₀ ≤ ker d₁`, the compactness property holds with a weight `ε` if and only if it holds
with a weight `ε'`, where both weights are bounded with `c ‖u‖² ≤ re ⟪ε u, u⟫` for some
`c > 0`. -/
theorem compactProperty_iff_of_coercive [CompleteSpace F] (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hε : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜)
    (hε' : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε' z, z⟫_𝕜) :
    CompactProperty d₀ d₁ ε ↔ CompactProperty d₀ d₁ ε' :=
  ⟨fun h ↦ h.of_coercive hd₀ hc₁ hcomplex hε hε', fun h ↦ h.of_coercive hd₀ hc₁ hcomplex hε' hε⟩

/-- **The compactness property with a weight is the unweighted one.** For `d₀` densely defined,
`d₁` closed and `range d₀ ≤ ker d₁`, the compactness property holds with a weight `ε`, bounded
with `c ‖u‖² ≤ re ⟪ε u, u⟫` for some `c > 0`, if and only if it holds with `ε = id`. -/
theorem compactProperty_iff_compactProperty_id [CompleteSpace F]
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hε : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜) :
    CompactProperty d₀ d₁ ε ↔ CompactProperty d₀ d₁ (ContinuousLinearMap.id 𝕜 F) :=
  compactProperty_iff_of_coercive hd₀ hc₁ hcomplex hε
    ⟨1, one_pos, ContinuousLinearMap.one_mul_norm_sq_le_re_inner_one_apply⟩

end LinearPMap
