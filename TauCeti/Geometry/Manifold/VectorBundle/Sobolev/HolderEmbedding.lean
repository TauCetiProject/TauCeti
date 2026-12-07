/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Inclusion
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Embedding
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Holder.LocalSpace
import TauCeti.Analysis.Sobolev.Morrey.Exponent
import TauCeti.Analysis.Sobolev.Wkp.InteriorMorrey
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas

/-!
# Morrey's embedding for Sobolev sections of every order

Let `M` be a compact smooth manifold without boundary, given by a finite bundle atlas `A` of a
Hausdorff manifold modelled on a real inner product space `E` of finite dimension `n`, and let
`V → M` be a smooth real vector bundle with finite-dimensional model fibre `F`. This file proves
Morrey's embedding for the Sobolev spaces `W^{k,p}(V)` of `TauCeti.SobolevSection` in every
dimension and every order, under Morrey's condition `k p > n`:

* **Continuity.** For `1 < p ≤ ∞` and `k p > n`, every element of `W^{k,p}(V)` has a continuous
  representative (`TauCeti.SobolevSection.HasContinuousRepresentatives.of_finrank_lt_mul`).
* **Hölder continuity with the Morrey exponent.** If `(k - 1) p < n < k p`, the chart expressions
  of the continuous representative of `w ∈ W^{k,p}(V)` are `α`-Hölder on compact subsets of the
  chart images, with `α = k - n/p` and constant `C ‖w‖`
  (`TauCeti.SobolevSection.exists_forall_holderOnWith_coord_toSection_of_mul_lt_of_lt_mul`).
  With `TauCeti.SobolevSection.coordHolderL` this is a bounded operator
  `W^{k,p}(V) → C^{0,α}(K; F)`, compact into `C^{0,β}(K; F)` for `β < α`. In dimension `3`,
  `W^{2,2}(V) → C^{0,1/2}(K; F)`.
* **The integer margin.** If `(k - 1) p = n`, so that `k - n/p = 1`, the chart expressions are
  `β`-Hölder for every `0 < β < 1`
  (`TauCeti.SobolevSection.exists_forall_holderOnWith_coord_toSection_of_mul_eq`); the Lipschitz
  endpoint `β = 1` is not claimed, and fails in general. In dimension `2` this applies to
  `W^{2,2}(V)`.
* **The Hölder spaces of sections.** In both cases the chart expressions are bounded and Hölder
  on the whole chart images, of every finite bundle atlas `B`, and so are their derivatives when
  the order exceeds the Morrey threshold: for every `j`, the continuous representative of an
  element of `W^{k+j,p}(V)` lies in the Hölder space `C^{j,α}(V)` of `TauCeti.HolderSection`, with
  `α = k - n/p` if `(k - 1) p < n < k p`
  (`TauCeti.SobolevSection.memHolderSection_toSection_of_mul_lt_of_lt_mul`), and with every
  `0 < β < 1` in place of `α` if `(k - 1) p = n`
  (`TauCeti.SobolevSection.memHolderSection_toSection_of_mul_eq`). Sending an element to its
  continuous representative is a bounded operator `W^{k+j,p}(V) → C^{j,α}(V)`
  (`TauCeti.SobolevSection.toHolderSectionL`). In dimension `3`, `W^{2,2}(V) → C^{0,1/2}(V)` and
  `W^{3,2}(V) → C^{1,1/2}(V)`.
* **Above the dimension.** For `n < p ≤ ∞`, `W^{j+1,p}(V)` embeds into `C^{j,1-n/p}(V)`
  (`TauCeti.SobolevSection.memHolderSection_toSection_of_finrank_lt`); at `p = ∞` the readings
  have Lipschitz `j`-th derivatives, `W^{j+1,∞}(V) → C^{j,1}(V)`
  (`TauCeti.SobolevSection.memHolderSection_toSection_of_top`).
* **Compactness on strict exponent margins.** Below the Morrey exponent the embedding is compact,
  in every order: `W^{k+j,p}(V) → C^{j,β}(V)` is a compact operator for `β < k - n/p` if
  `(k - 1) p < n < k p`
  (`TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_mul_lt_of_lt_mul`), for every
  `β < 1` at the integer margin `(k - 1) p = n`
  (`TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_mul_eq`), and
  `W^{j+1,p}(V) → C^{j,β}(V)` is compact for `β < 1 - n/p` if `n < p ≤ ∞`
  (`TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_finrank_lt`), so for every `β < 1`
  at `p = ∞`. In dimension `3`, `W^{3,2}(V) → C^{1,1/4}(V)` is compact.

The proofs reduce to order one. If `p ≤ n`, the Sobolev embedding
`W^{k+1,p₀}(V) → W^{k,q}(V)`, `1/q + 1/n = 1/p₀`, for an exponent `p₀ ≤ p` that is `p` itself
unless `p = n`, keeps the chart data (`TauCeti.SobolevSection.exists_sobolevEmbeddingL`), and
`k q > n` again; by induction on `k` this ends at order one above the dimension, where
`TauCeti.SobolevSection.HasContinuousRepresentatives.of_finrank_lt` applies. Continuous
representatives transfer back along maps keeping the chart data
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_chartValueL_ae_eq`). For the Hölder bound,
`r = k - 1` embeddings at once give `W^{k,p}(V) → W^{1,q}(V)` with `1/q + r/n = 1/p`
(`TauCeti.SobolevSection.exists_sobolevEmbeddingL_of_inv_add_eq`), and `n < q` with the same
Morrey exponent `1 - n/q = k - n/p`, so the order-one Hölder bound
`TauCeti.SobolevSection.exists_forall_holderOnWith_coord_toSection` applies. At the integer
margin, lowering `p` to `p₀ = n / (k - β)` reaches the exponent `k - n/p₀ = β`. The exponent
arithmetic is in `TauCeti.Analysis.Sobolev.Morrey.Exponent`.

For the Hölder spaces of sections of order `j`, the same embeddings reduce `W^{k+j,p}(V)` to
`W^{j+1,q}(V)` with `n < q` and the same Morrey exponent. In a chart, the components of an element
of `W^{j+1,q}(V)` in a basis of `F` are scalar Sobolev functions, whose precise representatives are
`Cʲ` with `(1 - n/q)`-Hölder `j`-th derivatives on compact subsets of the chart image, by the
interior Morrey embedding of every order
(`TauCeti.Wkp.contDiffOn_preciseRepresentative`,
`TauCeti.Wkp.exists_holderOnWith_iteratedFDeriv_preciseRepresentative_of_isCompact`). Combined with
the basis vectors they give the reading of the continuous representative, which is therefore of
class `C^{j,1-n/q}` on an open neighbourhood of each point
(`TauCeti.CkHolderSpaceLoc.ofContDiffOn`), and `C^{j,α}` regularity is local: every point of the
compact closure of a chart image of another atlas is covered, after a smooth change of chart and
frame, by such a neighbourhood
(`TauCeti.FiniteBundleAtlas.memHolderSection_of_forall_exists_opens`).
In dimension `0` every section is of class `C^{j,β}`
(`TauCeti.FiniteBundleAtlas.memHolderSection_of_subsingleton`).
The operator into `C^{j,α}(V)` is bounded by the closed graph theorem: the readings at a point of
the continuous representative and of an element of `C^{j,α}(V)` depend continuously on the element.
Compactness into `C^{j,β}(V)` for `β < α ≤ 1` follows from the compactness of the Hölder inclusion
`C^{j,α}(V) → C^{j,β}(V)` (`TauCeti.HolderSection.isCompactOperator_inclusionL_of_le_one`), through
which the operator into `C^{j,β}(V)` factors.

## Main results

* `TauCeti.SobolevSection.HasContinuousRepresentatives.of_finrank_lt_mul`: continuous
  representatives in `W^{k,p}(V)` for `1 < p` and `k p > n`.
* `TauCeti.SobolevSection.exists_forall_holderOnWith_coord_toSection_of_mul_lt_of_lt_mul`: the
  Hölder bound with exponent `k - n/p` for `(k - 1) p < n < k p`.
* `TauCeti.SobolevSection.exists_forall_holderOnWith_coord_toSection_of_mul_eq`: Hölder bounds
  with every exponent `β < 1` for `(k - 1) p = n`.
* `TauCeti.SobolevSection.toHolderSectionL`: the bounded operator `W^{k,p}(V) → C^{m,α}(V)` when
  every continuous representative lies in `C^{m,α}(V)`, and
  `TauCeti.SobolevSection.isCompactOperator_inclusionL_comp_toHolderSectionL`: it is compact into
  `C^{0,β}(V)` for `β < α`.
* `TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_lt`: the operator
  `W^{k,p}(V) → C^{m,β}(V)` is compact when every continuous representative lies in `C^{m,α}(V)`
  for some `β < α ≤ 1`.
* `TauCeti.SobolevSection.memHolderSection_toSection_of_finrank_lt`: the continuous
  representatives of `W^{j+1,p}(V)` lie in `C^{j,α}(V)`, `α = 1 - n/p`, for `n < p ≤ ∞`, and
  `TauCeti.SobolevSection.memHolderSection_toSection_of_top`: those of `W^{j+1,∞}(V)` lie in
  `C^{j,1}(V)`.
* `TauCeti.SobolevSection.memHolderSection_toSection_of_mul_lt_of_lt_mul`: the continuous
  representatives of `W^{k+j,p}(V)` lie in `C^{j,α}(V)`, `α = k - n/p`, for
  `(k - 1) p < n < k p`.
* `TauCeti.SobolevSection.memHolderSection_toSection_of_mul_eq`: they lie in `C^{j,β}(V)` for
  every `β < 1` when `(k - 1) p = n`.
* `TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_mul_lt_of_lt_mul`,
  `TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_mul_eq`,
  `TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_finrank_lt` and
  `TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_top`: in each of these cases the
  embedding into `C^{j,β}(V)` is compact for every `β` below the Morrey exponent.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.12, Part II, and Theorem 6.3, Part IV (compactness of the embeddings into Hölder
  spaces on strict exponent margins).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 7.26.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), Theorem 2.21
  (the Sobolev embeddings on compact manifolds).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TauCeti.MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

namespace SobolevSection

/-- **Morrey's embedding for Sobolev sections: continuous representatives.** For `1 < p ≤ ∞` and
Morrey's condition `k p > n`, where `n` is the dimension, every element `w` of `W^{k,p}(V)` has a
continuous representative: a continuous section `s` of `V` whose chart expression `A.coord i s`
agrees, for every chart `i`, almost everywhere on `A.image i` with the chart data of `w`. -/
theorem HasContinuousRepresentatives.of_finrank_lt_mul (hp : 1 < p)
    (hkp : (finrank ℝ E : ℝ≥0∞) < k * p) : HasContinuousRepresentatives A μ p k := by
  induction k generalizing p with
  | zero => simp at hkp
  | succ k ih =>
    rcases lt_or_ge (finrank ℝ E : ℝ≥0∞) p with hnp | hpn
    · -- Above the dimension, order one suffices.
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact .of_finrank_lt hnp
      · exact (ih hp (hnp.trans_le (le_mul_of_one_le_left' (by exact_mod_cast hk)))).mono le_rfl
          k.le_succ
    · -- Otherwise one Sobolev embedding `W^{k+1,p₀}(V) → W^{k,q}(V)` keeps `k q > n`.
      obtain ⟨p₀, q, hp₀, hp₀p, hq, hexp, hq1, hkq⟩ :=
        exists_le_and_ne_top_and_inv_add_inv_eq_and_lt_mul hp hpn hkp
      have : Fact (1 ≤ p₀) := ⟨hp₀⟩
      have : Fact (1 ≤ q) := ⟨hq1.le⟩
      obtain ⟨T, hT⟩ := exists_sobolevEmbeddingL A μ hq hexp k
      exact ((ih hq1 hkq).of_chartValueL_ae_eq T hT).mono hp₀p le_rfl

/-- **Morrey's embedding for Sobolev sections: Hölder continuity in charts.** If
`(k - 1) p < n < k p`, where `n` is the dimension, then on every compact subset `K` of the image of
chart `i` the chart expression of the continuous representative of `w ∈ W^{k,p}(V)` is Hölder
continuous with exponent `k - n / p` and constant `C ‖w‖`, where `C` depends on `K` but not on
`w`. -/
theorem exists_forall_holderOnWith_coord_toSection_of_mul_lt_of_lt_mul
    (hk : ((k - 1 : ℕ) : ℝ≥0∞) * p < finrank ℝ E) (hkp : (finrank ℝ E : ℝ≥0∞) < k * p)
    (i : Fin A.n) {K : Set E} (hK : IsCompact K) (hKi : K ⊆ A.image i) :
    ∃ C : ℝ≥0, ∀ w : SobolevSection A μ p k, HolderOnWith (C * ‖w‖₊)
      ((k : ℝ≥0∞) - finrank ℝ E / p).toNNReal (A.coord i (toSection w)) K := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hkp
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hk
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.zero_add, Nat.cast_one, one_mul] at hkp ⊢
    exact exists_forall_holderOnWith_coord_toSection hkp i hK hKi
  -- `r` Sobolev embeddings at once give `W^{1+r,p}(V) → W^{1,q}(V)` with `n < q`.
  obtain ⟨q, hq, hexp, hnq, hα⟩ := exists_inv_add_mul_inv_eq_and_lt_and_sub_div_eq hr.ne' hk hkp
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  obtain ⟨T, hT⟩ := exists_sobolevEmbeddingL_of_inv_add_eq A μ 1 r hq hexp
  rw [← hα, Nat.add_comm r 1]
  exact exists_forall_holderOnWith_coord_toSection_of_chartValueL_ae_eq (.of_finrank_lt hnq) T hT
    (exists_forall_holderOnWith_coord_toSection hnq i hK hKi)

/-- **Morrey's embedding for Sobolev sections at an integer margin.** If `1 < p` and
`(k - 1) p = n`, where `n` is the dimension, so that the Morrey exponent `k - n / p` is `1`, then
for every `0 < β < 1`, on every compact subset `K` of the image of chart `i`, the chart expression
of the continuous representative of `w ∈ W^{k,p}(V)` is Hölder continuous with exponent `β` and
constant `C ‖w‖`, where `C` depends on `β` and `K` but not on `w`. -/
theorem exists_forall_holderOnWith_coord_toSection_of_mul_eq (hp : 1 < p)
    (hkp : ((k - 1 : ℕ) : ℝ≥0∞) * p = finrank ℝ E) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (i : Fin A.n) {K : Set E} (hK : IsCompact K) (hKi : K ⊆ A.image i) :
    ∃ C : ℝ≥0, ∀ w : SobolevSection A μ p k,
      HolderOnWith (C * ‖w‖₊) β (A.coord i (toSection w)) K := by
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · -- In dimension zero, `K` has at most one point.
    have : Subsingleton E := finrank_zero_iff.1 hn
    exact ⟨0, fun w ↦ subsingleton_of_subsingleton.holderOnWith _ _ _⟩
  -- Lower `p` to `p₀ = n / (k - β)`, whose Morrey exponent is `β`.
  obtain ⟨p₀, hp₀, hp₀p, hk₀, hkp₀, hβ⟩ :=
    exists_mul_lt_and_lt_mul_and_sub_div_eq hn hp hkp hβ0 hβ1
  have : Fact (1 ≤ p₀) := ⟨hp₀.le⟩
  have hC :=
    exists_forall_holderOnWith_coord_toSection_of_mul_lt_of_lt_mul (μ := μ) hk₀ hkp₀ i hK hKi
  rw [hβ, ENNReal.toNNReal_coe] at hC
  exact exists_forall_holderOnWith_coord_toSection_of_chartValueL_ae_eq
    (.of_finrank_lt_mul hp₀ hkp₀) _ (chartValueL_ofExponentLEL_ae_eq hp₀p) hC

/-- **Check.** In dimension `3`, `W^{2,2}(V)` embeds continuously into the Hölder space
`C^{0,1/2}(K; F)` on every compact subset `K` of a chart image: `(2 - 1) · 2 < 3 < 2 · 2` and the
Morrey exponent is `2 - 3/2 = 1/2`. -/
example [Fact (1 ≤ (2 : ℝ≥0∞))] (hE : finrank ℝ E = 3) (i : Fin A.n) (K : Set E)
    [CompactSpace K] (hKi : K ⊆ A.image i) :
    ∃ T : SobolevSection A μ 2 2 →L[ℝ] HolderSpace (1 / 2) K F,
      ∀ w (y : K), T w y = A.coord i (toSection w) y := by
  have hk : (((2 - 1 : ℕ) : ℝ≥0∞)) * 2 < finrank ℝ E := by rw [hE]; norm_num
  have hkp : (finrank ℝ E : ℝ≥0∞) < (2 : ℕ) * 2 := by rw [hE]; norm_num
  have hα : (((2 : ℕ) : ℝ≥0∞) - finrank ℝ E / 2).toNNReal = 1 / 2 := by
    rw [hE, ← NNReal.coe_inj, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_sub_of_le (by norm_num [ENNReal.div_le_iff]) (by norm_num),
      ENNReal.toReal_div]
    norm_num
  obtain ⟨C, hC⟩ := exists_forall_holderOnWith_coord_toSection_of_mul_lt_of_lt_mul (μ := μ)
    hk hkp i (isCompact_iff_compactSpace.2 ‹_›) hKi
  rw [hα] at hC
  exact ⟨coordHolderL (.of_finrank_lt_mul (by norm_num) hkp) i K hKi ⟨C, hC⟩,
    coordHolderL_apply_apply _ i K hKi _⟩

/-- **Check.** In dimension `2`, `(2 - 1) · 2 = 2`, so the Morrey exponent of `W^{2,2}(V)` is the
integer `1`: its chart expressions are `β`-Hölder on compact subsets of the chart images for every
`0 < β < 1`. -/
example [Fact (1 ≤ (2 : ℝ≥0∞))] (hE : finrank ℝ E = 2) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (i : Fin A.n) {K : Set E} (hK : IsCompact K) (hKi : K ⊆ A.image i) :
    ∃ C : ℝ≥0, ∀ w : SobolevSection A μ 2 2,
      HolderOnWith (C * ‖w‖₊) β (A.coord i (toSection w)) K :=
  exists_forall_holderOnWith_coord_toSection_of_mul_eq (by norm_num) (by rw [hE]; norm_num) hβ0 hβ1
    i hK hKi

/-! ### Morrey's embedding into the Hölder space of sections -/

section HolderSection

variable (B : FiniteBundleAtlas E M F V) {m : ℕ} {α : ℝ≥0}

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The reading in a chart of `B` of the continuous representative, at a point of the domain of the
chart, depends continuously on the element of `W^{k,p}(V)`. -/
private theorem continuous_coord_chart_toSection (h : HasContinuousRepresentatives A μ p k)
    {i : Fin B.n} {x : M} (hx : x ∈ B.dom i) :
    Continuous fun w : SobolevSection A μ p k ↦ B.coord i (toSection w) (B.chart i x) := by
  refine (((B.triv i).continuousLinearMapAt ℝ x).continuous.comp (evalL h x).continuous).congr
    fun w ↦ ?_
  rw [Function.comp_apply, evalL_apply, B.coord_chart _ hx,
    (B.triv i).continuousLinearMapAt_apply_of_mem ℝ (B.dom_subset_baseSet i hx)]

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The linear map underlying `TauCeti.SobolevSection.toHolderSectionL`. -/
private def toHolderSectionₗ (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w)) :
    SobolevSection A μ p k →ₗ[ℝ] HolderSection B m α where
  toFun w := HolderSection.ofSection (toSection w) (hs w)
  map_add' w v := HolderSection.ext <| by
    rw [map_add, HolderSection.toSection_ofSection, HolderSection.toSection_ofSection,
      HolderSection.toSection_ofSection, toSection_add h]
  map_smul' c w := HolderSection.ext <| by
    rw [map_smul, HolderSection.toSection_ofSection, HolderSection.toSection_ofSection,
      RingHom.id_apply, toSection_smul h]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem toSection_toHolderSectionₗ (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w))
    (w : SobolevSection A μ p k) :
    HolderSection.toSection (toHolderSectionₗ B h hs w) = toSection w :=
  HolderSection.toSection_ofSection _ _

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- **Sobolev sections of class `C^{m,α}` as a bounded operator.** If the continuous
representative of every element of `W^{k,p}(V)` has `C^{m,α}` readings in the charts of a finite
bundle atlas `B`, then sending an element to its continuous representative is a bounded operator
`W^{k,p}(V) → C^{m,α}(V)` (`TauCeti.SobolevSection.toSection_toHolderSectionL`). -/
def toHolderSectionL (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w)) :
    SobolevSection A μ p k →L[ℝ] HolderSection B m α where
  toLinearMap := toHolderSectionₗ B h hs
  cont := HolderSection.continuous_of_continuous_coord_chart _ fun _ _ hx ↦
    (continuous_coord_chart_toSection B h hx).congr fun w ↦ by rw [toSection_toHolderSectionₗ]

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The operator `TauCeti.SobolevSection.toHolderSectionL` sends an element of `W^{k,p}(V)` to its
continuous representative. -/
@[simp]
theorem toSection_toHolderSectionL (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w))
    (w : SobolevSection A μ p k) :
    HolderSection.toSection (toHolderSectionL B h hs w) = toSection w :=
  toSection_toHolderSectionₗ B h hs w

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- **Compactness into Hölder spaces of sections of smaller exponent.** For `β < α`, the operator
`TauCeti.SobolevSection.toHolderSectionL` into `C^{0,α}(V)` followed by the inclusion into
`C^{0,β}(V)` is a compact operator, by the compactness of that inclusion
(`TauCeti.HolderSection.isCompactOperator_inclusionL`). -/
theorem isCompactOperator_inclusionL_comp_toHolderSectionL
    (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection 0 α (toSection w)) {β : ℝ≥0}
    (hβ : β < α) :
    IsCompactOperator (HolderSection.inclusionL B hβ.le ∘L toHolderSectionL B h hs) :=
  (HolderSection.isCompactOperator_inclusionL hβ).comp_clm _

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- On the image of chart `i`, the reading of the continuous representative of `w ∈ W^{k+1,p}(V)`,
for `p` above the dimension, combines the basis vectors of the model fibre with the precise
representatives of the chart-`i` components of `w`. -/
private theorem eqOn_coord_toSection_sum_preciseRepresentative
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (k : ℕ) (w : SobolevSection A μ p (k + 1)) (i : Fin A.n) :
    EqOn (A.coord i (toSection w)) (fun y ↦ ∑ l, preciseRepresentative μ
      (Wkp.value (k + 1) ((w : A.sectionChartData.SobolevData μ p (k + 1)) i l)) y •
        finBasis ℝ F l) (A.image i) := by
  have h : HasContinuousRepresentatives A μ p (k + 1) :=
    (HasContinuousRepresentatives.of_finrank_lt hp).mono le_rfl (Nat.le_add_left 1 k)
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ (A.image i).isOpen
    (A.continuousOn_coord (continuous_toSection h w) i)
    (continuousOn_finsetSum _ fun l _ ↦
      ((Wkp.contDiffOn_preciseRepresentative hp k _).continuousOn).smul continuousOn_const)
  refine (chartValueL_ae_eq_coord_toSection h w i).symm.trans ?_
  filter_upwards [A.sectionChartData.chartValueL_apply_ae μ p (k + 1) i w,
    ae_all_iff.2 fun l ↦ Wkp.ae_eq_preciseRepresentative (k + 1)
      ((w : A.sectionChartData.SobolevData μ p (k + 1)) i l)] with y hy hl
  rw [hy]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hl l]

omit [T2Space M] in
/-- **Morrey's embedding of order `k` into the Hölder space of sections.** For `n < p ≤ ∞`, where
`n` is the dimension, the continuous representative of every element of `W^{k+1,p}(V)` is of class
`C^{k,α}` for the Morrey exponent `α = 1 - n / p`, in the charts of every finite bundle atlas `B`:
its readings are `Cᵏ`, with bounded derivatives through order `k` and an `α`-Hölder `k`-th
derivative on the whole chart images. At `p = ∞` the exponent is `1`: `W^{k+1,∞}(V)` embeds into
`C^{k,1}(V)`. With `TauCeti.SobolevSection.toHolderSectionL` this is a bounded operator
`W^{k+1,p}(V) → C^{k,α}(V)`. -/
theorem memHolderSection_toSection_of_finrank_lt (hp : (finrank ℝ E : ℝ≥0∞) < p) (k : ℕ)
    (w : SobolevSection A μ p (k + 1)) :
    B.MemHolderSection k ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal (toSection w) := by
  refine FiniteBundleAtlas.memHolderSection_of_forall_exists_opens (A := A) (n := ∞) B
    ((ENNReal.toNNReal_mono ENNReal.one_ne_top tsub_le_self).trans_eq ENNReal.toNNReal_one)
    (by simp) fun x ↦ ?_
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  -- On the chart image, the reading is the combination `g` of the precise representatives of the
  -- components of `w`, which is `C^{k,α}` on a neighbourhood of every compact subset.
  set G : Fin (finrank ℝ F) → E → ℝ := fun l ↦ preciseRepresentative μ
    (Wkp.value (k + 1) ((w : A.sectionChartData.SobolevData μ p (k + 1)) i l))
  have hG (l : Fin (finrank ℝ F)) : ContDiffOn ℝ k (G l) (A.image i) :=
    Wkp.contDiffOn_preciseRepresentative hp k _
  set g : E → F := fun y ↦ ∑ l, G l y • finBasis ℝ F l
  have hg : ContDiffOn ℝ k g (A.image i) := ContDiffOn.sum fun l _ ↦ (hG l).smul contDiffOn_const
  obtain ⟨U, hxU, hU, f, hf⟩ := (CkHolderSpaceLoc.ofContDiffOn
    (α := ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal) g hg fun K hKi hK ↦ by
      choose C hC using fun l ↦
        Wkp.exists_holderOnWith_iteratedFDeriv_preciseRepresentative_of_isCompact hp k
          ((w : A.sectionChartData.SobolevData μ p (k + 1)) i l) hK hKi
      exact ⟨_, holderOnWith_iteratedFDeriv_sum_smul_const (fun l ↦ finBasis ℝ F l)
        (fun l z hz ↦ (hG l).contDiffAt ((A.image i).isOpen.mem_nhds (hKi hz))) hC⟩)
    |>.exists_ckHolderSpaceOn (singleton_subset_iff.2 (A.mem_image.2 ⟨x, hi, rfl⟩))
      isCompact_singleton
  refine ⟨i, hi, U, singleton_subset_iff.1 hxU, f, fun y ↦ ?_⟩
  rw [hf, CkHolderSpaceLoc.ofContDiffOn_apply]
  exact (eqOn_coord_toSection_sum_preciseRepresentative hp k w i (hU y.property)).symm

omit [T2Space M] in
/-- **`W^{k+1,∞}` sections are `C^{k,1}`.** The continuous representative of every element of
`W^{k+1,∞}(V)` has readings with Lipschitz `k`-th derivatives, in the charts of every finite bundle
atlas `B`: it is of class `C^{k,1}`. This is the case `p = ∞` of
`TauCeti.SobolevSection.memHolderSection_toSection_of_finrank_lt`. -/
theorem memHolderSection_toSection_of_top (k : ℕ) (w : SobolevSection A μ ∞ (k + 1)) :
    B.MemHolderSection k 1 (toSection w) := by
  simpa only [ENNReal.div_top, tsub_zero, ENNReal.toNNReal_one] using
    memHolderSection_toSection_of_finrank_lt B (ENNReal.natCast_lt_top _) k w

/-- **Morrey's embedding into the Hölder space of sections.** If `(k - 1) p < n < k p`, where `n`
is the dimension, the continuous representative of every element of `W^{k+j,p}(V)` is of class
`C^{j,α}` for the Morrey exponent `α = k - n / p`, in the charts of every finite bundle atlas `B`:
its readings are `Cʲ`, with bounded derivatives through order `j` and an `α`-Hölder `j`-th
derivative on the whole chart images. With `TauCeti.SobolevSection.toHolderSectionL` this is a
bounded operator `W^{k+j,p}(V) → C^{j,α}(V)`. -/
theorem memHolderSection_toSection_of_mul_lt_of_lt_mul
    (hk : ((k - 1 : ℕ) : ℝ≥0∞) * p < finrank ℝ E) (hkp : (finrank ℝ E : ℝ≥0∞) < k * p) (j : ℕ)
    (w : SobolevSection A μ p (k + j)) :
    B.MemHolderSection j ((k : ℝ≥0∞) - finrank ℝ E / p).toNNReal (toSection w) := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hkp
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hk
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- Above the dimension, `W^{j+1,p}(V)` embeds directly.
    generalize hm : 0 + 1 + j = m at w
    obtain rfl : m = j + 1 := by omega
    rw [Nat.zero_add, Nat.cast_one, one_mul] at hkp
    rw [Nat.zero_add, Nat.cast_one]
    exact memHolderSection_toSection_of_finrank_lt B hkp j w
  -- `r` Sobolev embeddings at once give `W^{j+1+r,p}(V) → W^{j+1,q}(V)` with `n < q`.
  obtain ⟨q, hq, hexp, hnq, hα⟩ := exists_inv_add_mul_inv_eq_and_lt_and_sub_div_eq hr.ne' hk hkp
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  obtain ⟨T, hT⟩ : ∃ T : SobolevSection A μ p (r + 1 + j) →L[ℝ] SobolevSection A μ q (j + 1),
      ∀ w i, A.sectionChartData.chartValueL μ q (j + 1) i (T w) =ᵐ[μ.restrict (A.image i)]
        A.sectionChartData.chartValueL μ p (r + 1 + j) i w := by
    rw [show r + 1 + j = j + 1 + r by omega]
    exact exists_sobolevEmbeddingL_of_inv_add_eq A μ (j + 1) r hq hexp
  rw [← hα, ← toSection_eq_of_chartValueL_ae_eq
    ((HasContinuousRepresentatives.of_finrank_lt hnq).mono le_rfl (Nat.le_add_left 1 j)) (hT w)]
  exact memHolderSection_toSection_of_finrank_lt B hnq j (T w)

/-- **Morrey's embedding into the Hölder space of sections at an integer margin.** If `1 < p` and
`(k - 1) p = n`, where `n` is the dimension, so that the Morrey exponent `k - n / p` is `1`, then
for every `0 < β < 1` the continuous representative of every element of `W^{k+j,p}(V)` is of class
`C^{j,β}` in the charts of every finite bundle atlas `B`. The Lipschitz endpoint `β = 1` is not
claimed, and fails in general. -/
theorem memHolderSection_toSection_of_mul_eq (hp : 1 < p)
    (hkp : ((k - 1 : ℕ) : ℝ≥0∞) * p = finrank ℝ E) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) (j : ℕ)
    (w : SobolevSection A μ p (k + j)) : B.MemHolderSection j β (toSection w) := by
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · -- In dimension zero every section is of class `C^{j,β}`.
    have : Subsingleton E := finrank_zero_iff.1 hn
    exact B.memHolderSection_of_subsingleton _
  -- Lower `p` to `p₀ = n / (k - β)`, whose Morrey exponent is `β`.
  obtain ⟨p₀, hp₀, hp₀p, hk₀, hkp₀, hβ⟩ :=
    exists_mul_lt_and_lt_mul_and_sub_div_eq hn hp hkp hβ0 hβ1
  have : Fact (1 ≤ p₀) := ⟨hp₀.le⟩
  have hc : HasContinuousRepresentatives A μ p (k + j) :=
    (HasContinuousRepresentatives.of_finrank_lt_mul hp₀ (hkp₀.trans_le
      (mul_le_mul_left (by exact_mod_cast Nat.le_add_right k j) p₀))).mono hp₀p le_rfl
  have h := memHolderSection_toSection_of_mul_lt_of_lt_mul (μ := μ) B hk₀ hkp₀ j
    (A.sectionChartData.ofExponentLEL μ (k + j) hp₀p w)
  rwa [hβ, ENNReal.toNNReal_coe, toSection_ofExponentLEL hp₀p hc] at h

/-! ### Compactness on strict exponent margins -/

/-- **Compactness on a strict exponent margin.** If the continuous representative of every
element of `W^{k,p}(V)` is of class `C^{m,α}` in the charts of a finite bundle atlas `B`, for some
`α ≤ 1`, then for every `β < α` the bounded operator `W^{k,p}(V) → C^{m,β}(V)` sending an element
to its continuous representative is compact. -/
theorem isCompactOperator_toHolderSectionL_of_lt (h : HasContinuousRepresentatives A μ p k)
    {β : ℝ≥0} (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m β (toSection w))
    (hα : α ≤ 1) (hβα : β < α)
    (hsα : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w)) :
    IsCompactOperator (toHolderSectionL B h hs) := by
  -- The operator into `C^{m,β}(V)` factors through the compact inclusion of `C^{m,α}(V)`.
  have heq : toHolderSectionL B h hs =
      HolderSection.inclusionL B hβα.le ∘L toHolderSectionL B h hsα :=
    ContinuousLinearMap.ext fun w ↦ HolderSection.ext (by simp)
  rw [heq, ContinuousLinearMap.coe_comp]
  exact (HolderSection.isCompactOperator_inclusionL_of_le_one (n := ∞) hα (by simp) hβα).comp_clm _

/-- **Compactness of Morrey's embedding of every order.** If `(k - 1) p < n < k p`, where `n` is
the dimension, then for every `β` below the Morrey exponent `k - n / p` the bounded operator
`W^{k+j,p}(V) → C^{j,β}(V)` sending an element to its continuous representative is compact, for
every finite bundle atlas `B`. -/
theorem isCompactOperator_toHolderSectionL_of_mul_lt_of_lt_mul {j : ℕ}
    (h : HasContinuousRepresentatives A μ p (k + j))
    (hk : ((k - 1 : ℕ) : ℝ≥0∞) * p < finrank ℝ E) (hkp : (finrank ℝ E : ℝ≥0∞) < k * p) {β : ℝ≥0}
    (hs : ∀ w : SobolevSection A μ p (k + j), B.MemHolderSection j β (toSection w))
    (hβ : β < ((k : ℝ≥0∞) - finrank ℝ E / p).toNNReal) :
    IsCompactOperator (toHolderSectionL B h hs) :=
  isCompactOperator_toHolderSectionL_of_lt B h hs
    (toNNReal_natCast_sub_div_le_one (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hk.le) hβ
    (memHolderSection_toSection_of_mul_lt_of_lt_mul B hk hkp j)

/-- **Compactness of Morrey's embedding at an integer margin.** If `1 < p` and `(k - 1) p = n`,
where `n` is the dimension, so that the Morrey exponent `k - n / p` is `1`, then for every `β < 1`
the bounded operator `W^{k+j,p}(V) → C^{j,β}(V)` sending an element to its continuous
representative is compact, for every finite bundle atlas `B`. -/
theorem isCompactOperator_toHolderSectionL_of_mul_eq {j : ℕ}
    (h : HasContinuousRepresentatives A μ p (k + j)) (hp : 1 < p)
    (hkp : ((k - 1 : ℕ) : ℝ≥0∞) * p = finrank ℝ E) {β : ℝ≥0}
    (hs : ∀ w : SobolevSection A μ p (k + j), B.MemHolderSection j β (toSection w))
    (hβ : β < 1) : IsCompactOperator (toHolderSectionL B h hs) := by
  obtain ⟨α, hβα, hα⟩ := exists_between hβ
  exact isCompactOperator_toHolderSectionL_of_lt B h hs hα.le hβα
    (memHolderSection_toSection_of_mul_eq B hp hkp (pos_of_gt hβα) hα j)

/-- **Compactness of Morrey's embedding above the dimension.** For `n < p ≤ ∞`, where `n` is the
dimension, and every `β` below the Morrey exponent `1 - n / p`, the bounded operator
`W^{j+1,p}(V) → C^{j,β}(V)` sending an element to its continuous representative is compact, for
every finite bundle atlas `B`. -/
theorem isCompactOperator_toHolderSectionL_of_finrank_lt {j : ℕ}
    (h : HasContinuousRepresentatives A μ p (j + 1)) (hp : (finrank ℝ E : ℝ≥0∞) < p) {β : ℝ≥0}
    (hs : ∀ w : SobolevSection A μ p (j + 1), B.MemHolderSection j β (toSection w))
    (hβ : β < ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal) :
    IsCompactOperator (toHolderSectionL B h hs) :=
  isCompactOperator_toHolderSectionL_of_lt B h hs
    ((ENNReal.toNNReal_mono ENNReal.one_ne_top tsub_le_self).trans_eq ENNReal.toNNReal_one) hβ
    (memHolderSection_toSection_of_finrank_lt B hp j)

/-- **Compactness of the embedding of `W^{j+1,∞}` sections.** For every `β < 1`, the bounded
operator `W^{j+1,∞}(V) → C^{j,β}(V)` sending an element to its continuous representative is
compact, for every finite bundle atlas `B`. This is the case `p = ∞` of
`TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_finrank_lt`. -/
theorem isCompactOperator_toHolderSectionL_of_top {j : ℕ}
    (h : HasContinuousRepresentatives A μ ∞ (j + 1)) {β : ℝ≥0}
    (hs : ∀ w : SobolevSection A μ ∞ (j + 1), B.MemHolderSection j β (toSection w))
    (hβ : β < 1) : IsCompactOperator (toHolderSectionL B h hs) :=
  isCompactOperator_toHolderSectionL_of_lt B h hs le_rfl hβ (memHolderSection_toSection_of_top B j)

/-- **Check.** In dimension `3`, `W^{2,2}(V)` embeds continuously into the Hölder space
`C^{0,1/2}(V)` of sections, for every finite bundle atlas `B`. -/
example [Fact (1 ≤ (2 : ℝ≥0∞))] (hE : finrank ℝ E = 3) :
    ∃ T : SobolevSection A μ 2 2 →L[ℝ] HolderSection B 0 (1 / 2),
      ∀ w, HolderSection.toSection (T w) = toSection w := by
  have hk : (((2 - 1 : ℕ) : ℝ≥0∞)) * 2 < finrank ℝ E := by rw [hE]; norm_num
  have hkp : (finrank ℝ E : ℝ≥0∞) < (2 : ℕ) * 2 := by rw [hE]; norm_num
  have hα : (((2 : ℕ) : ℝ≥0∞) - finrank ℝ E / 2).toNNReal = 1 / 2 := by
    rw [hE, ← NNReal.coe_inj, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_sub_of_le (by norm_num [ENNReal.div_le_iff]) (by norm_num),
      ENNReal.toReal_div]
    norm_num
  have hs := memHolderSection_toSection_of_mul_lt_of_lt_mul (μ := μ) (A := A) B hk hkp 0
  rw [hα] at hs
  exact ⟨toHolderSectionL B (.of_finrank_lt_mul (by norm_num) hkp) hs,
    toSection_toHolderSectionL B _ hs⟩

/-- **Check.** In dimension `2`, the Morrey exponent of `W^{2,2}(V)` is the integer `1`, and
`W^{2,2}(V)` embeds continuously into the Hölder space `C^{0,β}(V)` of sections for every
`0 < β < 1`, for every finite bundle atlas `B`. -/
example [Fact (1 ≤ (2 : ℝ≥0∞))] (hE : finrank ℝ E = 2) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ T : SobolevSection A μ 2 2 →L[ℝ] HolderSection B 0 β,
      ∀ w, HolderSection.toSection (T w) = toSection w :=
  ⟨toHolderSectionL B (.of_finrank_lt_mul (by norm_num) (by rw [hE]; norm_num))
      (memHolderSection_toSection_of_mul_eq B (by norm_num) (by rw [hE]; norm_num) hβ0 hβ1 0),
    toSection_toHolderSectionL B _ _⟩

/-- **Check.** In dimension `3`, `W^{3,2}(V)` embeds continuously into the Hölder space
`C^{1,1/2}(V)` of sections: `W^{2+1,2}` with `(2 - 1) · 2 < 3 < 2 · 2` and Morrey exponent
`2 - 3/2 = 1/2`, so the readings have `1/2`-Hölder first derivatives. -/
example [Fact (1 ≤ (2 : ℝ≥0∞))] (hE : finrank ℝ E = 3) :
    ∃ T : SobolevSection A μ 2 3 →L[ℝ] HolderSection B 1 (1 / 2),
      ∀ w, HolderSection.toSection (T w) = toSection w := by
  have hk : (((2 - 1 : ℕ) : ℝ≥0∞)) * 2 < finrank ℝ E := by rw [hE]; norm_num
  have hkp : (finrank ℝ E : ℝ≥0∞) < (2 : ℕ) * 2 := by rw [hE]; norm_num
  have hα : (((2 : ℕ) : ℝ≥0∞) - finrank ℝ E / 2).toNNReal = 1 / 2 := by
    rw [hE, ← NNReal.coe_inj, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_sub_of_le (by norm_num [ENNReal.div_le_iff]) (by norm_num),
      ENNReal.toReal_div]
    norm_num
  have hs := memHolderSection_toSection_of_mul_lt_of_lt_mul (μ := μ) (A := A) B hk hkp 1
  rw [hα] at hs
  exact ⟨toHolderSectionL B (.of_finrank_lt_mul (by norm_num) (by rw [hE]; norm_num)) hs,
    toSection_toHolderSectionL B _ hs⟩

/-- **Check.** In dimension `3`, the embedding `W^{3,2}(V) → C^{1,1/4}(V)` is compact, for every
finite bundle atlas `B`: `1/4` is below the Morrey exponent `2 - 3/2 = 1/2` of `W^{2+1,2}`. -/
example [Fact (1 ≤ (2 : ℝ≥0∞))] (hE : finrank ℝ E = 3) :
    ∃ T : SobolevSection A μ 2 3 →L[ℝ] HolderSection B 1 (1 / 4),
      IsCompactOperator T ∧ ∀ w, HolderSection.toSection (T w) = toSection w := by
  have hk : (((2 - 1 : ℕ) : ℝ≥0∞)) * 2 < finrank ℝ E := by rw [hE]; norm_num
  have hkp : (finrank ℝ E : ℝ≥0∞) < (2 : ℕ) * 2 := by rw [hE]; norm_num
  have hβ : (1 / 4 : ℝ≥0) < (((2 : ℕ) : ℝ≥0∞) - finrank ℝ E / 2).toNNReal := by
    rw [hE]
    norm_num [← NNReal.coe_lt_coe, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_sub_of_le,
      ENNReal.div_le_iff, ENNReal.toReal_div, ENNReal.toNNReal_ofNat]
    rw [NNReal.coe_sub (by rw [div_le_iff₀ (by norm_num)]; norm_num)]
    norm_num
  have hc : HasContinuousRepresentatives A μ 2 (2 + 1) :=
    .of_finrank_lt_mul (by norm_num) (by rw [hE]; norm_num)
  have hs (w : SobolevSection A μ 2 (2 + 1)) : B.MemHolderSection 1 (1 / 4) (toSection w) :=
    (memHolderSection_toSection_of_mul_lt_of_lt_mul B hk hkp 1 w).mono_exponent hβ.le
  exact ⟨toHolderSectionL B hc hs,
    isCompactOperator_toHolderSectionL_of_mul_lt_of_lt_mul B hc hk hkp hs hβ,
    toSection_toHolderSectionL B hc hs⟩

end HolderSection

end SobolevSection

end TauCeti
