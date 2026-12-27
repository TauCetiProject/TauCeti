/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Bounded families, bounded real functions and Blackwell's sufficient conditions

The Banach space `TauCeti.BoundedFn ι` of bounded real functions on `ι` with the sup norm is
Mathlib's `lp (fun _ : ι ↦ ℝ) ∞`. Adding `c • 1` to such a function raises each of its values by
the constant `c` (`lp.infty_coeFn_add_smul_one`). The absolute value of each value is at most the
sup norm (`lp.infty_abs_apply_le_norm`), so the values are bounded above
(`lp.infty_bddAbove_range`). A separable subset of `TauCeti.BoundedFn T` is normed by countably
many coordinates (`TauCeti.BoundedFn.exists_countable_norm_sub_le_of_isSeparable`): on it the
supremum norm of a difference is the supremum of `|z t - w t|` over a fixed countable set of
coordinates, and the extended norm of each element is the supremum of `‖z t‖ₑ` over such a set
(`TauCeti.BoundedFn.exists_countable_eNorm_eq_iSup_of_isSeparable`).

This file proves Blackwell's sufficient conditions (`lp.lipschitzWith_of_mono_of_le_add_const`):
an operator on `lp (fun _ : ι ↦ ℝ) ∞` that is monotone and raises by at most `γ c` when its
argument is raised by a constant `c ≥ 0` is `γ`-Lipschitz. The Bellman operators of a discounted
Markov decision process are contractions for this reason. A function at most its image under
a monotone operator lies below every limit of the operator's iterates from it
(`lp.infty_le_of_le_map_of_tendsto_iterate`), and dually a function at least its image lies above
every such limit (`lp.infty_ge_of_map_le_of_tendsto_iterate`). Evaluation is jointly continuous at
points of continuity: if `hₙ → v` in the sup norm, `v` is continuous at `ξ` and `aₙ → ξ`, then
`hₙ(aₙ) → v(ξ)` (`lp.infty_tendsto_apply`).

The coordinatewise supremum of absolute values `TauCeti.BoundedFn.iSupAbs x`, with value
`⨆ k, |x k i|` at `i`, is again a bounded real function when the family `x` has bounded norms,
and its norm is `⨆ k, ‖x k‖` (`TauCeti.BoundedFn.norm_iSupAbs`, and
`TauCeti.BoundedFn.eNorm_iSupAbs` for extended norms). It is `1`-Lipschitz on finite families
(`TauCeti.BoundedFn.lipschitzWith_iSupAbs`), and for a totally bounded family it is the norm
limit of the suprema over finite subfamilies
(`TauCeti.BoundedFn.tendsto_iSupAbs_finset_of_totallyBounded`). These facts give the strong
measurability of coordinatewise running maxima of `ℓ^∞`-valued processes.

For any `ρ : T → T → ℝ`, `TauCeti.BoundedFn.uniformContinuousSet ρ` is the set `UC(T, ρ)` of
elements of `ℓ^∞(T)` that are uniformly continuous with respect to `ρ`. It is a closed linear
subspace of `ℓ^∞(T)` (`TauCeti.BoundedFn.isClosed_uniformContinuousSet`,
`TauCeti.BoundedFn.zero_mem_uniformContinuousSet`, `TauCeti.BoundedFn.add_mem_uniformContinuousSet`,
`TauCeti.BoundedFn.smul_mem_uniformContinuousSet`), coincides with uniform continuity when
`ρ = dist` (`TauCeti.BoundedFn.mem_uniformContinuousSet_dist_iff`), and is separable whenever
`(T, ρ)` is totally bounded (`TauCeti.BoundedFn.isSeparable_uniformContinuousSet`). For any finite
type `ι` and map `π : T → ι`, `TauCeti.BoundedFn.precompCLM π` is the continuous linear
precomposition map `(ι → ℝ) →L[ℝ] ℓ^∞(T)`. On any
totally bounded subset `K ⊆ ℓ^∞(T)`, finitely many coordinates approximate every coordinate
simultaneously (`TauCeti.BoundedFn.exists_finset_forall_abs_sub_lt_of_totallyBounded`).

For a family of normed rings `B i`, the sup norm on Mathlib's ring `lp B ∞` of bounded families is
power-multiplicative when the norm of each `B i` is (`lp.isPowMul_norm_infty`), and it is
ultrametric when the norm of each `B i` is. A pointwise bounded family of algebra homomorphisms
`C → B i` is an algebra homomorphism `C → lp B ∞` (`lp.piAlgHom`).

## References

* D. Blackwell, *Discounted dynamic programming*, Ann. Math. Statist. **36** (1965), 226–235,
  Theorem 5.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

/-- The Banach space of bounded real functions on `ι` with the sup norm: Mathlib's `lp` space of
real families with exponent `∞`. -/
abbrev BoundedFn (ι : Type*) : Type _ := lp (fun _ : ι ↦ ℝ) ∞

end TauCeti

namespace lp

section BoundedFamilies

variable {ι : Type*}

/-- The sup norm on the bounded families in ultrametric normed groups is ultrametric. -/
instance isUltrametricDist_infty {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, IsUltrametricDist (E i)] : IsUltrametricDist (lp E ∞) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦
    norm_le_of_forall_le (le_max_of_le_left (norm_nonneg x)) fun i ↦
      (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans <|
        max_le_max (norm_apply_le_norm ENNReal.top_ne_zero x i)
          (norm_apply_le_norm ENNReal.top_ne_zero y i)

variable {B : ι → Type*} [∀ i, NormedRing (B i)] [∀ i, NormOneClass (B i)]

/-- The sup norm on the bounded families in normed rings with power-multiplicative norms is
power-multiplicative. -/
theorem isPowMul_norm_infty (hB : ∀ i, IsPowMul (norm : B i → ℝ)) :
    IsPowMul (norm : lp B ∞ → ℝ) := by
  intro x n hn
  rw [norm_eq_ciSup, norm_eq_ciSup,
    Real.iSup_pow_of_ne_zero (fun i ↦ norm_nonneg (x i)) (Nat.one_le_iff_ne_zero.mp hn)]
  exact iSup_congr fun i ↦ by simpa using hB i (x i) hn

variable {𝕜 C : Type*} [NormedField 𝕜] [∀ i, NormedAlgebra 𝕜 (B i)] [Semiring C] [Algebra 𝕜 C]

/-- A pointwise bounded family of algebra homomorphisms `C → B i`, as an algebra homomorphism
into the algebra `lp B ∞` of bounded families. -/
def piAlgHom (f : ∀ i, C →ₐ[𝕜] B i) (hf : ∀ c, Memℓp (fun i ↦ f i c) ∞) : C →ₐ[𝕜] lp B ∞ where
  toFun c := ⟨fun i ↦ f i c, hf c⟩
  map_one' := lp.ext (funext fun i ↦ map_one (f i))
  map_mul' x y := lp.ext (funext fun i ↦ map_mul (f i) x y)
  map_zero' := lp.ext (funext fun i ↦ map_zero (f i))
  map_add' x y := lp.ext (funext fun i ↦ map_add (f i) x y)
  commutes' r := lp.ext (funext fun i ↦ AlgHom.commutes (f i) r)

@[simp]
theorem piAlgHom_apply_apply (f : ∀ i, C →ₐ[𝕜] B i) (hf : ∀ c, Memℓp (fun i ↦ f i c) ∞) (c : C)
    (i : ι) : piAlgHom f hf c i = f i c := (rfl)

end BoundedFamilies

end lp

namespace lp

variable {ι : Type*}

/-- Adding `c • 1` to a bounded real function raises each of its values by the constant `c`. -/
theorem infty_coeFn_add_smul_one (v : lp (fun _ : ι ↦ ℝ) ∞) (c : ℝ) :
    ⇑(v + c • 1) = fun i ↦ v i + c := by
  ext i
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_one, Pi.add_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one]

/-- The absolute value of each value of a bounded real function is at most its sup norm. -/
theorem infty_abs_apply_le_norm (v : lp (fun _ : ι ↦ ℝ) ∞) (i : ι) : |v i| ≤ ‖v‖ :=
  (Real.norm_eq_abs _).symm.trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero v i)

/-- The values of a bounded real function are bounded above. -/
theorem infty_bddAbove_range (v : lp (fun _ : ι ↦ ℝ) ∞) : BddAbove (Set.range (v : ι → ℝ)) :=
  ⟨‖v‖, by
    rintro _ ⟨i, rfl⟩
    exact (le_abs_self _).trans (infty_abs_apply_le_norm v i)⟩

/-- The distance between two values of bounded real functions at a common point is at most the
sup norm of their difference. -/
theorem infty_abs_apply_sub_le_norm (v w : lp (fun _ : ι ↦ ℝ) ∞) (i : ι) :
    |v i - w i| ≤ ‖v - w‖ := by
  simpa using infty_abs_apply_le_norm (v - w) i

/-- The oscillation of a bounded real function between `i` and `j` is bounded by the oscillation
of another bounded real function plus twice the sup norm of their difference. -/
theorem infty_abs_apply_sub_apply_le (v w : lp (fun _ : ι ↦ ℝ) ∞) (i j : ι) :
    |v i - v j| ≤ |w i - w j| + 2 * ‖v - w‖ := by
  have h1 : |v i - w i| ≤ ‖v - w‖ := infty_abs_apply_sub_le_norm v w i
  have h2 : |w j - v j| ≤ ‖v - w‖ := by rw [abs_sub_comm]; exact infty_abs_apply_sub_le_norm v w j
  linarith [abs_sub_le (v i) (w i) (v j), abs_sub_le (w i) (w j) (v j)]

/-- The values of a bounded real function along a map `f` are bounded above. -/
theorem infty_bddAbove_range_comp {κ : Type*} (v : lp (fun _ : ι ↦ ℝ) ∞) (f : κ → ι) :
    BddAbove (Set.range fun k ↦ v (f k)) :=
  (infty_bddAbove_range v).mono (Set.range_comp_subset_range f v)

/-- **Blackwell's sufficient conditions.** An operator on the bounded real functions that is
monotone and raises by at most `γ * c` when its argument is raised by the constant `c ≥ 0` is
`γ`-Lipschitz for the sup norm. -/
theorem lipschitzWith_of_mono_of_le_add_const {γ : ℝ≥0}
    {T : lp (fun _ : ι ↦ ℝ) ∞ → lp (fun _ : ι ↦ ℝ) ∞}
    (mono : ∀ ⦃v w : lp (fun _ : ι ↦ ℝ) ∞⦄, (∀ i, v i ≤ w i) → ∀ i, T v i ≤ T w i)
    (le_add_const :
      ∀ (v : lp (fun _ : ι ↦ ℝ) ∞) (c : ℝ), 0 ≤ c → ∀ i, T (v + c • 1) i ≤ T v i + γ * c) :
    LipschitzWith γ T := by
  have key (v w : lp (fun _ : ι ↦ ℝ) ∞) (i : ι) : T v i - T w i ≤ γ * ‖v - w‖ := by
    have hle (j : ι) : v j ≤ (w + ‖v - w‖ • 1 : lp (fun _ : ι ↦ ℝ) ∞) j := by
      have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (v - w) j
      simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h
      rw [infty_coeFn_add_smul_one]
      linarith [le_abs_self (v j - w j)]
    linarith [mono hle i, le_add_const w ‖v - w‖ (norm_nonneg _) i]
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun i ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨key v w i, norm_sub_rev v w ▸ key w v i⟩

open Filter Topology in
/-- A bounded real function `v` that is at most its image `T v` under a monotone operator `T` on
the bounded real functions is at most every limit of the iterates of `T` from `v`. -/
theorem infty_le_of_le_map_of_tendsto_iterate
    {T : lp (fun _ : ι ↦ ℝ) ∞ → lp (fun _ : ι ↦ ℝ) ∞}
    (mono : ∀ ⦃v w : lp (fun _ : ι ↦ ℝ) ∞⦄, (∀ i, v i ≤ w i) → ∀ i, T v i ≤ T w i)
    {v w : lp (fun _ : ι ↦ ℝ) ∞} (hv : ∀ i, v i ≤ T v i)
    (hw : Tendsto (fun k ↦ T^[k] v) atTop (𝓝 w)) (i : ι) : v i ≤ w i := by
  -- By definition, `≤` of the lifted preorder is the pointwise `≤` of the coercions.
  let : Preorder (lp (fun _ : ι ↦ ℝ) ∞) := Preorder.lift fun u : lp (fun _ : ι ↦ ℝ) ∞ ↦ ⇑u
  have hm : Monotone T := fun _ _ h ↦ mono h
  exact ge_of_tendsto' (((lipschitzWith_one_eval ∞ i).continuous.tendsto _).comp hw)
    fun k ↦ hm.monotone_iterate_of_le_map hv (Nat.zero_le k) i

open Filter Topology in
/-- A bounded real function `v` that is at least its image `T v` under a monotone operator `T` on
the bounded real functions is at least every limit of the iterates of `T` from `v`. -/
theorem infty_ge_of_map_le_of_tendsto_iterate
    {T : lp (fun _ : ι ↦ ℝ) ∞ → lp (fun _ : ι ↦ ℝ) ∞}
    (mono : ∀ ⦃v w : lp (fun _ : ι ↦ ℝ) ∞⦄, (∀ i, v i ≤ w i) → ∀ i, T v i ≤ T w i)
    {v w : lp (fun _ : ι ↦ ℝ) ∞} (hv : ∀ i, T v i ≤ v i)
    (hw : Tendsto (fun k ↦ T^[k] v) atTop (𝓝 w)) (i : ι) : w i ≤ v i := by
  -- By definition, `≤` of the lifted preorder is the pointwise `≤` of the coercions.
  let : Preorder (lp (fun _ : ι ↦ ℝ) ∞) := Preorder.lift fun u : lp (fun _ : ι ↦ ℝ) ∞ ↦ ⇑u
  have hm : Monotone T := fun _ _ h ↦ mono h
  exact le_of_tendsto' (((lipschitzWith_one_eval ∞ i).continuous.tendsto _).comp hw)
    fun k ↦ hm.antitone_iterate_of_map_le hv (Nat.zero_le k) i

open Filter Topology in
/-- If bounded functions `hₙ` converge to `v` in the sup norm, `v` is continuous at `ξ` and
`aₙ → ξ`, then `hₙ(aₙ) → v(ξ)`. -/
theorem infty_tendsto_apply {E : Type*} [NormedAddCommGroup E] [TopologicalSpace ι] {α : Type*}
    {l : Filter α} {h : α → lp (fun _ : ι ↦ E) ∞} {v : lp (fun _ : ι ↦ E) ∞} {a : α → ι}
    {ξ : ι} (hv : Tendsto h l (𝓝 v)) (hξ : ContinuousAt v ξ) (ha : Tendsto a l (𝓝 ξ)) :
    Tendsto (fun n ↦ h n (a n)) l (𝓝 (v ξ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
    (g := fun n ↦ ‖h n - v‖ + ‖v (a n) - v ξ‖) (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_sub_le_norm_sub_add_norm_sub _ (v (a n)) _).trans ?_) ?_)
  · gcongr
    simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (h n - v) (a n)
  · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hv).add
      (tendsto_iff_norm_sub_tendsto_zero.1 (hξ.tendsto.comp ha))

end lp

namespace TauCeti.BoundedFn

open Set TopologicalSpace

variable {T : Type*}

/-- **A separable subset of `ℓ^∞(T)` is normed by countably many coordinates.** For a separable
`S ⊆ ℓ^∞(T)` there is a countable `T₀ ⊆ T` such that, for `z, w ∈ S`, a bound on `|z t - w t|`
over `t ∈ T₀` bounds `‖z - w‖`. -/
theorem exists_countable_norm_sub_le_of_isSeparable {S : Set (BoundedFn T)} (hS : IsSeparable S) :
    ∃ T₀ : Set T, T₀.Countable ∧ ∀ z ∈ S, ∀ w ∈ S, ∀ c : ℝ, 0 ≤ c →
      (∀ t ∈ T₀, |z t - w t| ≤ c) → ‖z - w‖ ≤ c := by
  classical
  obtain ⟨D, -, hDc, hSD⟩ := hS.exists_countable_dense_subset
  -- For each pair `d, d'` of a countable set whose closure contains `S` and each `n`, a
  -- coordinate `t` at which `|d t - d' t|` is within `(n + 1)⁻¹` of `‖d - d'‖`, if one exists.
  let P : BoundedFn T × BoundedFn T → ℕ → T → Prop := fun p n t ↦
    ‖p.1 - p.2‖ - ((n : ℝ) + 1)⁻¹ < |p.1 t - p.2 t|
  let F : BoundedFn T × BoundedFn T → ℕ → Set T := fun p n ↦
    if h : ∃ t, P p n t then {h.choose} else ∅
  refine ⟨⋃ p ∈ D ×ˢ D, ⋃ n, F p n, (hDc.prod hDc).biUnion fun p _ ↦
    countable_iUnion fun n ↦ ?_, fun z hz w hw c hc hzw ↦ ?_⟩
  · simp only [F]
    split_ifs
    exacts [countable_singleton _, countable_empty]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / 5 := by positivity
  obtain ⟨d, hdD, hzd⟩ := Metric.mem_closure_iff.1 (hSD hz) _ hδ
  obtain ⟨d', hdD', hwd⟩ := Metric.mem_closure_iff.1 (hSD hw) _ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  rw [dist_eq_norm] at hzd hwd
  rw [one_div] at hn
  have hdd : ‖z - w‖ ≤ ‖d - d'‖ + ‖z - d‖ + ‖w - d'‖ := by
    calc ‖z - w‖ = ‖(d - d') + (z - d) - (w - d')‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
  by_cases hP : ∃ t, P (d, d') n t
  · -- The chosen coordinate `s ∈ T₀` nearly attains `‖d - d'‖`.
    set s := hP.choose
    have hs : s ∈ ⋃ p ∈ D ×ˢ D, ⋃ n, F p n :=
      mem_biUnion (x := (d, d')) ⟨hdD, hdD'⟩ <| mem_iUnion.2 ⟨n, by simp [F, hP, s]⟩
    have h₁ : ‖d - d'‖ - ((n : ℝ) + 1)⁻¹ < |d s - d' s| := hP.choose_spec
    have h₂ : |d s - d' s| ≤ |z s - w s| + |z s - d s| + |w s - d' s| :=
      calc |d s - d' s|
          = |(z s - w s) - (z s - d s) + (w s - d' s)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    linarith [hzw s hs, lp.infty_abs_apply_sub_le_norm z d s,
      lp.infty_abs_apply_sub_le_norm w d' s]
  · -- No coordinate nearly attains `‖d - d'‖`, so `‖d - d'‖ < (n + 1)⁻¹`.
    have hsmall : ‖d - d'‖ < ((n : ℝ) + 1)⁻¹ := by
      by_contra hge
      have hle := lp.norm_le_of_forall_le (sub_nonneg.2 (not_lt.1 hge))
        fun t ↦ (by simpa [P, FunLike.coe_sub, Real.norm_eq_abs] using fun h ↦ hP ⟨t, h⟩ :
          ‖(d - d') t‖ ≤ ‖d - d'‖ - ((n : ℝ) + 1)⁻¹)
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    linarith

/-- **A separable subset of `ℓ^∞(T)` is normed by countably many coordinates.** For a separable
`S ⊆ ℓ^∞(T)` there is a countable `T₀ ⊆ T` such that the extended norm of every `z ∈ S` is the
supremum of `‖z t‖ₑ` over `t ∈ T₀`. -/
theorem exists_countable_eNorm_eq_iSup_of_isSeparable {S : Set (BoundedFn T)}
    (hS : IsSeparable S) :
    ∃ T₀ : Set T, T₀.Countable ∧ ∀ z ∈ S, ‖z‖ₑ = ⨆ t : T₀, ‖z t‖ₑ := by
  obtain ⟨T₀, hT₀, hnorm⟩ :=
    exists_countable_norm_sub_le_of_isSeparable (hS.union (finite_singleton 0).isSeparable)
  refine ⟨T₀, hT₀, fun z hz ↦ ?_⟩
  set c := ⨆ t : T₀, ‖z t‖ₑ
  have hge : c ≤ ‖z‖ₑ := iSup_le fun t ↦
    eNorm_le_iff_norm_le.2 (lp.norm_apply_le_norm ENNReal.top_ne_zero z t)
  have hc : c ≠ ∞ := ne_top_of_le_ne_top eNorm_ne_top hge
  refine le_antisymm ?_ hge
  -- Both `z` and `0` lie in the set normed by `T₀`, and `|z t| ≤ c` for `t ∈ T₀`.
  have h := hnorm z (Or.inl hz) 0 (Or.inr rfl) c.toReal ENNReal.toReal_nonneg fun t ht ↦ by
    rw [FunLike.coe_zero, Pi.zero_apply, sub_zero, ← Real.norm_eq_abs, ← toReal_eNorm]
    exact ENNReal.toReal_mono hc (le_iSup (fun t : T₀ ↦ ‖z t‖ₑ) ⟨t, ht⟩)
  rw [sub_zero] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hc]
  exact ENNReal.ofReal_le_ofReal h

/-! ### Coordinatewise suprema of absolute values -/

section iSupAbs

open Filter
open scoped Topology

variable {ι κ : Type*}

/-- The coordinatewise supremum of the absolute values of a family of bounded real functions with
bounded norms is again bounded. -/
private theorem memℓp_iSup_abs {x : κ → BoundedFn ι} (hx : BddAbove (range fun k ↦ ‖x k‖)) :
    Memℓp (fun i ↦ ⨆ k, |x k i|) ∞ := by
  obtain ⟨C, hC⟩ := hx
  refine memℓp_infty ⟨max C 0, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun k ↦ abs_nonneg _)]
  exact Real.iSup_le (fun k ↦ (lp.infty_abs_apply_le_norm (x k) i).trans
    ((hC ⟨k, rfl⟩).trans (le_max_left _ _))) (le_max_right _ _)

/-- The coordinatewise supremum of the absolute values of a family of bounded real functions.
For a family with bounded norms its value at `i` is `⨆ k, |x k i|`
(`TauCeti.BoundedFn.iSupAbs_apply`), and its norm is `⨆ k, ‖x k‖`
(`TauCeti.BoundedFn.norm_iSupAbs`). A family with unbounded norms is sent to `0`. -/
noncomputable def iSupAbs (x : κ → BoundedFn ι) : BoundedFn ι :=
  open scoped Classical in
  if hx : BddAbove (range fun k ↦ ‖x k‖) then ⟨fun i ↦ ⨆ k, |x k i|, memℓp_iSup_abs hx⟩ else 0

/-- For a family with bounded norms, the coordinatewise supremum of absolute values at `i` is
`⨆ k, |x k i|`. -/
@[simp]
theorem iSupAbs_apply {x : κ → BoundedFn ι} (hx : BddAbove (range fun k ↦ ‖x k‖)) (i : ι) :
    iSupAbs x i = ⨆ k, |x k i| := by
  simp only [iSupAbs, hx, ↓reduceDIte, lp.coe_mk]

/-- A family with unbounded norms has coordinatewise supremum of absolute values `0`. -/
theorem iSupAbs_of_not_bddAbove {x : κ → BoundedFn ι} (hx : ¬BddAbove (range fun k ↦ ‖x k‖)) :
    iSupAbs x = 0 := by
  simp only [iSupAbs, hx, ↓reduceDIte]

/-- The coordinatewise supremum of absolute values is nonnegative. -/
theorem iSupAbs_apply_nonneg (x : κ → BoundedFn ι) (i : ι) : 0 ≤ iSupAbs x i := by
  by_cases hx : BddAbove (range fun k ↦ ‖x k‖)
  · rw [iSupAbs_apply hx]
    exact Real.iSup_nonneg fun k ↦ abs_nonneg _
  · simp [iSupAbs_of_not_bddAbove hx]

/-- For a family with bounded norms, each `|x k i|` is at most the coordinatewise supremum of
absolute values at `i`. -/
theorem abs_apply_le_iSupAbs_apply {x : κ → BoundedFn ι} (hx : BddAbove (range fun k ↦ ‖x k‖))
    (k : κ) (i : ι) : |x k i| ≤ iSupAbs x i := by
  rw [iSupAbs_apply hx]
  obtain ⟨C, hC⟩ := hx
  refine le_ciSup (f := fun k ↦ |x k i|) ⟨C, ?_⟩ k
  rintro _ ⟨j, rfl⟩
  exact (lp.infty_abs_apply_le_norm _ _).trans (hC ⟨j, rfl⟩)

/-- A nonnegative bound on all `|x k i|` bounds the coordinatewise supremum of absolute values
at `i`. -/
theorem iSupAbs_apply_le {x : κ → BoundedFn ι} {i : ι} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, |x k i| ≤ c) : iSupAbs x i ≤ c := by
  by_cases hx : BddAbove (range fun k ↦ ‖x k‖)
  · rw [iSupAbs_apply hx]
    exact Real.iSup_le h hc
  · simpa [iSupAbs_of_not_bddAbove hx] using hc

/-- For a family with bounded norms, a nonnegative `c` bounds the coordinatewise supremum of
absolute values at `i` exactly when it bounds every `|x k i|`. -/
theorem iSupAbs_apply_le_iff {x : κ → BoundedFn ι} (hx : BddAbove (range fun k ↦ ‖x k‖))
    {i : ι} {c : ℝ} (hc : 0 ≤ c) : iSupAbs x i ≤ c ↔ ∀ k, |x k i| ≤ c :=
  ⟨fun h k ↦ (abs_apply_le_iSupAbs_apply hx k i).trans h, iSupAbs_apply_le hc⟩

/-- The norm of the coordinatewise supremum of absolute values is the supremum of the norms. -/
theorem norm_iSupAbs {x : κ → BoundedFn ι} (hx : BddAbove (range fun k ↦ ‖x k‖)) :
    ‖iSupAbs x‖ = ⨆ k, ‖x k‖ := by
  have h0 : 0 ≤ ⨆ k, ‖x k‖ := Real.iSup_nonneg fun k ↦ norm_nonneg _
  refine le_antisymm (lp.norm_le_of_forall_le h0 fun i ↦ ?_) <|
    Real.iSup_le (fun k ↦ lp.norm_le_of_forall_le (norm_nonneg _) fun i ↦ ?_) (norm_nonneg _)
  · rw [Real.norm_eq_abs, abs_of_nonneg (iSupAbs_apply_nonneg x i)]
    exact iSupAbs_apply_le h0 fun k ↦ (lp.infty_abs_apply_le_norm _ _).trans (le_ciSup hx k)
  · rw [Real.norm_eq_abs]
    exact (abs_apply_le_iSupAbs_apply hx k i).trans
      ((le_abs_self _).trans (lp.infty_abs_apply_le_norm _ i))

/-- The extended norm of the coordinatewise supremum of absolute values is the supremum of the
extended norms. -/
theorem eNorm_iSupAbs {x : κ → BoundedFn ι} (hx : BddAbove (range fun k ↦ ‖x k‖)) :
    ‖iSupAbs x‖ₑ = ⨆ k, ‖x k‖ₑ := by
  have hge : ⨆ k, ‖x k‖ₑ ≤ ‖iSupAbs x‖ₑ := iSup_le fun k ↦
    eNorm_le_iff_norm_le.2 ((norm_iSupAbs hx).symm ▸ le_ciSup hx k)
  have hc : ⨆ k, ‖x k‖ₑ ≠ ∞ := ne_top_of_le_ne_top eNorm_ne_top hge
  refine le_antisymm ?_ hge
  rw [← ofReal_norm, norm_iSupAbs hx, ← ENNReal.ofReal_toReal hc]
  refine ENNReal.ofReal_le_ofReal (Real.iSup_le (fun k ↦ ?_) ENNReal.toReal_nonneg)
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hc (le_iSup (fun k ↦ ‖x k‖ₑ) k)

/-- A subfamily has a smaller coordinatewise supremum of absolute values. -/
theorem iSupAbs_comp_apply_le {κ' : Type*} {x : κ → BoundedFn ι}
    (hx : BddAbove (range fun k ↦ ‖x k‖)) (e : κ' → κ) (i : ι) :
    iSupAbs (x ∘ e) i ≤ iSupAbs x i :=
  iSupAbs_apply_le (iSupAbs_apply_nonneg x i) fun k ↦ abs_apply_le_iSupAbs_apply hx (e k) i

/-- If two families are uniformly within `c` of each other and one of them has bounded norms,
then their coordinatewise suprema of absolute values are within `c` of each other. -/
theorem norm_iSupAbs_sub_iSupAbs_le {x y : κ → BoundedFn ι}
    (hy : BddAbove (range fun k ↦ ‖y k‖)) {c : ℝ} (hc : 0 ≤ c) (h : ∀ k, ‖x k - y k‖ ≤ c) :
    ‖iSupAbs x - iSupAbs y‖ ≤ c := by
  have hx : BddAbove (range fun k ↦ ‖x k‖) := by
    obtain ⟨C, hC⟩ := hy
    refine ⟨C + c, ?_⟩
    rintro _ ⟨k, rfl⟩
    linarith [norm_sub_norm_le (x k) (y k), hC ⟨k, rfl⟩, h k]
  have key (x y : κ → BoundedFn ι) (hy : BddAbove (range fun k ↦ ‖y k‖))
      (h : ∀ k, ‖x k - y k‖ ≤ c) (i : ι) : iSupAbs x i ≤ iSupAbs y i + c :=
    iSupAbs_apply_le (add_nonneg (iSupAbs_apply_nonneg y i) hc) fun k ↦ by
      linarith [abs_sub_abs_le_abs_sub (x k i) (y k i), abs_apply_le_iSupAbs_apply hy k i,
        (lp.infty_abs_apply_sub_le_norm (x k) (y k) i).trans (h k)]
  refine lp.norm_le_of_forall_le hc fun i ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨by linarith [key x y hy h i],
    by linarith [key y x hx (fun k ↦ norm_sub_rev (x k) (y k) ▸ h k) i]⟩

/-- A family of bounded real functions with totally bounded range has bounded norms. -/
theorem bddAbove_range_norm_of_totallyBounded {x : κ → BoundedFn ι}
    (hx : TotallyBounded (range x)) : BddAbove (range fun k ↦ ‖x k‖) := by
  rw [range_comp']
  exact hx.isBounded.bddAbove_norm

/-- On finite families, the coordinatewise supremum of absolute values is `1`-Lipschitz for the
supremum norm of the family. -/
theorem lipschitzWith_iSupAbs [Fintype κ] :
    LipschitzWith 1 (iSupAbs : (κ → BoundedFn ι) → BoundedFn ι) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact norm_iSupAbs_sub_iSupAbs_le (finite_range _).bddAbove (norm_nonneg _)
    fun k ↦ norm_le_pi_norm (x - y) k

/-- **Finite windows approximate the coordinatewise supremum.** For a totally bounded family of
bounded real functions, the coordinatewise suprema of absolute values over finite subfamilies
converge in norm to the coordinatewise supremum over the whole family, along the directed set of
finite subfamilies. -/
theorem tendsto_iSupAbs_finset_of_totallyBounded {x : κ → BoundedFn ι}
    (hx : TotallyBounded (range x)) :
    Tendsto (fun s : Finset κ ↦ iSupAbs fun k : s ↦ x k) atTop (𝓝 (iSupAbs x)) := by
  classical
  have hb := bddAbove_range_norm_of_totallyBounded hx
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨t, htf, hcover⟩ := Metric.totallyBounded_range_iff.1 hx (ε / 2) (half_pos hε)
  refine ⟨htf.toFinset, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le (half_pos hε).le fun i ↦ ?_).trans_lt (half_lt_self hε)
  have hle : iSupAbs x i ≤ iSupAbs (fun j : s ↦ x j) i + ε / 2 := by
    refine iSupAbs_apply_le (add_nonneg (iSupAbs_apply_nonneg _ i) (half_pos hε).le) fun j ↦ ?_
    obtain ⟨k, hk, hjk⟩ := hcover j
    have hks : k ∈ s := hs (htf.mem_toFinset.2 hk)
    have hdist : |x j i - x k i| ≤ ε / 2 := by
      refine (lp.infty_abs_apply_sub_le_norm _ _ i).trans ?_
      rw [← dist_eq_norm]
      exact hjk.le
    linarith [abs_sub_abs_le_abs_sub (x j i) (x k i),
      abs_apply_le_iSupAbs_apply (x := fun j : s ↦ x j) (finite_range _).bddAbove ⟨_, hks⟩ i]
  have hge : iSupAbs (fun j : s ↦ x j) i ≤ iSupAbs x i := iSupAbs_comp_apply_le hb _ i
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨by linarith [iSupAbs_apply_nonneg (fun j : s ↦ x j) i], by linarith⟩

end iSupAbs

/-! ### Uniformly continuous bounded functions and finite coordinate nets -/

/-- The set `UC(T, ρ)` of bounded real functions on `T` that are uniformly continuous with respect
to `ρ : T → T → ℝ`. -/
def uniformContinuousSet (ρ : T → T → ℝ) : Set (BoundedFn T) :=
  {z | ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| < ε}

/-- Membership in `TauCeti.BoundedFn.uniformContinuousSet`. -/
theorem mem_uniformContinuousSet_iff {ρ : T → T → ℝ} {z : BoundedFn T} :
    z ∈ uniformContinuousSet ρ ↔ ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| < ε :=
  Iff.rfl

/-- Equivalent characterization of `TauCeti.BoundedFn.uniformContinuousSet` with non-strict
inequality `|z s - z t| ≤ ε`. -/
theorem mem_uniformContinuousSet_iff_le {ρ : T → T → ℝ} {z : BoundedFn T} :
    z ∈ uniformContinuousSet ρ ↔ ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε := by
  refine ⟨fun h ε hε ↦ (h ε hε).imp fun _ ⟨hδ, hst⟩ ↦ ⟨hδ, fun s t h ↦ (hst s t h).le⟩,
    fun h ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hst⟩ := h (ε / 2) (half_pos hε)
  exact ⟨δ, hδ, fun s t h ↦ (hst s t h).trans_lt (half_lt_self hε)⟩

/-- `0` belongs to `UC(T, ρ)` for every `ρ`. -/
@[simp]
theorem zero_mem_uniformContinuousSet (ρ : T → T → ℝ) :
    (0 : BoundedFn T) ∈ uniformContinuousSet ρ :=
  fun ε hε ↦ ⟨1, one_pos, fun _ _ _ ↦ by simpa using hε⟩

/-- `UC(T, ρ)` is closed under addition. -/
theorem add_mem_uniformContinuousSet {ρ : T → T → ℝ} {z w : BoundedFn T}
    (hz : z ∈ uniformContinuousSet ρ) (hw : w ∈ uniformContinuousSet ρ) :
    z + w ∈ uniformContinuousSet ρ := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hz₁⟩ := hz (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hw₂⟩ := hw (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hst ↦ ?_⟩
  have h1 := hz₁ s t (hst.trans_le (min_le_left _ _))
  have h2 := hw₂ s t (hst.trans_le (min_le_right _ _))
  have hsub : |(z + w) s - (z + w) t| = |(z s - z t) + (w s - w t)| := by
    simp only [FunLike.coe_add, Pi.add_apply]; congr 1; ring
  rw [hsub]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- `UC(T, ρ)` is closed under scalar multiplication. -/
theorem smul_mem_uniformContinuousSet {ρ : T → T → ℝ} (c : ℝ) {z : BoundedFn T}
    (hz : z ∈ uniformContinuousSet ρ) :
    c • z ∈ uniformContinuousSet ρ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  intro ε hε
  obtain ⟨δ, hδ, hst⟩ := hz (ε / |c|) (div_pos hε (abs_pos.2 hc))
  refine ⟨δ, hδ, fun s t hρ ↦ ?_⟩
  have hsub : |(c • z) s - (c • z) t| = |c| * |z s - z t| := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  rw [hsub]
  exact (mul_lt_mul_of_pos_left (hst s t hρ) (abs_pos.2 hc)).trans_eq
    (mul_div_cancel₀ ε (abs_ne_zero.2 hc))

/-- `UC(T, ρ)` is closed under negation. -/
theorem neg_mem_uniformContinuousSet {ρ : T → T → ℝ} {z : BoundedFn T}
    (hz : z ∈ uniformContinuousSet ρ) :
    -z ∈ uniformContinuousSet ρ := by
  simpa using smul_mem_uniformContinuousSet (-1) hz

/-- `UC(T, ρ)` is closed under subtraction. -/
theorem sub_mem_uniformContinuousSet {ρ : T → T → ℝ} {z w : BoundedFn T}
    (hz : z ∈ uniformContinuousSet ρ) (hw : w ∈ uniformContinuousSet ρ) :
    z - w ∈ uniformContinuousSet ρ := by
  rw [sub_eq_add_neg]
  exact add_mem_uniformContinuousSet hz (neg_mem_uniformContinuousSet hw)

/-- `UC(T, ρ)` is monotone in `ρ`. -/
theorem uniformContinuousSet_mono {ρ₁ ρ₂ : T → T → ℝ} (hρ : ∀ s t, ρ₁ s t ≤ ρ₂ s t) :
    uniformContinuousSet ρ₁ ⊆ uniformContinuousSet ρ₂ := fun _ hz ε hε ↦
  let ⟨δ, hδ, h⟩ := hz ε hε
  ⟨δ, hδ, fun s t hst ↦ h s t ((hρ s t).trans_lt hst)⟩

/-- On a pseudometric space, `UC(T, dist)` consists of the uniformly continuous bounded
functions. -/
@[simp]
theorem mem_uniformContinuousSet_dist_iff [PseudoMetricSpace T] {z : BoundedFn T} :
    z ∈ uniformContinuousSet (dist : T → T → ℝ) ↔ UniformContinuous (z : T → ℝ) := by
  simp only [mem_uniformContinuousSet_iff, Metric.uniformContinuous_iff, Real.dist_eq]

/-- `UC(T, ρ)` is closed in `ℓ^∞(T)` for every `ρ : T → T → ℝ`. -/
theorem isClosed_uniformContinuousSet (ρ : T → T → ℝ) : IsClosed (uniformContinuousSet ρ) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz ε hε
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz (ε / 3) (by positivity)
  rw [dist_eq_norm] at hzw
  obtain ⟨δ, hδ, hst⟩ := hw (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun s t hρ ↦ ?_⟩
  linarith [lp.infty_abs_apply_sub_apply_le z w s t, hst s t hρ]

/-- Precomposition by `π : T → ι` as a continuous linear map `(ι → ℝ) →L[ℝ] ℓ^∞(T)` for a finite
index type `ι`. -/
noncomputable def precompCLM {ι : Type*} [Fintype ι] (π : T → ι) :
    (ι → ℝ) →L[ℝ] BoundedFn T :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun t ↦ v (π t), memℓp_infty ⟨‖v‖, by
        rintro _ ⟨t, rfl⟩
        exact norm_le_pi_norm v (π t)⟩⟩
      map_add' := fun _ _ ↦ by ext t; simp
      map_smul' := fun _ _ ↦ by ext t; simp }
    1 fun v ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_le (norm_nonneg v) fun t ↦ ?_
      exact norm_le_pi_norm v (π t)

/-- Evaluation of `TauCeti.BoundedFn.precompCLM`. -/
@[simp]
theorem precompCLM_apply {ι : Type*} [Fintype ι] (π : T → ι) (v : ι → ℝ) (t : T) :
    precompCLM π v t = v (π t) := by
  simp [precompCLM]

/-- `TauCeti.BoundedFn.precompCLM` is non-expansive. -/
theorem norm_precompCLM_apply_le {ι : Type*} [Fintype ι] (π : T → ι) (v : ι → ℝ) :
    ‖precompCLM π v‖ ≤ ‖v‖ :=
  lp.norm_le_of_forall_le (norm_nonneg v) fun t ↦ by
    simpa [precompCLM_apply] using norm_le_pi_norm v (π t)

/-- When `(T, ρ)` is totally bounded, `UC(T, ρ)` is separable in `ℓ^∞(T)`. -/
theorem isSeparable_uniformContinuousSet {ρ : T → T → ℝ}
    (htb : ∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, ρ s t < δ) :
    IsSeparable (uniformContinuousSet ρ) := by
  choose S hS using fun k : ℕ ↦ htb ((k : ℝ) + 1)⁻¹ (by positivity)
  choose π hπS hπρ using fun k t ↦ hS k t
  let f (k : ℕ) : (S k → ℝ) →L[ℝ] BoundedFn T :=
    precompCLM fun t ↦ (⟨π k t, hπS k t⟩ : S k)
  have hsep_union : IsSeparable (⋃ k : ℕ, range (f k)) :=
    isSeparable_iUnion.2 fun k ↦ isSeparable_range (f k).continuous
  refine hsep_union.closure.mono fun z hz ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hst⟩ := hz (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  rw [one_div] at hk
  refine ⟨f k fun s : S k ↦ z s.val, mem_iUnion.2 ⟨k, ⟨fun s : S k ↦ z s.val, rfl⟩⟩, ?_⟩
  rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le (half_pos hε).le fun t ↦ ?_).trans_lt (half_lt_self hε)
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
  simp only [f, precompCLM_apply]
  exact (hst (π k t) t ((hπρ k t).trans hk)).le

/-- A finite set of bounded functions on `T` induces a totally bounded set of evaluation vectors,
so for every `δ > 0` finitely many points of `T` approximate every point simultaneously on all
members of `F`. -/
private theorem exists_finset_forall_abs_sub_lt (F : Finset (BoundedFn T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset T, ∀ t : T, ∃ s ∈ S, ∀ w ∈ F, |w s - w t| < δ := by
  classical
  let Φ : T → (F → ℝ) := fun t w ↦ w.val t
  have hbdd : TotallyBounded (range Φ) := by
    refine (isCompact_univ_pi fun w : F ↦
      isCompact_Icc (a := -‖w.val‖) (b := ‖w.val‖)).totallyBounded.subset ?_
    rintro _ ⟨t, rfl⟩ w _
    exact abs_le.1 (lp.infty_abs_apply_le_norm w.val t)
  obtain ⟨u, hu, hufin, hcov⟩ := Metric.finite_approx_of_totallyBounded hbdd (δ / 2) (half_pos hδ)
  choose g hg using fun y : u ↦ hu y.property
  have := hufin.fintype
  refine ⟨Finset.univ.image g, fun t ↦ ?_⟩
  obtain ⟨y, hyu, hty⟩ := mem_iUnion₂.1 (hcov ⟨t, rfl⟩)
  refine ⟨g ⟨y, hyu⟩, Finset.mem_image_of_mem g (Finset.mem_univ _), fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hδ)] at hty
  have htyw := hty ⟨w, hw⟩
  have hy : Φ (g ⟨y, hyu⟩) = y := hg ⟨y, hyu⟩
  rw [← hy, Real.dist_eq, abs_sub_comm] at htyw
  exact htyw.trans (half_lt_self hδ)

/-- A totally bounded subset `K` of `ℓ^∞(T)` induces a totally bounded oscillation structure on `T`:
for every `δ > 0`, finitely many points `S : Finset T` approximate every `t : T` within `δ`
uniformly over all `z ∈ K`. -/
theorem exists_finset_forall_abs_sub_lt_of_totallyBounded {K : Set (BoundedFn T)}
    (hK : TotallyBounded K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset T, ∀ t : T, ∃ s ∈ S, ∀ z ∈ K, |z s - z t| < δ := by
  obtain ⟨t, htfin, hF⟩ := Metric.totallyBounded_iff.1 hK (δ / 4) (by positivity)
  obtain ⟨S, hS⟩ := exists_finset_forall_abs_sub_lt htfin.toFinset (δ := δ / 2) (half_pos hδ)
  refine ⟨S, fun t ↦ ?_⟩
  obtain ⟨s, hsS, hst⟩ := hS t
  refine ⟨s, hsS, fun z hzK ↦ ?_⟩
  obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.1 (hF hzK)
  rw [Metric.mem_ball, dist_eq_norm] at hzw
  linarith [lp.infty_abs_apply_sub_apply_le z w s t, hst w (htfin.mem_toFinset.2 hwt)]

end TauCeti.BoundedFn
