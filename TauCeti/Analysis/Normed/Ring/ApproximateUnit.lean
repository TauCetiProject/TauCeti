/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.Topology.ApproximateUnit
public import TauCeti.Topology.MetricSpace.SimultaneousApproximation
import Mathlib.Analysis.Normed.Ring.Lemmas
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Ring.Lipschitz
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Bounded approximate identities in normed rings

An approximate identity of a (possibly nonunital) normed ring `A` is recorded as a proper
filter `l` on `A`: it is a *left* approximate identity when `e * a → a` along `l` for every `a`,
a *right* one when `a * e → a`, and a two-sided one when `l.IsApproximateUnit`. It is
*bounded by* `C` when `‖e‖ ≤ C` eventually along `l`.

We prove:

* the finite-set criteria: `A` has a left, right or two-sided approximate identity bounded by
  `C` iff every finite subset of `A` is approximately fixed, to any accuracy, by a single
  element of norm at most `C`; equivalently, iff there is such an approximate identity in the
  form of a net indexed by `Finset A × ℕ`, all of whose terms have norm at most `C`; together with
  `TauCeti.eventually_forall_mem_mul_sub_lt` for simultaneous two-sided approximation on a
  `Finset A`;
* Dixon's combination: if `(e)` is a left approximate identity bounded by `C` and `(f)` a right
  one bounded by `D`, then `e + f - f * e` is a two-sided approximate identity bounded by
  `C + D + C * D`. In the unitization, `1 - (e + f - f * e) = (1 - f) * (1 - e)`;
* transfer under continuous multiplicative maps with dense range, provided the image of the
  approximate unit is eventually norm bounded. This allows a bounded approximate unit of a
  dense subalgebra to serve in its completion;
* uniform convergence on totally bounded sets along an eventually norm-bounded approximate unit
  (`Filter.IsApproximateUnit.tendstoUniformlyOn_mul_right` and
  `Filter.IsApproximateUnit.tendstoUniformlyOn_mul_left`);
* squaring an eventually bounded two-sided approximate identity gives another two-sided
  approximate identity (`Filter.IsApproximateUnit.map_mul_self`);
* `IsClosed.mem_of_tendsto_mul`: if an eventually norm-bounded filter of elements `e` is a
  two-sided approximate unit for `x` and `e * x * e` eventually lies in a closed set `s`, then
  `x ∈ s`;
* `TauCeti.tendsto_mul_right_of_dense` and `TauCeti.tendsto_commutator_of_dense`: extending left
  approximate-unit convergence and commutator convergence from a dense subset for any eventually
  norm-bounded family.

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, §2.9.
* P. G. Dixon, *Approximate identities in normed algebras*,
  Proc. London Math. Soc. (3) 26 (1973), 485–496.
-/

public section

open Filter Topology

namespace TauCeti

variable {A : Type*} [NonUnitalSeminormedRing A] {C D : ℝ}

/-! ### Finite-set and net criteria -/

/-- Along a filter `l` on `α`, if `φ a * x → x` and `x * φ a → x` for every `x` in a finite set
`G : Finset A`, then for every `ε > 0`, eventually `‖φ a * x - x‖ < ε` and `‖x * φ a - x‖ < ε`
simultaneously for all `x ∈ G`. -/
theorem eventually_forall_mem_mul_sub_lt {α : Type*} {l : Filter α} {φ : α → A}
    (G : Finset A) {ε : ℝ} (hε : 0 < ε)
    (hmr : ∀ x ∈ G, Tendsto (fun a => φ a * x) l (𝓝 x))
    (hml : ∀ x ∈ G, Tendsto (fun a => x * φ a) l (𝓝 x)) :
    ∀ᶠ a in l, ∀ x ∈ G, ‖φ a * x - x‖ < ε ∧ ‖x * φ a - x‖ < ε :=
  G.eventually_all.mpr fun x hx =>
    (tendsto_nhds_iff_norm_sub_lt.mp (hmr x hx) ε hε).and
      (tendsto_nhds_iff_norm_sub_lt.mp (hml x hx) ε hε)

/-- A normed ring has a left approximate identity bounded by `C` iff every finite set of
elements is approximately fixed under left multiplication, to any accuracy, by a single element
of norm at most `C`. -/
theorem exists_tendsto_mul_right_iff_forall_finset :
    (∃ l : Filter A, l.NeBot ∧ (∀ᶠ e in l, ‖e‖ ≤ C) ∧ ∀ a, Tendsto (· * a) l (𝓝 a)) ↔
      ∀ s : Finset A, ∀ ε > 0, ∃ e, ‖e‖ ≤ C ∧ ∀ a ∈ s, ‖e * a - a‖ < ε := by
  simpa [dist_eq_norm] using
    exists_neBot_tendsto_iff_forall_finset_dist_lt (p := fun e : A ↦ ‖e‖ ≤ C)
      (F := fun a e ↦ e * a) (x := id)

/-- A normed ring has a right approximate identity bounded by `C` iff every finite set of
elements is approximately fixed under right multiplication, to any accuracy, by a single
element of norm at most `C`. -/
theorem exists_tendsto_mul_left_iff_forall_finset :
    (∃ l : Filter A, l.NeBot ∧ (∀ᶠ e in l, ‖e‖ ≤ C) ∧ ∀ a, Tendsto (a * ·) l (𝓝 a)) ↔
      ∀ s : Finset A, ∀ ε > 0, ∃ e, ‖e‖ ≤ C ∧ ∀ a ∈ s, ‖a * e - a‖ < ε := by
  simpa [dist_eq_norm] using
    exists_neBot_tendsto_iff_forall_finset_dist_lt (p := fun e : A ↦ ‖e‖ ≤ C)
      (F := fun a e ↦ a * e) (x := id)

/-- A normed ring has a two-sided approximate identity bounded by `C` iff every finite set of
elements is approximately fixed under both left and right multiplication, to any accuracy, by a
single element of norm at most `C`. -/
theorem exists_isApproximateUnit_iff_forall_finset :
    (∃ l : Filter A, l.IsApproximateUnit ∧ ∀ᶠ e in l, ‖e‖ ≤ C) ↔
      ∀ s : Finset A, ∀ ε > 0, ∃ e, ‖e‖ ≤ C ∧ ∀ a ∈ s, ‖e * a - a‖ < ε ∧ ‖a * e - a‖ < ε := by
  simp only [IsApproximateUnit.iff_neBot_and_tendsto_prod, and_assoc]
  refine (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm).trans ?_
  simpa [Prod.dist_eq, dist_eq_norm] using
    exists_neBot_tendsto_iff_forall_finset_dist_lt (p := fun e : A ↦ ‖e‖ ≤ C)
      (F := fun a e ↦ (e * a, a * e)) (x := fun a ↦ (a, a))

/-- A normed ring has a left approximate identity bounded by `C` iff it has one in the form of
a net, indexed by `Finset A × ℕ`, all of whose terms have norm at most `C`. -/
theorem exists_tendsto_mul_right_iff_exists_net :
    (∃ l : Filter A, l.NeBot ∧ (∀ᶠ e in l, ‖e‖ ≤ C) ∧ ∀ a, Tendsto (· * a) l (𝓝 a)) ↔
      ∃ e : Finset A × ℕ → A, (∀ i, ‖e i‖ ≤ C) ∧
        ∀ a, Tendsto (fun i ↦ e i * a) atTop (𝓝 a) :=
  exists_neBot_tendsto_iff_exists_net (p := fun e : A ↦ ‖e‖ ≤ C)
    (F := fun a e ↦ e * a) (x := id)

/-- A normed ring has a right approximate identity bounded by `C` iff it has one in the form of
a net, indexed by `Finset A × ℕ`, all of whose terms have norm at most `C`. -/
theorem exists_tendsto_mul_left_iff_exists_net :
    (∃ l : Filter A, l.NeBot ∧ (∀ᶠ e in l, ‖e‖ ≤ C) ∧ ∀ a, Tendsto (a * ·) l (𝓝 a)) ↔
      ∃ e : Finset A × ℕ → A, (∀ i, ‖e i‖ ≤ C) ∧
        ∀ a, Tendsto (fun i ↦ a * e i) atTop (𝓝 a) :=
  exists_neBot_tendsto_iff_exists_net (p := fun e : A ↦ ‖e‖ ≤ C)
    (F := fun a e ↦ a * e) (x := id)

/-- A normed ring has a two-sided approximate identity bounded by `C` iff it has one in the form
of a net, indexed by `Finset A × ℕ`, all of whose terms have norm at most `C`. -/
theorem exists_isApproximateUnit_iff_exists_net :
    (∃ l : Filter A, l.IsApproximateUnit ∧ ∀ᶠ e in l, ‖e‖ ≤ C) ↔
      ∃ e : Finset A × ℕ → A, (∀ i, ‖e i‖ ≤ C) ∧ (map e atTop).IsApproximateUnit := by
  classical
  simp only [IsApproximateUnit.iff_neBot_and_tendsto_prod, and_assoc]
  refine (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm).trans ?_
  simpa [IsApproximateUnit.iff_neBot_and_tendsto_prod, tendsto_map'_iff, Function.comp_def,
    atTop_neBot.map] using
    exists_neBot_tendsto_iff_exists_net (p := fun e : A ↦ ‖e‖ ≤ C)
      (F := fun a e ↦ (e * a, a * e)) (x := fun a ↦ (a, a))

/-! ### Combining one-sided approximate identities -/

/-- The norm of Dixon's combination `e + f - f * e` of two elements. -/
theorem norm_add_sub_mul_le (e f : A) : ‖e + f - f * e‖ ≤ ‖e‖ + ‖f‖ + ‖e‖ * ‖f‖ :=
  (norm_sub_le _ _).trans <| add_le_add (norm_add_le _ _) <|
    (norm_mul_le f e).trans_eq (mul_comm _ _)

/-- How far Dixon's combination `u = e + f - f * e` is from fixing `a` under left
multiplication: it is at most `1 + ‖f‖` times the left error `‖e * a - a‖`, since
`u * a - a = (e * a - a) - f * (e * a - a)`. -/
theorem norm_add_sub_mul_mul_sub_le (e f a : A) :
    ‖(e + f - f * e) * a - a‖ ≤ (1 + ‖f‖) * ‖e * a - a‖ := by
  have : (e + f - f * e) * a - a = (e * a - a) - f * (e * a - a) := by
    simp only [add_mul, sub_mul, mul_sub, mul_assoc]
    abel
  rw [this, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (by gcongr; exact norm_mul_le _ _)

/-- How far Dixon's combination `u = e + f - f * e` is from fixing `a` under right
multiplication: it is at most `1 + ‖e‖` times the right error `‖a * f - a‖`, since
`a * u - a = (a * f - a) - (a * f - a) * e`. -/
theorem norm_mul_add_sub_mul_sub_le (e f a : A) :
    ‖a * (e + f - f * e) - a‖ ≤ (1 + ‖e‖) * ‖a * f - a‖ := by
  have : a * (e + f - f * e) - a = (a * f - a) - (a * f - a) * e := by
    simp only [mul_add, mul_sub, sub_mul, mul_assoc]
    abel
  rw [this, add_mul, one_mul, mul_comm ‖e‖]
  exact (norm_sub_le _ _).trans (by gcongr; exact norm_mul_le _ _)

variable {l₁ l₂ : Filter A}

/-- If `e` is eventually bounded by `C` along `l₁` and `f` by `D` along `l₂`, then Dixon's
combination `e + f - f * e` is eventually bounded by `C + D + C * D`. -/
theorem eventually_norm_add_sub_mul_le (hC : ∀ᶠ e in l₁, ‖e‖ ≤ C) (hD : ∀ᶠ f in l₂, ‖f‖ ≤ D) :
    ∀ᶠ p in l₁ ×ˢ l₂, ‖p.1 + p.2 - p.2 * p.1‖ ≤ C + D + C * D := by
  filter_upwards [hC.prod_mk hD] with ⟨e, f⟩ ⟨he, hf⟩
  exact (norm_add_sub_mul_le e f).trans <| add_le_add (add_le_add he hf) <|
    mul_le_mul he hf (norm_nonneg f) ((norm_nonneg e).trans he)

/-- If `e * a → a` along `l₁` and `l₂` is eventually bounded, then Dixon's combination
`u = e + f - f * e` satisfies `u * a → a` along `l₁ ×ˢ l₂`. -/
theorem tendsto_add_sub_mul_mul {a : A} (h₁ : Tendsto (· * a) l₁ (𝓝 a))
    (hD : ∀ᶠ f in l₂, ‖f‖ ≤ D) :
    Tendsto (fun p : A × A ↦ (p.1 + p.2 - p.2 * p.1) * a) (l₁ ×ˢ l₂) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun p : A × A ↦ (1 + D) * ‖p.1 * a - a‖) (l₁ ×ˢ l₂) (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 h₁).comp tendsto_fst).const_mul (1 + D)
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [tendsto_snd.eventually hD] with ⟨e, f⟩ hf
  exact (norm_add_sub_mul_mul_sub_le e f a).trans (by gcongr)

/-- If `a * f → a` along `l₂` and `l₁` is eventually bounded, then Dixon's combination
`u = e + f - f * e` satisfies `a * u → a` along `l₁ ×ˢ l₂`. -/
theorem tendsto_mul_add_sub_mul {a : A} (h₂ : Tendsto (a * ·) l₂ (𝓝 a))
    (hC : ∀ᶠ e in l₁, ‖e‖ ≤ C) :
    Tendsto (fun p : A × A ↦ a * (p.1 + p.2 - p.2 * p.1)) (l₁ ×ˢ l₂) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun p : A × A ↦ (1 + C) * ‖a * p.2 - a‖) (l₁ ×ˢ l₂) (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 h₂).comp tendsto_snd).const_mul (1 + C)
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [tendsto_fst.eventually hC] with ⟨e, f⟩ he
  exact (norm_mul_add_sub_mul_sub_le e f a).trans (by gcongr)

/-- **Dixon's combination.** If `l₁` is a left approximate identity and `l₂` a right
approximate identity, both eventually bounded, then the image of `l₁ ×ˢ l₂` under
`(e, f) ↦ e + f - f * e` is a two-sided approximate identity. -/
theorem isApproximateUnit_map_add_sub_mul [l₁.NeBot] [l₂.NeBot]
    (h₁ : ∀ a, Tendsto (· * a) l₁ (𝓝 a)) (hC : ∀ᶠ e in l₁, ‖e‖ ≤ C)
    (h₂ : ∀ a, Tendsto (a * ·) l₂ (𝓝 a)) (hD : ∀ᶠ f in l₂, ‖f‖ ≤ D) :
    (map (fun p : A × A ↦ p.1 + p.2 - p.2 * p.1) (l₁ ×ˢ l₂)).IsApproximateUnit where
  tendsto_mul_left a := tendsto_map'_iff.2 (tendsto_mul_add_sub_mul (h₂ a) hC)
  tendsto_mul_right a := tendsto_map'_iff.2 (tendsto_add_sub_mul_mul (h₁ a) hD)

/-- A normed ring with a left approximate identity bounded by `C` and a right approximate
identity bounded by `D` has a two-sided approximate identity bounded by `C + D + C * D`. -/
theorem exists_isApproximateUnit_of_left_of_right
    (h₁ : ∃ l : Filter A, l.NeBot ∧ (∀ᶠ e in l, ‖e‖ ≤ C) ∧ ∀ a, Tendsto (· * a) l (𝓝 a))
    (h₂ : ∃ l : Filter A, l.NeBot ∧ (∀ᶠ f in l, ‖f‖ ≤ D) ∧ ∀ a, Tendsto (a * ·) l (𝓝 a)) :
    ∃ l : Filter A, l.IsApproximateUnit ∧ ∀ᶠ u in l, ‖u‖ ≤ C + D + C * D := by
  obtain ⟨l₁, _, hC, h₁⟩ := h₁
  obtain ⟨l₂, _, hD, h₂⟩ := h₂
  exact ⟨_, isApproximateUnit_map_add_sub_mul h₁ hC h₂ hD,
    eventually_map.2 (eventually_norm_add_sub_mul_le hC hD)⟩

/-- If `u` is eventually norm bounded along `l`, `u i * a → a`, and `a * v i → a`, then the
two-sided products `u i * a * v i` tend to `a`. -/
theorem tendsto_mul_mul_of_isBoundedUnder {ι : Type*} {l : Filter ι} {u v : ι → A} {a : A}
    (hu : l.IsBoundedUnder (· ≤ ·) (norm ∘ u))
    (hleft : Tendsto (fun i => u i * a) l (𝓝 a))
    (hright : Tendsto (fun i => a * v i) l (𝓝 a)) :
    Tendsto (fun i => u i * a * v i) l (𝓝 a) := by
  have hzero : Tendsto (fun i => u i * (a * v i - a)) l (𝓝 0) :=
    Filter.isBoundedUnder_le_mul_tendsto_zero hu (by simpa using hright.sub_const a)
  simpa only [mul_sub, ← mul_assoc, sub_add_cancel, zero_add] using hzero.add hleft

/-- If `u` is eventually norm-bounded along `l` and `u i * d → d` for every `d` in a dense set `D`
of a seminormed ring, then `u i * x → x` for every `x`. -/
theorem tendsto_mul_right_of_dense {ι : Type*} {l : Filter ι} {u : ι → A} {D : Set A}
    (hD : Dense D) (hC : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (hlim : ∀ d ∈ D, Tendsto (fun i => u i * d) l (𝓝 d)) (x : A) :
    Tendsto (fun i => u i * x) l (𝓝 x) := by
  refine tendsto_of_dense_of_eventually_lipschitz (F := fun i y => u i * y) (g := id) hD
    (K := ‖C‖₊) ?_ continuousAt_id hlim
  filter_upwards [hC] with i hi
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hi.trans (le_abs_self C))
    (norm_nonneg _))

/-- If `u` is eventually norm-bounded along `l` and `u i * d - d * u i → 0` for every `d` in a
dense set `D` of a seminormed ring, then `u i * x - x * u i → 0` for every `x`. -/
theorem tendsto_commutator_of_dense {ι : Type*} {l : Filter ι} {u : ι → A} {D : Set A}
    (hD : Dense D) (hC : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (hlim : ∀ d ∈ D, Tendsto (fun i => u i * d - d * u i) l (𝓝 0)) (x : A) :
    Tendsto (fun i => u i * x - x * u i) l (𝓝 0) := by
  refine tendsto_of_dense_of_eventually_lipschitz (F := fun i y => u i * y - y * u i)
    (g := fun _ => 0) hD (K := 2 * ‖C‖₊) ?_ continuousAt_const hlim
  filter_upwards [hC] with i hi
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : (u i * x - x * u i) - (u i * y - y * u i) =
      u i * (x - y) - (x - y) * u i := by
    simp only [mul_sub, sub_mul]
    abel
  rw [hsub]
  have h1 := norm_mul_le (u i) (x - y)
  have h2 := norm_mul_le (x - y) (u i)
  have h3 : ‖u i‖ ≤ ‖C‖ := hi.trans (le_abs_self C)
  push_cast
  exact (norm_sub_le _ _).trans (by nlinarith [norm_nonneg (x - y)])

end TauCeti

namespace Filter.IsApproximateUnit

variable {A B F : Type*} [TopologicalSpace A] [Mul A] [NonUnitalSeminormedRing B]
  [FunLike F A B] [MulHomClass F A B]

/-- A continuous multiplicative map with dense range carries an approximate unit to an
approximate unit of a seminormed ring, provided its image is eventually norm bounded. No norm
or additive structure on the source is needed, and the target need not be complete. -/
theorem map_of_denseRange {l : Filter A} (hl : l.IsApproximateUnit) (f : F)
    (hf : Continuous f) (hd : DenseRange f) {C : ℝ} (hC : ∀ᶠ e in l, ‖f e‖ ≤ C) :
    (l.map f).IsApproximateUnit := by
  have := hl.neBot
  have hC0 : 0 ≤ C := by
    obtain ⟨e, he⟩ := hC.exists
    exact (norm_nonneg _).trans he
  have hconv (a : A) :
      Tendsto (fun e => f e * f a) l (𝓝 (f a)) ∧
        Tendsto (fun e => f a * f e) l (𝓝 (f a)) := by
    constructor
    · simpa only [Function.comp_def, map_mul] using (hf.tendsto a).comp (hl.tendsto_mul_right a)
    · simpa only [Function.comp_def, map_mul] using (hf.tendsto a).comp (hl.tendsto_mul_left a)
  -- Approximate a target by one element of the range; the uniform norm bound controls both
  -- outer errors, while the approximate-unit laws control the middle errors.
  have htarget (x : B) :
      Tendsto (fun e => (f e * x, x * f e)) l (𝓝 (x, x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / (2 * (C + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨a, ha⟩ := hd.exists_dist_lt x hδ
    have ha' : ‖x - f a‖ < δ := by simpa only [dist_eq_norm] using ha
    have heps : (C + 1) * δ = ε / 2 := by
      dsimp [δ]
      field_simp
    filter_upwards [hC,
      (Metric.tendsto_nhds.1 (hconv a).1) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.1 (hconv a).2) (ε / 2) (half_pos hε)] with e he hl' hr'
    rw [Prod.dist_eq, max_lt_iff]
    have hleft : ‖f e * x - x‖ ≤
        ‖f e‖ * ‖x - f a‖ + ‖f e * f a - f a‖ + ‖f a - x‖ := by
      calc
        _ = ‖f e * (x - f a) + (f e * f a - f a) + (f a - x)‖ := by
          congr 1
          simp only [mul_sub]
          abel
        _ ≤ _ := norm_add₃_le.trans (by gcongr; exact norm_mul_le _ _)
    have hright : ‖x * f e - x‖ ≤
        ‖x - f a‖ * ‖f e‖ + ‖f a * f e - f a‖ + ‖f a - x‖ := by
      calc
        _ = ‖(x - f a) * f e + (f a * f e - f a) + (f a - x)‖ := by
          congr 1
          simp only [sub_mul]
          abel
        _ ≤ _ := norm_add₃_le.trans (by gcongr; exact norm_mul_le _ _)
    simp only [dist_eq_norm] at hl' hr' ⊢
    have hax : ‖f a - x‖ < δ := by rwa [norm_sub_rev]
    have hprod := mul_le_mul he ha'.le (norm_nonneg _) hC0
    constructor <;> nlinarith
  exact { tendsto_mul_left := fun x => tendsto_map'_iff.2 (by
            simpa only [Function.comp_def] using (continuous_snd.tendsto (x, x)).comp (htarget x))
          tendsto_mul_right := fun x => tendsto_map'_iff.2 (by
            simpa only [Function.comp_def] using (continuous_fst.tendsto (x, x)).comp (htarget x)) }

/-- Squaring an eventually bounded two-sided approximate identity of a seminormed ring produces
another two-sided approximate identity. -/
theorem map_mul_self {A : Type*} [NonUnitalSeminormedRing A] {l : Filter A}
    (hl : l.IsApproximateUnit) {C : ℝ} (hC : ∀ᶠ e in l, ‖e‖ ≤ C) :
    (l.map fun e ↦ e * e).IsApproximateUnit where
  tendsto_mul_left a := by
    refine tendsto_map'_iff.2 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    have h0 : Tendsto (fun e : A ↦ ‖a * e - a‖ * C + ‖a * e - a‖) l (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hl.tendsto_mul_left a)).mul_const C).add
        (tendsto_iff_norm_sub_tendsto_zero.1 (hl.tendsto_mul_left a))
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [hC] with e he
    have hsub : a * (e * e) - a = (a * e - a) * e + (a * e - a) := by
      simp only [sub_mul, mul_assoc]
      abel
    rw [Function.comp_apply, hsub]
    exact (norm_add_le _ _).trans <| add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))) le_rfl
  tendsto_mul_right a := by
    refine tendsto_map'_iff.2 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    have h0 : Tendsto (fun e : A ↦ C * ‖e * a - a‖ + ‖e * a - a‖) l (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hl.tendsto_mul_right a)).const_mul C).add
        (tendsto_iff_norm_sub_tendsto_zero.1 (hl.tendsto_mul_right a))
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [hC] with e he
    have hsub : e * e * a - a = e * (e * a - a) + (e * a - a) := by
      simp only [mul_sub, mul_assoc]
      abel
    rw [Function.comp_apply, hsub]
    exact (norm_add_le _ _).trans <| add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) le_rfl
  neBot := have := hl.neBot; inferInstance

/-- Along an eventually norm-bounded approximate unit of a seminormed ring, `e * a → a`
uniformly for `a` in a totally bounded set. -/
theorem tendstoUniformlyOn_mul_right {A : Type*} [NonUnitalSeminormedRing A] {l : Filter A}
    (hl : l.IsApproximateUnit) {C : ℝ} (hC : ∀ᶠ e in l, ‖e‖ ≤ C)
    {K : Set A} (hK : TotallyBounded K) : TendstoUniformlyOn (fun e a => e * a) id l K :=
  TauCeti.tendstoUniformlyOn_of_lipschitzWith
    (TauCeti.eventually_lipschitzWith_mul_left (K := C.toNNReal)
      (hC.mono fun _ he => by exact_mod_cast he.trans (Real.le_coe_toNNReal C)))
    hK fun a _ => hl.tendsto_mul_right a

/-- Along an eventually norm-bounded approximate unit of a seminormed ring, `a * e → a`
uniformly for `a` in a totally bounded set. -/
theorem tendstoUniformlyOn_mul_left {A : Type*} [NonUnitalSeminormedRing A] {l : Filter A}
    (hl : l.IsApproximateUnit) {C : ℝ} (hC : ∀ᶠ e in l, ‖e‖ ≤ C)
    {K : Set A} (hK : TotallyBounded K) : TendstoUniformlyOn (fun e a => a * e) id l K :=
  TauCeti.tendstoUniformlyOn_of_lipschitzWith
    (TauCeti.eventually_lipschitzWith_mul_right (K := C.toNNReal)
      (hC.mono fun _ he => by exact_mod_cast he.trans (Real.le_coe_toNNReal C)))
    hK fun a _ => hl.tendsto_mul_left a

end Filter.IsApproximateUnit

namespace IsClosed

variable {A : Type*} [NonUnitalSeminormedRing A]

/-- If `x * e → x` and `e * x → x` along a proper filter of eventually norm-bounded `e` with
`e * x * e` eventually in a closed set `s`, then `x ∈ s`. -/
theorem mem_of_tendsto_mul {s : Set A} {x : A} (hs : IsClosed s) {l : Filter A} [l.NeBot]
    (hmem : ∀ᶠ e in l, e * x * e ∈ s) (hbdd : IsBoundedUnder (· ≤ ·) l (‖·‖))
    (hr : Tendsto (x * ·) l (𝓝 x)) (hl : Tendsto (· * x) l (𝓝 x)) : x ∈ s :=
  hs.mem_of_tendsto (TauCeti.tendsto_mul_mul_of_isBoundedUnder (u := id) (v := id) hbdd hl hr) hmem

end IsClosed
