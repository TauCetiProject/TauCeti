/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Algebra.Notation.Indicator
import TauCeti.Algebra.Order.Interval.Increment
import TauCeti.Data.Finsupp.Single

/-!
# Images of simple processes and associativity of the elementary integral

A simple process `V : SimpleProcess E 𝓕` can be pushed forward by a continuous linear map
`L : E →L[ℝ] E'` (`SimpleProcess.map`, applied to the value at `⊥` and to every height), and two
simple processes `V` and `W` can be combined pointwise by a continuous bilinear map
`B : E →L[ℝ] F →L[ℝ] G` (`SimpleProcess.map₂`): its value at `⊥` is `B (V ⊥) (W ⊥)`, and every
pair of intervals `(s, t]` of `V` and `(s', t']` of `W` with `s' ≤ t` and `s ≤ t'` contributes the
height `B v w` on their intersection `(max s s', min t t']`. For operator-valued simple processes,
`SimpleProcess.comp V W` is the case of composition.

These operations act on presentations, on which `map L` is linear and `map₂ B` is bilinear, and
their processes are the expected ones:
`map L V` is `L ∘ V` and `map₂ B V W` is `t ω ↦ B (V t ω) (W t ω)`. The main result is the
**associativity** of the elementary integral: if `B₁ x (B₂ y z) = B₄ (B₃ x y) z` for all
`x, y, z`, then integrating `V` against the elementary integral `W ●[B₂] X` is integrating the
product `map₂ B₃ V W` against `X`,
`V ●[B₁] (W ●[B₂] X) = map₂ B₃ V W ●[B₄] X`. It is the elementary case of the associativity of
the stochastic integral. With the scalar multiplication, `map₂` multiplies a simple process by a
real simple process, for instance by the indicator of a finite disjoint union of sets `{⊥} × A`
with `A ∈ 𝓕 ⊥` and `(s, t] × A` with `A ∈ 𝓕 s`.

## Main definitions

* `TauCeti.SimpleProcess.map L V`: the image of `V` by a continuous linear map `L`.
* `TauCeti.SimpleProcess.map₂ B V W`: the pointwise image of `V` and `W` by a continuous bilinear
  map `B`.
* `TauCeti.SimpleProcess.comp V W`: the pointwise composition of operator-valued simple processes.

## Main statements

* `TauCeti.SimpleProcess.coe_map`, `TauCeti.SimpleProcess.integral_map`: `⇑(map L V) = L ∘ V`
  and `map L V ●[B] X = V ●[B ∘ L] X`.
* `TauCeti.SimpleProcess.integral_continuousLinearMap_comp`: integrating against `L ∘ X`.
* `TauCeti.SimpleProcess.coe_map₂`: the process of `map₂ B V W` is `B (V t ω) (W t ω)`.
* `TauCeti.SimpleProcess.map₂_swap`: `map₂ B V W = map₂ B.flip W V`.
* `TauCeti.SimpleProcess.sum_value_map`, `TauCeti.SimpleProcess.sum_value_map₂`: sums over the
  intervals of `map L V` and of `map₂ B V W`.
* `TauCeti.SimpleProcess.integral_assoc`: associativity of the elementary integral.
* `TauCeti.SimpleProcess.integralEval_assoc`: `V ●L (W ●L X) = comp V W ●L X`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.

## Provenance

The definitions of `map`, `map₂` and `comp` follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/SimpleProcess.lean`, by Rémy Degenne and Thomas Zhu. Here the
intersection of two intervals is written with `max` and `min`. The statements and proofs about them
were written for this file from the mathematics.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace SimpleProcess

variable {ι Ω E E' F G : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Image by a continuous linear map -/

section Map

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-- The image of a simple process by a continuous linear map `L`, applied to the value at `⊥` and
to every height. Its process is `L ∘ V` (`SimpleProcess.coe_map`). -/
def map (L : E →L[ℝ] E') (V : SimpleProcess E 𝓕) : SimpleProcess E' 𝓕 where
  valueBot ω := L (V.valueBot ω)
  value := V.value.mapRange (fun f ω ↦ L (f ω)) (by ext; simp)
  le_of_mem_support_value p hp := V.le_of_mem_support_value p (Finsupp.support_mapRange hp)
  stronglyMeasurable_valueBot := L.continuous.comp_stronglyMeasurable V.stronglyMeasurable_valueBot
  stronglyMeasurable_value' p _ := by
    rw [Finsupp.mapRange_apply]
    exact L.continuous.comp_stronglyMeasurable (V.stronglyMeasurable_value p)
  bounded_valueBot := by
    obtain ⟨C, hC⟩ := V.bounded_valueBot
    exact ⟨‖L‖ * C, fun ω ↦ (L.le_opNorm _).trans (by gcongr; exact hC ω)⟩
  bounded_value := by
    obtain ⟨C, hC⟩ := V.exists_norm_value_le
    refine ⟨‖L‖ * C, fun p _ ω ↦ ?_⟩
    rw [Finsupp.mapRange_apply]
    exact (L.le_opNorm _).trans (by gcongr; exact hC p ω)

variable (L : E →L[ℝ] E') (V : SimpleProcess E 𝓕)

@[simp] theorem valueBot_map : (V.map L).valueBot = fun ω ↦ L (V.valueBot ω) := (rfl)

/-- The heights of `map L V`, as a finitely supported function. -/
theorem value_map :
    (V.map L).value = V.value.mapRange (fun f ω ↦ L (f ω)) (by ext; simp) := (rfl)

@[simp] theorem value_map_apply (p : ι × ι) :
    (V.map L).value p = fun ω ↦ L (V.value p ω) := (rfl)

/-- A sum over the intervals of `map L V`, of a function vanishing at the height `0`, is the sum
over the intervals `p` of `V` of its value at the height `L (V.value p)`. -/
theorem sum_value_map {M : Type*} [AddCommMonoid M] {g : ι × ι → (Ω → E') → M}
    (h_zero : ∀ p, g p 0 = 0) :
    (V.map L).value.sum g = ∑ p ∈ V.value.support, g p (fun ω ↦ L (V.value p ω)) := by
  rw [value_map, Finsupp.sum_mapRange_index h_zero, Finsupp.sum]

/-- The process of `map L V` is `L ∘ V`. -/
@[simp]
theorem coe_map : ⇑(V.map L) = fun t ω ↦ L (V t ω) := by
  ext t ω
  have h := sum_value_map L V (g := fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) t)
    fun _ ↦ by simp
  -- `coe_apply` is a sum over the support, so write the `Finsupp.sum` of `h` in this form
  simp only [Finsupp.sum] at h
  simp only [coe_apply, h, valueBot_map, map_add, map_sum, map_indicator, Function.comp_def]

@[simp]
protected theorem map_zero : (0 : SimpleProcess E 𝓕).map L = 0 := by
  ext <;> simp

@[simp]
protected theorem map_add (V W : SimpleProcess E 𝓕) : (V + W).map L = V.map L + W.map L := by
  ext <;> simp

@[simp]
protected theorem map_neg : (-V).map L = -V.map L := by
  ext <;> simp

@[simp]
protected theorem map_sub (V W : SimpleProcess E 𝓕) : (V - W).map L = V.map L - W.map L := by
  ext <;> simp

@[simp]
protected theorem map_smul (c : ℝ) : (c • V).map L = c • V.map L := by
  ext <;> simp

end Map

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-! ### Pointwise image by a continuous bilinear map -/

section Map₂

/-- The pointwise image of two simple processes by a continuous bilinear map `B`: the value at `⊥`
is `B (V.valueBot ω) (W.valueBot ω)`, and each pair of intervals `p` of `V` and `q` of `W` with
`q.1 ≤ p.2` and `p.1 ≤ q.2` contributes the height `B (V.value p ω) (W.value q ω)` on their
intersection `(max p.1 q.1, min p.2 q.2]`. This includes adjacent intervals, whose height is on an
empty interval `(b, b]` and does not affect the process. The process is `B (V t ω) (W t ω)`
(`SimpleProcess.coe_map₂`). -/
def map₂ (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕) :
    SimpleProcess G 𝓕 where
  valueBot ω := B (V.valueBot ω) (W.valueBot ω)
  value := V.value.sum fun p v ↦ W.value.sum fun q w ↦
    Finsupp.single (max p.1 q.1, min p.2 q.2)
      (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then fun ω ↦ B (v ω) (w ω) else 0)
  le_of_mem_support_value r hr := by
    classical
    obtain ⟨p, hp, hr⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hr)
    obtain ⟨q, hq, hr⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hr)
    split_ifs at hr with h
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hr)]
      exact max_le (le_min (V.le_of_mem_support_value p hp) h.2)
        (le_min h.1 (W.le_of_mem_support_value q hq))
    · simp at hr
  stronglyMeasurable_valueBot :=
    B.continuous₂.comp_stronglyMeasurable
      (V.stronglyMeasurable_valueBot.prodMk W.stronglyMeasurable_valueBot)
  stronglyMeasurable_value' r _ := by
    simp only [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.stronglyMeasurable_sum _ fun p _ ↦ Finset.stronglyMeasurable_sum _ fun q _ ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with hr
    · subst hr
      exact B.continuous₂.comp_stronglyMeasurable
        (((V.stronglyMeasurable_value p).mono (𝓕.mono (le_max_left _ _))).prodMk
          ((W.stronglyMeasurable_value q).mono (𝓕.mono (le_max_right _ _))))
    all_goals exact stronglyMeasurable_zero
  bounded_valueBot := by
    obtain ⟨C, hC⟩ := V.bounded_valueBot
    obtain ⟨D, hD⟩ := W.bounded_valueBot
    refine ⟨‖B‖ * max C 0 * max D 0, fun ω ↦ (B.le_opNorm₂ _ _).trans ?_⟩
    gcongr
    exacts [(hC ω).trans (le_max_left _ _), (hD ω).trans (le_max_left _ _)]
  bounded_value := by
    obtain ⟨C, hC⟩ := V.exists_norm_value_le
    obtain ⟨D, hD⟩ := W.exists_norm_value_le
    refine ⟨∑ _p ∈ V.value.support, ∑ _q ∈ W.value.support, ‖B‖ * max C 0 * max D 0,
      fun r _ ω ↦ ?_⟩
    simp only [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply]
    refine norm_sum_le_of_le _ fun p _ ↦ norm_sum_le_of_le _ fun q _ ↦ ?_
    rw [Finsupp.single_apply]
    have hBCD : 0 ≤ ‖B‖ * max C 0 * max D 0 := by positivity
    split_ifs
    · exact (B.le_opNorm₂ _ _).trans (by
        gcongr
        exacts [(hC p ω).trans (le_max_left _ _), (hD q ω).trans (le_max_left _ _)])
    all_goals simpa using hBCD

variable (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕)

@[simp] theorem valueBot_map₂ :
    (map₂ B V W).valueBot = fun ω ↦ B (V.valueBot ω) (W.valueBot ω) := (rfl)

/-- The heights of `map₂ B V W`, as a sum over the pairs of intervals of `V` and `W`. -/
theorem value_map₂ :
    (map₂ B V W).value = V.value.sum fun p v ↦ W.value.sum fun q w ↦
      Finsupp.single (max p.1 q.1, min p.2 q.2)
        (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then fun ω ↦ B (v ω) (w ω) else 0) := (rfl)

/-- A sum over the intervals of `map₂ B V W`, of a function additive in the height, is the sum over
the pairs of intervals `p` of `V` and `q` of `W` of its value at the intersection of `p` and `q`,
with the height `B (V.value p) (W.value q)` when `q.1 ≤ p.2` and `p.1 ≤ q.2`, and `0` otherwise. -/
theorem sum_value_map₂ {M : Type*} [AddCommMonoid M] {g : ι × ι → (Ω → G) → M}
    (h_zero : ∀ r, g r 0 = 0) (h_add : ∀ r u v, g r (u + v) = g r u + g r v) :
    (map₂ B V W).value.sum g =
      ∑ p ∈ V.value.support, ∑ q ∈ W.value.support, g (max p.1 q.1, min p.2 q.2)
        (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then fun ω ↦ B (V.value p ω) (W.value q ω) else 0) := by
  rw [value_map₂, Finsupp.sum_sum_index h_zero h_add]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact Finsupp.sum_finsetSum_single_index h_zero h_add

/-- The process of `map₂ B V W` is `t ω ↦ B (V t ω) (W t ω)`. -/
@[simp]
theorem coe_map₂ : ⇑(map₂ B V W) = fun t ω ↦ B (V t ω) (W t ω) := by
  ext t ω
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  have h := sum_value_map₂ B V W (g := fun r u ↦ (Set.Ioc r.1 r.2).indicator (fun _ ↦ u ω) t)
    (fun _ ↦ by simp) fun _ _ _ ↦ congrFun (Set.indicator_add _ _ _) _
  -- `apply_of_ne_bot` is a sum over the support, so write the `Finsupp.sum` of `h` in this form
  simp only [Finsupp.sum] at h
  rw [apply_of_ne_bot _ ht, apply_of_ne_bot _ ht, apply_of_ne_bot _ ht, h, map_sum B,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Set.inter_indicator_map₂ (op := fun x y ↦ B x y) (by simp) (by simp), Set.Ioc_inter_Ioc]
  split_ifs with hpq
  · rfl
  · rw [Set.Ioc_eq_empty (by grind)]
    simp

/-- `map₂` is symmetric up to exchanging the arguments of the bilinear map. -/
theorem map₂_swap : map₂ B V W = map₂ B.flip W V := by
  ext1
  · simp
  · rw [value_map₂, value_map₂, Finsupp.sum_comm]
    refine Finsupp.sum_congr fun q _ ↦ Finsupp.sum_congr fun p _ ↦ ?_
    rw [max_comm, min_comm]
    congr 1
    split_ifs <;> first | (ext; simp; done) | (exfalso; tauto)

/-! #### Bilinearity on presentations -/

@[simp]
theorem map₂_zero_left : map₂ B (0 : SimpleProcess E 𝓕) W = 0 := by
  ext1
  · ext; simp
  · simp [value_map₂]

@[simp]
theorem map₂_add_left (V₁ V₂ : SimpleProcess E 𝓕) :
    map₂ B (V₁ + V₂) W = map₂ B V₁ W + map₂ B V₂ W := by
  ext1
  · ext; simp
  · simp only [value_map₂, value_add]
    refine Finsupp.sum_add_index' (fun p ↦ ?_) fun p v₁ v₂ ↦ ?_
    · simp [← Pi.zero_def]
    · rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun q _ ↦ ?_
      rw [← Finsupp.single_add]
      congr 1
      split_ifs
      · ext; simp
      · simp

@[simp]
theorem map₂_neg_left : map₂ B (-V) W = -map₂ B V W := by
  rw [eq_neg_iff_add_eq_zero, ← map₂_add_left, neg_add_cancel, map₂_zero_left]

@[simp]
theorem map₂_sub_left (V₁ V₂ : SimpleProcess E 𝓕) :
    map₂ B (V₁ - V₂) W = map₂ B V₁ W - map₂ B V₂ W := by
  rw [sub_eq_add_neg, map₂_add_left, map₂_neg_left, sub_eq_add_neg]

@[simp]
theorem map₂_smul_left (c : ℝ) : map₂ B (c • V) W = c • map₂ B V W := by
  ext1
  · ext; simp
  · simp only [value_map₂, value_smul]
    rw [Finsupp.sum_smul_index' fun p ↦ by simp [← Pi.zero_def], Finsupp.smul_sum]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun q _ ↦ ?_
    rw [Finsupp.smul_single]
    congr 1
    split_ifs
    · ext; simp
    · simp

@[simp]
theorem map₂_zero_right : map₂ B V (0 : SimpleProcess F 𝓕) = 0 := by
  rw [map₂_swap, map₂_zero_left]

@[simp]
theorem map₂_add_right (W₁ W₂ : SimpleProcess F 𝓕) :
    map₂ B V (W₁ + W₂) = map₂ B V W₁ + map₂ B V W₂ := by
  rw [map₂_swap, map₂_add_left, ← map₂_swap, ← map₂_swap]

@[simp]
theorem map₂_neg_right : map₂ B V (-W) = -map₂ B V W := by
  rw [map₂_swap, map₂_neg_left, ← map₂_swap]

@[simp]
theorem map₂_sub_right (W₁ W₂ : SimpleProcess F 𝓕) :
    map₂ B V (W₁ - W₂) = map₂ B V W₁ - map₂ B V W₂ := by
  rw [map₂_swap, map₂_sub_left, ← map₂_swap, ← map₂_swap]

@[simp]
theorem map₂_smul_right (c : ℝ) : map₂ B V (c • W) = c • map₂ B V W := by
  rw [map₂_swap, map₂_smul_left, ← map₂_swap]

/-! #### Associativity -/

/-- **Associativity of the elementary integral.** If `B₁ x (B₂ y z) = B₄ (B₃ x y) z` for all
`x, y, z`, then `V ●[B₁] (W ●[B₂] X) = map₂ B₃ V W ●[B₄] X`. -/
theorem integral_assoc {H I J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup I] [NormedSpace ℝ I] [NormedAddCommGroup J] [NormedSpace ℝ J]
    {B₁ : E →L[ℝ] H →L[ℝ] I} {B₂ : F →L[ℝ] G →L[ℝ] H} {B₃ : E →L[ℝ] F →L[ℝ] J}
    {B₄ : J →L[ℝ] G →L[ℝ] I} (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z)
    (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕) (X : ι → Ω → G) :
    (V ●[B₁] (W ●[B₂] X)) = (map₂ B₃ V W ●[B₄] X) := by
  ext t ω
  have h := sum_value_map₂ B₃ V W
    (g := fun r u ↦ B₄ (u ω) (X (min r.2 t) ω - X (min r.1 t) ω))
    (fun _ ↦ by simp) fun _ _ _ ↦ by simp
  -- `integral_apply` is a sum over the support, so write the `Finsupp.sum` of `h` in this form
  simp only [Finsupp.sum] at h
  simp only [integral_apply, h, map_sum, ← Finset.sum_sub_distrib, ← map_sub, hB]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  have hp := V.le_of_mem_support_value p hp
  have hq := W.le_of_mem_support_value q hq
  have hinc := apply_min_sub_apply_min_sub_apply_min_sub_apply_min (fun u ↦ X (min u t) ω) hq hp
  have hiff : max q.1 p.1 ≤ min q.2 p.2 ↔ q.1 ≤ p.2 ∧ p.1 ≤ q.2 := by
    simp [hp, hq, and_comm]
  simp only [← min_assoc]
  rw [hinc, max_comm p.1, min_comm p.2]
  simp only [hiff]
  split_ifs <;> simp

/-! ### Composition of operator-valued simple processes -/

/-- The pointwise composition of two simple processes with values in continuous linear maps:
`comp V W t ω = (V t ω).comp (W t ω)` (`SimpleProcess.coe_comp`). -/
def comp (V : SimpleProcess (F →L[ℝ] G) 𝓕) (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
    SimpleProcess (E →L[ℝ] G) 𝓕 :=
  map₂ (ContinuousLinearMap.compL ℝ E F G) V W

/-- `comp V W` is the image of `V` and `W` by the composition of continuous linear maps. -/
theorem comp_def (V : SimpleProcess (F →L[ℝ] G) 𝓕) (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
    comp V W = map₂ (ContinuousLinearMap.compL ℝ E F G) V W := (rfl)

@[simp]
theorem valueBot_comp (V : SimpleProcess (F →L[ℝ] G) 𝓕) (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
    (comp V W).valueBot = fun ω ↦ (V.valueBot ω).comp (W.valueBot ω) := by
  simp [comp_def]

/-- The process of `comp V W` is the pointwise composition `(V t ω).comp (W t ω)`. -/
@[simp]
theorem coe_comp (V : SimpleProcess (F →L[ℝ] G) 𝓕) (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
    ⇑(comp V W) = fun t ω ↦ (V t ω).comp (W t ω) := by
  ext t ω : 2
  simp [comp]

/-- **Associativity of the elementary integral** of operator-valued simple processes:
`V ●L (W ●L X) = comp V W ●L X`. -/
theorem integralEval_assoc (V : SimpleProcess (F →L[ℝ] G) 𝓕)
    (W : SimpleProcess (E →L[ℝ] F) 𝓕) (X : ι → Ω → E) :
    (V ●L (W ●L X)) = (comp V W ●L X) :=
  integral_assoc (fun _ _ _ ↦ by simp) V W X

end Map₂

/-! ### The integral of an image -/

section IntegralMap

/-- Integrating the image `map L V` against `X` with the pairing `B` is integrating `V` with the
pairing `B ∘ L`. -/
@[simp]
theorem integral_map (B : E' →L[ℝ] F →L[ℝ] G) (L : E →L[ℝ] E') (V : SimpleProcess E 𝓕)
    (X : ι → Ω → F) : (V.map L ●[B] X) = (V ●[B.comp L] X) := by
  ext t ω
  have h := sum_value_map L V
    (g := fun p v ↦ B (v ω) (X (min p.2 t) ω - X (min p.1 t) ω)) fun _ ↦ by simp
  -- `integral_apply` is a sum over the support, so write the `Finsupp.sum` of `h` in this form
  simp only [Finsupp.sum] at h
  simp only [integral_apply, h, ContinuousLinearMap.comp_apply]

/-- Integrating against the image of `X` under a continuous linear map `L` with the pairing `B` is
integrating against `X` with the pairing `(v, x) ↦ B v (L x)`. -/
theorem integral_continuousLinearMap_comp (V : SimpleProcess E 𝓕) (B : E →L[ℝ] E' →L[ℝ] G)
    (L : F →L[ℝ] E') (X : ι → Ω → F) :
    (V ●[B] fun t ω ↦ L (X t ω)) = (V ●[B.bilinearComp (.id ℝ E) L] X) := by
  ext t ω
  simp [integral_apply]

end IntegralMap

end LinearOrder

end SimpleProcess

end TauCeti
