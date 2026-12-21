/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic

/-!
# Images of simple processes and associativity of the elementary integral

A simple process `V : SimpleProcess E 𝓕` can be pushed forward by a continuous linear map
`L : E →L[ℝ] E'` (`SimpleProcess.map`, applied to the value at `⊥` and to every height), and two
simple processes `V` and `W` can be combined pointwise by a continuous bilinear map
`B : E →L[ℝ] F →L[ℝ] G` (`SimpleProcess.map₂`): its value at `⊥` is `B (V ⊥) (W ⊥)`, and every
pair of intervals `(s, t]` of `V` and `(s', t']` of `W` that meet contributes the height
`B v w` on their intersection `(max s s', min t t']`. For operator-valued simple processes,
`SimpleProcess.comp V W` is the case of composition.

These operations act on presentations, and their processes are the expected ones:
`map L V` is `L ∘ V` and `map₂ B V W` is `t ω ↦ B (V t ω) (W t ω)`. The main result is the
**associativity** of the elementary integral: if `B₁ x (B₂ y z) = B₄ (B₃ x y) z` for all
`x, y, z`, then integrating `V` against the elementary integral `W ●[B₂] X` is integrating the
product `map₂ B₃ V W` against `X`,
`V ●[B₁] (W ●[B₂] X) = map₂ B₃ V W ●[B₄] X`. It is the elementary case of the associativity of
the stochastic integral, and `map₂` with the scalar multiplication is how a simple process is
restricted to a predictable set.

## Main definitions

* `TauCeti.SimpleProcess.map L V`: the image of `V` by a continuous linear map `L`.
* `TauCeti.SimpleProcess.map₂ B V W`: the pointwise image of `V` and `W` by a continuous bilinear
  map `B`.
* `TauCeti.SimpleProcess.comp V W`: the pointwise composition of operator-valued simple processes.

## Main statements

* `TauCeti.SimpleProcess.coe_map`, `TauCeti.SimpleProcess.integral_map`: `⇑(map L V) = L ∘ V`
  and `map L V ●[B] X = V ●[B ∘ L] X`.
* `TauCeti.SimpleProcess.coe_map₂`: the process of `map₂ B V W` is `B (V t ω) (W t ω)`.
* `TauCeti.SimpleProcess.map₂_swap`: `map₂ B V W = map₂ B.flip W V`.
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

/-- The process of a simple process, with the sum over its intervals written as `Finsupp.sum`. -/
private theorem coe_apply_eq_finsuppSum (V : SimpleProcess E 𝓕) (t : ι) (ω : Ω) :
    V t ω = ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot ω) t
      + V.value.sum fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) t :=
  coe_apply V t ω

variable (L : E →L[ℝ] E') (V : SimpleProcess E 𝓕)

@[simp] theorem valueBot_map : (V.map L).valueBot = fun ω ↦ L (V.valueBot ω) := (rfl)

@[simp] theorem value_map (p : ι × ι) : (V.map L).value p = fun ω ↦ L (V.value p ω) := (rfl)

/-- The process of `map L V` is `L ∘ V`. -/
@[simp]
theorem coe_map : ⇑(V.map L) = fun t ω ↦ L (V t ω) := by
  ext t ω
  have hind (s : Set ι) (x : E) :
      s.indicator (fun _ ↦ L x) t = L (s.indicator (fun _ ↦ x) t) :=
    by by_cases h : t ∈ s <;> simp [h]
  rw [coe_apply_eq_finsuppSum, coe_apply_eq_finsuppSum, map_add, map,
    Finsupp.sum_mapRange_index (fun _ ↦ by simp), Finsupp.sum, Finsupp.sum, map_sum]
  simp only [hind]

end Map

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-- The elementary integral, with the sum over the intervals written as `Finsupp.sum`. -/
private theorem integral_apply_eq_finsuppSum {B : E →L[ℝ] F →L[ℝ] G} (V : SimpleProcess E 𝓕)
    (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (V ●[B] X) t ω = V.value.sum fun p v ↦ B (v ω) (X (min p.2 t) ω - X (min p.1 t) ω) :=
  integral_apply V X t ω

/-! ### Pointwise image by a continuous bilinear map -/

section Map₂

/-- The pointwise image of two simple processes by a continuous bilinear map `B`: the value at `⊥`
is `B (V.valueBot ω) (W.valueBot ω)`, and each pair of intervals `p` of `V` and `q` of `W` that
meet contributes the height `B (V.value p ω) (W.value q ω)` on their intersection
`(max p.1 q.1, min p.2 q.2]`. Its process is `B (V t ω) (W t ω)` (`SimpleProcess.coe_map₂`). -/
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
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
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
with the height `B (V.value p) (W.value q)` when they meet and `0` otherwise. -/
theorem sum_value_map₂ {M : Type*} [AddCommMonoid M] {g : ι × ι → (Ω → G) → M}
    (h_zero : ∀ r, g r 0 = 0) (h_add : ∀ r u v, g r (u + v) = g r u + g r v) :
    (map₂ B V W).value.sum g =
      ∑ p ∈ V.value.support, ∑ q ∈ W.value.support, g (max p.1 q.1, min p.2 q.2)
        (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then fun ω ↦ B (V.value p ω) (W.value q ω) else 0) := by
  rw [value_map₂, Finsupp.sum_sum_index h_zero h_add]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [Finsupp.sum_sum_index h_zero h_add]
  exact Finset.sum_congr rfl fun q _ ↦ Finsupp.sum_single_index (h_zero _)

omit [OrderBot ι] in
/-- The product of the indicators of two intervals `(a, b]` and `(c, d]` is the indicator of their
intersection `(max a c, min b d]`, which is empty unless `c ≤ b` and `a ≤ d`. -/
private theorem indicator_Ioc_max_min (x : E) (y : F) (t : ι) (a b c d : ι) :
    (Set.Ioc (max a c) (min b d)).indicator
        (fun _ ↦ if c ≤ b ∧ a ≤ d then B x y else 0) t =
      B ((Set.Ioc a b).indicator (fun _ ↦ x) t) ((Set.Ioc c d).indicator (fun _ ↦ y) t) := by
  simp only [Set.indicator_apply, Set.mem_Ioc, max_lt_iff, le_min_iff]
  split_ifs <;> first | rfl | (simp; done) | grind

/-- The process of `map₂ B V W` is `t ω ↦ B (V t ω) (W t ω)`. -/
@[simp]
theorem coe_map₂ : ⇑(map₂ B V W) = fun t ω ↦ B (V t ω) (W t ω) := by
  ext t ω
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  rw [coe_apply_eq_finsuppSum, Set.indicator_of_notMem ht, zero_add,
    sum_value_map₂ _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by
      simp only [Pi.add_apply]; exact congrFun (Set.indicator_add _ _ _) _,
    apply_of_ne_bot _ ht, apply_of_ne_bot _ ht, map_sum B, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← indicator_Ioc_max_min]
  congr 1
  ext
  split_ifs <;> rfl

/-- `map₂` is symmetric up to exchanging the arguments of the bilinear map. -/
theorem map₂_swap : map₂ B V W = map₂ B.flip W V := by
  ext1
  · simp
  · rw [value_map₂, value_map₂, Finsupp.sum_comm]
    refine Finsupp.sum_congr fun q _ ↦ Finsupp.sum_congr fun p _ ↦ ?_
    rw [max_comm, min_comm]
    congr 1
    split_ifs <;> first | (ext; simp; done) | (exfalso; tauto)

omit [OrderBot ι] in
/-- The increments of a function `f` over `(c, d]` and `(a, b]`, intersected, are its increment
over the intersection `(max a c, min b d]`, written with stopped versions: this is the identity
behind the associativity of the elementary integral. -/
private theorem sub_min_sub_sub_min_sub {M : Type*} [AddCommGroup M] (f : ι → M) {a b c d : ι}
    (hab : a ≤ b) (hcd : c ≤ d) :
    f (min d b) - f (min c b) - (f (min d a) - f (min c a)) =
      if c ≤ b ∧ a ≤ d then f (min b d) - f (max a c) else 0 := by
  split_ifs with h
  · rw [min_eq_left h.1, min_eq_right h.2, min_comm d b]
    rcases le_total a c with hac | hac
    · rw [min_eq_right hac, max_eq_right hac]
      abel
    · rw [min_eq_left hac, max_eq_left hac]
      abel
  · rcases not_and_or.1 h with h | h <;> rw [not_le] at h
    · rw [min_eq_right (h.le.trans hcd), min_eq_right h.le,
        min_eq_right (hab.trans (h.le.trans hcd)), min_eq_right (hab.trans h.le)]
      abel
    · rw [min_eq_left (h.le.trans hab), min_eq_left (hcd.trans (h.le.trans hab)),
        min_eq_left h.le, min_eq_left (hcd.trans h.le)]
      abel

/-- **Associativity of the elementary integral.** If `B₁ x (B₂ y z) = B₄ (B₃ x y) z` for all
`x, y, z`, then `V ●[B₁] (W ●[B₂] X) = map₂ B₃ V W ●[B₄] X`. -/
theorem integral_assoc {H I J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup I] [NormedSpace ℝ I] [NormedAddCommGroup J] [NormedSpace ℝ J]
    {B₁ : E →L[ℝ] H →L[ℝ] I} {B₂ : F →L[ℝ] G →L[ℝ] H} {B₃ : E →L[ℝ] F →L[ℝ] J}
    {B₄ : J →L[ℝ] G →L[ℝ] I} (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z)
    (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕) (X : ι → Ω → G) :
    (V ●[B₁] (W ●[B₂] X)) = (map₂ B₃ V W ●[B₄] X) := by
  ext t ω
  rw [integral_apply_eq_finsuppSum, integral_apply_eq_finsuppSum]
  simp only [integral_apply]
  rw [sum_value_map₂ _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by simp]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_sub_distrib, ← map_sub, hB]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  have h := sub_min_sub_sub_min_sub (fun u ↦ X (min u t) ω)
    (V.le_of_mem_support_value p hp) (W.le_of_mem_support_value q hq)
  simp only [← min_assoc] at h ⊢
  rw [h]
  split_ifs <;> simp

/-! ### Composition of operator-valued simple processes -/

/-- The pointwise composition of two simple processes with values in continuous linear maps:
`comp V W t ω = (V t ω).comp (W t ω)` (`SimpleProcess.coe_comp`). -/
def comp (V : SimpleProcess (F →L[ℝ] G) 𝓕) (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
    SimpleProcess (E →L[ℝ] G) 𝓕 :=
  map₂ (ContinuousLinearMap.compL ℝ E F G) V W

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
  rw [integral_apply_eq_finsuppSum, integral_apply_eq_finsuppSum, map,
    Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  simp only [ContinuousLinearMap.comp_apply]

end IntegralMap

end LinearOrder

end SimpleProcess

end TauCeti
