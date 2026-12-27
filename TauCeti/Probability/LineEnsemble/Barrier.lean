/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Probability.LineEnsemble.Ordering
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Strictly ordered curves between two barriers

For an upper barrier `f` and a lower barrier `g` on a space of times `T`, with values in the
extended reals, `TauCeti.avoidingEvent f g` is the set of line configurations `L : C(ι × T, ℝ)`
that are strictly ordered and stay strictly between the barriers. Conditioning independent
Brownian bridges on this event gives the avoiding bridge ensembles of Corwin and Hammond, *Brownian
Gibbs property for Airy line ensembles*, Invent. Math. 195 (2014), Definition 2.2.

Suppose that there are finitely many curves and that the barriers are continuous. On a compact
space of times the event is open. On a normal paracompact T₁ space of times, if `g < f` everywhere
and the index set of the curves is discrete, the event contains a configuration with any prescribed
values at two different times that are strictly ordered and strictly between the barriers.

## Main definitions

* `TauCeti.avoidingEvent`: strictly ordered configurations strictly between two barriers.

## Main results

* `TauCeti.isOpen_avoidingEvent`, `TauCeti.measurableSet_avoidingEvent`: the event is open, hence
  Borel, for finitely many curves on a compact space of times and continuous barriers.
* `TauCeti.isOpen_setOfPred_mem_avoidingEvent`: it is open jointly in the barriers and the curves.
* `TauCeti.exists_mem_avoidingEvent`: between continuous barriers `g < f` on a normal paracompact
  T₁ space of times, configurations in the event with prescribed admissible values at two
  different times.
-/

public section

open Set
open scoped Topology

namespace TauCeti

variable {ι T : Type*} [TopologicalSpace ι] [Preorder ι] [TopologicalSpace T]

/-- The strictly ordered line configurations that stay strictly between the lower barrier `g` and
the upper barrier `f`. The barriers may take the values `⊥` and `⊤`, which impose no condition. -/
def avoidingEvent (f g : T → EReal) : Set C(ι × T, ℝ) :=
  {L | L.IsStrictlyOrdered ∧ ∀ i t, g t < L (i, t) ∧ (L (i, t) : EReal) < f t}

/-- Membership in the avoiding event. -/
@[simp]
theorem mem_avoidingEvent {f g : T → EReal} {L : C(ι × T, ℝ)} :
    L ∈ avoidingEvent f g ↔
      L.IsStrictlyOrdered ∧ ∀ i t, g t < L (i, t) ∧ (L (i, t) : EReal) < f t := Iff.rfl

/-- Without barriers the event consists of the strictly ordered configurations. -/
theorem avoidingEvent_top_bot :
    avoidingEvent (ι := ι) (T := T) ⊤ ⊥ = {L | L.IsStrictlyOrdered} := by
  ext L
  simp [EReal.bot_lt_coe, EReal.coe_lt_top]

/-- For finitely many curves on a compact space of times, staying strictly ordered and strictly
between two continuous barriers is an open condition on the barriers and the curves together. -/
theorem isOpen_setOfPred_mem_avoidingEvent [Finite ι] [CompactSpace T] :
    IsOpen {p : (C(T, EReal) × C(T, EReal)) × C(ι × T, ℝ) | p.2 ∈ avoidingEvent p.1.1 p.1.2} := by
  let up : C(ι × T, ℝ) → C(ι × T, EReal) := ContinuousMap.comp ⟨_, continuous_coe_real_ereal⟩
  have hup : Continuous up := ContinuousMap.continuous_postcomp _
  let ext : C(T, EReal) → C(ι × T, EReal) := fun f ↦ f.comp ContinuousMap.snd
  have hext : Continuous ext := ContinuousMap.continuous_precomp _
  have hlt := ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := ι × T))
    (isOpen_lt_prod (X := EReal))
  have hbar : IsOpen {p : (C(T, EReal) × C(T, EReal)) × C(ι × T, ℝ) |
      ∀ i t, p.1.2 t < p.2 (i, t) ∧ (p.2 (i, t) : EReal) < p.1.1 t} := by
    convert (hlt.preimage (ContinuousMap.continuous_prodMk.comp
      ((hext.comp continuous_fst.snd).prodMk (hup.comp continuous_snd)))).inter
      (hlt.preimage (ContinuousMap.continuous_prodMk.comp
        ((hup.comp continuous_snd).prodMk (hext.comp continuous_fst.fst)))) using 1
    ext p
    simp [MapsTo, up, ext, forall_and]
  simp only [avoidingEvent, ofPred_and]
  exact (ContinuousMap.isOpen_setOfPred_isStrictlyOrdered.preimage continuous_snd).inter hbar

/-- For finitely many curves on a compact space of times and continuous barriers, staying strictly
ordered and strictly between the barriers is an open condition. -/
theorem isOpen_avoidingEvent [Finite ι] [CompactSpace T]
    {f g : T → EReal} (hf : Continuous f) (hg : Continuous g) :
    IsOpen (avoidingEvent (ι := ι) f g) :=
  isOpen_setOfPred_mem_avoidingEvent.preimage
    (Continuous.prodMk_right ((⟨f, hf⟩, ⟨g, hg⟩) : C(T, EReal) × C(T, EReal)))

/-- For finitely many curves on a compact space of times and continuous barriers, staying strictly
ordered and strictly between the barriers is a Borel condition. -/
@[measurability]
theorem measurableSet_avoidingEvent [Finite ι] [CompactSpace T]
    {f g : T → EReal} (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet (avoidingEvent (ι := ι) f g) :=
  (isOpen_avoidingEvent hf hg).measurableSet

omit [TopologicalSpace ι] in
/-- Finitely many strictly ordered values strictly between two extended reals. -/
private lemma exists_strictAnti_between [Finite ι] {l u : EReal} (h : l < u) :
    ∃ v : ι → ℝ, StrictAnti v ∧ ∀ i, l < v i ∧ (v i : EReal) < u := by
  obtain ⟨p, hgp, hpf⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨q, hpq, hqf⟩ := EReal.lt_iff_exists_real_btwn.1 hpf
  have hd : 0 < q - p := sub_pos.2 (EReal.coe_lt_coe_iff.1 hpq)
  let c (i : ι) : ℕ := (Iio i).ncard
  refine ⟨fun i ↦ p + (q - p) / ((c i : ℝ) + 1), fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have : (c i : ℝ) < c j := by exact_mod_cast ncard_lt_ncard (Iio_ssubset_Iio hij)
    dsimp only
    gcongr
  · have h0 : 0 < (q - p) / ((c i : ℝ) + 1) := by positivity
    have h1 : (q - p) / ((c i : ℝ) + 1) ≤ q - p :=
      div_le_self hd.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact ⟨hgp.trans (EReal.coe_lt_coe_iff.2 (by linarith)),
      (EReal.coe_le_coe_iff.2 (by linarith)).trans_lt hqf⟩

omit [TopologicalSpace ι] in
/-- Strictly ordered values strictly between two extended reals form a convex set. -/
private lemma convex_setOf_strictAnti_between (l u : EReal) :
    Convex ℝ {v : ι → ℝ | StrictAnti v ∧ ∀ i, l < v i ∧ (v i : EReal) < u} := by
  rintro v ⟨hv, hvb⟩ w ⟨hw, hwb⟩ p q hp hq hpq
  have hI : Convex ℝ ((fun r : ℝ ↦ (r : EReal)) ⁻¹' Ioo l u) :=
    (ordConnected_Ioo.preimage_mono EReal.coe_strictMono.monotone).convex
  refine ⟨fun i j hij ↦ sub_pos.1 ?_, fun i ↦ hI (hvb i) (hwb i) hp hq hpq⟩
  refine (convex_Ioi (0 : ℝ) (sub_pos.2 (hv hij)) (sub_pos.2 (hw hij)) hp hq hpq).trans_eq ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Between continuous barriers `g < f` there are finitely many strictly ordered continuous curves
with prescribed values at two different times, as soon as the prescribed values are strictly
ordered and strictly between the barriers. -/
theorem exists_mem_avoidingEvent [DiscreteTopology ι] [Finite ι] [NormalSpace T]
    [ParacompactSpace T] [T1Space T] {a b : T} (hab : a ≠ b) {f g : T → EReal}
    (hf : Continuous f) (hg : Continuous g) (hgf : ∀ t, g t < f t) {x y : ι → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y)
    (ha : ∀ i, g a < x i ∧ (x i : EReal) < f a) (hb : ∀ i, g b < y i ∧ (y i : EReal) < f b) :
    ∃ L ∈ avoidingEvent (ι := ι) f g, ∀ i, L (i, a) = x i ∧ L (i, b) = y i := by
  -- The admissible values at each time form a convex set, and near each time some constant is
  -- admissible, so a partition of unity glues constants to a continuous selection.
  let A (t : T) : Set (ι → ℝ) :=
    {v | StrictAnti v ∧ ∀ i, g t < v i ∧ (v i : EReal) < f t} ∩
      {v | (t = a → v = x) ∧ (t = b → v = y)}
  have hconv (t : T) : Convex ℝ (A t) :=
    (convex_setOf_strictAnti_between _ _).inter fun v hv w hw p q _ _ hpq ↦
      ⟨fun ht ↦ by rw [hv.1 ht, hw.1 ht, ← add_smul, hpq, one_smul],
        fun ht ↦ by rw [hv.2 ht, hw.2 ht, ← add_smul, hpq, one_smul]⟩
  have hopen (v : ι → ℝ) : IsOpen {t | ∀ i, g t < v i ∧ (v i : EReal) < f t} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt hg continuous_const).inter (isOpen_lt continuous_const hf)
  have hlocal (t : T) : ∃ v, ∀ᶠ s in 𝓝 t, v ∈ A s := by
    by_cases hta : t = a
    · subst hta
      refine ⟨x, ?_⟩
      filter_upwards [(hopen x).mem_nhds ha, isOpen_ne.mem_nhds hab] with s hs hsb
      exact ⟨⟨hx, hs⟩, fun _ ↦ rfl, fun h ↦ absurd h hsb⟩
    by_cases htb : t = b
    · subst htb
      refine ⟨y, ?_⟩
      filter_upwards [(hopen y).mem_nhds hb, isOpen_ne.mem_nhds hab.symm] with s hs hsa
      exact ⟨⟨hy, hs⟩, fun h ↦ absurd h hsa, fun _ ↦ rfl⟩
    obtain ⟨v, hv, hvb⟩ := exists_strictAnti_between (ι := ι) (hgf t)
    refine ⟨v, ?_⟩
    filter_upwards [(hopen v).mem_nhds hvb, isOpen_ne.mem_nhds hta, isOpen_ne.mem_nhds htb]
      with s hs hsa hsb
    exact ⟨⟨hv, hs⟩, fun h ↦ absurd h hsa, fun h ↦ absurd h hsb⟩
  obtain ⟨w, hw⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hlocal
  refine ⟨⟨fun p ↦ w p.2 p.1, continuous_prod_of_discrete_left.2 fun i ↦
      (continuous_apply i).comp w.continuous⟩,
    ⟨.of_strictAnti fun t ↦ (hw t).1.1, fun i t ↦ (hw t).1.2 i⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · exact congrFun ((hw a).2.1 rfl) i
  · exact congrFun ((hw b).2.2 rfl) i

end TauCeti
