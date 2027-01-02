/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecoratedGraph.Rado
import TauCeti.Data.ZMod.Cast

/-!
# Weakly Rado decorated graphs are Rado up to scaling

On a countable vertex set, a decorated graph is weakly Rado if and only if some scaling of it is
Rado. So the unit that a weakly Rado graph allows in the realization of each extension request can
be removed for all requests at once, by one choice of units at the vertices.

The proof rests on two facts. An extension request over `S` is the restriction of an extension
request over any larger finite set, so in a weakly Rado graph each request is realized by infinitely
many vertices; in particular each level `n ≥ 1` is taken infinitely often. And there are only
countably many requests over a given finite set.

Weakly Rado graphs also tell their two infinite vertices apart. The labels into a realizing vertex
are prescribed exactly, so every admissible label from `v_ℓ(2)` occurs at every level. In particular
the label from `v_ℓ(2)` vanishes somewhere at every level at which the label from `v_ℓ(1)` is
prescribed by the logarithm, whereas the logarithmic label never vanishes. So no bijection of the
vertices preserving levels and labels can exchange `v_ℓ(1)` and `v_ℓ(2)`.

## Main results

* `TauCeti.DecoratedGraph.IsWeaklyRado.infinite_setOf_isRealizedBy`,
  `TauCeti.DecoratedGraph.IsRado.infinite_setOf_isRealizedBy`: requests have infinitely many
  realizers.
* `TauCeti.DecoratedGraph.IsWeaklyRado.infinite_setOf_level_eq`,
  `TauCeti.DecoratedGraph.IsRado.infinite_setOf_level_eq`: every level `n ≥ 1` is taken by
  infinitely many vertices.
* `TauCeti.DecoratedGraph.isRadoUpToScaling_iff_isWeaklyRado`: on a countable vertex set, Rado up
  to scaling and weakly Rado are the same condition.
* `TauCeti.DecoratedGraph.IsWeaklyRado.exists_cast_labelTwo_eq`: every admissible label from
  `v_ℓ(2)` occurs at every level `n ≥ 1`.
* `TauCeti.DecoratedGraph.IsWeaklyRado.exists_labelTwo_eq_zero`: the label from `v_ℓ(2)` vanishes
  at a vertex of every level at which the label from `v_ℓ(1)` is prescribed by the logarithm.
* `TauCeti.DecoratedGraph.IsWeaklyRado.exists_labelTwo_ne_labelOne`,
  `TauCeti.DecoratedGraph.IsRado.exists_labelTwo_ne_labelOne`: the labels out of the two infinite
  vertices differ at some vertex of each level `n ≥ 1`.
* `TauCeti.DecoratedGraph.IsWeaklyRado.exists_val_labelOne_apply_ne_val_labelTwo`: no
  level-preserving map carries the labels out of `v_ℓ(2)` to the labels out of `v_ℓ(1)` of another
  decorated graph, so the two infinite vertices cannot be exchanged.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Propositions 2.5 and 3.7, and Remark 2.7. The inductive choice of realizers in
  Propositions 2.5 and 3.7 scales only the labels out of the new vertex. Here the requested labels
  into it are corrected by the units already chosen, since scaling multiplies those labels too.
-/

public section

namespace TauCeti

namespace DecoratedGraph

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : LogNormalization ℓ} {V : Type*} {level : V → ℕ}
  {Φ : DecoratedGraph ℓ L V level} {S : Finset V}

/-! ### Requests have infinitely many realizers -/

/-- A notion of realization `R` that passes to restrictions, and under which every request is
realized by a vertex outside its finite set, has infinitely many realizers of every request: extend
the request to any finite set of vertices that the realizer should avoid. -/
private theorem Request.infinite_setOf_realizes (R : ∀ {T : Finset V}, Request Φ T → V → Prop)
    (hR : ∀ {S T : Finset V} (r : Request Φ T) (h : S ⊆ T) (v : V), R r v → R (r.restrict h) v)
    (hex : ∀ {T : Finset V} (r : Request Φ T), ∃ v ∉ T, R r v) (r : Request Φ S) :
    {v | R r v}.Infinite := by
  classical
  have h (T : Finset V) : ∃ v ∉ T, R r v := by
    obtain ⟨r', rfl⟩ := r.exists_restrict_eq (Finset.subset_union_left (s₂ := T))
    obtain ⟨v, hvT, hv⟩ := hex r'
    exact ⟨v, fun h ↦ hvT (Finset.mem_union_right _ h), hR r' _ v hv⟩
  intro hfin
  obtain ⟨v, hvT, hv⟩ := h hfin.toFinset
  exact hvT (hfin.mem_toFinset.2 hv)

/-- In a weakly Rado graph **every request is realized, up to a unit, by infinitely many
vertices**. -/
theorem IsWeaklyRado.infinite_setOf_isRealizedBy (hΦ : Φ.IsWeaklyRado) (r : Request Φ S) :
    {v | ∃ γ, r.IsRealizedBy v γ}.Infinite :=
  Request.infinite_setOf_realizes (fun r v ↦ ∃ γ, r.IsRealizedBy v γ)
    (fun _ h _ ⟨γ, hv⟩ ↦ ⟨γ, hv.restrict h⟩)
    (fun r ↦ (((isWeaklyRado_def Φ).1 hΦ).2 _ r).imp fun _ ⟨γ, hv⟩ ↦ ⟨hv.notMem, γ, hv⟩) r

/-- In a Rado graph **every request is realized exactly by infinitely many vertices**. -/
theorem IsRado.infinite_setOf_isRealizedBy (hΦ : Φ.IsRado) (r : Request Φ S) :
    {v | r.IsRealizedBy v 1}.Infinite :=
  Request.infinite_setOf_realizes (fun r v ↦ r.IsRealizedBy v 1) (fun _ h _ hv ↦ hv.restrict h)
    (fun r ↦ (((isRado_def Φ).1 hΦ).2 _ r).imp fun _ hv ↦ ⟨hv.notMem, hv⟩) r

/-- In a weakly Rado graph **every level `n ≥ 1` is taken by infinitely many vertices**. -/
theorem IsWeaklyRado.infinite_setOf_level_eq (hΦ : Φ.IsWeaklyRado) {n : ℕ} (hn : 1 ≤ n) :
    {v | level v = n}.Infinite := by
  obtain ⟨r, rfl⟩ := Request.exists_n_eq Φ hn
  refine (hΦ.infinite_setOf_isRealizedBy r).mono ?_
  rintro v ⟨_, hv⟩
  exact hv.level_eq

/-- In a Rado graph **every level `n ≥ 1` is taken by infinitely many vertices**. -/
theorem IsRado.infinite_setOf_level_eq (hΦ : Φ.IsRado) {n : ℕ} (hn : 1 ≤ n) :
    {v | level v = n}.Infinite :=
  hΦ.isWeaklyRado.infinite_setOf_level_eq hn

/-! ### The two infinite vertices are distinguished -/

/-- In a weakly Rado graph **every admissible label from `v_ℓ(2)` occurs at every level
`n ≥ 1`**. A label `b ∈ ℤ/ℓ^n` is admissible if, at `ℓ = 2`, it is odd exactly when `n = 1`. The
labels into a realizing vertex are prescribed exactly, also in the weak condition. -/
theorem IsWeaklyRado.exists_cast_labelTwo_eq (hΦ : Φ.IsWeaklyRado) {n : ℕ} (hn : 1 ≤ n)
    (b : ZMod (ℓ ^ n)) (hb : ℓ = 2 → ((b.cast : ZMod 2) = 1 ↔ n = 1)) :
    ∃ w, level w = n ∧ ((Φ.labelTwo w).cast : ZMod (ℓ ^ n)) = b := by
  obtain ⟨r, rfl⟩ := Request.exists_n_eq Φ hn
  obtain ⟨w, _, hw⟩ := ((isWeaklyRado_def Φ).1 hΦ).2 ∅
    { r with
      fromTwo := b
      cast_fromTwo_eq_one_iff := hb
      reciprocity := fun _ s ↦ absurd s.property (Finset.notMem_empty _) }
  exact ⟨w, hw.level_eq, hw.cast_labelTwo_eq⟩

/-- In a weakly Rado graph **the label from `v_ℓ(2)` vanishes at a vertex of every level `n`** at
which the label from `v_ℓ(1)` is prescribed by the logarithm, that is every `n ≥ 1` for odd `ℓ` and
every `n ≥ 2` for `ℓ = 2`. -/
theorem IsWeaklyRado.exists_labelTwo_eq_zero (hΦ : Φ.IsWeaklyRado) {n : ℕ}
    (hn : padicUnitsDepth ℓ ≤ n) : ∃ w, level w = n ∧ Φ.labelTwo w = 0 := by
  have h2 (h : ℓ = 2) : n ≠ 1 := by
    subst h
    rw [padicUnitsDepth_two] at hn
    omega
  obtain ⟨w, hw, h0⟩ :=
    hΦ.exists_cast_labelTwo_eq ((padicUnitsDepth_pos ℓ).trans_le hn) 0 fun h ↦ by simp [h2 h]
  exact ⟨w, hw,
    (ZMod.val_eq_zero _).1 ((ZMod.val_eq_val_of_cast_eq (by rw [hw]) h0).trans ZMod.val_zero)⟩

/-- In a weakly Rado graph **the labels out of `v_ℓ(2)` differ from those out of `v_ℓ(1)`** at a
vertex of every level `n ≥ 1` (Koymans–Pagano, Remark 2.7). At the levels where the label from
`v_ℓ(1)` is prescribed by the logarithm, that is every `n ≥ 1` for odd `ℓ` and every `n ≥ 2` for
`ℓ = 2`, the label from `v_ℓ(2)` can be requested to be `0`, which the logarithmic label never is.
At `ℓ = 2` and level `1` the label from `v₂(2)` is `1`, and the free label from `v₂(1)` can be
requested to be `0`. -/
theorem IsWeaklyRado.exists_labelTwo_ne_labelOne (hΦ : Φ.IsWeaklyRado) {n : ℕ} (hn : 1 ≤ n) :
    ∃ w, level w = n ∧ Φ.labelTwo w ≠ Φ.labelOne w := by
  by_cases hd : padicUnitsDepth ℓ ≤ n
  · obtain ⟨w, hw, h0⟩ := hΦ.exists_labelTwo_eq_zero hd
    exact ⟨w, hw, h0 ▸ (Φ.labelOne_ne_zero w (hw ▸ hd)).symm⟩
  -- Otherwise `ℓ = 2` and `n = 1`.
  have h2 : ℓ = 2 := by
    by_contra h
    rw [padicUnitsDepth_of_ne_two h] at hd
    omega
  obtain ⟨r, rfl⟩ := Request.exists_n_eq Φ hn
  obtain ⟨w, _, hw⟩ := ((isWeaklyRado_def Φ).1 hΦ).2 ∅
    { r with
      fromOne := 0
      fromOne_eq := fun h ↦ absurd h hd }
  refine ⟨w, hw.level_eq, fun h ↦ ?_⟩
  have h1 : level w = 1 := by
    have hl : level w = r.n := hw.level_eq
    have hd2 : padicUnitsDepth ℓ = 2 := h2 ▸ padicUnitsDepth_two
    omega
  have h0 : (Φ.labelOne w).val = 0 :=
    (ZMod.val_eq_val_of_cast_eq (by rw [hw.level_eq]) hw.cast_labelOne_eq).trans ZMod.val_zero
  have hodd := (Φ.labelTwo_odd_iff h2 w).2 h1
  rw [h, h0] at hodd
  exact absurd hodd (by decide)

/-- In a Rado graph **the labels out of `v_ℓ(2)` differ from those out of `v_ℓ(1)`** at a vertex of
every level `n ≥ 1` (Koymans–Pagano, Remark 2.7). -/
theorem IsRado.exists_labelTwo_ne_labelOne (hΦ : Φ.IsRado) {n : ℕ} (hn : 1 ≤ n) :
    ∃ w, level w = n ∧ Φ.labelTwo w ≠ Φ.labelOne w :=
  hΦ.isWeaklyRado.exists_labelTwo_ne_labelOne hn

/-- **The infinite vertices of a weakly Rado graph cannot be exchanged.** No level-preserving map
`e` from the finite vertices of a weakly Rado graph `Φ` to those of any decorated graph `Ψ` carries
the labels out of `v_ℓ(2)` in `Φ` to the labels out of `v_ℓ(1)` in `Ψ`. So a bijection of the
full vertex sets, infinite vertices included, that preserves levels and all labels fixes
`v_ℓ(1)` and `v_ℓ(2)`, the only vertices of infinite level: exchanging them would require this. -/
theorem IsWeaklyRado.exists_val_labelOne_apply_ne_val_labelTwo (hΦ : Φ.IsWeaklyRado)
    {W : Type*} {level' : W → ℕ} (Ψ : DecoratedGraph ℓ L W level') (e : V → W)
    (hl : ∀ v, level' (e v) = level v) :
    ∃ v, (Ψ.labelOne (e v)).val ≠ (Φ.labelTwo v).val := by
  obtain ⟨w, hw, h0⟩ := hΦ.exists_labelTwo_eq_zero le_rfl
  refine ⟨w, fun h ↦ Ψ.labelOne_ne_zero (e w) ((hl w).trans hw).ge ?_⟩
  rw [← ZMod.val_eq_zero, h, h0, ZMod.val_zero]

/-! ### Weakly Rado graphs are Rado up to scaling -/

/-- One step of the inductive choice of realizers. Units `γ` have been chosen, and those at the
finite set `A` are final. Then units `γ'` can be chosen, unchanged at `A`, and final at a larger
finite set `A'`, so that the request `r` is realized exactly in every scaling of `Φ` whose units
agree with `γ'` at `A'`. -/
private theorem IsWeaklyRado.exists_step (hΦ : Φ.IsWeaklyRado) (r : Request Φ S) (A : Finset V)
    (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) :
    ∃ (A' : Finset V) (γ' : (v : V) → (ZMod (ℓ ^ level v))ˣ), A ⊆ A' ∧ (∀ v ∈ A, γ' v = γ v) ∧
      ∀ δ : (v : V) → (ZMod (ℓ ^ level v))ˣ, (∀ v ∈ A', δ v = γ' v) →
        ∃ v, (r.ofLabelTwoEq (Φ.scale_labelTwo δ)).IsRealizedBy v 1 := by
  classical
  -- Realize, outside `A ∪ S`, the request with its incoming labels corrected by `γ⁻¹`.
  obtain ⟨v, ⟨β, hv⟩, hvA⟩ :=
    (hΦ.infinite_setOf_isRealizedBy (r.scaleInc γ⁻¹)).exists_notMem_finset (A ∪ S)
  have hvn : level v = r.n := hv.level_eq
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (pow_dvd_pow ℓ hvn.ge) β
  have hne {w : V} (hw : w ∈ A ∪ S) : w ≠ v := fun h ↦ hvA (h ▸ hw)
  refine ⟨insert v (A ∪ S), Function.update γ v u⁻¹,
    Finset.subset_union_left.trans (Finset.subset_insert _ _),
    fun w hw ↦ Function.update_of_ne (hne (Finset.mem_union_left _ hw)) _ _, fun δ hδ ↦ ⟨v, ?_⟩⟩
  have hδv : δ v = u⁻¹ := by simpa using hδ v (Finset.mem_insert_self _ _)
  have hδS : r.scaleInc δ⁻¹ = r.scaleInc γ⁻¹ := r.scaleInc_congr fun s hs ↦ by
    have hsA := Finset.mem_union_right A hs
    rw [Pi.inv_apply, Pi.inv_apply, hδ s (Finset.mem_insert_of_mem hsA),
      Function.update_of_ne (hne hsA)]
  refine (r.isRealizedBy_ofLabelTwoEq_scale_iff δ hvn 1).2
    ((Request.isRealizedBy_congr hδS (heq_of_eq ?_)).2 hv)
  rw [hδv, inv_inv, mul_one, hu]

/-- **A weakly Rado graph on a countable vertex set is Rado up to scaling** (Koymans–Pagano,
Propositions 2.5 and 3.7). -/
theorem IsWeaklyRado.isRadoUpToScaling [Countable V] (hΦ : Φ.IsWeaklyRado) :
    Φ.IsRadoUpToScaling := by
  classical
  obtain ⟨r₀, -⟩ := Request.exists_n_eq Φ le_rfl
  have : Nonempty (Σ S : Finset V, Request Φ S) := ⟨⟨∅, r₀⟩⟩
  obtain ⟨c, hc⟩ := exists_surjective_nat (Σ S : Finset V, Request Φ S)
  choose A' γ' hA hγ hr using fun (k : ℕ) (x : Finset V × ((v : V) → (ZMod (ℓ ^ level v))ˣ)) ↦
    hΦ.exists_step (c k).2 x.1 x.2
  -- The sequence of stages: a finite set of final vertices, together with units at all vertices.
  let x (k : ℕ) : Finset V × ((v : V) → (ZMod (ℓ ^ level v))ˣ) :=
    k.rec (∅, 1) fun k x ↦ (A' k x, γ' k x)
  have hmono : Monotone fun k ↦ (x k).1 := monotone_nat_of_le_succ fun k ↦ hA k (x k)
  have hstable {k m : ℕ} (hkm : k ≤ m) : ∀ v ∈ (x k).1, (x m).2 v = (x k).2 v := by
    induction m, hkm using Nat.le_induction with
    | base => exact fun _ _ ↦ rfl
    | succ m hkm ih => exact fun v hv ↦ (hγ m (x m) v (hmono hkm hv)).trans (ih v hv)
  -- The limit takes at each vertex the unit at which the sequence becomes stationary.
  let γ (v : V) : (ZMod (ℓ ^ level v))ˣ :=
    if h : ∃ k, v ∈ (x k).1 then (x (Nat.find h)).2 v else 1
  have hγx (k : ℕ) (v : V) (hv : v ∈ (x k).1) : γ v = (x k).2 v := by
    have h : ∃ k, v ∈ (x k).1 := ⟨k, hv⟩
    simp only [γ, h, dite_true]
    exact (hstable (Nat.find_min' h hv) v (Nat.find_spec h)).symm
  refine (isRadoUpToScaling_def Φ).2 ⟨γ, (isRado_def _).2
    ⟨fun h2 ↦ (((isWeaklyRado_def Φ).1 hΦ).1 h2).scale h2 γ, fun S r ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hc ⟨S, r.ofLabelTwoEq (Φ.scale_labelTwo γ).symm⟩
  have := hr k (x k) γ (hγx (k + 1))
  rwa [hk, Request.ofLabelTwoEq_ofLabelTwoEq, Request.ofLabelTwoEq_rfl] at this

/-- **Rado up to scaling is the same as weakly Rado** on a countable vertex set (Koymans–Pagano,
Propositions 2.5 and 3.7). -/
theorem isRadoUpToScaling_iff_isWeaklyRado [Countable V] (Φ : DecoratedGraph ℓ L V level) :
    Φ.IsRadoUpToScaling ↔ Φ.IsWeaklyRado :=
  ⟨IsRadoUpToScaling.isWeaklyRado, IsWeaklyRado.isRadoUpToScaling⟩

end DecoratedGraph

end TauCeti
