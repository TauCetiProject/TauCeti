/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecoratedGraph.Rado
import Mathlib.Data.ZMod.Units
import TauCeti.Data.ZMod.Cast

/-!
# Weakly Rado decorated graphs are Rado up to scaling

On a countable vertex set, a decorated graph is weakly Rado if and only if some scaling of it is
Rado. So the unit that a weakly Rado graph allows in the realization of each extension request can
be removed for all requests at once, by one choice of units at the vertices.

The proof rests on two facts of independent use. An extension request over `S` is the restriction
of an extension request over any larger finite set, so in a weakly Rado graph each request is
realized by infinitely many vertices; in particular each level `n ≥ 1` is taken infinitely often.
And there are only countably many requests over a given finite set.

## Main definitions

* `TauCeti.DecoratedGraph.Request.restrict`: the restriction of an extension request to a smaller
  finite set of vertices.

## Main results

* `TauCeti.DecoratedGraph.Request.exists_restrict_eq`: every request extends to a larger finite set.
* `TauCeti.DecoratedGraph.IsWeaklyRado.infinite_setOf_isRealizedBy`,
  `TauCeti.DecoratedGraph.IsRado.infinite_setOf_isRealizedBy`: requests have infinitely many
  realizers.
* `TauCeti.DecoratedGraph.IsWeaklyRado.infinite_setOf_level_eq`: every level `n ≥ 1` is taken by
  infinitely many vertices.
* `TauCeti.DecoratedGraph.isRadoUpToScaling_iff_isWeaklyRado`: on a countable vertex set, Rado up
  to scaling and weakly Rado are the same condition.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Propositions 2.5 and 3.7. The inductive choice of realizers there scales only
  the labels out of the new vertex. Here the requested labels into it are corrected by the units
  already chosen, since scaling multiplies those labels too.
-/

public section

namespace TauCeti

namespace DecoratedGraph

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : LogNormalization ℓ} {V : Type*} {level : V → ℕ}
  {Φ : DecoratedGraph ℓ L V level} {S T : Finset V}

namespace Request

/-! ### Restriction and extension of requests -/

/-- The **restriction** of an extension request over `T` to a subset `S`: the labels between the
new vertex and `T \ S` are forgotten. -/
@[expose, simps]
def restrict (r : Request Φ T) (h : S ⊆ T) : Request Φ S where
  n := r.n
  one_le := r.one_le
  gen := r.gen
  fromOne := r.fromOne
  fromTwo := r.fromTwo
  out s := r.out ⟨s, h s.property⟩
  inc s := r.inc ⟨s, h s.property⟩
  fromOne_eq := r.fromOne_eq
  cast_fromTwo_eq_one_iff := r.cast_fromTwo_eq_one_iff
  reciprocity h2 s := r.reciprocity h2 ⟨s, h s.property⟩

@[simp]
theorem restrict_rfl (r : Request Φ S) : r.restrict Finset.Subset.rfl = r :=
  rfl

@[simp]
theorem restrict_restrict {U : Finset V} (r : Request Φ U) (hTU : T ⊆ U) (hST : S ⊆ T) :
    (r.restrict hTU).restrict hST = r.restrict (hST.trans hTU) :=
  rfl

/-- A vertex realizing a request realizes its restrictions, up to the same unit. -/
theorem IsRealizedBy.restrict {r : Request Φ T} {v : V} {γ : (ZMod (ℓ ^ r.n))ˣ}
    (hv : r.IsRealizedBy v γ) (h : S ⊆ T) : (r.restrict h).IsRealizedBy v γ where
  notMem hvS := hv.notMem (h hvS)
  level_eq := hv.level_eq
  cast_gen_eq := hv.cast_gen_eq
  cast_labelOne_eq := hv.cast_labelOne_eq
  cast_labelTwo_eq := hv.cast_labelTwo_eq
  cast_label_out_eq s := hv.cast_label_out_eq ⟨s, h s.property⟩
  cast_label_inc_eq s := hv.cast_label_inc_eq ⟨s, h s.property⟩

/-- **Every request extends to a larger finite set.** At `ℓ = 2` the reciprocity law can be met at
each `t ∈ T \ S`, for instance with the label `0` from `t` into the requested vertex. -/
theorem exists_restrict_eq (r : Request Φ S) (h : S ⊆ T) :
    ∃ r' : Request Φ T, r'.restrict h = r := by
  classical
  refine ⟨{ r with
    out := fun t ↦ if ht : (t : V) ∈ S then r.out ⟨t, ht⟩ else
      (Φ.labelTwo t).cast * r.fromTwo.cast
    inc := fun t ↦ if ht : (t : V) ∈ S then r.inc ⟨t, ht⟩ else 0
    reciprocity := fun h2 t ↦ ?_ }, ?_⟩
  · by_cases ht : (t : V) ∈ S
    · simpa only [ht, dite_true] using r.reciprocity h2 ⟨t, ht⟩
    · have h2dvd : 2 ∣ ℓ ^ min r.n (level t) := by
        have := lt_min r.one_le (Φ.level_pos t)
        subst h2
        exact dvd_pow_self 2 (by omega)
      simp only [ht, dite_false, ZMod.cast_zero, zero_add]
      rw [ZMod.cast_mul h2dvd, ZMod.cast_cast_of_dvd h2dvd (pow_dvd_pow ℓ (min_le_right _ _)),
        ZMod.cast_cast_of_dvd h2dvd (pow_dvd_pow ℓ (min_le_left _ _))]
  · cases r
    simp [restrict]

/-- There is a request for a vertex of any level `n ≥ 1` over the empty set. -/
theorem exists_n_eq (Φ : DecoratedGraph ℓ L V level) {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : Request Φ ∅, r.n = n := by
  refine ⟨{ n := n
            one_le := hn
            gen := 1
            fromOne := if h : padicUnitsDepth ℓ ≤ n then logLabel L h 1 else 0
            fromTwo := if n = 1 then 1 else 0
            out := fun s ↦ absurd s.property (Finset.notMem_empty _)
            inc := fun s ↦ absurd s.property (Finset.notMem_empty _)
            fromOne_eq := fun h ↦ dite_eq_left h
            cast_fromTwo_eq_one_iff := fun h2 ↦ ?_
            reciprocity := fun _ s ↦ absurd s.property (Finset.notMem_empty _) }, rfl⟩
  have h2dvd : 2 ∣ ℓ ^ n := by
    subst h2
    exact dvd_pow_self 2 (by omega)
  split_ifs with h <;> simp [h, ZMod.cast_one h2dvd]

/-- There are countably many extension requests over a finite set of vertices. -/
instance : Countable (Request Φ S) := by
  let f (r : Request Φ S) : Σ n : ℕ, (ZMod (ℓ ^ n))ˣ × ZMod (ℓ ^ n) × ZMod (ℓ ^ n) ×
      ((s : S) → ZMod (ℓ ^ min n (level s))) × ((s : S) → ZMod (ℓ ^ min (level s) n)) :=
    ⟨r.n, r.gen, r.fromOne, r.fromTwo, r.out, r.inc⟩
  refine Function.Injective.countable (f := f) fun r r' h ↦ ?_
  cases r
  cases r'
  simp only [f, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp_all

/-! ### Realizing a request in a scaled graph -/

/-- Equal requests have the same realizers. The two units are compared by `HEq` because their
types depend on the requests. -/
private theorem isRealizedBy_congr {r r' : Request Φ S} (h : r = r') {v : V}
    {γ : (ZMod (ℓ ^ r.n))ˣ} {γ' : (ZMod (ℓ ^ r'.n))ˣ} (hγ : γ ≍ γ') :
    r.IsRealizedBy v γ ↔ r'.IsRealizedBy v γ' := by
  subst h
  rw [eq_of_heq hγ]

/-- A vertex `v` of the requested level realizes the request `r` in `Φ.scale γ`, up to `γ'`, exactly
when it realizes in `Φ`, up to `γ_v⁻¹ γ'`, the request `r` with its incoming labels rescaled by
`γ⁻¹`. This is
`TauCeti.DecoratedGraph.Request.isRealizedBy_scale_iff` solved for the request in `Φ.scale γ`. -/
private theorem isRealizedBy_ofLabelTwoEq_scale_iff (r : Request Φ S)
    (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) {v : V} (hl : level v = r.n) (γ' : (ZMod (ℓ ^ r.n))ˣ) :
    (r.ofLabelTwoEq (Φ.scale_labelTwo γ)).IsRealizedBy v γ' ↔
      (r.scaleInc γ⁻¹).IsRealizedBy v
        (ZMod.unitsMap (pow_dvd_pow ℓ hl.ge) (γ v)⁻¹ * γ') := by
  have h : r = (r.scaleInc γ⁻¹).scaleInc γ := by simp
  exact (isRealizedBy_congr (congrArg (·.ofLabelTwoEq (Φ.scale_labelTwo γ)) h) HEq.rfl).trans
    ((r.scaleInc γ⁻¹).isRealizedBy_scale_iff γ hl γ')

end Request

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
