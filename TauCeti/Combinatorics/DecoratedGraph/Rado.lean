/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecoratedGraph.Basic
import Mathlib.Data.ZMod.Units
import TauCeti.Data.ZMod.Cast
import TauCeti.Data.ZMod.Two

/-!
# Rado decorated graphs

A decorated graph `Φ` is *Rado* if every finite configuration of decorations around a new vertex
is realized by some vertex of `Φ`. Such a configuration is an *extension request* over a finite
set `S` of finite vertices: a level `n ≥ 1`, a unit `α` of `ℤ/ℓ^n`, the labels into the new
vertex from `v_ℓ(1)`, `v_ℓ(2)` and from each `s ∈ S`, and the labels out of it into each `s ∈ S`,
subject to the conditions that keep `Φ` a decorated (reciprocity) graph after adding the vertex.
A graph is
*weakly Rado* if every request is realized after scaling the outgoing labels of the new vertex by
a unit, and *Rado up to scaling* if some scaling of it is Rado. At `ℓ = 2` each of the three
conditions includes the reciprocity law.

These are the decorated analogues of the extension property of the random graph. For countable
vertex sets, weakly Rado graphs are exactly the graphs that are Rado up to scaling; this file
proves that graphs Rado up to scaling are weakly Rado, and
`TauCeti.Combinatorics.DecoratedGraph.WeaklyRado` proves the converse. The extension classes of
the two-step nilpotent pro-`ℓ` groups of Koymans and Pagano give decorated graphs; being weakly
Rado is an additional condition on the decorated graph associated with such a group.

## Main definitions

* `TauCeti.DecoratedGraph.Request Φ S`: extension requests over a finite set `S` of vertices.
* `TauCeti.DecoratedGraph.Request.IsRealizedBy r v γ`: the vertex `v` realizes the request `r`
  up to the unit `γ`: its actual outgoing labels are `γ` times the requested ones.
* `TauCeti.DecoratedGraph.Request.scaleInc`: rescaling the incoming labels of a request.
* `TauCeti.DecoratedGraph.Request.ofLabelTwoEq`: a request for one graph as a request for another
  with the same labels out of `v_ℓ(2)`.
* `TauCeti.DecoratedGraph.Request.restrict`: the restriction of an extension request to a smaller
  finite set of vertices.
* `TauCeti.DecoratedGraph.IsRado`, `TauCeti.DecoratedGraph.IsWeaklyRado`,
  `TauCeti.DecoratedGraph.IsRadoUpToScaling`: the three Rado conditions.

## Main results

* `TauCeti.DecoratedGraph.Request.exists_restrict_eq`: every request extends to a larger finite set.
  There are only countably many requests over a given finite set (a `Countable` instance).
* `TauCeti.DecoratedGraph.IsRado.isWeaklyRado`, `TauCeti.DecoratedGraph.IsRado.isRadoUpToScaling`:
  a Rado graph is weakly Rado and Rado up to scaling.
* `TauCeti.DecoratedGraph.Request.isRealizedBy_scale_iff`: a vertex realizes a request with
  rescaled incoming labels in a scaled graph exactly when it realizes the original request, up to
  a correspondingly rescaled unit, in the original graph.
* `TauCeti.DecoratedGraph.Request.isRealizedBy_ofLabelTwoEq_scale_iff`: the same comparison solved
  for an arbitrary request in the scaled graph.
* `TauCeti.DecoratedGraph.IsRadoUpToScaling.isWeaklyRado`: a graph that is Rado up to scaling is
  weakly Rado.
* `TauCeti.DecoratedGraph.not_isWeaklyRado_of_label_eq_zero`: a graph with a finite vertex into
  which every other finite vertex of level `1` has label `0` is not weakly Rado.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Definitions 2.2–2.4 and 3.3–3.5. Definition 3.3 is read with the requested
  label `λ(v₂(2), v)` in its reciprocity condition, and with vanishing labels into `v₂(1)`, `v₂(2)`
  at every level.
-/

public section

namespace TauCeti

namespace DecoratedGraph

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : LogNormalization ℓ} {V : Type*} {level : V → ℕ}

/-- An **extension request** over a finite set `S` of finite vertices of `Φ` (Koymans–Pagano,
Definitions 2.2 and 3.3, with `S ∪ {v_ℓ(1), v_ℓ(2)}` in place of the paper's finite set): the
decorations of a new vertex `v`, namely its level `n ≥ 1`, its unit `g(v)`, the labels into it from
`v_ℓ(1)`, `v_ℓ(2)` and from each `s ∈ S`, and the labels out of it into each `s ∈ S`, subject to the
conditions that make them the decorations of a vertex of a decorated graph, and at `ℓ = 2` of a
reciprocity graph. The labels out of the new vertex into `v_ℓ(1)`, `v_ℓ(2)` vanish and are not part
of the request. -/
structure Request (Φ : DecoratedGraph ℓ L V level) (S : Finset V) where
  /-- The level `f(v)` of the new vertex. -/
  n : ℕ
  one_le : 1 ≤ n
  /-- The unit `g(v)` of the new vertex. -/
  gen : (ZMod (ℓ ^ n))ˣ
  /-- The label `λ(v_ℓ(1), v)`. -/
  fromOne : ZMod (ℓ ^ n)
  /-- The label `λ(v_ℓ(2), v)`. -/
  fromTwo : ZMod (ℓ ^ n)
  /-- The label `λ(v, s)` out of the new vertex, for `s ∈ S`. -/
  out : (s : S) → ZMod (ℓ ^ min n (level s))
  /-- The label `λ(s, v)` into the new vertex, for `s ∈ S`. -/
  inc : (s : S) → ZMod (ℓ ^ min (level s) n)
  /-- The label from `v_ℓ(1)` is the prescribed one, except at level `1` when `ℓ = 2`. -/
  fromOne_eq (h : padicUnitsDepth ℓ ≤ n) : fromOne = logLabel L h gen
  /-- At `ℓ = 2`, the label from `v₂(2)` is odd exactly at level `1`. -/
  cast_fromTwo_eq_one_iff : ℓ = 2 → ((fromTwo.cast : ZMod 2) = 1 ↔ n = 1)
  /-- At `ℓ = 2`, the reciprocity law `λ(v, s) ≡ λ(s, v) + λ(v₂(2), s) λ(v₂(2), v)` modulo `2`. -/
  reciprocity : ℓ = 2 → ∀ s : S,
    ((out s).cast : ZMod 2) = (inc s).cast + ((Φ.labelTwo s).cast : ZMod 2) * fromTwo.cast

/-- The vertex `v` **realizes** the request `r` up to the unit `γ`: it lies outside `S`, has the
requested level, unit and labels from `v_ℓ(1)`, `v_ℓ(2)` and from `S`, and its labels into `S` are
`γ` times the requested ones. -/
structure Request.IsRealizedBy {Φ : DecoratedGraph ℓ L V level} {S : Finset V} (r : Request Φ S)
    (v : V) (γ : (ZMod (ℓ ^ r.n))ˣ) : Prop where
  /-- The realizing vertex is new. -/
  notMem : v ∉ S
  /-- It has the requested level. -/
  level_eq : level v = r.n
  /-- It has the requested unit. -/
  cast_gen_eq : ((Φ.gen v : ZMod (ℓ ^ level v)).cast : ZMod (ℓ ^ r.n)) = r.gen
  /-- It has the requested label from `v_ℓ(1)`. -/
  cast_labelOne_eq : ((Φ.labelOne v).cast : ZMod (ℓ ^ r.n)) = r.fromOne
  /-- It has the requested label from `v_ℓ(2)`. -/
  cast_labelTwo_eq : ((Φ.labelTwo v).cast : ZMod (ℓ ^ r.n)) = r.fromTwo
  /-- Its labels into `S` are `γ` times the requested ones. -/
  cast_label_out_eq : ∀ s : S, ((Φ.label v s).cast : ZMod (ℓ ^ min r.n (level s))) =
    ((γ : ZMod (ℓ ^ r.n)).cast : ZMod (ℓ ^ min r.n (level s))) * r.out s
  /-- Its labels from `S` are the requested ones. -/
  cast_label_inc_eq : ∀ s : S, ((Φ.label s v).cast : ZMod (ℓ ^ min (level s) r.n)) = r.inc s

/-- A decorated graph is **Rado** (Koymans–Pagano, Definitions 2.2 and 3.3) if every extension
request is realized exactly. At `ℓ = 2` a Rado graph satisfies the reciprocity law. -/
def IsRado (Φ : DecoratedGraph ℓ L V level) : Prop :=
  (ℓ = 2 → Φ.IsReciprocity) ∧ ∀ (S : Finset V) (r : Request Φ S), ∃ v, r.IsRealizedBy v 1

/-- A decorated graph is **weakly Rado** (Koymans–Pagano, Definitions 2.4 and 3.5) if every
extension request is realized up to a unit scaling the labels out of the new vertex; the labels
into it are realized exactly. At `ℓ = 2` a weakly Rado graph satisfies the reciprocity law. -/
def IsWeaklyRado (Φ : DecoratedGraph ℓ L V level) : Prop :=
  (ℓ = 2 → Φ.IsReciprocity) ∧ ∀ (S : Finset V) (r : Request Φ S), ∃ v γ, r.IsRealizedBy v γ

/-- A decorated graph is **Rado up to scaling** (Koymans–Pagano, Definitions 2.3 and 3.4) if some
scaling of it is Rado. -/
def IsRadoUpToScaling (Φ : DecoratedGraph ℓ L V level) : Prop :=
  ∃ γ : (v : V) → (ZMod (ℓ ^ level v))ˣ, (Φ.scale γ).IsRado

/-- The defining property of `TauCeti.DecoratedGraph.IsRado`. -/
theorem isRado_def (Φ : DecoratedGraph ℓ L V level) :
    Φ.IsRado ↔ (ℓ = 2 → Φ.IsReciprocity) ∧
      ∀ (S : Finset V) (r : Request Φ S), ∃ v, r.IsRealizedBy v 1 :=
  Iff.rfl

/-- The defining property of `TauCeti.DecoratedGraph.IsWeaklyRado`. -/
theorem isWeaklyRado_def (Φ : DecoratedGraph ℓ L V level) :
    Φ.IsWeaklyRado ↔ (ℓ = 2 → Φ.IsReciprocity) ∧
      ∀ (S : Finset V) (r : Request Φ S), ∃ v γ, r.IsRealizedBy v γ :=
  Iff.rfl

/-- The defining property of `TauCeti.DecoratedGraph.IsRadoUpToScaling`. -/
theorem isRadoUpToScaling_def (Φ : DecoratedGraph ℓ L V level) :
    Φ.IsRadoUpToScaling ↔ ∃ γ : (v : V) → (ZMod (ℓ ^ level v))ˣ, (Φ.scale γ).IsRado :=
  Iff.rfl

/-- A Rado graph is weakly Rado. -/
theorem IsRado.isWeaklyRado {Φ : DecoratedGraph ℓ L V level} (h : Φ.IsRado) : Φ.IsWeaklyRado :=
  ⟨h.1, fun S r ↦ (h.2 S r).imp fun _ hv ↦ ⟨1, hv⟩⟩

/-- A Rado graph is Rado up to scaling, by the trivial scaling. -/
theorem IsRado.isRadoUpToScaling {Φ : DecoratedGraph ℓ L V level} (h : Φ.IsRado) :
    Φ.IsRadoUpToScaling :=
  ⟨1, by rwa [scale_one]⟩

/-- **Rescaling the incoming labels** of a request `r` by `γ`: the label into the new vertex from
`s ∈ S` is multiplied by `γ_s`; everything else is unchanged. At `ℓ = 2` this keeps the
reciprocity law, since a unit does not change the parity of a label. -/
@[expose, simps]
def Request.scaleInc {Φ : DecoratedGraph ℓ L V level} {S : Finset V} (r : Request Φ S)
    (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) : Request Φ S where
  n := r.n
  one_le := r.one_le
  gen := r.gen
  fromOne := r.fromOne
  fromTwo := r.fromTwo
  out := r.out
  inc s := ((γ s : ZMod (ℓ ^ level s)).cast : ZMod (ℓ ^ min (level s) r.n)) * r.inc s
  fromOne_eq := r.fromOne_eq
  cast_fromTwo_eq_one_iff := r.cast_fromTwo_eq_one_iff
  reciprocity h2 s := by
    have h : 2 ∣ ℓ ^ min (level s) r.n := by
      subst h2
      have := lt_min (Φ.level_pos s) r.one_le
      exact dvd_pow_self 2 (by omega)
    rw [ZMod.cast_mul_eq_cast_right_of_two_dvd_of_isUnit h
      (ZMod.isUnit_cast_of_dvd (pow_dvd_pow ℓ (min_le_left _ _)) _)]
    exact r.reciprocity h2 s

/-- Rescaling the incoming labels of a request over `S` only involves the units at `S`. -/
theorem Request.scaleInc_congr {Φ : DecoratedGraph ℓ L V level} {S : Finset V}
    (r : Request Φ S) {γ δ : (v : V) → (ZMod (ℓ ^ level v))ˣ}
    (h : ∀ s ∈ S, γ s = δ s) : r.scaleInc γ = r.scaleInc δ := by
  simp only [scaleInc, Request.mk.injEq, heq_eq_eq, true_and]
  funext s
  rw [h s s.property]

/-- Rescaling the incoming labels of a request `r` by the trivial units leaves `r` unchanged. -/
@[simp]
theorem Request.scaleInc_one {Φ : DecoratedGraph ℓ L V level} {S : Finset V}
    (r : Request Φ S) : r.scaleInc 1 = r := by
  cases r
  simp [scaleInc, ZMod.cast_one (pow_dvd_pow ℓ (min_le_left _ _))]

/-- Rescaling the incoming labels of a request `r` by `δ` and then by `γ` is rescaling them by
`γ * δ`. -/
@[simp]
theorem Request.scaleInc_scaleInc {Φ : DecoratedGraph ℓ L V level} {S : Finset V}
    (r : Request Φ S) (γ δ : (v : V) → (ZMod (ℓ ^ level v))ˣ) :
    (r.scaleInc δ).scaleInc γ = r.scaleInc (γ * δ) := by
  dsimp only [scaleInc]
  simp only [Request.mk.injEq, heq_eq_eq, true_and]
  funext s
  rw [Pi.mul_apply, Units.val_mul, ZMod.cast_mul (pow_dvd_pow ℓ (min_le_left _ _)), mul_assoc]

/-- A request `r` for `Φ` as a request for a graph `Ψ` on the same vertices and levels with the
same labels out of `v_ℓ(2)`, the only labels of the graph that a request refers to. For instance
`Ψ` may be a scaling of `Φ`. -/
@[expose, simps]
def Request.ofLabelTwoEq {Φ Ψ : DecoratedGraph ℓ L V level} {S : Finset V} (r : Request Φ S)
    (h : Ψ.labelTwo = Φ.labelTwo) : Request Ψ S where
  n := r.n
  one_le := r.one_le
  gen := r.gen
  fromOne := r.fromOne
  fromTwo := r.fromTwo
  out := r.out
  inc := r.inc
  fromOne_eq := r.fromOne_eq
  cast_fromTwo_eq_one_iff := r.cast_fromTwo_eq_one_iff
  reciprocity h2 s := by
    rw [h]
    exact r.reciprocity h2 s

/-- Transporting a request `r` along `rfl` leaves `r` unchanged. -/
@[simp]
theorem Request.ofLabelTwoEq_rfl {Φ : DecoratedGraph ℓ L V level} {S : Finset V}
    (r : Request Φ S) : r.ofLabelTwoEq rfl = r :=
  rfl

/-- Transporting a request from `Φ` to `Ψ` and then to `Θ` is transporting it from `Φ` to `Θ`. With
`TauCeti.DecoratedGraph.Request.ofLabelTwoEq_rfl`, transporting to `Ψ` and back to `Φ` returns the
request. -/
@[simp]
theorem Request.ofLabelTwoEq_ofLabelTwoEq {Φ Ψ Θ : DecoratedGraph ℓ L V level} {S : Finset V}
    (r : Request Φ S) (h : Ψ.labelTwo = Φ.labelTwo) (h' : Θ.labelTwo = Ψ.labelTwo) :
    (r.ofLabelTwoEq h).ofLabelTwoEq h' = r.ofLabelTwoEq (h'.trans h) :=
  rfl

/-- Rescaling the incoming labels of a request `r` by `γ` commutes with transporting `r` to a graph
`Ψ` with the same labels out of `v_ℓ(2)`. -/
@[simp]
theorem Request.scaleInc_ofLabelTwoEq {Φ Ψ : DecoratedGraph ℓ L V level} {S : Finset V}
    (r : Request Φ S) (h : Ψ.labelTwo = Φ.labelTwo)
    (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) :
    (r.ofLabelTwoEq h).scaleInc γ = (r.scaleInc γ).ofLabelTwoEq h :=
  rfl

namespace Request

variable {Φ : DecoratedGraph ℓ L V level} {S T : Finset V}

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

/-- Restricting a request `r` along `Finset.Subset.rfl` leaves `r` unchanged. -/
@[simp]
theorem restrict_rfl (r : Request Φ S) : r.restrict Finset.Subset.rfl = r :=
  rfl

/-- Restricting a request `r` from `U` to `T` and then to `S` is restricting it from `U` to `S`. -/
@[simp]
theorem restrict_restrict {U : Finset V} (r : Request Φ U) (hTU : T ⊆ U) (hST : S ⊆ T) :
    (r.restrict hTU).restrict hST = r.restrict (hST.trans hTU) :=
  rfl

/-- Restricting a request `r` to a subset `S` commutes with rescaling its incoming labels by `γ`. -/
@[simp]
theorem restrict_scaleInc (r : Request Φ T) (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) (h : S ⊆ T) :
    (r.scaleInc γ).restrict h = (r.restrict h).scaleInc γ :=
  rfl

/-- Restricting a request `r` to a subset `S` commutes with transporting it to a graph `Ψ` with the
same labels out of `v_ℓ(2)`. -/
@[simp]
theorem restrict_ofLabelTwoEq {Ψ : DecoratedGraph ℓ L V level} (r : Request Φ T)
    (e : Ψ.labelTwo = Φ.labelTwo) (h : S ⊆ T) :
    (r.ofLabelTwoEq e).restrict h = (r.restrict h).ofLabelTwoEq e :=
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

end Request

/-! ### Realizing a request in a scaled graph -/

/-- **Realizing a request in a scaled graph.** A vertex `v` of the requested level realizes, in
`Φ.scale γ` and up to `γ'`, the request `r` with its incoming labels rescaled by `γ` exactly when it
realizes `r` in `Φ` up to `γ_v⁻¹ γ'`. -/
theorem Request.isRealizedBy_scale_iff {Φ : DecoratedGraph ℓ L V level} {S : Finset V}
    (r : Request Φ S) (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) {v : V} (hl : level v = r.n)
    (γ' : (ZMod (ℓ ^ r.n))ˣ) :
    ((r.scaleInc γ).ofLabelTwoEq (Φ.scale_labelTwo γ)).IsRealizedBy v γ' ↔
      r.IsRealizedBy v (ZMod.unitsMap (pow_dvd_pow ℓ hl.ge) (γ v)⁻¹ * γ') := by
  have hn : ℓ ^ r.n ∣ ℓ ^ level v := pow_dvd_pow ℓ hl.ge
  -- The labels out of `v`: cancel the reduction of `γ_v` against that of its inverse.
  have hout (s : S) : (((Φ.scale γ).label v s).cast : ZMod (ℓ ^ min r.n (level s))) =
        ((γ' : ZMod (ℓ ^ r.n)).cast : ZMod (ℓ ^ min r.n (level s))) * r.out s ↔
      ((Φ.label v s).cast : ZMod (ℓ ^ min r.n (level s))) =
        (((ZMod.unitsMap hn (γ v)⁻¹ * γ' : (ZMod (ℓ ^ r.n))ˣ) : ZMod (ℓ ^ r.n)).cast :
          ZMod (ℓ ^ min r.n (level s))) * r.out s := by
    have hmin : ℓ ^ min r.n (level s) ∣ ℓ ^ min (level v) (level s) := by rw [hl]
    have hn' : ℓ ^ min r.n (level s) ∣ ℓ ^ r.n := pow_dvd_pow ℓ (min_le_left _ _)
    -- Write the reductions modulo `ℓ ^ min n (level s)` of `γ_v` and of the unit `γ_v⁻¹ γ'` of
    -- `ℤ/ℓ^n` in terms of `unitsMap`, so that `γ_v` cancels against its inverse.
    have hγv : (((γ v : ZMod (ℓ ^ level v)).cast : ZMod (ℓ ^ min (level v) (level s))).cast :
        ZMod (ℓ ^ min r.n (level s))) = ZMod.unitsMap hn' (ZMod.unitsMap hn (γ v)) := by
      rw [ZMod.unitsMap_val, ZMod.unitsMap_val,
        ZMod.cast_cast_of_dvd hmin (pow_dvd_pow ℓ (min_le_left _ _)), ZMod.cast_cast_of_dvd hn' hn]
    have hγ : (((ZMod.unitsMap hn (γ v)⁻¹ * γ' : (ZMod (ℓ ^ r.n))ˣ) : ZMod (ℓ ^ r.n)).cast :
        ZMod (ℓ ^ min r.n (level s))) =
          ((ZMod.unitsMap hn' (ZMod.unitsMap hn (γ v)))⁻¹ * ZMod.unitsMap hn' γ' :
            (ZMod (ℓ ^ min r.n (level s)))ˣ) := by
      rw [← ZMod.unitsMap_val hn', map_mul, map_inv, map_inv]
    rw [scale_label, ZMod.cast_mul hmin, hγv, hγ, ← ZMod.unitsMap_val hn' γ', Units.val_mul,
      mul_assoc, Units.eq_inv_mul_iff_mul_eq]
  -- The labels into `v`: cancel the unit `γ_s` on both sides.
  have hinc (s : S) : (((Φ.scale γ).label s v).cast : ZMod (ℓ ^ min (level s) r.n)) =
        ((γ s : ZMod (ℓ ^ level s)).cast : ZMod (ℓ ^ min (level s) r.n)) * r.inc s ↔
      ((Φ.label s v).cast : ZMod (ℓ ^ min (level s) r.n)) = r.inc s := by
    have hmin : ℓ ^ min (level s) r.n ∣ ℓ ^ min (level s) (level v) := by rw [hl]
    rw [scale_label, ZMod.cast_mul hmin,
      ZMod.cast_cast_of_dvd hmin (pow_dvd_pow ℓ (min_le_left _ _))]
    exact (ZMod.isUnit_cast_of_dvd (pow_dvd_pow ℓ (min_le_left _ _)) (γ s)).mul_right_inj
  constructor
  · intro h
    exact ⟨h.notMem, hl, scale_gen Φ γ ▸ h.cast_gen_eq,
      scale_labelOne Φ γ ▸ h.cast_labelOne_eq, scale_labelTwo Φ γ ▸ h.cast_labelTwo_eq,
      fun s ↦ (hout s).1 (h.cast_label_out_eq s), fun s ↦ (hinc s).1 (h.cast_label_inc_eq s)⟩
  · intro h
    exact ⟨h.notMem, hl, scale_gen Φ γ ▸ h.cast_gen_eq,
      scale_labelOne Φ γ ▸ h.cast_labelOne_eq, scale_labelTwo Φ γ ▸ h.cast_labelTwo_eq,
      fun s ↦ (hout s).2 (h.cast_label_out_eq s), fun s ↦ (hinc s).2 (h.cast_label_inc_eq s)⟩

/-- Equal requests `r` and `r'` have the same realizers. The units `γ` and `γ'` are compared by
`HEq` because their types depend on the requests. -/
theorem Request.isRealizedBy_congr {Φ : DecoratedGraph ℓ L V level} {S : Finset V}
    {r r' : Request Φ S} (h : r = r') {v : V}
    {γ : (ZMod (ℓ ^ r.n))ˣ} {γ' : (ZMod (ℓ ^ r'.n))ˣ} (hγ : γ ≍ γ') :
    r.IsRealizedBy v γ ↔ r'.IsRealizedBy v γ' := by
  subst h
  rw [eq_of_heq hγ]

/-- A vertex `v` of the requested level realizes the request `r` in `Φ.scale γ`, up to `γ'`, exactly
when it realizes in `Φ`, up to `γ_v⁻¹ γ'`, the request `r` with its incoming labels rescaled by
`γ⁻¹`. This is
`TauCeti.DecoratedGraph.Request.isRealizedBy_scale_iff` solved for the request in `Φ.scale γ`. -/
theorem Request.isRealizedBy_ofLabelTwoEq_scale_iff {Φ : DecoratedGraph ℓ L V level}
    {S : Finset V} (r : Request Φ S)
    (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) {v : V} (hl : level v = r.n)
    (γ' : (ZMod (ℓ ^ r.n))ˣ) :
    (r.ofLabelTwoEq (Φ.scale_labelTwo γ)).IsRealizedBy v γ' ↔
      (r.scaleInc γ⁻¹).IsRealizedBy v
        (ZMod.unitsMap (pow_dvd_pow ℓ hl.ge) (γ v)⁻¹ * γ') := by
  have h : r = (r.scaleInc γ⁻¹).scaleInc γ := by simp
  exact (isRealizedBy_congr (congrArg (·.ofLabelTwoEq (Φ.scale_labelTwo γ)) h) HEq.rfl).trans
    ((r.scaleInc γ⁻¹).isRealizedBy_scale_iff γ hl γ')

/-- **A graph that is Rado up to scaling is weakly Rado** (one half of Koymans–Pagano,
Propositions 2.5 and 3.7). If `Φ.scale γ` realizes a request with its incoming labels multiplied
by `γ`, the same vertex realizes the original request in `Φ` up to `γ_v⁻¹`. -/
theorem IsRadoUpToScaling.isWeaklyRado {Φ : DecoratedGraph ℓ L V level}
    (h : Φ.IsRadoUpToScaling) : Φ.IsWeaklyRado := by
  obtain ⟨γ, hR⟩ := h
  refine ⟨fun h2 ↦ (isReciprocity_scale_iff h2 γ).1 (hR.1 h2), fun S r ↦ ?_⟩
  obtain ⟨v, hv⟩ := hR.2 S ((r.scaleInc γ).ofLabelTwoEq (Φ.scale_labelTwo γ))
  exact ⟨v, _, (r.isRealizedBy_scale_iff γ hv.level_eq 1).1 hv⟩

/-- A graph with a finite vertex `s` into which every other finite vertex of level `1` has label
`0` is not weakly Rado: the request for a vertex of level `1` with label `1` into `s` cannot be met
even up to a unit. In particular a graph all of whose labels between distinct finite vertices
vanish is not weakly Rado, since a weakly Rado graph has a vertex `s` realizing a request over
`∅`. -/
theorem not_isWeaklyRado_of_label_eq_zero (Φ : DecoratedGraph ℓ L V level) (s : V)
    (h : ∀ v, v ≠ s → level v = 1 → Φ.label v s = 0) : ¬ Φ.IsWeaklyRado := by
  intro hΦ
  have h2dvd : ℓ = 2 → ∀ m, 1 ≤ m → 2 ∣ ℓ ^ m := fun h2 m hm ↦ by
    subst h2
    exact dvd_pow_self 2 (by omega)
  -- The request over `S` for a vertex of level `1` with all labels into `S` equal to `1`.
  let r (S : Finset V) : Request Φ S :=
    { n := 1
      one_le := le_rfl
      gen := 1
      fromOne := if h : padicUnitsDepth ℓ ≤ 1 then logLabel L h 1 else 0
      fromTwo := 1
      out := fun _ ↦ 1
      inc := fun t ↦ 1 - ((Φ.labelTwo t).cast : ZMod (ℓ ^ min (level t) 1))
      fromOne_eq := fun h ↦ dite_eq_left h
      cast_fromTwo_eq_one_iff := fun h2 ↦ by simp [ZMod.cast_one (h2dvd h2 1 le_rfl)]
      reciprocity := fun h2 t ↦ by
        have hmin : 1 ≤ min (level t) 1 := lt_min (Φ.level_pos t) Nat.one_pos
        have ht := h2dvd h2 _ hmin
        rw [ZMod.cast_one (h2dvd h2 _ (by rwa [min_comm])), ZMod.cast_sub ht, ZMod.cast_one ht,
          ZMod.cast_cast_of_dvd ht (pow_dvd_pow ℓ (min_le_left _ _)),
          ZMod.cast_one (h2dvd h2 1 le_rfl)]
        ring }
  obtain ⟨v, γ, hv⟩ := hΦ.2 {s} (r {s})
  have hvs : v ≠ s := fun hvs ↦ hv.notMem (hvs ▸ Finset.mem_singleton_self v)
  have hout := hv.cast_label_out_eq ⟨s, Finset.mem_singleton_self s⟩
  simp only [h v hvs hv.level_eq, ZMod.cast_zero, mul_one, r] at hout
  have hmin : min 1 (level s) ≠ 0 := by
    have := Φ.level_pos s
    omega
  have : Fact (1 < ℓ ^ min 1 (level s)) := ⟨Nat.one_lt_pow hmin hℓ.out.one_lt⟩
  exact (ZMod.isUnit_cast_of_dvd (pow_dvd_pow ℓ (min_le_left _ _)) γ).ne_zero hout.symm

end DecoratedGraph

end TauCeti
