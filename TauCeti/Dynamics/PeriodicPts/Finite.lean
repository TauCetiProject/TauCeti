/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Dynamics.PeriodicPts.Preperiodic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Order.Interval.Set.Nat
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Dynamics.PeriodicPts.Basic

/-!
# Finiteness and periodic points

## Periods of distinct periodic points tend to infinity

Let `f : α → α` be a map each of whose positive iterates `f^[n]` has only finitely many fixed
points. Then `f` has only finitely many points of each positive period, so if `x i` are distinct
points of positive periods `d i`, the periods `d i` tend to infinity along the cofinite filter
(`Function.tendsto_cofinite_atTop_of_finite_ptsOfPeriod`). For instance, the closed orbits of the
suspension flow of a diffeomorphism with this property are finite in number below every period.
Below a cutoff `C` this needs finiteness only for the iterates `f^[n]` with `0 < n ≤ C`: only
finitely many of the periods `d i` are then at most `C`
(`Function.finite_setOf_le_of_finite_ptsOfPeriod`).

## Size of a periodic orbit

For any self-map `f`, the number of distinct points in `Function.periodicOrbit f a` equals the
minimal period of `a` (`Function.ncard_setOf_mem_periodicOrbit`).
For a nonperiodic point the cycle is empty and the minimal period is zero.

## Representatives of periodic orbits

Finitely many periodic points lie on finitely many orbits, and a finite family of points `p i`,
one on each orbit, represents them
(`Function.exists_orbit_representatives`): this is the indexing needed to perturb a map at one
point of each orbit. When every point of `α` is periodic, each point `a` can be paired with an
orbit representative `r a` and a step index `j a < Function.minimalPeriod f (r a)` satisfying
`a = f^[j a] (r a)` and advancing by `1` modulo the minimal period under `f`
(`Function.exists_periodicOrbit_representative_index`), which is used to transport local
conditions step-by-step around each orbit.

## Factorial iterates of a self-map of a finite type

Let `f : α → α` be a self-map of a finite type and let `m ≥ Nat.card α`. Every orbit of `f`
reaches the periodic points of `f` within `m` steps, so the image of `f^[m]` is exactly the set of
periodic points (`Function.range_iterate_of_card_le`), which is also the eventual image
`⋂ k, range f^[k]` (`Function.iInter_range_iterate`). Every periodic point has minimal period at
most `Nat.card α`, so it is fixed by `f^[m !]` (`Function.isPeriodicPt_factorial_of_card_le`).

Consequently the factorial iterates `f^[n !]` are constant from `n = Nat.card α` on
(`Function.iterate_factorial_eq_of_card_le`): `f^[m !]` is the retraction of `α` onto the periodic
points of `f` and in particular is idempotent whenever `Nat.card α ≤ m`
(`Function.isIdempotentElem_iterate_factorial_of_card_le`). On the periodic points, `f` is a
bijection with inverse `f^[m ! - 1]`
(`Function.invOn_iterate_factorial_pred`). No division by `m !` and no algebraic structure is
used. Applied to a linear endomorphism of a finite module, this gives Hida's ordinary projector
`lim U^{n!}`.

The same argument applies to a single point `x` whose forward orbit is finite: if the orbit has at
most `m` points and at most `k` points, then `f^[k] x` is fixed by `f^[m !]`
(`Function.isPeriodicPt_factorial_iterate_of_card_le`). This is the form used for endomorphisms
whose orbits are finite modulo each power of an ideal, although the quotients themselves are not.

## Finite invariant sets

A map `f` that sends a finite set `s` into itself, injectively, permutes `s`, so every point of `s`
is a periodic point of `f` (`Set.MapsTo.mem_periodicPts`).

Whether or not `f` is injective on `s`, the minimal period of a point of `s` is at most the number
of elements of `s` (`Set.MapsTo.minimalPeriod_le_ncard`).

Suppose an injective self-map agrees through an embedding with a second self-map off a finite
set. If the embedded points have finite forward orbits under the second map, all points of the
injective map are periodic (`Function.mem_periodicPts_of_finite_disagreement`).

## References

* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. École Norm. Sup.
  (4) 19 (1986), §1.
* C. Khare, J. Thorne, *Potential automorphy and the Leopoldt conjecture*, Amer. J. Math. 139
  (2017), §2.4, Lemma 2.10.

## Attribution

`Function.exists_periodicOrbit_representative_index` is adapted and generalized from
`New.exists_orbit_representatives` in `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

universe u

open Filter

namespace Function

/-- **Finitely many periodic points of bounded period.** If the iterates `f^[n]`, `0 < n ≤ C`, have
only finitely many fixed points, and `x i` are distinct points of positive periods `d i`, then only
finitely many of the periods `d i` are at most `C`: such an `x i` is a fixed point of `f^[d i]`. -/
theorem finite_setOf_le_of_finite_ptsOfPeriod {α ι : Type*} {f : α → α} {C : ℕ}
    (hfin : ∀ n, 0 < n → n ≤ C → (ptsOfPeriod f n).Finite) {x : ι → α} (hx : Injective x)
    {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt f (d i) (x i)) (hd : ∀ i, 0 < d i) :
    {i | d i ≤ C}.Finite :=
  ((Set.finite_Icc 1 C).biUnion fun n hn ↦ hfin n hn.1 hn.2).preimage hx.injOn
    |>.subset fun i hi ↦ Set.mem_biUnion (x := d i) ⟨hd i, hi⟩ (hxd i)

/-- **Periods of distinct periodic points tend to infinity.** If each positive iterate of `f` has
only finitely many fixed points, and `x i` are distinct points of positive periods `d i`, then
`d i → ∞` along the cofinite filter: below every cutoff there are only finitely many `d i`
(`Function.finite_setOf_le_of_finite_ptsOfPeriod`). -/
theorem tendsto_cofinite_atTop_of_finite_ptsOfPeriod {α ι : Type*} {f : α → α}
    (hfin : ∀ n, 0 < n → (ptsOfPeriod f n).Finite) {x : ι → α} (hx : Injective x) {d : ι → ℕ}
    (hxd : ∀ i, IsPeriodicPt f (d i) (x i)) (hd : ∀ i, 0 < d i) :
    Tendsto d cofinite atTop :=
  tendsto_atTop.2 fun C ↦ eventually_cofinite.2 <|
    (finite_setOf_le_of_finite_ptsOfPeriod (C := C) (fun n hn _ ↦ hfin n hn) hx hxd hd).subset
      fun _ hi ↦ (not_le.1 hi).le

/-- The number of distinct points in the periodic orbit is the minimal period.
Both are zero when `a` is not periodic. -/
@[simp] theorem ncard_setOf_mem_periodicOrbit {α : Type*} (f : α → α) (a : α) :
    {x | x ∈ periodicOrbit f a}.ncard = minimalPeriod f a := by
  classical
  simp only [periodicOrbit_def, Cycle.mem_coe_iff, List.ncard_ofPred_mem,
    (nodup_map_iterate_range_minimalPeriod f a).dedup, List.length_map, List.length_range]

/-- **Representatives of finitely many periodic orbits.** Finitely many periodic points have a
finite family of representatives of their orbits: points `p i` of the set such that every point of
the set is an iterate of some `p i`, and no `p i'` is carried to a different `p i` by an iterate
of `f`. -/
theorem exists_orbit_representatives {α : Type u} {f : α → α} {S : Set α}
    (hS : S.Finite) (hper : S ⊆ periodicPts f) :
    ∃ (ι : Type u) (_ : Finite ι) (p : ι → α), (∀ i, p i ∈ S) ∧
      (∀ x ∈ S, ∃ i j, f^[j] (p i) = x) ∧ ∀ {i i' j}, f^[j] (p i') = p i → i' = i := by
  -- The classes of the relation of lying on a common orbit; it is symmetric by periodicity.
  have hsymm (x y : S) (h : ∃ j, f^[j] x.val = y.val) : ∃ j, f^[j] y.val = x.val := by
    obtain ⟨j, hj⟩ := h
    have hk := minimalPeriod_pos_of_mem_periodicPts (hper x.property)
    refine ⟨(minimalPeriod f x - 1) * j, ?_⟩
    rw [← hj, ← iterate_add_apply, show (minimalPeriod f x - 1) * j + j = minimalPeriod f x * j by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hk)]]
    exact ((isPeriodicPt_minimalPeriod f x).mul_const j).eq
  let s : Setoid S := ⟨fun x y ↦ ∃ j, f^[j] x.val = y.val, ⟨fun _ ↦ ⟨0, rfl⟩,
    fun {x y} h ↦ hsymm x y h, fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ⟨j + i, by rw [iterate_add_apply, hi, hj]⟩⟩⟩
  have : Finite S := hS.to_subtype
  refine ⟨Quotient s, inferInstance, fun i ↦ (Quotient.out i).val,
    fun i ↦ (Quotient.out i).property,
    fun x hx ↦ ⟨Quotient.mk s ⟨x, hx⟩, Quotient.mk_out (s := s) ⟨x, hx⟩⟩, fun {i i' j} h ↦ ?_⟩
  rw [← Quotient.out_eq i', ← Quotient.out_eq i]
  exact Quotient.sound ⟨j, h⟩

/-- For a self-map `f : α → α` whose points are all periodic, every orbit has a representative
`r a` and a position `j a < minimalPeriod f (r a)` with `a = f^[j a] (r a)` that advances
by one modulo the minimal period under `f`. -/
theorem exists_periodicOrbit_representative_index {α : Type*} {f : α → α}
    (hf : ∀ a : α, a ∈ periodicPts f) :
    ∃ (r : α → α) (j : α → ℕ),
      (∀ a : α, r (f a) = r a) ∧
      (∀ a : α, j a < minimalPeriod f (r a)) ∧
      (∀ a : α, a = f^[j a] (r a)) ∧
      ∀ a : α, j (f a) = (j a + 1) % minimalPeriod f (r a) := by
  let r (a : α) : α :=
    have : Nonempty α := ⟨a⟩
    invFun (periodicOrbit f) (periodicOrbit f a)
  have h_orbit (a : α) :
      r (f a) = r a ∧ ∃ j < minimalPeriod f (r a), a = f^[j] (r a) := by
    have : Nonempty α := ⟨a⟩
    have h_eq : periodicOrbit f (r a) = periodicOrbit f a :=
      invFun_eq (f := periodicOrbit f) ⟨a, rfl⟩
    have hr_f : r (f a) = r a := by
      simp [r, periodicOrbit_apply_eq (hf a)]
    have hmem : a ∈ periodicOrbit f (r a) := h_eq.symm ▸ self_mem_periodicOrbit (hf a)
    obtain ⟨n, hn⟩ := (mem_periodicOrbit_iff (hf (r a))).mp hmem
    refine ⟨hr_f, n % minimalPeriod f (r a),
      Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hf (r a))), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, hn]
  choose r_f j j_lt hr using h_orbit
  refine ⟨r, j, r_f, j_lt, hr, fun a ↦ ?_⟩
  rw [← r_f a]
  have h_iter : f^[j (f a)] (r (f a)) =
      f^[(j a + 1) % minimalPeriod f (r (f a))] (r (f a)) := by
    rw [← hr (f a), iterate_mod_minimalPeriod_eq, r_f, iterate_succ_apply', ← hr a]
  exact iterate_injOn_Iio_minimalPeriod (j_lt (f a))
    (Nat.mod_lt _ (Nat.zero_lt_of_lt (j_lt (f a)))) h_iter

section Finite

open Nat

variable {α : Type*} [Finite α] {f : α → α} {m n : ℕ}

/-- If `Nat.card α ≤ m`, then the `m`th iterate of any point under `f` is a periodic point of `f`:
every orbit of a self-map of a finite type enters a cycle within `Nat.card α` steps. -/
theorem iterate_mem_periodicPts_of_card_le (hm : Nat.card α ≤ m) (x : α) :
    f^[m] x ∈ periodicPts f := by
  -- Two of the `m + 1` points `x, f x, …, f^[m] x` coincide.
  have key : ∀ i j : ℕ, i < j → j ≤ m → f^[i] x = f^[j] x → f^[m] x ∈ periodicPts f := by
    intro i j hij hjm h
    have hper : IsPeriodicPt f (j - i) (f^[i] x) := by
      rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hij.le, h]
    have := hper.apply_iterate (m - i)
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
    exact mk_mem_periodicPts (by omega) this
  have hni : ¬ Injective fun k : Fin (m + 1) ↦ f^[k] x := fun hinj ↦ by
    have := Nat.card_le_card_of_injective _ hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  simp only [Injective, not_forall] at hni
  obtain ⟨i, j, h, hne⟩ := hni
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact key i j hlt (by omega) h
  · exact key j i hlt (by omega) h.symm

/-- If `Nat.card α ≤ m`, the image of `f^[m]` is the set of periodic points of `f`. -/
theorem range_iterate_of_card_le (hm : Nat.card α ≤ m) : Set.range f^[m] = periodicPts f := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact iterate_mem_periodicPts_of_card_le hm x
  · obtain ⟨p, hp, hpx⟩ := mem_periodicPts.mp hx
    exact periodicPts_subset_range (mk_mem_periodicPts hp (hpx.iterate m))

/-- For a self-map of a finite type, the eventual image `⋂ k, range f^[k]` is the set of periodic
points. -/
theorem iInter_range_iterate (f : α → α) : ⋂ k, Set.range f^[k] = periodicPts f := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ Set.mem_iInter.mpr fun k ↦ ?_
  · rw [← range_iterate_of_card_le (f := f) le_rfl]
    exact Set.mem_iInter.mp hx _
  · obtain ⟨p, hp, hpx⟩ := mem_periodicPts.mp hx
    exact periodicPts_subset_range (mk_mem_periodicPts hp (hpx.iterate k))

/-- If `Nat.card α ≤ m`, every periodic point of `f` is fixed by `f^[m !]`. -/
theorem isPeriodicPt_factorial_of_card_le (hm : Nat.card α ≤ m) {x : α}
    (hx : x ∈ periodicPts f) : IsPeriodicPt f (m !) x := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at hm
  exact (isPeriodicPt_factorial_card_of_mem_periodicPts hx).trans_dvd
    (Nat.factorial_dvd_factorial hm)

/-- The factorial iterates of a self-map of a finite type are constant from `Nat.card α` on:
`f^[n !] = f^[m !]` whenever `Nat.card α ≤ m ≤ n`. -/
theorem iterate_factorial_eq_of_card_le (hm : Nat.card α ≤ m) (hmn : m ≤ n) :
    f^[n !] = f^[m !] := by
  funext x
  have hx := iterate_mem_periodicPts_of_card_le (f := f) (hm.trans (Nat.self_le_factorial m)) x
  have hsub : IsPeriodicPt f ((n !) - m !) (f^[m !] x) :=
    (isPeriodicPt_factorial_of_card_le (hm.trans hmn) hx).sub
      (isPeriodicPt_factorial_of_card_le hm hx)
  rw [← Nat.sub_add_cancel (Nat.factorial_le hmn), iterate_add_apply, hsub.eq]

/-- For a self-map `f` of a finite type, `f^[m !]` is idempotent under composition whenever
`Nat.card α ≤ m`. -/
theorem isIdempotentElem_iterate_factorial_of_card_le (hm : Nat.card α ≤ m) :
    IsIdempotentElem (M := Function.End α) f^[m !] := by
  refine isIdempotentElem_iff.mpr ((End.mul_def _ _).trans ?_)
  funext x
  have hx : f^[m !] x ∈ periodicPts f :=
    iterate_mem_periodicPts_of_card_le (hm.trans (Nat.self_le_factorial m)) x
  exact (isPeriodicPt_factorial_of_card_le hm hx).eq

/-- If `Nat.card α ≤ m`, then on the periodic points of `f` the inverse of `f` is
`f^[m ! - 1]`. -/
theorem invOn_iterate_factorial_pred (hm : Nat.card α ≤ m) :
    Set.InvOn f^[(m !) - 1] f (periodicPts f) (periodicPts f) := by
  have h := Nat.sub_add_cancel (Nat.factorial_pos m)
  constructor <;> intro x hx
  · rw [← iterate_succ_apply f, Nat.succ_eq_add_one, h]
    exact isPeriodicPt_factorial_of_card_le hm hx
  · rw [← iterate_succ_apply' f, Nat.succ_eq_add_one, h]
    exact isPeriodicPt_factorial_of_card_le hm hx

end Finite

section FiniteOrbit

open Nat

variable {α : Type*} {f : α → α} {x : α} {m k : ℕ}

/-- If the forward orbit of `x` under `f` is finite, with at most `m` and at most `k` points, then
`f^[k] x` is a periodic point of `f` fixed by `f^[m !]`. This is the factorial-iterate statement
for a single orbit, without finiteness of the whole type. -/
theorem isPeriodicPt_factorial_iterate_of_card_le (hfin : (Set.range fun j ↦ f^[j] x).Finite)
    (hm : Nat.card (Set.range fun j ↦ f^[j] x) ≤ m)
    (hk : Nat.card (Set.range fun j ↦ f^[j] x) ≤ k) : IsPeriodicPt f (m !) (f^[k] x) := by
  have hO : Set.MapsTo f (Set.range fun j ↦ f^[j] x) (Set.range fun j ↦ f^[j] x) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨j + 1, iterate_succ_apply' f j x⟩
  have : Finite (Set.range fun j ↦ f^[j] x) := hfin.to_subtype
  -- restrict `f` to the finite orbit and apply the finite-type statements there
  have h := (isPeriodicPt_factorial_of_card_le hm
    (iterate_mem_periodicPts_of_card_le (f := hO.restrict) hk ⟨x, 0, rfl⟩)).eq
  rw [Subtype.ext_iff, hO.coe_iterate_restrict, hO.coe_iterate_restrict] at h
  exact h

end FiniteOrbit

/-- **Minimal periods in a finite invariant set are bounded by its size.** If `f` maps a finite
set `s` into itself, then the minimal period of every point `x ∈ s` is at most the number of
elements of `s`: the points `f^[k] x`, `k < minimalPeriod f x`, are distinct and lie in `s`. -/
theorem _root_.Set.MapsTo.minimalPeriod_le_ncard {α : Type*} {f : α → α} {s : Set α}
    (h : Set.MapsTo f s s) (hs : s.Finite) {x : α} (hx : x ∈ s) :
    minimalPeriod f x ≤ s.ncard := by
  simpa using Set.ncard_le_ncard_of_injOn (f^[·] x) (fun k _ ↦ h.iterate k hx)
    iterate_injOn_Iio_minimalPeriod hs

/-- **Points of a finite set permuted by a map are periodic.** If `f` maps a finite set `s` into
itself and is injective on `s`, it permutes `s`, so every point of `s` is a periodic point of
`f`. -/
theorem _root_.Set.MapsTo.mem_periodicPts {α : Type*} {f : α → α} {s : Set α}
    (h : Set.MapsTo f s s) (hs : s.Finite) (hf : Set.InjOn f s) {x : α} (hx : x ∈ s) :
    x ∈ periodicPts f :=
  have : Finite s := hs.to_subtype
  Semiconj.mapsTo_periodicPts (g := Subtype.val) (fa := h.restrict f s s) h.val_restrict_apply
    ((h.restrict_inj.2 hf).mem_periodicPts ⟨x, hx⟩)

/-- Suppose an injective map agrees via an embedding with a self-map off a finite set.
If the embedded points have finite forward orbits for the original map, every point of the
new map is periodic. Its orbit lies over a finite union of original forward orbits. -/
theorem mem_periodicPts_of_finite_disagreement {α β : Type*} (f : α → α)
    (g : β → β) (hg : Injective g) (i : β ↪ α) (hf : ∀ b, IsPreperiodicPt f (i b))
    (h : {b | i (g b) ≠ f (i b)}.Finite) (x : β) : x ∈ periodicPts g := by
  let t : Set α := insert (i x) ((i ∘ g) '' {b | i (g b) ≠ f (i b)})
  let s : Set α := ⋃ a ∈ t, forwardOrbit f a
  have ht : t.Finite := (h.image (i ∘ g)).insert _
  have hs : s.Finite := ht.biUnion fun a ha ↦ by
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨b, _, rfl⟩
    · exact (hf x).finite_forwardOrbit
    · exact (hf (g b)).finite_forwardOrbit
  have hsub : t ⊆ s := fun a ha ↦ Set.mem_iUnion₂.mpr ⟨a, ha, self_mem_forwardOrbit f a⟩
  have hm : Set.MapsTo g (i ⁻¹' s) (i ⁻¹' s) := by
    intro b hb
    by_cases he : i (g b) = f (i b)
    · obtain ⟨a, ha, hab⟩ := Set.mem_iUnion₂.mp hb
      exact Set.mem_iUnion₂.mpr ⟨a, ha, he ▸ mapsTo_forwardOrbit f a hab⟩
    · exact hsub (Set.mem_insert_of_mem _ ⟨b, he, rfl⟩)
  exact hm.mem_periodicPts (hs.preimage_embedding i) hg.injOn (hsub (Set.mem_insert _ _))

end Function
