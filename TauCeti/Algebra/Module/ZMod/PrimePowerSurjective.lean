/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Surjectivity onto `(ι → ZMod (p ^ ν))` from reduction modulo `p`

In `ZMod (p ^ ν)`, the element `(p : ZMod (p ^ ν))` is nilpotent (`p ^ ν = 0`). Consequently, for
any index type `ι` (not necessarily finite) and any `p ν : ℕ`, if an additive submonoid `S` of
`ι → ZMod (p ^ ν)` surjects onto `ι → ZMod p` under coordinatewise `ZMod.cast`, then every
`v : ι → ZMod (p ^ ν)` is congruent modulo `p ^ k` to an element of `S` for all `k` by induction
on `k`, and taking `k = ν` gives `S = ⊤` (`AddSubmonoid.eq_top_of_surjective_cast`).

It follows immediately that an additive homomorphism `f : A →+ ι → ZMod (p ^ ν)` is surjective as
soon as its reduction modulo `p` is surjective (`AddMonoidHom.surjective_of_surjective_cast`).
When `p` is prime and `ι` is finite, a family `ψ : ι → A →+ ZMod (p ^ ν)` whose reductions modulo
`p` are `ZMod p`-linearly independent induces a surjective map `fun a i ↦ ψ i a`
(`LinearIndependent.surjective_pi_of_cast`).

## Main results

* `AddSubmonoid.eq_top_of_surjective_cast`: an additive submonoid of `ι → ZMod (p ^ ν)` surjecting
  onto `ι → ZMod p` under coordinatewise `ZMod.cast` equals `⊤`.
* `AddMonoidHom.surjective_of_surjective_cast`: an additive homomorphism `A →+ ι → ZMod (p ^ ν)`
  is surjective if its reduction modulo `p` is surjective.
* `LinearIndependent.surjective_pi_of_cast`: for prime `p` and finite `ι`, a family of additive
  homomorphisms `ψ : ι → A →+ ZMod (p ^ ν)` whose reductions modulo `p` are `ZMod p`-linearly
  independent gives a surjective map `A → (ι → ZMod (p ^ ν))`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/Congruences/FirstOrder/TrianglePrimes.lean`
(`New.Selmer.surjective_of_linearIndependent_cast`), generalized by dropping `[Fact p.Prime]`,
`0 < ν`, and `[Finite ι]` from the lifting criterion (replacing Nakayama's lemma by direct
nilpotent induction on `p ^ k`), weakening `[Group A]` to `[AddZero A]` (and `AddSubgroup` to
`AddSubmonoid`), and dropping `0 < ν` and `[Fintype ι]` (to `[Finite ι]`) in the
linear-independence corollary.
-/

public section

/-- An additive submonoid `S` of `ι → ZMod (p ^ ν)` that surjects onto `ι → ZMod p` under
coordinatewise `ZMod.cast` is all of `ι → ZMod (p ^ ν)`. -/
theorem AddSubmonoid.eq_top_of_surjective_cast {p ν : ℕ} {ι : Type*}
    (S : AddSubmonoid (ι → ZMod (p ^ ν)))
    (hsurj : Function.Surjective fun w : S ↦ fun i ↦ ((w.val i).cast : ZMod p)) :
    S = ⊤ := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim S ⊤
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · generalize hm : (0 : ℕ) ^ ν = m at S hsurj
    obtain rfl : m = 0 := hm.symm.trans (zero_pow hν.ne')
    rw [eq_top_iff]
    intro v _
    obtain ⟨⟨w, hw⟩, hvw⟩ := hsurj fun i ↦ (v i).cast
    have heq : w = v := funext fun i ↦ by simpa only [ZMod.cast_id] using congrFun hvw i
    exact heq ▸ hw
  have : NeZero (p ^ ν) := ⟨pow_ne_zero ν hp.ne'⟩
  have hstep (v : ι → ZMod (p ^ ν)) : ∃ w ∈ S, ∃ t : ι → ZMod (p ^ ν), v = w + p • t := by
    obtain ⟨⟨w, hw⟩, hvw⟩ := hsurj fun i ↦ (v i).cast
    have h_dvd (i : ι) : (p : ZMod (p ^ ν)) ∣ v i - w i := by
      have hcast : ((w i).val : ZMod p) = ((v i).val : ZMod p) := by
        have hi := congrFun hvw i
        dsimp only at hi
        rwa [ZMod.cast_eq_val, ZMod.cast_eq_val] at hi
      simpa [ZMod.natCast_zmod_val] using
        map_dvd (Int.castRingHom (ZMod (p ^ ν))) ((ZMod.natCast_eq_natCast_iff _ _ p).1 hcast).dvd
    choose t ht using h_dvd
    refine ⟨w, hw, t, funext fun i ↦ ?_⟩
    simp [nsmul_eq_mul, ← ht i]
  have hind (k : ℕ) (v : ι → ZMod (p ^ ν)) :
      ∃ w ∈ S, ∃ t : ι → ZMod (p ^ ν), v = w + p ^ k • t := by
    induction k with
    | zero => exact ⟨0, S.zero_mem, v, by simp⟩
    | succ k ih =>
      obtain ⟨w, hw, t, rfl⟩ := ih
      obtain ⟨w', hw', t', rfl⟩ := hstep t
      refine ⟨w + p ^ k • w', S.add_mem hw (S.nsmul_mem hw' _), t', ?_⟩
      rw [smul_add, ← add_assoc, smul_smul, pow_succ]
  rw [eq_top_iff]
  intro v _
  obtain ⟨w, hw, t, rfl⟩ := hind ν v
  have hpν : p ^ ν • t = 0 := funext fun i ↦ by simp [Pi.smul_apply, nsmul_eq_mul]
  simpa [hpν] using hw

/-- An additive homomorphism `f : A →+ ι → ZMod (p ^ ν)` is surjective if its reduction modulo `p`
is surjective. -/
theorem AddMonoidHom.surjective_of_surjective_cast {p ν : ℕ} {A ι : Type*} [AddZero A]
    (f : A →+ ι → ZMod (p ^ ν))
    (hsurj : Function.Surjective fun a i ↦ ((f a i).cast : ZMod p)) :
    Function.Surjective f := by
  let S : AddSubmonoid (ι → ZMod (p ^ ν)) :=
    { carrier := Set.range f
      zero_mem' := ⟨0, f.map_zero⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, f.map_add a b⟩ }
  have htop : S = ⊤ := S.eq_top_of_surjective_cast fun v ↦ by
    obtain ⟨a, ha⟩ := hsurj v
    exact ⟨⟨f a, a, rfl⟩, ha⟩
  intro v
  have hv : v ∈ S := htop.symm ▸ AddSubmonoid.mem_top v
  exact hv

/-- For a prime `p` and a finite family `ψ : ι → A →+ ZMod (p ^ ν)` of additive homomorphisms, if
their reductions modulo `p` are `ZMod p`-linearly independent, then `fun a i ↦ ψ i a` is
surjective onto `ι → ZMod (p ^ ν)`. -/
theorem LinearIndependent.surjective_pi_of_cast {p ν : ℕ} [Fact p.Prime] {A ι : Type*}
    [AddZero A] [Finite ι] {ψ : ι → A →+ ZMod (p ^ ν)}
    (h : LinearIndependent (ZMod p) fun i a ↦ ((ψ i a).cast : ZMod p)) :
    Function.Surjective fun a i ↦ ψ i a := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact fun v ↦ ⟨0, Subsingleton.elim _ v⟩
  let f : A →+ ι → ZMod (p ^ ν) :=
    { toFun := fun a i ↦ ψ i a
      map_zero' := funext fun i ↦ (ψ i).map_zero
      map_add' := fun a b ↦ funext fun i ↦ (ψ i).map_add a b }
  refine f.surjective_of_surjective_cast ?_
  let red : ZMod (p ^ ν) →+* ZMod p := ZMod.castHom (dvd_pow_self p hν.ne') (ZMod p)
  have hred (x : ZMod (p ^ ν)) : red x = x.cast := ZMod.castHom_apply x
  let S₁ : AddSubmonoid (ι → ZMod p) :=
    { carrier := Set.range fun a i ↦ ((ψ i a).cast : ZMod p)
      zero_mem' := ⟨0, funext fun i ↦ by dsimp only; rw [← hred, (ψ i).map_zero, map_zero]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a + b, funext fun i ↦ ?_⟩
        dsimp only
        rw [← hred, (ψ i).map_add, map_add, hred, hred]
        rfl }
  let M : Submodule (ZMod p) (ι → ZMod p) :=
    { carrier := S₁
      zero_mem' := S₁.zero_mem
      add_mem' := fun ha hb ↦ S₁.add_mem ha hb
      smul_mem' := fun c x hx ↦ by
        have hc : c • x = c.val • x := by ext i; simp [nsmul_eq_mul]
        rw [hc]
        exact S₁.nsmul_mem hx c.val }
  have hspan : (⊤ : Submodule (ZMod p) (ι → ZMod p)) ≤ M := by
    rw [← span_flip_eq_top_iff_linearIndependent.2 h, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  exact fun v ↦ hspan Submodule.mem_top
