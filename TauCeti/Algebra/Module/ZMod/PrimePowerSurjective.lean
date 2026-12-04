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
import TauCeti.Data.ZMod.Cast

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

* `AddSubmonoid.eq_top_of_forall_exists_add_nsmul`: an additive submonoid of an additive
  commutative monoid that hits every element modulo `p • M` equals `⊤` whenever `p ^ k • M = 0`.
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
nilpotent induction on `p ^ k`), weakening `[Group A]` to `[AddZeroClass A]` (and `AddSubgroup` to
`AddSubmonoid`), and dropping `0 < ν` and `[Fintype ι]` (to `[Finite ι]`) in the
linear-independence corollary.
-/

public section

/-- **Nilpotent additive lifting.** In an additive commutative monoid `M`, if an additive submonoid
`S` hits every element modulo `p • M` and `p ^ k • M = 0`, then `S = ⊤`. -/
theorem AddSubmonoid.eq_top_of_forall_exists_add_nsmul {M : Type*} [AddCommMonoid M] {p k : ℕ}
    (S : AddSubmonoid M) (hstep : ∀ v : M, ∃ w ∈ S, ∃ t : M, v = w + p • t)
    (hkill : ∀ t : M, p ^ k • t = 0) : S = ⊤ := by
  have hind (n : ℕ) (v : M) : ∃ w ∈ S, ∃ t : M, v = w + p ^ n • t := by
    induction n with
    | zero => exact ⟨0, S.zero_mem, v, by simp⟩
    | succ n ih =>
      obtain ⟨w, hw, t, rfl⟩ := ih
      obtain ⟨w', hw', t', rfl⟩ := hstep t
      refine ⟨w + p ^ n • w', S.add_mem hw (S.nsmul_mem hw' _), t', ?_⟩
      rw [smul_add, ← add_assoc, smul_smul, pow_succ]
  rw [eq_top_iff]
  intro v _
  obtain ⟨w, hw, t, rfl⟩ := hind k v
  simpa [hkill t] using hw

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
  refine S.eq_top_of_forall_exists_add_nsmul (p := p) (k := ν) (fun v ↦ ?_) fun t ↦
    funext fun i ↦ by simp [Pi.smul_apply, nsmul_eq_mul]
  obtain ⟨⟨w, hw⟩, hvw⟩ := hsurj fun i ↦ (v i).cast
  choose t ht using fun i ↦
    (ZMod.cast_eq_cast_iff_natCast_dvd_sub (dvd_pow_self p hν.ne') (v i) (w i)).mp
      (congrFun hvw i).symm
  refine ⟨w, hw, t, funext fun i ↦ ?_⟩
  simp [nsmul_eq_mul, ← ht i]

/-- An additive homomorphism `f : A →+ ι → ZMod (p ^ ν)` is surjective if its reduction modulo `p`
is surjective. -/
theorem AddMonoidHom.surjective_of_surjective_cast {p ν : ℕ} {A ι : Type*} [AddZeroClass A]
    (f : A →+ ι → ZMod (p ^ ν))
    (hsurj : Function.Surjective fun a i ↦ ((f a i).cast : ZMod p)) :
    Function.Surjective f :=
  AddMonoidHom.mrange_eq_top.mp <| (AddMonoidHom.mrange f).eq_top_of_surjective_cast fun v ↦
    let ⟨a, ha⟩ := hsurj v
    ⟨⟨f a, AddMonoidHom.mem_mrange.mpr ⟨a, rfl⟩⟩, ha⟩

/-- For a prime `p` and a finite family `ψ : ι → A →+ ZMod (p ^ ν)` of additive homomorphisms, if
their reductions modulo `p` are `ZMod p`-linearly independent, then `fun a i ↦ ψ i a` is
surjective onto `ι → ZMod (p ^ ν)`. -/
theorem LinearIndependent.surjective_pi_of_cast {p ν : ℕ} [Fact p.Prime] {A ι : Type*}
    [AddZeroClass A] [Finite ι] {ψ : ι → A →+ ZMod (p ^ ν)}
    (h : LinearIndependent (ZMod p) fun i a ↦ ((ψ i a).cast : ZMod p)) :
    Function.Surjective fun a i ↦ ψ i a := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact fun v ↦ ⟨0, Subsingleton.elim _ v⟩
  let f : A →+ ι → ZMod (p ^ ν) := AddMonoidHom.pi ψ
  refine f.surjective_of_surjective_cast ?_
  let red : ZMod (p ^ ν) →+ ZMod p :=
    (ZMod.castHom (dvd_pow_self p hν.ne') (ZMod p)).toAddMonoidHom
  let g : A →+ ι → ZMod p := AddMonoidHom.pi fun i ↦ red.comp (ψ i)
  have hg (a : A) : g a = fun i ↦ ((ψ i a).cast : ZMod p) :=
    funext fun i ↦ by simp [g, red, ZMod.castHom_apply]
  intro v
  have hv : v ∈ Submodule.span (ZMod p) (Set.range (flip fun i a ↦ ((ψ i a).cast : ZMod p))) := by
    rw [span_flip_eq_top_iff_linearIndependent.2 h]
    exact Submodule.mem_top
  have hm : v ∈ AddMonoidHom.mrange g := by
    refine Submodule.span_induction (fun _ hx ↦ ?_) (AddMonoidHom.mrange g).zero_mem
      (fun _ _ _ _ hx hy ↦ (AddMonoidHom.mrange g).add_mem hx hy) (fun c x _ hx ↦ ?_) hv
    · rcases hx with ⟨a, rfl⟩
      exact AddMonoidHom.mem_mrange.mpr ⟨a, hg a⟩
    · have hc : c • x = c.val • x := by ext i; simp [nsmul_eq_mul]
      rw [hc]
      exact (AddMonoidHom.mrange g).nsmul_mem hx c.val
  obtain ⟨a, ha⟩ := AddMonoidHom.mem_mrange.mp hm
  exact ⟨a, by simpa only [f, AddMonoidHom.pi_apply, hg] using ha⟩
