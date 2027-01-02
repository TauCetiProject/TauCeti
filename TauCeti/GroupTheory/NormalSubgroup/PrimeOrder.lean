/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.GroupTheory.ExponentPrime.Eigenvector
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Minimal normal subgroups of prime order

Let `N` be a finite minimal normal subgroup of a group `G` that is a `p`-group; for instance any
minimal normal subgroup of a finite solvable group, for a suitable prime `p`. Then `N` is a vector
space over `ZMod p` on which `G` acts irreducibly by conjugation. If this action is through a
commutative group of exponent dividing `p - 1`, then every operator is diagonalizable over `ZMod p`
and the operators commute, so `N` is one-dimensional, that is, of order `p`.

## Main results

* `Subgroup.IsMinimalNormal.natCard_eq_prime_of_le_centralizer`: if all commutators and all
  `(p - 1)`-st powers of `G` centralize the minimal normal `p`-subgroup `N`, then `N` has order
  `p`.
* `Subgroup.IsMinimalNormal.natCard_eq_prime_of_centralizer_sup_eq_top`: it suffices to ask this
  of the elements of a subgroup that generates `G` together with the centralizer of `N`.
-/

public section

namespace Subgroup.IsMinimalNormal

open scoped commutatorElement

variable {G : Type*} [Group G] {N : Subgroup G}

/-- If all commutators of `G` centralize the commutative minimal normal subgroup `N`, and
conjugation by `g` maps some nontrivial element of `N` to its `m`-th power, then it does so with
every element of `N`. -/
private theorem conj_eq_pow (hN : N.IsMinimalNormal) [IsMulCommutative N]
    (hcomm : _root_.commutator G ≤ centralizer (N : Set G)) {g x : G} {m : ℕ} (hx : x ∈ N)
    (hx1 : x ≠ 1) (hgx : g * x * g⁻¹ = x ^ m) {y : G} (hy : y ∈ N) : g * y * g⁻¹ = y ^ m := by
  let E : Subgroup G :=
    { carrier := {y | y ∈ N ∧ g * y * g⁻¹ = y ^ m}
      one_mem' := ⟨N.one_mem, by simp⟩
      mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨N.mul_mem ha hb, by
        have hab : Commute a b := (commute_iff_eq a b).mpr (setLike_mul_comm ha hb)
        rw [hab.mul_pow, ← ha', ← hb', conj_mul]⟩
      inv_mem' := fun {a} ⟨ha, ha'⟩ ↦ ⟨N.inv_mem ha, by rw [← conj_inv, ha', inv_pow]⟩ }
  have hmemE {a : G} : a ∈ E ↔ a ∈ N ∧ g * a * g⁻¹ = a ^ m := Iff.rfl
  have hE : E.Normal := by
    refine ⟨fun a haE h ↦ ?_⟩
    obtain ⟨ha, ha'⟩ := hmemE.mp haE
    refine hmemE.mpr ⟨hN.normal.conj_mem a ha h, ?_⟩
    -- `⁅g, h⁆` centralizes `N`, so conjugation by `g` and by `h` commute on `N`.
    have hc := mem_centralizer_iff.mp
      (hcomm (commutator_mem_commutator (mem_top h⁻¹) (mem_top g⁻¹))) a ha
    have hc' : g * (h * a * h⁻¹) * g⁻¹ = h * (g * a * g⁻¹) * h⁻¹ := by
      calc g * (h * a * h⁻¹) * g⁻¹ = g * h * (a * ⁅h⁻¹, g⁻¹⁆) * h⁻¹ * g⁻¹ * ⁅g, h⁆ := by
            rw [commutatorElement_def, commutatorElement_def]; group
        _ = h * (g * a * g⁻¹) * h⁻¹ := by
            rw [hc, commutatorElement_def, commutatorElement_def]; group
    rw [hc', ha', conj_pow]
  have hEN : E = N := (hN.eq_bot_or_eq hE fun _ h ↦ (hmemE.mp h).1).resolve_left fun h ↦
    hx1 (mem_bot.mp (h ▸ hmemE.mpr ⟨hx, hgx⟩))
  exact (hmemE.mp (hEN ▸ hy)).2

open scoped IsMulCommutative in
/-- Let `N` be a finite minimal normal subgroup that is a `p`-group. If the commutators and the
`(p - 1)`-st powers of elements of `G` centralize `N`, then `N` has order `p`. -/
theorem natCard_eq_prime_of_le_centralizer (hN : N.IsMinimalNormal) [Finite N]
    {p : ℕ} [hp : Fact p.Prime] (hNp : IsPGroup p N)
    (hcomm : _root_.commutator G ≤ centralizer (N : Set G))
    (hpow : ∀ g : G, g ^ (p - 1) ∈ centralizer (N : Set G)) : Nat.card N = p := by
  have := hN.normal
  have : Group.IsNilpotent N := hNp.isNilpotent
  have := hN.isMulCommutative
  have hexp (x : N) : x ^ p = 1 := by
    have := Monoid.pow_exponent_eq_one x
    rwa [hN.exponent_eq_of_isPGroup hNp] at this
  have : Nontrivial N := (nontrivial_iff_ne_bot N).mpr hN.ne_bot
  obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : N)
  have hx1' : x ≠ 1 := fun h ↦ hx1 (OneMemClass.coe_eq_one.mp h)
  -- Every element of `G` acts on `N` as a power map, so `zpowers x` is normal.
  have hnormal : (zpowers x).Normal := by
    refine ⟨fun y hy g ↦ ?_⟩
    obtain ⟨z, hz1, m, hz⟩ := TauCeti.exists_ne_one_apply_eq_pow_of_iterate_eq (V := N)
      hexp (MulAut.conjNormal g).toMonoidHom fun z ↦ by
        have h1 : MulAut.conjNormal (H := N) (g ^ (p - 1)) = 1 := by
          rw [← MonoidHom.mem_ker, MulAut.ker_conjNormal]
          exact hpow g
        have h2 (n : ℕ) : (MulAut.conjNormal (H := N) g)^[n] z = MulAut.conjNormal (g ^ n) z := by
          induction n with
          | zero => simp
          | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, MulAut.mul_apply]
        rw [MulEquiv.coe_toMonoidHom, h2, ← Nat.sub_add_cancel hp.out.one_le, pow_succ, map_mul, h1,
          one_mul]
    have hyN : y ∈ N := zpowers_le.mpr hx hy
    have hz' : g * z * g⁻¹ = (z : G) ^ m := by
      rw [← MulAut.conjNormal_apply, ← coe_pow, ← hz, MulEquiv.coe_toMonoidHom]
    rw [hN.conj_eq_pow hcomm z.property (fun h ↦ hz1 (OneMemClass.coe_eq_one.mp h)) hz' hyN]
    exact pow_mem hy m
  have hNx := (hN.eq_bot_or_eq hnormal (zpowers_le.mpr hx)).resolve_left (zpowers_ne_bot.mpr hx1')
  rw [← hNx, Nat.card_zpowers]
  exact orderOf_eq_prime (by simpa using congr(($(hexp ⟨x, hx⟩) : G))) hx1'

/-- Let `N` be a finite minimal normal subgroup that is a `p`-group, and let `K` be a subgroup that
generates `G` together with the centralizer of `N`. If the commutators and the `(p - 1)`-st powers
of elements of `K` centralize `N`, then `N` has order `p`. -/
theorem natCard_eq_prime_of_centralizer_sup_eq_top (hN : N.IsMinimalNormal) [Finite N]
    {p : ℕ} [Fact p.Prime] (hNp : IsPGroup p N) {K : Subgroup G}
    (hK : centralizer (N : Set G) ⊔ K = ⊤) (hcomm : ⁅K, K⁆ ≤ centralizer (N : Set G))
    (hpow : ∀ a ∈ K, a ^ (p - 1) ∈ centralizer (N : Set G)) : Nat.card N = p := by
  have := hN.normal
  -- Modulo the centralizer of `N`, every element of `G` is represented by one of `K`.
  let q := QuotientGroup.mk' (centralizer (N : Set G))
  have hq {x : G} : q x = 1 ↔ x ∈ centralizer (N : Set G) := by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  have hrep (g : G) : ∃ k ∈ K, q g = q k := by
    obtain ⟨x, hx, k, hk, rfl⟩ := mem_sup_of_normal_left.mp (hK ▸ mem_top g)
    exact ⟨k, hk, by rw [map_mul, hq.mpr hx, one_mul]⟩
  refine hN.natCard_eq_prime_of_le_centralizer hNp ?_ fun g ↦ ?_
  · rw [_root_.commutator_def, commutator_le]
    intro g _ h _
    obtain ⟨a, ha, hga⟩ := hrep g
    obtain ⟨b, hb, hhb⟩ := hrep h
    rw [← hq, map_commutatorElement, hga, hhb, ← map_commutatorElement, hq]
    exact hcomm (commutator_mem_commutator ha hb)
  · obtain ⟨a, ha, hga⟩ := hrep g
    rw [← hq, map_pow, hga, ← map_pow, hq]
    exact hpow a ha

end Subgroup.IsMinimalNormal
