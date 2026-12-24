/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Counting roots of unity in residue rings

Modulo an odd prime power, cyclicity bounds the number of `e`-th roots of unity by `e`.
Modulo a power of two, the quotient by `±1` is cyclic, so the bound is `2 * e`.

Each residue class modulo `m` meets a natural interval `[L, U]` in at most `(U - L) / m + 1`
points. So the integers in `[L, U]` whose residue satisfies a condition with finitely many
solutions number at most the number of solutions times `(U - L) / m + 1`. In particular this
bounds the integers in `[L, U]` whose residue modulo `m` is an `e`-th root of unity by the number
of roots times `(U - L) / m + 1`.

Modulo `p ^ r` with `r ≠ 0`, reduction modulo `p` maps the `(p - 1)`-th roots of unity
isomorphically onto `(ZMod p)ˣ`. A root of unity reducing to `1` has order dividing both `p - 1`
and `p ^ (r - 1)`, and the `p ^ (r - 1)`-th power of any lift of a unit modulo `p` is a root of
unity with the same reduction. This subgroup of order `p - 1` is the tame part of `(ZMod (p ^ r))ˣ`,
the group through which the Teichmüller character acts at level `p ^ r`; its complement of
`p`-power order is not split off here.

## Main definitions

* `ZMod.rootsOfUnityPrimePowEquivUnits p r`: for `r ≠ 0`, the isomorphism
  `rootsOfUnity (p - 1) (ZMod (p ^ r)) ≃* (ZMod p)ˣ` given by reduction modulo `p`.

## Main results

* `ZMod.card_rootsOfUnity_prime_pow_le`: modulo a prime power there are at most `2 * e` roots of
  unity of degree `e > 0`.
* `ZMod.card_Icc_filter_natCast_le`: the integers in `[L, U]` whose residue modulo `m` satisfies
  `P` number at most `Nat.card {x // P x} * ((U - L) / m + 1)`.
* `ZMod.card_Icc_filter_pow_eq_one_le`: the case where `P x` is `x ^ e = 1`, counted by
  `Nat.card (rootsOfUnity e (ZMod m))`.
-/

public section

namespace ZMod

/-- Modulo a prime power, there are at most `2 * e` roots of unity of positive degree `e`.
The factor two accounts for the quotient by `±1` at the prime two. -/
theorem card_rootsOfUnity_prime_pow_le {p a e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.card (rootsOfUnity e (ZMod (p ^ a))) ≤ 2 * e := by
  classical
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases h : p = 2
  · subst p
    refine (Subgroup.card_le_card_mul_of_forall_pow_eq_one
      (T := Subgroup.zpowers (-1 : (ZMod (2 ^ a))ˣ)) he
      fun x hx ↦ (mem_rootsOfUnity ..).1 hx).trans (Nat.mul_le_mul_right e ?_)
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by simp :
      (-1 : (ZMod (2 ^ a))ˣ) ^ 2 = 1))
  · have := isCyclic_units_of_prime_pow p hp h a
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa only [mem_rootsOfUnity] using
      (IsCyclic.card_pow_eq_one_le (α := (ZMod (p ^ a))ˣ) he).trans
        (Nat.le_mul_of_pos_left e (by decide : 0 < (2 : ℕ)))

/-- **Residue conditions in an interval.** Let `P` be a condition on residues modulo `m` with
finitely many solutions. At most `Nat.card {x // P x} * ((U - L) / m + 1)` integers in the natural
interval `[L, U]` have residue satisfying `P`, since each residue class meets the interval in at
most `(U - L) / m + 1` points. -/
theorem card_Icc_filter_natCast_le {m L U : ℕ} (P : ZMod m → Prop) [DecidablePred P]
    [Finite {x : ZMod m // P x}] :
    ((Finset.Icc L U).filter fun n : ℕ ↦ P n).card ≤
      Nat.card {x : ZMod m // P x} * ((U - L) / m + 1) := by
  let s := (Finset.Icc L U).filter fun n : ℕ ↦ P n
  let f (n : s) : {x : ZMod m // P x} × Fin ((U - L) / m + 1) :=
    (⟨n.val, (Finset.mem_filter.mp n.property).2⟩,
      ⟨(n.val - L) / m, Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.sub_le_sub_right (Finset.mem_Icc.mp (Finset.mem_filter.mp n.property).1).2 _))⟩)
  have hf : Function.Injective f := by
    intro x y h
    have hdiv : (x.val - L) / m = (y.val - L) / m := congrArg (fun v ↦ v.2.val) h
    have hres : (x.val : ZMod m) = y.val := congrArg (fun v ↦ v.1.val) h
    have hx := (Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1).1
    have hy := (Finset.mem_Icc.mp (Finset.mem_filter.mp y.property).1).1
    have hmod : (x.val - L) % m = (y.val - L) % m :=
      (natCast_eq_natCast_iff' _ _ _).mp (by
        simpa only [Nat.cast_sub hx, Nat.cast_sub hy] using
          (congrArg (fun z : ZMod m ↦ z - (L : ZMod m)) hres))
    have hdiff : x.val - L = y.val - L := by
      simpa only [Nat.mod_add_div] using congrArg₂ (fun a b ↦ a + m * b) hmod hdiv
    exact Subtype.ext (by omega)
  simpa only [s, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := ↥s),
    Fintype.card_coe] using Nat.card_le_card_of_injective f hf

/-- In a natural interval `[L, U]`, each `e`-th root of unity modulo `m` accounts for at
most `(U - L) / m + 1` integers. -/
theorem card_Icc_filter_pow_eq_one_le {m e L U : ℕ} (he : e ≠ 0) :
    ((Finset.Icc L U).filter fun n : ℕ ↦ (n : ZMod m) ^ e = 1).card ≤
      Nat.card (rootsOfUnity e (ZMod m)) * ((U - L) / m + 1) := by
  have : NeZero e := ⟨he⟩
  have : Finite (rootsOfUnity e (ZMod m)) := by
    cases m with
    | zero => exact inferInstanceAs (Finite (rootsOfUnity e ℤ))
    | succ m => infer_instance
  -- A residue with `x ^ e = 1` is a unit, hence a root of unity.
  let g (x : {x : ZMod m // x ^ e = 1}) : rootsOfUnity e (ZMod m) :=
    rootsOfUnity.mkOfPowEq x.val x.property
  have hg : Function.Injective g := fun x y h ↦
    Subtype.ext (congrArg (fun v : rootsOfUnity e (ZMod m) ↦ ((v.val : (ZMod m)ˣ) : ZMod m)) h)
  have : Finite {x : ZMod m // x ^ e = 1} := Finite.of_injective g hg
  exact (card_Icc_filter_natCast_le fun x : ZMod m ↦ x ^ e = 1).trans
    (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective g hg))

section PrimePow

variable (p r : ℕ) [hp : Fact p.Prime] [NeZero r]

/-- A `(p - 1)`-th root of unity modulo `p ^ r` reducing to `1` modulo `p` is `1`: its order
divides both `p - 1` and `p ^ (r - 1)`. -/
private theorem eq_one_of_mem_rootsOfUnity_of_unitsMap_eq_one {a : (ZMod (p ^ r))ˣ}
    (ha : a ∈ rootsOfUnity (p - 1) (ZMod (p ^ r)))
    (h1 : unitsMap (dvd_pow_self p (NeZero.ne r)) a = 1) : a = 1 := by
  set x : ZMod (p ^ r) := (a : ZMod (p ^ r)) - 1
  have hx : (p : ZMod (p ^ r)) ∣ x := by
    have h0 : (x.val : ZMod p) = 0 := by
      have := congrArg ((↑) : (ZMod p)ˣ → ZMod p) h1
      simp only [unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] at this
      rw [← map_natCast (castHom (dvd_pow_self p (NeZero.ne r)) (ZMod p)), natCast_zmod_val,
        map_sub, this, map_one, sub_self]
    obtain ⟨k, hk⟩ := (natCast_eq_zero_iff _ _).1 h0
    exact ⟨k, by rw [← natCast_zmod_val x, hk, Nat.cast_mul]⟩
  have hpow : a ^ p ^ (r - 1) = 1 := by
    have := dvd_sub_pow_of_dvd_sub hx (r - 1)
    rw [one_pow, ← Nat.cast_pow, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne r)),
      natCast_self, zero_dvd_iff, sub_eq_zero] at this
    exact Units.ext (by simpa using this)
  have hcop : (p - 1).Coprime (p ^ (r - 1)) :=
    Nat.Coprime.pow_right _ <| (Nat.coprime_self_sub_left hp.out.one_le).2 (Nat.coprime_one_left p)
  exact orderOf_eq_one_iff.1 <| (hcop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one
    ((mem_rootsOfUnity _ _).1 ha))).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hpow)

/-- Every unit modulo `p` is the reduction of a `(p - 1)`-th root of unity modulo `p ^ r`: the
`p ^ (r - 1)`-th power of any lift. -/
private theorem exists_mem_rootsOfUnity_unitsMap_eq (b : (ZMod p)ˣ) :
    ∃ a ∈ rootsOfUnity (p - 1) (ZMod (p ^ r)), unitsMap (dvd_pow_self p (NeZero.ne r)) a = b := by
  obtain ⟨a, rfl⟩ := unitsMap_surjective (dvd_pow_self p (NeZero.ne r)) b
  refine ⟨a ^ p ^ (r - 1), ?_, Units.ext ?_⟩
  · rw [mem_rootsOfUnity, ← pow_mul, ← Nat.totient_prime_pow hp.out (Nat.pos_of_neZero r),
      pow_totient]
  · simp [pow_card_pow]

/-- **Tame roots of unity modulo a prime power.** For a prime `p` and `r ≠ 0`, reduction modulo `p`
maps the `(p - 1)`-th roots of unity modulo `p ^ r` isomorphically onto `(ZMod p)ˣ`. At `p = 2`
both groups are trivial. -/
noncomputable def rootsOfUnityPrimePowEquivUnits :
    rootsOfUnity (p - 1) (ZMod (p ^ r)) ≃* (ZMod p)ˣ :=
  MulEquiv.ofBijective
    ((unitsMap (dvd_pow_self p (NeZero.ne r))).comp (rootsOfUnity (p - 1) (ZMod (p ^ r))).subtype)
    ⟨(injective_iff_map_eq_one _).2 fun a ha ↦
      Subtype.ext (eq_one_of_mem_rootsOfUnity_of_unitsMap_eq_one p r a.property ha),
    fun b ↦ (exists_mem_rootsOfUnity_unitsMap_eq p r b).elim fun a ha ↦ ⟨⟨a, ha.1⟩, ha.2⟩⟩

/-- The isomorphism `ZMod.rootsOfUnityPrimePowEquivUnits` is reduction modulo `p`. -/
@[simp]
theorem rootsOfUnityPrimePowEquivUnits_apply (a : rootsOfUnity (p - 1) (ZMod (p ^ r))) :
    rootsOfUnityPrimePowEquivUnits p r a = unitsMap (dvd_pow_self p (NeZero.ne r)) a :=
  (rfl)

/-- The inverse of `ZMod.rootsOfUnityPrimePowEquivUnits` lifts a unit modulo `p` to a root of unity
with the same reduction. -/
@[simp]
theorem unitsMap_rootsOfUnityPrimePowEquivUnits_symm_apply (b : (ZMod p)ˣ) :
    unitsMap (dvd_pow_self p (NeZero.ne r)) ((rootsOfUnityPrimePowEquivUnits p r).symm b) = b :=
  (rootsOfUnityPrimePowEquivUnits p r).apply_symm_apply b

end PrimePow

end ZMod
