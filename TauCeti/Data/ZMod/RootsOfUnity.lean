/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Counting roots of unity in residue rings

Modulo an odd prime power, cyclicity bounds the number of `e`-th roots of unity by `e`.
Modulo a power of two, the quotient by `±1` is cyclic, so the bound is `2 * e`.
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
    let S := rootsOfUnity e (ZMod (2 ^ a))
    let T := Subgroup.zpowers (-1 : (ZMod (2 ^ a))ˣ)
    let f := (QuotientGroup.mk' T).comp S.subtype
    have hT : Nat.card T ≤ 2 := by
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by simp :
        (-1 : (ZMod (2 ^ a))ˣ) ^ 2 = 1))
    have hker : Nat.card f.ker ≤ Nat.card T := by
      refine Nat.card_le_card_of_injective (fun x : f.ker ↦ (⟨x.val.val, ?_⟩ : T)) ?_
      · simpa only [f, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
          QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] using x.property
      · intro x y hxy
        exact Subtype.ext (Subtype.ext (congrArg (fun z : T ↦ z.val) hxy))
    have hrange : Nat.card f.range ≤ e := by
      have hle : f.range ≤ (powMonoidHom (α := (ZMod (2 ^ a))ˣ ⧸ T) e).ker := by
        rintro _ ⟨x, rfl⟩
        have hx : x.val ^ e = 1 := (mem_rootsOfUnity ..).1 x.property
        simp only [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, f,
          MonoidHom.comp_apply, Subgroup.coe_subtype, hx, map_one]
      exact (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)).trans
        ((IsCyclic.card_powMonoidHom_ker ((ZMod (2 ^ a))ˣ ⧸ T) e).trans_le
          (Nat.gcd_le_right _ he))
    exact (Subgroup.card_ker_mul_card_range f).symm.trans_le
      (Nat.mul_le_mul (hker.trans hT) hrange)
  · have := isCyclic_units_of_prime_pow p hp h a
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa only [mem_rootsOfUnity] using
      (IsCyclic.card_pow_eq_one_le (α := (ZMod (p ^ a))ˣ) he).trans
        (Nat.le_mul_of_pos_left e (by decide : 0 < (2 : ℕ)))

/-- In a natural interval `[L, U]`, each `e`-th root of unity modulo `m` accounts for at
most `(U - L) / m + 1` integers. -/
theorem card_Icc_filter_pow_eq_one_le {m e L U : ℕ} (he : e ≠ 0) :
    ((Finset.Icc L U).filter fun n : ℕ ↦ (n : ZMod m) ^ e = 1).card ≤
      Nat.card (rootsOfUnity e (ZMod m)) * ((U - L) / m + 1) := by
  classical
  have : NeZero e := ⟨he⟩
  have : Finite (rootsOfUnity e (ZMod m)) := by
    cases m with
    | zero => exact inferInstanceAs (Finite (rootsOfUnity e ℤ))
    | succ m => infer_instance
  let s := (Finset.Icc L U).filter fun n : ℕ ↦ (n : ZMod m) ^ e = 1
  let f (n : s) : rootsOfUnity e (ZMod m) × Fin ((U - L) / m + 1) :=
    (rootsOfUnity.mkOfPowEq (n.val : ZMod m) (Finset.mem_filter.mp n.property).2,
      ⟨(n.val - L) / m, Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.sub_le_sub_right (Finset.mem_Icc.mp (Finset.mem_filter.mp n.property).1).2 _))⟩)
  have hf : Function.Injective f := by
    intro x y h
    have hdiv : (x.val - L) / m = (y.val - L) / m := congrArg (fun v ↦ v.2.val) h
    have hres : (x.val : ZMod m) = y.val := congrArg
      (fun v ↦ ((v.1.val : (ZMod m)ˣ) : ZMod m)) h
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

end ZMod
