/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.Orbit
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.LinearAlgebra.RootSystem.Coxeter.LongestElement

/-!
# Dihedral duality on almost-positive roots

This file establishes full-walk duality for the bipartite almost-positive reflections `τ_T` and
`τ_F` on a finite crystallographic reduced irreducible root system of bipartite Coxeter order `h`.

Specifically:
* Any element `g ∈ ⟨τ_T, τ_F⟩` admits a dihedral normal form `(τ_(!x) * τ_x)^k` or
  `τ_x * (τ_(!x) * τ_x)^k` with `k < h + 2`, hence equals `almostPosWalk b c x m` for some
  `m < 2 * (h + 2)`.
* On positive roots `β`, the `(h + 1)`-step walk `almostPosWalk b c x (h + 1)` sends `P.root β` to
  `-(colorClassProd c (!(altBool x h)) * longestElement P b) • P.root β`.
* Consequently, if `g (-α_i) = -α_j`, then `b.rootCoefficients (g β) j = b.rootCoefficients β i`
  for all `β : b.almostPosRoots`, giving well-definedness of the compatibility degree.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §2–3.
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti

/-! ### Full-walk action and root-coefficient invariance -/

section Duality

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] [P.IsIrreducible]

section WeylHelpers

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma semiconj_colorClassProd_inv (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    SemiconjBy ((weylCoxeterSystem P b).colorClassProd c x)
      ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹
      ((weylCoxeterSystem P b).bipartiteCoxeterElement c) := by
  simpa only [inv_inv] using
    ((weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c x).inv_right

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma bipartiteInv_eq (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ =
      (weylCoxeterSystem P b).colorClassProd c false *
        (weylCoxeterSystem P b).colorClassProd c true := by
  rw [CoxeterSystem.bipartiteCoxeterElement_def, mul_inv_rev, CoxeterSystem.colorClassProd_inv,
    CoxeterSystem.colorClassProd_inv]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma colorClassProd_false_mul_bipartiteInv (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    (weylCoxeterSystem P b).colorClassProd c false *
      ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ =
      (weylCoxeterSystem P b).colorClassProd c true := by
  rw [bipartiteInv_eq, ← mul_assoc, CoxeterSystem.colorClassProd_mul_self, one_mul]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma colorClassProd_true_mul_bipartite (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    (weylCoxeterSystem P b).colorClassProd c true *
      (weylCoxeterSystem P b).bipartiteCoxeterElement c =
      (weylCoxeterSystem P b).colorClassProd c false := by
  rw [CoxeterSystem.bipartiteCoxeterElement_def, ← mul_assoc,
    CoxeterSystem.colorClassProd_mul_self, one_mul]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma bipartiteInv_mul_colorClassProd_true (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ *
      (weylCoxeterSystem P b).colorClassProd c true =
      (weylCoxeterSystem P b).colorClassProd c false := by
  rw [bipartiteInv_eq, mul_assoc, CoxeterSystem.colorClassProd_mul_self, mul_one]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma root_colorClassProd_inv_pow_of_true (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {j : b.support} (hj : c j = true)
    (r : ℕ) :
    ((weylCoxeterSystem P b).colorClassProd c false *
      ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ (r + 1)) • P.root (j : ι) =
      -((weylCoxeterSystem P b).bipartiteCoxeterElement c ^ r • P.root (j : ι)) := by
  conv_lhs => rw [pow_succ, ← mul_assoc]
  rw [((semiconj_colorClassProd_inv b c false).pow_right r).eq, mul_assoc,
    colorClassProd_false_mul_bipartiteInv b c, mul_smul, P.weylGroup_apply_root,
    weylGroupToPerm_colorClassProd_self P b c true hj, P.root_neg_index, smul_neg]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma inv_pow_succ_smul_of_true (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {j : b.support} (hj : c j = true) (r : ℕ) :
    (((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ (r + 1)) • P.root (j : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c false *
        (weylCoxeterSystem P b).bipartiteCoxeterElement c ^ r) • P.root (j : ι)) := by
  conv_lhs => rw [pow_succ]; lhs; rhs; rw [bipartiteInv_eq]
  have hs := (weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c false
  rw [← mul_assoc, (hs.pow_right r).eq.symm,
    mul_assoc, mul_smul, mul_smul, P.weylGroup_apply_root,
    weylGroupToPerm_colorClassProd_self P b c true hj, P.root_neg_index, smul_neg, smul_neg,
    ← mul_smul]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma pow_succ_smul_of_false (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {j : b.support} (hj : c j = false)
    (r : ℕ) :
    ((weylCoxeterSystem P b).bipartiteCoxeterElement c ^ (r + 1)) • P.root (j : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c true *
        ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ r) • P.root (j : ι)) := by
  conv_lhs => rw [pow_succ]; lhs; rhs; rw [CoxeterSystem.bipartiteCoxeterElement_def]
  rw [← mul_assoc, ((semiconj_colorClassProd_inv b c true).pow_right r).eq.symm, mul_assoc,
    mul_smul, mul_smul, P.weylGroup_apply_root,
    weylGroupToPerm_colorClassProd_self P b c false hj, P.root_neg_index, smul_neg, smul_neg,
    ← mul_smul]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma root_inv_pow_mul_colorClassProd_true_inv_pow (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {j : b.support} (hj : c j = false)
    (k r : ℕ) :
    -((((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ (k + (r + 1)) *
        (weylCoxeterSystem P b).colorClassProd c true *
        ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ r) • P.root (j : ι)) =
      (((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ k) • P.root (j : ι) := by
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wT := (weylCoxeterSystem P b).colorClassProd c true
  have hs := (weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c true
  have hsem := (hs.pow_right r).eq.symm
  have hc : (u⁻¹ ^ (r + 1)) * wT * (u⁻¹ ^ r) = (weylCoxeterSystem P b).colorClassProd c false := by
    rw [pow_succ', mul_assoc u⁻¹ (u⁻¹ ^ r) wT, hsem, mul_assoc u⁻¹ (wT * u ^ r),
      mul_assoc wT (u ^ r) (u⁻¹ ^ r), inv_pow, mul_inv_cancel, mul_one,
      bipartiteInv_mul_colorClassProd_true]
  rw [pow_add, mul_assoc (u⁻¹ ^ k), mul_assoc (u⁻¹ ^ k), hc, mul_smul, P.weylGroup_apply_root,
    weylGroupToPerm_colorClassProd_self P b c false hj, P.root_neg_index, smul_neg, neg_neg]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma rootCoefficients_opposition (b : P.Base) (r : ι) (i : b.support) :
    b.rootCoefficients (opposition P b r) (oppositionPerm P b i) = b.rootCoefficients r i := by
  have hfun : b.rootCoefficients (opposition P b r) =
      fun k : b.support ↦ b.rootCoefficients r (oppositionPerm P b k) := by
    rw [b.rootCoefficients_eq_iff, root_opposition]
    have hsum : -(longestElement P b • P.root r) =
        ∑ k : b.support, b.rootCoefficients r k • P.root (oppositionPerm P b k : ι) := by
      rw [← b.sum_rootCoefficients_smul_root r, Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_comm, ← smul_neg, coe_oppositionPerm, root_opposition]
    rw [hsum]; exact Fintype.sum_equiv (oppositionPerm P b) _ _ fun k ↦ by simp
  rw [congrFun hfun (oppositionPerm P b i)]; simp

private lemma longestElement_comm_colorClassProd_of_even (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))) (x : Bool) :
    longestElement P b * (weylCoxeterSystem P b).colorClassProd c x =
      (weylCoxeterSystem P b).colorClassProd c x * longestElement P b := by
  have h1 := longestElement_mul_colorClassProd_mul_longestElement_of_even P b c heven x
  calc
    longestElement P b * (weylCoxeterSystem P b).colorClassProd c x
        = longestElement P b * (weylCoxeterSystem P b).colorClassProd c x *
            longestElement P b ^ 2 := by rw [longestElement_sq, mul_one]
    _ = longestElement P b * (weylCoxeterSystem P b).colorClassProd c x *
            longestElement P b * longestElement P b := by rw [sq, ← mul_assoc]
    _ = (weylCoxeterSystem P b).colorClassProd c x * longestElement P b := by rw [h1]

private lemma inv_pow_sub_eq_longestElement_mul_pow (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {q r : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q) (hr : r ≤ q) :
    ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ (q - r) =
      longestElement P b * (weylCoxeterSystem P b).bipartiteCoxeterElement c ^ r := by
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  have hdiv : 2 * q / 2 = q := by omega
  have heven : Even (orderOf u) := ⟨q, by omega⟩
  have hw : longestElement P b = u ^ q := by
    rw [longestElement_eq_bipartiteCoxeterElement_pow P b c heven, hq, hdiv]
  have hsum : q + q = orderOf u := by omega
  have hinv : (u ^ q)⁻¹ = u ^ q := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, hsum, pow_orderOf_eq_one]
  rw [inv_pow_sub u hr, hw, hinv]

private lemma colorClassProd_true_mul_longestElement_of_odd (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {q : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q + 1) :
    (weylCoxeterSystem P b).colorClassProd c true * longestElement P b =
      ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ q := by
  have hdiv : (2 * q + 1) / 2 = q := by omega
  have hs := (weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c true
  rw [longestElement_eq_bipartiteCoxeterElement_pow_mul_colorClassProd P b c ⟨q, hq⟩,
    hq, hdiv, ← mul_assoc, (hs.pow_right q).eq, mul_assoc,
    CoxeterSystem.colorClassProd_mul_self, mul_one]

private lemma root_almostPosWalk_even_false_odd_step (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {q r : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q)
    {j : b.support} (hj : c j = false) (hr : r + 1 ≤ q) :
    (((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ (q - (r + 1))) • P.root (j : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c false * longestElement P b *
        ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ (r + 1)) • P.root (j : ι)) := by
  have heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :=
    ⟨q, by rw [hq]; omega⟩
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wF := (weylCoxeterSystem P b).colorClassProd c false
  have hcom := longestElement_comm_colorClassProd_of_even b c heven false
  have hpow_sub := inv_pow_sub_eq_longestElement_mul_pow b c hq hr
  have hneg : ((longestElement P b * u ^ (r + 1)) * wF) • P.root (j : ι) =
      -((longestElement P b * u ^ (r + 1)) • P.root (j : ι)) := by
    rw [mul_smul, P.weylGroup_apply_root, weylGroupToPerm_colorClassProd_self P b c false hj,
      P.root_neg_index, smul_neg]
  rw [hpow_sub, mul_assoc wF (longestElement P b), ← mul_assoc wF (longestElement P b), ← hcom,
    mul_assoc (longestElement P b), ((semiconj_colorClassProd_inv b c false).pow_right (r + 1)).eq,
    ← mul_assoc, hneg, neg_neg]

end WeylHelpers

section WalkAction

variable [DecidableEq ι]

/-- Every element in `⟨τ_true, τ_false⟩` equals `almostPosWalk b c x m` for some
`m < 2 * (h + 2)`. -/
lemma exists_almostPosWalk_eq_of_mem_closure (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool)
    {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots))) :
    ∃ m < 2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2),
      g = almostPosWalk b c x m := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  let a := b.bipartiteAlmostPosReflection c x
  let d := b.bipartiteAlmostPosReflection c (!x)
  have hinv := b.bipartiteAlmostPosReflection_mul_self c
  have hsub : Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)) = Subgroup.closure {d, a} := by
    cases x <;> simp [a, d, Set.pair_comm]
  have hda : (d * a) ^ (h + 2) = 1 :=
    bipartiteAlmostPosReflection_pow_orderOf_add_two_eq_one b c x
  rw [hsub, ← range_dihedralHom (hinv (!x)) (hinv x) hda] at hg
  have : NeZero (h + 2) := ⟨by omega⟩
  have hd : a * (d * a) ^ (h + 1) = d := by
    have hginv : (d * a) ^ (h + 1) = (d * a)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, hda]
    rw [hginv, mul_inv_rev, inv_eq_of_mul_eq_one_right (hinv x),
      inv_eq_of_mul_eq_one_right (hinv (!x)), ← mul_assoc, hinv x, one_mul]
  obtain ⟨i | i, rfl⟩ := hg
  · refine ⟨2 * i.val, by have := i.val_lt; omega, ?_⟩
    rw [dihedralHom_r, ZMod.cast_eq_val, zpow_natCast, almostPosWalk_two_mul]
  · have hi : (i - 1).val < h + 2 := (i - 1).val_lt
    refine ⟨2 * (i - 1).val + 1, by omega, ?_⟩
    rw [dihedralHom_sr, ZMod.cast_eq_val, zpow_natCast, almostPosWalk_succ,
      (altBool_eq_iff_even _ _).mpr (even_two_mul _), ← almostPosWalk_two_mul]
    have hpow : (d * a) ^ (i - 1).val = (d * a) ^ (h + 1 + i.val) := by
      apply pow_eq_pow_of_modEq _ hda
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, Nat.cast_add, ZMod.natCast_val]
      have hcast : ((h + 1 : ℕ) : ZMod (h + 2)) = -1 := by
        have hs : 1 + (h + 1) = h + 2 := by omega
        rw [eq_comm, neg_eq_iff_add_eq_zero, ← Nat.cast_one, ← Nat.cast_add, hs, ZMod.natCast_self]
      rw [ZMod.cast_id, ZMod.cast_id, hcast, neg_add_eq_sub]
    rw [hpow, pow_add, ← mul_assoc, hd]

private lemma min_altWalkFin_add (h m : ℕ) (hm1 : 1 ≤ m) (hmh : m ≤ h) :
    min ((⟨m, by omega⟩ + Fin.ofNat (2 * (h + 2)) (h + 1)).val)
      (2 * (h + 2) - 1 - (⟨m, by omega⟩ + Fin.ofNat (2 * (h + 2)) (h + 1)).val) =
      h + 2 - m := by
  have hmod : (h + 1) % (2 * (h + 2)) = h + 1 := Nat.mod_eq_of_lt (by omega)
  have h1 : (⟨m, by omega⟩ + Fin.ofNat (2 * (h + 2)) (h + 1)).val = h + 1 + m := by
    rw [Fin.val_add, Fin.val_mk, Fin.val_ofNat, hmod, Nat.add_comm m (h + 1)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]; omega

private lemma min_altWalkFin_sub (h m : ℕ) (hm1 : 1 ≤ m) (hmh : m ≤ h) :
    min ((⟨m, by omega⟩ - Fin.ofNat (2 * (h + 2)) (h + 1)).val)
      (2 * (h + 2) - 1 - (⟨m, by omega⟩ - Fin.ofNat (2 * (h + 2)) (h + 1)).val) =
      h - m := by
  have hmod : (h + 1) % (2 * (h + 2)) = h + 1 := Nat.mod_eq_of_lt (by omega)
  have h1 : (⟨m, by omega⟩ - Fin.ofNat (2 * (h + 2)) (h + 1)).val = h + 3 + m := by
    rw [Fin.val_sub, Fin.val_mk, Fin.val_ofNat, hmod,
      show 2 * (h + 2) - (h + 1) + m = h + 3 + m by omega]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]; omega

private lemma almostPosWalk_true_almostPosChain_of_eq (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {j : b.support} (hj : c j = true)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hmh : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    almostPosWalk b c true (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1)
        (almostPosChain b c j m) =
      almostPosChain b c j (if Even m then
        orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2 - m
      else orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) - m) := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  have h1 := almostPosWalk_extChain b c j true (h + 1) ⟨m, by omega⟩
  simp only [↓reduceIte, hj] at h1
  have h2 : extChain b c j ⟨m, by omega⟩ = almostPosChain b c j m := by
    rw [extChain_def, Fin.val_mk, min_eq_left (by omega)]
  rw [h2] at h1; rw [h1]; simp only [extChain_def, altWalkFin_def]
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte]; congr 1; exact min_altWalkFin_add h m hm1 hmh
  · simp only [hm, ↓reduceIte]; congr 1; exact min_altWalkFin_sub h m hm1 hmh

private lemma almostPosWalk_true_almostPosChain_of_ne (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {j : b.support} (hj : c j = false)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hmh : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    almostPosWalk b c true (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1)
        (almostPosChain b c j m) =
      almostPosChain b c j (if Even m then
        orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) - m
      else orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2 - m) := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  have h1 := almostPosWalk_extChain b c j false (h + 1) ⟨m, by omega⟩
  simp only [Bool.false_eq_true, ↓reduceIte, hj, Bool.not_false] at h1
  have h2 : extChain b c j ⟨m, by omega⟩ = almostPosChain b c j m := by
    rw [extChain_def, Fin.val_mk, min_eq_left (by omega)]
  rw [h2] at h1; rw [h1]; simp only [extChain_def, altWalkFin_def]
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte]; congr 1; exact min_altWalkFin_sub h m hm1 hmh
  · simp only [hm, ↓reduceIte]; congr 1; exact min_altWalkFin_add h m hm1 hmh

private lemma root_almostPosWalk_even_true (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {q : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q)
    {j : b.support} (hj : c j = true) {m : ℕ} (hm1 : 1 ≤ m) (hmh : m ≤ 2 * q) :
    P.root (almostPosWalk b c true (2 * q + 1) (almostPosChain b c j m) : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c false * longestElement P b) •
        (weylWalk b c true m • P.root (j : ι))) := by
  have heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :=
    ⟨q, by rw [hq]; omega⟩
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wF := (weylCoxeterSystem P b).colorClassProd c false
  have hw0 : longestElement P b = u ^ q := by
    rw [longestElement_eq_bipartiteCoxeterElement_pow P b c heven, hq,
      Nat.mul_div_right _ (by decide)]
  have hcom := longestElement_comm_colorClassProd_of_even b c heven false
  have hinv_sub (a : ℕ) (ha : a ≤ q) : u ^ (q - a) = longestElement P b * (u⁻¹) ^ a := by
    rw [hw0, show u ^ q * (u⁻¹) ^ a = u ^ (q - a) * (u ^ a * (u ^ a)⁻¹) by
      rw [← inv_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha], mul_inv_cancel, mul_one]
  rw [← hq, almostPosWalk_true_almostPosChain_of_eq b c hj hm1 (hq ▸ hmh), hq]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, rfl⟩
  · have hm_eq : m = 2 * (r - 1) + 2 := by omega
    rw [hm_eq]
    have hev : Even (2 * (r - 1) + 2) := ⟨r, by omega⟩
    have hmr : 2 * q + 2 - (2 * (r - 1) + 2) = 2 * (q - r) + 2 := by omega
    simp only [hev, ↓reduceIte, hmr]
    rw [(coe_almostPosChain b c j (by omega) (by rw [hq]; omega)).right, hj,
      ← P.weylGroup_apply_root, weylWalk_true_two_mul_add_two, weylWalk_true_two_mul_add_two,
      hinv_sub r (by omega), ← mul_assoc, ← hcom, mul_assoc (longestElement P b) wF, mul_smul,
      show r = (r - 1) + 1 by omega, root_colorClassProd_inv_pow_of_true b c hj (r - 1),
      smul_neg, ← mul_smul, ← mul_smul (longestElement P b * wF),
      ← mul_assoc (longestElement P b * wF), mul_assoc (longestElement P b) wF wF,
      CoxeterSystem.colorClassProd_mul_self, mul_one, show r - 1 + 1 - 1 = r - 1 by omega]
  · have hodd : ¬ Even (2 * r + 1) := by simp
    have hmr : 2 * q - (2 * r + 1) = 2 * (q - (r + 1)) + 1 := by omega
    simp only [hodd, ↓reduceIte, hmr]
    rw [(coe_almostPosChain b c j (by omega) (by rw [hq]; omega)).right, hj,
      ← P.weylGroup_apply_root, weylWalk_true_two_mul_add_one, weylWalk_true_two_mul_add_one,
      hinv_sub (r + 1) (by omega), mul_smul, inv_pow_succ_smul_of_true b c hj r, smul_neg,
      ← mul_smul (longestElement P b), ← mul_assoc (longestElement P b) wF, hcom, mul_smul]

private lemma root_almostPosWalk_even_false_even (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {q : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q)
    {j : b.support} (hj : c j = false) {r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    P.root (almostPosChain b c j (2 * q - (2 * (r - 1) + 2)) : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c false * longestElement P b) •
        (weylWalk b c false (2 * (r - 1) + 2) • P.root (j : ι))) := by
  have heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :=
    ⟨q, by rw [hq]; omega⟩
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wT := (weylCoxeterSystem P b).colorClassProd c true
  set wF := (weylCoxeterSystem P b).colorClassProd c false
  have hw0 : longestElement P b = u ^ q := by
    rw [longestElement_eq_bipartiteCoxeterElement_pow P b c heven, hq,
      Nat.mul_div_right _ (by decide)]
  have hcom (x : Bool) := longestElement_comm_colorClassProd_of_even b c heven x
  by_cases hrq_eq : r = q
  · have h1 : (wF * longestElement P b) * (wT * (u⁻¹) ^ (q - 1)) = 1 := by
      calc
        (wF * longestElement P b) * (wT * (u⁻¹) ^ (q - 1))
            = wF * (longestElement P b * wT) * (u⁻¹) ^ (q - 1) := by
              rw [← mul_assoc wF (longestElement P b), ← mul_assoc]
        _ = (wF * wT) * longestElement P b * (u⁻¹) ^ (q - 1) := by
              rw [hcom true, ← mul_assoc wF wT]
        _ = u⁻¹ * (u ^ q * (u⁻¹) ^ (q - 1)) := by rw [← bipartiteInv_eq, hw0, mul_assoc]
        _ = u⁻¹ * (u * (u ^ (q - 1) * (u⁻¹) ^ (q - 1))) := by
          have hq_succ : q = (q - 1) + 1 := by omega
          conv_lhs => rhs; lhs; rw [hq_succ]
          rw [pow_succ', mul_assoc]
        _ = 1 := by rw [inv_pow, mul_inv_cancel, mul_one, inv_mul_cancel]
    rw [show 2 * q - (2 * (r - 1) + 2) = 0 by omega, almostPosChain_zero,
      coe_almostPosNegativeSimple, P.root_reflectionPerm, P.reflection_apply_self,
      weylWalk_false_two_mul_add_two, hrq_eq, ← mul_smul, h1, one_smul]
  · have hpow_sub := inv_pow_sub_eq_longestElement_mul_pow b c hq (by omega : r + 1 ≤ q)
    have h_pow : u ^ r • P.root (j : ι) = -((wT * (u⁻¹) ^ (r - 1)) • P.root (j : ι)) := by
      rw [show r = (r - 1) + 1 by omega]
      exact pow_succ_smul_of_false b c hj (r - 1)
    rw [show 2 * q - (2 * (r - 1) + 2) = 2 * (q - (r + 1)) + 2 by omega,
      (coe_almostPosChain b c j (by omega) (by rw [hq]; omega)).right, hj,
      ← P.weylGroup_apply_root, weylWalk_false_two_mul_add_two, weylWalk_false_two_mul_add_two,
      hpow_sub, ← mul_assoc, ← hcom true, mul_assoc (longestElement P b),
      pow_succ' u r, ← mul_assoc wT u, colorClassProd_true_mul_bipartite b c,
      ← mul_assoc (longestElement P b) wF, hcom false, mul_assoc wF (longestElement P b),
      ← mul_assoc wF (longestElement P b), mul_smul (wF * longestElement P b), h_pow, smul_neg]

private lemma root_almostPosWalk_even_false (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {q : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q)
    {j : b.support} (hj : c j = false) {m : ℕ} (hm1 : 1 ≤ m) (hmh : m ≤ 2 * q) :
    P.root (almostPosWalk b c true (2 * q + 1) (almostPosChain b c j m) : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c false * longestElement P b) •
        (weylWalk b c false m • P.root (j : ι))) := by
  have heven : Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :=
    ⟨q, by rw [hq]; omega⟩
  rw [← hq, almostPosWalk_true_almostPosChain_of_ne b c hj hm1 (hq ▸ hmh), hq]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, rfl⟩
  · have hm_eq : m = 2 * (r - 1) + 2 := by omega
    rw [hm_eq]
    have hev : Even (2 * (r - 1) + 2) := ⟨r, by omega⟩
    simp only [hev, ↓reduceIte]
    exact root_almostPosWalk_even_false_even b c hq hj (by omega) (by omega)
  · have hodd : ¬ Even (2 * r + 1) := by simp
    simp only [hodd, ↓reduceIte]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [show 2 * q + 2 - (2 * 0 + 1) = 2 * q + 1 by omega, ← hq,
        almostPosChain_orderOf_add_one, coe_almostPosNegativeSimple, P.root_reflectionPerm,
        P.reflection_apply_self, show 2 * 0 + 1 = 1 by omega, weylWalk_one, one_smul, mul_smul,
        show longestElement P b • P.root (j : ι) = -P.root (oppositionPerm P b j : ι) by
          rw [coe_oppositionPerm]; exact neg_eq_iff_eq_neg.mp (root_opposition P b j).symm]
      have hcol : c (oppositionPerm P b j) = false := by
        rw [coloring_oppositionPerm_of_even P b c heven, hj]
      rw [smul_neg, P.weylGroup_apply_root, weylGroupToPerm_colorClassProd_self P b c false hcol,
        root_neg_index, neg_neg]
    · have hm_eq : 2 * r + 1 = 2 * ((r - 1) + 1) + 1 := by omega
      rw [hm_eq, show 2 * q + 2 - (2 * ((r - 1) + 1) + 1) = 2 * (q - r) + 1 by omega,
        (coe_almostPosChain b c j (by omega) (by rw [hq]; omega)).right, hj,
        ← P.weylGroup_apply_root, weylWalk_false_two_mul_add_one, weylWalk_false_two_mul_add_one,
        ← mul_smul, show r = (r - 1) + 1 by omega]
      exact root_almostPosWalk_even_false_odd_step b c hq hj (by omega)

private lemma root_almostPosWalk_odd_true_even (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {q : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q + 1)
    {j : b.support} (hj : c j = true) {r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    P.root (almostPosChain b c j (2 * q + 1 + 2 - (2 * (r - 1) + 2)) : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c true * longestElement P b) •
        (weylWalk b c true (2 * (r - 1) + 2) • P.root (j : ι))) := by
  have hodd_ord : Odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) := ⟨q, hq⟩
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wT := (weylCoxeterSystem P b).colorClassProd c true
  set wF := (weylCoxeterSystem P b).colorClassProd c false
  have hw0 := colorClassProd_true_mul_longestElement_of_odd b c hq
  have hu : u ^ (2 * q + 1) = 1 := by rw [← hq, pow_orderOf_eq_one]
  have hu_pow : (u⁻¹) ^ q = u ^ (q + 1) := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, show q + (q + 1) = 2 * q + 1 by omega, hu])
  have hw_eq : u ^ q * u * (wF * u ^ (r - 1)) = u ^ (q - (r - 1)) * wT := by
    calc
      u ^ q * u * (wF * u ^ (r - 1)) = u ^ q * wT * (wF * wF) * u ^ (r - 1) := by
        conv_lhs =>
          lhs; rhs; rw [show u = wT * wF from CoxeterSystem.bipartiteCoxeterElement_def _ c]
        simp only [mul_assoc]
      _ = u ^ q * (wT * u ^ (r - 1)) := by
        rw [CoxeterSystem.colorClassProd_mul_self, mul_one, mul_assoc (u ^ q) wT]
      _ = u ^ q * ((u⁻¹) ^ (r - 1) * wT) := by
        have hs :=
          (weylCoxeterSystem P b).semiconjBy_colorClassProd_bipartiteCoxeterElement c true
        rw [(hs.pow_right (r - 1)).eq]
      _ = u ^ (q - (r - 1)) * wT := by
        rw [← mul_assoc, inv_pow, show u ^ q * (u ^ (r - 1))⁻¹ =
          u ^ (q - (r - 1)) * (u ^ (r - 1) * (u ^ (r - 1))⁻¹) by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)], mul_inv_cancel, mul_one]
  have hT : wT • P.root (j : ι) = -P.root (j : ι) := by
    rw [P.weylGroup_apply_root, weylGroupToPerm_colorClassProd_self P b c true hj, P.root_neg_index]
  rw [show 2 * q + 1 + 2 - (2 * (r - 1) + 2) = 2 * (q - (r - 1)) + 1 by omega,
    (coe_almostPosChain b c j (by omega) (by rw [hq]; omega)).right, hj,
    ← P.weylGroup_apply_root, weylWalk_true_two_mul_add_one, weylWalk_true_two_mul_add_two,
    ← mul_smul, hw0, hu_pow, pow_succ u q, hw_eq, mul_smul, hT, smul_neg, neg_neg]

private lemma root_almostPosWalk_odd_true (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {q : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q + 1)
    {j : b.support} (hj : c j = true) {m : ℕ} (hm1 : 1 ≤ m) (hmh : m ≤ 2 * q + 1) :
    P.root (almostPosWalk b c true (2 * q + 2) (almostPosChain b c j m) : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c true * longestElement P b) •
        (weylWalk b c true m • P.root (j : ι))) := by
  have hodd_ord : Odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) := ⟨q, hq⟩
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wT := (weylCoxeterSystem P b).colorClassProd c true
  set wF := (weylCoxeterSystem P b).colorClassProd c false
  have hw0 := colorClassProd_true_mul_longestElement_of_odd b c hq
  rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, ← hq,
    almostPosWalk_true_almostPosChain_of_eq b c hj hm1 (hq ▸ hmh), hq]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, rfl⟩
  · have hm_eq : m = 2 * (r - 1) + 2 := by omega
    rw [hm_eq]
    have hev : Even (2 * (r - 1) + 2) := ⟨r, by omega⟩
    simp only [hev, ↓reduceIte]
    exact root_almostPosWalk_odd_true_even b c hq hj (by omega) (by omega)
  · have hodd : ¬ Even (2 * r + 1) := by simp
    simp only [hodd, ↓reduceIte]
    by_cases hrq : r = q
    · rw [show 2 * q + 1 - (2 * r + 1) = 0 by omega, almostPosChain_zero,
        coe_almostPosNegativeSimple, P.root_reflectionPerm, P.reflection_apply_self,
        weylWalk_true_two_mul_add_one, hrq, ← mul_smul, hw0, inv_pow, inv_mul_cancel, one_smul]
    · have hsub_inv : (u⁻¹) ^ (q - r) = (u⁻¹) ^ q * u ^ r := by
        simpa only [inv_pow] using inv_pow_sub u (by omega : r ≤ q)
      have h_inv : ((u⁻¹) ^ (q - r)) • P.root (j : ι) =
          -((wF * u ^ (q - r - 1)) • P.root (j : ι)) := by
        rw [show q - r = (q - r - 1) + 1 by omega]
        exact inv_pow_succ_smul_of_true b c hj (q - r - 1)
      rw [show 2 * q + 1 - (2 * r + 1) = 2 * (q - r - 1) + 2 by omega,
        (coe_almostPosChain b c j (by omega) (by rw [hq]; omega)).right, hj,
        ← P.weylGroup_apply_root, weylWalk_true_two_mul_add_two, weylWalk_true_two_mul_add_one,
        hw0, ← mul_smul, ← hsub_inv, h_inv, neg_neg]

private lemma root_almostPosWalk_odd_false (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {q : ℕ}
    (hq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * q + 1)
    {j : b.support} (hj : c j = false) {m : ℕ} (hm1 : 1 ≤ m) (hmh : m ≤ 2 * q + 1) :
    P.root (almostPosWalk b c true (2 * q + 2) (almostPosChain b c j m) : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c true * longestElement P b) •
        (weylWalk b c false m • P.root (j : ι))) := by
  have hodd_ord : Odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) := ⟨q, hq⟩
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wT := (weylCoxeterSystem P b).colorClassProd c true
  have hw0 := colorClassProd_true_mul_longestElement_of_odd b c hq
  have hu : u ^ (2 * q + 1) = 1 := by rw [← hq, pow_orderOf_eq_one]
  rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, ← hq,
    almostPosWalk_true_almostPosChain_of_ne b c hj hm1 (hq ▸ hmh), hq]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, rfl⟩
  · have hm_eq : m = 2 * (r - 1) + 2 := by omega
    rw [hm_eq]
    have hev : Even (2 * (r - 1) + 2) := ⟨r, by omega⟩
    simp only [hev, ↓reduceIte]
    rw [show 2 * q + 1 - (2 * (r - 1) + 2) = 2 * (q - r) + 1 by omega,
      (coe_almostPosChain b c j (by omega) (by rw [hq]; omega)).right, hj,
      ← P.weylGroup_apply_root, weylWalk_false_two_mul_add_one, weylWalk_false_two_mul_add_two,
      ← mul_smul, hw0, ← mul_assoc]
    simpa [show q - r + (r - 1 + 1) = q by omega] using
      (root_inv_pow_mul_colorClassProd_true_inv_pow b c hj (q - r) (r - 1)).symm
  · have hodd : ¬ Even (2 * r + 1) := by simp
    simp only [hodd, ↓reduceIte]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [show 2 * q + 1 + 2 - (2 * 0 + 1) = 2 * q + 2 by omega,
        show 2 * q + 2 = (2 * q + 1) + 1 by omega, ← hq,
        almostPosChain_orderOf_add_one, coe_almostPosNegativeSimple, P.root_reflectionPerm,
        P.reflection_apply_self, show 2 * 0 + 1 = 1 by omega, weylWalk_one, one_smul, mul_smul,
        show longestElement P b • P.root (j : ι) = -P.root (oppositionPerm P b j : ι) by
          rw [coe_oppositionPerm]; exact neg_eq_iff_eq_neg.mp (root_opposition P b j).symm]
      have hcol : c (oppositionPerm P b j) = true := by
        rw [coloring_oppositionPerm_of_odd P b c hodd_ord, hj]; rfl
      rw [smul_neg, P.weylGroup_apply_root, weylGroupToPerm_colorClassProd_self P b c true hcol,
        root_neg_index, neg_neg]
    · have hm_eq : 2 * r + 1 = 2 * ((r - 1) + 1) + 1 := by omega
      have hu_inv : (u⁻¹) ^ (q + (r - 1 + 1)) = u ^ ((q - r) + 1) := by
        have hsum : q + (r - 1 + 1) + ((q - r) + 1) = 2 * q + 1 := by omega
        rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, hsum, hu]
      rw [hm_eq, show 2 * q + 1 + 2 - (2 * ((r - 1) + 1) + 1) = 2 * (q - r) + 2 by omega,
        (coe_almostPosChain b c j (by omega) (by rw [hq]; omega)).right, hj,
        ← P.weylGroup_apply_root, weylWalk_false_two_mul_add_two, weylWalk_false_two_mul_add_one,
        ← mul_smul, hw0, ← pow_add, hu_inv, pow_succ_smul_of_false b c hj (q - r), neg_neg]

private lemma root_almostPosWalk_orderOf_add_one_true (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (β : b.almostPosRoots)
    (hβ : b.IsPos (β : ι)) :
    P.root (almostPosWalk b c true (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1)
        β : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c
          (!(altBool true (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)))) *
          longestElement P b) • P.root (β : ι)) := by
  set h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  obtain ⟨j, m, hm, rfl⟩ := exists_almostPosChain_eq b c β
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, almostPosChain_zero] at hβ
    exact not_isPos_almostPosNegativeSimple b j hβ
  have hmh : m ≤ h := by
    by_contra hlt
    have hm1' : m = h + 1 := by omega
    rw [hm1', almostPosChain_orderOf_add_one] at hβ
    exact not_isPos_almostPosNegativeSimple b (oppositionPerm P b j) hβ
  rw [(coe_almostPosChain b c j hm1 hmh).right, ← P.weylGroup_apply_root]
  rcases Nat.even_or_odd h with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq2 : h = 2 * q := by omega
    have halt : (!altBool true h) = false := by
      have ha : altBool true h = true := (altBool_eq_iff_even _ _).mpr ⟨q, hq⟩
      rw [ha]; rfl
    rw [halt, hq2]
    cases hcj : c j
    · simpa [hcj] using root_almostPosWalk_even_false b c hq2 hcj hm1 (hq2 ▸ hmh)
    · simpa [hcj] using root_almostPosWalk_even_true b c hq2 hcj hm1 (hq2 ▸ hmh)
  · have halt : (!altBool true h) = true := by
      have ha : altBool true h = false := by
        rw [← Bool.not_true, Bool.eq_not_iff, ne_eq, altBool_eq_iff_even]
        exact Nat.not_even_iff_odd.mpr ⟨q, hq⟩
      rw [ha]; rfl
    rw [halt, hq]
    cases hcj : c j
    · simpa [hcj] using root_almostPosWalk_odd_false b c hq hcj hm1 (hq ▸ hmh)
    · simpa [hcj] using root_almostPosWalk_odd_true b c hq hcj hm1 (hq ▸ hmh)

/-- On positive roots `β`, the `(h + 1)`-step walk `almostPosWalk b c x (h + 1)` acts by
`-(colorClassProd c (!(altBool x h)) * longestElement P b)`. -/
theorem root_almostPosWalk_orderOf_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (β : b.almostPosRoots)
    (hβ : b.IsPos (β : ι)) :
    P.root (almostPosWalk b c x (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1)
        β : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c
          (!(altBool x (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)))) *
          longestElement P b) • P.root (β : ι)) := by
  cases x
  · let c' := (coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c
    have hord : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c') =
        orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) := by
      rw [(weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot, orderOf_inv]
    have h := root_almostPosWalk_orderOf_add_one_true b c' β hβ
    dsimp only [c'] at h
    rw [almostPosWalk_recolor_boolNot, Bool.not_true, hord,
      (weylCoxeterSystem P b).colorClassProd_recolorOfEquiv_boolNot, Bool.not_not] at h
    rw [h]
    congr 3
    rw [show false = !true from rfl, altBool_not, Bool.not_not]
  · exact root_almostPosWalk_orderOf_add_one_true b c β hβ

/-- The `(h + 1)`-step walk starting at `c i` maps the `i`-th root coefficient of any `β` to the
`oppositionPerm P b i`-th root coefficient. -/
theorem rootCoefficients_almostPosWalk_orderOf_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) (β : b.almostPosRoots) :
    b.rootCoefficients
        (almostPosWalk b c (c i)
          (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1) β : ι)
        (oppositionPerm P b i) = b.rootCoefficients (β : ι) i := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  by_cases hpos : b.IsPos (β : ι)
  · have hroot := root_almostPosWalk_orderOf_add_one b c (c i) β hpos
    set z := (!altBool (c i) h)
    have hidx : (almostPosWalk b c (c i) (h + 1) β : ι) =
        P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c z)
          (opposition P b (β : ι)) := by
      apply P.root.injective
      rw [hroot, mul_smul, ← smul_neg, ← root_opposition P b (β : ι), ← P.weylGroup_apply_root]
    have hnz : c (oppositionPerm P b i) ≠ z := by
      rw [color_oppositionPerm_eq_altBool b c i]; simp [z, h]
    rw [hidx, b.rootCoefficients_colorClassProd_of_ne c z hnz, rootCoefficients_opposition]
  · rcases b.mem_almostPosRoots.mp β.property with hp | ⟨k, hk⟩
    · exact absurd hp hpos
    · have hβ : β = b.almostPosNegativeSimple k :=
        Subtype.ext (hk.symm.trans (b.coe_almostPosNegativeSimple k).symm)
      subst hβ
      by_cases hcol : c k = c i
      · rw [← hcol, ← almostPosChain_def, almostPosChain_orderOf_add_one]
        simp only [b.coe_almostPosNegativeSimple, b.rootCoefficients_reflectionPerm_self,
          b.rootCoefficients_coe]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, (oppositionPerm P b).injective.ne hki]
      · have hck : (!c i) = c k := (Bool.eq_not_iff.mpr hcol).symm
        rw [almostPosWalk_succ_left, Equiv.Perm.mul_apply,
          b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ hcol, hck,
          ← almostPosChain_def]
        have hki : k ≠ i := fun heq ↦ hcol (by rw [heq])
        rw [almostPosChain_orderOf, b.coe_almostPosSimple, b.coe_almostPosNegativeSimple,
          b.rootCoefficients_reflectionPerm_self, b.rootCoefficients_coe, b.rootCoefficients_coe]
        simp [hki, (oppositionPerm P b).injective.ne hki]

/-- If `g ∈ ⟨τ_true, τ_false⟩` sends `-α_i` to `-α_j`, then it identifies the `i`-th root
coefficient of any `β` with the `j`-th root coefficient of `g β`. -/
private lemma rootCoefficients_apply_eq_of_walk_period (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support)
    (hgj : almostPosWalk b c (c i) (2 * orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
      + 3) (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple j)
    (β : b.almostPosRoots) :
    b.rootCoefficients (almostPosWalk b c (c i)
      (2 * orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 3) β : ι) j =
      b.rootCoefficients (β : ι) i := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  have hlength : 2 * h + 4 = 2 * (h + 2) := by omega
  have hper : almostPosWalk b c (c i) (2 * h + 4) = 1 := by
    rw [hlength, ← almostPosWalk_two_mul]
    exact bipartiteAlmostPosReflection_pow_orderOf_add_two_eq_one b c (c i)
  have hsucc : b.bipartiteAlmostPosReflection c (altBool (c i) (2 * h + 3)) *
      almostPosWalk b c (c i) (2 * h + 3) = 1 := by
    simpa only [almostPosWalk_succ b c (c i) (2 * h + 3)] using hper
  have hwalk_eq : almostPosWalk b c (c i) (2 * h + 3) =
      b.bipartiteAlmostPosReflection c (!(c i)) := by
    have halt : altBool (c i) (2 * h + 3) = !(c i) := by
      rw [Bool.eq_not_iff, ne_eq, altBool_eq_iff_even]
      intro ⟨k, hk⟩; omega
    rw [halt] at hsucc
    simpa [← mul_assoc, Equiv.Perm.ext_iff] using
      congrArg (b.bipartiteAlmostPosReflection c (!(c i)) * ·) hsucc
  rw [hwalk_eq] at hgj ⊢
  rw [b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ (by simp)] at hgj
  obtain rfl := almostPosNegativeSimple_injective b hgj
  exact b.rootCoefficients_bipartiteAlmostPosReflection_of_ne c (by simp) β

theorem rootCoefficients_apply_eq_of_mem_closure (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support)
    {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (hgj : g (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple j)
    (β : b.almostPosRoots) :
    b.rootCoefficients (g β : ι) j = b.rootCoefficients (β : ι) i := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  obtain ⟨m, hm, rfl⟩ := exists_almostPosWalk_eq_of_mem_closure b c (c i) hg
  have hext : almostPosWalk b c (c i) m (b.almostPosNegativeSimple i) =
      almostPosChain b c i (min m (2 * (h + 2) - 1 - m)) := by
    have h1 := almostPosWalk_extChain b c i true m 0
    have hev0 : true = decide (Even 0) := (decide_eq_true ⟨0, rfl⟩).symm
    simp only [extChain_def, altWalkFin_def] at h1
    rw [Fin.val_zero, zero_add] at h1
    simp only [↓reduceIte, hev0] at h1
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hm] at h1
    simpa [almostPosChain_zero] using h1
  set d := min m (2 * (h + 2) - 1 - m)
  have hd_le : d ≤ h + 1 := by omega
  have hnot_pos : ¬ b.IsPos (almostPosChain b c i d : ι) := by
    rw [← hext, hgj]; exact not_isPos_almostPosNegativeSimple b j
  have hd_cases : d = 0 ∨ d = h + 1 := by
    by_contra hne
    exact hnot_pos (coe_almostPosChain b c i (by omega) (by omega)).left
  rcases hd_cases with hd0 | hdh
  · have hm0 : m = 0 ∨ m = 2 * h + 3 := by omega
    rcases hm0 with rfl | rfl
    · simp only [almostPosWalk_zero, Equiv.Perm.one_apply] at hgj ⊢
      obtain rfl := almostPosNegativeSimple_injective b hgj
      rfl
    · exact rootCoefficients_apply_eq_of_walk_period b c i j hgj β
  · have hm_eq : m = h + 1 ∨ m = h + 2 := by omega
    rcases hm_eq with rfl | rfl
    · rw [← almostPosChain_def, almostPosChain_orderOf_add_one] at hgj
      obtain rfl := almostPosNegativeSimple_injective b hgj
      exact rootCoefficients_almostPosWalk_orderOf_add_one b c i β
    · have halt : altBool (c i) (h + 1) = !(c (oppositionPerm P b i)) := by
        rw [altBool_succ, color_oppositionPerm_eq_altBool b c i]
      rw [almostPosWalk_succ, halt, Equiv.Perm.mul_apply] at hgj ⊢
      have h1 : almostPosWalk b c (c i) (h + 1) (b.almostPosNegativeSimple i) =
          b.almostPosNegativeSimple (oppositionPerm P b i) := by
        rw [← almostPosChain_def, almostPosChain_orderOf_add_one]
      rw [h1, b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ (by simp)] at hgj
      obtain rfl := almostPosNegativeSimple_injective b hgj
      rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_ne c (by simp)]
      exact rootCoefficients_almostPosWalk_orderOf_add_one b c i β

end WalkAction

end Duality

end RootPairing.Base
