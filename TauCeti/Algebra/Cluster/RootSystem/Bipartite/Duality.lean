/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.Orbit
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite.LongestElement

/-!
# Dihedral duality on almost-positive roots

This file establishes full-walk duality for the bipartite almost-positive reflections `τ_T` and
`τ_F` on a finite crystallographic reduced root system with connected Dynkin diagram and bipartite
Coxeter order `h`.

Specifically:
* Any element `g ∈ ⟨τ_T, τ_F⟩` admits a dihedral normal form `(τ_(!x) * τ_x)^k` or
  `τ_x * (τ_(!x) * τ_x)^k` with `k < h + 2`, hence equals `almostPosWalk b c x m` for some
  `m < 2 * (h + 2)`.
* On positive roots `β`, the `(h + 1)`-step walk `almostPosWalk b c x (h + 1)` sends `P.root β` to
  `-(colorClassProd c (!(altBool x h)) * longestElement P b) • P.root β`.
* Consequently, if `g (-α_i) = -α_j`, then `b.rootCoefficients (g β) j = b.rootCoefficients β i`
  for all `β : b.almostPosRoots`. This coefficient invariance is used to define the compatibility
  degree.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §2–3.
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti
open Bool (altBool altBool_altBool_of_le altBool_eq_iff_even altBool_eq_not_iff_odd altBool_not
  altBool_succ)
open Fin (altWalkFin_def)

/-! ### Full-walk action and root-coefficient invariance -/

section Duality

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]

section WalkAction

variable [DecidableEq ι]

/-- Every element in `⟨τ_true, τ_false⟩` equals `almostPosWalk b c x m` for some
`m < 2 * (h + 2)`. -/
lemma exists_almostPosWalk_eq_of_mem_closure (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (x : Bool)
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
    bipartiteAlmostPosReflection_mul_pow_orderOf_add_two_eq_one b c hconn x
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
  have hwrap : 2 * (h + 2) - (h + 1) + m = h + 3 + m := by omega
  have h1 : (⟨m, by omega⟩ - Fin.ofNat (2 * (h + 2)) (h + 1)).val = h + 3 + m := by
    rw [Fin.val_sub, Fin.val_mk, Fin.val_ofNat, hmod, hwrap]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]; omega

-- On positive roots, opposition intertwines the colour-class actions.
private lemma opposition_bipartiteAlmostPosReflection (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (x : Bool)
    {β γ : b.almostPosRoots} (hβ : b.IsPos (β : ι)) (hγ : (γ : ι) = opposition P b (β : ι)) :
    opposition P b (b.bipartiteAlmostPosReflection c x β : ι) =
      (b.bipartiteAlmostPosReflection c
        (altBool x (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))) γ : ι) := by
  have hpos : b.IsPos (γ : ι) := hγ ▸ isPos_opposition hβ
  apply P.root.injective
  simp only [b.coe_bipartiteAlmostPosReflection_of_isPos c x β hβ, root_opposition]
  rw [b.coe_bipartiteAlmostPosReflection_of_isPos _ _ _ hpos, ← P.weylGroup_apply_root,
    ← P.weylGroup_apply_root, hγ, root_opposition, ← mul_smul,
    longestElement_mul_colorClassProd P b c hconn, mul_smul, smul_neg]

private lemma opposition_almostPosChain (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (i : b.support)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hmh : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    opposition P b (almostPosChain b c i m : ι) =
      (almostPosChain b c i
        (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1 - m) : ι) := by
  set h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  induction m, hm1 using Nat.le_induction with
  | base =>
    rw [Nat.add_sub_cancel, almostPosChain_one, almostPosChain_orderOf b c hconn,
      coe_almostPosSimple, coe_almostPosSimple, coe_oppositionPerm]
  | succ m hm1 ih =>
    have hm : m ≤ h := by omega
    have hprev : h + 1 - m = (h - m) + 1 := by omega
    have hnext : h + 1 - (m + 1) = h - m := by omega
    rw [← bipartiteAlmostPosReflection_almostPosChain,
      opposition_bipartiteAlmostPosReflection b c hconn _
        (isPos_almostPosChain_and_coe_eq b c hconn i hm1 hm).left (ih hm).symm,
      altBool_altBool_of_le _ hm, hprev, bipartiteAlmostPosReflection_almostPosChain_succ, hnext]

-- Both walks select the same neighbour of the reversed chain index.
private lemma almostPosWalk_orderOf_add_one_almostPosChain (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (x : Bool) (i : b.support)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hmh : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    almostPosWalk b c x (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1)
        (almostPosChain b c i m) =
      b.bipartiteAlmostPosReflection c
        (!(altBool x (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))))
        (almostPosChain b c i
          (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1 - m)) := by
  set h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  let t : Fin (2 * (h + 2)) := ⟨m, by omega⟩
  have hstart : periodicAlmostPosChain b c i t = almostPosChain b c i m := by
    have ht : t.val = m := rfl
    rw [periodicAlmostPosChain_def, ht, min_eq_left (by omega)]
  have hwalk := almostPosWalk_periodicAlmostPosChain b c hconn i (x == c i) (h + 1) t
  have hdir : (if (x == c i) then c i else !(c i)) = x := by cases x <;> cases c i <;> rfl
  rw [hdir, hstart, periodicAlmostPosChain_def, altWalkFin_def] at hwalk
  have htest : ((x == c i) = decide (Even t.val)) ↔ x = altBool (c i) m := by
    by_cases he : Even m
    · rw [(altBool_eq_iff_even _ _).mpr he]
      cases x <;> cases c i <;> simp [t, he]
    · rw [(altBool_eq_not_iff_odd _ _).mpr (Nat.not_even_iff_odd.mp he)]
      cases x <;> cases c i <;> simp [t, he]
  have hprev : h + 1 - m = (h - m) + 1 := by omega
  by_cases hx : x = altBool (c i) m
  · rw [ite_eq_left (htest.mpr hx)] at hwalk
    have hnext : h - m + 1 + 1 = h + 2 - m := by omega
    rw [hwalk, min_altWalkFin_add h m hm1 hmh, hx, altBool_altBool_of_le _ hmh, hprev,
      ← altBool_succ, bipartiteAlmostPosReflection_almostPosChain, hnext]
  · have hx' : x = !(altBool (c i) m) := Bool.eq_not_iff.mpr hx
    rw [ite_eq_right (htest.not.mpr hx)] at hwalk
    rw [hwalk, min_altWalkFin_sub h m hm1 hmh, hx', altBool_not, Bool.not_not,
      altBool_altBool_of_le _ hmh, hprev,
      bipartiteAlmostPosReflection_almostPosChain_succ]

/-- On positive roots `β`, the `(h + 1)`-step walk `almostPosWalk b c x (h + 1)` acts by
`-(colorClassProd c (!(altBool x h)) * longestElement P b)`. -/
theorem root_almostPosWalk_orderOf_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (x : Bool) (β : b.almostPosRoots)
    (hβ : b.IsPos (β : ι)) :
    P.root (almostPosWalk b c x (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1)
        β : ι) =
      -(((weylCoxeterSystem P b).colorClassProd c
          (!(altBool x (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)))) *
          longestElement P b) • P.root (β : ι)) := by
  set h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  obtain ⟨i, m, hm, rfl⟩ := exists_almostPosChain_eq b c hconn β
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hzero : m = 0 := by omega
    rw [hzero, almostPosChain_zero] at hβ
    exact not_isPos_almostPosNegativeSimple b i hβ
  have hmh : m ≤ h := by
    by_contra hlt
    have hend : m = h + 1 := by omega
    rw [hend, almostPosChain_orderOf_add_one b c hconn] at hβ
    exact not_isPos_almostPosNegativeSimple b (oppositionPerm P b i) hβ
  have hrev1 : 1 ≤ h + 1 - m := by omega
  have hrevh : h + 1 - m ≤ h := by omega
  have hpos := (isPos_almostPosChain_and_coe_eq b c hconn i hrev1 hrevh).left
  rw [almostPosWalk_orderOf_add_one_almostPosChain b c hconn x i hm1 hmh,
    b.coe_bipartiteAlmostPosReflection_of_isPos _ _ _ hpos, ← P.weylGroup_apply_root,
    ← opposition_almostPosChain b c hconn i hm1 hmh, root_opposition, smul_neg, ← mul_smul]

/-- The `(h + 1)`-step walk starting at `c i` maps the `i`-th root coefficient of any `β` to the
`oppositionPerm P b i`-th root coefficient. -/
theorem rootCoefficients_almostPosWalk_orderOf_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (i : b.support) (β : b.almostPosRoots) :
    b.rootCoefficients
        (almostPosWalk b c (c i)
          (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1) β : ι)
        (oppositionPerm P b i) = b.rootCoefficients (β : ι) i := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  by_cases hpos : b.IsPos (β : ι)
  · have hroot := root_almostPosWalk_orderOf_add_one b c hconn (c i) β hpos
    set z := (!altBool (c i) h)
    have hidx : (almostPosWalk b c (c i) (h + 1) β : ι) =
        P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c z)
          (opposition P b (β : ι)) := by
      apply P.root.injective
      rw [hroot, mul_smul, ← smul_neg, ← root_opposition P b (β : ι), ← P.weylGroup_apply_root]
    have hnz : c (oppositionPerm P b i) ≠ z := by
      rw [color_oppositionPerm_eq_altBool P b c hconn i]; simp [z, h]
    rw [hidx, b.rootCoefficients_colorClassProd_of_ne c z hnz, rootCoefficients_opposition]
  · rcases b.mem_almostPosRoots.mp β.property with hp | ⟨k, hk⟩
    · exact absurd hp hpos
    · have hβ : β = b.almostPosNegativeSimple k :=
        Subtype.ext (hk.symm.trans (b.coe_almostPosNegativeSimple k).symm)
      subst hβ
      by_cases hcol : c k = c i
      · rw [← hcol, ← almostPosChain_def, almostPosChain_orderOf_add_one b c hconn]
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
        rw [almostPosChain_orderOf b c hconn, b.coe_almostPosSimple, b.coe_almostPosNegativeSimple,
          b.rootCoefficients_reflectionPerm_self, b.rootCoefficients_coe, b.rootCoefficients_coe]
        simp [hki, (oppositionPerm P b).injective.ne hki]

private lemma rootCoefficients_apply_eq_of_walk_period (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (i j : b.support)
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
    exact bipartiteAlmostPosReflection_mul_pow_orderOf_add_two_eq_one b c hconn (c i)
  have hsucc : b.bipartiteAlmostPosReflection c (altBool (c i) (2 * h + 3)) *
      almostPosWalk b c (c i) (2 * h + 3) = 1 := by
    simpa only [almostPosWalk_succ b c (c i) (2 * h + 3)] using hper
  have hwalk_eq : almostPosWalk b c (c i) (2 * h + 3) =
      b.bipartiteAlmostPosReflection c (!(c i)) := by
    have halt : altBool (c i) (2 * h + 3) = !(c i) :=
      (altBool_eq_not_iff_odd _ _).mpr ⟨h + 1, by omega⟩
    rw [halt] at hsucc
    simpa [← mul_assoc, Equiv.Perm.ext_iff] using
      congrArg (b.bipartiteAlmostPosReflection c (!(c i)) * ·) hsucc
  rw [hwalk_eq] at hgj ⊢
  rw [b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ (by simp)] at hgj
  obtain rfl := almostPosNegativeSimple_injective b hgj
  exact b.rootCoefficients_bipartiteAlmostPosReflection_of_ne c (by simp) β

/-- For a connected Dynkin diagram, if `g ∈ ⟨τ_true, τ_false⟩` sends `-α_i` to `-α_j`, then it
identifies the `i`-th root coefficient of any `β` with the `j`-th root coefficient of `g β`.
`RootPairing.Base.rootCoefficients_apply_eq_of_mem_closure` drops the connectedness hypothesis. -/
theorem rootCoefficients_apply_eq_of_mem_closure_of_connected (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (i j : b.support)
    {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (hgj : g (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple j)
    (β : b.almostPosRoots) :
    b.rootCoefficients (g β : ι) j = b.rootCoefficients (β : ι) i := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  obtain ⟨m, hm, rfl⟩ := exists_almostPosWalk_eq_of_mem_closure b c hconn (c i) hg
  have hext : almostPosWalk b c (c i) m (b.almostPosNegativeSimple i) =
      almostPosChain b c i (min m (2 * (h + 2) - 1 - m)) := by
    rw [almostPosWalk_almostPosNegativeSimple_eq_periodicAlmostPosChain b c hconn,
      periodicAlmostPosChain_def]
    simp [altWalkFin_def, Nat.mod_eq_of_lt hm, h]
  set d := min m (2 * (h + 2) - 1 - m)
  have hd_le : d ≤ h + 1 := by omega
  have hnot_pos : ¬ b.IsPos (almostPosChain b c i d : ι) := by
    rw [← hext, hgj]; exact not_isPos_almostPosNegativeSimple b j
  have hd_cases : d = 0 ∨ d = h + 1 := by
    by_contra hne
    exact hnot_pos (isPos_almostPosChain_and_coe_eq b c hconn i (by omega) (by omega)).left
  rcases hd_cases with hd0 | hdh
  · have hm0 : m = 0 ∨ m = 2 * h + 3 := by omega
    rcases hm0 with rfl | rfl
    · simp only [almostPosWalk_zero, Equiv.Perm.one_apply] at hgj ⊢
      obtain rfl := almostPosNegativeSimple_injective b hgj
      rfl
    · exact rootCoefficients_apply_eq_of_walk_period b c hconn i j hgj β
  · have hm_eq : m = h + 1 ∨ m = h + 2 := by omega
    rcases hm_eq with rfl | rfl
    · rw [← almostPosChain_def, almostPosChain_orderOf_add_one b c hconn] at hgj
      obtain rfl := almostPosNegativeSimple_injective b hgj
      exact rootCoefficients_almostPosWalk_orderOf_add_one b c hconn i β
    · have halt : altBool (c i) (h + 1) = !(c (oppositionPerm P b i)) := by
        rw [altBool_succ, color_oppositionPerm_eq_altBool P b c hconn i]
      rw [almostPosWalk_succ, halt, Equiv.Perm.mul_apply] at hgj ⊢
      have h1 : almostPosWalk b c (c i) (h + 1) (b.almostPosNegativeSimple i) =
          b.almostPosNegativeSimple (oppositionPerm P b i) := by
        rw [← almostPosChain_def, almostPosChain_orderOf_add_one b c hconn]
      rw [h1, b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ (by simp)] at hgj
      obtain rfl := almostPosNegativeSimple_injective b hgj
      rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_ne c (by simp)]
      exact rootCoefficients_almostPosWalk_orderOf_add_one b c hconn i β

end WalkAction

end Duality

end RootPairing.Base
