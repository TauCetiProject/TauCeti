/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.BaseExists
public import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Indecomposable roots of a finite crystallographic root pairing

Let `P` be a finite crystallographic root pairing over an ordered field, not necessarily reduced,
and `f` a linear form on the weight space that vanishes at no root. The *positive* roots are the
roots on which `f` is positive, and Mathlib's `IsAddIndecomposable.baseOf P.root f` is the set of
the positive roots that are not a sum of two positive roots. Mathlib's `RootPairing.Base` exists
only for reduced root pairings, so this file proves the usual properties of simple roots directly
for the indecomposable roots.

## Main results

* `RootPairing.isIndivisible_of_mem_baseOf`: an indecomposable root is not twice a root.
* `RootPairing.pos_of_root_eq_smul_add_smul`: for an indecomposable root `a` and a positive root `b`
  not proportional to `a`, every root `q b + r a` with `q > 0` is positive.
* `RootPairing.exists_mem_baseOf_pairing_pos`: every positive root pairs positively with the coroot
  of some indecomposable root.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitres 4 à 6, Ch. VI, §1.3, Proposition 8 and
  §1.6, Proposition 17 and Corollaire 1.
-/

public section

open Function IsAddIndecomposable Module Set
open scoped Module

namespace RootPairing

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  {f : Dual R M}

/-- An indecomposable root is indivisible. -/
theorem isIndivisible_of_mem_baseOf {a : ι} (ha : a ∈ baseOf P.root (f : M →+ R)) :
    P.IsIndivisible a := by
  refine isIndivisible_iff.mpr fun j hj ↦ ?_
  have hpos : 0 < f (P.root a) := ha.1
  have hj' : 0 < f (P.root j) := by
    rw [hj, map_smul, smul_eq_mul] at hpos
    exact pos_of_mul_pos_right hpos zero_le_two
  rcases ha.2 j hj' j hj' (by rw [hj, two_smul]) with h | h <;> exact P.ne_zero j h

variable [Finite ι] [P.IsCrystallographic]

/-- Let `a` be an indecomposable root and `b` a positive root which is not proportional to `a`. Then
every root of the form `q b + r a` with `q > 0` is positive. -/
theorem pos_of_root_eq_smul_add_smul (hf : ∀ i, f (P.root i) ≠ 0) {a b c : ι}
    (ha : a ∈ baseOf P.root (f : M →+ R)) (hb : 0 < f (P.root b))
    (hab : P.root b ∉ R ∙ P.root a) {q r : R} (hq : 0 < q)
    (hc : P.root c = q • P.root b + r • P.root a) : 0 < f (P.root c) := by
  classical
  -- `h` is the sum of the coordinates at the indecomposable roots other than `a`.
  obtain ⟨g, hg⟩ :=
    LinearIndependent.exists_dual_forall_apply_eq_ite (P.linearIndepOn_root_baseOf' f hf)
  have : Fintype (baseOf P.root (f : M →+ R)) := Fintype.ofFinite _
  let h : Dual R M := ∑ i ∈ Finset.univ.erase ⟨a, ha⟩, g i
  have hh (j : baseOf P.root (f : M →+ R)) : h (P.root j) = if j = ⟨a, ha⟩ then 0 else 1 := by
    simp only [h, LinearMap.sum_apply, hg, Finset.sum_ite_eq']
    by_cases hj : j = ⟨a, ha⟩ <;> simp [hj]
  have hcl (x : M) (hx : x ∈ AddSubmonoid.closure (P.root '' baseOf P.root (f : M →+ R))) :
      0 ≤ h x ∧ (h x = 0 → x ∈ R ∙ P.root a) := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [hh ⟨j, hj⟩]
      split_ifs with hja
      · obtain rfl : j = a := congr_arg Subtype.val hja
        exact ⟨le_rfl, fun _ ↦ Submodule.mem_span_singleton_self _⟩
      · exact ⟨zero_le_one, fun h ↦ absurd h one_ne_zero⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      refine ⟨add_nonneg hx.1 hy.1, fun h0 ↦ ?_⟩
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg_left hx.1 hy.1).mp h0
      exact add_mem (hx.2 h1) (hy.2 h2)
  have hmem (i : ι) (hi : 0 < f (P.root i)) :
      P.root i ∈ AddSubmonoid.closure (P.root '' baseOf P.root (f : M →+ R)) := by
    rw [AddSubmonoid.closure_image_isAddIndecomposable_baseOf]
    exact AddSubmonoid.subset_closure (mem_image_of_mem _ hi)
  have hbpos : 0 < h (P.root b) :=
    (hcl _ (hmem b hb)).1.lt_of_ne' fun h0 ↦ hab ((hcl _ (hmem b hb)).2 h0)
  by_contra hneg
  have hc' := (hcl _ (hmem (P.reflectionPerm c c) (by
    simpa using lt_of_le_of_ne (not_lt.mp hneg) (hf c)))).1
  rw [root_reflectionPerm, reflection_apply_self, map_neg, hc, map_add, map_smul, map_smul,
    hh ⟨a, ha⟩, ite_eq_left rfl, smul_zero, add_zero, smul_eq_mul] at hc'
  linarith [mul_pos hq hbpos]

/-- Every positive root pairs positively with the coroot of some indecomposable root. -/
theorem exists_mem_baseOf_pairing_pos {b : ι} (hb : 0 < f (P.root b)) :
    ∃ a ∈ baseOf P.root (f : M →+ R), 0 < P.pairing b a := by
  by_contra! hle
  have hsign (a : ι) (h : P.pairing b a ≤ 0) : P.pairing a b ≤ 0 := by
    rw [← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, eq_intCast, Int.cast_nonpos] at h ⊢
    exact (P.pairingIn_le_zero_iff ℤ).mp h
  have hcl (x : M) (hx : x ∈ AddSubmonoid.closure (P.root '' baseOf P.root (f : M →+ R))) :
      P.coroot' b x ≤ 0 := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      simpa using hsign a (hle a ha)
    | zero => simp
    | add x y _ _ hx hy => simpa using add_nonpos hx hy
  have h2 := hcl (P.root b) (by
    rw [AddSubmonoid.closure_image_isAddIndecomposable_baseOf]
    exact AddSubmonoid.subset_closure (mem_image_of_mem _ hb))
  rw [root_coroot'_eq_pairing, pairing_same] at h2
  exact two_pos.not_ge h2

end RootPairing
