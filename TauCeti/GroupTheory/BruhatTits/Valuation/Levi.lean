/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.RootDatum.Levi
public import TauCeti.GroupTheory.BruhatTits.Valuation

/-!
# The valuation of a Levi subgroup

Let `φ` be a valuation of a root datum `D` in a group `G`, and let `v` be a vector of the coroot
space. The functions `φ a` for the roots `a` that vanish on `v` form a valuation of the root datum
`D.levi v` of the Levi subgroup `M_v`, with the same filtration subgroups and the same value sets.
So the results on valued root data apply to `M_v`.

## Main definitions

* `TauCeti.BruhatTits.Valuation.levi`: the valuation of the root datum of `M_v`.

## Main results

* `TauCeti.BruhatTits.Valuation.filtration_levi`, `TauCeti.BruhatTits.Valuation.valueSet_levi`: its
  filtration subgroups and its value sets are those of `φ`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972), §6.1
  and §6.2.
-/

public section

open scoped Pointwise commutatorElement

namespace TauCeti.BruhatTits.Valuation

variable {ι R M N : Type*} [Field R] [LinearOrder R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} {G : Type*} [Group G] {D : RootDatum P G}

/-- The valuation of the root datum of the Levi subgroup `M_v` given by the functions `φ a` for the
roots `a` that vanish on `v`. -/
def levi (φ : Valuation D) (v : N) : Valuation (D.levi v) where
  toFun i := φ i.val
  three_le_encard_range i := φ.three_le_encard_range i
  min_le_apply_mul i := φ.min_le_apply_mul i
  apply_le_apply_inv i := φ.apply_le_apply_inv i
  apply_eq_top_iff i := φ.apply_eq_top_iff i
  exists_apply_eq_apply_conj_add i m hm := by
    obtain ⟨c, hc⟩ := φ.exists_apply_eq_apply_conj_add i m hm
    have hU : (D.levi v).U ((P.leviPairing v).reflectionPerm i i) =
        D.U (P.reflectionPerm i i) := by simp
    refine ⟨c, fun u hu ↦ ?_⟩
    exact (φ.apply_congr (i := ((P.leviPairing v).reflectionPerm i i : {i // P.root' i v = 0}))
      (u := u) (v := ⟨u, hU.le u.property⟩) (by simp) rfl).trans
      (hc ⟨u, hU.le u.property⟩ (by simpa [Subtype.ext_iff] using hu))
  commutator_mem i j hij k l u w hu hw := by
    refine Subgroup.closure_mono ?_
      (φ.commutator_mem i j (by simpa using hij) k l u w hu hw)
    rintro g ⟨n, p, q, hp, hq, h, hg⟩
    have hn0 : P.root' n v = 0 := by
      have hi := i.property
      have hj := j.property
      simp only [RootPairing.root'] at hi hj ⊢
      simp [h, hi, hj]
    exact ⟨⟨n, hn0⟩, p, q, hp, hq, by simpa using h, hg⟩
  apply_eq_two_smul i j h := φ.apply_eq_two_smul i j (by simpa using h)
  apply_reflectionPerm_left_eq_neg_of_mul_mul_mem_reflectionCoset i u u' u'' h := by
    have hU : (D.levi v).U ((P.leviPairing v).reflectionPerm i i) =
        D.U (P.reflectionPerm i i) := by simp
    exact (φ.apply_congr (i := ((P.leviPairing v).reflectionPerm i i : {i // P.root' i v = 0}))
      (u := u') (v := ⟨u', hU.le u'.property⟩) (by simp) rfl).trans
      (φ.apply_reflectionPerm_left_eq_neg_of_mul_mul_mem_reflectionCoset i u
        ⟨u', hU.le u'.property⟩ ⟨u'', hU.le u''.property⟩ h)

variable (φ : Valuation D) (v : N)

theorem levi_apply (i : {i // P.root' i v = 0}) (u : D.U i) : φ.levi v i u = φ i u :=
  (rfl)

@[simp]
theorem filtration_levi (i : {i // P.root' i v = 0}) (k : ℝ) :
    (φ.levi v).filtration i k = φ.filtration i k := by
  ext g
  rw [mem_filtration_iff, mem_filtration_iff]
  rfl

@[simp]
theorem filtrationGT_levi (i : {i // P.root' i v = 0}) (k : ℝ) :
    (φ.levi v).filtrationGT i k = φ.filtrationGT i k := by
  ext g
  rw [mem_filtrationGT_iff, mem_filtrationGT_iff]
  rfl

@[simp]
theorem valueSet_levi (i : {i // P.root' i v = 0}) : (φ.levi v).valueSet i = φ.valueSet i := by
  ext k
  rw [mem_valueSet_iff, mem_valueSet_iff]
  rfl

end TauCeti.BruhatTits.Valuation
