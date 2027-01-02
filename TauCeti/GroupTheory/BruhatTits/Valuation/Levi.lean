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
`D.leviDatum v` of the Levi subgroup `M_v`, with the same filtration subgroups and the same value
sets. So the results on valued root data apply to `M_v`.

## Main definitions

* `TauCeti.BruhatTits.Valuation.leviValuation`: the valuation of the root datum of `M_v`.

## Main results

* `TauCeti.BruhatTits.Valuation.filtration_leviValuation`,
  `TauCeti.BruhatTits.Valuation.valueSet_leviValuation`: its filtration subgroups and its value sets
  are those of `φ`.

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

/-- The function of `φ` at the opposite of the root of index `i`, formed among the roots that vanish
on `v`, is the function of `φ` at the opposite root. -/
private theorem apply_leviPairing_reflectionPerm_self (φ : Valuation D) {v : N}
    (i : {i // P.root' i v = 0})
    (u : (D.leviDatum v).U ((P.leviPairing v).reflectionPerm i i)) :
    ∃ h : (u : G) ∈ D.U (P.reflectionPerm i i),
      φ ((P.leviPairing v).reflectionPerm i i).val u = φ (P.reflectionPerm i i) ⟨u, h⟩ := by
  have h : ((P.leviPairing v).reflectionPerm i i).val = P.reflectionPerm i i := by simp
  exact ⟨h ▸ u.property, φ.apply_congr h rfl⟩

/-- The valuation of the root datum of the Levi subgroup `M_v` given by the functions `φ a` for the
roots `a` that vanish on `v`. -/
def leviValuation (φ : Valuation D) (v : N) : Valuation (D.leviDatum v) where
  toFun i := φ i.val
  three_le_encard_range i := φ.three_le_encard_range i
  min_le_apply_mul i := φ.min_le_apply_mul i
  apply_le_apply_inv i := φ.apply_le_apply_inv i
  apply_eq_top_iff i := φ.apply_eq_top_iff i
  exists_apply_eq_apply_conj_add i m hm := by
    obtain ⟨c, hc⟩ := φ.exists_apply_eq_apply_conj_add i m hm
    refine ⟨c, fun u hu ↦ ?_⟩
    obtain ⟨h, hφ⟩ := φ.apply_leviPairing_reflectionPerm_self i u
    exact hφ.trans (hc ⟨u, h⟩ (by simpa [Subtype.ext_iff] using hu))
  commutator_mem i j hij k l u w hu hw := by
    refine Subgroup.closure_mono ?_
      (φ.commutator_mem i j (by simpa using hij) k l u w hu hw)
    rintro g ⟨n, p, q, hp, hq, h, hg⟩
    have hn0 : P.root' n v = 0 :=
      RootPairing.root'_eq_zero_of_root_eq_smul_add_smul i.property j.property
        (p := (p : R)) (q := (q : R)) (by simpa only [Nat.cast_smul_eq_nsmul] using h)
    exact ⟨⟨n, hn0⟩, p, q, hp, hq, by simpa using h, hg⟩
  apply_eq_two_smul i j h := φ.apply_eq_two_smul i j (by simpa using h)
  apply_reflectionPerm_left_eq_neg_of_mul_mul_mem_reflectionCoset i u u' u'' h := by
    obtain ⟨hu', hφ⟩ := φ.apply_leviPairing_reflectionPerm_self i u'
    obtain ⟨hu'', -⟩ := φ.apply_leviPairing_reflectionPerm_self i u''
    exact hφ.trans (φ.apply_reflectionPerm_left_eq_neg_of_mul_mul_mem_reflectionCoset i u
      ⟨u', hu'⟩ ⟨u'', hu''⟩ h)

variable (φ : Valuation D) (v : N)

@[simp]
theorem leviValuation_apply (i : {i // P.root' i v = 0}) (u : D.U i) :
    φ.leviValuation v i u = φ i u :=
  (rfl)

@[simp]
theorem filtration_leviValuation (i : {i // P.root' i v = 0}) (k : ℝ) :
    (φ.leviValuation v).filtration i k = φ.filtration i k := by
  ext g
  simp

@[simp]
theorem filtrationGT_leviValuation (i : {i // P.root' i v = 0}) (k : ℝ) :
    (φ.leviValuation v).filtrationGT i k = φ.filtrationGT i k := by
  ext g
  simp

@[simp]
theorem valueSet_leviValuation (i : {i // P.root' i v = 0}) :
    (φ.leviValuation v).valueSet i = φ.valueSet i := by
  ext k
  simp

end TauCeti.BruhatTits.Valuation
