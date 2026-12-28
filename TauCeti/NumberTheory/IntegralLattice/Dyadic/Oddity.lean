/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Oddity
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Unimodular
public import TauCeti.NumberTheory.IntegralLattice.Genus
public import TauCeti.NumberTheory.IntegralLattice.JordanSplitting

/-!
# The dyadic oddity of an integral lattice

`TauCeti.IntegralLattice.twoAdicOddity` is the dyadic term of the global oddity formula.
It is computed from any Jordan splitting of the dyadic localization by summing its
constituent oddities and adding four for each constituent of odd scale exponent with
negative sign. Invariance of `TauCeti.TwoAdicSymbol.totalOddity` under sign walking and
oddity fusion makes the result independent of the splitting and invariant under local
integral isometry, hence under genus.

For a lattice of odd determinant this is the norm of any integral characteristic vector
modulo eight. For `⟨2 ^ i * u⟩` with odd `u`, it is `u` plus the antisquare correction.
In particular, `⟨6⟩` has oddity seven: its unimodular rescaling has oddity three, and its
negative sign at scale two contributes four.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*,
  Chapter 15, §7.7 (the oddity condition).
* D. Allcock, I. Gal and A. Mark, *The Conway–Sloane calculus for 2-adic lattices*,
  §3 (oddity and antisquares).
-/

public section

namespace TauCeti.IntegralLattice

open Module

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

open Classical in
/-- The dyadic oddity modulo eight of an integral lattice, computed from a Jordan splitting
of its dyadic localization. Such a splitting exists for every nondegenerate lattice.
If there is no splitting, the value is zero. -/
noncomputable def twoAdicOddity (L : IntegralLattice V) : ZMod 8 :=
  if h : ∃ N, (L.localIntegralForm 2).IsJordanSplitting 2 N then
    (h.choose_spec.twoAdicSymbol (L.isSymm_localIntegralForm 2)).totalOddity
  else 0

/-- The dyadic oddity can be computed using any Jordan splitting of the localization. -/
theorem twoAdicOddity_eq {L : IntegralLattice V}
    {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N) :
    L.twoAdicOddity = (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).totalOddity := by
  have h : ∃ N, (L.localIntegralForm 2).IsJordanSplitting 2 N := ⟨N, hN⟩
  rw [twoAdicOddity, dite_eq_left h]
  exact TwoAdicSymbol.totalOddity_eq_of_eqvGen_move
    ((h.choose_spec.equivalent_iff_eqvGen_move _ hN _).mp (.refl _))

/-- Isometric dyadic localizations have equal oddities. -/
theorem twoAdicOddity_eq_of_equivalent {L : IntegralLattice V} {M : IntegralLattice W}
    (h : (L.localIntegralForm 2).Equivalent (M.localIntegralForm 2)) :
    L.twoAdicOddity = M.twoAdicOddity := by
  obtain ⟨e⟩ := h
  by_cases hL : ∃ N, (L.localIntegralForm 2).IsJordanSplitting 2 N
  · obtain ⟨N, hN⟩ := hL
    rw [twoAdicOddity_eq hN, twoAdicOddity_eq (hN.map_isometryEquiv e)]
    exact TwoAdicSymbol.totalOddity_eq_of_eqvGen_move
      ((hN.equivalent_iff_eqvGen_move _ _ _).mp ⟨e⟩)
  · have hM : ¬∃ N, (M.localIntegralForm 2).IsJordanSplitting 2 N := fun ⟨N, hN⟩ ↦
      hL ⟨_, hN.map_isometryEquiv e.symm⟩
    rw [twoAdicOddity, twoAdicOddity, dite_eq_right hL, dite_eq_right hM]

/-- The dyadic oddity is a genus invariant. -/
theorem SameGenus.twoAdicOddity_eq {L : IntegralLattice V} {M : IntegralLattice W}
    (h : L.SameGenus M) : L.twoAdicOddity = M.twoAdicOddity :=
  twoAdicOddity_eq_of_equivalent (h.localIntegralForm_equivalent 2)

/-- For odd determinant, the dyadic oddity is the norm of any integral characteristic vector
modulo eight. This statement does not require global unimodularity. -/
theorem twoAdicOddity_eq_integralNorm_of_isUnit_determinant {L : IntegralLattice V}
    (hdet : IsUnit (L.determinant : ℤ_[2])) {w : L} (hw : L.IsCharacteristicVector w) :
    L.twoAdicOddity = (L.integralNorm w : ZMod 8) := by
  have hd : L.determinant ≠ 0 := fun h0 ↦ hdet.ne_zero (by simp [h0])
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm 2
    (L.determinant_ne_zero_iff.mp hd)
  rw [twoAdicOddity_eq hN, TwoAdicSymbol.totalOddity_eq_of_ranks_eq_single
    (twoAdicSymbol_ranks_of_isUnit_determinant hdet hN),
    twoAdicSymbol_oddity_of_isUnit_determinant hdet hN hw]
  simp

/-- An even lattice of odd determinant has dyadic oddity zero. Evenness alone does not
suffice when the determinant is even. -/
theorem IsEven.twoAdicOddity_eq_zero_of_isUnit_determinant {L : IntegralLattice V}
    (hL : L.IsEven) (hdet : IsUnit (L.determinant : ℤ_[2])) : L.twoAdicOddity = 0 := by
  rw [twoAdicOddity_eq_integralNorm_of_isUnit_determinant hdet
    ((L.isEven_iff_isCharacteristicVector_zero).mp hL), integralNorm_zero, Int.cast_zero]

/-- The dyadic oddity of `⟨2 ^ i * u⟩` for odd `u`. The extra four occurs exactly at
odd exponent when the unit coefficient has negative `χ₈` sign. -/
theorem twoAdicOddity_rankOne_pow_mul (i : ℕ) {u : ℤ} (hu : ¬(2 : ℤ) ∣ u) :
    (rankOne (2 ^ i * u)).twoAdicOddity = (u : ZMod 8) +
      if Odd i ∧ ZMod.χ₈ (u : ZMod 8) = -1 then 4 else 0 := by
  have hmod : ((rankOne (2 ^ i * u)).localIntegralForm 2).IsModular ((2 : ℤ_[2]) ^ i) := by
    simpa only [Nat.cast_ofNat] using isModular_localIntegralForm_rankOne_pow_mul 2 i hu
  let hN := hmod.isJordanSplitting
  let L := rankOne (2 ^ i * u)
  let w := rankOneCarrierEquiv (2 ^ i * u) 1
  let v : L.LocalCarrier 2 := (1 : ℤ_[2]) ⊗ₜ[ℤ] w
  have hv : v ∈ (if i = i then ⊤ else ⊥ : Submodule ℤ_[2] (L.LocalCarrier 2)) := by simp
  have hr : finrank ℤ_[2] ↥(if i = i then ⊤ else ⊥ :
      Submodule ℤ_[2] (L.LocalCarrier 2)) = 1 := by
    rw [ite_eq_left rfl, finrank_top, Module.finrank_baseChange, finrank_rankOne]
  have hvv : L.localIntegralForm 2 v v = 2 ^ i * (u : ℤ_[2]) := by
    simp [v, w, L]
  have ho := hN.constituentOddity_eq_of_apply_self (L.isSymm_localIntegralForm 2)
    hr hv (PadicInt.isUnit_intCast_iff.mpr hu) hvv
  have hs := hN.constituentSign_eq_χ₈_constituentOddity (L.isSymm_localIntegralForm 2) hr
  have hranks : (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).ranks =
      Finsupp.single i 1 := by
    rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile,
      LinearMap.BilinForm.IsJordanSplitting.dyadicJordanProfile_ranks,
      hmod.ranks_isJordanSplitting, Module.finrank_baseChange, finrank_rankOne]
  rw [twoAdicOddity_eq hN, TwoAdicSymbol.totalOddity_eq_of_ranks_eq_single hranks,
    LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_oddity,
    LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_sign]
  simp only [LinearMap.BilinForm.IsJordanSplitting.constituentSignBool_eq_true_iff,
    hs, ho, map_intCast]

/-- The dyadic oddity of `⟨1⟩` is one. -/
@[simp]
theorem twoAdicOddity_rankOne_one : (rankOne 1).twoAdicOddity = 1 := by
  simpa using twoAdicOddity_rankOne_pow_mul 0 (u := 1) (by norm_num)

/-- The dyadic oddity of `⟨3⟩` is three. Its negative sign at scale one needs no correction. -/
@[simp]
theorem twoAdicOddity_rankOne_three : (rankOne 3).twoAdicOddity = 3 := by
  simpa using twoAdicOddity_rankOne_pow_mul 0 (u := 3) (by norm_num)

/-- The dyadic oddity of `⟨6⟩` is seven. Its negative sign at scale two contributes four. -/
@[simp]
theorem twoAdicOddity_rankOne_six : (rankOne 6).twoAdicOddity = 7 := by
  have h3 : ZMod.χ₈ ((3 : ℤ) : ZMod 8) = -1 := by
    rw [ZMod.χ₈_int_eq_if_mod_eight]; decide
  have h := twoAdicOddity_rankOne_pow_mul 1 (u := 3) (by norm_num)
  rw [h3] at h
  norm_num at h
  exact h

/-- The even unimodular hyperbolic plane has dyadic oddity zero. -/
@[simp]
theorem twoAdicOddity_hyperbolicPlane : hyperbolicPlane.twoAdicOddity = 0 := by
  apply isEven_hyperbolicPlane.twoAdicOddity_eq_zero_of_isUnit_determinant
  simp

end TauCeti.IntegralLattice
