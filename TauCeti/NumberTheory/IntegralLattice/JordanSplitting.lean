/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Henselian
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.NumberTheory.IntegralLattice.Localization.Basic
import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.UnitDet
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Multiplicity
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Henselian.Basic

/-!
# Jordan splittings of a localized integral lattice

Let `L` be a nondegenerate integral lattice and `p` a prime. The localization
`L_p = ℤ_p ⊗[ℤ] L`, with its localized integral form, is an orthogonal direct sum
`L_p = ⊕_i N_i` in which the form on `N_i` is `p ^ i` times a unimodular form
(`TauCeti.IntegralLattice.exists_isJordanSplitting_localIntegralForm`). This holds at every prime,
`p = 2` included; at `p = 2` the constituents need not be diagonalizable, and the splitting
need not be unique.

The ranks `n_i` of the constituents are nevertheless invariants of the isometry class of `L_p`:
if the localizations of two lattices are isometric, then Jordan splittings of them have
constituents of equal rank at every scale
(`TauCeti.IntegralLattice.finrank_eq_of_isJordanSplitting_localIntegralForm`). In particular the
ranks do not depend on the chosen splitting, also at `p = 2`.

At an odd prime the constituents themselves are invariants up to isometry, and they decide the
local isometry class: the localizations of two lattices are isometric exactly when, for Jordan
splittings of them, the constituents of each scale are isometric
(`TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_forall_equivalent_restrict`). Each
constituent is `p ^ i` times a unimodular form, classified by its rank and the square class of its
determinant, so the Jordan data of a lattice at an odd prime are these ranks and square classes.

## Main results

* `TauCeti.IntegralLattice.exists_isJordanSplitting_localIntegralForm`: the localized integral
  form of a nondegenerate lattice has a Jordan splitting at every prime.
* `TauCeti.IntegralLattice.finrank_eq_of_isJordanSplitting_localIntegralForm`: the ranks of the
  Jordan constituents are invariants of the local isometry class.
* `TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_forall_equivalent_restrict`: at an odd
  prime, the Jordan constituents up to isometry classify the local isometry class.
* `TauCeti.IntegralLattice.isModular_localIntegralForm_rankOne_pow_mul`: the localization of the
  rank-one lattice `⟨p ^ i * u⟩` with `p ∤ u` is a single constituent of scale `p ^ i`.
* `TauCeti.IntegralLattice.determinant_ne_zero_of_isJordanSplitting`: conversely, a Jordan
  splitting of the localization forces `det L ≠ 0`.
* `TauCeti.IntegralLattice.degree_ranks_eq_finrank_of_isJordanSplitting`,
  `TauCeti.IntegralLattice.padicValInt_determinant_eq_weight_ranks`: for every Jordan splitting of
  the localization at `p`, the ranks `nᵢ` add up to the rank of the lattice, and the valuation of
  the determinant is `∑ i, nᵢ * i`.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §91C, for Jordan splittings, 91:9, for the
  invariance of the ranks of their constituents, and 92:1--92:2, for the odd-prime case.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 8, Theorem 4.1.
-/

public section

namespace TauCeti

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

namespace IntegralLattice

variable (L : IntegralLattice V) (p : ℕ) [Fact p.Prime]

/-- **Jordan splittings exist at every prime.** The localized integral form of a nondegenerate
integral lattice is an orthogonal direct sum of constituents `N i` on which it is `p ^ i` times a
unimodular form. -/
theorem exists_isJordanSplitting_localIntegralForm (hL : L.form.Nondegenerate) :
    ∃ N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p),
      (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N :=
  (L.isSymm_localIntegralForm p).exists_isJordanSplitting
    ((L.nondegenerate_localIntegralForm_iff p).mpr hL) PadicInt.irreducible_p

/-- **The Jordan ranks are local isometry invariants.** If the localized integral forms of two
lattices are isometric at `p`, then Jordan splittings of them have constituents of equal rank at
every scale. Taking `M = L` shows that these ranks do not depend on the splitting. -/
theorem finrank_eq_of_isJordanSplitting_localIntegralForm {W : Type*} [AddCommGroup W]
    [Module ℚ W] {M : IntegralLattice W}
    (hLM : (L.localIntegralForm p).Equivalent (M.localIntegralForm p))
    {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)} {N' : ℕ → Submodule ℤ_[p] (M.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N)
    (hN' : (M.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N') (i : ℕ) :
    Module.finrank ℤ_[p] (N i) = Module.finrank ℤ_[p] (N' i) :=
  hN.finrank_eq_of_equivalent hN' hLM PadicInt.irreducible_p.ne_zero
    PadicInt.irreducible_p.not_isUnit i

/-- **Jordan splittings classify localizations at odd primes.** At an odd prime, the localized
integral forms of two lattices are isometric exactly when, for Jordan splittings of them, the
constituents of each scale are isometric. Taking `M = L`, the constituents of a Jordan splitting
are unique up to isometry. Each constituent is `p ^ i` times a unimodular form over `ℤ_p`, which is
classified by its rank and the square class of its determinant. -/
theorem localIntegralForm_equivalent_iff_forall_equivalent_restrict {W : Type*} [AddCommGroup W]
    [Module ℚ W] {M : IntegralLattice W} (hp : p ≠ 2)
    {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)} {N' : ℕ → Submodule ℤ_[p] (M.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N)
    (hN' : (M.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N') :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔
      ∀ i, ((L.localIntegralForm p).restrict (N i)).Equivalent
        ((M.localIntegralForm p).restrict (N' i)) :=
  hN.equivalent_iff_forall_equivalent_restrict hN' (L.isSymm_localIntegralForm p)
    (PadicInt.isUnit_two hp) PadicInt.irreducible_p.ne_zero PadicInt.irreducible_p.not_isUnit

/-- **The localization of `⟨p ^ i * u⟩` is `p ^ i`-modular.** For `p ∤ u`, the localized form of
the rank-one lattice `⟨p ^ i * u⟩` is `p ^ i` times a unimodular form, so it is a single Jordan
constituent of scale `p ^ i`. -/
theorem isModular_localIntegralForm_rankOne_pow_mul (i : ℕ) {u : ℤ} (hu : ¬(p : ℤ) ∣ u) :
    ((rankOne ((p : ℤ) ^ i * u)).localIntegralForm p).IsModular ((p : ℤ_[p]) ^ i) := by
  let b := (Module.finBasisOfFinrankEq ℤ _ (finrank_rankOne ((p : ℤ) ^ i * u))).baseChange ℤ_[p]
  refine b.isModular_of_isUnit_det (G := Matrix.of fun _ _ ↦ (u : ℤ_[p])) (fun j k ↦ ?_)
    (by simpa using PadicInt.isUnit_intCast_iff.mpr hu)
  rw [localIntegralForm_baseChange_apply_of_unique, rankOne_determinant, Matrix.of_apply,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast]

section Determinant

variable {L p}

/-- **A Jordan splitting of the localization forces a nonzero determinant.** If the localization
of `L` at `p` has a Jordan splitting with respect to some `π ≠ 0`, then `det L ≠ 0`: the Gram
determinant is a unit square times a power of `π` times the unit determinants of the unimodular
rescalings of the constituents. This is the converse of
`TauCeti.IntegralLattice.exists_isJordanSplitting_localIntegralForm`. -/
theorem determinant_ne_zero_of_isJordanSplitting {π : ℤ_[p]}
    {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting π N) (hπ : π ≠ 0) : L.determinant ≠ 0 := by
  have := hN.free
  have h := hN.det_toMatrix_ne_zero hπ ((Module.finBasis ℤ L).baseChange ℤ_[p])
  rw [det_toMatrix_localIntegralForm] at h
  rintro h0
  simp [h0] at h

/-- **The ranks of a Jordan splitting of the localization add up to the rank of the lattice.**
This holds for every Jordan splitting of the localization of `L` at `p`, with respect to any `π`. -/
theorem degree_ranks_eq_finrank_of_isJordanSplitting {π : ℤ_[p]}
    {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting π N) :
    hN.ranks.degree = Module.finrank ℤ L := by
  rw [hN.degree_ranks_eq_finrank, Module.finrank_baseChange]

/-- **The `p`-part of the determinant, read off a Jordan splitting.** For every Jordan splitting
of the localization of `L` at `p` with respect to `π = p`, with constituents of scales `p ^ i` and
ranks `nᵢ`, the valuation of the determinant is `v_p(det L) = ∑ i, nᵢ * i`. No nondegeneracy
hypothesis is needed: a Jordan splitting forces `det L ≠ 0`. -/
theorem padicValInt_determinant_eq_weight_ranks {π : ℤ_[p]}
    {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting π N) (hπ : π = p) :
    padicValInt p L.determinant = hN.ranks.weight id := by
  subst hπ
  have := hN.free; have := hN.finite
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.irreducible_p.ne_zero
  let d (i : ℕ) := Module.finBasis ℤ_[p] (N i)
  obtain ⟨u, hu⟩ := hN.exists_det_toMatrix_eq_unit_sq_mul
    ((Module.finBasis ℤ L).baseChange ℤ_[p]) d
  rw [det_toMatrix_localIntegralForm] at hu
  have hD := hN.isUnit_prod_det_constituentForm (mem_nonZeroDivisors_of_ne_zero hp0) d
  -- `det L` and `p ^ (∑ i, nᵢ * i)` differ by a unit.
  have hassoc : Associated ((p : ℤ_[p]) ^ hN.ranks.weight id) (L.determinant : ℤ_[p]) :=
    ⟨u ^ 2 * hD.unit, by rw [hu, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]; ring⟩
  have h := (PadicInt.associated_intCast_pow_padicValInt (p := p)
    (determinant_ne_zero_of_isJordanSplitting hN hp0)).symm.trans hassoc.symm
  exact le_antisymm ((pow_dvd_pow_iff hp0 PadicInt.irreducible_p.not_isUnit).mp h.dvd)
    ((pow_dvd_pow_iff hp0 PadicInt.irreducible_p.not_isUnit).mp h.symm.dvd)

end Determinant

end IntegralLattice

end TauCeti
