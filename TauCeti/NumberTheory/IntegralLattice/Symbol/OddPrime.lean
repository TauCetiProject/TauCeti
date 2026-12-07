/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.UnitDet

/-!
# Conway–Sloane `p`-adic symbols at an odd prime

At an odd prime `p` a lattice `L` over `ℤ_p` has a Jordan splitting `L = ⊕ᵢ Lᵢ` with `Lᵢ` of
scale `p ^ i`, and Conway and Sloane record it by its `p`-adic symbol: for each scale `p ^ i`, the
rank `nᵢ` of `Lᵢ` and its sign `εᵢ`, the Legendre symbol of the determinant of the unimodular
rescaling of `Lᵢ`. This file defines these symbols as finite combinatorial data,
`TauCeti.OddPAdicSymbol`, and reads them off Jordan splittings
(`LinearMap.BilinForm.IsJordanSplitting.oddPAdicSymbol`). Unlike the `2`-adic symbol
(`TauCeti.TwoAdicSymbol`), there are no types or oddities, and the symbol does not depend on the
splitting.

The symbol is defined over any local domain `R` and for any `π`: the sign of the constituent of
scale `π ^ i` is `-1` exactly when its unit determinant is not a square
(`LinearMap.BilinForm.IsJordanSplitting.IsSquareUnitDet`). Over a Henselian local domain with finite
residue field in which `2` is invertible, such as `ℤ_p` for odd `p`, a unit is a square exactly when
its residue is, so the sign is the Legendre symbol, and the symbol is a complete isometry
invariant: two symmetric forms are isometric exactly when Jordan splittings of them have the same
symbol (`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_oddPAdicSymbol_eq`).

The signs are encoded as booleans, `true` standing for the sign `-1`, as in
`TauCeti.TwoAdicSymbol`.

## Main definitions

* `TauCeti.OddPAdicSymbol`: a `p`-adic symbol at an odd prime, with ranks and signs.
* `LinearMap.BilinForm.IsJordanSplitting.oddPAdicSymbol`: the symbol of a Jordan splitting.

## Main results

* `LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_oddPAdicSymbol_eq`: at odd residue
  characteristic, symmetric forms are isometric if and only if Jordan splittings of them have the
  same symbol.
* `LinearMap.BilinForm.IsJordanSplitting.oddPAdicSymbol_eq_of_equivalent`: the symbol is an
  isometry invariant, and in particular does not depend on the splitting.
* `LinearMap.BilinForm.IsModular.oddPAdicSymbol_ranks`,
  `LinearMap.BilinForm.IsModular.oddPAdicSymbol_sign_eq_true_iff`: the symbol of a
  `π ^ i`-modular form is a single constituent of scale `π ^ i`, whose sign records the square
  class of the determinant of the rescaled form.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 92:1--92:2.
-/

public section

open Module

namespace TauCeti

/-- A **Conway–Sloane `p`-adic symbol at an odd prime `p`**: for each scale `p ^ i`, the rank of
the Jordan constituent of that scale and its sign, `true` for `-1`. An empty constituent has sign
`+1`, so that a symbol is determined by its values on the constituents themselves.

No realizability condition is imposed. Symbols obtained from
`LinearMap.BilinForm.IsJordanSplitting.oddPAdicSymbol` come from actual Jordan splittings. -/
@[ext]
structure OddPAdicSymbol where
  /-- The finitely supported ranks of the Jordan constituents. -/
  ranks : ℕ →₀ ℕ
  /-- The sign of the constituent of scale `p ^ i`, `true` for `-1`. -/
  sign : ℕ → Bool
  /-- An empty constituent has sign `+1`. -/
  sign_eq_false_of_ranks_eq_zero : ∀ i, ranks i = 0 → sign i = false

namespace OddPAdicSymbol

/-- The empty symbol, of the form of rank zero. -/
instance : Zero OddPAdicSymbol :=
  ⟨⟨0, fun _ ↦ false, fun _ _ ↦ rfl⟩⟩

/-- The empty symbol has no constituents. -/
@[simp]
theorem ranks_zero : (0 : OddPAdicSymbol).ranks = 0 :=
  (rfl)

/-- Every sign of the empty symbol is `+1`. -/
@[simp]
theorem sign_zero : (0 : OddPAdicSymbol).sign = fun _ ↦ false :=
  (rfl)

end OddPAdicSymbol

end TauCeti

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

section Symbol

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M] {B : BilinForm R M} {π : R} {N : ℕ → Submodule R M}

open Classical in
/-- **The `p`-adic symbol of a Jordan splitting at an odd prime.** For each scale `π ^ i` it
records the rank of the constituent `N i` and its sign, which is `-1` (`true`) exactly when the
unit determinant of `N i` is not a square (`IsJordanSplitting.IsSquareUnitDet`). Over `ℤ_p` with
`π = p` odd, the sign is the Legendre symbol of the unit determinant. -/
noncomputable def IsJordanSplitting.oddPAdicSymbol (h : B.IsJordanSplitting π N) :
    TauCeti.OddPAdicSymbol where
  ranks := Finsupp.ofSupportFinite (fun i ↦ finrank R (N i)) h.finite_support_finrank
  sign i := decide ¬h.IsSquareUnitDet i
  sign_eq_false_of_ranks_eq_zero i hi := by
    rw [Finsupp.ofSupportFinite_coe] at hi
    simpa using h.isSquareUnitDet_of_finrank_eq_zero hi

variable (h : B.IsJordanSplitting π N)

/-- The symbol of a Jordan splitting records the ranks of its constituents. -/
@[simp]
theorem IsJordanSplitting.oddPAdicSymbol_ranks_apply (i : ℕ) :
    h.oddPAdicSymbol.ranks i = finrank R (N i) := by
  rw [oddPAdicSymbol, Finsupp.ofSupportFinite_coe]

/-- A constituent has sign `+1` in the symbol exactly when its unit determinant is a square. -/
@[simp]
theorem IsJordanSplitting.oddPAdicSymbol_sign_eq_false_iff {i : ℕ} :
    h.oddPAdicSymbol.sign i = false ↔ h.IsSquareUnitDet i := by
  simp [oddPAdicSymbol]

/-- A constituent has sign `-1` in the symbol exactly when its unit determinant is not a square. -/
@[simp]
theorem IsJordanSplitting.oddPAdicSymbol_sign_eq_true_iff {i : ℕ} :
    h.oddPAdicSymbol.sign i = true ↔ ¬h.IsSquareUnitDet i := by
  simp [oddPAdicSymbol]

/-- The symbols of two Jordan splittings agree exactly when, at every scale, their constituents
have the same rank and the same unit determinant square class. -/
theorem IsJordanSplitting.oddPAdicSymbol_eq_iff {M' : Type*} [AddCommGroup M'] [Module R M']
    [Module.Free R M'] [Module.Finite R M'] {B' : BilinForm R M'} {N' : ℕ → Submodule R M'}
    (h' : B'.IsJordanSplitting π N') :
    h.oddPAdicSymbol = h'.oddPAdicSymbol ↔
      ∀ i, finrank R (N i) = finrank R (N' i) ∧ (h.IsSquareUnitDet i ↔ h'.IsSquareUnitDet i) := by
  simp only [TauCeti.OddPAdicSymbol.ext_iff, Finsupp.ext_iff, funext_iff,
    oddPAdicSymbol_ranks_apply, ← forall_and]
  refine forall_congr' fun i ↦ and_congr_right' ?_
  rw [Bool.eq_iff_iff, oddPAdicSymbol_sign_eq_true_iff, oddPAdicSymbol_sign_eq_true_iff,
    not_iff_not]

end Symbol

section Henselian

variable {R M M' : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [Finite (IsLocalRing.ResidueField R)] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
  {B : BilinForm R M} {B' : BilinForm R M'} {π : R} {N : ℕ → Submodule R M}
  {N' : ℕ → Submodule R M'}

/-- **Classification by `p`-adic symbols at an odd prime.** Over a Henselian local domain with
finite residue field and two invertible, such as `ℤ_p` for odd `p`, let `N` and `N'` be Jordan
splittings of symmetric forms `B` and `B'` with respect to the same nonzero non-unit `π`. Then `B`
and `B'` are isometric if and only if the two splittings have the same symbol. -/
theorem IsJordanSplitting.equivalent_iff_oddPAdicSymbol_eq (h : B.IsJordanSplitting π N)
    (h' : B'.IsJordanSplitting π N') (hB : B.IsSymm) (hB' : B'.IsSymm) (h2 : IsUnit (2 : R))
    (hπ : π ≠ 0) (hπ' : ¬IsUnit π) :
    B.Equivalent B' ↔ h.oddPAdicSymbol = h'.oddPAdicSymbol := by
  rw [h.oddPAdicSymbol_eq_iff h',
    h.equivalent_iff_forall_finrank_eq_and_isSquareUnitDet_iff h' hB hB' h2 hπ hπ']

/-- **The `p`-adic symbol is an isometry invariant at an odd prime.** Jordan splittings of
isometric symmetric forms, with respect to the same nonzero non-unit `π`, have the same symbol.
Taking `B' = B`, the symbol does not depend on the splitting. -/
theorem IsJordanSplitting.oddPAdicSymbol_eq_of_equivalent (h : B.IsJordanSplitting π N)
    (h' : B'.IsJordanSplitting π N') (hB : B.IsSymm) (hB' : B'.IsSymm) (h2 : IsUnit (2 : R))
    (hπ : π ≠ 0) (hπ' : ¬IsUnit π) (hBB' : B.Equivalent B') :
    h.oddPAdicSymbol = h'.oddPAdicSymbol :=
  (h.equivalent_iff_oddPAdicSymbol_eq h' hB hB' h2 hπ hπ').mp hBB'

end Henselian

section Modular

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M] {B : BilinForm R M} {π : R} {i : ℕ}

/-- The symbol of a `π ^ i`-modular form, split as a single constituent
(`LinearMap.BilinForm.IsModular.isJordanSplitting`), has all its rank at scale `π ^ i`. -/
@[simp]
theorem IsModular.oddPAdicSymbol_ranks (hmod : B.IsModular (π ^ i)) :
    hmod.isJordanSplitting.oddPAdicSymbol.ranks = Finsupp.single i (finrank R M) := by
  ext j
  rw [IsJordanSplitting.oddPAdicSymbol_ranks_apply]
  by_cases hj : j = i
  · rw [ite_eq_left hj, finrank_top, hj, Finsupp.single_eq_same]
  · rw [ite_eq_right hj, finrank_bot, Finsupp.single_apply, ite_eq_right (Ne.symm hj)]

/-- The symbol of a `π ^ i`-modular form `B = π ^ i • C`, with `π` a non-zero-divisor and split
as a single constituent, has sign `-1` exactly at scale `π ^ i`, and only when the Gram determinant
of `C` in a finite basis is not a square. -/
theorem IsModular.oddPAdicSymbol_sign_eq_true_iff (hmod : B.IsModular (π ^ i))
    (hπ : π ∈ nonZeroDivisors R) {C : BilinForm R M} (hC : π ^ i • C = B) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι R M) {j : ℕ} :
    hmod.isJordanSplitting.oddPAdicSymbol.sign j = true ↔
      j = i ∧ ¬IsSquare (C.toMatrix b).det := by
  by_cases hj : j = i
  · subst hj
    rw [IsJordanSplitting.oddPAdicSymbol_sign_eq_true_iff,
      hmod.isSquareUnitDet_isJordanSplitting_iff hπ hC b, eq_self, true_and]
  · rw [hmod.isJordanSplitting.oddPAdicSymbol.sign_eq_false_of_ranks_eq_zero j (by
      rw [IsJordanSplitting.oddPAdicSymbol_ranks_apply, ite_eq_right hj, finrank_bot])]
    simp [hj]

end Modular

end LinearMap.BilinForm
