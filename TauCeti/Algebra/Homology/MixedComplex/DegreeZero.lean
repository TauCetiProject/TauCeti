/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.HomologySequence
public import TauCeti.Algebra.Homology.MixedComplex.Periodic.Basic
public import TauCeti.Algebra.Homology.MixedComplex.SBI

/-!
# Cyclic homology of a mixed complex concentrated in degree zero

Let `M` be a mixed complex whose terms vanish outside degree zero, for instance `(k, 0, 0)`, or the
normalized Hochschild mixed complex of a commutative ring over itself. Then `b` and `B` vanish, and
the three totalizations have zero differentials, so their homology is read off from their terms:

* `CC(M)_n = ⊕_{i ≥ 0} M_{n - 2 i}` is `M_0` for `n = 2 m ≥ 0`, through the column of `u ^ (-m)`,
  and zero otherwise. So `HC_n(M) ≅ M_0` for even `n ≥ 0` and `HC_n(M) = 0` otherwise, and the
  map `S` of Connes' `SBI` sequence is the identity of `M_0` in positive even degrees.
* `CC⁻(M)_n = ∏_{i ≥ 0} M_{n + 2 i}` is `M_0` for `n = -2 m ≤ 0`, through the coefficient of
  `u ^ m`, and zero otherwise. So `HC⁻_n(M) ≅ M_0` for even `n ≤ 0` and `HC⁻_n(M) = 0` otherwise,
  and multiplication by `u` is the identity of `M_0` in these degrees.
* `CP(M)_n = colim_r ∏_{i ≥ -r} M_{n + 2 i}` is `M_0` for every even `n = 2 m`, through the
  coefficient of `u ^ (-m)`, and zero for odd `n`. So `HP_n(M) ≅ M_0` for every even `n ∈ ℤ` and
  `HP_n(M) = 0` for odd `n`.

In particular `HC_2(M) ≅ M_0` while `HC⁻_2(M) = 0`: the cyclic and negative cyclic totalizations
differ already for `(k, 0, 0)`. In the language of `u`-modules, `HC_*(M) = M_0[u⁻¹]` and
`HC⁻_*(M) = M_0[u]`.

For `CP(M)` the term in degree `n` is a colimit over the stages `u ^ (-r) CC⁻(M)`; since `M`
vanishes in negative degrees, from `r ≥ n / 2` on the stage inclusions are isomorphisms in degree
`n`, so the colimit is attained at any such stage
(`TauCeti.MixedComplex.isIso_toPeriodicCyclic_f_of_isZero`).

## Main definitions

* `TauCeti.MixedComplex.cyclicHomologyIsoOfIsZero`: `HC_n(M) ≅ M_0` for `n = 2 m ≥ 0`.
* `TauCeti.MixedComplex.negativeCyclicHomologyIsoOfIsZero`: `HC⁻_n(M) ≅ M_0` for `n = -2 m ≤ 0`.
* `TauCeti.MixedComplex.periodicCyclicHomologyIsoOfIsZero`: `HP_n(M) ≅ M_0` for `n = 2 m`,
  `m ∈ ℤ`.

## Main results

* `TauCeti.MixedComplex.isZero_cyclic_homology_of_isZero`,
  `TauCeti.MixedComplex.isZero_negativeCyclic_homology_of_isZero`,
  `TauCeti.MixedComplex.isZero_periodicCyclic_homology_of_isZero`: the vanishing in the remaining
  degrees.
* `TauCeti.MixedComplex.cyclicHomologyS_cyclicHomologyIsoOfIsZero_hom`,
  `TauCeti.MixedComplex.negativeCyclicHomologyU_negativeCyclicHomologyIsoOfIsZero_hom`: the maps
  `S` and `u` are the identity of `M_0` under these identifications.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Definition, p. 568.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 4.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {M : MixedComplex C}
  (hM : ∀ i ≠ 0, IsZero (M.complex.X i))

include hM

section Cyclic

variable [HasCoproductsOfShape ℕ C]

/-- If `M` vanishes away from degree zero, `CC(M)_n` is `M_0` for `n = 2 m`: the only nonzero
column is that of `u ^ (-m)`. -/
noncomputable def cyclicXIsoOfIsZero (n : ℤ) (m : ℕ) (h : n - 2 * m = 0) :
    M.cyclic.X n ≅ M.complex.X 0 where
  hom := M.cyclicDesc n fun i ↦ if hi : i = m then (M.complex.XIsoOfEq (by omega)).hom else 0
  inv := (M.complex.XIsoOfEq h).inv ≫ M.cyclicι n m
  hom_inv_id := by
    ext i
    by_cases hi : i = m
    · subst hi
      rw [cyclicι_cyclicDesc_assoc]
      simp
    · exact (hM _ (by omega)).eq_of_src _ _
  inv_hom_id := by simp

/-- The isomorphism `CC(M)_n ≅ M_0` is the identity on the column of `u ^ (-m)` and zero on the
other columns. -/
lemma cyclicXIsoOfIsZero_hom (n : ℤ) (m : ℕ) (h : n - 2 * m = 0) :
    (cyclicXIsoOfIsZero hM n m h).hom =
      M.cyclicDesc n fun i ↦ if hi : i = m then (M.complex.XIsoOfEq (by omega)).hom else 0 :=
  (rfl)

/-- The inverse of `CC(M)_n ≅ M_0` is the inclusion of the column of `u ^ (-m)`. -/
@[simp]
lemma cyclicXIsoOfIsZero_inv (n : ℤ) (m : ℕ) (h : n - 2 * m = 0) :
    (cyclicXIsoOfIsZero hM n m h).inv = (M.complex.XIsoOfEq h).inv ≫ M.cyclicι n m :=
  (rfl)

/-- On the column of `u ^ (-m)`, the isomorphism `CC(M)_n ≅ M_0` is the identity. -/
@[reassoc (attr := simp)]
lemma cyclicι_cyclicXIsoOfIsZero_hom (n : ℤ) (m : ℕ) (h : n - 2 * m = 0) :
    M.cyclicι n m ≫ (cyclicXIsoOfIsZero hM n m h).hom = (M.complex.XIsoOfEq h).hom := by
  simp [cyclicXIsoOfIsZero_hom]

/-- Multiplication by `u` on `CC(M)_n = M_0` is the identity of `M_0` in positive even degrees. -/
private lemma cyclicS_f_cyclicXIsoOfIsZero_hom (n : ℤ) (m : ℕ) (h : n - 2 * (m + 1) = 0) :
    M.cyclicS.f n ≫ (cyclicXIsoOfIsZero hM (n - 2) m (by omega)).hom =
      (cyclicXIsoOfIsZero hM n (m + 1) (by omega)).hom := by
  ext (_ | i)
  · exact (hM _ (by omega)).eq_of_src _ _
  · by_cases hi : i = m
    · subst hi
      simp
    · exact (hM _ (by omega)).eq_of_src _ _

variable [CategoryWithHomology C]

/-- If `M` vanishes away from degree zero, `HC_n(M) = 0` unless `n = 2 i` for some `i ≥ 0`. -/
lemma isZero_cyclic_homology_of_isZero {n : ℤ} (hn : ∀ i : ℕ, n - 2 * i ≠ 0) :
    IsZero (M.cyclic.homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ (M.cyclic.sc n) (M.isZero_cyclic_X fun i ↦ hM _ (hn i))

/-- If `M` vanishes away from degree zero, `HC_n(M) ≅ M_0` for `n = 2 m ≥ 0`: every element of
`M_0`, placed in the column of `u ^ (-m)`, is a cycle, and it is a boundary only if it is zero. -/
noncomputable def cyclicHomologyIsoOfIsZero (n : ℤ) (m : ℕ) (h : n - 2 * m = 0) :
    M.cyclic.homology n ≅ M.complex.X 0 :=
  (M.cyclic.XIsoHomologyOfDEqZero n
      ((M.isZero_cyclic_X fun _ ↦ hM _ (by simp; omega)).eq_of_src _ _)
      ((M.isZero_cyclic_X fun _ ↦ hM _ (by simp; omega)).eq_of_tgt _ _)).symm ≪≫
    cyclicXIsoOfIsZero hM n m h

/-- The isomorphism `HC_n(M) ≅ M_0` sends the class of a cycle to its component in the column of
`u ^ (-m)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_cyclicHomologyIsoOfIsZero_hom (n : ℤ) (m : ℕ) (h : n - 2 * m = 0) :
    M.cyclic.homologyπ n ≫ (cyclicHomologyIsoOfIsZero hM n m h).hom =
      M.cyclic.iCycles n ≫ (cyclicXIsoOfIsZero hM n m h).hom := by
  simp [cyclicHomologyIsoOfIsZero]

/-- If `M` vanishes away from degree zero, the map `S : HC_n(M) ⟶ HC_{n - 2}(M)` of Connes' `SBI`
sequence is, for `n = 2 (m + 1)`, the identity of `M_0` under `cyclicHomologyIsoOfIsZero`. -/
@[reassoc (attr := simp)]
theorem cyclicHomologyS_cyclicHomologyIsoOfIsZero_hom (n : ℤ) (m : ℕ)
    (h : n - 2 * (m + 1) = 0) :
    M.cyclicHomologyS n ≫ (cyclicHomologyIsoOfIsZero hM (n - 2) m (by omega)).hom =
      (cyclicHomologyIsoOfIsZero hM n (m + 1) (by omega)).hom := by
  rw [← cancel_epi (M.cyclic.homologyπ n), homologyπ_cyclicHomologyS_assoc,
    homologyπ_cyclicHomologyIsoOfIsZero_hom, homologyπ_cyclicHomologyIsoOfIsZero_hom]
  -- `liftCycles` lands in the cycles of `CC(M)[2]` in degree `n`, which are those of `CC(M)` in
  -- degree `n - 2` only up to unfolding the reindexing, so `liftCycles_i` is applied by unification
  refine (M.cyclic.liftCycles_i_assoc _ _ _ _ _).trans ?_
  rw [Category.assoc, cyclicS_f_cyclicXIsoOfIsZero_hom hM n m h]

end Cyclic

section NegativeCyclic

variable [HasProductsOfShape ℕ C]

/-- If `M` vanishes away from degree zero, `CC⁻(M)_n` is `M_0` for `n = -2 m`: the only nonzero
coefficient is that of `u ^ m`. -/
noncomputable def negativeCyclicXIsoOfIsZero (n : ℤ) (m : ℕ) (h : n + 2 * m = 0) :
    M.negativeCyclic.X n ≅ M.complex.X 0 where
  hom := M.negativeCyclicπ n m ≫ (M.complex.XIsoOfEq h).hom
  inv := M.negativeCyclicLift n fun i ↦
    if hi : i = m then (M.complex.XIsoOfEq (by omega)).hom else 0
  hom_inv_id := by
    ext i
    by_cases hi : i = m
    · subst hi
      simp
    · exact (hM _ (by omega)).eq_of_tgt _ _
  inv_hom_id := by simp

/-- The isomorphism `CC⁻(M)_n ≅ M_0` takes the coefficient of `u ^ m`. -/
@[simp]
lemma negativeCyclicXIsoOfIsZero_hom (n : ℤ) (m : ℕ) (h : n + 2 * m = 0) :
    (negativeCyclicXIsoOfIsZero hM n m h).hom =
      M.negativeCyclicπ n m ≫ (M.complex.XIsoOfEq h).hom :=
  (rfl)

/-- The inverse of `CC⁻(M)_n ≅ M_0` places an element as the coefficient of `u ^ m`, the other
coefficients being zero. -/
lemma negativeCyclicXIsoOfIsZero_inv (n : ℤ) (m : ℕ) (h : n + 2 * m = 0) :
    (negativeCyclicXIsoOfIsZero hM n m h).inv = M.negativeCyclicLift n fun i ↦
      if hi : i = m then (M.complex.XIsoOfEq (by omega)).hom else 0 :=
  (rfl)

/-- The coefficient of `u ^ m` of the inverse of `CC⁻(M)_n ≅ M_0` is the identity. -/
@[reassoc (attr := simp)]
lemma negativeCyclicXIsoOfIsZero_inv_π (n : ℤ) (m : ℕ) (h : n + 2 * m = 0) :
    (negativeCyclicXIsoOfIsZero hM n m h).inv ≫ M.negativeCyclicπ n m =
      (M.complex.XIsoOfEq h).inv := by
  simp [negativeCyclicXIsoOfIsZero_inv, HomologicalComplex.XIsoOfEq]

variable [CategoryWithHomology C]

/-- If `M` vanishes away from degree zero, `HC⁻_n(M) = 0` unless `n = -2 i` for some `i ≥ 0`. -/
lemma isZero_negativeCyclic_homology_of_isZero {n : ℤ} (hn : ∀ i : ℕ, n + 2 * i ≠ 0) :
    IsZero (M.negativeCyclic.homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ (M.negativeCyclic.sc n)
    (M.isZero_negativeCyclic_X fun i ↦ hM _ (hn i))

/-- If `M` vanishes away from degree zero, `HC⁻_n(M) ≅ M_0` for `n = -2 m ≤ 0`: every element of
`M_0`, as the coefficient of `u ^ m`, is a cycle, and it is a boundary only if it is zero. -/
noncomputable def negativeCyclicHomologyIsoOfIsZero (n : ℤ) (m : ℕ) (h : n + 2 * m = 0) :
    M.negativeCyclic.homology n ≅ M.complex.X 0 :=
  (M.negativeCyclic.XIsoHomologyOfDEqZero n
      ((M.isZero_negativeCyclic_X fun _ ↦ hM _ (by simp; omega)).eq_of_src _ _)
      ((M.isZero_negativeCyclic_X fun _ ↦ hM _ (by simp; omega)).eq_of_tgt _ _)).symm ≪≫
    negativeCyclicXIsoOfIsZero hM n m h

/-- The isomorphism `HC⁻_n(M) ≅ M_0` sends the class of a cycle to its coefficient of `u ^ m`. -/
@[reassoc (attr := simp)]
lemma homologyπ_negativeCyclicHomologyIsoOfIsZero_hom (n : ℤ) (m : ℕ) (h : n + 2 * m = 0) :
    M.negativeCyclic.homologyπ n ≫ (negativeCyclicHomologyIsoOfIsZero hM n m h).hom =
      M.negativeCyclic.iCycles n ≫ M.negativeCyclicπ n m ≫ (M.complex.XIsoOfEq h).hom := by
  simp [negativeCyclicHomologyIsoOfIsZero]

/-- If `M` vanishes away from degree zero, the map `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` is, for
`n = -2 m`, the identity of `M_0` under `negativeCyclicHomologyIsoOfIsZero`. -/
@[reassoc (attr := simp)]
theorem negativeCyclicHomologyU_negativeCyclicHomologyIsoOfIsZero_hom (n : ℤ) (m : ℕ)
    (h : n + 2 * m = 0) :
    M.negativeCyclicHomologyU n ≫
        (negativeCyclicHomologyIsoOfIsZero hM (n - 2) (m + 1) (by omega)).hom =
      (negativeCyclicHomologyIsoOfIsZero hM n m h).hom := by
  rw [← cancel_epi (M.negativeCyclic.homologyπ n), homologyπ_negativeCyclicHomologyU_assoc]
  simp

end NegativeCyclic

section Periodic

variable [HasProductsOfShape ℕ C] [HasColimitsOfShape ℕ C]

/-- If `M` vanishes away from degree zero, `CP(M)_n` vanishes for odd `n`. -/
lemma isZero_periodicCyclic_X_of_isZero {n : ℤ} (hn : Odd n) : IsZero (M.periodicCyclic.X n) :=
  have := M.isIso_toPeriodicCyclic_f_of_isZero (r := n.toNat) (n := n) (fun i hi ↦ hM i (by omega))
    (by omega)
  (M.isZero_negativeCyclic_X (n := n - 2 * n.toNat) fun _ ↦ hM _ (by
      obtain ⟨k, rfl⟩ := hn
      omega)).of_iso
    (asIso ((M.toPeriodicCyclic n.toNat).f n)).symm

/-- If `M` vanishes away from degree zero, `CP(M)_n` is `M_0` for `n = 2 m`, `m ∈ ℤ`: the only
nonzero coefficient is that of `u ^ (-m)`. It is computed on the stage `u ^ (-max(m, 0)) CC⁻(M)`,
whose term in degree `n` is `CC⁻(M)_{n - 2 max(m, 0)}`. -/
noncomputable def periodicCyclicXIsoOfIsZero (n m : ℤ) (h : n = 2 * m) :
    M.periodicCyclic.X n ≅ M.complex.X 0 :=
  have := M.isIso_toPeriodicCyclic_f_of_isZero (r := m.toNat) (n := n) (fun i hi ↦ hM i (by omega))
    (by omega)
  (asIso ((M.toPeriodicCyclic m.toNat).f n)).symm ≪≫
    negativeCyclicXIsoOfIsZero hM (n - 2 * m.toNat) (-m).toNat (by omega)

/-- The inverse of `CP(M)_n ≅ M_0` places an element of `M_0` as the coefficient of `u ^ (-m)` in
the stage `u ^ (-max(m, 0)) CC⁻(M)`. -/
@[simp]
lemma periodicCyclicXIsoOfIsZero_inv (n m : ℤ) (h : n = 2 * m) :
    (periodicCyclicXIsoOfIsZero hM n m h).inv =
      (negativeCyclicXIsoOfIsZero hM (n - 2 * m.toNat) (-m).toNat (by omega)).inv ≫
        (M.toPeriodicCyclic m.toNat).f n :=
  (rfl)

/-- On the stage `u ^ (-max(m, 0)) CC⁻(M)`, the isomorphism `CP(M)_n ≅ M_0` takes the coefficient
of `u ^ (-m)`. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_f_periodicCyclicXIsoOfIsZero_hom (n m : ℤ) (h : n = 2 * m) :
    (M.toPeriodicCyclic m.toNat).f n ≫ (periodicCyclicXIsoOfIsZero hM n m h).hom =
      (negativeCyclicXIsoOfIsZero hM (n - 2 * m.toNat) (-m).toNat (by omega)).hom := by
  refine (Iso.eq_comp_inv _).1 ?_
  rw [periodicCyclicXIsoOfIsZero_inv]
  -- The stage `u ^ (-r) CC⁻(M)` has `CC⁻(M)_{n - 2 r}` in degree `n` by definition.
  exact (Iso.hom_inv_id_assoc _ _).symm

variable [CategoryWithHomology C]

/-- If `M` vanishes away from degree zero, `HP_n(M) = 0` for odd `n`. -/
lemma isZero_periodicCyclic_homology_of_isZero {n : ℤ} (hn : Odd n) :
    IsZero (M.periodicCyclic.homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ (M.periodicCyclic.sc n)
    (isZero_periodicCyclic_X_of_isZero hM hn)

/-- If `M` vanishes away from degree zero, `HP_n(M) ≅ M_0` for every even `n = 2 m`, `m ∈ ℤ`:
every element of `M_0`, as the coefficient of `u ^ (-m)`, is a cycle, and it is a boundary only
if it is zero. -/
noncomputable def periodicCyclicHomologyIsoOfIsZero (n m : ℤ) (h : n = 2 * m) :
    M.periodicCyclic.homology n ≅ M.complex.X 0 :=
  (M.periodicCyclic.XIsoHomologyOfDEqZero n
      ((isZero_periodicCyclic_X_of_isZero hM ⟨m, by simp; omega⟩).eq_of_src _ _)
      ((isZero_periodicCyclic_X_of_isZero hM ⟨m - 1, by simp; omega⟩).eq_of_tgt _ _)).symm ≪≫
    periodicCyclicXIsoOfIsZero hM n m h

/-- The isomorphism `HP_n(M) ≅ M_0` sends the class of a cycle to its coefficient of `u ^ (-m)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_periodicCyclicHomologyIsoOfIsZero_hom (n m : ℤ) (h : n = 2 * m) :
    M.periodicCyclic.homologyπ n ≫ (periodicCyclicHomologyIsoOfIsZero hM n m h).hom =
      M.periodicCyclic.iCycles n ≫ (periodicCyclicXIsoOfIsZero hM n m h).hom := by
  simp [periodicCyclicHomologyIsoOfIsZero]

end Periodic

end MixedComplex

end TauCeti
