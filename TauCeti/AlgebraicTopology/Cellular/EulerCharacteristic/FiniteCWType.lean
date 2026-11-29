/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ULift
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Singular
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.CWComplex.Classical.ULift

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.RingTheory.Noetherian.ULift

/-!
# The Euler characteristic of a space of finite CW type

The Euler characteristic of a finite CW complex is the alternating count of its cells
(`TauCeti.cwEulerChar`).  By singular Euler--Poincaré it is the alternating sum of the finranks
of the singular homology over any ring satisfying the strong rank condition and rank--nullity
(such as a division ring or a commutative domain), and singular homology is a homotopy invariant,
so it depends only on the homotopy type of the complex.  This file transports it to spaces of
finite CW type.

* `TauCeti.finite_singularHomology_of_finiteCWType`,
  `TauCeti.rank_singularHomology_of_finiteCWType_lt_aleph0`, and
  `TauCeti.eventually_isZero_singularHomology_of_finiteCWType`: the singular homology of a space of
  finite CW type is finitely generated in every degree over a noetherian ring, has finite rank over
  any ring satisfying the strong rank condition, and vanishes in all large degrees; over a field it
  is finite-dimensional (`TauCeti.finiteDimensional_singularChains_homology`). Integral homology,
  with the integers lifted to the universe of the space, is finitely generated
  (`TauCeti.finite_singularHomology_int_of_finiteCWType`).
* `TauCeti.eulerChar X`: the Euler characteristic of a space `X` of finite CW type, the
  alternating cell count of a finite CW complex homotopy equivalent to `X`.
* `TauCeti.eulerChar_eq_cwEulerChar`: **independence of the model**; every finite CW complex
  homotopy equivalent to `X` has alternating cell count `eulerChar X`.
* `TauCeti.eulerChar_eq_finsum_finrank_singularHomology`: `eulerChar X` is the alternating sum of
  the finranks of the singular homology of `X` over any ring satisfying the strong rank condition
  and rank--nullity.
* `ContinuousMap.HomotopyEquiv.eulerChar_eq`: **homotopy invariance** of the Euler characteristic.
* `TauCeti.eulerChar_ulift`: the Euler characteristic does not change under `ULift`, so it is the
  same for homeomorphic spaces in different universes.
* `TauCeti.eulerChar_of_discreteTopology` and `TauCeti.eulerChar_of_contractibleSpace`: a finite
  discrete space has Euler characteristic its cardinality, and a contractible space has Euler
  characteristic one.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Theorem 2.44.
-/

public section

noncomputable section

open CategoryTheory Module Topology Topology.RelCWComplex Set AlgebraicTopology

universe v w

namespace TauCeti

section CWComplex

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] (C : Set Y) [CWComplex C]
  [RelCWComplex.Finite C]

/-- The alternating cell count of a finite CW complex is the alternating sum of the finranks of
the singular homology, over any ring satisfying the strong rank condition and rank--nullity, of
any space homotopy equivalent to the complex. -/
theorem cwEulerChar_eq_finsum_finrank_singularHomology {X : Type w} [TopologicalSpace X]
    (e : ContinuousMap.HomotopyEquiv X C) (R : Type w) [Ring R] [StrongRankCondition R]
    [HasRankNullity.{w} R] :
    cwEulerChar C = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank R
      (((singularHomologyFunctor (ModuleCat.{w} R) i).obj (ModuleCat.of R R)).obj (TopCat.of X)) :=
  calc
    _ = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank R
        (((singularHomologyFunctor (ModuleCat.{w} R) i).obj (ModuleCat.of R R)).obj
          (TopCat.of C)) := by
      simp [finsum_finrank_singularHomology_of_finite_cwComplex C (ModuleCat.of R R)]
    _ = _ := finsum_congr fun i ↦ by
      rw [(e.singularHomologyIso (ModuleCat.of R R) i).toLinearEquiv.finrank_eq]

/-- The discrete CW structure on a finite discrete space has Euler characteristic the number of
points. -/
@[simp]
theorem cwEulerChar_univ_of_discreteTopology {X : Type w} [TopologicalSpace X]
    [DiscreteTopology X] : cwEulerChar (univ : Set X) = Nat.card X := by
  rw [cwEulerChar_def, finsum_eq_single _ 0 fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [Nat.card_of_isEmpty]]
  simp [nat_card_cell_univ_zero]

end CWComplex

section Finiteness

variable (X : Type w) [TopologicalSpace X] [h : FiniteCWType X] {k : Type w} [Ring k]
  (M : ModuleCat.{w} k)

/-- Over a noetherian ring, the singular homology of a space of finite CW type with finitely
generated coefficients is finitely generated in every degree. -/
theorem finite_singularHomology_of_finiteCWType [IsNoetherianRing k] [Module.Finite k M]
    (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj (TopCat.of X)) := by
  obtain ⟨Y, _, _, C, _, _, ⟨e⟩⟩ := h.exists_homotopyEquiv
  have : _root_.Finite (cell C n) := FiniteType.finite_cell n
  have := finite_singularHomology_of_cwComplex C M n
  exact Module.Finite.equiv (e.singularHomologyIso M n).symm.toLinearEquiv

/-- Over a ring satisfying the strong rank condition, the singular homology of a space of finite CW
type with finitely generated coefficients has finite rank (`Module.rank k _ < Cardinal.aleph0`) in
every degree. -/
theorem rank_singularHomology_of_finiteCWType_lt_aleph0 [StrongRankCondition k] [Module.Finite k M]
    (n : ℕ) :
    Module.rank k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj (TopCat.of X)) <
      Cardinal.aleph0 := by
  obtain ⟨Y, _, _, C, _, _, ⟨e⟩⟩ := h.exists_homotopyEquiv
  have : _root_.Finite (cell C n) := FiniteType.finite_cell n
  have := finite_cellularChainComplex_X C M n
  have hrank : Module.rank k ((cellularChainComplex C M).homology n) < Cardinal.aleph0 :=
    ((cellularChainComplex C M).sc n).rank_homology_le_rank_X₂.trans_lt
      (Module.rank_lt_aleph0 k ((cellularChainComplex C M).X n))
  let iso1 := asIso ((complexBasePair C).singularHomologyπ M n)
  rw [(e.singularHomologyIso M n ≪≫ iso1 ≪≫
    (cellularSingularHomologyIso C M n).symm).toLinearEquiv.rank_eq]
  exact hrank

/-- The singular homology of a space of finite CW type vanishes in all sufficiently large
degrees. -/
theorem eventually_isZero_singularHomology_of_finiteCWType :
    ∀ᶠ n in Filter.atTop,
      Limits.IsZero (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj (TopCat.of X)) := by
  obtain ⟨Y, _, _, C, _, _, ⟨e⟩⟩ := h.exists_homotopyEquiv
  exact (eventually_isZero_singularHomology_complexBasePair C M).mono fun n hn ↦
    (hn.of_iso (asIso ((complexBasePair C).singularHomologyπ M n))).of_iso
      (e.singularHomologyIso M n)

/-- **Integral homology of a space of finite CW type is finitely generated** in every degree, for a
space in any universe, with the integers lifted to that universe as coefficients. -/
theorem finite_singularHomology_int_of_finiteCWType (n : ℕ) :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of X)) := by
  -- Over the noetherian ring `ULift ℤ` the homology is finitely generated, hence also over `ℤ`.
  have := finite_singularHomology_of_finiteCWType X
    (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) n
  have := Module.Finite.trans (R := ℤ) (ULift.{w} ℤ)
    (((singularHomologyFunctor (ModuleCat.{w} (ULift ℤ)) n).obj
      (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).obj (TopCat.of X))
  -- the restricted homology is the same abelian group, with its integer module structure
  have : Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{w} (ULift ℤ)) n).obj
      (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) ⋙
        ModuleCat.restrictScalars.{w} (algebraMap ℤ (ULift.{w} ℤ))).obj (TopCat.of X)) := by
    have key {M : Type w} [AddCommGroup M] (i₁ i₂ : Module ℤ M) (h : @Module.Finite ℤ M _ _ i₁) :
        @Module.Finite ℤ M _ _ i₂ := by
      obtain rfl := Subsingleton.elim i₁ i₂
      exact h
    exact key _ _ this
  -- Restriction of scalars along `ℤ → ULift ℤ` preserves coproducts and homology, so it carries
  -- this homology to the integral homology.
  exact Module.Finite.equiv (((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{w} (algebraMap ℤ (ULift.{w} ℤ)))
        (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) n).app (TopCat.of X) ≪≫
    ((singularHomologyFunctor (ModuleCat.{w} ℤ) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ULift.{w} ℤ) (ULift.{w} ℤ))).app
        (TopCat.of X)).toLinearEquiv)

end Finiteness

/-- Over a field, the singular homology of a space of finite CW type is finite-dimensional in
every degree. -/
instance finiteDimensional_singularChains_homology (X : Type w) [TopologicalSpace X]
    [FiniteCWType X] (k : Type w) [Field k] (n : ℕ) :
    FiniteDimensional k (((singularChains k).obj (TopCat.of X)).homology n) := by
  rw [← singularHomologyFunctor_obj_obj]
  exact finite_singularHomology_of_finiteCWType X (ModuleCat.of k k) n

/-- Some finite CW complex homotopy equivalent to `X` has alternating cell count equal to a given
integer. -/
private theorem exists_cwEulerChar_eq (X : Type w) [TopologicalSpace X] [h : FiniteCWType X] :
    ∃ n : ℤ, ∃ (Y : Type w) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y)
      (_ : CWComplex C) (_ : RelCWComplex.Finite C),
      Nonempty (ContinuousMap.HomotopyEquiv X C) ∧ cwEulerChar C = n := by
  obtain ⟨Y, _, _, C, _, _, he⟩ := h.exists_homotopyEquiv
  exact ⟨_, Y, _, ‹_›, C, ‹_›, ‹_›, he, rfl⟩

/-- The **Euler characteristic** of a space of finite CW type: the alternating count of the cells
of a finite CW complex homotopy equivalent to it.  It does not depend on the chosen complex
(`TauCeti.eulerChar_eq_cwEulerChar`). -/
def eulerChar (X : Type w) [TopologicalSpace X] [FiniteCWType X] : ℤ :=
  (exists_cwEulerChar_eq X).choose

section

variable {X : Type w} [TopologicalSpace X] [FiniteCWType X]

variable (X) in
/-- **Euler--Poincaré** for a space of finite CW type: its Euler characteristic is the alternating
sum of the finranks of its singular homology over any ring satisfying the strong rank condition
and rank--nullity. -/
theorem eulerChar_eq_finsum_finrank_singularHomology (R : Type w) [Ring R] [StrongRankCondition R]
    [HasRankNullity.{w} R] :
    eulerChar X = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank R
      (((singularHomologyFunctor (ModuleCat.{w} R) i).obj (ModuleCat.of R R)).obj
        (TopCat.of X)) := by
  obtain ⟨Y, _, _, C, _, _, ⟨e⟩, h⟩ := (exists_cwEulerChar_eq X).choose_spec
  rw [eulerChar, ← h]
  exact cwEulerChar_eq_finsum_finrank_singularHomology C e R

/-- **Independence of the model.**  Every finite CW complex homotopy equivalent to a space has
alternating cell count equal to the Euler characteristic of the space. -/
theorem eulerChar_eq_cwEulerChar {Y : Type w} [TopologicalSpace Y] [T2Space Y] {C : Set Y}
    [CWComplex C] [RelCWComplex.Finite C] (e : ContinuousMap.HomotopyEquiv X C) :
    eulerChar X = cwEulerChar C := by
  rw [eulerChar_eq_finsum_finrank_singularHomology X (ULift.{w} ℚ),
    cwEulerChar_eq_finsum_finrank_singularHomology C e (ULift.{w} ℚ)]

/-- The Euler characteristic of a finite CW complex is its alternating cell count. -/
@[simp]
theorem eulerChar_cwComplex {Y : Type w} [TopologicalSpace Y] [T2Space Y] (C : Set Y)
    [CWComplex C] [RelCWComplex.Finite C] : eulerChar C = cwEulerChar C :=
  eulerChar_eq_cwEulerChar (.refl C)

/-- **Homotopy invariance** of the Euler characteristic: homotopy equivalent spaces of finite CW
type have the same Euler characteristic. -/
theorem _root_.ContinuousMap.HomotopyEquiv.eulerChar_eq {Y : Type w} [TopologicalSpace Y]
    [h : FiniteCWType Y] (e : ContinuousMap.HomotopyEquiv X Y) : eulerChar X = eulerChar Y := by
  obtain ⟨Z, _, _, C, _, _, ⟨e'⟩⟩ := h.exists_homotopyEquiv
  rw [eulerChar_eq_cwEulerChar (e.trans e'), eulerChar_eq_cwEulerChar e']

/-- Homeomorphic spaces of finite CW type have the same Euler characteristic. -/
theorem _root_.Homeomorph.eulerChar_eq {Y : Type w} [TopologicalSpace Y] [FiniteCWType Y]
    (e : X ≃ₜ Y) : eulerChar X = eulerChar Y :=
  e.toHomotopyEquiv.eulerChar_eq

variable (X) in
/-- **The Euler characteristic in a higher universe.** `ULift.{v} X` has the Euler characteristic
of `X`: lifting a finite CW model of `X` along `ULift` keeps its cells. -/
@[simp]
theorem eulerChar_ulift : eulerChar (ULift.{v} X) = eulerChar X := by
  obtain ⟨Y, _, _, C, _, _, ⟨e⟩⟩ := ‹FiniteCWType X›.exists_homotopyEquiv
  -- The lift of `C` to `ULift.{v} Y` is a finite CW complex with the cells of `C`.
  let := CWComplex.ulift.{v} (C := C)
  rw [eulerChar_eq_cwEulerChar e.ulift, eulerChar_eq_cwEulerChar e, cwEulerChar_def,
    cwEulerChar_def]
  exact finsum_congr fun n ↦ by rw [Nat.card_congr (CWComplex.uliftCellEquiv (C := C) n)]

end

section Examples

variable {X : Type w} [TopologicalSpace X]

/-- A finite discrete space has Euler characteristic its number of points. -/
theorem eulerChar_of_discreteTopology [DiscreteTopology X] [_root_.Finite X] :
    eulerChar X = Nat.card X := by
  rw [eulerChar_eq_cwEulerChar (Homeomorph.Set.univ X).symm.toHomotopyEquiv,
    cwEulerChar_univ_of_discreteTopology]

/-- A contractible space has Euler characteristic one. -/
theorem eulerChar_of_contractibleSpace [ContractibleSpace X] : eulerChar X = 1 := by
  rw [eulerChar_eq_cwEulerChar (ContractibleSpace.hequiv X (univ : Set PUnit.{w + 1})).some,
    cwEulerChar_univ_of_discreteTopology, Nat.card_unique, Nat.cast_one]

end Examples

end TauCeti
