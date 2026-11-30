/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.AF.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear.FiniteDimensional
import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.InductiveLimit
import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Nuclear
import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Unitization

/-!
# Finite-dimensional and AF C⋆-algebras are exact

A finite-dimensional C⋆-algebra, given without a chosen unit, has a finite-dimensional
unitization, which is nuclear (`TauCeti.CStarAlgebra.isNuclear_of_finiteDimensional`) and hence
exact; exactness passes from the unitization back to the algebra
(`TauCeti.CStarAlgebra.IsExact.of_finiteDimensional`).

An AF algebra is the closure of an increasing sequence of finite-dimensional C⋆-subalgebras. They
are exact, and exactness passes to the closure of a directed union of exact subalgebras
(`TauCeti.CStarAlgebra.isExact_of_dense_iUnion_range`), so AF algebras are exact
(`TauCeti.IsAF.isExact`). This is the case of C7.1's permanence under inductive limits with
injective connecting maps for limits of finite-dimensional algebras.
-/

public section

universe w

namespace TauCeti

namespace CStarAlgebra

/-- **Finite-dimensional C⋆-algebras are exact.** The unitization is finite-dimensional, hence
nuclear and exact, and exactness passes from the unitization to the algebra. -/
instance IsExact.of_finiteDimensional {A : Type*} [NonUnitalCStarAlgebra A]
    [FiniteDimensional ℂ A] : IsExact.{w} A := by
  have : FiniteDimensional ℂ (Unitization ℂ A) :=
    (Unitization.linearEquiv ℂ ℂ A).symm.finiteDimensional
  let := _root_.CStarAlgebra.spectralOrder (Unitization ℂ A)
  have := _root_.CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  have : IsExact.{w} (Unitization ℂ A) := IsNuclear.isExact
  exact IsExact.of_unitization

end CStarAlgebra

/-- **AF algebras are exact**: an AF algebra is the closure of an increasing sequence of
finite-dimensional C⋆-subalgebras, each of which is exact. -/
theorem IsAF.isExact {A : Type*} [NonUnitalCStarAlgebra A] (h : IsAF A) :
    CStarAlgebra.IsExact.{w} A := by
  obtain ⟨S, hmono, hfin, hdense⟩ := isAF_iff.1 h
  have (n : ℕ) : IsClosed (S n : Set A) :=
    have := hfin n
    (S n).isClosed_of_finiteDimensional
  have hrange (n : ℕ) : (NonUnitalStarSubalgebraClass.subtype (S n)).range = S n := by
    ext x
    simp [NonUnitalStarAlgHom.mem_range]
  have (n : ℕ) : CStarAlgebra.IsExact.{w} (S n) :=
    have := hfin n
    inferInstance
  refine CStarAlgebra.isExact_of_dense_iUnion_range
    (fun n ↦ NonUnitalStarSubalgebraClass.subtype (S n)) (fun n ↦ Subtype.val_injective)
    ?_ ?_
  · simpa only [hrange] using hmono.directed_le
  · simpa only [NonUnitalStarSubalgebraClass.coe_subtype, Subtype.range_coe_subtype,
      SetLike.setOfPred_mem_eq] using hdense

end TauCeti
