/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.UnitaryStar
public import TauCeti.Analysis.StarAlgebra.GNS.Bounded
import TauCeti.Algebra.TypeAHeckeAlgebra.BalancedProjection.Basic
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Bounded GNS representations of the infinite Hecke algebra

For the real-parameter involution, each generator is an affine combination of a star
projection and the identity. For the unit-circle involution, each generator is unitary.
Thus the algebraic GNS action of either star algebra extends to the completed GNS Hilbert
space for every positive functional, in particular for every positive Markov trace. Pass
`continuous_leftMul_realParameter` or `UnitCircle.continuous_leftMul` to
`StarPositiveFunctional.boundedRepresentation` to obtain the representation on that space.
-/

public section

namespace TauCeti.InfiniteTypeAHeckeAlgebra

variable {q : ℂˣ}

private theorem continuous_leftMul_of_continuous_leftMul_T
    [StarRing (InfiniteTypeAHeckeAlgebra ℂ q)] [StarModule ℂ (InfiniteTypeAHeckeAlgebra ℂ q)]
    (φ : StarPositiveFunctional (InfiniteTypeAHeckeAlgebra ℂ q))
    (h : ∀ i, Continuous (φ.leftMul (T q i))) (x : InfiniteTypeAHeckeAlgebra ℂ q) :
    Continuous (φ.leftMul x) := by
  apply φ.continuous_leftMul_of_adjoin_eq_top (s := Set.range (T q))
  · rw [eq_top_iff, ← StarSubalgebra.toSubalgebra_le_iff, StarSubalgebra.top_toSubalgebra,
      ← adjoin_range_T (q := q)]
    exact Algebra.adjoin_le fun _ hx => StarAlgebra.subset_adjoin ℂ _ hx
  · rintro _ ⟨i, rfl⟩
    exact h i

section RealParameter

variable [hq : Fact (IsSelfAdjoint (q : ℂ))]

/-- The native eigenprojection is a star projection for the real-parameter involution. -/
theorem isStarProjection_eigenprojection (s : ℂˣ) (hs : (s : ℂ) = q + ↑q⁻¹) (i : ℕ) :
    IsStarProjection ((↑s⁻¹ : ℂ) • (T q i + algebraMap ℂ _ (↑q⁻¹ : ℂ))) := by
  have hqi := Units.isSelfAdjoint_coe_inv hq.out
  have hsi := Units.isSelfAdjoint_coe_inv (u := s) (hs.symm ▸ hq.out.add hqi)
  exact ⟨isIdempotentElem_eigenprojection s hs i,
    hsi.smul ((isSelfAdjoint_iff.mpr (star_T (q := q) i)).add (hqi.algebraMap _))⟩

open scoped ComplexOrder in
/-- Every element acts boundedly in the GNS representation for the real-parameter involution. -/
theorem continuous_leftMul_realParameter
    (φ : StarPositiveFunctional (InfiniteTypeAHeckeAlgebra ℂ q))
    (x : InfiniteTypeAHeckeAlgebra ℂ q) : Continuous (φ.leftMul x) := by
  apply continuous_leftMul_of_continuous_leftMul_T φ _ x
  intro i
  let s : ℂˣ := Units.mk0 _ hq.out.val_add_val_inv_ne_zero
  have hp := isStarProjection_eigenprojection (q := q) s rfl i
  apply φ.mem_boundedSubalgebra.mp
  exact ((AlgHom.id ℂ _).eigenprojection_mem_iff s i φ.boundedSubalgebra.toSubalgebra).mp
    (φ.mem_boundedSubalgebra.mpr (φ.continuous_leftMul_of_isStarProjection hp))

end RealParameter

namespace UnitCircle

variable [Fact ((q : ℂ) ∈ unitary ℂ)]
  (φ : StarPositiveFunctional (InfiniteTypeAHeckeAlgebra ℂ q))

/-- Every element acts boundedly in the GNS representation for the unit-circle involution. -/
theorem continuous_leftMul (x : InfiniteTypeAHeckeAlgebra ℂ q) :
    Continuous (φ.leftMul x) :=
  continuous_leftMul_of_continuous_leftMul_T φ
    (fun i => φ.continuous_leftMul_of_mem_unitary (T_mem_unitary i)) x

end UnitCircle

end TauCeti.InfiniteTypeAHeckeAlgebra
