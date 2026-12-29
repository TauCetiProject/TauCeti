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
import TauCeti.Analysis.Complex.Basic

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
  (φ : StarPositiveFunctional (InfiniteTypeAHeckeAlgebra ℂ q))

/-- Every element acts boundedly in the GNS representation for the real-parameter involution. -/
theorem continuous_leftMul_realParameter (x : InfiniteTypeAHeckeAlgebra ℂ q) :
    Continuous (φ.leftMul x) := by
  apply continuous_leftMul_of_continuous_leftMul_T φ _ x
  intro i
  let s : ℂˣ := Units.mk0 _ (Complex.add_inv_ne_zero_of_isSelfAdjoint hq.out)
  have hs : (s : ℂ) = (q : ℂ) + ↑q⁻¹ := rfl
  have hqi : IsSelfAdjoint (↑q⁻¹ : ℂ) := by
    simpa only [Ring.inverse_unit] using hq.out.ringInverse
  have hsi : IsSelfAdjoint (↑s⁻¹ : ℂ) := by
    have h : IsSelfAdjoint (s : ℂ) := hs.symm ▸ hq.out.add hqi
    simpa only [Ring.inverse_unit] using h.ringInverse
  let p := (↑s⁻¹ : ℂ) • (T q i + algebraMap ℂ _ (↑q⁻¹ : ℂ))
  have hp : IsStarProjection p :=
    ⟨isIdempotentElem_eigenprojection s hs i,
      hsi.smul ((isSelfAdjoint_iff.mpr (star_T (q := q) i)).add (hqi.algebraMap _))⟩
  have h₁ := φ.continuous_leftMul_of_isStarProjection hp
  have h₂ := φ.continuous_leftMul_of_isStarProjection hp.one_sub
  rw [T_eq_smul_eigenprojection_sub_smul s hs]
  have heq : Continuous (φ.leftMul ((q : ℂ) • p + (-↑q⁻¹ : ℂ) • (1 - p))) :=
    φ.continuous_leftMul_add (φ.continuous_leftMul_smul _ h₁) (φ.continuous_leftMul_smul _ h₂)
  simpa only [neg_smul, ← sub_eq_add_neg] using heq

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
