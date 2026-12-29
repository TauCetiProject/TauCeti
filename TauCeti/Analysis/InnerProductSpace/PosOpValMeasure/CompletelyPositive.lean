/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Commutative
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Integral
public import TauCeti.MeasureTheory.Function.BoundedBorel.Order

/-!
# Complete positivity and sharp contraction bound for POVM integration

Because `BoundedBorelFunction X` is a commutative unital C⋆-algebra, the positive operator-valued
measure integral `E.integral : BoundedBorelFunction X →L[ℂ] (H →L[ℂ] H)` is completely positive
(`PosOpValMeasure.integralCP`, via `PositiveLinearMap.toCompletelyPositiveMapOfCommDomain`). In
particular, it sends matrices of bounded Borel symbols that are pointwise positive semidefinite to
positive operator matrices (`PosOpValMeasure.map_integral_nonneg_of_posSemidef`), and since it is
unital it satisfies the sharp contraction bound `‖E.integral f‖ ≤ ‖f‖`
(`PosOpValMeasure.norm_integral_le`) without appealing to Naimark dilation.

The spectral order on `BoundedBorelFunction X` is kept strictly local (introduced with `letI`
inside theorem statements and definitions) so no global `PartialOrder` instance is placed on
`BoundedBorelFunction X`.

## Main declarations

* `PosOpValMeasure.integralCP` and `PosOpValMeasure.integralCP_apply`: complete positivity of
  `E.integral`.
* `PosOpValMeasure.map_integral_nonneg_of_posSemidef`: order-free complete positivity criterion on
  pointwise positive semidefinite symbol matrices.
* `PosOpValMeasure.norm_integral_le`: sharp contraction bound `‖E.integral f‖ ≤ ‖f‖`.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002,
  Chapter 3 and Theorem 4.6.
* W. F. Stinespring, *Positive functions on C⋆-algebras*, Proc. Amer. Math. Soc. 6 (1955),
  211–216, Theorem 4.
-/

public section

open scoped ComplexOrder CStarAlgebra MatrixOrder

namespace TauCeti

namespace PosOpValMeasure

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded Borel integral `E.integral` bundled as a completely positive map with respect to
the local spectral order on `BoundedBorelFunction X`. -/
noncomputable def integralCP (E : PosOpValMeasure X H) :
    letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
    letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
    BoundedBorelFunction X →CP (H →L[ℂ] H) :=
  letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  let φ : BoundedBorelFunction X →ₚ[ℂ] (H →L[ℂ] H) :=
    PositiveLinearMap.mk₀ E.integral.toLinearMap fun f hf =>
      E.integral_nonneg_of_nonneg
        ((BoundedBorelFunction.spectralOrder_nonneg_iff_forall_nonneg f).mp hf)
  φ.toCompletelyPositiveMapOfCommDomain

/-- Applying `E.integralCP` agrees with `E.integral`. -/
@[simp]
theorem integralCP_apply (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
    letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
    E.integralCP f = E.integral f := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  exact congrFun (PositiveLinearMap.coe_toCompletelyPositiveMapOfCommDomain _) f

/-- **Complete positivity of POVM integration** (order-free pointwise criterion): if a finite
matrix `M` of bounded Borel symbols is pointwise positive semidefinite, then `M.map E.integral` is
positive in `CStarMatrix n n (H →L[ℂ] H)`. -/
theorem map_integral_nonneg_of_posSemidef (E : PosOpValMeasure X H) {n : Type*} [Fintype n]
    (M : CStarMatrix n n (BoundedBorelFunction X))
    (hM : ∀ x, (Matrix.of fun i j => M i j x).PosSemidef) :
    0 ≤ M.map E.integral := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  have hM' : 0 ≤ M := (BoundedBorelFunction.cstarMatrix_nonneg_iff_forall_posSemidef M).mpr hM
  have h := map_nonneg (E.integralCP.mapCStarMatrix n) hM'
  simpa only [CompletelyPositiveMap.mapCStarMatrix_apply,
    show (M.map E.integralCP) = M.map E.integral by ext i j; simp [E.integralCP_apply]] using h

/-- The sharp contraction bound `‖E.integral f‖ ≤ ‖f‖` for the bounded Borel integral against a
POVM, proved from unitality and complete positivity. -/
theorem norm_integral_le (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    ‖E.integral f‖ ≤ ‖f‖ := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  simpa [E.integralCP_apply] using
    CompletelyPositiveMapClass.norm_map_le_of_map_one E.integralCP
      ((E.integralCP_apply 1).trans E.integral_one) f

end PosOpValMeasure

end TauCeti
