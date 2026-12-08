/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.LaurentSeries.LogDeriv

/-!
# The gauge action of the multiplicative group

For `𝔾ₘ`, points are units `u ∈ Bˣ` (`TauCeti.MultiplicativeGroup.pointsMulEquiv`) and tangent
vectors are elements of `B` (`TauCeti.MultiplicativeGroup.tangentLinearEquiv`). In these terms
the logarithmic derivative of a point along a derivation `D` of `B` is `Du / u`, and since `𝔾ₘ`
is commutative its adjoint action is trivial, so the gauge action is the translation
`A ↦ A - Du / u`. For `B = R⸨t⸩` and `D = d/dt`, gauge transformation by the loop `t` changes
the connection `d + A dt` into `d + (A - t⁻¹) dt`.

Over a coefficient ring `R` that is an integral domain and a `ℚ`-algebra, for instance a field
of characteristic zero, this classifies the rank-one connections `d + a dt` on the punctured
formal disc over `R` up to gauge equivalence. The image of `u ↦ Du / u` on the units of `R⸨t⸩`
consists of the Laurent series with no coefficients below `t⁻¹` and integral residue
(`TauCeti.LaurentSeries.mem_range_logDeriv_iff`). So `d + a dt` and `d + a' dt` are gauge
equivalent, that is isomorphic in the gauge groupoid, exactly when `a` and `a'` have the same
irregular part, the coefficients of `t⁻ⁿ` for `n ≥ 2`, and residues differing by an integer. Gauge
by `t ^ n` shifts the residue by `-n`, and gauge by a unit power series `v` removes the power
series part `v′ / v` of `a`. Over a nonreduced ring the classification fails and the gauge
classes are coarser: gauge by the loop `1 + ε t⁻¹` with `ε² = 0` changes the coefficient of
`t⁻²`, so the irregular part is no longer a gauge invariant.

## Main results

* `TauCeti.MultiplicativeGroup.tangentLinearEquiv_pointRightLogDeriv`: `dlog u = Du * u⁻¹`.
* `TauCeti.MultiplicativeGroup.tangentLinearEquiv_pointGauge`: `gauge u A = A - Du * u⁻¹`.
* `TauCeti.MultiplicativeGroup.exists_pointGauge_eq_iff` and
  `TauCeti.MultiplicativeGroup.isIsomorphic_gaugeGroupoid_iff`: the rank-one connections
  `d + a dt` on the punctured disc over an integral domain that is a `ℚ`-algebra are classified
  up to gauge equivalence by the irregular part of `a` and its residue modulo `ℤ`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.6, (1.2-7), for the gauge classes of connections on the punctured disc.
-/

public section

open CategoryTheory WithConv
open scoped LaurentPolynomial LaurentSeries

namespace TauCeti.MultiplicativeGroup

section CommSemiring

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- **The logarithmic derivative of a point of `𝔾ₘ` is `Du / u`.** -/
theorem tangentLinearEquiv_pointRightLogDeriv (g : WithConv (R[T;T⁻¹] →ₐ[R] B)) :
    tangentLinearEquiv (D.pointRightLogDeriv g) =
      D (pointsMulEquiv g : B) * ((pointsMulEquiv g)⁻¹ : Bˣ) := by
  have hT : IsGroupLikeElem R (LaurentPolynomial.T 1 : R[T;T⁻¹]) :=
    groupLikeT_val R ▸ (groupLikeT R).isGroupLikeElem_val
  rw [tangentLinearEquiv_apply, Derivation.algEquivSelf_pointRightLogDeriv_apply,
    hT.ofConv_convMul_apply, ← map_inv]
  simp [pointsMulEquiv_apply]

end CommSemiring

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- **The gauge action of `𝔾ₘ` is translation by `-Du / u`**: the adjoint action of the
commutative group `𝔾ₘ` is trivial (`Derivation.pointGauge_of_isCocomm`). -/
theorem tangentLinearEquiv_pointGauge (g : WithConv (R[T;T⁻¹] →ₐ[R] B))
    (A : Derivation R R[T;T⁻¹] (Bialgebra.CounitAlgebra R R[T;T⁻¹] B)) :
    tangentLinearEquiv (D.pointGauge g A) =
      tangentLinearEquiv A - D (pointsMulEquiv g : B) * ((pointsMulEquiv g)⁻¹ : Bˣ) := by
  rw [Derivation.pointGauge_of_isCocomm, map_sub, tangentLinearEquiv_pointRightLogDeriv]

/-- **The logarithmic derivative of the loop `t`**: for the point `t` of `𝔾ₘ` over `R⸨t⸩` and
`D = d/dt`, `dlog t = t⁻¹`, so gauge transformation by `t` changes `d + A dt` into
`d + (A - t⁻¹) dt`. -/
theorem tangentLinearEquiv_pointRightLogDeriv_unitX :
    tangentLinearEquiv ((laurentSeriesAlgebraDerivation R).pointRightLogDeriv
        ((pointsMulEquiv (R := R) (A := R⸨X⸩)).symm TauCeti.LaurentSeries.unitX)) =
      HahnSeries.single (-1) 1 := by
  rw [tangentLinearEquiv_pointRightLogDeriv]
  simp [_root_.LaurentSeries.derivative_apply]

section Classification

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [IsDomain R] [Algebra ℚ R]

/-- **Gauge classes of rank-one connections on the punctured disc.** Over a coefficient ring `R`
that is an integral domain and a `ℚ`-algebra, a loop of `𝔾ₘ` carries the connection `d + a dt` to
`d + a' dt` for some loop exactly when `a` and `a'` have the same coefficients below `t⁻¹` and
their residues differ by an integer. -/
theorem exists_pointGauge_eq_iff
    {A A' : Derivation k k[T;T⁻¹] (Bialgebra.CounitAlgebra k k[T;T⁻¹] R⸨X⸩)} :
    (∃ g, (relativeLaurentSeriesDerivation k R).pointGauge g A = A') ↔
      (∀ n < -1, (tangentLinearEquiv A).coeff n = (tangentLinearEquiv A').coeff n) ∧
        ∃ m : ℤ, (tangentLinearEquiv A).coeff (-1) - (tangentLinearEquiv A').coeff (-1) = m := by
  -- Instances in the statement of `mem_range_logDeriv_iff` are fixed before the local
  -- `HahnSeries.instAlgebra` could be synthesized in their place.
  have h := LaurentSeries.mem_range_logDeriv_iff (R := R)
    (f := tangentLinearEquiv A - tangentLinearEquiv A')
  simp only [AddMonoidHom.mem_range, Additive.exists, Derivation.logDeriv_apply,
    laurentSeriesDerivation_apply, smul_eq_mul, HahnSeries.coeff_sub, sub_eq_zero] at h
  rw [← h, (pointsMulEquiv (R := k)).surjective.exists]
  refine exists_congr fun g ↦ ?_
  rw [← tangentLinearEquiv.injective.eq_iff, tangentLinearEquiv_pointGauge,
    relativeLaurentSeriesDerivation_apply, mul_comm]
  exact ⟨fun h ↦ by rw [← h, sub_sub_cancel], fun h ↦ by rw [h, sub_sub_cancel]⟩

/-- **Isomorphism classes of rank-one connections on the punctured disc.** Over a coefficient
ring `R` that is an integral domain and a `ℚ`-algebra, for instance a field of characteristic
zero, the connections `d + a dt` and `d + a' dt` are isomorphic in the gauge groupoid of `𝔾ₘ`
exactly when `a` and `a'` have the same irregular part, the coefficients below `t⁻¹`, and
residues differing by an integer. -/
theorem isIsomorphic_gaugeGroupoid_iff
    {A A' : Derivation k k[T;T⁻¹] (Bialgebra.CounitAlgebra k k[T;T⁻¹] R⸨X⸩)} :
    IsIsomorphic (Derivation.GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) A)
        (Derivation.GaugeGroupoid.objEquiv _ A') ↔
      (∀ n < -1, (tangentLinearEquiv A).coeff n = (tangentLinearEquiv A').coeff n) ∧
        ∃ m : ℤ, (tangentLinearEquiv A).coeff (-1) - (tangentLinearEquiv A').coeff (-1) = m :=
  Derivation.GaugeGroupoid.isIsomorphic_objEquiv_iff.trans exists_pointGauge_eq_iff

end Classification

end TauCeti.MultiplicativeGroup
