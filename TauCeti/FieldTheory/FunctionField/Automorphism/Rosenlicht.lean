/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding.GroupAction
import TauCeti.FieldTheory.FunctionField.Automorphism.GeometricGenusOne
import TauCeti.FieldTheory.FunctionField.Automorphism.ProjectiveStabilizer
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Automorphism
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Consequences.NormalGeneration
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Rosenlicht's finiteness theorem for automorphism groups

A function field of genus at least two has finitely many automorphisms, in every characteristic.
Over an algebraically closed field `k` this is
`TauCeti.finite_algEquiv_of_two_le_genus_of_isAlgClosed`, with no hypothesis on the characteristic
or on the Weierstrass points. Over an arbitrary field `k`, let `F / k` have exact constants and
genus `g ≥ 2`, and let `F' = F · K` for an algebraically closed algebraic extension `K / k`; if
`F' / K` has positive genus, then `F` has finitely many `k`-automorphisms
(`TauCeti.finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_pos`). Over a perfect field
the genus of `F'` is `g`, so a function field with exact constants and genus at least two over a
perfect field has finitely many automorphisms
(`TauCeti.finite_algEquiv_of_two_le_genus_of_perfectField`).

The proof over an algebraically closed field is Rosenlicht's. Let `W` be a canonical divisor. The
tricanonical class contains the pole divisor `D = (z)_∞ = 3W + div s` of a function `z` whose
section ring is generated in degree one
(`TauCeti.Divisor.IsRiemannRochDivisor.exists_poles_eq_three_nsmul_add_principal_and_le_pow`),
so the curve is embedded in the projective space of `L(D)`, of degree `6g - 6 ≥ 2g + 1`. Every
automorphism `σ` preserves the canonical class, hence acts on `L(D)` by a twist `f ↦ u σ(f)`. The
reduced stabilizer `G` in `GLₙ` of the equations of the embedded curve in one large degree is an
algebraic group whose rational points act on `L(D)` exactly by these twists
(`TauCeti.exists_forall_range_basePointsRepresentation_reduction_eq`). Its action on projective
space restricts to the curve, its rational points induce every automorphism of `F`, and its
identity component acts trivially on a curve of genus at least two
(`TauCeti.AlgebraicGeometry.twoChartModel.finite_algEquiv_of_forall_basePointsRepresentation`).

Over an arbitrary field, every `k`-automorphism of `F` extends to a `K`-automorphism of `F'`, and
distinct automorphisms have distinct extensions (`AlgEquiv.constantExtensionHom_injective`). When
`F' / K` has genus at least two, finiteness over `K` therefore descends to `F`; when the genus of
`F'` drops to one, finiteness is
`TauCeti.finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_eq_one`.

Both hypotheses of the general theorem are needed. An elliptic function field over `ℚ` with a
rational point of infinite order has infinitely many translations, and over a separably closed
imperfect field Rosenlicht's exceptional fields have exact constants, genus at least two and
infinitely many automorphisms, while their genus drops to zero over an algebraic closure
(`TauCeti.IsRosenlichtCoordinates.infinite_algEquiv`).

## Main results

* `TauCeti.finite_algEquiv_of_two_le_genus_of_isAlgClosed`: finiteness over an algebraically
  closed field.
* `TauCeti.finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_pos`: finiteness over an
  arbitrary field when the geometric genus is positive.
* `TauCeti.finite_algEquiv_of_two_le_genus_of_perfectField`: finiteness over a perfect field.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, Theorem, p. 4, and §3, p. 5.
-/

public section

namespace TauCeti

open _root_.CategoryTheory Divisor GeneralLinear Comodule AlgebraicGeometry.twoChartModel

universe u u' v v'

/-- Rosenlicht's theorem when `k` and `F` share a universe, so that the two-chart model of `F` is
a scheme over `k`. -/
private theorem finite_algEquiv_of_two_le_genus_of_isAlgClosed_of_univ {k F : Type u} [Field k]
    [Field F] [Algebra k F] [IsAlgClosed k] (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) :
    Finite (F ≃ₐ[k] F) := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  -- a tricanonical pole divisor `D = (z)_∞ = 3W + div s` with section ring generated in degree one
  obtain ⟨ω, hmem, hω⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF)
  have hrat : (genus k F : ℕ∞) ≤ {P : Place k F | P.degree = 1}.encard := by
    rw [(Place.infinite_setOf_degree_eq_one hF).encard_eq]
    exact le_top
  obtain ⟨z, s, hzs, hgen⟩ :=
    IsRiemannRochDivisor.exists_poles_eq_three_nsmul_add_principal_and_le_pow hF hrat
      (isRiemannRochDivisor_weilDifferentialDivisor hF hex hmem hω) hg
  have hdegz : degree (poles hF z) = 3 * (2 * genus k F - 2) := by
    rw [hzs, map_add, map_nsmul, degree_principal, degree_weilDifferentialDivisor hF hex hmem hω]
    simp
  have hzt : Transcendental k (z : F) := fun h ↦ by
    have : poles hF z = 0 := AlgebraicGeometry.WeilDivisor.ext fun P ↦ by
      simp [coeff_poles, P.ord_eq_zero_of_isAlgebraic h]
    rw [this, map_zero] at hdegz
    omega
  have hdeg : 2 * (genus k F : ℤ) + 1 ≤ degree (poles hF z) := by
    rw [hdegz]
    omega
  -- the reduced stabilizer of the equations of the embedded curve in one large degree
  have := finiteDimensional_riemannRochSpace hF (poles hF z)
  let b := Module.finBasis k (riemannRochSpace (poles hF z))
  obtain ⟨N, hN⟩ := exists_forall_range_basePointsRepresentation_reduction_eq hF hex hdeg b
  have hN := hN N le_rfl
  let G := CommHopfAlgCat.quotient (coordinateHopfAlgebra k (Module.finrank k
    (riemannRochSpace (poles hF z)))) (b.relationStabilizerHopfIdeal N)
  let := b.comoduleOfCoordinateBialgHom
    (CommHopfAlgCat.mkQuotient _ (b.relationStabilizerHopfIdeal N) ≫
      CommHopfAlgCat.mkQuotient G (HopfIdeal.reduction k G)).hom
  refine finite_algEquiv_of_forall_basePointsRepresentation
    (H := CommHopfAlgCat.quotient G (HopfIdeal.reduction k G)) hzt (fun n _ ↦ hgen n) hg
    (fun φ ↦ ?_) (fun σ ↦ ?_)
  · obtain ⟨σ, u, hu, h⟩ := hN.subset ⟨φ, rfl⟩
    exact ⟨σ, u, hu, h⟩
  · -- every automorphism preserves the canonical class, so it acts on `L(D)` by a twist
    have hu := eq_smul_sub_principal_pluricanonicalTwistUnit hF hex hmem hω hzs σ
    obtain ⟨φ, hφ⟩ := hN.superset ⟨σ, _, hu, rfl⟩
    exact ⟨_, hu, φ, hφ⟩

/-- **Rosenlicht's finiteness theorem over an algebraically closed field** (Rosenlicht, §2).
A function field of genus at least two over an algebraically closed field has finitely many
automorphisms. No hypothesis on the characteristic or on the Weierstrass points is needed: this
includes curves such as the Hermitian curve `y³ + y = x⁴` over an algebraic closure of `𝔽₃`, to
which the distinct-gap theorem `TauCeti.finite_algEquiv_of_two_le_genus` does not apply. -/
theorem finite_algEquiv_of_two_le_genus_of_isAlgClosed {k : Type u} {F : Type v} [Field k]
    [Field F] [Algebra k F] [IsAlgClosed k] (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) :
    Finite (F ≃ₐ[k] F) := by
  -- replace `F` by its copy `Shrink F` in the universe of `k`
  have : Small.{u} F := hF.small
  let e := (Shrink.algEquiv k F).symm
  have := finite_algEquiv_of_two_le_genus_of_isAlgClosed_of_univ (hF.of_algEquiv e)
    ((genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes).trans_ge hg)
  exact Finite.of_equiv _ (AlgEquiv.autCongr e).symm.toEquiv

/-- **Rosenlicht's finiteness theorem** (Rosenlicht, §3, p. 5, with §2). Let `F / k` be a
function field with exact constants and genus `g ≥ 2` over an arbitrary field `k`, and let
`F' = F · K` for an algebraically closed algebraic extension `K / k`. If `F' / K` has positive
genus, then `F` has finitely many `k`-automorphisms.

Neither hypothesis can be dropped. An elliptic function field over `ℚ` with a rational point of
infinite order has infinitely many translations, although `F' / K` has genus one. Rosenlicht's
exceptional fields over separably closed imperfect fields have exact constants, genus at least two
and infinitely many automorphisms, and their genus drops to zero over `K`. -/
theorem finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_pos {k : Type u}
    {K : Type u'} {F : Type v} {F' : Type v'} [Field k] [Field K] [Field F] [Field F']
    [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
    [IsScalarTower k K F'] [IsScalarTower k F F'] [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hc : constantCompositum F K F' = ⊤) (hg : 2 ≤ genus k F) (hK : 0 < genus K F') :
    Finite (F ≃ₐ[k] F) := by
  obtain hK | hK := (Nat.one_le_iff_ne_zero.mpr hK.ne').eq_or_lt
  · exact finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_eq_one hF hex hc hg hK.symm
  · have : Finite (F' ≃ₐ[K] F') :=
      finite_algEquiv_of_two_le_genus_of_isAlgClosed (hF.of_constantCompositum_eq_top hc) hK
    exact finite_algEquiv_of_constantCompositum_eq_top hex hc

/-- **Rosenlicht's finiteness theorem over a perfect field.** A function field with exact
constants and genus at least two over a perfect field has finitely many automorphisms, in every
characteristic. Perfectness cannot be dropped: Rosenlicht's exceptional fields over separably
closed imperfect fields have exact constants, genus at least two and infinitely many
automorphisms. -/
theorem finite_algEquiv_of_two_le_genus_of_perfectField {k F : Type*} [Field k] [Field F]
    [Algebra k F] [PerfectField k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 2 ≤ genus k F) : Finite (F ≃ₐ[k] F) := by
  -- the compositum `F' = F · K` of `F` with the algebraic closure `K` of `k` inside that of `F`
  let Ω := AlgebraicClosure F
  let K := algebraicClosure k Ω
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let F' := constantCompositum F K Ω
  let := constantCompositumAlgebra F K Ω
  have := isScalarTower_constantCompositum F K Ω
  have := isScalarTower_base_constantCompositum k F K Ω
  have hc : constantCompositum F K F' = ⊤ := (constantCompositum_eq_top_iff F K Ω F').2 rfl
  -- `K / k` is separable, so `F' / K` keeps the genus `g`
  have hg' : genus K F' = genus k F := genus_eq_genus_of_constantCompositum_eq_top hF hex hc
  exact finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_pos hF hex hc hg (by omega)

end TauCeti
