/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.Elliptic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Automorphism
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Orbit

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Nonsmooth
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.SmoothLocus
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.RingTheory.Algebraic.Cardinality
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Automorphism groups when the geometric genus is one

Let `F / k` be a function field with exact constants, let `K` be an algebraically closed algebraic
extension of `k` and let `F' = F · K`. Suppose that `F' / K` has genus one, as happens in positive
characteristic for some fields of genus at least two over an imperfect `k`. Then a group `H` of
`k`-automorphisms of `F` is finite exactly when one place of `F` (equivalently, every place) has a
finite `H`-orbit.

Every `k`-automorphism of `F` extends uniquely to a `K`-automorphism of `F'`, giving an injective
homomorphism `Aut(F / k) → Aut(F' / K)` (`AlgEquiv.constantExtensionHom`). A place `Q` of `F'`
over `P` has a finite orbit under the extended group exactly when `P` has a finite orbit
(`TauCeti.Place.finite_orbit_iff_of_constantCompositum_eq_top`). Over the algebraically closed
`K` the place `Q` is rational, and in the genus-one field `F' / K` a group of automorphisms is
finite exactly when a rational place has a finite orbit, because the translations act freely on
rational places (`TauCeti.Place.finite_iff_finite_orbit_of_genus_eq_one`).

If moreover `F / k` has genus `g ≥ 2`, then `F` has finitely many `k`-automorphisms. This is the
case `g(F' / K) = 1` of Rosenlicht's theorem that a function field of genus at least two has
finitely many automorphisms when `F' / K` has positive genus. The genus drop from `g` to `1` forces
a place of `F` lying under a nonsmooth point of the regular model of `F`
(`TauCeti.AlgebraicGeometry.twoChartModel.exists_place_notMem_smoothLocus_of_genus_lt`). Every
place under a nonsmooth point has a finite orbit under the automorphisms
(`TauCeti.AlgebraicGeometry.twoChartModel.finite_orbit_of_notMem_smoothLocus`): if `F / k` is
separably generated the nonsmooth points are finitely many and the automorphisms permute them,
and otherwise Rosenlicht's criterion already makes the automorphism group finite. The regular model
is a scheme over `k`, so the argument first replaces `F` and `K` by copies in the universe of `k`;
the theorem itself places `k`, `K`, `F` and `F'` in arbitrary universes.

## Main results

* `TauCeti.Place.finite_iff_finite_orbit_of_genus_constantCompositum_eq_one`: a group of
  automorphisms is finite exactly when the orbit of a given place is finite.
* `TauCeti.Place.finite_algEquiv_iff_finite_orbit_of_genus_constantCompositum_eq_one`: the same for
  the whole automorphism group.
* `TauCeti.finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_eq_one`: in genus at least
  two, the automorphism group is finite.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, p. 5.
-/

public section

namespace TauCeti.Place

open MulAction

variable {k K F F' : Type*} [Field k] [Field K] [Field F] [Field F']
  [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
  [IsScalarTower k K F'] [IsScalarTower k F F'] [Algebra.IsAlgebraic k K] [IsAlgClosed K]

/-- **Finite automorphism groups when the geometric genus is one** (Rosenlicht, §3, p. 5). Let
`F / k` be a function field with exact constants and `F' = F · K` for an algebraically closed
algebraic extension `K / k`. If `F' / K` has genus one, a group `H` of `k`-automorphisms of `F` is
finite exactly when the `H`-orbit of the place `P` is finite. -/
theorem finite_iff_finite_orbit_of_genus_constantCompositum_eq_one (P : Place k F)
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hc : constantCompositum F K F' = ⊤) (hg : genus K F' = 1) (H : Subgroup (F ≃ₐ[k] F)) :
    Finite H ↔ (orbit H P).Finite := by
  refine ⟨fun _ ↦ Set.finite_range _, fun hP ↦ ?_⟩
  have := isAlgebraic_of_constantCompositum_eq_top (k := k) hc
  have hF' := hF.of_constantCompositum_eq_top hc
  -- the extension of automorphisms to `F'`, restricted to `H`
  let ρ : H →* (F' ≃ₐ[K] F') := (AlgEquiv.constantExtensionHom hex hc).comp H.subtype
  have hρ : Function.Injective ρ :=
    (AlgEquiv.constantExtensionHom_injective hex hc).comp H.subtype_injective
  -- a place `Q` of `F'` over `P`; it is rational because `K` is algebraically closed
  obtain ⟨Q, rfl⟩ := restrict_surjective (k := k) (F := F) hF' P
  have hQ : (orbit ρ.range Q).Finite :=
    (finite_orbit_iff_of_constantCompositum_eq_top Q hF hc H ρ fun σ x ↦ by
      simp [ρ]).mpr hP
  have := (Q.finite_iff_finite_orbit_of_genus_eq_one hF' hg
    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF') ρ.range).mpr hQ
  exact Finite.of_equiv _ (MonoidHom.ofInjective hρ).toEquiv.symm

/-- **The automorphism group when the geometric genus is one** (Rosenlicht, §3, p. 5). Let
`F / k` be a function field with exact constants and `F' = F · K` for an algebraically closed
algebraic extension `K / k`. If `F' / K` has genus one, then `F` has finitely many
`k`-automorphisms exactly when the place `P` has a finite orbit under them. -/
theorem finite_algEquiv_iff_finite_orbit_of_genus_constantCompositum_eq_one (P : Place k F)
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hc : constantCompositum F K F' = ⊤) (hg : genus K F' = 1) :
    Finite (F ≃ₐ[k] F) ↔ (orbit (F ≃ₐ[k] F) P).Finite := by
  refine ⟨fun _ ↦ Set.finite_range _, fun hP ↦ Subgroup.topEquiv.finite_iff.mp ?_⟩
  -- the orbit under the subgroup `⊤` is contained in the orbit under the whole group
  exact (P.finite_iff_finite_orbit_of_genus_constantCompositum_eq_one hF hex hc hg ⊤).mpr
    (hP.subset (orbit_subgroup_subset ⊤ P))

end TauCeti.Place

open scoped IntermediateField

namespace TauCeti

universe u u' v v'

/-- The finiteness theorem when `k` and `F` share a universe, so that the regular model of `F` is a
scheme over `k`. -/
private theorem finite_algEquiv_of_genus_constantCompositum_eq_one_of_univ {k F : Type u}
    {K : Type u'} {F' : Type*} [Field k] [Field F] [Field K] [Field F'] [Algebra k K]
    [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F'] [IsScalarTower k K F']
    [IsScalarTower k F F'] [Algebra.IsAlgebraic k K] [IsAlgClosed K] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hc : constantCompositum F K F' = ⊤)
    (hg : 2 ≤ genus k F) (hK : genus K F' = 1) : Finite (F ≃ₐ[k] F) := by
  -- the scheme-theoretic genus-drop argument needs the constants in the universe of `k`, so pass
  -- to the copy `Shrink K` of `K`, which generates the same subfield of `F'`
  have : Small.{u} K := Algebra.IsAlgebraic.small k K
  let e := Shrink.algEquiv k K
  have : Algebra.IsAlgebraic k (Shrink.{u} K) := e.symm.isAlgebraic
  let f : Shrink.{u} K →ₐ[k] F' := (IsScalarTower.toAlgHom k K F').comp e.toAlgHom
  let : Algebra (Shrink.{u} K) F' := f.toRingHom.toAlgebra
  have : IsScalarTower k (Shrink.{u} K) F' := IsScalarTower.of_algHom f
  have hrange : Set.range (algebraMap (Shrink.{u} K) F') = Set.range (algebraMap K F') :=
    e.surjective.range_comp (algebraMap K F')
  have hK₀ : genus (Shrink.{u} K) F' = 1 := by
    rw [← hK]
    exact (genus_eq_of_ringEquiv e.toRingEquiv (RingEquiv.refl F') fun _ ↦ (rfl)).symm
  -- the genus drops from `g ≥ 2` to `1`, so some place lies under a nonsmooth point of the
  -- regular model, and the nonsmooth points have finite orbits
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  obtain ⟨P, hP⟩ := AlgebraicGeometry.twoChartModel.exists_place_notMem_smoothLocus_of_genus_lt
    (hF := hF) (hx := hx.ne_zero) (K := Shrink.{u} K) (E := F') hx hex
    (by rwa [constantCompositum_def, hrange, ← constantCompositum_def]) (by omega)
  exact (Place.finite_algEquiv_iff_finite_orbit_of_genus_constantCompositum_eq_one P hF hex hc
    hK).mpr (AlgebraicGeometry.twoChartModel.finite_orbit_of_notMem_smoothLocus hx hex P hP)

/-- **Finite automorphism groups when the geometric genus is one** (Rosenlicht, §3, p. 5). Let
`F / k` be a function field with exact constants and genus `g ≥ 2` over an arbitrary field `k`, and
let `F' = F · K` for an algebraically closed algebraic extension `K / k`. If `F' / K` has genus
one, then `F` has finitely many `k`-automorphisms.

Such a genus drop happens only over imperfect `k`: over an algebraic closure of `𝔽₃(t)`, the field
of `y² = (x³ − t)(x² − 1)`, of genus two, acquires genus one. The hypothesis `g ≥ 2` cannot be
dropped: an elliptic function field over `ℚ` with a rational point of infinite order has infinitely
many translations. -/
theorem finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_eq_one {k : Type u}
    {K : Type u'} {F : Type v} {F' : Type v'} [Field k] [Field K] [Field F] [Field F']
    [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
    [IsScalarTower k K F'] [IsScalarTower k F F'] [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hc : constantCompositum F K F' = ⊤) (hg : 2 ≤ genus k F) (hK : genus K F' = 1) :
    Finite (F ≃ₐ[k] F) := by
  -- replace `F` by its copy `Shrink F` in the universe of `k`, through `e : Shrink F ≃ₐ[k] F`
  have : Small.{u} F := by
    obtain ⟨x, hx⟩ := hF.exists_transcendental
    have := hF.finiteDimensional_adjoin hx
    have : Small.{u} k⟮x⟯ := small_of_surjective (RatFunc.algEquivOfTranscendental x hx).surjective
    exact Module.Finite.small k⟮x⟯ F
  let e := Shrink.algEquiv k F
  let f : Shrink.{u} F →ₐ[k] F' := (IsScalarTower.toAlgHom k F F').comp e.toAlgHom
  let : Algebra (Shrink.{u} F) F' := f.toRingHom.toAlgebra
  have : IsScalarTower k (Shrink.{u} F) F' := IsScalarTower.of_algHom f
  have hrange : (algebraMap (Shrink.{u} F) F').range = (algebraMap F F').range :=
    SetLike.coe_injective (e.surjective.range_comp (algebraMap F F'))
  have : Algebra.EssFiniteType k (Shrink.{u} F) :=
    (Algebra.EssFiniteType.iff_of_algEquiv e).2 hF.essFiniteType
  have hF₀ : IsFunctionField k (Shrink.{u} F) := by
    rw [isFunctionField_iff_trdeg_eq_one]
    apply Cardinal.lift_injective.{v}
    rw [e.lift_trdeg_eq, hF.trdeg_eq_one, Cardinal.lift_one, Cardinal.lift_one]
  have := finite_algEquiv_of_genus_constantCompositum_eq_one_of_univ (K := K) hF₀
    (hex.of_ringEquiv (RingEquiv.refl k) e.symm.toRingEquiv e.symm.commutes)
    ((constantCompositum_eq_top_iff_of_range_eq _ K F' hrange).2 hc)
    (by rwa [← genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes]) hK
  exact Finite.of_equiv _ e.autCongr.toEquiv

end TauCeti
