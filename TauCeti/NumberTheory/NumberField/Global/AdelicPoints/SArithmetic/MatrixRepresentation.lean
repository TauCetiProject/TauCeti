/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion.IntegralPoints
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic.Morphism

/-!
# Arithmetic subgroups and faithful matrix representations

Let `K` be the fraction field of a Dedekind domain `R` with compact local integers, for instance
`R = ℤ`, and let `G` be an affine group over `K` with a closed immersion `G → GL_N`, that is, a
faithful matrix representation. For a ring `A` with a map to `K`, the group `G(K) ∩ GL_N(A)` is
`TauCeti.GeneralLinear.ClosedImmersion.integralPoints`.

The group `G(K) ∩ GL_N(R)` is an arithmetic subgroup of `G(K)`, and `G(K) ∩ GL_N(𝒪_{K,S})` is an
`S`-arithmetic one. So a subgroup of `G(K)` is arithmetic exactly when it is commensurable with
`G(K) ∩ GL_N(R)` for one, or for every, faithful matrix representation, and likewise for
`S`-arithmetic subgroups and `G(K) ∩ GL_N(𝒪_{K,S})`. For arithmetic subgroups this is the classical
definition.

## Main results

* `TauCeti.GeneralLinear.ClosedImmersion.isSArithmetic_integralPoints_integer`:
  `G(K) ∩ GL_N(𝒪_{K,S})` is `S`-arithmetic.
* `TauCeti.GeneralLinear.ClosedImmersion.isSArithmetic_integralPoints`: `G(K) ∩ GL_N(R)` is
  arithmetic.
* `TauCeti.GeneralLinear.ClosedImmersion.commensurable_integralPoints_integer`,
  `TauCeti.GeneralLinear.ClosedImmersion.commensurable_integralPoints`: independence of the
  representation.
* `TauCeti.GeneralLinear.ClosedImmersion.isSArithmetic_iff_commensurable_integralPoints_integer`:
  `S`-arithmetic subgroups are those commensurable with `G(K) ∩ GL_N(𝒪_{K,S})`.
* `TauCeti.GeneralLinear.ClosedImmersion.isSArithmetic_iff_commensurable_integralPoints`:
  arithmetic subgroups are those commensurable with `G(K) ∩ GL_N(R)`.

## References

* V. Platonov and A. Rapinchuk, *Algebraic groups and number theory*, §4.4, pp. 205–206.
* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3, p. 33.
-/

public section

open IsDedekindDomain
open TauCeti.AdelicPoints (IsSArithmetic)
open TauCeti.IntegralModel (SIntegerModel)

namespace TauCeti.GeneralLinear.ClosedImmersion

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H] (e e' : ClosedImmersion K H)

/-- The `S`-integral points in a matrix representation are the preimage of the `S`-integral points
of the standard model of `GL_N`. -/
theorem integralPoints_integer_eq_comap_globalPoints (S : Set (HeightOneSpectrum R)) :
    e.integralPoints (S.integer K) =
      ((SIntegerModel.generalLinear K e.dim S).globalPoints S subset_rfl).comap
        (BialgHom.mapDomain e.coord) := by
  ext g
  rw [Subgroup.mem_comap, SIntegerModel.mem_globalPoints_generalLinear_iff, ← onPoints_eq]
  exact e.mem_integralPoints_iff.trans MonoidHom.mem_range.symm

/-- The `R`-integral points in a matrix representation are the `S`-integral ones for `S = ∅`. -/
theorem integralPoints_integer_empty :
    e.integralPoints ((∅ : Set (HeightOneSpectrum R)).integer K) = e.integralPoints R := by
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2
    (IsFractionRing.injective R K)
  refine e.integralPoints_eq_of_range_eq (Subring.ext fun x ↦ ?_)
  rw [Subalgebra.range_algebraMap, Subalgebra.mem_toSubring]
  exact Set.mem_integer_empty_iff K

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

/-- **The `S`-integral points in a faithful matrix representation are `S`-arithmetic.** -/
theorem isSArithmetic_integralPoints_integer (S : Set (HeightOneSpectrum R)) :
    IsSArithmetic S (e.integralPoints (S.integer K)) := by
  rw [integralPoints_integer_eq_comap_globalPoints]
  exact ((SIntegerModel.generalLinear K e.dim S).isSArithmetic_globalPoints
    subset_rfl).comap_mapDomain e.surjective

/-- **Independence of the representation**, for `S`-integral points: the `S`-integral points in two
faithful matrix representations are commensurable. -/
theorem commensurable_integralPoints_integer (S : Set (HeightOneSpectrum R)) :
    (e.integralPoints (S.integer K)).Commensurable (e'.integralPoints (S.integer K)) :=
  (e.isSArithmetic_integralPoints_integer S).commensurable
    (e'.isSArithmetic_integralPoints_integer S)

/-- **`S`-arithmetic subgroups by matrices**: a subgroup of `G(K)` is `S`-arithmetic exactly when it
is commensurable with the `S`-integral points in a given faithful matrix representation. -/
theorem isSArithmetic_iff_commensurable_integralPoints_integer (S : Set (HeightOneSpectrum R))
    {Γ : Subgroup (WithConv (H →ₐ[K] K))} :
    IsSArithmetic S Γ ↔ Γ.Commensurable (e.integralPoints (S.integer K)) :=
  ⟨fun h ↦ h.commensurable (e.isSArithmetic_integralPoints_integer S),
    (e.isSArithmetic_integralPoints_integer S).of_commensurable⟩

variable (R)

/-- **The integral points in a faithful matrix representation are arithmetic.** -/
theorem isSArithmetic_integralPoints :
    IsSArithmetic (∅ : Set (HeightOneSpectrum R)) (e.integralPoints R) :=
  e.integralPoints_integer_empty (R := R) ▸ e.isSArithmetic_integralPoints_integer ∅

/-- **Independence of the representation**: the integral points in two faithful matrix
representations are commensurable. -/
theorem commensurable_integralPoints :
    (e.integralPoints R).Commensurable (e'.integralPoints R) := by
  simpa only [integralPoints_integer_empty] using
    e.commensurable_integralPoints_integer e' (∅ : Set (HeightOneSpectrum R))

/-- **The classical definition of arithmetic subgroups**: a subgroup of `G(K)` is arithmetic exactly
when it is commensurable with the integral points in a given faithful matrix representation. -/
theorem isSArithmetic_iff_commensurable_integralPoints {Γ : Subgroup (WithConv (H →ₐ[K] K))} :
    IsSArithmetic (∅ : Set (HeightOneSpectrum R)) Γ ↔ Γ.Commensurable (e.integralPoints R) := by
  rw [e.isSArithmetic_iff_commensurable_integralPoints_integer, integralPoints_integer_empty]

end TauCeti.GeneralLinear.ClosedImmersion
