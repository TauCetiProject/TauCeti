/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MaximalIdealPoint
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.Huber.Restricted.Noetherian
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Complete
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.ResidueField

/-!
# Classical points specialize to closed points

Let `K` be a complete nontrivially normed field with an ultrametric norm, `A` a nonarchimedean
topological `K`-algebra and `sp : Spa(A, A°) → Spec(A° / A°°)` the specialization map to the
spectrum of the canonical reduction (`TauCeti.ValuationSpectrum.canonicalSpecialization`). This
file shows that `sp` sends every classical point to a closed point: for a closed maximal ideal `𝔪`
of `A` whose residue field `L = A ⧸ 𝔪` is finite over `K`, the specialization of the classical
point `x_𝔪` (`TauCeti.ValuationSpectrum.maximalIdealPoint`) is a maximal ideal of `A° / A°°`.
For `A` topologically of finite type over `K` this applies to every maximal ideal of `A`.

The point `x_𝔪` compares elements of `A` by the spectral norms of their residues in `L`. Let
`a ∈ A°` and let `ā` be its residue. Since `x_𝔪` is at most `1` on `A°`, the spectral norm of
`ā` is at most `1`, so every coefficient of the minimal polynomial `f` of `ā` over `K` has norm
at most `1` (`spectralValue_le_one_iff`). Evaluating `f`, with coefficients read in `𝒪[K]`, at `a`
gives an element of `A°` whose residue is `f(ā) = 0`; it has value `0 < 1` at `x_𝔪`, so it lies
in the centre of `x_𝔪` on `A°`. Hence, modulo `sp(x_𝔪)`, the class of `a` is a root of the
reduction of `f`, a monic polynomial over the residue field `𝓀[K]`. The quotient of `A° / A°°`
by `sp(x_𝔪)` is therefore a domain integral over the field `𝓀[K]`, and so a field.

For the rational points of the closed polydisc the corresponding statement is
`TauCeti.ValuationSpectrum.isMaximal_canonicalSpecialization_normClassicalPoint`; the argument here
also covers classical points whose residue field is a proper finite extension of `K`.

## Main results

* `TauCeti.ValuationSpectrum.isIntegral_quotient_canonicalSpecialization_maximalIdealPoint`: the
  quotient of the canonical reduction by the specialization of a classical point is integral over
  `𝓀[K]`.
* `TauCeti.ValuationSpectrum.isMaximal_canonicalSpecialization_maximalIdealPoint`: classical
  points specialize to closed points of the spectrum of the canonical reduction.
* `TauCeti.ValuationSpectrum.isMaximal_canonicalSpecialization_maximalSpectrumToSpa`: the same for
  the classical points of a `K`-algebra topologically of finite type.

## References

* B. Bhatt and D. Hansen, *The six functors for Zariski-constructible sheaves in rigid geometry*,
  arXiv:2101.09759v2, Proposition 2.2 and its proof, pp. 6–7.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber Polynomial IsLocalRing
open scoped NormedField Valued

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [Algebra K A]
  [ContinuousSMul K A]

section MaximalIdeal

attribute [local instance] Ideal.Quotient.field

variable {𝔪 : Ideal A} [𝔪.IsMaximal] [FiniteDimensional K (A ⧸ 𝔪)]

/-- The class of `a ∈ A°` modulo the specialization of the classical point at `𝔪` is integral
over `𝓀[K]`: it is a root of the reduction of the minimal polynomial over `K` of the residue of
`a` in `A ⧸ 𝔪`, whose coefficients lie in `𝒪[K]`. -/
private theorem isIntegral_mk_mk_canonicalSpecialization_maximalIdealPoint
    (h𝔪 : IsClosed (𝔪 : Set A)) (a : powerBoundedSubring A) :
    IsIntegral 𝓀[K]
      (Ideal.Quotient.mk (canonicalSpecialization (maximalIdealPoint K 𝔪 h𝔪)).asIdeal
        (Ideal.Quotient.mk (topologicallyNilpotentIdeal A) a)) := by
  set x := maximalIdealPoint K 𝔪 h𝔪
  set y := Ideal.Quotient.mk 𝔪 (a : A)
  -- the residue of `a` has spectral norm at most `1`, since `x` is at most `1` on `A°`
  have hy : spectralNorm K (A ⧸ 𝔪) y ≤ 1 := by
    simpa only [map_one, spectralNorm_one] using
      (maximalIdealPoint_vle_iff h𝔪 a 1).mp (((mem_spa_iff _ _).mp x.property).2 a a.property)
  -- so the minimal polynomial `f` of the residue has coefficients in `𝒪[K]`
  have hf : (minpoly K y).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral y)
  have hsub : ((minpoly K y).coeffs : Set K) ⊆ 𝒪[K] := fun c hc ↦ by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact Valued.integer.mem_iff_norm_le_one.mpr ((spectralValue_le_one_iff hf).mp hy n)
  set g := (minpoly K y).toSubring 𝒪[K] hsub
  refine ⟨g.map (residue 𝒪[K]), ((monic_toSubring _ _ hsub).mpr hf).map _, ?_⟩
  -- the evaluation of `g` at `a` lies in `A°` and has residue `f(y) = 0` in `A ⧸ 𝔪`
  set b := g.eval₂ (integerToPowerBounded K A) a
  have hb : Ideal.Quotient.mk 𝔪 (b : A) = 0 := by
    have hψ : ((Ideal.Quotient.mk 𝔪).comp (powerBoundedSubring A).subtype).comp
        (integerToPowerBounded K A) = (algebraMap K (A ⧸ 𝔪)).comp (𝒪[K]).subtype :=
      RingHom.ext fun c ↦ by simp [Ideal.Quotient.mk_algebraMap]
    have := hom_eval₂ g (integerToPowerBounded K A)
      ((Ideal.Quotient.mk 𝔪).comp (powerBoundedSubring A).subtype) a
    rw [hψ, ← eval₂_map, map_toSubring] at this
    exact this.trans (minpoly.aeval K y)
  -- so it has value `0 < 1` at `x` and its class lies in the specialization of `x`
  have hbQ : Ideal.Quotient.mk (topologicallyNilpotentIdeal A) b ∈
      (canonicalSpecialization x).asIdeal := by
    rw [mk_mem_canonicalSpecialization_asIdeal_iff, maximalIdealPoint_valuation_lt_one_iff, hb,
      spectralNorm_zero]
    exact one_pos
  -- `𝒪[K] → 𝓀[K] → (A° / A°°) ⧸ sp(x)` is reduction of `𝒪[K] → A°`
  have hres : (algebraMap 𝓀[K] (CanonicalReduction A ⧸ (canonicalSpecialization x).asIdeal)).comp
      (residue 𝒪[K]) = (Ideal.Quotient.mk _).comp
        ((Ideal.Quotient.mk (topologicallyNilpotentIdeal A)).comp (integerToPowerBounded K A)) :=
    RingHom.ext fun c ↦ by
      simp [IsScalarTower.algebraMap_apply 𝓀[K] (CanonicalReduction A)
        (CanonicalReduction A ⧸ (canonicalSpecialization x).asIdeal)]
  rw [eval₂_map, hres, ← Ideal.Quotient.eq_zero_iff_mem.mpr hbQ, hom_eval₂, hom_eval₂]

/-- **The quotient of the canonical reduction by the specialization of a classical point is
integral over `𝓀[K]`.** For a closed maximal ideal `𝔪` of `A` whose residue field is finite over
`K`, the quotient of `A° / A°°` by the specialization of the classical point at `𝔪` is integral
over the residue field `𝓀[K]` of `K`. -/
theorem isIntegral_quotient_canonicalSpecialization_maximalIdealPoint
    (h𝔪 : IsClosed (𝔪 : Set A)) :
    Algebra.IsIntegral 𝓀[K]
      (CanonicalReduction A ⧸ (canonicalSpecialization (maximalIdealPoint K 𝔪 h𝔪)).asIdeal) :=
  ⟨fun s ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact isIntegral_mk_mk_canonicalSpecialization_maximalIdealPoint h𝔪 a⟩

/-- **Classical points specialize to closed points.** For a closed maximal ideal `𝔪` of `A` whose
residue field is finite over `K`, the specialization of the classical point at `𝔪` is a maximal
ideal of the canonical reduction `A° / A°°`. -/
theorem isMaximal_canonicalSpecialization_maximalIdealPoint (h𝔪 : IsClosed (𝔪 : Set A)) :
    (canonicalSpecialization (maximalIdealPoint K 𝔪 h𝔪)).asIdeal.IsMaximal := by
  have := isIntegral_quotient_canonicalSpecialization_maximalIdealPoint (K := K) h𝔪
  have hS := isField_of_isIntegral_of_isField' (R := 𝓀[K])
    (S := CanonicalReduction A ⧸ (canonicalSpecialization (maximalIdealPoint K 𝔪 h𝔪)).asIdeal)
    (Field.toIsField _)
  exact Ideal.Quotient.maximal_of_isField _ hS

end MaximalIdeal

section TopologicallyFiniteType

attribute [local instance] Ideal.Quotient.field MaximalSpectrum.isMaximal

/-- **The classical points of an affinoid `K`-algebra specialize to closed points.** For `A`
topologically of finite type over `K`, the specialization of the classical point at every maximal
ideal of `A` is a maximal ideal of the canonical reduction `A° / A°°`. -/
theorem isMaximal_canonicalSpecialization_maximalSpectrumToSpa
    (hA : IsTopologicallyFiniteType (algebraMap K A)) (𝔪 : MaximalSpectrum A) :
    (canonicalSpecialization (maximalSpectrumToSpa K hA 𝔪)).asIdeal.IsMaximal := by
  have := hA.finite_quotient_of_isMaximal 𝔪.asIdeal
  -- the classical point at `𝔪` is the point with support `𝔪`
  rw [(eq_maximalIdealPoint_iff (K := K) (hA.isClosed_ideal 𝔪.asIdeal) _).mpr
    (supp_maximalSpectrumToSpa (hA := hA) 𝔪)]
  exact isMaximal_canonicalSpecialization_maximalIdealPoint _

end TopologicallyFiniteType

end TauCeti.ValuationSpectrum
