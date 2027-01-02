/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import TauCeti.RingTheory.RamificationInertia.Inertia
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Frobenius elements under extension of the base field

Let `L/K` be an algebraic extension with compatibly embedded algebraic closures and let
`G_L → G_K` be the restriction map `Field.absoluteGaloisGroup.mapOfAlgebra K L`. The embedding
`Kᵃˡᵍ → Lᵃˡᵍ` is an isomorphism and identifies the integral closures `O_K` and `O_L` of `𝓞 K` and
`𝓞 L`. So a prime `Q` of `O_L` gives a prime `Q_K` of `O_K`, and restriction maps the inertia group
of `Q` into that of `Q_K`.

Let `w` be the prime of `𝓞 L` below `Q`, `v` the prime of `𝓞 K` below `w`, and `f` the residue
degree of `w` over `v`. An arithmetic Frobenius `τ ∈ G_L` at `Q` acts on `O_L ⧸ Q` by
`x ↦ x ^ N(w)`, and `N(w) = N(v) ^ f`. So the restriction of `τ` to `Kᵃˡᵍ` is the `f`-th power of an
arithmetic Frobenius `σ ∈ G_K` at `Q_K`, up to an element of the inertia group of `Q_K`. For finite
Galois extensions and an unramified prime, where the inertia group is trivial, this is the equality
`NumberField.restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg`.

## Main definitions

* `TauCeti.GaloisRep.integralClosureEquivOfAlgebra`: the isomorphism `O_K ≃+* O_L`.

## Main results

* `TauCeti.GaloisRep.mapOfAlgebra_mem_decompositionGroup_iff`,
  `TauCeti.GaloisRep.mapOfAlgebra_mem_inertiaGroup_iff`: the decomposition and the inertia group of
  `Q` are the inverse images of those of `Q_K`.
* `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.mapOfAlgebra_mul_inv_pow_mem_inertiaGroup`: the
  restriction of a Frobenius is the `f`-th power of a Frobenius modulo inertia.
* `TauCeti.GaloisRep.exists_mem_frobeniusSet_mapOfAlgebra_mul_inv_pow_mem`: the same for the
  Frobenius elements at the places `w` and `v`, modulo a subgroup that contains inertia at `v`.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter I, §9.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace TauCeti.GaloisRep

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] [Algebra.IsAlgebraic K L]

/-- **The integral closures of `𝓞 K` and `𝓞 L` agree**: for `L/K` algebraic, the isomorphism from
the integral closure of `𝓞 K` in `Kᵃˡᵍ` to that of `𝓞 L` in `Lᵃˡᵍ` given by `Kᵃˡᵍ → Lᵃˡᵍ`. -/
def integralClosureEquivOfAlgebra :
    integralClosure (𝓞 K) (AlgebraicClosure K) ≃+* integralClosure (𝓞 L) (AlgebraicClosure L) :=
  (algebraicClosureAlgEquiv K L :
    AlgebraicClosure K ≃+* AlgebraicClosure L).integralClosureRingEquiv (𝓞 K) (𝓞 L)

@[simp]
theorem coe_integralClosureEquivOfAlgebra (x : integralClosure (𝓞 K) (AlgebraicClosure K)) :
    (integralClosureEquivOfAlgebra K L x : AlgebraicClosure L) =
      algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x := by
  simp [integralClosureEquivOfAlgebra]

/-- The isomorphism of integral closures intertwines the restriction of `τ ∈ G_L` to `Kᵃˡᵍ` with
`τ`. -/
-- Not a simp lemma: the `simpNF` linter would fail on the left side, where the search for a
-- `MulActionSemiHomClass` instance times out.
theorem integralClosureEquivOfAlgebra_mapOfAlgebra_smul (τ : Field.absoluteGaloisGroup L)
    (x : integralClosure (𝓞 K) (AlgebraicClosure K)) :
    integralClosureEquivOfAlgebra K L (Field.absoluteGaloisGroup.mapOfAlgebra K L τ • x) =
      τ • integralClosureEquivOfAlgebra K L x := by
  refine Subtype.ext ?_
  rw [coe_integralClosureEquivOfAlgebra, coe_smul_integralClosure, coe_smul_integralClosure,
    coe_integralClosureEquivOfAlgebra]
  exact absoluteGaloisGroup_mapOfAlgebra_commutes K L τ x

/-- The isomorphism of integral closures is compatible with the inclusion `𝓞 K → 𝓞 L`. -/
@[simp]
theorem integralClosureEquivOfAlgebra_algebraMap (x : 𝓞 K) :
    integralClosureEquivOfAlgebra K L (algebraMap (𝓞 K) _ x) =
      algebraMap (𝓞 L) _ (algebraMap (𝓞 K) (𝓞 L) x) := by
  refine Subtype.ext ?_
  -- Both sides are the image of `x` under `𝓞 K → K → L → Lᵃˡᵍ`.
  simp only [coe_integralClosureEquivOfAlgebra, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K),
    IsScalarTower.algebraMap_apply (𝓞 L) L (AlgebraicClosure L),
    ← IsScalarTower.algebraMap_apply K]
  rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 K) K L,
    ← IsScalarTower.algebraMap_apply K]

variable {L} in
/-- The ideal `Q_K` of `O_K` that corresponds to an ideal `Q` of `O_L` under the isomorphism
`O_K ≃+* O_L`: the elements of `O_K` whose image in `Lᵃˡᵍ` lies in `Q`. -/
abbrev comapOfAlgebra (Q : Ideal (integralClosure (𝓞 L) (AlgebraicClosure L))) :
    Ideal (integralClosure (𝓞 K) (AlgebraicClosure K)) :=
  Q.comap (integralClosureEquivOfAlgebra K L : integralClosure (𝓞 K) (AlgebraicClosure K) →+*
    integralClosure (𝓞 L) (AlgebraicClosure L))

variable {L} (Q : Ideal (integralClosure (𝓞 L) (AlgebraicClosure L)))

/-- The ideal of `𝓞 K` below `Q_K` is the ideal below `Q`. -/
@[simp]
theorem under_comapOfAlgebra :
    (comapOfAlgebra K Q).under (𝓞 K) = (Q.under (𝓞 L)).under (𝓞 K) := by
  ext x
  simp

/-- The correspondence `Q ↦ Q_K` is equivariant for the restriction map `G_L → G_K`. -/
@[simp]
theorem comapOfAlgebra_smul (τ : Field.absoluteGaloisGroup L) :
    comapOfAlgebra K (τ • Q) =
      Field.absoluteGaloisGroup.mapOfAlgebra K L τ • comapOfAlgebra K Q := by
  ext x
  simp [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    integralClosureEquivOfAlgebra_mapOfAlgebra_smul]

variable {K Q}

/-- The decomposition group of `Q` consists of the elements of `G_L` whose restriction lies in the
decomposition group of `Q_K`. -/
theorem mapOfAlgebra_mem_decompositionGroup_iff {τ : Field.absoluteGaloisGroup L} :
    Field.absoluteGaloisGroup.mapOfAlgebra K L τ ∈ decompositionGroup K (comapOfAlgebra K Q) ↔
      τ ∈ decompositionGroup L Q := by
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← comapOfAlgebra_smul]
  exact (Ideal.comap_injective_of_surjective _
    (integralClosureEquivOfAlgebra K L).surjective).eq_iff

/-- The inertia group of `Q` consists of the elements of `G_L` whose restriction lies in the inertia
group of `Q_K`. -/
theorem mapOfAlgebra_mem_inertiaGroup_iff {τ : Field.absoluteGaloisGroup L} :
    Field.absoluteGaloisGroup.mapOfAlgebra K L τ ∈ inertiaGroup K (comapOfAlgebra K Q) ↔
      τ ∈ inertiaGroup L Q := by
  rw [Ideal.mem_inertia, Ideal.mem_inertia, (integralClosureEquivOfAlgebra K L).surjective.forall]
  simp [← integralClosureEquivOfAlgebra_mapOfAlgebra_smul]

/-- **The restriction of a Frobenius is a power of a Frobenius modulo inertia.** Let `Q`
be a prime of `O_L`. If `τ ∈ G_L` is an arithmetic Frobenius at `Q` and `σ ∈ G_K` is one at `Q_K`,
then the restriction of `τ` to `Kᵃˡᵍ` is `σ ^ f` up to an element of the inertia group of `Q_K`,
where `f` is the residue degree over `K` of the prime of `L` below `Q`. -/
theorem IsArithFrobAtIntegralPrime.mapOfAlgebra_mul_inv_pow_mem_inertiaGroup [Q.IsPrime]
    {τ : Field.absoluteGaloisGroup L} (hτ : IsArithFrobAtIntegralPrime τ Q)
    {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobAtIntegralPrime σ (comapOfAlgebra K Q)) :
    Field.absoluteGaloisGroup.mapOfAlgebra K L τ * (σ ^ (Q.under (𝓞 L)).inertiaDeg (𝓞 K))⁻¹ ∈
      inertiaGroup K (comapOfAlgebra K Q) := by
  have : Finite (𝓞 L ⧸ Q.under (𝓞 L)) := hτ.finite_quotient
  have hcard := Ideal.cardQuot_pow_inertiaDeg_of_finite ((Q.under (𝓞 L)).under (𝓞 K))
    (Q.under (𝓞 L))
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply, ← under_comapOfAlgebra] at hcard
  exact hσ.mul_inv_pow_mem_inertia_comap hτ
    (integralClosureEquivOfAlgebra_mapOfAlgebra_smul K L τ) hcard.symm

/-- **Frobenius elements at `w` restrict to `f`-th powers of Frobenius elements at `v`.** Let `w` be
a finite place of `L`, `v` the place of `K` below it and `f` the residue degree. Let `N` be a
subgroup of `G_K` that contains the inertia groups above `v`. Then the restriction to `Kᵃˡᵍ` of a
Frobenius element at `w` is `σ ^ f` modulo `N`, for a Frobenius element `σ` at `v`. -/
theorem exists_mem_frobeniusSet_mapOfAlgebra_mul_inv_pow_mem {w : HeightOneSpectrum (𝓞 L)}
    {N : Subgroup (Field.absoluteGaloisGroup K)}
    (hN : ∀ P : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K)), P.IsPrime →
      P.under (𝓞 K) = (w.under (𝓞 K)).asIdeal → inertiaGroup K P ≤ N)
    {τ : Field.absoluteGaloisGroup L} (hτ : τ ∈ frobeniusSet {w}) :
    ∃ σ ∈ frobeniusSet {w.under (𝓞 K)},
      Field.absoluteGaloisGroup.mapOfAlgebra K L τ * (σ ^ w.asIdeal.inertiaDeg (𝓞 K))⁻¹ ∈ N := by
  obtain ⟨w', hw', Q, hQ, hQw, hτ⟩ := mem_frobeniusSet.1 hτ
  rw [Set.mem_singleton_iff.1 hw'] at hQw
  have hmax : (comapOfAlgebra K Q).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (integralClosureEquivOfAlgebra K L).surjective
  have hv : (comapOfAlgebra K Q).under (𝓞 K) = (w.under (𝓞 K)).asIdeal := by
    rw [under_comapOfAlgebra, hQw, HeightOneSpectrum.under_asIdeal]
  have := RingOfIntegers.charZero_of_heightOneSpectrum (w.under (𝓞 K))
  have : Finite (𝓞 L ⧸ Q.under (𝓞 L)) := hτ.finite_quotient
  have : Finite (𝓞 K ⧸ (comapOfAlgebra K Q).under (𝓞 K)) := by
    rw [under_comapOfAlgebra]
    exact Ideal.finite_quotient_of_liesOver _ (Q.under (𝓞 L))
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime (comapOfAlgebra K Q)
  refine ⟨σ, mem_frobeniusSet.2 ⟨_, rfl, _, hmax, hv, hσ⟩, hN _ hmax.isPrime hv ?_⟩
  simpa only [hQw] using hτ.mapOfAlgebra_mul_inv_pow_mem_inertiaGroup hσ

end TauCeti.GaloisRep
