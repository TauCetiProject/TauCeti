/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RingTheory.Henselian.Strict
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.FieldTheory.GaloisCohomology.Kummer.Adic
import TauCeti.FieldTheory.GaloisCohomology.Kummer.CohomologicalDimension
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.StrictHenselian
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Topology
import TauCeti.RingTheory.Valuation.StrictlyHenselian
import TauCeti.RingTheory.Valuation.ValuationSubring.ValueGroupMap
import TauCeti.Topology.Algebra.Group.Profinite.Free.CohomologicalDimension

/-!
# The cohomological dimension of inertia

Let `K` be a field with a valuation subring `A` whose value group has rational rank at most one, for
instance a discrete valuation ring with fraction field `K`, and let `ℓ` be a prime invertible in
`A`. We bound the `ℓ`-cohomological dimension of the Galois group of a strictly henselian `K`, and
of the inertia group of a place of the separable closure `Kˢ`, by one.

Suppose that `A` is strictly henselian. Then `K` contains the `ℓ`-power roots of unity, and a
compatible system of `ℓ`-power roots of an element `ϖ ∈ Kˣ` gives a continuous homomorphism
`G_K → ℤ_ℓ`. Choose `ϖ` such that its value generates the value group up to torsion. In every
algebraic extension of `K` containing the chosen roots, all elements are `ℓ`-th powers, so the
kernel of the homomorphism has `ℓ`-cohomological dimension zero, and `cd_ℓ G_K ≤ 1`.

For a place `B` of `Kˢ`, with no hypothesis on `K` other than the one on the value group, the fixed
field of the inertia group is strictly henselian, and the bound applies to it. In particular
`H²(I, M) = 0` for the inertia group `I` and a discrete `I`-module `M` killed by an integer
invertible in `B`. For a henselian discrete valuation ring this makes the Hochschild–Serre edge map
`ker (H²(G_K, M) → H²(I, M)) → H¹(G_K ⧸ I, H¹(I, M))`, which is
`TauCeti.ContCohomology.hochschildSerreEdge`, defined on all of `H²(G_K, M)`.

## Main results

* `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isStrictlyHenselianLocalRing`:
  `cd_ℓ G_K ≤ 1` for a strictly henselian valuation subring of `K`.
* `TauCeti.cohomologicalDimensionAt_inertiaGroup_le_one`: `cd_ℓ I ≤ 1` for the inertia group `I` of
  a place of `Kˢ`.
* `TauCeti.cohomologicalDimensionAt_inertiaGroup_le_one_of_isDiscreteValuationRing`: the case of a
  place over a discrete valuation ring.
* `TauCeti.subsingleton_H2_inertiaGroup`: `H²(I, M) = 0` in the discrete case.

## References

* J.-P. Serre, *Galois Cohomology*, Ch. II, §4.3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. VII, §5.
-/

public section

namespace TauCeti

open ContCohomology IntermediateField

universe u

variable {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **The absolute Galois group of a strictly henselian field has `ℓ`-cohomological dimension at
most one**, for a prime `ℓ` invertible in the valuation subring `A`, if the value group has rational
rank at most one: some power of the value of every nonzero element is a power of the value of
`ϖ`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isStrictlyHenselianLocalRing
    (A : ValuationSubring K) [IsStrictlyHenselianLocalRing A] (hℓ : IsUnit (ℓ : A)) (ϖ : Kˣ)
    (h : ∀ x : K, x ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ ∃ k : ℤ, A.valuation x ^ n = A.valuation ϖ ^ k) :
    cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) ≤ 1 := by
  have hℓK : IsUnit (ℓ : K) := by simpa using hℓ.map A.subtype
  have (n : ℕ) : HasEnoughRootsOfUnity K (ℓ ^ n) := by
    have := IsStrictlyHenselianLocalRing.hasEnoughRootsOfUnity A (hℓ.natCast_pow n)
    exact .of_injective A.subtype_injective
  obtain ⟨φ, α, hα0, hα, hφ⟩ := exists_continuousMonoidHom_padicInt_eq_one_iff (ℓ := ℓ) ϖ
  have hker : cohomologicalDimensionAt.{u} ℓ φ.toMonoidHom.ker = 0 := by
    refine cohomologicalDimensionAt_eq_zero_of_forall_exists_pow_eq hℓK
      (isClosed_singleton.preimage φ.continuous) fun F hF ↦ ?_
    -- `F` contains the roots `α n`, which the kernel fixes
    have hαF (n : ℕ) : α n ∈ F := hF fun ⟨g, hg⟩ ↦ (hφ g).1 hg n
    exact ValuationSubring.exists_pow_eq_of_forall_pow_succ_eq hℓ h
      (α := fun n ↦ (⟨α n, hαF n⟩ : F)) (Subtype.ext hα0) fun n ↦ Subtype.ext (hα n)
  exact (cohomologicalDimensionAt_le_ker_add_one φ).trans (by rw [hker, zero_add])

/-- **The inertia group of a place of `Kˢ` has `ℓ`-cohomological dimension at most one**, for a
prime `ℓ` invertible at the place, if the value group of the induced valuation of `K` has rational
rank at most one: some power of the value of every nonzero element of `K` is a power of the value
of `ϖ`. -/
theorem cohomologicalDimensionAt_inertiaGroup_le_one (B : ValuationSubring (SeparableClosure K))
    (hℓ : IsUnit (ℓ : B)) (ϖ : Kˣ)
    (h : ∀ x : K, x ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ ∃ k : ℤ,
      (B.comap (algebraMap K (SeparableClosure K))).valuation x ^ n =
        (B.comap (algebraMap K (SeparableClosure K))).valuation ϖ ^ k) :
    cohomologicalDimensionAt.{u} ℓ (B.inertiaGroup (AbsoluteGaloisGroup K)) ≤ 1 := by
  let E : IntermediateField K (SeparableClosure K) :=
    fixedField (B.inertiaGroup (AbsoluteGaloisGroup K))
  let C : ValuationSubring E := B.comap (algebraMap E (SeparableClosure K))
  have : IsStrictlyHenselianLocalRing B :=
    ValuationRing.isStrictlyHenselianLocalRing B (SeparableClosure K)
  have : IsStrictlyHenselianLocalRing C :=
    ValuationSubring.isStrictlyHenselianLocalRing_comap_fixedField_of_le_inertiaGroup le_rfl
  have hC : C.comap (algebraMap K E) = B.comap (algebraMap K (SeparableClosure K)) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hℓC : IsUnit (ℓ : C) := by
    have := B.isLocalHom_restrict (algebraMap E (SeparableClosure K)) rfl
    exact (isUnit_map_iff ((algebraMap E (SeparableClosure K)).restrict C B fun _ hx ↦ hx) _).1
      (by simpa using hℓ)
  have hI : E.val.fieldRange.fixingSubgroup = B.inertiaGroup (AbsoluteGaloisGroup K) := by
    rw [fieldRange_val]
    exact InfiniteGalois.fixingSubgroup_fixedField ⟨_, B.isClosed_inertiaGroup_algEquiv⟩
  rw [← hI, ← cohomologicalDimensionAt_congr (absoluteGaloisGroupEquivFixingSubgroup K E E.val)]
  exact cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isStrictlyHenselianLocalRing C hℓC
    (Units.map (algebraMap K E).toMonoidHom ϖ) fun _ hx ↦
      ValuationSubring.exists_valuation_pow_eq_zpow_of_comap_eq hC h hx

/-- **The inertia group of a place of `Kˢ` over a discrete valuation ring has `ℓ`-cohomological
dimension at most one**, for every prime `ℓ` invertible at the place. -/
theorem cohomologicalDimensionAt_inertiaGroup_le_one_of_isDiscreteValuationRing
    (B : ValuationSubring (SeparableClosure K))
    [IsDiscreteValuationRing (B.comap (algebraMap K (SeparableClosure K)))]
    (hℓ : IsUnit (ℓ : B)) :
    cohomologicalDimensionAt.{u} ℓ (B.inertiaGroup (AbsoluteGaloisGroup K)) ≤ 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible
    (B.comap (algebraMap K (SeparableClosure K)))
  refine cohomologicalDimensionAt_inertiaGroup_le_one B hℓ
    (Units.mk0 (ϖ : K) (by simpa using hϖ.ne_zero)) fun x hx ↦ ⟨1, one_ne_zero, ?_⟩
  simpa using ValuationSubring.exists_valuation_eq_zpow_of_irreducible _ hϖ hx

omit [Fact ℓ.Prime] in
/-- **`H²` of inertia vanishes.** Let `I` be the inertia group of a place of `Kˢ` over a discrete
valuation ring, and `M` a discrete `I`-module killed by an integer `m` invertible at the place. Then
`H²(I, M) = 0`. -/
theorem subsingleton_H2_inertiaGroup (B : ValuationSubring (SeparableClosure K))
    [IsDiscreteValuationRing (B.comap (algebraMap K (SeparableClosure K)))]
    {m : ℕ} (hm : IsUnit (m : B)) {M : Type u} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (B.inertiaGroup (AbsoluteGaloisGroup K)) M]
    [ContinuousSMul (B.inertiaGroup (AbsoluteGaloisGroup K)) M] (hM : ∀ x : M, m • x = 0) :
    Subsingleton (H2 (B.inertiaGroup (AbsoluteGaloisGroup K)) M) := by
  have hI : IsClosed (B.inertiaGroup (AbsoluteGaloisGroup K) : Set (AbsoluteGaloisGroup K)) :=
    B.isClosed_inertiaGroup_algEquiv
  have : CompactSpace (B.inertiaGroup (AbsoluteGaloisGroup K)) :=
    isCompact_iff_compactSpace.1 hI.isCompact
  have : LocallyCompactSpace (B.inertiaGroup (AbsoluteGaloisGroup K)) :=
    hI.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hm0 : 0 < m := Nat.pos_of_ne_zero <| by
    rintro rfl
    simp at hm
  have := subsingleton_continuousCohomology_of_forall_addOrderOf_eq (n := 1)
    (G := B.inertiaGroup (AbsoluteGaloisGroup K)) (M := M)
    (fun x ↦ isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm0, hM x⟩)
    (fun p hp ⟨x, hx⟩ ↦ by
      have : Fact p.Prime := ⟨hp⟩
      have hpm : p ∣ m := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hM x)
      exact cohomologicalDimensionAt_inertiaGroup_le_one_of_isDiscreteValuationRing B
        (isUnit_of_dvd_unit (Nat.cast_dvd_cast hpm) hm)) one_lt_two
  exact (explicitH2AddEquivContinuousCohomology _ M).toEquiv.subsingleton

end TauCeti
