/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Scheme
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Polynomial.Jet
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Completed local rings of affine complex schemes and of their analytifications

Let `I` be an ideal of `ℂ[X₀, …, Xₙ₋₁]` and let `x` be a point of the affine analytic model
`Ideal.toComplexAnalyticSpace I`, lying over the complex point `z` of `Spec (ℂ[X] ⧸ I)`. The
comparison morphism `Ideal.toSpecQuotient I` induces the canonical local homomorphism
`𝒪_{X,z} → 𝒪_{X^an,x}` from the algebraic local ring to the analytic stalk. This file proves that
it is an isomorphism modulo every power of the maximal ideals, hence an isomorphism of completed
local rings, and that it is faithfully flat. This is the affine-chart case of the completed-stalk
comparison of SGA 1, Exposé XII, 1.1. The stalk map need not be surjective: on the affine line
(`n = 1`, `I = 0`) the germ of `exp` at a point is analytic but is not a rational function, so
there the two local rings differ; only their jets always agree. No radical is taken: on the affine
line with `I = (X²)`, both completions at the origin are the dual numbers `ℂ[ε] ⧸ (ε²)`.

On jets, the algebraic local ring modulo `𝔪 ^ k` is `ℂ[X] ⧸ (𝔪_z ^ k + I)`, because `z` is a
closed point, and the analytic stalk modulo `𝔪 ^ k` is `𝒪_z ⧸ (𝔪 ^ k + I 𝒪_z)`, by the stalk
description `Ideal.toComplexAnalyticSpaceStalkEquiv`. The comparison identifies polynomial classes
with their germs (`Ideal.toComplexAnalyticSpaceStalkEquiv_stalkMap_toStalk`), so the jet statement
is the polynomial-germ computation
`TauCeti.ComplexAnalyticSpace.comap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal`. The
completion isomorphism is `AdicCompletion.mapEquivOfBijective`, and faithful flatness is the
general criterion `Module.FaithfullyFlat.of_bijective_quotientMap_maximalIdeal_pow` for local
homomorphisms of Noetherian local rings which are bijective on jets: the completion of the
analytic stalk is the completion of the algebraic local ring, which is flat over it.

## Main results

* `Ideal.comap_stalkMap_toSpecQuotient_maximalIdeal_pow`: the preimage of the `k`-th power of the
  maximal ideal of the analytic stalk is the `k`-th power of the maximal ideal of the algebraic
  local ring.
* `Ideal.exists_sub_stalkMap_toSpecQuotient_toStalk_mem`: every analytic germ is congruent to a
  polynomial class modulo the `k`-th power of the maximal ideal.
* `Ideal.quotientMap_stalkMap_toSpecQuotient_bijective`: the comparison is bijective modulo the
  `k`-th powers of the maximal ideals.
* `Ideal.adicCompletionStalkMapEquiv`: the comparison induces an isomorphism of the completed
  local rings, extending the stalk map (`Ideal.adicCompletionStalkMapEquiv_of`).
* `Ideal.faithfullyFlat_stalkMap_toSpecQuotient`: the comparison of local rings is faithfully flat.

## References

* A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  Théorème et définition 1.1 and its proof.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  Proposition 3 and its corollaries.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.ComplexAnalyticSpace
open IsLocalRing TopCat.Presheaf TopologicalSpace
open scoped Manifold

universe u

variable {n : ℕ}

local notation "𝒫" => MvPolynomial (Fin n) ℂ
local notation "𝒪" => TopCat.Sheaf.presheaf (C := CommRingCat)
  (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (⊤ : Opens (Fin n → ℂ)))

namespace Ideal

variable (I : Ideal (MvPolynomial (Fin n) ℂ)) (x : (toComplexAnalyticSpace.{u} I).obj.left)

/-- The analytic stalk at `x` as the quotient of the ring of holomorphic germs at the complex point
of `x` by the extended ideal. -/
private def stalkQuotientMap :
    (𝒪).stalk (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val →+*
      (toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x :=
  (I.toComplexAnalyticSpaceStalkEquiv x).symm.toRingHom.comp (Ideal.Quotient.mk _)

private theorem stalkQuotientMap_surjective : Function.Surjective (stalkQuotientMap I x) :=
  (I.toComplexAnalyticSpaceStalkEquiv x).symm.surjective.comp Ideal.Quotient.mk_surjective

private theorem ker_stalkQuotientMap :
    RingHom.ker (stalkQuotientMap I x) =
      (𝒪).stalkIdeal I.toHolomorphic (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val :=
  (RingHom.ker_comp_of_injective _ (I.toComplexAnalyticSpaceStalkEquiv x).symm.injective).trans
    (Ideal.mk_ker)

/-- On polynomial classes, the comparison is the germ map followed by `stalkQuotientMap`. -/
private theorem stalkMap_toSpecQuotient_toStalk_mk (p : 𝒫) :
    (toSpecQuotient I).left.stalkMap x
        (StructureSheaf.toStalk _ _ (ULift.up (Ideal.Quotient.mk I p))) =
      stalkQuotientMap I x
        (holomorphicGerm (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val p) :=
  (I.toComplexAnalyticSpaceStalkEquiv x).eq_symm_apply.mpr
    (toComplexAnalyticSpaceStalkEquiv_stalkMap_toStalk I x p)

/-- **The comparison on jets.** The preimage under the stalk map of the comparison of the `k`-th
power of the maximal ideal of the analytic stalk is the `k`-th power of the maximal ideal of the
algebraic local ring. -/
theorem comap_stalkMap_toSpecQuotient_maximalIdeal_pow (k : ℕ) :
    (maximalIdeal ((toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x) ^ k).comap
        ((toSpecQuotient I).left.stalkMap x).hom =
      maximalIdeal ((Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk
        ((toSpecQuotient I).left.base x)) ^ k := by
  let 𝔭 : PrimeSpectrum (ULift.{u} (𝒫 ⧸ I)) := (toSpecQuotient I).left.base x
  -- The algebraic local ring, in the form carrying its localization instances.
  let A := (Spec.structureSheaf (ULift.{u} (𝒫 ⧸ I))).presheaf.stalk 𝔭
  have : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A 𝔭.asIdeal
  let z := (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val
  let π : 𝒫 →+* ULift.{u} (𝒫 ⧸ I) := ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have hπ : Function.Surjective π :=
    ULift.ringEquiv.symm.surjective.comp Ideal.Quotient.mk_surjective
  have hψ := stalkQuotientMap_surjective I x
  have : IsLocalHom (stalkQuotientMap I x) := .of_surjective _ hψ
  -- On polynomials, the stalk map of the comparison sends a class to the stalk class of its germ.
  have hcomp : ((toSpecQuotient I).left.stalkMap x).hom.comp ((algebraMap _ A).comp π) =
      (stalkQuotientMap I x).comp (holomorphicGerm z) := RingHom.ext fun p ↦
    -- `A` is the stalk of `Spec.locallyRingedSpaceObj` at `𝔭`, whose underlying sheaf is
    -- `Spec.structureSheaf`, and `π p` is `ULift.up (Ideal.Quotient.mk I p)`.
    (congrArg ((toSpecQuotient I).left.stalkMap x)
      (StructureSheaf.stalkAlgebra_map _ 𝔭 (π p))).trans (stalkMap_toSpecQuotient_toStalk_mk I x p)
  have hB : (maximalIdeal _ ^ k).comap
      (((toSpecQuotient I).left.stalkMap x).hom.comp ((algebraMap _ A).comp π)) =
        RingHom.ker (MvPolynomial.eval z.val) ^ k ⊔ I := by
    rw [hcomp, ← Ideal.comap_comap, show (maximalIdeal _ ^ k).comap (stalkQuotientMap I x) =
        (maximalIdeal _).comap (stalkQuotientMap I x) ^ k ⊔ RingHom.ker (stalkQuotientMap I x) from
        Ideal.comap_pow_of_surjective hψ _ k, maximalIdeal_comap,
      ker_stalkQuotientMap, comap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal]
  -- The point `𝔭` is the ideal of polynomial classes vanishing at `z`.
  have h𝔭 : 𝔭.asIdeal.comap π = RingHom.ker (MvPolynomial.eval z.val) := by
    ext p
    refine (toSpecQuotient_mem_asIdeal_iff I x p).trans ?_
    rw [toComplexAnalyticSpaceHomeomorph_apply, ← toComplexAnalyticSpaceLeftIso_hom]
    exact RingHom.mem_ker.symm
  have hA : (maximalIdeal A ^ k).comap ((algebraMap _ A).comp π) =
      RingHom.ker (MvPolynomial.eval z.val) ^ k ⊔ I := by
    have := isMaximal_toSpecQuotient_base I x
    rw [← Ideal.comap_comap, ← Ideal.under_def,
      IsLocalization.AtPrime.under_maximalIdeal_pow 𝔭.asIdeal A,
      show (𝔭.asIdeal ^ k).comap π = 𝔭.asIdeal.comap π ^ k ⊔ RingHom.ker π from
        Ideal.comap_pow_of_surjective hπ _ k, h𝔭,
      RingHom.ker_comp_of_injective _ ULift.ringEquiv.symm.injective, Ideal.mk_ker]
  -- Ideals of a localization are determined by their preimages in the base, and those are
  -- determined by their preimages in the polynomial ring.
  have hτ := IsLocalization.map_under 𝔭.asIdeal.primeCompl A
  refine (hτ _).symm.trans ((congrArg _ (Ideal.comap_injective_of_surjective π hπ ?_)).trans
    (hτ (maximalIdeal A ^ k)))
  simp only [Ideal.under_def, Ideal.comap_comap]
  exact hB.trans hA.symm

/-- **Analytic jets are algebraic.** Every analytic germ at `x` is congruent, modulo the `k`-th
power of the maximal ideal, to the image of a polynomial class under the comparison. -/
theorem exists_sub_stalkMap_toSpecQuotient_toStalk_mem (k : ℕ)
    (b : (toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x) :
    ∃ p : 𝒫, b - (toSpecQuotient I).left.stalkMap x
        (StructureSheaf.toStalk _ _ (ULift.up (Ideal.Quotient.mk I p))) ∈
      maximalIdeal ((toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x) ^ k := by
  have hψ := stalkQuotientMap_surjective I x
  obtain ⟨o, rfl⟩ := hψ b
  obtain ⟨p, hp⟩ := mk_maximalIdeal_pow_comp_holomorphicGerm_surjective
    (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val k (Ideal.Quotient.mk _ o)
  refine ⟨p, ?_⟩
  rw [stalkMap_toSpecQuotient_toStalk_mk, ← map_sub, ← map_maximalIdeal_of_surjective _ hψ,
    ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp hp.symm)

/-- **The comparison is an isomorphism on jets.** The stalk map of the comparison induces
bijections between the algebraic local ring and the analytic stalk modulo the `k`-th powers of
their maximal ideals. -/
theorem quotientMap_stalkMap_toSpecQuotient_bijective (k : ℕ) :
    Function.Bijective (Ideal.quotientMap
      (maximalIdeal ((toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x) ^ k)
      ((toSpecQuotient I).left.stalkMap x).hom
      (comap_stalkMap_toSpecQuotient_maximalIdeal_pow I x k).ge) := by
  refine ⟨Ideal.quotientMap_injective' (comap_stalkMap_toSpecQuotient_maximalIdeal_pow I x k).le,
    fun y ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp⟩ := exists_sub_stalkMap_toSpecQuotient_toStalk_mem I x k b
  exact ⟨Ideal.Quotient.mk _ (StructureSheaf.toStalk _ _ (ULift.up (Ideal.Quotient.mk I p))),
    Ideal.Quotient.eq.mpr (by simpa using neg_mem hp)⟩

/-- The comparison of local rings sends the maximal ideal into the maximal ideal. -/
private theorem maximalIdeal_le_comap_stalkMap_toSpecQuotient :
    maximalIdeal ((Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk
        ((toSpecQuotient I).left.base x)) ≤
      (maximalIdeal ((toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x)).comap
        ((toSpecQuotient I).left.stalkMap x).hom := by
  simpa using (comap_stalkMap_toSpecQuotient_maximalIdeal_pow I x 1).ge

/-- **The completed-stalk comparison.** The stalk map of the comparison of the affine analytic
model with `Spec (ℂ[X] ⧸ I)` induces an isomorphism of the maximal-ideal completions of the
algebraic local ring and of the analytic stalk. -/
noncomputable def adicCompletionStalkMapEquiv :
    AdicCompletion (maximalIdeal ((Spec.locallyRingedSpaceObj
        (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk ((toSpecQuotient I).left.base x)))
        ((Spec.locallyRingedSpaceObj
          (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk ((toSpecQuotient I).left.base x))
      ≃+* AdicCompletion (maximalIdeal ((toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x))
        ((toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x) :=
  (AdicCompletion.mapEquivOfBijective ((toSpecQuotient I).left.stalkMap x).hom.toIntAlgHom
    (maximalIdeal_le_comap_stalkMap_toSpecQuotient I x)
    (quotientMap_stalkMap_toSpecQuotient_bijective I x)).toRingEquiv

/-- The completed-stalk comparison extends the stalk map of the comparison. -/
@[simp]
theorem adicCompletionStalkMapEquiv_of
    (a : (Spec.locallyRingedSpaceObj
      (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk ((toSpecQuotient I).left.base x)) :
    adicCompletionStalkMapEquiv I x (AdicCompletion.of _ _ a) =
      AdicCompletion.of _ _ ((toSpecQuotient I).left.stalkMap x a) :=
  (AdicCompletion.mapEquivOfBijective_apply _ _ _ _).trans
    (AdicCompletion.mapₐ_of _ (maximalIdeal_le_comap_stalkMap_toSpecQuotient I x) a)

/-- **Flatness of analytification on stalks.** The canonical map from the algebraic local ring of
`Spec (ℂ[X] ⧸ I)` at a complex point to the analytic stalk is faithfully flat. -/
theorem faithfullyFlat_stalkMap_toSpecQuotient :
    ((toSpecQuotient I).left.stalkMap x).hom.FaithfullyFlat := by
  let 𝔭 : PrimeSpectrum (ULift.{u} (𝒫 ⧸ I)) := (toSpecQuotient I).left.base x
  let A := (Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk 𝔭
  let B := (toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x
  have : IsNoetherianRing (ULift.{u} (𝒫 ⧸ I)) :=
    isNoetherianRing_of_ringEquiv _ ULift.ringEquiv.symm
  -- The stalk of `Spec.locallyRingedSpaceObj` is by definition the stalk of `Spec.structureSheaf`,
  -- whose `IsLocalization` instance at `𝔭` gives Noetherianity.
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing 𝔭.asIdeal.primeCompl
    ((Spec.structureSheaf (ULift.{u} (𝒫 ⧸ I))).presheaf.stalk 𝔭) ‹_›
  have : IsNoetherianRing B :=
    isNoetherianRing_of_ringEquiv _ (I.toComplexAnalyticSpaceStalkEquiv x).symm
  let _ : Algebra A B := ((toSpecQuotient I).left.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := (toSpecQuotient I).left.prop x
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr
    (Module.FaithfullyFlat.of_bijective_quotientMap_maximalIdeal_pow (A := A) (B := B)
      (quotientMap_stalkMap_toSpecQuotient_bijective I x))

end Ideal
