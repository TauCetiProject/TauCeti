/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Scheme
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Polynomial.Jet
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import all TauCeti.Geometry.ComplexAnalyticSpace.Affine.Scheme
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Flat.Basic

/-!
# Completed local rings of affine complex schemes and of their analytifications

Let `I` be an ideal of `ℂ[X₀, …, Xₙ₋₁]` and let `x` be a point of the affine analytic model
`Ideal.toComplexAnalyticSpace I`, lying over the complex point `z` of `Spec (ℂ[X] ⧸ I)`. The
comparison morphism `Ideal.toSpecQuotient I` induces the canonical local homomorphism
`𝒪_{X,z} → 𝒪_{X^an,x}` from the algebraic local ring to the analytic stalk. This file proves that
it is an isomorphism modulo every power of the maximal ideals, hence an isomorphism of completed
local rings, and that it is faithfully flat. This is the affine-chart case of the completed-stalk
comparison of SGA 1, Exposé XII, 1.1. The two local rings themselves are different (`exp z` is an
analytic germ which is not algebraic); only their jets agree. No radical is taken: for `I = (X²)`
both completions are `ℂ[ε] ⧸ (ε²)`.

On jets, the algebraic local ring modulo `𝔪 ^ k` is `ℂ[X] ⧸ (𝔪_z ^ k + I)`, because `z` is a
closed point, and the analytic stalk modulo `𝔪 ^ k` is `𝒪_z ⧸ (𝔪 ^ k + I 𝒪_z)`, by the stalk
description `Ideal.toComplexAnalyticSpaceStalkEquiv`. The comparison identifies polynomial classes
with their germs (`Ideal.toComplexAnalyticSpaceStalkEquiv_stalkMap_toStalk`), so the jet statement
is the polynomial-germ computation
`MvPolynomial.comap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal`. Flatness follows: the
completion of the analytic stalk is the completion of the algebraic local ring, which is flat
over it since the algebraic local ring is Noetherian, and completing the Noetherian local
analytic stalk detects flatness (`AdicCompletion.flat_iff_of_isLocalRing`).

## Main results

* `Ideal.toComplexAnalyticSpaceStalkEquiv_stalkMap_toStalk`: on stalks, the comparison sends a
  polynomial class to the class of the germ of its holomorphic function.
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

/-- **The comparison on stalks.** At a point `x` of the affine analytic model, the stalk map of
the comparison with `Spec (ℂ[X] ⧸ I)` sends the class of a polynomial to the class, modulo the
extended ideal, of the germ of its holomorphic function at the complex point of `x`. -/
theorem toComplexAnalyticSpaceStalkEquiv_stalkMap_toStalk (p : 𝒫) :
    I.toComplexAnalyticSpaceStalkEquiv x ((toSpecQuotient I).left.stalkMap x
      (StructureSheaf.toStalk _ _ (ULift.up (Ideal.Quotient.mk I p)))) =
      Ideal.Quotient.mk _ (MvPolynomial.holomorphicGerm
        (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val p) := by
  -- The steps `h₁` and `h₂` unfold `Ideal.polynomialQuotientToGlobalSections`,
  -- `Ideal.polynomialQuotientToLiftedSections` and `Ideal.toComplexAnalyticSpaceLeftIso` (hence the
  -- `import all` of their module): the global sections of the model are those of the lifted closed
  -- subspace, transported along `eqToHom`.
  let e := eqToHom (toComplexAnalyticSpace_left.{u} I)
  let A := closedAnalyticSubspace (toHolomorphic I)
  let z := (I.toComplexAnalyticSpaceLeftIso.hom.base x).down
  let t : (A.ulift.{u}).presheaf.obj (op ⊤) :=
    polynomialQuotientToLiftedSections I (ULift.up (Ideal.Quotient.mk I p))
  have h₁ : (toSpecQuotient I).left.stalkMap x
      (StructureSheaf.toStalk _ _ (ULift.up (Ideal.Quotient.mk I p))) =
        e.stalkMap x (A.ulift.{u}.presheaf.Γgerm (e.base x) t) := by
    calc _ = (toComplexAnalyticSpace.{u} I).obj.left.presheaf.Γgerm x
            (LocallyRingedSpace.Γ.map (toSpecQuotient I).left.op
              (toSpecΓ (CommRingCat.of (ULift.{u} (𝒫 ⧸ I))) (ULift.up (Ideal.Quotient.mk I p)))) :=
          LocallyRingedSpace.stalkMap_toStalk_apply _ _ _
      _ = (toComplexAnalyticSpace.{u} I).obj.left.presheaf.Γgerm x
            (polynomialQuotientToGlobalSections I (ULift.up (Ideal.Quotient.mk I p))) :=
          congrArg _ (ConcreteCategory.congr_hom (toSpecQuotient_Γ I) _)
      _ = _ := (LocallyRingedSpace.stalkMap_germ_apply e ⊤ x (Opens.mem_top _) t).symm
  have h₂ : t = ULift.up (TopCat.Presheaf.quotientIdealSheaf.restrictRingHom 𝒪 (toHolomorphic I)
      (closedAnalyticSubspace.zeroLocus (toHolomorphic I)) ⊤ (polynomialToHolomorphic n p)) :=
    (CommRingCat.comp_apply _ _ _).trans
      ((A.uliftΓIso_inv_apply _).trans (congrArg ULift.up (polynomialQuotientToSections_mk I p)))
  have h₃ : (asIso (I.toComplexAnalyticSpaceLeftIso.hom.stalkMap x)).inv
      (e.stalkMap x (A.ulift.{u}.presheaf.Γgerm (e.base x) t)) =
        A.ulift.{u}.presheaf.Γgerm (e.base x) t :=
    CommRingCat.inv_hom_apply (asIso (I.toComplexAnalyticSpaceLeftIso.hom.stalkMap x)) _
  rw [h₁, toComplexAnalyticSpaceStalkEquiv_apply, h₃, h₂, MvPolynomial.holomorphicGerm_apply]
  exact (closedAnalyticSubspace.toOverStalkEquiv_germ (J := toHolomorphic I) (z := z)
    (Opens.mem_top _) _).trans
    (TopCat.Presheaf.quotientIdealSheaf.sectionsEquiv_restrictRingHom_apply (F := 𝒪)
      (J := toHolomorphic I) (Z := closedAnalyticSubspace.zeroLocus (toHolomorphic I)) ⊤
      (polynomialToHolomorphic n p) ⟨z, Opens.mem_top _⟩)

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
  let f := ((toSpecQuotient I).left.stalkMap x).hom
  let z := (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val
  let eB := I.toComplexAnalyticSpaceStalkEquiv x
  let K := (𝒪).stalkIdeal I.toHolomorphic z
  let π : 𝒫 →+* ULift.{u} (𝒫 ⧸ I) := ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have hπ : Function.Surjective π :=
    ULift.ringEquiv.symm.surjective.comp Ideal.Quotient.mk_surjective
  let ψ : (𝒪).stalk z →+* _ := eB.symm.toRingHom.comp (Ideal.Quotient.mk K)
  have hψ : Function.Surjective ψ := eB.symm.surjective.comp Ideal.Quotient.mk_surjective
  -- On polynomials, the comparison is the germ map followed by the quotient map `ψ`.
  have hcomp : f.comp ((algebraMap _ A).comp π) = ψ.comp (MvPolynomial.holomorphicGerm z) :=
    RingHom.ext fun p ↦ eB.injective
      ((toComplexAnalyticSpaceStalkEquiv_stalkMap_toStalk I x p).trans (eB.apply_symm_apply _).symm)
  have hB : (maximalIdeal _ ^ k).comap (f.comp ((algebraMap _ A).comp π)) =
      RingHom.ker (MvPolynomial.eval z.val) ^ k ⊔ I := by
    rw [hcomp, ← Ideal.comap_comap, ← map_maximalIdeal_of_surjective ψ hψ, ← Ideal.map_pow,
      Ideal.comap_map_of_surjective' ψ hψ, RingHom.ker_comp_of_injective _ eB.symm.injective,
      Ideal.mk_ker, MvPolynomial.comap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal]
  -- The point `𝔭` is the ideal of polynomial classes vanishing at `z`.
  have h𝔭 : 𝔭.asIdeal.comap π = RingHom.ker (MvPolynomial.eval z.val) :=
    Ideal.ext (toSpecQuotient_mem_asIdeal_iff I x)
  have hA : (maximalIdeal A ^ k).comap ((algebraMap _ A).comp π) =
      RingHom.ker (MvPolynomial.eval z.val) ^ k ⊔ I := by
    have := isMaximal_toSpecQuotient_base I x
    rw [← Ideal.comap_comap, ← Ideal.under_def,
      IsLocalization.AtPrime.under_maximalIdeal_pow 𝔭.asIdeal A,
      ← Ideal.map_comap_of_surjective π hπ 𝔭.asIdeal, h𝔭, ← Ideal.map_pow,
      Ideal.comap_map_of_surjective' π hπ,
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
  let z := (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val
  let eB := I.toComplexAnalyticSpaceStalkEquiv x
  let ψ : (𝒪).stalk z →+* _ :=
    eB.symm.toRingHom.comp (Ideal.Quotient.mk ((𝒪).stalkIdeal I.toHolomorphic z))
  have hψ : Function.Surjective ψ := eB.symm.surjective.comp Ideal.Quotient.mk_surjective
  obtain ⟨o, rfl⟩ := hψ b
  obtain ⟨p, hp⟩ := MvPolynomial.mk_maximalIdeal_pow_comp_holomorphicGerm_surjective z k
    (Ideal.Quotient.mk _ o)
  have hf : (toSpecQuotient I).left.stalkMap x
      (StructureSheaf.toStalk _ _ (ULift.up (Ideal.Quotient.mk I p))) =
        ψ (MvPolynomial.holomorphicGerm z p) :=
    eB.eq_symm_apply.mpr (toComplexAnalyticSpaceStalkEquiv_stalkMap_toStalk I x p)
  refine ⟨p, ?_⟩
  rw [hf, ← map_sub, ← map_maximalIdeal_of_surjective ψ hψ, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem ψ (Ideal.Quotient.eq.mp hp.symm)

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
  let A := (Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk
    ((toSpecQuotient I).left.base x)
  let B := (toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x
  letI : Algebra A B := ((toSpecQuotient I).left.stalkMap x).hom.toAlgebra
  RingEquiv.ofBijective (AdicCompletion.mapₐ (Algebra.ofId A B)
    (maximalIdeal_le_comap_stalkMap_toSpecQuotient I x))
    (AdicCompletion.mapₐ_bijective _ _ (quotientMap_stalkMap_toSpecQuotient_bijective I x))

/-- The completed-stalk comparison extends the stalk map of the comparison. -/
@[simp]
theorem adicCompletionStalkMapEquiv_of
    (a : (Spec.locallyRingedSpaceObj
      (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk ((toSpecQuotient I).left.base x)) :
    adicCompletionStalkMapEquiv I x (AdicCompletion.of _ _ a) =
      AdicCompletion.of _ _ ((toSpecQuotient I).left.stalkMap x a) :=
  letI : Algebra
      ((Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk
        ((toSpecQuotient I).left.base x))
      ((toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x) :=
    ((toSpecQuotient I).left.stalkMap x).hom.toAlgebra
  AdicCompletion.mapₐ_of (Algebra.ofId _ _) (maximalIdeal_le_comap_stalkMap_toSpecQuotient I x) a

/-- **Flatness of analytification on stalks.** The canonical map from the algebraic local ring of
`Spec (ℂ[X] ⧸ I)` at a complex point to the analytic stalk is faithfully flat. -/
theorem faithfullyFlat_stalkMap_toSpecQuotient :
    ((toSpecQuotient I).left.stalkMap x).hom.FaithfullyFlat := by
  let 𝔭 : PrimeSpectrum (ULift.{u} (𝒫 ⧸ I)) := (toSpecQuotient I).left.base x
  let A := (Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (𝒫 ⧸ I)))).presheaf.stalk 𝔭
  let B := (toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x
  have : IsNoetherianRing (ULift.{u} (𝒫 ⧸ I)) :=
    isNoetherianRing_of_ringEquiv _ ULift.ringEquiv.symm
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing 𝔭.asIdeal.primeCompl
    ((Spec.structureSheaf (ULift.{u} (𝒫 ⧸ I))).presheaf.stalk 𝔭) ‹_›
  have : IsNoetherianRing B :=
    isNoetherianRing_of_ringEquiv _ (I.toComplexAnalyticSpaceStalkEquiv x).symm
  let _ : Algebra A B := ((toSpecQuotient I).left.stalkMap x).hom.toAlgebra
  -- The completion of the analytic stalk is the completion of the algebraic local ring, which is
  -- flat over it; completing the Noetherian local analytic stalk detects flatness.
  let e := AlgEquiv.ofBijective (AdicCompletion.mapₐ (Algebra.ofId A B)
    (maximalIdeal_le_comap_stalkMap_toSpecQuotient I x))
    (AdicCompletion.mapₐ_bijective _ _ (quotientMap_stalkMap_toSpecQuotient_bijective I x))
  have : Module.Flat A B := (AdicCompletion.flat_iff_of_isLocalRing _ _).mp
    (Module.Flat.of_linearEquiv e.symm.toLinearEquiv)
  have : IsLocalHom (algebraMap A B) := (toSpecQuotient I).left.prop x
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr
    (Module.FaithfullyFlat.of_flat_of_isLocalHom (A := A) (B := B))

end Ideal
