/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Basic
public import TauCeti.Algebra.Lie.Current.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.BaseChange.Derivation
public import TauCeti.Algebra.Lie.Derivation.InnerCorrection
public import TauCeti.Topology.Algebra.Module.CoefficientwiseContinuous
import TauCeti.Algebra.Central.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.Topology.Algebra.Ring.Basic

/-!
# Loops with coefficients in an algebra acting on the completed enveloping algebra

Let `G` be an affine group over a commutative ring `R` with finite projective cotangent space and
Lie algebra `𝔤`, let `Φ` be an invariant symmetric bilinear form on `𝔤`, and let `Û` be the
completed enveloping algebra of the residue central extension of `𝔤((t))` at the central value `a`,
on which the loops `G(R((t)))` preserving `Φ` act
(`TauCeti.CurrentAlgebra.MaurerCartanAction.completedEnvelopingAut` for the Maurer–Cartan action
`TauCeti.CurrentAlgebra.loopMaurerCartanAction`). Let `S` be a commutative `R`-algebra which is
a finite projective `R`-module, for instance a finite-dimensional algebra over a field. This file
extends the action coefficientwise: the group of loops `g ∈ G(S((t)))` preserving `Φ` acts on
`S ⊗[R] Û` by automorphisms of `S`-algebras
(`TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut`), through the isomorphism of
`S ⊗[R] Û` with the completed enveloping algebra `Û_S` over `S`
(`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeEquiv`). The action of `G(S((t)))` on `Û_S`
itself is `TauCeti.CurrentAlgebra.MaurerCartanAction.completedEnvelopingAut` for the Maurer–Cartan
action `TauCeti.CurrentAlgebra.baseChangeLoopMaurerCartanAction`, and needs no hypothesis on `S`.

A loop over `S` need not preserve `Û ⊆ S ⊗[R] Û`: on the generators it is given by
`g · ι(z) = ι(w) - a Res Φ(dlog g, w)`, where `w ∈ S ⊗[R] 𝔤((t))` represents `Ad g z`.

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut`: the action of the loops with
  coefficients in `S` on `S ⊗[R] Û`.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingRingAut`: the same action, by ring
  automorphisms.

## Main results

* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut_baseChange_envelopingι`: the formula
  for the action on the generators.
* `TauCeti.CurrentAlgebra.exists_forall_baseChangeLoopCompletedEnvelopingAut_mem`: each loop is
  continuous for the coefficient extensions of the left ideals `ker (Û → U / I_n)`.
* `TauCeti.CurrentAlgebra.isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingAut`: each
  loop acts on `Û` by a finite sum of continuous maps with coefficients in `S`.
* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom_tmul_loopMaurerCartanAction`: the
  comparison `S ⊗[R] Û → Û_S` commutes with loops over `R`, for every `S`.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut_adjointFormStabilizerMap_tmul`:
  a loop `g` over `R` acts on `S ⊗[R] Û` by `s ⊗ x ↦ s ⊗ g · x`.
* `TauCeti.CurrentAlgebra.map_baseChangeLoopCompletedEnvelopingAut`: the action is natural in `S`.
* `TauCeti.CurrentAlgebra.isInnerCorrection_baseChange_of_hasSum`: if the terms of a convergent
  series of derivations of `Û`, with central coefficients fixed by the loops, have inner corrections
  over `S` and the corresponding series of corrections converges, then its sum is an inner
  correction of the extension of the limit.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, for the action of the loop group on the affine Kac–Moody algebra, and §2.1.2
  for the completed enveloping algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open TauCeti.UniversalEnvelopingAlgebra Topology
open LieAlgebra (ofProd)
open LieAlgebra.ofTwoCocycle (centralElement envelopingι algHom_ext_envelopingι
  ofProd_eq_add_smul_centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (S : Type*) [CommRing S] [Algebra R S]
  {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm) (a : R)

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
-- The extension `Φ_S` of the form to `S ⊗[R] 𝔤`, its invariance and its symmetry.
local notation "ΦS" => LinearMap.BilinForm.baseChange S Φ
local notation "hΦS" => LinearMap.BilinForm.lieInvariant.baseChange S hΦ
local notation "hΦsS" => LinearMap.BilinForm.isSymm_baseChange S hΦs
local notation "aS" => algebraMap R S a
-- The residue cocycles of `Φ` and `Φ_S`, and the enveloping algebras at the central value `a`.
local notation "cR" => twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs
local notation "cS" => twoCocycleOfBilinear S (S ⊗[R] 𝔤) ΦS hΦS hΦsS
local notation "UR" => CentralQuotient R (centralElement cR) a
local notation "US" => CentralQuotient S (centralElement cS) aS
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
-- The enveloping algebras of the two central extensions.
local notation "UER" => UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle cR)
local notation "UES" => UniversalEnvelopingAlgebra S (LieAlgebra.ofTwoCocycle cS)
-- The loops over `R` preserving `Φ`, as loops with coefficients in `S`.
local notation "bS" =>
  Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom (Algebra.ofId R S))
-- The action of the loops over `R` on `Û`, and of the loops with coefficients in `S` on `Û_S`.
local notation "ρR" => MaurerCartanAction.completedEnvelopingAut
  (loopMaurerCartanAction R H Φ) hΦ hΦs a
local notation "ρS" => MaurerCartanAction.completedEnvelopingAut
  (baseChangeLoopMaurerCartanAction S Φ) hΦS hΦsS aS

/-! ### Loops over the base ring -/

-- The commutator bracket, for homomorphisms of Lie algebras into the enveloping algebras.
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The comparison of the enveloping algebras of the central extensions commutes with loops over
`R`.** -/
theorem extensionEnvelopingBaseChangeHom_tmul_loopMaurerCartanAction
    (g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) (s : S) (b : UER) :
    extensionEnvelopingBaseChangeHom S Φ hΦ hΦs
        (s ⊗ₜ (loopMaurerCartanAction R H Φ).universalEnvelopingAut hΦ hΦs g b) =
      (baseChangeLoopMaurerCartanAction S Φ).universalEnvelopingAut hΦS hΦsS (bS g)
        (extensionEnvelopingBaseChangeHom S Φ hΦ hΦs (s ⊗ₜ b)) := by
  let : Algebra R UES := Algebra.compHom _ (algebraMap R S)
  have : IsScalarTower R S UES := .of_algebraMap_eq fun _ ↦ rfl
  have h : (extensionEnvelopingBaseChangeHom S Φ hΦ hΦs).comp (Algebra.TensorProduct.map (.id S S)
        ((loopMaurerCartanAction R H Φ).universalEnvelopingAut hΦ hΦs g : UER →ₐ[R] UER)) =
      ((baseChangeLoopMaurerCartanAction S Φ).universalEnvelopingAut hΦS hΦsS
        (bS g) : UES →ₐ[S] UES).comp (extensionEnvelopingBaseChangeHom S Φ hΦ hΦs) := by
    refine Algebra.TensorProduct.ext_ring
      (UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x ↦ ?_))
    obtain ⟨⟨u, z⟩, rfl⟩ := (ofProd cR).surjective x
    have hr (r : R) (y : UER) : (1 : S) ⊗ₜ[R] (r • y) = algebraMap R S r • (1 ⊗ₜ y) := by
      rw [TensorProduct.tmul_smul, algebraMap_smul]
    rw [ofProd_eq_add_smul_centralElement, map_add, map_add, map_smul, map_smul]
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.coe_toAlgHom,
      MaurerCartanAction.universalEnvelopingAut_ι_centralElement,
      MaurerCartanAction.universalEnvelopingAut_ι_ofProd, TensorProduct.tmul_sub, map_sub, hr,
      map_smul, extensionEnvelopingBaseChangeHom_tmul_ι, one_smul, extensionBaseChange_ofProd,
      extensionBaseChange_centralElement, map_zero, loopMaurerCartanAction_toMonoidHom_apply,
      loopMaurerCartanAction_logDeriv, baseChangeLoopMaurerCartanAction_toMonoidHom_apply,
      baseChangeLoopMaurerCartanAction_logDeriv, Derivation.coe_adjointFormStabilizerMap,
      baseChangeLoopAdjoint_mapValue_baseChangeHom_tmul, baseChangeLoopLogDeriv_mapValue,
      residueProductPairing_baseChangeHom_one_tmul]
  simpa using AlgHom.congr_fun h (s ⊗ₜ b)

/-- **The comparison of enveloping algebras commutes with loops over `R`.** -/
theorem envelopingBaseChangeHom_tmul_loopMaurerCartanAction
    (g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) (s : S) (b : UR) :
    envelopingBaseChangeHom S Φ hΦ hΦs a
        (s ⊗ₜ (loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a g b) =
      (baseChangeLoopMaurerCartanAction S Φ).envelopingAut hΦS hΦsS aS (bS g)
        (envelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ b)) := by
  obtain ⟨b, rfl⟩ := CentralQuotient.mk_surjective _ _ b
  rw [← MaurerCartanAction.mk_universalEnvelopingAut, envelopingBaseChangeHom_tmul_mk,
    envelopingBaseChangeHom_tmul_mk, extensionEnvelopingBaseChangeHom_tmul_loopMaurerCartanAction,
    MaurerCartanAction.mk_universalEnvelopingAut]

/-- **The comparison of completed enveloping algebras commutes with loops over `R`**, for every
`R`-algebra `S`. -/
theorem completedEnvelopingBaseChangeHom_tmul_loopMaurerCartanAction
    (g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) (s : S) (x : Û) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ ρR g x) =
      ρS (bS g) (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ x)) := by
  refine congr_fun ((ModuleTower.denseRange_toLimQuotients _
    (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a)).equalizer
      ((continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a s).comp
        (MaurerCartanAction.continuous_completedEnvelopingAut _ _ _ _ g))
      ((MaurerCartanAction.continuous_completedEnvelopingAut _ _ _ _ _).comp
        (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a s))
      (funext fun b ↦ ?_)) x
  simp [envelopingBaseChangeHom_tmul_loopMaurerCartanAction]

/-! ### The action on finite projective coefficient extensions -/

section Projective

variable [Module.Finite R S] [Module.Projective R S]

/-- **Loops with coefficients in `S` act on `S ⊗[R] Û`** by automorphisms of `S`-algebras, for `S` a
finite projective `R`-module: the action on the completed enveloping algebra `Û_S` over `S`, read
through the isomorphism `S ⊗[R] Û ≃ Û_S`. -/
def baseChangeLoopCompletedEnvelopingAut :
    Derivation.adjointFormStabilizer S⸨X⸩ Φ →* (S ⊗[R] Û ≃ₐ[S] S ⊗[R] Û) :=
  (AlgEquiv.autCongr (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm).toMonoidHom.comp ρS

/-- The action on `S ⊗[R] Û` is the action on `Û_S` read through `S ⊗[R] Û ≃ Û_S`. -/
theorem baseChangeLoopCompletedEnvelopingAut_apply (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ)
    (z : S ⊗[R] Û) :
    baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g z =
      (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm
        (ρS g (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z)) := by
  rw [← completedEnvelopingBaseChangeEquiv_apply]
  -- This is the definition of `AlgEquiv.autCongr`.
  rfl

/-- The isomorphism `S ⊗[R] Û ≃ Û_S` intertwines the actions of loops with coefficients in `S`. -/
@[simp]
theorem completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (z : S ⊗[R] Û) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
        (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g z) =
      ρS g (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z) := by
  rw [baseChangeLoopCompletedEnvelopingAut_apply, ← completedEnvelopingBaseChangeEquiv_apply,
    AlgEquiv.apply_symm_apply]

/-- **Loops over `R` act on `S ⊗[R] Û` through the second factor.** -/
@[simp]
theorem baseChangeLoopCompletedEnvelopingAut_adjointFormStabilizerMap_tmul
    (g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) (s : S) (x : Û) :
    baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (bS g)
        (s ⊗ₜ x) =
      s ⊗ₜ ρR g x := by
  apply (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).injective
  simp only [completedEnvelopingBaseChangeEquiv_apply,
    completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut,
    completedEnvelopingBaseChangeHom_tmul_loopMaurerCartanAction]

variable {S hΦ hΦs a}

-- The current generators of `Û`, as a linear map from the currents.
local notation "jR" =>
  LinearMap.comp (AlgHom.toLinearMap (toCompletedEnveloping Φ hΦ hΦs a)) (envelopingι cR a)

/-- **The coefficientwise formula for the action of loops.** Let `z, w ∈ S ⊗[R] 𝔤((t))` be such that
`Ad g` carries the current over `S` given by `z` to the one given by `w`. Then
`g · ι(z) = ι(w) - a Res Φ(dlog g, w)`. -/
theorem baseChangeLoopCompletedEnvelopingAut_baseChange_envelopingι
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) {z w : S ⊗[R] currentAlgebra R 𝔤}
    (h : baseChangeLoopAdjoint R H S g (baseChangeHom R S 𝔤 z) = baseChangeHom R S 𝔤 w) :
    baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g ((jR).baseChange S z) =
      (jR).baseChange S w - algebraMap S (S ⊗[R] Û)
        (aS * residueProductPairing S (S ⊗[R] 𝔤) ΦS (baseChangeLoopLogDeriv R H S g)
          (baseChangeHom R S 𝔤 w)) := by
  apply (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).injective
  simp only [completedEnvelopingBaseChangeEquiv_apply, map_sub, AlgHom.commutes,
    completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut,
    completedEnvelopingBaseChangeHom_baseChange_envelopingι,
    MaurerCartanAction.completedEnvelopingAut_toCompletedEnveloping,
    MaurerCartanAction.envelopingAut_envelopingι, h,
    baseChangeLoopMaurerCartanAction_toMonoidHom_apply, baseChangeLoopMaurerCartanAction_logDeriv]

/-- **Loops with coefficients in `S` act continuously, coefficientwise.** For every `g` and `n`
there is `m` such that `g` carries the coefficient extension of the left ideal `I_m` of `Û` into
that of `I_n`. -/
theorem exists_forall_baseChangeLoopCompletedEnvelopingAut_mem
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (n : ℕ) :
    ∃ m : ℕ, ∀ z ∈ ((completedOrderLeftIdeal Φ hΦ hΦs a m).restrictScalars R).baseChange S,
      baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g z ∈
        ((completedOrderLeftIdeal Φ hΦ hΦs a n).restrictScalars R).baseChange S := by
  have := Module.finitePresentation_of_projective R S
  have hc := ((MaurerCartanAction.continuous_completedEnvelopingAut
    (baseChangeLoopMaurerCartanAction S Φ) hΦS hΦsS aS g).tendsto' 0 0 (map_zero _))
  obtain ⟨m, -, hm⟩ := ((hasBasis_nhds_zero_completedOrderLeftIdeal ΦS hΦS hΦsS aS).tendsto_iff
    (hasBasis_nhds_zero_completedOrderLeftIdeal ΦS hΦS hΦsS aS)).1 hc n trivial
  refine ⟨m, fun z hz ↦ ?_⟩
  rw [← completedEnvelopingBaseChangeHom_mem_completedOrderLeftIdeal_iff] at hz ⊢
  rw [completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut]
  exact hm _ hz

/-- **Loops act coefficientwise continuously.** For a loop `g` with coefficients in `S`, the map
`x ↦ g · (1 ⊗ x)` is a finite sum of continuous maps `Û → Û` with coefficients in `S`. -/
theorem isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingAut
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    IsCoefficientwiseContinuous fun x : Û ↦
      baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g (1 ⊗ₜ x) := by
  refine .of_forall_dual fun f ↦ ?_
  -- The composite with a linear form is additive, so it is enough to prove continuity at `0`.
  rw [← AddMonoidHom.mk'_apply (fun x : Û ↦ TensorProduct.lid R Û (f.rTensor Û
    (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g (1 ⊗ₜ x)))) fun x y ↦ by
      simp only [TensorProduct.tmul_add, map_add]]
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, AddMonoidHom.mk'_apply,
    (hasBasis_nhds_zero_completedOrderLeftIdeal _ _ _ _).tendsto_iff
      (hasBasis_nhds_zero_completedOrderLeftIdeal _ _ _ _)]
  intro n _
  obtain ⟨m, hm⟩ := exists_forall_baseChangeLoopCompletedEnvelopingAut_mem g n
  exact ⟨m, trivial, fun x hx ↦ Submodule.lid_rTensor_mem_of_mem_baseChange _ f
    (hm _ (Submodule.tmul_mem_baseChange_of_mem 1 hx))⟩

/-- Naturality of the action of loops, on the image of the enveloping algebra. -/
private theorem map_baseChangeLoopCompletedEnvelopingAut_toCompletedEnveloping {T : Type*}
    [CommRing T] [Algebra R T] [Module.Finite R T] [Module.Projective R T] (φ : S →ₐ[R] T)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (b : UR) :
    Algebra.TensorProduct.map φ (.id R Û) (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g
        (1 ⊗ₜ toCompletedEnveloping Φ hΦ hΦs a b)) =
      baseChangeLoopCompletedEnvelopingAut T hΦ hΦs a
        (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) g)
        (1 ⊗ₜ toCompletedEnveloping Φ hΦ hΦs a b) := by
  have := Module.finitePresentation_of_projective R S
  refine AlgHom.congr_fun (φ₁ := ((Algebra.TensorProduct.map φ (.id R Û)).comp
      ((baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g :
        S ⊗[R] Û →ₐ[S] S ⊗[R] Û).restrictScalars R)).comp
        (Algebra.TensorProduct.includeRight.comp (toCompletedEnveloping Φ hΦ hΦs a)))
    (φ₂ := ((baseChangeLoopCompletedEnvelopingAut T hΦ hΦs a
      (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) g) :
        T ⊗[R] Û →ₐ[T] T ⊗[R] Û).restrictScalars R).comp
          (Algebra.TensorProduct.includeRight.comp (toCompletedEnveloping Φ hΦ hΦs a)))
    (algHom_ext_envelopingι _ _ fun u ↦ ?_) b
  -- Compare the formulas for `g` on `1 ⊗ u`, over `S` and over `T`.
  obtain ⟨w, hw⟩ := (baseChangeHom_bijective (R := R) (S := S) (L := 𝔤)).2
    (baseChangeLoopAdjoint R H S g (baseChangeHom R S 𝔤 (1 ⊗ₜ u)))
  have hS := baseChangeLoopCompletedEnvelopingAut_baseChange_envelopingι (hΦ := hΦ) (hΦs := hΦs)
    (a := a) g hw.symm
  have hT := baseChangeLoopCompletedEnvelopingAut_baseChange_envelopingι (hΦ := hΦ) (hΦs := hΦs)
    (a := a) (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) g)
    (z := φ.toLinearMap.rTensor _ (1 ⊗ₜ[R] u)) (w := φ.toLinearMap.rTensor _ w) (by
      rw [Derivation.coe_adjointFormStabilizerMap,
        baseChangeLoopAdjoint_mapValue_baseChangeHom_rTensor φ hw.symm])
  simp only [LinearMap.baseChange_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
    LinearMap.comp_apply] at hS hT
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.includeRight_apply, hS, hT, map_sub]
  rw [← AlgHom.rTensor_toLinearMap_apply _ φ ((jR).baseChange S w), LinearMap.rTensor_baseChange,
    Derivation.coe_adjointFormStabilizerMap,
    residueProductPairing_baseChangeLoopLogDeriv_mapValue]
  simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul, map_mul,
    map_one, Algebra.algebraMap_self_apply, AlgHom.commutes]

/-- **The action of loops is natural in the coefficients.** For a map `φ : S → T` of finite
projective `R`-algebras, `φ ⊗ Û` intertwines the action of a loop `g` with coefficients in `S` with
that of its image over `T`. -/
theorem map_baseChangeLoopCompletedEnvelopingAut {T : Type*} [CommRing T] [Algebra R T]
    [Module.Finite R T] [Module.Projective R T] (φ : S →ₐ[R] T)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (z : S ⊗[R] Û) :
    Algebra.TensorProduct.map φ (.id R Û) (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g z) =
      baseChangeLoopCompletedEnvelopingAut T hΦ hΦs a
        (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) g)
        (Algebra.TensorProduct.map φ (.id R Û) z) := by
  have := Module.finitePresentation_of_projective R S
  have := Module.finitePresentation_of_projective R T
  set gT := Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) g
  -- Both sides are homomorphisms of `R`-algebras which agree on `S`, so it is enough to compare
  -- them on `Û`.
  refine AlgHom.congr_fun (φ₁ := (Algebra.TensorProduct.map φ (.id R Û)).comp
    ((baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g : _ →ₐ[S] _).restrictScalars R))
    (φ₂ := ((baseChangeLoopCompletedEnvelopingAut T hΦ hΦs a gT : _ →ₐ[T] _).restrictScalars R).comp
      (Algebra.TensorProduct.map φ (.id R Û))) (Algebra.TensorProduct.ext ?_ ?_) z
  · ext s
    have hs := (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g).commutes s
    have ht := (baseChangeLoopCompletedEnvelopingAut T hΦ hΦs a gT).commutes (φ s)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply] at hs ht
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul, map_one, hs, ht]
  · -- The two sides are continuous in `x ∈ Û`, read in `Û_T`, and agree on the dense image of `U`.
    refine AlgHom.ext fun x ↦ (completedEnvelopingBaseChangeEquiv T Φ hΦ hΦs a).injective ?_
    have hF : Continuous fun x : Û ↦ completedEnvelopingBaseChangeHom T Φ hΦ hΦs a
        (Algebra.TensorProduct.map φ (.id R Û)
          (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g (1 ⊗ₜ x))) := by
      obtain ⟨n, s, τ, hτ, hg⟩ := isCoefficientwiseContinuous_iff.1
        (isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingAut (hΦ := hΦ) (hΦs := hΦs)
          (a := a) g)
      simp only [hg, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact continuous_finsetSum _ fun i _ ↦
        (continuous_completedEnvelopingBaseChangeHom_tmul T Φ hΦ hΦs a (φ (s i))).comp (hτ i)
    have hG := (MaurerCartanAction.continuous_completedEnvelopingAut
      (baseChangeLoopMaurerCartanAction T Φ) (hΦ.baseChange T) _ (algebraMap R T a) gT).comp
        (continuous_completedEnvelopingBaseChangeHom_tmul T Φ hΦ hΦs a 1)
    have h := congr_fun ((denseRange_toCompletedEnveloping Φ hΦ hΦs a).equalizer hF hG
      (funext fun b ↦ ?_)) x
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one,
        AlgHom.id_apply, completedEnvelopingBaseChangeEquiv_apply,
        completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut]
      exact h
    · exact (congrArg (completedEnvelopingBaseChangeHom T Φ hΦ hΦs a)
        (map_baseChangeLoopCompletedEnvelopingAut_toCompletedEnveloping φ g b)).trans
          (completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut _ _ _ _ _ _)

variable (S hΦ hΦs a) in
/-- The action of the loops with coefficients in `S` on `S ⊗[R] Û`, by ring automorphisms. -/
def baseChangeLoopCompletedEnvelopingRingAut :
    Derivation.adjointFormStabilizer S⸨X⸩ Φ →* RingAut (S ⊗[R] Û) :=
  (MulSemiringAction.toRingAut (S ⊗[R] Û ≃ₐ[S] S ⊗[R] Û) _).comp
    (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a)

@[simp]
theorem baseChangeLoopCompletedEnvelopingRingAut_apply
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (z : S ⊗[R] Û) :
    baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g z =
      baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g z :=
  (rfl)

/-- For `S = R`, loops over `R` act on `R ⊗[R] Û` through the second factor. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_self_tmul
    (g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) (s : R) (x : Û) :
    baseChangeLoopCompletedEnvelopingRingAut R hΦ hΦs a g (s ⊗ₜ x) =
      s ⊗ₜ (loopMaurerCartanAction R H Φ).completedEnvelopingAut hΦ hΦs a g x := by
  have h : HahnSeries.mapAlgHom (Algebra.ofId R R) = AlgHom.id R R⸨X⸩ := by
    rw [Algebra.ofId_self, HahnSeries.mapAlgHom_id]
  rw [baseChangeLoopCompletedEnvelopingRingAut_apply,
    ← baseChangeLoopCompletedEnvelopingAut_adjointFormStabilizerMap_tmul, h,
    Derivation.adjointFormStabilizerMap_id, MonoidHom.id_apply]

/-- The inverse of the automorphism given by a loop is the action of the inverse loop. -/
@[simp]
theorem baseChangeLoopCompletedEnvelopingRingAut_symm_apply
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (z : S ⊗[R] Û) :
    (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g).symm z =
      baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g⁻¹ z := by
  rw [← baseChangeLoopCompletedEnvelopingRingAut_apply, map_inv, RingAut.inv_apply]

/-- Loops with coefficients in `S` fix the scalars in `S`. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_algebraMap
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (s : S) :
    baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g (algebraMap S (S ⊗[R] Û) s) =
      algebraMap S (S ⊗[R] Û) s := by
  rw [baseChangeLoopCompletedEnvelopingRingAut_apply, AlgEquiv.commutes]

/-- The inverse of the action of a loop on `S ⊗[R] Û` is coefficientwise continuous on `Û`. -/
theorem isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    IsCoefficientwiseContinuous fun x : Û ↦
      (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g).symm ((1 : S) ⊗ₜ[R] x) := by
  simpa only [baseChangeLoopCompletedEnvelopingRingAut_symm_apply] using
    isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingAut g⁻¹

/-- The action of the loops on `S ⊗[R] Û` by ring automorphisms is natural in `S`. -/
theorem map_baseChangeLoopCompletedEnvelopingRingAut {T : Type*} [CommRing T] [Algebra R T]
    [Module.Finite R T] [Module.Projective R T] (φ : S →ₐ[R] T)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (z : S ⊗[R] Û) :
    Algebra.TensorProduct.map φ (.id R Û)
        (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g z) =
      baseChangeLoopCompletedEnvelopingRingAut T hΦ hΦs a
        (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) g)
        (Algebra.TensorProduct.map φ (.id R Û) z) := by
  rw [baseChangeLoopCompletedEnvelopingRingAut_apply,
    baseChangeLoopCompletedEnvelopingRingAut_apply, map_baseChangeLoopCompletedEnvelopingAut]

local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a

/-- **Inner corrections of a convergent series of derivations.** Let a monoid `M` act on
`S ⊗[R] Û` through loops with coefficients in `S` which fix the elements `1 ⊗ zₚ`, for central
elements `zₚ` of `Û`. Let the series `∑ zₚ δₚ` of derivations of `Û` converge pointwise to the
derivation `D`. If `cₚ` is an inner correction of `S ⊗ δₚ` and the series `∑ (1 ⊗ zₚ) cₚ(g)`
converges to `b g` in the completed enveloping algebra over `S`, for every `g`, then `b` is an
inner correction of `S ⊗ D`. -/
theorem isInnerCorrection_baseChange_of_hasSum {M ι : Type*} [Monoid M]
    (f : M →* Derivation.adjointFormStabilizer S⸨X⸩ Φ) {z : ι → Subalgebra.center R Û}
    (hz : ∀ g p, baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (f g) (1 ⊗ₜ (z p : Û)) =
      1 ⊗ₜ (z p : Û))
    {δ : ι → derivationLieAlgebra R Û} {D : derivationLieAlgebra R Û}
    (hD : ∀ x, HasSum (fun p ↦ (z p : Û) * (δ p : Module.End R Û) x) ((D : Module.End R Û) x))
    {c : ι → M → S ⊗[R] Û}
    (hc : ∀ p, derivationLieAlgebra.IsInnerCorrection
      ((baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a).comp f)
      (derivationLieAlgebra.baseChange S (δ p)) (c p))
    {b : M → S ⊗[R] Û} (hb : ∀ g, HasSum (fun p ↦ E (1 ⊗ₜ (z p : Û) * c p g)) (E (b g))) :
    derivationLieAlgebra.IsInnerCorrection
      ((baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a).comp f)
      (derivationLieAlgebra.baseChange S D) b := by
  -- Give `S ⊗[R] Û` the topology of the completed enveloping algebra over `S`.
  let : TopologicalSpace (S ⊗[R] Û) := .induced E inferInstance
  have hE : IsInducing E := .induced E
  have : IsTopologicalRing (S ⊗[R] Û) := isTopologicalRing_induced E
  have : T2Space (S ⊗[R] Û) :=
    .of_injective_continuous (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1
      hE.continuous
  let z' (p : ι) : Subalgebra.center S (S ⊗[R] Û) :=
    ⟨1 ⊗ₜ (z p : Û), Algebra.TensorProduct.tmul_mem_center_baseChange 1 (z p).property⟩
  refine .of_hasSum (fun g ↦ hE.continuous_iff.2 ?_)
    (δ := fun p ↦ z' p • derivationLieAlgebra.baseChange S (δ p))
    (b := fun p g ↦ (z' p : S ⊗[R] Û) * c p g)
    (fun p ↦ (hc p).center_smul (z' p) fun g ↦ ?_) (fun x ↦ (hE.hasSum_iff _ _).1 ?_)
      fun g ↦ (hE.hasSum_iff _ _).1 (hb g)
  · simpa only [Function.comp_def, MonoidHom.comp_apply,
      baseChangeLoopCompletedEnvelopingRingAut_apply,
      completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut] using
        (MaurerCartanAction.continuous_completedEnvelopingAut
          (baseChangeLoopMaurerCartanAction S Φ) _ _ _ (f g)).comp hE.continuous
  · rw [MonoidHom.comp_apply, baseChangeLoopCompletedEnvelopingRingAut_apply, hz]
  · simpa only [Function.comp_def, derivationLieAlgebra.center_smul_apply, z'] using
      hasSum_completedEnvelopingBaseChangeHom_baseChange_derivation S hD x

end Projective

end TauCeti.CurrentAlgebra
