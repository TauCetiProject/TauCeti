/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.BaseChange.Derivation
public import TauCeti.Algebra.Lie.Current.MaurerCartan.VectorField
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Conjugating vector fields by loops with coefficients

Let `H` be the coordinate Hopf algebra of an affine group `G` over a commutative ring `R` whose
cotangent space at the identity is finite and projective, let `𝔤` be its Lie algebra, and let `Φ` be
an invariant symmetric form on `𝔤`. Let `Û` be the completed enveloping algebra of the residue
central extension of `𝔤((t))` at a central value `a`, and let `S` be a commutative `R`-algebra which
is a finite projective `R`-module. The loops `g ∈ G(S((t)))` which preserve `Φ` act on `S ⊗[R] Û` by
automorphisms of `S`-algebras.

For a Laurent series `h` over `R`, the derivation `D_h` of `Û` which extends `h d/dt` extends to the
derivation `S ⊗ D_h` of `S ⊗[R] Û`. If `2 r Φ = a Φ`, for instance `r = a / 2`, this file gives
elements `b g` of `S ⊗[R] Û` with

`g ∘ (S ⊗ D_h) ∘ g⁻¹ = S ⊗ D_h + ad (b g)` and `b (g g') = b g + g · b g'`.

They correspond to `r Res(h Φ(dlog g, dlog g) dt) - ι(h dlog g)` in the completed enveloping algebra
`Û_S` over `S`. For loops over `R` they are the elements `1 ⊗ b g` of the correction over `R`, and
for an infinitesimal loop, with `dlog g = e x′` for a scalar `e` of `S` of square zero, `b g` is
`-e (S ⊗ D_h) (ι x)`.

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeLoopVectorFieldCorrection`: the elements `b g`.

## Main results

* `isInnerCorrection_baseChange_vectorFieldCompletedEnvelopingDerivation`, in the namespace
  `TauCeti.CurrentAlgebra`: the conjugation formula and the product law.
* `TauCeti.CurrentAlgebra.baseChangeLoopVectorFieldCorrection_eq_of_baseChangeHom_eq`: the formula
  for `b g` in `S ⊗[R] Û`.
* `TauCeti.CurrentAlgebra.map_baseChangeLoopVectorFieldCorrection`: the elements `b g` are natural
  in `S`.
* `TauCeti.CurrentAlgebra.baseChangeLoopVectorFieldCorrection_adjointFormStabilizerMap`: the value
  at a loop over `R`.
* `TauCeti.CurrentAlgebra.baseChangeLoopVectorFieldCorrection_of_logDeriv_eq_smul`: the value at an
  infinitesimal loop.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open Filter TauCeti.UniversalEnvelopingAlgebra Topology
open LieAlgebra.ofTwoCocycle (envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (S : Type*) [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Projective R S]
  {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm) (a : R)

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
-- The extension of the form to `S ⊗[R] 𝔤`, its invariance and its symmetry.
local notation "ΦS" => LinearMap.BilinForm.baseChange S Φ
local notation "hΦS" => LinearMap.BilinForm.lieInvariant.baseChange S hΦ
local notation "hΦsS" => LinearMap.BilinForm.isSymm_baseChange S hΦs
local notation "aS" => algebraMap R S a
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The correction of the vector field `h d/dt`** under a loop `g` with coefficients in `S`: the
element of `S ⊗[R] Û` which corresponds to `r Res(h Φ(dlog g, dlog g) dt) - ι(h dlog g)` under the
isomorphism with the completed enveloping algebra over `S`. -/
def baseChangeLoopVectorFieldCorrection (r : R) (h : R⸨X⸩)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) : S ⊗[R] Û :=
  (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm
    ((baseChangeLoopMaurerCartanAction S Φ).vectorFieldCorrection hΦS hΦsS aS (algebraMap R S r)
      (HahnSeries.mapAlgHom (Algebra.ofId R S) h) g)

/-- The image of the correction in the completed enveloping algebra over `S`. -/
@[simp]
theorem completedEnvelopingBaseChangeHom_baseChangeLoopVectorFieldCorrection (r : R) (h : R⸨X⸩)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
        (baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h g) =
      (baseChangeLoopMaurerCartanAction S Φ).vectorFieldCorrection hΦS hΦsS aS (algebraMap R S r)
        (HahnSeries.mapAlgHom (Algebra.ofId R S) h) g := by
  rw [← completedEnvelopingBaseChangeEquiv_apply, baseChangeLoopVectorFieldCorrection,
    AlgEquiv.apply_symm_apply]

variable {S hΦ hΦs a}

/-- The correction vanishes at the identity. -/
@[simp]
theorem baseChangeLoopVectorFieldCorrection_one (r : R) (h : R⸨X⸩) :
    baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h 1 = 0 := by
  rw [baseChangeLoopVectorFieldCorrection, MaurerCartanAction.vectorFieldCorrection_one, map_zero]

/-- The correction of the zero vector field vanishes. -/
@[simp]
theorem baseChangeLoopVectorFieldCorrection_zero (r : R)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    baseChangeLoopVectorFieldCorrection S hΦ hΦs a r 0 g = 0 := by
  rw [baseChangeLoopVectorFieldCorrection, map_zero, MaurerCartanAction.vectorFieldCorrection_zero,
    map_zero]

/-- The correction is additive in the vector field. -/
theorem baseChangeLoopVectorFieldCorrection_add (r : R) (h h' : R⸨X⸩)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    baseChangeLoopVectorFieldCorrection S hΦ hΦs a r (h + h') g =
      baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h g +
        baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h' g := by
  simp only [baseChangeLoopVectorFieldCorrection, map_add,
    MaurerCartanAction.vectorFieldCorrection_add]

/-- The correction is homogeneous in the vector field. -/
theorem baseChangeLoopVectorFieldCorrection_smul (r s : R) (h : R⸨X⸩)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    baseChangeLoopVectorFieldCorrection S hΦ hΦs a r (s • h) g =
      s • baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h g := by
  rw [baseChangeLoopVectorFieldCorrection, map_smul, ← algebraMap_smul S s,
    MaurerCartanAction.vectorFieldCorrection_smul, map_smul, algebraMap_smul,
    baseChangeLoopVectorFieldCorrection]

/-- The corrections of the vector fields `tᵐ d/dt` tend to zero in the completed enveloping algebra
over `S`, as `m → ∞`. -/
theorem tendsto_baseChangeLoopVectorFieldCorrection_single (r : R)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    Tendsto (fun m : ℤ ↦ completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
      (baseChangeLoopVectorFieldCorrection S hΦ hΦs a r (HahnSeries.single m 1) g))
        atTop (𝓝 0) := by
  simpa [HahnSeries.mapAlgHom_ofId_apply] using
    (baseChangeLoopMaurerCartanAction S Φ).tendsto_vectorFieldCorrection_single hΦS hΦsS aS
      (algebraMap R S r) g

/-- **The inner correction of a vector field under loops with coefficients in `S`.** Let
`2 r Φ = a Φ`, for instance `r = a / 2`. For every Laurent series `h` over `R`, conjugating the
extension of `D_h` to `S ⊗[R] Û` by a loop `g` with coefficients in `S` adds the inner derivation of
`TauCeti.CurrentAlgebra.baseChangeLoopVectorFieldCorrection`, and these elements satisfy
`b (g g') = b g + g · b g'`. -/
theorem isInnerCorrection_baseChange_vectorFieldCompletedEnvelopingDerivation {r : R}
    (hr : (2 * r) • Φ = a • Φ) (h : R⸨X⸩) :
    derivationLieAlgebra.IsInnerCorrection (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a)
      (derivationLieAlgebra.baseChange S (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h))
      (baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h) := by
  have hrS : (2 * algebraMap R S r) • ΦS = aS • ΦS := by
    ext x y
    simpa [Algebra.smul_def, map_ofNat (algebraMap R S) 2] using
      congrArg (algebraMap R S) (LinearMap.congr_fun₂ hr x y)
  -- Transport the correction over `S` along the isomorphism `S ⊗[R] Û ≃ Û_S`. By definition,
  -- `baseChangeLoopVectorFieldCorrection` is the transported correction.
  refine ((baseChangeLoopMaurerCartanAction S
    Φ).isInnerCorrection_vectorFieldCompletedEnvelopingDerivation (hΦ := hΦS) (hΦs := hΦsS)
      hrS (.id _) (h := HahnSeries.mapAlgHom (Algebra.ofId R S) h) fun g u ↦ ?_).of_ringEquiv
        (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).toRingEquiv (fun g x ↦ ?_) fun x ↦ ?_
  · simp [baseChangeLoopAdjoint_smul]
  · simp
  · simpa using completedEnvelopingBaseChangeHom_baseChange_vectorFieldCompletedEnvelopingDerivation
      S h x

/-- **The formula for the correction in `S ⊗[R] Û`.** If `h dlog g` is the current over `S` given by
`w ∈ S ⊗[R] 𝔤((t))`, then the correction at `g` is `r Res(h Φ(dlog g, dlog g) dt) - ι(w)`. -/
theorem baseChangeLoopVectorFieldCorrection_eq_of_baseChangeHom_eq (r : R) (h : R⸨X⸩)
    {g : Derivation.adjointFormStabilizer S⸨X⸩ Φ} {w : S ⊗[R] currentAlgebra R 𝔤}
    (hw : baseChangeHom R S 𝔤 w =
      HahnSeries.mapAlgHom (Algebra.ofId R S) h • baseChangeLoopLogDeriv R H S g) :
    baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h g =
      algebraMap S (S ⊗[R] Û) (algebraMap R S r * residueProductPairing S (S ⊗[R] 𝔤) ΦS
        (baseChangeLoopLogDeriv R H S g) (baseChangeHom R S 𝔤 w)) -
      ((toCompletedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ
        envelopingι (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs) a).baseChange S w := by
  apply (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).injective
  simp only [completedEnvelopingBaseChangeEquiv_apply, map_sub, AlgHom.commutes,
    completedEnvelopingBaseChangeHom_baseChangeLoopVectorFieldCorrection,
    completedEnvelopingBaseChangeHom_baseChange_envelopingι,
    MaurerCartanAction.vectorFieldCorrection_def, baseChangeLoopMaurerCartanAction_logDeriv, hw]

/-- **The correction is natural in the coefficients**: for a map `φ : S → T` of finite projective
`R`-algebras, `φ ⊗ Û` carries the correction at `g` to the correction at the image of `g` over
`T`. -/
theorem map_baseChangeLoopVectorFieldCorrection {T : Type*} [CommRing T] [Algebra R T]
    [Module.Finite R T] [Module.Projective R T] (φ : S →ₐ[R] T) (r : R) (h : R⸨X⸩)
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    Algebra.TensorProduct.map φ (.id R Û) (baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h g) =
      baseChangeLoopVectorFieldCorrection T hΦ hΦs a r h
        (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) g) := by
  have := Module.finitePresentation_of_projective R S
  obtain ⟨w, hw⟩ := (baseChangeHom_bijective (R := R) (S := S) (L := 𝔤)).2
    (HahnSeries.mapAlgHom (Algebra.ofId R S) h • baseChangeLoopLogDeriv R H S g)
  set gT := Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) g with hgT
  have hκ : LieAlgebra.ExtendScalars.cancelBaseChange R T T⸨X⸩ 𝔤
      (baseChangeLoopLogDeriv R H T gT) =
      (HahnSeries.mapAlgHom φ).toLinearMap.rTensor 𝔤
        (LieAlgebra.ExtendScalars.cancelBaseChange R S S⸨X⸩ 𝔤 (baseChangeLoopLogDeriv R H S g)) := by
    rw [hgT, Derivation.coe_adjointFormStabilizerMap,
      cancelBaseChange_baseChangeLoopLogDeriv_mapValue]
  -- The image of `w` represents `h dlog g` over `T`.
  have hwT : baseChangeHom R T 𝔤 (φ.toLinearMap.rTensor _ w) =
      HahnSeries.mapAlgHom (Algebra.ofId R T) h • baseChangeLoopLogDeriv R H T gT := by
    apply (LieAlgebra.ExtendScalars.cancelBaseChange R T T⸨X⸩ 𝔤).injective
    have hh : HahnSeries.mapAlgHom φ (HahnSeries.mapAlgHom (Algebra.ofId R S) h) =
        HahnSeries.mapAlgHom (Algebra.ofId R T) h := by
      rw [← AlgHom.comp_apply, ← HahnSeries.mapAlgHom_comp, Algebra.comp_ofId]
    simp only [LieEquiv.coe_toLieHom, cancelBaseChange_baseChangeHom_rTensor, hw, map_smul,
      AlgHom.rTensor_toLinearMap_apply_smul, hκ, hh]
  rw [baseChangeLoopVectorFieldCorrection_eq_of_baseChangeHom_eq r h hw,
    baseChangeLoopVectorFieldCorrection_eq_of_baseChangeHom_eq r h hwT, map_sub,
    map_baseChange_envelopingι, residueProductPairing_baseChange, residueProductPairing_baseChange,
    hκ, cancelBaseChange_baseChangeHom_rTensor, LinearMap.BilinForm.baseChange_rTensor_rTensor,
    HahnSeries.coeff_mapAlgHom]
  simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul, map_mul,
    map_one, Algebra.algebraMap_self_apply, AlgHom.commutes]

/-- **The correction at a loop over `R`** is the extension `1 ⊗ b g` of the correction over `R`. -/
theorem baseChangeLoopVectorFieldCorrection_adjointFormStabilizerMap (r : R) (h : R⸨X⸩)
    (g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) :
    baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h
        (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom (Algebra.ofId R S)) g) =
      1 ⊗ₜ (loopMaurerCartanAction R H Φ).vectorFieldCorrection hΦ hΦs a r h g := by
  have hr (s : R) : (1 : S) ⊗ₜ[R] algebraMap R Û s = algebraMap S (S ⊗[R] Û) (algebraMap R S s) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul s).symm
  have hg : baseChangeLoopLogDeriv R H S
      (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom (Algebra.ofId R S)) g) =
        baseChangeHom R S 𝔤 (1 ⊗ₜ loopLogDeriv R H g) := by
    rw [Derivation.coe_adjointFormStabilizerMap, baseChangeLoopLogDeriv_mapValue]
  rw [baseChangeLoopVectorFieldCorrection_eq_of_baseChangeHom_eq r h
    (w := 1 ⊗ₜ (h • loopLogDeriv R H g)) (by rw [hg, baseChangeHom_tmul_smul]), hg,
    residueProductPairing_baseChangeHom_one_tmul, ← map_mul, ← hr, LinearMap.baseChange_tmul,
    ← TensorProduct.tmul_sub, MaurerCartanAction.vectorFieldCorrection_def,
    loopMaurerCartanAction_logDeriv, LinearMap.comp_apply, AlgHom.toLinearMap_apply]

/-- **The correction at an infinitesimal loop.** Let `e : S` have square zero, and let the loop `g`
have the logarithmic derivative `e x′`, for the current over `S` given by `x ∈ S ⊗[R] 𝔤((t))`. Then
the correction at `g` is `-e (S ⊗ D_h) (ι x)`. -/
theorem baseChangeLoopVectorFieldCorrection_of_logDeriv_eq_smul {e : S} (he : e * e = 0) (r : R)
    (h : R⸨X⸩) {g : Derivation.adjointFormStabilizer S⸨X⸩ Φ} {x : S ⊗[R] currentAlgebra R 𝔤}
    (hg : baseChangeLoopLogDeriv R H S g =
      e • vectorFieldDerivation S (S ⊗[R] 𝔤) 1 (baseChangeHom R S 𝔤 x)) :
    baseChangeLoopVectorFieldCorrection S hΦ hΦs a r h g =
      -(e • (derivationLieAlgebra.baseChange S
        (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h) : Module.End S (S ⊗[R] Û))
          (((toCompletedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ
            envelopingι (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs) a).baseChange S x)) := by
  apply (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).injective
  rw [map_neg, map_smul, completedEnvelopingBaseChangeEquiv_apply,
    completedEnvelopingBaseChangeEquiv_apply,
    completedEnvelopingBaseChangeHom_baseChangeLoopVectorFieldCorrection,
    completedEnvelopingBaseChangeHom_baseChange_vectorFieldCompletedEnvelopingDerivation,
    completedEnvelopingBaseChangeHom_baseChange_envelopingι]
  exact MaurerCartanAction.vectorFieldCorrection_of_logDeriv_eq_smul _ _ _ _ he _ _
    ((baseChangeLoopMaurerCartanAction_logDeriv g).trans hg)

end TauCeti.CurrentAlgebra
