/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.LevelDeformation.BaseChange
public import TauCeti.Algebra.Lie.Current.LevelDeformation.OuterDerivation
public import TauCeti.Algebra.Lie.Current.MaurerCartan.LevelDeformation
import TauCeti.Algebra.Central.TensorProduct

/-!
# Loops with coefficients acting on the deformation in the level

Let `G` be an affine group over a commutative ring `R` with finite projective cotangent space and
Lie algebra `𝔤`, let `Φ` be an invariant symmetric form on `𝔤`, let `Û` be the completed enveloping
algebra of the residue central extension of `𝔤((t))` at the central value `a`, and let `A_ℏ` be its
deformation in the level. Suppose that `𝔤` and the modules of currents of order at least `n` are
free, for instance that `R` is a field. Let `S` be a commutative `R`-algebra which is a finite
projective `R`-module. The loops `g ∈ G(S((t)))` which preserve `Φ` act on `S ⊗[R] Û`, and on the
deformation `A_ℏ(S)` of the completed enveloping algebra over `S`. The elements `x` of `A_ℏ` map to
`A_ℏ(S)`.

If `g` fixes `1 ⊗ π x` for the specialization `π x` of `x` in `Û`, then `g x - x` is divisible by
`ℏ` in `A_ℏ(S)`. This file defines the divided change

`b(g) = (g x - x) / ℏ mod ℏ`

as an element of `S ⊗[R] Û`. If `π x` is central, `x` also gives the derivation
`δ = [x, -] / ℏ mod ℏ` of `Û`, and for a monoid of loops which fix `1 ⊗ π x` the elements `b(g)`
satisfy

`g ∘ (S ⊗ δ) ∘ g⁻¹ = S ⊗ δ + ad (b(g))` and `b(g g') = b(g) + g · b(g')`.

For loops over `R` the divided change is `1 ⊗ b(g)`, for the divided change `b(g)` in `Û`.

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeLoopFixedLift`: the subalgebra of the `x` in `A_ℏ` with
  `g · (1 ⊗ π x) = 1 ⊗ π x`.
* `TauCeti.CurrentAlgebra.baseChangeLoopDividedChange`: the linear map `x ↦ (g x - x) / ℏ mod ℏ` on
  this subalgebra.

## Main results

* `TauCeti.CurrentAlgebra.levelDeformationBaseChangeHom_tmul_loopMaurerCartanAction`: the
  comparison `S ⊗[R] A_ℏ → A_ℏ(S)` commutes with the loops over `R`.
* `TauCeti.CurrentAlgebra.exists_levelParameter_mul_eq_levelDeformationAut_sub`: the equation
  `ℏ q = g x - x` has a solution `q` in `A_ℏ(S)`.
* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange`: the divided
  change is computed by every solution `q` of `ℏ q = g x - x`.
* `TauCeti.CurrentAlgebra.baseChangeLoopDividedChange_apply_mul`: the Leibniz rule.
* `TauCeti.CurrentAlgebra.baseChangeLoopDividedChange_eq_add_of_eq_add_mul`: the change of lift.
* `TauCeti.CurrentAlgebra.baseChangeLoopDividedChange_mul`: the cocycle law for two loops.
* `TauCeti.CurrentAlgebra.baseChangeLoopDividedChange_adjointFormStabilizerMap`: the divided change
  under a loop over `R`.
* `TauCeti.CurrentAlgebra.isInnerCorrection_baseChange_levelDividedDerivation`: the conjugation
  formula and the product law.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the outer
  derivations obtained by deforming the level.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

/-! ### Loops over the base ring acting on the deformation -/

section Deformation

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (S : Type*) [CommRing S] [Algebra R S]
  {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm) (a : R)

local notation "ΦS" => LinearMap.BilinForm.baseChange S Φ
local notation "hΦS" => LinearMap.BilinForm.lieInvariant.baseChange S hΦ
local notation "hΦsS" => LinearMap.BilinForm.isSymm_baseChange S hΦs
-- The loops over `R` preserving `Φ`, as loops with coefficients in `S`.
local notation "bS" =>
  Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom (Algebra.ofId R S))

/-- **The comparison of deformations commutes with loops over `R`.** -/
theorem levelDeformationBaseChangeHom_tmul_loopMaurerCartanAction
    (g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) (s : S) (x : LevelDeformation Φ hΦ hΦs a) :
    levelDeformationBaseChangeHom S Φ hΦ hΦs a
        (s ⊗ₜ (loopMaurerCartanAction R H Φ).levelDeformationAut hΦ hΦs a g x) =
      (baseChangeLoopMaurerCartanAction S Φ).levelDeformationAut hΦS hΦsS (algebraMap R S a) (bS g)
        (levelDeformationBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ x)) := by
  refine congrFun ((denseRange_toLevelDeformation Φ hΦ hΦs a).equalizer
    ((continuous_levelDeformationBaseChangeHom_tmul S Φ hΦ hΦs a s).comp
      (MaurerCartanAction.continuous_levelDeformationAut _ _ _ _ g))
    ((MaurerCartanAction.continuous_levelDeformationAut _ _ _ _ _).comp
      (continuous_levelDeformationBaseChangeHom_tmul S Φ hΦ hΦs a s)) (funext fun b ↦ ?_)) x
  simp only [Function.comp_apply, MaurerCartanAction.levelDeformationAut_toLevelDeformation,
    levelDeformationBaseChangeHom_tmul_toLevelDeformation,
    extensionEnvelopingBaseChangeHom_tmul_loopMaurerCartanAction]

end Deformation

/-! ### The divided change under a loop with coefficients in `S` -/

section Free

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (S : Type*) [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Projective R S]
  {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm) (a : R)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "A" => LevelDeformation Φ hΦ hΦs a
local notation "π" => levelSpecialization Φ hΦ hΦs a
-- The extension of the form to `S`, its deformation and the specialization of it.
local notation "ΦS" => LinearMap.BilinForm.baseChange S Φ
local notation "hΦS" => LinearMap.BilinForm.lieInvariant.baseChange S hΦ
local notation "hΦsS" => LinearMap.BilinForm.isSymm_baseChange S hΦs
local notation "aS" => algebraMap R S a
local notation "πS" => levelSpecialization ΦS hΦS hΦsS aS
local notation "ℏS" => levelParameter ΦS hΦS hΦsS aS
-- The comparisons `S ⊗[R] Û → Û_S` and `S ⊗[R] A_ℏ → A_ℏ(S)`.
local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
local notation "Eℏ" => levelDeformationBaseChangeHom S Φ hΦ hΦs a
local notation "ρS" => MaurerCartanAction.levelDeformationAut
  (baseChangeLoopMaurerCartanAction S Φ) hΦS hΦsS aS

/-- The subalgebra of the elements `x` of `A_ℏ` with specialization fixed by the loop `g` with
coefficients in `S`, that is, with `g · (1 ⊗ π x) = 1 ⊗ π x` in `S ⊗[R] Û`. These are the elements
whose image in the deformation over `S` is not moved by `g` modulo `ℏ`. -/
def baseChangeLoopFixedLift (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) : Subalgebra R A :=
  AlgHom.equalizer
    ((((baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g).toAlgHom).restrictScalars R).comp
      (Algebra.TensorProduct.includeRight.comp π))
    (Algebra.TensorProduct.includeRight.comp π)

variable {S hΦ hΦs a} {g : Derivation.adjointFormStabilizer S⸨X⸩ Φ}

@[simp]
theorem mem_baseChangeLoopFixedLift {x : A} :
    x ∈ baseChangeLoopFixedLift S hΦ hΦs a g ↔
      baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g (1 ⊗ₜ π x) = 1 ⊗ₜ π x :=
  AlgHom.mem_equalizer _ _ _

/-- The image in the deformation over `S` of an element of `A_ℏ` with specialization fixed by `g` is
not moved by `g` modulo `ℏ`. -/
theorem levelDeformationBaseChangeHom_mem_equalizer
    (x : baseChangeLoopFixedLift S hΦ hΦs a g) :
    Eℏ (1 ⊗ₜ (x : A)) ∈ AlgHom.equalizer ((πS).comp (ρS g).toAlgHom) πS := by
  rw [MaurerCartanAction.mem_equalizer_levelDeformationAut_iff,
    levelSpecialization_levelDeformationBaseChangeHom_tmul,
    ← completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut,
    mem_baseChangeLoopFixedLift.1 x.property]

-- Over a field the two freeness conditions are found by instance search.
variable [Module.Free R (Module.Dual R (Bialgebra.CotangentSpace R H))]
  [∀ n : ℕ, Module.Free R (orderSubmodule R (Module.Dual R (Bialgebra.CotangentSpace R H)) n)]

/-- **The change of a lift is divisible by `ℏ`**: if the specialization of `x` is fixed by `g`, then
`ℏ q = g x - x` has a solution `q` in the deformation over `S`. -/
theorem exists_levelParameter_mul_eq_levelDeformationAut_sub
    (x : baseChangeLoopFixedLift S hΦ hΦs a g) :
    ∃ q, ℏS * q = ρS g (Eℏ (1 ⊗ₜ (x : A))) - Eℏ (1 ⊗ₜ (x : A)) :=
  AlgHom.exists_mul_eq_sub_of_mem_equalizer _ _
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero ΦS hΦS hΦsS aS)
    (levelDeformationBaseChangeHom_mem_equalizer x)

variable (S hΦ hΦs a g) in
/-- **The divided change of a lift under a loop with coefficients in `S`**: the linear map
`x ↦ (g x - x) / ℏ mod ℏ`, with values in `S ⊗[R] Û`, on the elements `x` of `A_ℏ` with
specialization fixed by `g`. Here `g` acts on the image of `x` in the deformation over `S`. -/
def baseChangeLoopDividedChange : baseChangeLoopFixedLift S hΦ hΦs a g →ₗ[R] S ⊗[R] Û where
  toFun x := (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm
    (levelDividedDifference (ρS g).toAlgHom ⟨_, levelDeformationBaseChangeHom_mem_equalizer x⟩)
  map_add' x y := by
    rw [← map_add, ← map_add]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    simp only [Subalgebra.coe_add, TensorProduct.tmul_add, map_add]
  map_smul' r x := by
    refine Eq.trans ?_ (algebraMap_smul S r _)
    rw [← map_smul, ← map_smul]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    simp only [Subalgebra.coe_smul, TensorProduct.tmul_smul]
    rw [← algebraMap_smul S r ((1 : S) ⊗ₜ[R] (x : A)), map_smul]

/-- The divided change is the divided difference of the image of `x` in the deformation over `S`,
under the comparison with the completed enveloping algebra over `S`. -/
theorem completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange_eq_levelDividedDifference
    (x : baseChangeLoopFixedLift S hΦ hΦs a g) :
    E (baseChangeLoopDividedChange S hΦ hΦs a g x) = levelDividedDifference (ρS g).toAlgHom
      ⟨_, levelDeformationBaseChangeHom_mem_equalizer x⟩ :=
  (completedEnvelopingBaseChangeEquiv_apply ..).symm.trans (AlgEquiv.apply_symm_apply _ _)

/-- **The divided change is computed by any solution** `q` of `ℏ q = g x - x` in the deformation
over `S`: its image in the completed enveloping algebra over `S` is the specialization of `q`. -/
theorem completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange
    {x : baseChangeLoopFixedLift S hΦ hΦs a g} {q : LevelDeformation ΦS hΦS hΦsS aS}
    (hq : ℏS * q = ρS g (Eℏ (1 ⊗ₜ (x : A))) - Eℏ (1 ⊗ₜ (x : A))) :
    E (baseChangeLoopDividedChange S hΦ hΦs a g x) = πS q :=
  (completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange_eq_levelDividedDifference x).trans
    (AlgHom.dividedDifference_eq_of_mul_eq _ _ _ _ hq)

/-- The divided change is continuous, as a map to the completed enveloping algebra over `S`. -/
theorem continuous_completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange :
    Continuous fun x ↦ E (baseChangeLoopDividedChange S hΦ hΦs a g x) := by
  simp only [completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange_eq_levelDividedDifference]
  exact (continuous_levelDividedDifference
    (MaurerCartanAction.continuous_levelDeformationAut _ _ _ _ g)).comp
      (((continuous_levelDeformationBaseChangeHom_tmul S Φ hΦ hΦs a 1).comp
        continuous_subtypeVal).subtype_mk _)

/-- The divided change vanishes at `1`. -/
@[simp]
theorem baseChangeLoopDividedChange_apply_one :
    baseChangeLoopDividedChange S hΦ hΦs a g 1 = 0 := by
  apply (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1
  rw [map_zero, completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange (q := 0), map_zero]
  rw [mul_zero, Subalgebra.coe_one, ← Algebra.TensorProduct.one_def, map_one, map_one, sub_self]

/-- **The Leibniz rule** for the divided change. -/
theorem baseChangeLoopDividedChange_apply_mul (x y : baseChangeLoopFixedLift S hΦ hΦs a g) :
    baseChangeLoopDividedChange S hΦ hΦs a g (x * y) =
      1 ⊗ₜ π x * baseChangeLoopDividedChange S hΦ hΦs a g y +
        baseChangeLoopDividedChange S hΦ hΦs a g x * 1 ⊗ₜ π y := by
  apply (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1
  have hxy : (⟨_, levelDeformationBaseChangeHom_mem_equalizer (x * y)⟩ :
      AlgHom.equalizer ((πS).comp (ρS g).toAlgHom) πS) =
        ⟨_, levelDeformationBaseChangeHom_mem_equalizer x⟩ *
          ⟨_, levelDeformationBaseChangeHom_mem_equalizer y⟩ := by
    refine Subtype.ext (Eq.trans ?_ (map_mul Eℏ (1 ⊗ₜ (x : A)) (1 ⊗ₜ (y : A))))
    exact congrArg Eℏ (by
      rw [Subalgebra.coe_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul])
  rw [map_add E, map_mul E, map_mul E,
    completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange_eq_levelDividedDifference, hxy,
    AlgHom.dividedDifference_mul _ _ _ _ (levelParameter_mem_center ΦS hΦS hΦsS aS),
    ← completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange_eq_levelDividedDifference,
    ← completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange_eq_levelDividedDifference,
    levelSpecialization_levelDeformationBaseChangeHom_tmul,
    levelSpecialization_levelDeformationBaseChangeHom_tmul]

/-- **Change of lift.** Replacing `x` by the lift `x + ℏ e` of the same element adds
`g · (1 ⊗ π e) - 1 ⊗ π e` to the divided change. -/
theorem baseChangeLoopDividedChange_eq_add_of_eq_add_mul
    {x y : baseChangeLoopFixedLift S hΦ hΦs a g} {e : A}
    (hxy : (y : A) = x + levelParameter Φ hΦ hΦs a * e) :
    baseChangeLoopDividedChange S hΦ hΦs a g y =
      baseChangeLoopDividedChange S hΦ hΦs a g x +
        (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g (1 ⊗ₜ π e) - 1 ⊗ₜ π e) := by
  apply (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1
  have h : Eℏ (1 ⊗ₜ (y : A)) = Eℏ (1 ⊗ₜ (x : A)) + ℏS * Eℏ (1 ⊗ₜ e) := by
    rw [hxy, TensorProduct.tmul_add, map_add,
      ← levelDeformationBaseChangeHom_one_tmul_levelParameter S Φ hΦ hΦs a, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [map_add, map_sub, completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut,
    completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange_eq_levelDividedDifference,
    completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange_eq_levelDividedDifference,
    AlgHom.dividedDifference_eq_add_of_eq_add_mul _ _ _ _
      (MaurerCartanAction.levelDeformationAut_levelParameter _ _ _ _ g)
      (x := ⟨_, levelDeformationBaseChangeHom_mem_equalizer x⟩) h,
    AlgEquiv.toAlgHom_apply, MaurerCartanAction.levelSpecialization_levelDeformationAut,
    levelSpecialization_levelDeformationBaseChangeHom_tmul]

/-- The divided change under the identity loop vanishes. -/
@[simp]
theorem baseChangeLoopDividedChange_one : baseChangeLoopDividedChange S hΦ hΦs a 1 = 0 := by
  refine LinearMap.ext fun x ↦ (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1 ?_
  rw [completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange (q := 0), LinearMap.zero_apply,
    map_zero, map_zero]
  rw [mul_zero, map_one, AlgEquiv.one_apply, sub_self]

/-- **The cocycle law**: if the specialization of `x` is fixed by the loops `g` and `g'`, then the
divided changes of `x` satisfy `b (g g') = b g + g · b g'`. The specialization of `x` need not be
central. -/
theorem baseChangeLoopDividedChange_mul {g' : Derivation.adjointFormStabilizer S⸨X⸩ Φ} {x : A}
    (hx : x ∈ baseChangeLoopFixedLift S hΦ hΦs a g)
    (hx' : x ∈ baseChangeLoopFixedLift S hΦ hΦs a g') :
    baseChangeLoopDividedChange S hΦ hΦs a (g * g') ⟨x, mem_baseChangeLoopFixedLift.2 <| by
        rw [map_mul, AlgEquiv.mul_apply, mem_baseChangeLoopFixedLift.1 hx',
          mem_baseChangeLoopFixedLift.1 hx]⟩ =
      baseChangeLoopDividedChange S hΦ hΦs a g ⟨x, hx⟩ +
        baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g
          (baseChangeLoopDividedChange S hΦ hΦs a g' ⟨x, hx'⟩) := by
  obtain ⟨p, hp⟩ := exists_levelParameter_mul_eq_levelDeformationAut_sub ⟨x, hx⟩
  obtain ⟨q, hq⟩ := exists_levelParameter_mul_eq_levelDeformationAut_sub ⟨x, hx'⟩
  apply (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1
  rw [map_add, completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut,
    completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange hp,
    completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange hq,
    ← MaurerCartanAction.levelSpecialization_levelDeformationAut, ← map_add]
  refine completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange ?_
  have hq' := congrArg (ρS g) hq
  rw [map_mul, MaurerCartanAction.levelDeformationAut_levelParameter, map_sub] at hq'
  rw [mul_add, hp, hq', map_mul, AlgEquiv.mul_apply]
  abel

/-- **The divided change under a loop over `R`** is the extension `1 ⊗ b` of the divided difference
`b = (g x - x) / ℏ mod ℏ` over `R`. -/
theorem baseChangeLoopDividedChange_adjointFormStabilizerMap
    {g : Derivation.adjointFormStabilizer R⸨X⸩ Φ} {x : A}
    (hx : (loopMaurerCartanAction R H Φ).completedEnvelopingAut hΦ hΦs a g (π x) = π x) :
    baseChangeLoopDividedChange S hΦ hΦs a
        (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom (Algebra.ofId R S)) g)
        ⟨x, mem_baseChangeLoopFixedLift.2 <| by
          rw [baseChangeLoopCompletedEnvelopingAut_adjointFormStabilizerMap_tmul, hx]⟩ =
      1 ⊗ₜ levelDividedDifference
        ((loopMaurerCartanAction R H Φ).levelDeformationAut hΦ hΦs a g).toAlgHom
        ⟨x, MaurerCartanAction.mem_equalizer_levelDeformationAut_iff.2 hx⟩ := by
  obtain ⟨q, hq⟩ := AlgHom.exists_mul_eq_sub_of_mem_equalizer _ _
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)
    (MaurerCartanAction.mem_equalizer_levelDeformationAut_iff.2 hx)
  apply (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1
  rw [completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange (q := Eℏ (1 ⊗ₜ q)),
    AlgHom.dividedDifference_eq_of_mul_eq _ _ _ _ hq,
    levelSpecialization_levelDeformationBaseChangeHom_tmul]
  rw [← levelDeformationBaseChangeHom_tmul_loopMaurerCartanAction,
    ← levelDeformationBaseChangeHom_one_tmul_levelParameter S Φ hΦ hΦs a, ← map_mul, ← map_sub,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, hq, TensorProduct.tmul_sub,
    AlgEquiv.toAlgHom_apply]

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] [Module.Finite R S]
  [Module.Projective R S] in
/-- The divided commutator with the image of `x` in the deformation over `S` induces the extension
of the divided commutator with `x`, on the image of `S ⊗[R] A_ℏ`. -/
private theorem exists_mul_eq_commutator_levelDeformationBaseChangeHom
    (x : (Subalgebra.center R Û).comap π) (w : S ⊗[R] A) :
    ∃ q, ℏS * q = Eℏ (1 ⊗ₜ (x : A)) * Eℏ w - Eℏ w * Eℏ (1 ⊗ₜ (x : A)) ∧
      E ((derivationLieAlgebra.baseChange S (levelDividedDerivation Φ hΦ hΦs a x) :
        Module.End S (S ⊗[R] Û)) (Algebra.TensorProduct.map (.id S S) π w)) = πS q := by
  induction w using TensorProduct.inductionOn with
  | add v w hv hw =>
    obtain ⟨p, hp, hp'⟩ := hv
    obtain ⟨q, hq, hq'⟩ := hw
    refine ⟨p + q, ?_, by simp only [map_add, hp', hq']⟩
    rw [mul_add, hp, hq, map_add, mul_add, add_mul]
    abel
  | tmul s y =>
    obtain ⟨q, hq⟩ := AlgHom.exists_mul_eq_commutator_of_map_mem_center π
      (levelParameter Φ hΦ hΦs a)
      (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a) x.property y
    refine ⟨Eℏ (s ⊗ₜ q), ?_, ?_⟩
    · rw [← levelDeformationBaseChangeHom_one_tmul_levelParameter S Φ hΦ hΦs a, ← map_mul,
        ← map_mul, ← map_mul, ← map_sub]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hq, TensorProduct.tmul_sub]
    · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, derivationLieAlgebra.baseChange_tmul,
        AlgHom.centerDividedDerivation_apply_of_commutator_eq _ _ _ _ _ _ x hq,
        levelSpecialization_levelDeformationBaseChangeHom_tmul]

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- The divided commutator with the image of `x` in the deformation over `S` induces the extension
of the divided commutator with `x`. -/
private theorem exists_mul_eq_commutator_baseChange (x : (Subalgebra.center R Û).comap π)
    (y : LevelDeformation ΦS hΦS hΦsS aS) :
    ∃ q, ℏS * q = Eℏ (1 ⊗ₜ (x : A)) * y - y * Eℏ (1 ⊗ₜ (x : A)) ∧
      (derivationLieAlgebra.baseChange S (levelDividedDerivation Φ hΦ hΦs a x) :
        Module.End S (S ⊗[R] Û)) ((completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm (πS y)) =
          (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm (πS q) := by
  -- Modulo `ℏ`, the element `y` is the image of some `w` in `S ⊗[R] A_ℏ`.
  obtain ⟨w₀, hw₀⟩ := completedEnvelopingBaseChangeHom_surjective S Φ hΦ hΦs a (πS y)
  obtain ⟨w, rfl⟩ := Algebra.TensorProduct.map_surjective (AlgHom.id S S) π Function.surjective_id
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).surjective w₀
  obtain ⟨q, hq, hq'⟩ := exists_mul_eq_commutator_levelDeformationBaseChangeHom x w
  obtain ⟨y', hy'⟩ := exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero ΦS hΦS hΦsS aS
    (y - Eℏ w) (by rw [map_sub, levelSpecialization_levelDeformationBaseChangeHom, hw₀, sub_self])
  have hcomm : πS (Eℏ (1 ⊗ₜ (x : A)) * y') = πS (y' * Eℏ (1 ⊗ₜ (x : A))) := by
    obtain ⟨v, hv⟩ := completedEnvelopingBaseChangeHom_surjective S Φ hΦ hΦs a (πS y')
    rw [map_mul, map_mul, levelSpecialization_levelDeformationBaseChangeHom_tmul, ← hv, ← map_mul,
      ← map_mul]
    exact congrArg E (Subalgebra.mem_center_iff.1
      (Algebra.TensorProduct.tmul_mem_center (one_mem _) x.property) v).symm
  have hℏ := Subalgebra.mem_center_iff.1 (levelParameter_mem_center ΦS hΦS hΦsS aS)
    (Eℏ (1 ⊗ₜ (x : A)))
  refine ⟨q + (Eℏ (1 ⊗ₜ (x : A)) * y' - y' * Eℏ (1 ⊗ₜ (x : A))), ?_, ?_⟩
  · rw [mul_add, hq, mul_sub, ← mul_assoc, ← hℏ, mul_assoc, ← mul_assoc ℏS, hy']
    noncomm_ring
  · rw [map_add πS, map_sub πS, hcomm, sub_self, add_zero, ← hq', ← hw₀,
      ← completedEnvelopingBaseChangeEquiv_apply, ← completedEnvelopingBaseChangeEquiv_apply,
      AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

/-- **The divided change of a lift of a central element corrects the divided commutator.** Let a
monoid `M` act through loops with coefficients in `S` which fix `1 ⊗ z`, for a central element `z`
of `Û`, and let `x` in `A_ℏ` be a lift of `z`, with the derivation `δ = [x, -] / ℏ mod ℏ` of `Û`.
Then the divided changes `b g = (g x - x) / ℏ mod ℏ` satisfy
`g ∘ (S ⊗ δ) ∘ g⁻¹ = S ⊗ δ + ad (b g)` and `b (g g') = b g + g · b g'`. -/
theorem isInnerCorrection_baseChange_levelDividedDerivation {M : Type*} [Monoid M]
    (f : M →* Derivation.adjointFormStabilizer S⸨X⸩ Φ)
    (x : (Subalgebra.center R Û).comap π)
    (hx : ∀ g, (x : A) ∈ baseChangeLoopFixedLift S hΦ hΦs a (f g)) :
    derivationLieAlgebra.IsInnerCorrection
      ((baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a).comp f)
      (derivationLieAlgebra.baseChange S (levelDividedDerivation Φ hΦ hΦs a x))
      fun g ↦ baseChangeLoopDividedChange S hΦ hΦs a (f g) ⟨x, hx g⟩ := by
  -- The specialization of the deformation over `S`, with values in `S ⊗[R] Û`.
  let e := (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm
  let p : LevelDeformation ΦS hΦS hΦsS aS →ₐ[S] S ⊗[R] Û := e.toAlgHom.comp πS
  have hp (y) : p y = e (πS y) := AlgHom.comp_apply _ _ y
  have hker (y) (hy : p y = 0) : ∃ q, ℏS * q = y :=
    exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero ΦS hΦS hΦsS aS y
      (by rwa [hp, map_eq_zero_iff e e.injective] at hy)
  have hsurj : Function.Surjective p := fun z ↦ by
    obtain ⟨y, hy⟩ :=
      (isOpenQuotientMap_levelSpecialization ΦS hΦS hΦsS aS).surjective (e.symm z)
    exact ⟨y, by rw [hp, hy, AlgEquiv.apply_symm_apply]⟩
  have hequiv (g : M) (y) : p (ρS (f g) y) =
      baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (f g) (p y) := by
    rw [hp, hp, MaurerCartanAction.levelSpecialization_levelDeformationAut, AlgEquiv.symm_apply_eq,
      completedEnvelopingBaseChangeEquiv_apply,
      completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut,
      ← completedEnvelopingBaseChangeEquiv_apply, AlgEquiv.apply_symm_apply]
  have hmem (g : M) : Eℏ (1 ⊗ₜ (x : A)) ∈ AlgHom.equalizer (p.comp (ρS (f g)).toAlgHom) p := by
    have := levelDeformationBaseChangeHom_mem_equalizer ⟨(x : A), hx g⟩
    rw [AlgHom.mem_equalizer, AlgHom.comp_apply] at this ⊢
    rw [hp, hp, this]
  have key := derivationLieAlgebra.isInnerCorrection_dividedDifference hsurj
    (levelParameter_mem_center ΦS hΦS hΦsS aS) (isLeftRegular_levelParameter ΦS hΦS hΦsS aS) hker
    (ρ := (ρS).comp f) (ρ' := (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a).comp f)
    (fun g ↦ MaurerCartanAction.levelDeformationAut_levelParameter _ _ _ _ (f g)) hequiv hmem
    (exists_mul_eq_commutator_baseChange x)
  convert key using 1
  · exact MonoidHom.ext fun g ↦ RingEquiv.ext fun z ↦
      baseChangeLoopCompletedEnvelopingRingAut_apply (f g) z
  refine funext fun g ↦ ?_
  obtain ⟨q, hq⟩ := exists_levelParameter_mul_eq_levelDeformationAut_sub ⟨(x : A), hx g⟩
  rw [AlgHom.dividedDifference_eq_of_mul_eq _ _ _ _ hq, hp, AlgEquiv.eq_symm_apply,
    completedEnvelopingBaseChangeEquiv_apply,
    completedEnvelopingBaseChangeHom_baseChangeLoopDividedChange hq]

end Free

end TauCeti.CurrentAlgebra
