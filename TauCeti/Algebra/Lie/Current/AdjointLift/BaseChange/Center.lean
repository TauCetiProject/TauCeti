/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Unipotent
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Completion
import TauCeti.Algebra.Central.TensorProduct
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Current.MaurerCartan.Unipotent
import TauCeti.LinearAlgebra.End.Exp

/-!
# Unipotent loops with coefficients in an algebra fix the centre

Let `G` be an affine group over a commutative ring `R` with finite projective cotangent space and
Lie algebra `𝔤`, let `Φ` be an invariant symmetric form on `𝔤`, and let `S` be a commutative
`R`-algebra containing `ℚ`. The loops `g ∈ G(S⸨t⸩)` with coefficients in `S` which preserve `Φ` act
on the completed enveloping algebra `Û_S` over `S`
(`TauCeti.CurrentAlgebra.baseChangeLoopMaurerCartanAction`). When `S` is a finite projective
`R`-module they act on `S ⊗[R] Û`, for the completed enveloping algebra `Û` over `R`
(`TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut`).

Suppose that `𝔤` is perfect. This file shows that the loops in the subgroup of `G(S⸨t⸩)` generated
by those which act on `S⸨t⸩ ⊗[R] 𝔤` by an exponential `exp (ad x)`
(`Derivation.adjointExpSubgroup`) fix the centres of `Û_S` and of `S ⊗[R] Û` pointwise. In
particular they fix `s ⊗ z` for `s ∈ S` and `z` in the centre of `Û`, although a loop over `S` need
not preserve `Û` inside `S ⊗[R] Û`.

## Main results

* `TauCeti.CurrentAlgebra.completedEnvelopingAut_baseChangeLoop_apply_eq_self_of_mem_center`:
  products of unipotent loops over `S` fix the centre of `Û_S`.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut_apply_eq_self_of_mem_center`:
  products of unipotent loops over `S` fix the centre of `S ⊗[R] Û`.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut_tmul_of_mem_center`: they fix
  `s ⊗ z` for `z` in the centre of `Û`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra, and §10.1, for its
  action on the categories of modules with a fixed central character.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253, Birkhäuser,
  2006, for the categories of modules over a varying commutative base.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open LieAlgebra
open TauCeti.LieAlgebra.ExtendScalars (cancelBaseChange)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {S : Type*} [CommRing S] [Algebra R S]
  [Module ℚ (S⸨X⸩ ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H))]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "κ" => cancelBaseChange R S S⸨X⸩ 𝔤

/-- A loop over `S` acting on `S⸨t⸩ ⊗[R] 𝔤` by the exponential of `ad x` acts on the currents
`S⸨t⸩ ⊗[S] (S ⊗[R] 𝔤)` over `S` by the exponential of `ad` of the current corresponding to `x`. -/
theorem baseChangeLoopAdjoint_eq_exp_ad [Module ℚ (currentAlgebra S (S ⊗[R] 𝔤))]
    {g : WithConv (H →ₐ[R] S⸨X⸩)} {x : S⸨X⸩ ⊗[R] 𝔤}
    (hg : ∀ u, Derivation.adjointLieAut R H S⸨X⸩ g u =
      IsNilpotent.exp (ad S⸨X⸩ (S⸨X⸩ ⊗[R] 𝔤) x) u) (u : currentAlgebra S (S ⊗[R] 𝔤)) :
    baseChangeLoopAdjoint R H S g u =
      IsNilpotent.exp (ad S (currentAlgebra S (S ⊗[R] 𝔤)) ((κ).symm x)) u := by
  have hx := Derivation.isNilpotent_ad_of_adjointLieAut_eq_exp_ad hg
  have hx' : IsNilpotent (ad S⸨X⸩ (currentAlgebra S (S ⊗[R] 𝔤)) ((κ).symm x)) := by
    rwa [LieEquiv.isNilpotent_ad_apply_iff]
  apply (κ).injective
  rw [LieEquiv.coe_toLieHom, cancelBaseChange_baseChangeLoopAdjoint, hg,
    ← restrictScalars_ad (R := S) (S := S⸨X⸩), ← Module.End.restrictScalars_exp,
    LinearMap.restrictScalars_apply]
  exact (Module.End.map_exp _ hx' hx (κ).toLinearEquiv (fun v ↦ by
    rw [ad_apply, ad_apply, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie,
      LieEquiv.apply_symm_apply]) u).symm

variable [Algebra ℚ S] {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm) (a : R)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ÛS" => CompletedEnveloping (LinearMap.BilinForm.baseChange S Φ)
  (LinearMap.BilinForm.lieInvariant.baseChange S hΦ)
  (LinearMap.BilinForm.isSymm_baseChange S hΦs) (algebraMap R S a)

/-- **Products of unipotent loops over `S` fix the centre of the completed enveloping algebra over
`S`.** Suppose that the Lie algebra of the group is perfect. Then every loop in the subgroup
generated by the loops which act on `S⸨t⸩ ⊗[R] 𝔤` by the exponential of some `ad x` fixes the centre
of `Û_S` pointwise. -/
theorem completedEnvelopingAut_baseChangeLoop_apply_eq_self_of_mem_center
    (hperfect : derivedSeries R 𝔤 1 = ⊤) {g : Derivation.adjointFormStabilizer S⸨X⸩ Φ}
    (hg : (g : WithConv (H →ₐ[R] S⸨X⸩)) ∈ Derivation.adjointExpSubgroup R H S⸨X⸩) {z : ÛS}
    (hz : z ∈ Subalgebra.center S ÛS) :
    (baseChangeLoopMaurerCartanAction S Φ).completedEnvelopingAut _ _ _ g z = z := by
  let _ : Module ℚ (currentAlgebra S (S ⊗[R] 𝔤)) := Module.compHom _ (algebraMap ℚ S)
  rw [← Subgroup.mem_subgroupOf,
    Derivation.adjointExpSubgroup_subgroupOf_adjointFormStabilizer hΦ] at hg
  refine MaurerCartanAction.completedEnvelopingAut_apply_eq_self_of_mem_closure _ _ _ _
    (by rw [derivedSeries_baseChange, hperfect, LieSubmodule.baseChange_top])
    (Subgroup.closure_mono ?_ hg) hz
  rintro g ⟨x, hg⟩
  refine ⟨(κ).symm x, fun u ↦ ?_⟩
  rw [baseChangeLoopMaurerCartanAction_toMonoidHom_apply, baseChangeLoopAdjoint_eq_exp_ad hg]

variable [Module.Finite R S] [Module.Projective R S]

/-- **Products of unipotent loops over `S` fix the centre of `S ⊗[R] Û` pointwise**, when the Lie
algebra of the group is perfect. -/
theorem baseChangeLoopCompletedEnvelopingAut_apply_eq_self_of_mem_center
    (hperfect : derivedSeries R 𝔤 1 = ⊤) {g : Derivation.adjointFormStabilizer S⸨X⸩ Φ}
    (hg : (g : WithConv (H →ₐ[R] S⸨X⸩)) ∈ Derivation.adjointExpSubgroup R H S⸨X⸩)
    {z : S ⊗[R] Û} (hz : z ∈ Subalgebra.center S (S ⊗[R] Û)) :
    baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g z = z := by
  let E := completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a
  apply E.injective
  rw [completedEnvelopingBaseChangeEquiv_apply,
    completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut,
    ← completedEnvelopingBaseChangeEquiv_apply]
  exact completedEnvelopingAut_baseChangeLoop_apply_eq_self_of_mem_center hΦ hΦs a hperfect hg
    (Subalgebra.centerCongr E ⟨z, hz⟩).property

/-- **Products of unipotent loops over `S` fix `S ⊗ Z` pointwise**, for the centre `Z` of `Û`, when
the Lie algebra of the group is perfect. -/
theorem baseChangeLoopCompletedEnvelopingAut_tmul_of_mem_center
    (hperfect : derivedSeries R 𝔤 1 = ⊤) {g : Derivation.adjointFormStabilizer S⸨X⸩ Φ}
    (hg : (g : WithConv (H →ₐ[R] S⸨X⸩)) ∈ Derivation.adjointExpSubgroup R H S⸨X⸩)
    (s : S) {z : Û} (hz : z ∈ Subalgebra.center R Û) :
    baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g (s ⊗ₜ z) = s ⊗ₜ z :=
  baseChangeLoopCompletedEnvelopingAut_apply_eq_self_of_mem_center hΦ hΦs a hperfect hg
    (Subalgebra.mem_center_iff.2 <| Subalgebra.mem_center_iff.1 <|
      Algebra.TensorProduct.tmul_mem_center (Subalgebra.mem_center_iff.2 (mul_comm · s)) hz)

end TauCeti.CurrentAlgebra
