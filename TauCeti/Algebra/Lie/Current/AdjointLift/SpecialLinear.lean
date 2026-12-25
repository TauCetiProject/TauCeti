/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
public import TauCeti.Algebra.Lie.Current.AdjointLift.Center
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Twist
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Lie.Current.AdjointLift.Unipotent
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic

/-!
# Loops of `SLₙ` fix the centre of the completed enveloping algebra

Let `K` be a field of characteristic zero, `𝔤` the Lie algebra of `SLₙ` over `K`, and `Φ` any
invariant symmetric form on `𝔤`. This file shows that every loop `g ∈ SLₙ(K⸨t⸩)` preserves `Φ` and
fixes the centre of the completed enveloping algebra `Û` of the residue central extension pointwise,
at every central value `a`.

The adjoint action of `g` on currents, read as trace-zero matrices over `K⸨t⸩`, is conjugation by
the matrix of `g` (`TauCeti.CurrentAlgebra.tangentMatrix_loopAdjoint`). For a transvection
`1 + f Eᵢⱼ = exp (f Eᵢⱼ)` it is the exponential of `ad (f Eᵢⱼ)`. Transvections generate
`SLₙ(K⸨t⸩)`, and `𝔤` is perfect, so the results on products of unipotent loops in
`TauCeti.Algebra.Lie.Current.AdjointLift.Center` apply to all loops.

Consequently a loop preserves every character `χ` of the centre of `Û`, and `SLₙ(K⸨t⸩)` acts
coherently on the discrete `Û`-modules, and on the smooth `U`-modules, with central character `χ`;
the equivalence between the two categories is equivariant. At the critical level these are the
categories attached to opers on the punctured disc. The identification of the characters with opers
is not used here, and the results hold at every level.

## Main definitions

* `TauCeti.CurrentAlgebra.specialLinearLoopEquiv`: the matrices in `SLₙ(K⸨t⸩)` as loops preserving
  `Φ`.
* `TauCeti.CurrentAlgebra.specialLinearLoopCompletedEnvelopingAut`: the action of `SLₙ(K⸨t⸩)` on
  `Û`.
* `TauCeti.CurrentAlgebra.specialLinearLoopDiscreteCentralCharacterMonoidalLeftAction` and
  `TauCeti.CurrentAlgebra.specialLinearLoopSmoothCentralCharacterMonoidalLeftAction`: the coherent
  actions of `SLₙ(K⸨t⸩)` on the discrete `Û`-modules and on the smooth `U`-modules with a given
  central character.

## Main results

* `TauCeti.CurrentAlgebra.adjointFormStabilizer_specialLinear_eq_top`: every loop of `SLₙ` preserves
  every invariant form.
* `TauCeti.CurrentAlgebra.completedEnvelopingAut_specialLinear_eq_self_of_mem_center`:
  every loop of `SLₙ` fixes the centre of `Û` pointwise.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra, and §10.1, for its
  action on the categories of modules with a fixed central character.
-/

public section

noncomputable section

open scoped LaurentSeries
open CategoryTheory LieAlgebra Matrix MonoidalCategory WithConv
open TauCeti.SpecialLinear TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

/-! ### The adjoint action of loops of `SLₙ` -/

section Ring

variable {R : Type*} [CommRing R] (n : ℕ)

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n))
local notation "C" => currentAlgebra R 𝔤
local notation "e" =>
  Derivation.tangentScalarExtensionEquiv (R := R) (A := coordinateHopfAlgebra R n) (B := R⸨X⸩)

/-- **The adjoint action of a loop of `SLₙ` is matrix conjugation**, for currents read as trace-zero
matrices of Laurent series. -/
theorem tangentMatrix_loopAdjoint (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R⸨X⸩)) (u : C) :
    (tangentMatrix n (e (loopAdjoint R _ g u)) : Matrix (Fin n) (Fin n) R⸨X⸩) =
      (pointsMulEquiv (R := R) (A := R⸨X⸩) n g : Matrix (Fin n) (Fin n) R⸨X⸩) *
        (tangentMatrix n (e u) : Matrix (Fin n) (Fin n) R⸨X⸩) *
        ((pointsMulEquiv (R := R) (A := R⸨X⸩) n g)⁻¹ : SpecialLinearGroup (Fin n) R⸨X⸩) := by
  rw [tangentScalarExtensionEquiv_loopAdjoint, tangentMatrix_adDerivation_coe,
    counitPointsMulEquiv_eq_pointsMulEquiv, MulEquiv.apply_symm_apply]

/-- A transvection `1 + f Eᵢⱼ` with Laurent series coefficient acts on currents by the exponential
of the adjoint action of an ad-nilpotent current, namely the one with matrix `f Eᵢⱼ`. -/
theorem exists_loopAdjoint_transvection_eq_exp_ad [Algebra ℚ R] [Module ℚ (currentAlgebra R 𝔤)]
    {i j : Fin n} (hij : i ≠ j) (f : R⸨X⸩) :
    ∃ x : C, (tangentMatrix n (e x) : Matrix (Fin n) (Fin n) R⸨X⸩) = single i j f ∧
      IsNilpotent (ad R⸨X⸩ C x) ∧
      ∀ u, loopAdjoint R _ ((pointsMulEquiv (R := R) (A := R⸨X⸩) n).symm
          (SpecialLinearGroup.transvection hij f)) u = IsNilpotent.exp (ad R⸨X⸩ C x) u := by
  let _ : Module ℚ (Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) R⸨X⸩)) :=
    Module.compHom _ (algebraMap ℚ R⸨X⸩)
  obtain ⟨x, hx⟩ : ∃ x : C, tangentMatrix n (e x) = SpecialLinear.single i j hij f :=
    ⟨(e).symm ((tangentLieEquivSl (R := R) (B := R⸨X⸩) n).symm (SpecialLinear.single i j hij f)), by
      rw [LinearEquiv.apply_symm_apply, ← tangentLieEquivSl_apply, LieEquiv.apply_symm_apply]⟩
  have hxm : (tangentMatrix n (e x) : Matrix (Fin n) (Fin n) R⸨X⸩) = single i j f := by
    rw [hx, SpecialLinear.val_single]
  suffices h : _ from ⟨x, hxm, isNilpotent_ad_of_loopAdjoint_eq_exp_ad h, h⟩
  refine loopAdjoint_eq_exp_ad (adDerivation_eq_exp_ad n _ ?_)
  rw [hxm, counitPointsMulEquiv_eq_pointsMulEquiv, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, nilpotentExp_single_of_ne hij, SpecialLinearGroup.transvection_coe]

end Ring

/-! ### Loops of `SLₙ` over a field of characteristic zero -/

section Field

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n))
local notation "C" => currentAlgebra K 𝔤

variable (K n) in
/-- The loops of `SLₙ` over a field are generated by those which act on currents by the exponential
of the adjoint action of a current. -/
theorem closure_loopAdjoint_eq_exp_ad_specialLinear_eq_top [Module ℚ (currentAlgebra K 𝔤)] :
    Subgroup.closure {g : WithConv (coordinateHopfAlgebra K n →ₐ[K] K⸨X⸩) |
      ∃ x : C, ∀ u, loopAdjoint K _ g u = IsNilpotent.exp (ad K⸨X⸩ C x) u} = ⊤ := by
  let φ := (pointsMulEquiv (R := K) (A := K⸨X⸩) n).symm
  rw [← top_le_iff, ← Subgroup.map_top_of_surjective φ.toMonoidHom φ.surjective,
    ← SpecialLinearGroup.elementary_eq_top_of_field, Subgroup.map_le_iff_le_comap,
    SpecialLinearGroup.elementary_le_iff]
  intro i j hij f
  obtain ⟨x, -, -, hx⟩ := exists_loopAdjoint_transvection_eq_exp_ad (R := K) n hij f
  exact Subgroup.subset_closure ⟨x, hx⟩

variable {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n))))
  (hΦs : Φ.IsSymm) (a : K)

include hΦ in
/-- **Every loop of `SLₙ` preserves every invariant form** on the Lie algebra. -/
theorem adjointFormStabilizer_specialLinear_eq_top :
    Derivation.adjointFormStabilizer K⸨X⸩ Φ = ⊤ := by
  let _ : Module ℚ C := Module.compHom _ (algebraMap ℚ K)
  rw [← top_le_iff, ← closure_loopAdjoint_eq_exp_ad_specialLinear_eq_top K n, Subgroup.closure_le]
  rintro g ⟨x, hg⟩
  exact mem_adjointFormStabilizer_of_loopAdjoint_eq_exp_ad hΦ hg

/-- **Every loop of `SLₙ` fixes the centre of the completed enveloping algebra pointwise**, for
every invariant symmetric form `Φ` and every central value `a`. -/
theorem completedEnvelopingAut_specialLinear_eq_self_of_mem_center
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ)
    {z : CompletedEnveloping Φ hΦ hΦs a}
    (hz : z ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
    (loopMaurerCartanAction K (coordinateHopfAlgebra K n) Φ).completedEnvelopingAut
      hΦ hΦs a g z = z := by
  let _ : Module ℚ C := Module.compHom _ (algebraMap ℚ K)
  refine completedEnvelopingAut_loopMaurerCartanAction_eq_self_of_mem_closure hΦ hΦs a
    (derivedSeries_one_eq_top_of_isKilling K 𝔤) ?_ hz
  rw [closure_loopAdjoint_eq_exp_ad_specialLinear_eq_top]
  exact Subgroup.mem_top _

/-! ### The action of `SLₙ(K⸨t⸩)` -/

/-- **The matrices in `SLₙ(K⸨t⸩)` as loops preserving `Φ`.** -/
def specialLinearLoopEquiv :
    SpecialLinearGroup (Fin n) K⸨X⸩ ≃* Derivation.adjointFormStabilizer K⸨X⸩ Φ :=
  (pointsMulEquiv (R := K) (A := K⸨X⸩) n).symm.trans <| Subgroup.topEquiv.symm.trans <|
    MulEquiv.subgroupCongr (adjointFormStabilizer_specialLinear_eq_top hΦ).symm

/-- The loop of a matrix is the corresponding point of `SLₙ`. -/
@[simp]
theorem coe_specialLinearLoopEquiv (g : SpecialLinearGroup (Fin n) K⸨X⸩) :
    (specialLinearLoopEquiv hΦ g : WithConv (coordinateHopfAlgebra K n →ₐ[K] K⸨X⸩)) =
      (pointsMulEquiv (R := K) (A := K⸨X⸩) n).symm g :=
  (rfl)

/-- The matrix of a loop preserving `Φ` is the matrix of the underlying point of `SLₙ`. -/
@[simp]
theorem specialLinearLoopEquiv_symm_apply
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) :
    (specialLinearLoopEquiv hΦ).symm g = pointsMulEquiv (R := K) (A := K⸨X⸩) n g :=
  (rfl)

local notation "UK" =>
  CentralQuotient K (centralElement (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs)) a

/-- The action of `SLₙ(K⸨t⸩)` on the enveloping algebra `U(ĝ) / (ι K - a)`, through
`TauCeti.CurrentAlgebra.loopMaurerCartanAction`. -/
def specialLinearLoopEnvelopingAut :
    SpecialLinearGroup (Fin n) K⸨X⸩ →* (UK ≃ₐ[K] UK) :=
  ((loopMaurerCartanAction K (coordinateHopfAlgebra K n) Φ).envelopingAut hΦ hΦs a).comp
    (specialLinearLoopEquiv hΦ).toMonoidHom

/-- A matrix acts on the enveloping algebra as the corresponding loop. -/
@[simp]
theorem specialLinearLoopEnvelopingAut_apply (g : SpecialLinearGroup (Fin n) K⸨X⸩) :
    specialLinearLoopEnvelopingAut hΦ hΦs a g =
      (loopMaurerCartanAction K (coordinateHopfAlgebra K n) Φ).envelopingAut hΦ hΦs a
        (specialLinearLoopEquiv hΦ g) :=
  (rfl)

/-- **The action of `SLₙ(K⸨t⸩)` on the completed enveloping algebra**, through
`TauCeti.CurrentAlgebra.loopMaurerCartanAction`. The action of each matrix is a homeomorphism
(`TauCeti.CurrentAlgebra.MaurerCartanAction.continuous_completedEnvelopingAut`,
`TauCeti.CurrentAlgebra.MaurerCartanAction.continuous_completedEnvelopingAut_symm`) and
fixes the centre pointwise
(`TauCeti.CurrentAlgebra.specialLinearLoopCompletedEnvelopingAut_apply_eq_self_of_mem_center`). -/
def specialLinearLoopCompletedEnvelopingAut : SpecialLinearGroup (Fin n) K⸨X⸩ →*
    (CompletedEnveloping Φ hΦ hΦs a ≃ₐ[K] CompletedEnveloping Φ hΦ hΦs a) :=
  ((loopMaurerCartanAction K (coordinateHopfAlgebra K n) Φ).completedEnvelopingAut hΦ hΦs a).comp
    (specialLinearLoopEquiv hΦ).toMonoidHom

/-- A matrix acts on the completed enveloping algebra as the corresponding loop. -/
@[simp]
theorem specialLinearLoopCompletedEnvelopingAut_apply (g : SpecialLinearGroup (Fin n) K⸨X⸩) :
    specialLinearLoopCompletedEnvelopingAut hΦ hΦs a g =
      (loopMaurerCartanAction K (coordinateHopfAlgebra K n) Φ).completedEnvelopingAut hΦ hΦs a
        (specialLinearLoopEquiv hΦ g) :=
  (rfl)

/-- **`SLₙ(K⸨t⸩)` fixes the centre of the completed enveloping algebra pointwise.** -/
theorem specialLinearLoopCompletedEnvelopingAut_apply_eq_self_of_mem_center
    (g : SpecialLinearGroup (Fin n) K⸨X⸩) {z : CompletedEnveloping Φ hΦ hΦs a}
    (hz : z ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
    specialLinearLoopCompletedEnvelopingAut hΦ hΦs a g z = z := by
  rw [specialLinearLoopCompletedEnvelopingAut_apply,
    completedEnvelopingAut_specialLinear_eq_self_of_mem_center hΦ hΦs a _ hz]

/-! ### The action on modules with a fixed central character -/

universe v

variable {hΦ hΦs a} (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K)

/-- Every loop of `SLₙ` preserves every character of the centre of the completed enveloping
algebra. -/
theorem comp_centerCongr_specialLinearLoopCompletedEnvelopingAut_symm
    (g : SpecialLinearGroup (Fin n) K⸨X⸩) :
    χ.comp (Subalgebra.centerCongr
      (specialLinearLoopCompletedEnvelopingAut hΦ hΦs a g).symm).toAlgHom = χ :=
  Subalgebra.comp_centerCongr_symm_of_forall_apply_eq
    (fun z ↦ specialLinearLoopCompletedEnvelopingAut_apply_eq_self_of_mem_center hΦ hΦs a g
      z.property) χ

/-- **The loop group action on discrete modules with a fixed central character.** The group
`SLₙ(K⸨t⸩)` acts coherently on the discrete modules over the completed enveloping algebra on which
the centre acts through `χ`, by twisting. -/
abbrev specialLinearLoopDiscreteCentralCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete (SpecialLinearGroup (Fin n) K⸨X⸩))
      (discreteCentralCharacterModules.{v} χ).FullSubcategory :=
  (specialLinearLoopCompletedEnvelopingAut hΦ hΦs a).discreteCentralCharacterMonoidalLeftAction χ
    (fun _ ↦ by
      rw [specialLinearLoopCompletedEnvelopingAut_apply]
      exact MaurerCartanAction.continuous_completedEnvelopingAut_symm ..)
    (comp_centerCongr_specialLinearLoopCompletedEnvelopingAut_symm χ)

/-- **The loop group action on smooth modules with a fixed central character.** The group
`SLₙ(K⸨t⸩)` acts coherently on the smooth modules over `U(ĝ) / (ι K - a)` on which the centre of the
completed enveloping algebra acts through `χ`, by twisting. -/
abbrev specialLinearLoopSmoothCentralCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete (SpecialLinearGroup (Fin n) K⸨X⸩))
      (smoothCentralCharacterModules.{v} χ).FullSubcategory :=
  smoothCentralCharacterMonoidalLeftAction χ (specialLinearLoopEnvelopingAut hΦ hΦs a)
    (specialLinearLoopCompletedEnvelopingAut hΦ hΦs a)
    (fun _ _ ↦ by
      rw [specialLinearLoopCompletedEnvelopingAut_apply, specialLinearLoopEnvelopingAut_apply,
        MaurerCartanAction.completedEnvelopingAut_toCompletedEnveloping])
    (fun _ ↦ by
      rw [specialLinearLoopCompletedEnvelopingAut_apply]
      exact MaurerCartanAction.continuous_completedEnvelopingAut_symm ..)
    (comp_centerCongr_specialLinearLoopCompletedEnvelopingAut_symm χ)

/-- Extension to the completion, from smooth to discrete modules with central character `χ`, is
equivariant for the actions of `SLₙ(K⸨t⸩)`. -/
abbrev leftLinearSpecialLinearLoopSmoothCentralCharacterModulesEquivalenceFunctor :
    letI := specialLinearLoopSmoothCentralCharacterMonoidalLeftAction.{v} χ
    letI := specialLinearLoopDiscreteCentralCharacterMonoidalLeftAction.{v} χ
    (smoothCentralCharacterModulesEquivalence.{v} χ).functor.LeftLinear
      (Discrete (SpecialLinearGroup (Fin n) K⸨X⸩)) :=
  leftLinearSmoothCentralCharacterModulesEquivalenceFunctor χ _ _ _ _ _

/-- Restriction to the enveloping algebra, from discrete to smooth modules with central character
`χ`, is equivariant for the actions of `SLₙ(K⸨t⸩)`. -/
abbrev leftLinearSpecialLinearLoopSmoothCentralCharacterModulesEquivalenceInverse :
    letI := specialLinearLoopSmoothCentralCharacterMonoidalLeftAction.{v} χ
    letI := specialLinearLoopDiscreteCentralCharacterMonoidalLeftAction.{v} χ
    (smoothCentralCharacterModulesEquivalence.{v} χ).inverse.LeftLinear
      (Discrete (SpecialLinearGroup (Fin n) K⸨X⸩)) :=
  leftLinearSmoothCentralCharacterModulesEquivalenceInverse χ _ _ _ _ _

end Field

end TauCeti.CurrentAlgebra
