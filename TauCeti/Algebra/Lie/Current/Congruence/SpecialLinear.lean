/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.SlTwo
public import TauCeti.Algebra.Lie.Current.Congruence.Invariance

/-!
# Congruence invariance for the loop group of `SLₙ`

Let `R` be a commutative `ℚ`-algebra, let `Φ` be an invariant symmetric form on the Lie algebra
`sl n R` of trace-zero matrices, and let `Û` be the completed enveloping algebra of the residue
central extension of the currents in `sl n R` at a central value `a`. The group `SLₙ(R⸨t⸩)` acts on
`Û`, and hence on its modules by twisting. Let `K_N` be the congruence subgroup of the matrices in
`SLₙ(R⟦t⟧)` congruent to `1` modulo `t ^ N` (`TauCeti.SpecialLinearGroup.congruenceLoopSubgroup`).
This file proves that for every finitely generated discrete `Û`-module `M` there is an `N ≥ 1` such
that the twist of `M` by every matrix in `K_N` is isomorphic to `M`. The bound `N` depends on `M`.

The general theorem for affine groups
(`TauCeti.CurrentAlgebra.congruenceInvariant_congr_of_discreteModules_of_finite`) concerns the
points of the coordinate Hopf algebra of `SLₙ`. Here it is read in terms of matrices, through the
identification of the congruence subgroups
(`TauCeti.CurrentAlgebra.specialLinearLoopEquiv_mem_loopCongruenceSubgroup_iff`).

Over a field `K` of characteristic zero `SLₙ(K⸨t⸩)` preserves every central character `χ`, so the
finitely generated discrete modules with central character `χ` form an objectwise congruence
invariant category. In particular this holds for the finitely generated modules in the critical
fibre of `sl₂` at every Laurent series `q`. There the action is the one of the pseudofunctor
`TauCeti.CurrentAlgebra.slTwoCriticalPseudofunctor`, with its unit and associator.

## Main results

The results are in the namespace `TauCeti.CurrentAlgebra`.

* `congruenceInvariant_matrixLoop_of_discreteModules_of_finite`: finitely generated discrete
  `Û`-modules are congruence invariant.
* `isObjectwiseCongruenceInvariant_isFG_matrixLoop_of_le_discreteModules`: for every property of
  discrete `Û`-modules stable under twisting, the category of its finitely generated modules is
  objectwise congruence invariant.
* `isObjectwiseCongruenceInvariant_isFG_matrixLoop_discreteCentralCharacterModules`: the category of
  finitely generated discrete modules with a fixed central character is objectwise congruence
  invariant.
* `isObjectwiseCongruenceInvariant_isFG_slTwoCriticalModules`: the case of the critical fibres of
  `sl₂`, for the action `slTwoCriticalMonoidalLeftAction` by twisting.
* `congruenceInvariant_slTwoCriticalPseudofunctor_of_finite`: finitely generated modules in a
  critical fibre of `sl₂` are congruence invariant for the action read off the pseudofunctor
  `slTwoCriticalPseudofunctor`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.4, Lemma 1.3.1, for congruence invariance, §1.3.6 for the action of the loop group, and
  §10.1 for the categories of modules with a fixed central character.
-/

public section

noncomputable section

universe v

open scoped LaurentSeries
open CategoryTheory LieAlgebra Matrix MonoidalCategory
open LieAlgebra.SpecialLinear (sl)
open TauCeti.SpecialLinear TauCeti.SpecialLinearGroup

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section Matrix

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {Φ : LinearMap.BilinForm R (sl (Fin n) R)}
  {hΦ : Φ.lieInvariant (sl (Fin n) R)} {hΦs : Φ.IsSymm} {a : R}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
/-- The matrices in `SLₙ(R⸨t⸩)`, acting on `Û` by ring automorphisms. -/
local notation "βM" =>
  MonoidHom.comp (MulSemiringAction.toRingEquiv (Û ≃ₐ[R] Û) Û)
    (MaurerCartanAction.completedEnvelopingAut (matrixLoopMaurerCartanAction hΦ) hΦ hΦs a)

/-- **Finitely generated discrete modules are invariant under congruence subgroups of `SLₙ`.** For a
finitely generated discrete `Û`-module `M` there is an `N ≥ 1` such that the twist of `M` by every
matrix in `SLₙ(R⟦t⟧)` congruent to `1` modulo `t ^ N` is isomorphic to `M`. -/
theorem congruenceInvariant_matrixLoop_of_discreteModules_of_finite {M : ModuleCat.{v} Û}
    (hM : discreteModules Û M) [Module.Finite Û M] :
    letI := (βM).restrictScalarsMonoidalLeftAction.{v}
    congruenceInvariant (congruenceLoopSubgroup R (Fin n)) M := by
  rw [matrixLoopMaurerCartanAction_def, MaurerCartanAction.completedEnvelopingAut_comp]
  let α := ((loopMaurerCartanAction R (coordinateHopfAlgebra R n) _).congr
    (cotangentDualLieEquivSl (R := R) n) (Ψ := Φ) rfl).completedEnvelopingAut hΦ hΦs a
  let := (MonoidHom.comp (MulSemiringAction.toRingEquiv (Û ≃ₐ[R] Û) Û)
    α).restrictScalarsMonoidalLeftAction.{v}
  let := (MonoidHom.comp (MulSemiringAction.toRingEquiv (Û ≃ₐ[R] Û) Û)
    (α.comp (specialLinearLoopEquiv R
      (lieInvariant_compl₁₂_cotangentDualLieEquivSl hΦ)).toMonoidHom)
        ).restrictScalarsMonoidalLeftAction.{v}
  -- The twist by a matrix `g` is, by definition, the twist by the loop of `g`.
  refine congruenceInvariant_of_forall_exists_iso
    (congruenceInvariant_congr_of_discreteModules_of_finite
      (cotangentDualLieEquivSl (R := R) n) rfl hM) fun N hN ↦ ⟨N, hN, fun g hg ↦
    ⟨_, (specialLinearLoopEquiv_mem_loopCongruenceSubgroup_iff _).2 hg, ⟨Iso.refl _⟩⟩⟩

/-- For every property of discrete `Û`-modules which is stable under twisting by `SLₙ(R⸨t⸩)`, for
instance discreteness itself, the category of its finitely generated modules is objectwise
congruence invariant. -/
theorem isObjectwiseCongruenceInvariant_isFG_matrixLoop_of_le_discreteModules
    (P : ObjectProperty (ModuleCat.{v} Û)) (hP : P ≤ discreteModules Û) :
    letI := (βM).restrictScalarsMonoidalLeftAction.{v}
    ∀ [P.IsStableUnderLeftAction (Discrete (SpecialLinearGroup (Fin n) R⸨X⸩))],
      IsObjectwiseCongruenceInvariant (congruenceLoopSubgroup R (Fin n))
        ((ModuleCat.isFG.{v} Û).inverseImage P.ι).FullSubcategory := by
  let := (βM).restrictScalarsMonoidalLeftAction.{v}
  intro _
  refine (isObjectwiseCongruenceInvariant_fullSubcategory_inverseImage_iff _ _ _).2 fun M hM ↦ ?_
  have : Module.Finite Û M := hM.2
  exact congruenceInvariant_matrixLoop_of_discreteModules_of_finite (hP _ hM.1)

end Matrix

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- Twisting by `SLₙ(K⸨t⸩)` preserves the finitely generated modules among the discrete modules on
which the center acts through `χ`. This is
`MonoidHom.isStableUnderLeftAction_isFG_discreteCentralCharacterModules`, stated for
`matrixLoopDiscreteCentralCharacterMonoidalLeftAction` so that statements about that action are
quick to type-check. -/
instance isStableUnderLeftAction_isFG_matrixLoop_discreteCentralCharacterModules {n : ℕ}
    {Φ : LinearMap.BilinForm K (sl (Fin n) K)} {hΦ : Φ.lieInvariant (sl (Fin n) K)}
    {hΦs : Φ.IsSymm} {a : K}
    (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K) :
    letI := matrixLoopDiscreteCentralCharacterMonoidalLeftAction.{v} χ
    ((ModuleCat.isFG.{v} (CompletedEnveloping Φ hΦ hΦs a)).inverseImage
      (discreteCentralCharacterModules.{v} χ).ι).IsStableUnderLeftAction
        (Discrete (SpecialLinearGroup (Fin n) K⸨X⸩)) :=
  MonoidHom.isStableUnderLeftAction_isFG_discreteCentralCharacterModules _ χ _ _

/-- **Congruence invariance at a central character, for `SLₙ`.** For every character `χ` of the
center of the completed enveloping algebra of matrix currents, the category of finitely generated
discrete modules on which the center acts through `χ` is objectwise congruence invariant for the
action of `SLₙ(K⸨t⸩)`. -/
theorem isObjectwiseCongruenceInvariant_isFG_matrixLoop_discreteCentralCharacterModules {n : ℕ}
    {Φ : LinearMap.BilinForm K (sl (Fin n) K)} {hΦ : Φ.lieInvariant (sl (Fin n) K)}
    {hΦs : Φ.IsSymm} {a : K}
    (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K) :
    letI := matrixLoopDiscreteCentralCharacterMonoidalLeftAction.{v} χ
    IsObjectwiseCongruenceInvariant (congruenceLoopSubgroup K (Fin n))
      ((ModuleCat.isFG.{v} (CompletedEnveloping Φ hΦ hΦs a)).inverseImage
        (discreteCentralCharacterModules.{v} χ).ι).FullSubcategory :=
  letI := (MonoidHom.comp (MulSemiringAction.toRingEquiv
    (CompletedEnveloping Φ hΦ hΦs a ≃ₐ[K] CompletedEnveloping Φ hΦ hΦs a)
    (CompletedEnveloping Φ hΦ hΦs a)) ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut
      hΦ hΦs a)).restrictScalarsMonoidalLeftAction.{v}
  letI := MonoidHom.isStableUnderLeftAction_discreteCentralCharacterModules.{v}
    ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs a) χ
    ((matrixLoopMaurerCartanAction hΦ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
    (comp_centerCongr_matrixLoopMaurerCartanAction_symm χ)
  isObjectwiseCongruenceInvariant_isFG_matrixLoop_of_le_discreteModules _
    (discreteCentralCharacterModules_le_discreteModules χ)

variable {Φ : LinearMap.BilinForm K (sl (Fin 2) K)} {hΦ : Φ.lieInvariant (sl (Fin 2) K)}
  {hΦs : Φ.IsSymm} {a : K} (h : (2 * a) • Φ = killingForm K (sl (Fin 2) K)) (q : K⸨X⸩)

/-- **The critical fibres of `sl₂` are congruence invariant.** For every Laurent series `q`, the
category of finitely generated modules in the critical fibre at `q` is objectwise congruence
invariant for the action of `SL₂(K⸨t⸩)`. -/
theorem isObjectwiseCongruenceInvariant_isFG_slTwoCriticalModules :
    letI := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q
    IsObjectwiseCongruenceInvariant (congruenceLoopSubgroup K (Fin 2))
      ((ModuleCat.isFG.{v} (CompletedEnveloping Φ hΦ hΦs a)).inverseImage
        (slTwoCriticalModules.{v} h q).ι).FullSubcategory :=
  isObjectwiseCongruenceInvariant_isFG_matrixLoop_discreteCentralCharacterModules _

/-- **Congruence invariance for the pseudofunctor of a critical fibre.** For the action of
`SL₂(K⸨t⸩)` read off the pseudofunctor `slTwoCriticalPseudofunctor h q`, a finitely generated module
in the critical fibre at `q` is isomorphic to its twists by some congruence subgroup `K_N` with
`N ≥ 1`. -/
theorem congruenceInvariant_slTwoCriticalPseudofunctor_of_finite
    (M : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory)
    [Module.Finite (CompletedEnveloping Φ hΦ hΦs a) M.obj] :
    letI : MonoidalLeftAction (Discrete (SpecialLinearGroup (Fin 2) K⸨X⸩))
        (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory :=
      (slTwoCriticalPseudofunctor.{v} h q).monoidalLeftAction
    congruenceInvariant (congruenceLoopSubgroup K (Fin 2)) M := by
  rw [monoidalLeftAction_slTwoCriticalPseudofunctor]
  let := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q
  exact (isObjectwiseCongruenceInvariant_fullSubcategory_iff _ _).1
    (isObjectwiseCongruenceInvariant_isFG_slTwoCriticalModules h q) M
    ((ModuleCat.isFG_iff M.obj).2 inferInstance)

end Field

end TauCeti.CurrentAlgebra
