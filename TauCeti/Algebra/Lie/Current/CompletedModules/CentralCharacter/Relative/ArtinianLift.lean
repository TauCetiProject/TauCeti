/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.BasePoint
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.SpecialLinear
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Family
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Relative.Pullback
public import TauCeti.RingTheory.Deformation.NilpotencyOrder

/-!
# Lifts of the affine character fibers over Artinian coefficients

Let `k` be a field, `Û` the completed enveloping algebra of the residue central extension of a loop
algebra over `k`, and `Z` its center. Let `Γ` be a functor from the category `Art_k` of local
Artinian `k`-algebras with residue field `k` to categories, and let `χ R p : Z → R` be characters
for `p` in `Γ R`, compatible with the maps of `Art_k`. In the local geometric Langlands
correspondence `Γ R` is a groupoid of families of opers on the punctured disc over `R`, whose arrows
are the isomorphisms of the underlying local systems, and `χ R p` is the character of the center at
the critical level given by the oper `p`. It is conjectured that the categories `C_k(p)` of modules
with central character `χ k p` depend only on the local system, coherently and equivariantly for the
loop group.

This file defines the types of three kinds of coherent and linear data of this form:

* over all of `Art_k` (`TauCeti.CurrentAlgebra.ArtinianLift`): functors `C_R(p) ⥤ C_R(q)` for the
  arrows `p ⟶ q` of `Γ R`, coherently compatible with composition, with the twists by loops with
  coefficients in `R` and with base change in `R`, and linear over `R`;
* over the algebras in `Art_k` whose maximal ideal has `n`-th power zero
  (`TauCeti.CurrentAlgebra.JetLift`), which for `n = 3` are the coefficients of two-jets;
* over the point `k` only (`TauCeti.CurrentAlgebra.PointLift`), for any category of parameters with
  characters `Z → k`.

Data over `Art_k` restrict to each of the others. No lift is constructed, and none is asserted to
exist. The hypotheses require the loops to fix the center, which holds for `SLₙ`
(`TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingRingAut_forget_specialLinear_one_tmul`).

## Main definitions

* `TauCeti.CurrentAlgebra.loopCharacterAction`: the action of the loops over `k` on the discrete
  `Û`-modules with a given central character.
* `TauCeti.CurrentAlgebra.PointLift`, `TauCeti.CurrentAlgebra.ArtinianLift`,
  `TauCeti.CurrentAlgebra.JetLift`: the three types of lifts.
* `TauCeti.CurrentAlgebra.ArtinianLift.toJetLift`,
  `TauCeti.CurrentAlgebra.ArtinianLift.toPointLift`: the forgetful maps. The transport functors of
  the image in `PointLift` are described by
  `TauCeti.CurrentAlgebra.ArtinianLift.toPointLiftTransportIso`.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §10.1, Conjecture 10.1.2, and
  §10.3, Conjecture 10.3.10, for the conjectural equivalences between the categories attached to
  isomorphic local systems.
* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base.
-/

public section

noncomputable section

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open TauCeti.Deformation TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe v u v₁ u₁

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {Φ : LinearMap.BilinForm k (Module.Dual k (Bialgebra.CotangentSpace k H))}
  (hΦ : Φ.lieInvariant (Module.Dual k (Bialgebra.CotangentSpace k H)))
  (hΦs : Φ.IsSymm) (a : k)

/-! ### Lifts over the point -/

section Point

variable
  (hz₀ : ∀ (g : Derivation.adjointFormStabilizer k⸨X⸩ Φ)
    (z : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a)),
    (loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a g
      (z : CompletedEnveloping Φ hΦ hΦs a) = z)

include hz₀ in
/-- Loops which fix the center preserve every character `χ₀` of the center. -/
theorem comp_centerCongr_completedEnvelopingAut_symm
    (χ₀ : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] k)
    (g : Derivation.adjointFormStabilizer k⸨X⸩ Φ) :
    χ₀.comp (Subalgebra.centerCongr
      ((loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a g).symm).toAlgHom = χ₀ :=
  Subalgebra.comp_centerCongr_symm_of_forall_apply_eq (hz₀ g) χ₀

/-- **The loop action on a character fiber.** The action by twists of the loops over `k` which
preserve `Φ` on the discrete modules over the completed enveloping algebra with central character
`χ₀`, as a pseudofunctor. The hypothesis `hz₀` says that the loops fix the center. -/
abbrev loopCharacterAction
    (χ₀ : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] k) :
    LocallyDiscrete (SingleObj (Derivation.adjointFormStabilizer k⸨X⸩ Φ)) ⥤ᵖ
      Cat.{u, max (u + 1) v} :=
  letI := ((loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs
    a).discreteCentralCharacterMonoidalLeftAction.{u} χ₀
      ((loopMaurerCartanAction k H Φ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
      (comp_centerCongr_completedEnvelopingAut_symm hΦ hΦs a hz₀ χ₀)
  pseudofunctor _ (discreteCentralCharacterModules.{u} χ₀).FullSubcategory

variable {Γ₀ : Type u₁} [Category.{v₁} Γ₀]
  (χ₀ : Γ₀ → (Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] k))

/-- The categories of the loop action on the character fibers are preadditive, as full subcategories
of modules. -/
instance preadditiveFiberLoopCharacterAction (p : Γ₀) :
    Preadditive (EquivariantGroupoidLift.fiber
      (fun p ↦ loopCharacterAction hΦ hΦs a hz₀ (χ₀ p)) p) :=
  inferInstanceAs (Preadditive (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory)

/-- The categories of the loop action on the character fibers are `k`-linear, as full subcategories
of modules. -/
instance linearFiberLoopCharacterAction (p : Γ₀) :
    CategoryTheory.Linear k (EquivariantGroupoidLift.fiber
      (fun p ↦ loopCharacterAction hΦ hΦs a hz₀ (χ₀ p)) p) :=
  inferInstanceAs
    (CategoryTheory.Linear k (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory)

/-- **Linear lifts of the character fibers.** For a category `Γ₀` with characters
`χ₀ p : Z → k` of the center, the coherent systems of `k`-linear functors, equivariant for the
loops, between the categories of discrete modules with central characters `χ₀ p` and `χ₀ q`, for the
arrows `p ⟶ q` of `Γ₀`. -/
abbrev PointLift : Type _ :=
  {L : EquivariantGroupoidLift Γ₀ fun p ↦ loopCharacterAction hΦ hΦs a hz₀ (χ₀ p) // L.IsLinear k}

end Point

/-! ### Lifts over Artinian coefficients -/

section Artinian

variable {Γ : ArtinLocalAlg k k ⥤ Cat.{v₁, u₁}}
  (χ : ∀ R, Γ.obj R →
    (Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] (ArtinLocalAlg.forget k k).obj R))
  (hz : ∀ (R : ArtinLocalAlg k k)
    (g : Derivation.adjointFormStabilizer ((ArtinLocalAlg.forget k k).obj R)⸨X⸩ Φ)
    (z : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a)),
    baseChangeLoopCompletedEnvelopingRingAut ((ArtinLocalAlg.forget k k).obj R) hΦ hΦs a g
      ((1 : (ArtinLocalAlg.forget k k).obj R) ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a)) =
        1 ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a))
  (hχ : ∀ {R S : ArtinLocalAlg k k} (f : R ⟶ S) (p : Γ.obj R),
    ((ArtinLocalAlg.forget k k).map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p))

/-- **Linear lifts over all Artinian coefficients.** The relative equivariant lifts of the family of
affine character fibers `(R, p) ↦ C_R(p)`, for all local Artinian `k`-algebras `R` with residue
field `k`, whose transport functors over `R` are `R`-linear. -/
abbrev ArtinianLift : Type _ :=
  {L : RelativeEquivariantLift (loopCharacterFamily hΦ hΦs a χ hz hχ) //
    L.IsLinear fun R ↦ (ArtinLocalAlg.forget k k).obj R}

/-- The categories prescribed over the algebras `R` with `𝔪 ^ n = 0` are `R`-linear. -/
instance linearFiberJet (n : ℕ) (R : (ArtinLocalAlg.maximalIdealPowEqBot k k n).FullSubcategory)
    (p : ((ArtinLocalAlg.maximalIdealPowEqBot k k n).ι ⋙ Γ).obj R) :
    CategoryTheory.Linear ((ArtinLocalAlg.forget k k).obj R.obj) (EquivariantGroupoidLift.fiber
      (prescribedAction
        ((prescribedParametersPre (ArtinLocalAlg.maximalIdealPowEqBot k k n).ι).toPseudofunctor.comp
          (loopCharacterFamily hΦ hΦs a χ hz hχ)) R) p) :=
  RelativeEquivariantLift.linearFiberPullback _ (fun R ↦ (ArtinLocalAlg.forget k k).obj R) R p

/-- **Linear lifts over jets.** The relative equivariant lifts of the restriction of the family of
affine character fibers to the local Artinian `k`-algebras `R` whose maximal ideal has `n`-th power
zero, whose transport functors over `R` are `R`-linear. For `n = 3` these are the lifts over the
coefficients of two-jets. -/
abbrev JetLift (n : ℕ) : Type _ :=
  {L : RelativeEquivariantLift
      ((prescribedParametersPre (ArtinLocalAlg.maximalIdealPowEqBot k k n).ι).toPseudofunctor.comp
        (loopCharacterFamily hΦ hΦs a χ hz hχ)) //
    L.IsLinear fun R ↦ (ArtinLocalAlg.forget k k).obj R.obj}

namespace ArtinianLift

variable {hΦ hΦs a χ hz hχ} (L : ArtinianLift hΦ hΦs a χ hz hχ)

/-- The restriction of a lift over all Artinian coefficients to the algebras whose maximal ideal
has `n`-th power zero. -/
def toJetLift (n : ℕ) : JetLift hΦ hΦs a χ hz hχ n :=
  have := L.property
  ⟨L.val.pullback (ArtinLocalAlg.maximalIdealPowEqBot k k n).ι,
    RelativeEquivariantLift.isLinear_pullback (ArtinLocalAlg.maximalIdealPowEqBot k k n).ι L.val
      fun R ↦ (ArtinLocalAlg.forget k k).obj R⟩

@[simp]
theorem toJetLift_val (n : ℕ) :
    (L.toJetLift n).val = L.val.pullback (ArtinLocalAlg.maximalIdealPowEqBot k k n).ι :=
  (rfl)

end ArtinianLift

/-! ### The value at the residue field -/

/-- The characters `Z → k` attached to the parameters over the residue field. -/
-- Exposed because the types of the prescribed categories depend on the character.
@[expose] def residueCharacter (p : Γ.obj (ArtinLocalAlg.residue k k)) :
    Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] k :=
  (ArtinLocalAlg.residue k k).augmentation.comp (χ (ArtinLocalAlg.residue k k) p)

omit [Module.Finite k (Bialgebra.CotangentSpace k H)] in
@[simp]
theorem residueCharacter_apply (p : Γ.obj (ArtinLocalAlg.residue k k))
    (z : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a)) :
    residueCharacter hΦ hΦs a χ p z =
      (ArtinLocalAlg.residue k k).augmentation (χ (ArtinLocalAlg.residue k k) p z) :=
  rfl

omit [Module.Finite k (Bialgebra.CotangentSpace k H)] in
/-- The character `Z → k` at `p` induces the character of `p` with values in the residue field. -/
theorem ofId_comp_residueCharacter (p : Γ.obj (ArtinLocalAlg.residue k k)) :
    (Algebra.ofId k ((ArtinLocalAlg.forget k k).obj (ArtinLocalAlg.residue k k))).comp
      (residueCharacter hΦ hΦs a χ p) = χ (ArtinLocalAlg.residue k k) p :=
  -- The algebra underlying the residue field is `k`, by definition.
  AlgHom.ext fun z ↦ congrArg (fun f : k →ₐ[k] k ↦ f (χ (ArtinLocalAlg.residue k k) p z))
    (ArtinLocalAlg.augmentation_residue (Λ := k) (k := k))

include hz in
/-- If the loops with coefficients in every Artinian algebra fix the center, so do the loops with
coefficients in `k`. -/
theorem completedEnvelopingAut_apply_eq_self_of_forget
    (g : Derivation.adjointFormStabilizer k⸨X⸩ Φ)
    (z : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a)) :
    (loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a g
      (z : CompletedEnveloping Φ hΦ hΦs a) = z := by
  -- The algebra underlying the residue field is `k`, by definition.
  have h : baseChangeLoopCompletedEnvelopingRingAut k hΦ hΦs a g
      ((1 : k) ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a)) =
        1 ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a) := hz (ArtinLocalAlg.residue k k) g z
  rw [baseChangeLoopCompletedEnvelopingRingAut_self_tmul] at h
  exact (Algebra.TensorProduct.includeRight_bijective (R := k) (A := k)
    (B := CompletedEnveloping Φ hΦ hΦs a) Function.bijective_id).injective h

namespace ArtinianLift

variable {hΦ hΦs a χ hz hχ} (L : ArtinianLift hΦ hΦs a χ hz hχ)

/-- **The value at the point.** The value at the residue field `k` of a lift over all Artinian
coefficients: a linear lift, over the category `Γ k`, of the character fibers of the completed
enveloping algebra. -/
def toPointLift : PointLift hΦ hΦs a (completedEnvelopingAut_apply_eq_self_of_forget hΦ hΦs a hz)
    (residueCharacter hΦ hΦs a χ) :=
  -- The coefficients `F` and the characters `χ` are given explicitly to keep unification fast.
  have h := (L.val.isLinear_basePoint_iff (F := ArtinLocalAlg.forget k k) (χ := χ)
    (R := ArtinLocalAlg.residue k k)
    (ha := map_loopStabilizerFunctor_baseChangeLoopCompletedEnvelopingRingAut hΦ hΦs a) (hχ := hχ)
    (b := (loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a) Function.bijective_id
    (ofId_comp_residueCharacter hΦ hΦs a χ)
    ((loopMaurerCartanAction k H Φ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
    (fun p ↦ comp_centerCongr_completedEnvelopingAut_symm hΦ hΦs a
      (completedEnvelopingAut_apply_eq_self_of_forget hΦ hΦs a hz) (residueCharacter hΦ hΦs a χ p))
    (fun g ↦ baseChangeLoopCompletedEnvelopingRingAut_self_tmul (R := k) (H := H) (hΦ := hΦ)
      (hΦs := hΦs) (a := a) g 1)).2 (L.property.isLinear_lift (ArtinLocalAlg.residue k k))
  ⟨_, h⟩

/-- The transport functors of the value at the point are those of the lift over the residue field,
under the equivalences between the character fibers of `k ⊗[k] Û` and those of `Û`. -/
def toPointLiftTransportIso {p q : Γ.obj (ArtinLocalAlg.residue k k)} (g : p ⟶ q) :
    (relativeDiscreteCentralCharacterModulesEquivalence.{u} Function.bijective_id
        (ofId_comp_residueCharacter hΦ hΦs a χ p)).functor ⋙ L.toPointLift.val.transport g ≅
      (L.val.lift (ArtinLocalAlg.residue k k)).transport g ⋙
        (relativeDiscreteCentralCharacterModulesEquivalence.{u} Function.bijective_id
          (ofId_comp_residueCharacter hΦ hΦs a χ q)).functor :=
  L.val.basePointTransportIso _ _ _ _ _ g

end ArtinianLift

end Artinian

/-! ### Special linear groups -/

/-- **The loops of `SLₙ` with Artinian coefficients fix the center.** Over a field of characteristic
zero, the hypothesis on the center in `TauCeti.CurrentAlgebra.ArtinianLift` and
`TauCeti.CurrentAlgebra.JetLift` holds for `SLₙ`, for every invariant symmetric form `Φ` and every
central value `a`. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_forget_specialLinear_one_tmul {K : Type u}
    [Field K] [CharZero K] {n : ℕ} {Φ : LinearMap.BilinForm K
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    (hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n))))
    (hΦs : Φ.IsSymm) (a : K) (R : ArtinLocalAlg K K)
    (g : Derivation.adjointFormStabilizer ((ArtinLocalAlg.forget K K).obj R)⸨X⸩ Φ)
    (z : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
    baseChangeLoopCompletedEnvelopingRingAut ((ArtinLocalAlg.forget K K).obj R) hΦ hΦs a g
      ((1 : (ArtinLocalAlg.forget K K).obj R) ⊗ₜ[K] (z : CompletedEnveloping Φ hΦ hΦs a)) =
        1 ⊗ₜ[K] (z : CompletedEnveloping Φ hΦ hΦs a) :=
  letI : Algebra ℚ ((ArtinLocalAlg.forget K K).obj R) := Algebra.compHom _ (algebraMap ℚ K)
  baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul hΦ hΦs a g z

end TauCeti.CurrentAlgebra
