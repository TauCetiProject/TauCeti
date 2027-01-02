/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.BasePoint
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Transport
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.PointLift
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Family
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

This file defines the types of two kinds of coherent and linear data of this form:

* over all of `Art_k` (`TauCeti.CurrentAlgebra.ArtinianLift`): functors `C_R(p) ⥤ C_R(q)` for the
  arrows `p ⟶ q` of `Γ R`, coherently compatible with composition, with the twists by loops with
  coefficients in `R` and with base change in `R`, and linear over `R`;
* over the algebras in `Art_k` whose maximal ideal has `(n + 1)`-st power zero, the coefficients of
  jets of order `n` (`TauCeti.CurrentAlgebra.JetLift`).

Data over `Art_k` restrict to jets, and have a value at the residue field `k`, which is a linear
lift of the character fibers of `Û` itself (`TauCeti.CurrentAlgebra.PointLift`). No lift is
constructed, and none is asserted to exist. The hypotheses require the loops to fix the center,
which holds over a field of characteristic zero for `SLₙ`
(`baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero`) and for
simply connected Chevalley groups
(`baseChangeLoopCompletedEnvelopingRingAut_chevalley_tmul_of_mem_center`).

## Main definitions

* `TauCeti.CurrentAlgebra.ArtinianLoopsFixCenter`: the hypothesis that the loops fix the center.
* `TauCeti.CurrentAlgebra.ArtinianLift`, `TauCeti.CurrentAlgebra.JetLift`: the two types of lifts.
* `TauCeti.CurrentAlgebra.ArtinianLift.toJetLift`,
  `TauCeti.CurrentAlgebra.ArtinianLift.toPointLift`: the forgetful maps. The transport functors of
  the image in `PointLift` are described by
  `TauCeti.CurrentAlgebra.ArtinianLift.toPointLiftTransportIso`.

## Main results

* `TauCeti.CurrentAlgebra.ArtinianLift.exists_linear_equivalence`,
  `TauCeti.CurrentAlgebra.JetLift.exists_linear_equivalence`: a lift gives `R`-linear equivalences
  between the character fibers at isomorphic parameters.
* `TauCeti.CurrentAlgebra.ArtinianLift.transportExtClass_sub_extClass_mem_range_mapExtAddHom`: if
  the character at the target of an arrow is `χ₀ + e (χ₀ ∘ D)`, for a continuous derivation `D` of
  `Û`, the class of a first-order deformation transported along that arrow by a lift differs from
  that of the self-extension given by `D` by the class of an extension with central character `χ₀`.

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

open CategoryTheory Bicategory Abelian MonoidalCategory MonoidalLeftAction
open TauCeti.Deformation TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

-- The definitions for a commutative coefficient ring, applied to the field `k`, use the semiring
-- structure of `k` as a commutative ring. The statements here use the same one, so that comparing
-- them does not unfold the instances.
attribute [local instance 1100] CommRing.toCommSemiring

namespace TauCeti.CurrentAlgebra

universe w' v u v₁ u₁

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {Φ : LinearMap.BilinForm k (Module.Dual k (Bialgebra.CotangentSpace k H))}
  (hΦ : Φ.lieInvariant (Module.Dual k (Bialgebra.CotangentSpace k H)))
  (hΦs : Φ.IsSymm) (a : k)

/-! ### Lifts over Artinian coefficients -/

section Artinian

/-- **The loops with Artinian coefficients fix the center**: for every local Artinian `k`-algebra
`R` with residue field `k`, the loops with coefficients in `R` fix the image of the center of `Û` in
the base change of `Û` to `R`. -/
-- This is a structure, and not the statement for all `R`, so that the types of lifts for a given
-- group contain it with the instances of that group. The statement itself contains the instances
-- in a different form there, and comparing the two exceeds the default recursion depth.
structure ArtinianLoopsFixCenter : Prop where
  /-- The loops with coefficients in `R` fix `1 ⊗ z`, for `z` in the center. -/
  one_tmul (R : ArtinLocalAlg k k)
    (g : Derivation.adjointFormStabilizer ((ArtinLocalAlg.forget k k).obj R)⸨X⸩ Φ)
    (z : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a)) :
    baseChangeLoopCompletedEnvelopingRingAut ((ArtinLocalAlg.forget k k).obj R) hΦ hΦs a g
      ((1 : (ArtinLocalAlg.forget k k).obj R) ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a)) =
        1 ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a)

variable {Γ : ArtinLocalAlg k k ⥤ Cat.{v₁, u₁}}
  (χ : ∀ R, Γ.obj R →
    (Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] (ArtinLocalAlg.forget k k).obj R))
  (hz : ArtinianLoopsFixCenter hΦ hΦs a)
  (hχ : ∀ {R S : ArtinLocalAlg k k} (f : R ⟶ S) (p : Γ.obj R),
    ((ArtinLocalAlg.forget k k).map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p))

/-- **Linear lifts over all Artinian coefficients.** The relative equivariant lifts of the family of
affine character fibers `(R, p) ↦ C_R(p)`, for all local Artinian `k`-algebras `R` with residue
field `k`, whose transport functors over `R` are `R`-linear. -/
@[ext]
structure ArtinianLift where
  /-- The underlying relative equivariant lift. -/
  val : RelativeEquivariantLift (loopCharacterFamily hΦ hΦs a χ hz.one_tmul hχ)
  /-- The transport functors over `R` are `R`-linear. -/
  isLinear : val.IsLinear fun R ↦ (ArtinLocalAlg.forget k k).obj R

/-- The categories prescribed over the algebras `R` with `𝔪 ^ (n + 1) = 0` are `R`-linear. -/
-- The hypothesis on the loops is stated for all `R` here: instance search does not find a proof of
-- `ArtinianLoopsFixCenter`, as it is determined only up to proof irrelevance.
instance linearFiberJet (hz : ∀ (R : ArtinLocalAlg k k)
      (g : Derivation.adjointFormStabilizer ((ArtinLocalAlg.forget k k).obj R)⸨X⸩ Φ)
      (z : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a)),
      baseChangeLoopCompletedEnvelopingRingAut ((ArtinLocalAlg.forget k k).obj R) hΦ hΦs a g
        ((1 : (ArtinLocalAlg.forget k k).obj R) ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a)) =
          1 ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a)) (n : ℕ)
    (R : (ArtinLocalAlg.maximalIdealPowEqBot k k (n + 1)).FullSubcategory)
    (p : ((ArtinLocalAlg.maximalIdealPowEqBot k k (n + 1)).ι ⋙ Γ).obj R) :
    CategoryTheory.Linear ((ArtinLocalAlg.forget k k).obj R.obj) (EquivariantGroupoidLift.fiber
      (prescribedAction
        ((prescribedParametersPre
          (ArtinLocalAlg.maximalIdealPowEqBot k k (n + 1)).ι).toPseudofunctor.comp
            (loopCharacterFamily hΦ hΦs a χ hz hχ)) R) p) :=
  RelativeEquivariantLift.linearFiberPullback _ (fun R ↦ (ArtinLocalAlg.forget k k).obj R) R p

/-- **Linear lifts over jets of order `n`.** The relative equivariant lifts of the restriction of
the family of affine character fibers to the local Artinian `k`-algebras `R` whose maximal ideal has
`(n + 1)`-st power zero, whose transport functors over `R` are `R`-linear. For `n = 2` these are the
lifts over the coefficients of two-jets, whose maximal ideal has cube zero. -/
@[ext]
structure JetLift (n : ℕ) where
  /-- The underlying relative equivariant lift. -/
  val : RelativeEquivariantLift
    ((prescribedParametersPre
      (ArtinLocalAlg.maximalIdealPowEqBot k k (n + 1)).ι).toPseudofunctor.comp
        (loopCharacterFamily hΦ hΦs a χ hz.one_tmul hχ))
  /-- The transport functors over `R` are `R`-linear. -/
  isLinear : val.IsLinear fun R ↦ (ArtinLocalAlg.forget k k).obj R.obj

variable {hΦ hΦs a χ hz hχ} in
/-- **A lift over jets identifies the fibers at isomorphic parameters**: if `R` has maximal ideal
with `(n + 1)`-st power zero and `p` and `q` are isomorphic in `Γ R`, a lift over jets of order `n`
gives an `R`-linear equivalence between the character fibers `C_R(p)` and `C_R(q)`. -/
theorem JetLift.exists_linear_equivalence {n : ℕ} (L : JetLift hΦ hΦs a χ hz hχ n)
    {R : ArtinLocalAlg k k} (hR : ArtinLocalAlg.maximalIdealPowEqBot k k (n + 1) R)
    {p q : Γ.obj R} (hpq : IsIsomorphic p q) :
    ∃ e : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory ≌
        (relativeDiscreteCentralCharacterModules.{u} (χ R q)).FullSubcategory,
      e.functor.Linear ((ArtinLocalAlg.forget k k).obj R) := by
  obtain ⟨g⟩ := hpq
  -- The prescribed fibers of the family over `R` are these full subcategories, by definition.
  exact ⟨(L.val.lift ⟨R, hR⟩).transportEquivalence g,
    (L.isLinear.isLinear_lift ⟨R, hR⟩).linear_transport g.hom⟩

namespace ArtinianLift

variable {hΦ hΦs a χ hz hχ} (L : ArtinianLift hΦ hΦs a χ hz hχ)

/-- The restriction of a lift over all Artinian coefficients to the coefficients of jets of order
`n`, the algebras whose maximal ideal has `(n + 1)`-st power zero. -/
-- Exposed so that the values over coefficients of jets can be compared with those of `L`.
@[expose] def toJetLift (n : ℕ) : JetLift hΦ hΦs a χ hz hχ n :=
  have := L.isLinear
  ⟨L.val.pullback (ArtinLocalAlg.maximalIdealPowEqBot k k (n + 1)).ι,
    RelativeEquivariantLift.isLinear_pullback (ArtinLocalAlg.maximalIdealPowEqBot k k (n + 1)).ι
      L.val fun R ↦ (ArtinLocalAlg.forget k k).obj R⟩

@[simp]
theorem toJetLift_val (n : ℕ) :
    (L.toJetLift n).val = L.val.pullback (ArtinLocalAlg.maximalIdealPowEqBot k k (n + 1)).ι :=
  (rfl)

include L in
/-- **A lift identifies the fibers at isomorphic parameters**: if `p` and `q` are isomorphic in
`Γ R`, a lift over all Artinian coefficients gives an `R`-linear equivalence between the character
fibers `C_R(p)` and `C_R(q)`. -/
theorem exists_linear_equivalence {R : ArtinLocalAlg k k} {p q : Γ.obj R}
    (hpq : IsIsomorphic p q) :
    ∃ e : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory ≌
        (relativeDiscreteCentralCharacterModules.{u} (χ R q)).FullSubcategory,
      e.functor.Linear ((ArtinLocalAlg.forget k k).obj R) := by
  obtain ⟨n, hn⟩ := ArtinLocalAlg.exists_maximalIdealPowEqBot R
  exact (L.toJetLift n).exists_linear_equivalence
    (ArtinLocalAlg.maximalIdealPowEqBot_mono n.le_succ _ hn) hpq

end ArtinianLift

/-! ### The value at the residue field -/

/-- The characters `Z → k` attached to the parameters over the residue field. -/
def residueCharacter (p : Γ.obj (ArtinLocalAlg.residue k k)) :
    Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] k :=
  (ArtinLocalAlg.residue k k).augmentation.comp (χ (ArtinLocalAlg.residue k k) p)

omit [Module.Finite k (Bialgebra.CotangentSpace k H)] in
@[simp]
theorem residueCharacter_apply (p : Γ.obj (ArtinLocalAlg.residue k k))
    (z : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a)) :
    residueCharacter hΦ hΦs a χ p z =
      (ArtinLocalAlg.residue k k).augmentation (χ (ArtinLocalAlg.residue k k) p z) :=
  (rfl)

omit [Module.Finite k (Bialgebra.CotangentSpace k H)] in
/-- The character `Z → k` at `p` induces the character of `p` with values in the residue field. -/
theorem ofId_comp_residueCharacter (p : Γ.obj (ArtinLocalAlg.residue k k)) :
    (Algebra.ofId k ((ArtinLocalAlg.forget k k).obj (ArtinLocalAlg.residue k k))).comp
      (residueCharacter hΦ hΦs a χ p) = χ (ArtinLocalAlg.residue k k) p :=
  -- The algebra underlying the residue field is `k`, by definition.
  AlgHom.ext fun z ↦ congrArg (fun f : k →ₐ[k] k ↦ f (χ (ArtinLocalAlg.residue k k) p z))
    (ArtinLocalAlg.augmentation_residue (Λ := k) (k := k))

/-- The loops with coefficients in the residue field act on `1 ⊗ x` as the loops over `k` act on
`x`. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_forget_residue_one_tmul
    (g : (ArtinLocalAlg.forget k k ⋙ loopStabilizerFunctor Φ ⋙ forget₂ GrpCat MonCat).obj
      (ArtinLocalAlg.residue k k)) (x : CompletedEnveloping Φ hΦ hΦs a) :
    baseChangeLoopCompletedEnvelopingRingAut
        ((ArtinLocalAlg.forget k k).obj (ArtinLocalAlg.residue k k)) hΦ hΦs a g (1 ⊗ₜ[k] x) =
      1 ⊗ₜ[k] (loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a g x :=
  -- The algebra underlying the residue field is `k`, by definition.
  baseChangeLoopCompletedEnvelopingRingAut_self_tmul (R := k) (H := H) (hΦ := hΦ) (hΦs := hΦs)
    (a := a) g 1 x

include hz in
/-- If the loops with coefficients in the residue field fix the center, then they preserve the
characters of the center attached to the parameters over the residue field. -/
theorem residueCharacter_comp_centerCongr_symm (p : Γ.obj (ArtinLocalAlg.residue k k))
    (g : Derivation.adjointFormStabilizer k⸨X⸩ Φ) :
    (residueCharacter hΦ hΦs a χ p).comp (Subalgebra.centerCongr
      ((loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a g).symm).toAlgHom =
        residueCharacter hΦ hΦs a χ p :=
  -- The algebra underlying the residue field is `k`, by definition.
  Subalgebra.comp_centerCongr_symm_of_one_tmul
    (Algebra.TensorProduct.includeRight_bijective
      (ArtinLocalAlg.algebraMap_forget_residue_bijective k)).injective
    (hz.one_tmul (ArtinLocalAlg.residue k k) g)
    (baseChangeLoopCompletedEnvelopingRingAut_forget_residue_one_tmul hΦ hΦs a g) _

namespace ArtinianLift

variable {hΦ hΦs a χ hz hχ} (L : ArtinianLift hΦ hΦs a χ hz hχ)

/-- **The value at the point.** The value at the residue field `k` of a lift over all Artinian
coefficients: a linear lift, over the category `Γ k`, of the character fibers of the completed
enveloping algebra. -/
def toPointLift : PointLift hΦ hΦs a (residueCharacter hΦ hΦs a χ)
    (residueCharacter_comp_centerCongr_symm hΦ hΦs a χ hz) :=
  -- The coefficients `F` and the characters `χ` are given explicitly to keep unification fast. The
  -- algebra underlying the residue field is `k`, by definition, so the formula over `k` applies.
  have h := (L.val.isLinear_basePoint_iff (F := ArtinLocalAlg.forget k k) (χ := χ)
    (R := ArtinLocalAlg.residue k k)
    (ha := map_loopStabilizerFunctor_baseChangeLoopCompletedEnvelopingRingAut hΦ hΦs a) (hχ := hχ)
    (b := (loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a)
    (ArtinLocalAlg.algebraMap_forget_residue_bijective k)
    (ofId_comp_residueCharacter hΦ hΦs a χ)
    ((loopMaurerCartanAction k H Φ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
    (baseChangeLoopCompletedEnvelopingRingAut_forget_residue_one_tmul hΦ hΦs a)).2
      (L.isLinear.isLinear_lift (ArtinLocalAlg.residue k k))
  ⟨_, h⟩

/-- The lift underlying the value at the point is the value of the relative lift at the residue
field, in the sense of `TauCeti.RelativeEquivariantLift.basePoint`. -/
@[simp]
theorem toPointLift_val :
    L.toPointLift.val = L.val.basePoint (F := ArtinLocalAlg.forget k k) (χ := χ)
      (R := ArtinLocalAlg.residue k k)
      (ha := map_loopStabilizerFunctor_baseChangeLoopCompletedEnvelopingRingAut hΦ hΦs a) (hχ := hχ)
      (b := (loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a)
      (ArtinLocalAlg.algebraMap_forget_residue_bijective k)
      (ofId_comp_residueCharacter hΦ hΦs a χ)
      ((loopMaurerCartanAction k H Φ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
      (baseChangeLoopCompletedEnvelopingRingAut_forget_residue_one_tmul hΦ hΦs a) :=
  (rfl)

/-- The transport functors of the value at the point are those of the lift over the residue field,
under the equivalences between the character fibers of `k ⊗[k] Û` and those of `Û`. -/
def toPointLiftTransportIso {p q : Γ.obj (ArtinLocalAlg.residue k k)} (g : p ⟶ q) :
    (relativeDiscreteCentralCharacterModulesEquivalence.{u}
      (ArtinLocalAlg.algebraMap_forget_residue_bijective k)
        (ofId_comp_residueCharacter hΦ hΦs a χ p)).functor ⋙ L.toPointLift.val.transport g ≅
      (L.val.lift (ArtinLocalAlg.residue k k)).transport g ⋙
        (relativeDiscreteCentralCharacterModulesEquivalence.{u}
          (ArtinLocalAlg.algebraMap_forget_residue_bijective k)
          (ofId_comp_residueCharacter hΦ hΦs a χ q)).functor :=
  L.val.basePointTransportIso _ _ _ _ g

/-- The components of `TauCeti.CurrentAlgebra.ArtinianLift.toPointLiftTransportIso` are those of
`TauCeti.RelativeEquivariantLift.basePointTransportIso` at the residue field, under the
identification `TauCeti.CurrentAlgebra.ArtinianLift.toPointLift_val` of the lifts. -/
@[simp]
theorem toPointLiftTransportIso_hom_app {p q : Γ.obj (ArtinLocalAlg.residue k k)} (g : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (χ (ArtinLocalAlg.residue k k) p)).FullSubcategory) :
    (L.toPointLiftTransportIso g).hom.app M =
      eqToHom (congrArg (fun T ↦ (T.transport g).obj
          ((relativeDiscreteCentralCharacterModulesEquivalence.{u}
            (ArtinLocalAlg.algebraMap_forget_residue_bijective k)
            (ofId_comp_residueCharacter hΦ hΦs a χ p)).functor.obj M)) L.toPointLift_val) ≫
        (L.val.basePointTransportIso _ _ _ _ g).hom.app M :=
  -- Here `toPointLift` unfolds to `basePoint`, so the `eqToHom` is an identity.
  (Category.id_comp _).symm

/-- The inverse components of `TauCeti.CurrentAlgebra.ArtinianLift.toPointLiftTransportIso`,
described as in `TauCeti.CurrentAlgebra.ArtinianLift.toPointLiftTransportIso_hom_app`. -/
@[simp]
theorem toPointLiftTransportIso_inv_app {p q : Γ.obj (ArtinLocalAlg.residue k k)} (g : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (χ (ArtinLocalAlg.residue k k) p)).FullSubcategory) :
    (L.toPointLiftTransportIso g).inv.app M =
      (L.val.basePointTransportIso _ _ _ _ g).inv.app M ≫
        eqToHom (congrArg (fun T ↦ (T.transport g).obj
          ((relativeDiscreteCentralCharacterModulesEquivalence.{u}
            (ArtinLocalAlg.algebraMap_forget_residue_bijective k)
            (ofId_comp_residueCharacter hΦ hΦs a χ p)).functor.obj M)) L.toPointLift_val.symm) :=
  -- As above.
  (Category.comp_id _).symm

end ArtinianLift

end Artinian

/-! ### Extension classes -/

section ExtensionClass

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {Φ : LinearMap.BilinForm k (Module.Dual k (Bialgebra.CotangentSpace k H))}
  {hΦ : Φ.lieInvariant (Module.Dual k (Bialgebra.CotangentSpace k H))}
  {hΦs : Φ.IsSymm} {a : k}
  {Γ : ArtinLocalAlg k k ⥤ Cat.{v₁, u₁}}
  {χ : ∀ R, Γ.obj R →
    (Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] (ArtinLocalAlg.forget k k).obj R)}
  {hz : ArtinianLoopsFixCenter hΦ hΦs a}
  {hχ : ∀ {R S : ArtinLocalAlg k k} (f : R ⟶ S) (p : Γ.obj R),
    ((ArtinLocalAlg.forget k k).map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p)}
  (L : ArtinianLift hΦ hΦs a χ hz hχ)

/-- **The extension classes given by a lift.** Let `R ⟶ S` be a first-order thickening in `Art_k`
with parameter `e`, let `g : p ⟶ p'` be an isomorphism of `Γ R` whose image in `Γ S` is an identity,
and let `N` be a discrete `Û`-module with central character `χ₀ : Z → k`. Suppose that the character
of `p'` is `χ₀ + e (χ₀ ∘ D)` for a continuous derivation `D` of `Û`. Every lift over all Artinian
coefficients carries a first-order deformation `M` of `N` over `p` to one over `p'`. The class of
the latter in `Ext¹(N, N)` and that of the self-extension of `N` given by `D` differ by the class of
an extension with central character `χ₀`. -/
theorem ArtinianLift.transportExtClass_sub_extClass_mem_range_mapExtAddHom
    {D : derivationLieAlgebra k (CompletedEnveloping Φ hΦ hΦs a)}
    (hD : Continuous (D : Module.End k (CompletedEnveloping Φ hΦ hΦs a)))
    {R S : ArtinLocalAlg k k} {f : R ⟶ S} {e : (ArtinLocalAlg.forget k k).obj R}
    (hf : CommAlgCat.IsFirstOrderThickening ((ArtinLocalAlg.forget k k).map f) e)
    {p p' : Γ.obj R} {q : Γ.obj S} (h : (Γ.map f).toFunctor.obj p = q)
    (h' : (Γ.map f).toFunctor.obj p' = q) (g : p ⟶ p') [IsIso g]
    (hg : (Γ.map f).toFunctor.map g ≫ eqToHom h' = eqToHom h)
    {χ₀ : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] k}
    [HasExt.{w'} (discreteCentralCharacterModules.{u} χ₀).FullSubcategory]
    {N : (discreteCentralCharacterModules.{u} χ₀).FullSubcategory}
    (hχ₀ : (derivationLieAlgebra.restrictCenter k (CompletedEnveloping Φ hΦ hΦs a)
      D).firstOrderCharacter e hf.mul_self
        ((Algebra.ofId k ((ArtinLocalAlg.forget k k).obj R)).comp χ₀) = χ R p')
    {M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory}
    (hM : IsFlatToFirstOrder hf.mul_self M.obj)
    (θ : (relativeDiscreteCentralCharacterModulesInclusion (χ R p) ⋙
      CommAlgCat.discreteReduction (CompletedEnveloping Φ hΦ hΦs a)
        ((ArtinLocalAlg.forget k k).map f)).obj M ≅
          (ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ₀)).obj N) :
    L.val.transportExtClass (hL := L.isLinear) h h' g hg hf hM θ -
        DerivationExtension.extClass.{u, u} hD _ ∈
      ((ObjectProperty.ιOfLE
        (discreteCentralCharacterModules_le_discreteModules χ₀)).mapExtAddHom N N 1).range :=
  -- The linearity is given explicitly: instance search does not identify the linear structures on
  -- the fibers of `loopCharacterFamily` with those of `prescribedCharacterFamily`.
  L.val.transportExtClass_sub_extClass_mem_range_mapExtAddHom (hL := L.isLinear) hf hD h h' g hg
    hχ₀ hM θ

end ExtensionClass

end TauCeti.CurrentAlgebra
