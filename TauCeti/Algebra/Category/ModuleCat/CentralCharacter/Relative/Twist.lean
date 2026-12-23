/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Category.ModuleCat.BaseChangeTwist
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.BaseChange

/-!
# Twisting actions on relative character fibers and their base change

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `R` be a
commutative `k`-algebra and `χ : Z → R` a character. Let a monoid `H` act on `R ⊗[k] Λ` by ring
automorphisms which fix `R` and `Z`. Twisting a module by `h`, that is, restricting its scalars
along the inverse of the automorphism of `h`, then preserves the character equation for `χ`. It
preserves discreteness over `Λ` if the inverse automorphisms are continuous on `Λ` in the
following sense: `l ↦ h⁻¹ (1 ⊗ l)` is a finite sum `∑ i, r i ⊗ τ i l` with `r i` in `R` and `τ i`
continuous (`TauCeti.IsCoefficientwiseContinuous`). When `R` is finite and free over `k`, it is
enough that the coordinates of this map in a basis of `R` are continuous. So `H` acts on the
character fiber `TauCeti.relativeDiscreteCentralCharacterModules χ`, coherently and `R`-linearly.

The automorphisms need not come from automorphisms of `Λ`: they are allowed to mix `Λ` with the
coefficients, as loops with coefficients in `R` do.

Base change between character fibers is equivariant for these actions: if `f : R ⟶ S` intertwines
actions of `H` on `R ⊗[k] Λ` and on `S ⊗[k] Λ`, then `CommAlgCat.characterFiberBaseChange f`
commutes with the twists, by isomorphisms which are the identity on tensors and satisfy the unit and
product diagrams. The unit and composition comparisons of base change are equivariant too. If the
symmetries themselves depend on the coefficients, through a homomorphism `H_R → H_S`, one applies
this to the action of `H_R` on `S ⊗[k] Λ` through that homomorphism.

## Main definitions

* `TauCeti.IsCoefficientwiseContinuous σ`: a map `σ : Λ → R ⊗[k] Λ` is a finite sum of continuous
  maps with coefficients in `R`.
* `MonoidHom.relativeCharacterMonoidalLeftAction`: the twisting action on a character fiber.
* `CommAlgCat.characterFiberBaseChangeLeftLinear`: the equivariance of base change.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules over a varying commutative base, their base change and
  the loop group actions on them.
* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3: twisting categories of
  modules by automorphisms.
-/

public section

universe w v u

open CategoryTheory MonoidalCategory MonoidalLeftAction TauCeti
open scoped TensorProduct ModuleCat.Algebra

namespace TauCeti

variable {k : Type*} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {R : Type*} [CommRing R] [Algebra k R]

/-- A map `σ : Λ → R ⊗[k] Λ` is *coefficientwise continuous* if it is a finite sum
`l ↦ ∑ i, r i ⊗ τ i l` with coefficients `r i` in `R` and continuous maps `τ i : Λ → Λ`. No
topology on `R ⊗[k] Λ` is involved. -/
def IsCoefficientwiseContinuous (σ : Λ → R ⊗[k] Λ) : Prop :=
  ∃ (n : ℕ) (r : Fin n → R) (τ : Fin n → Λ → Λ),
    (∀ i, Continuous (τ i)) ∧ ∀ l, σ l = ∑ i, r i ⊗ₜ[k] τ i l

/-- A map is coefficientwise continuous exactly when it is a finite sum of continuous maps with
coefficients in `R`. -/
theorem isCoefficientwiseContinuous_iff {σ : Λ → R ⊗[k] Λ} :
    IsCoefficientwiseContinuous σ ↔ ∃ (n : ℕ) (r : Fin n → R) (τ : Fin n → Λ → Λ),
      (∀ i, Continuous (τ i)) ∧ ∀ l, σ l = ∑ i, r i ⊗ₜ[k] τ i l :=
  Iff.rfl

namespace IsCoefficientwiseContinuous

/-- A continuous map `τ : Λ → Λ`, with constant coefficient `r`, is coefficientwise
continuous. -/
theorem tmul (r : R) {τ : Λ → Λ} (hτ : Continuous τ) :
    IsCoefficientwiseContinuous fun l => r ⊗ₜ[k] τ l :=
  ⟨1, fun _ => r, fun _ => τ, fun _ => hτ, fun _ => by simp⟩

/-- If `R` is finite and free over `k`, a map to `R ⊗[k] Λ` is coefficientwise continuous as soon
as its coordinates in a basis of `R` are continuous. -/
theorem of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι k R) {σ : Λ → R ⊗[k] Λ}
    (h : ∀ i, Continuous fun l => TensorProduct.lid k Λ ((b.coord i).rTensor Λ (σ l))) :
    IsCoefficientwiseContinuous σ := by
  classical
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => b (e.symm i), _, fun i => h (e.symm i), fun l => ?_⟩
  rw [e.symm.sum_comp fun i => b i ⊗ₜ[k] TensorProduct.lid k Λ ((b.coord i).rTensor Λ (σ l))]
  simp only [← TensorProduct.equivFinsuppOfBasisLeft_apply]
  conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply (σ l),
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  exact Finsupp.sum_fintype _ _ fun _ => TensorProduct.tmul_zero _ _

end IsCoefficientwiseContinuous

/-- Restriction of scalars along a ring homomorphism `σ : R ⊗[k] Λ → S ⊗[k] Λ` which is
coefficientwise continuous on `Λ` preserves discreteness over `Λ`. -/
theorem relativeDiscreteModules_restrictScalars {S : Type*} [CommRing S] [Algebra k S]
    {σ : R ⊗[k] Λ →+* S ⊗[k] Λ}
    (hσ : IsCoefficientwiseContinuous fun l => σ ((1 : R) ⊗ₜ[k] l))
    {M : ModuleCat.{w} (S ⊗[k] Λ)} (hM : relativeDiscreteModules k Λ S M) :
    relativeDiscreteModules k Λ R ((ModuleCat.restrictScalars σ).obj M) := by
  obtain ⟨n, r, τ, hτ, h⟩ := hσ
  rw [relativeDiscreteModules_iff_isOpen] at hM ⊢
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have hc (m : M) : Continuous fun l : Λ => ((1 : S) ⊗ₜ[k] l) • m :=
    continuous_discrete_rng.2 fun y => hM m y
  have hl (m : M) (l : Λ) :
      σ ((1 : R) ⊗ₜ[k] l) • m = ∑ i, r i • ((1 : S) ⊗ₜ[k] τ i l) • m := by
    simp only [h l, Finset.sum_smul, ← smul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hσ (m x : M) : IsOpen {l : Λ | σ ((1 : R) ⊗ₜ[k] l) • m = x} := by
    simp only [hl]
    exact (isOpen_discrete ({x} : Set M)).preimage (continuous_finsetSum _ fun i _ =>
      (continuous_of_discreteTopology (f := (r i • · : M → M))).comp ((hc m).comp (hτ i)))
  -- `1 ⊗ l` acts on the restriction as its image under `σ`, by
  -- `ModuleCat.restrictScalars.smul_def`.
  exact fun m x => hσ m x

end TauCeti

namespace MonoidHom

variable {H : Type*} [Monoid H] {k : Type*} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  {R : Type*} [CommRing R] [Algebra k R] (a : H →* RingAut (R ⊗[k] Λ))
  (χ : Subalgebra.center k Λ →ₐ[k] R)

/-- Twisting by automorphisms which fix the coefficients `R` and the center of `Λ` preserves every
relative strict character. -/
lemma isStableUnderLeftAction_relativeCentralCharacterModules
    (hR : ∀ h r, a h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
    (hz : ∀ h (z : Subalgebra.center k Λ), a h ((1 : R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ)) :
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    (relativeCentralCharacterModules.{w} χ).IsStableUnderLeftAction (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{w}
  refine ⟨fun c M hM => ?_⟩
  rw [relativeCentralCharacterModules_iff] at hM ⊢
  intro z m
  obtain ⟨m, rfl⟩ := a.exists_twistElem_eq c m
  rw [smul_twistElem, (RingEquiv.symm_apply_eq _).2 (hz c.as z).symm, hM, twistElem_smul a hR]

variable [TopologicalSpace Λ]

/-- Twisting by automorphisms whose inverses are coefficientwise continuous on `Λ` preserves
discreteness over `Λ`. -/
lemma isStableUnderLeftAction_relativeDiscreteModules
    (ha : ∀ h, IsCoefficientwiseContinuous fun l => (a h).symm ((1 : R) ⊗ₜ[k] l)) :
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    (relativeDiscreteModules.{w} k Λ R).IsStableUnderLeftAction (Discrete H) :=
  isStableUnderLeftAction_restrictScalarsMonoidalLeftAction_iff.2 fun h _ hM =>
    relativeDiscreteModules_restrictScalars (σ := ((a h).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)) (ha h) hM

variable (ha : ∀ h, IsCoefficientwiseContinuous fun l => (a h).symm ((1 : R) ⊗ₜ[k] l))
  (hR : ∀ h r, a h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hz : ∀ h (z : Subalgebra.center k Λ), a h ((1 : R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))

include ha hR hz in
/-- Twisting by automorphisms which fix `R` and the center of `Λ`, and whose inverses are
coefficientwise continuous on `Λ`, preserves the fiber of every relative strict character. -/
lemma isStableUnderLeftAction_relativeDiscreteCentralCharacterModules :
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    (relativeDiscreteCentralCharacterModules.{w} χ).IsStableUnderLeftAction (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{w}
  have h₁ := a.isStableUnderLeftAction_relativeDiscreteModules.{w} ha
  have h₂ := a.isStableUnderLeftAction_relativeCentralCharacterModules.{w} χ hR hz
  refine ⟨fun c M hM => ?_⟩
  rw [relativeDiscreteCentralCharacterModules_iff] at hM ⊢
  exact ⟨h₁.prop_actionObj c M hM.1, h₂.prop_actionObj c M hM.2⟩

/-- The coherent twisting action on the fiber of a relative strict character: the restriction of
the twisting action on all modules over `R ⊗[k] Λ`, with its unit and associator. -/
@[expose, instance_reducible]
noncomputable def relativeCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete H)
      (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hR hz
  inferInstance

/-- The module underlying a twist in the fiber is the twist of the module. -/
lemma relativeCharacterMonoidalLeftAction_actionObj_obj (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeCharacterMonoidalLeftAction χ ha hR hz
    (c ⊙ₗ M).obj = (ModuleCat.restrictScalars ((a c.as).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)).obj M.obj :=
  (rfl)

/-- The map underlying a twist in the fiber is the twist of the map. -/
lemma relativeCharacterMonoidalLeftAction_actionHomRight_hom (c : Discrete H)
    {M N : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory} (f : M ⟶ N) :
    letI := a.relativeCharacterMonoidalLeftAction χ ha hR hz
    (c ⊴ₗ f).hom =
      (ModuleCat.restrictScalars ((a c.as).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)).map f.hom :=
  (rfl)

/-- The unit cell of the action on the fiber is that of restriction of scalars along the
identity. -/
lemma relativeCharacterMonoidalLeftAction_unit
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeCharacterMonoidalLeftAction χ ha hR hz
    (relativeDiscreteCentralCharacterModules χ).ι.mapIso (λₗ[Discrete H] M) =
      ModuleCat.restrictScalarsId'App ((a 1).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)
        (by rw [map_one]; rfl) M.obj :=
  (rfl)

/-- The product cell of the action on the fiber is that of restriction of scalars along a
composite, with the order `T_(g*h) ≅ T_h ⋙ T_g`. -/
lemma relativeCharacterMonoidalLeftAction_assoc (g h : H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeCharacterMonoidalLeftAction χ ha hR hz
    (relativeDiscreteCentralCharacterModules χ).ι.mapIso
        (αₗ (Discrete.mk g) (Discrete.mk h) M) =
      ModuleCat.restrictScalarsComp'App ((a g).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)
        ((a h).symm : R ⊗[k] Λ →+* R ⊗[k] Λ) ((a (g * h)).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)
        (by rw [map_mul]; rfl) M.obj :=
  (rfl)

/-- The inclusion of the fiber of a relative strict character into all modules is equivariant,
with identity lineators. -/
noncomputable instance leftLinearInclusionRelativeCharacterMonoidalLeftAction :
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    letI := a.relativeCharacterMonoidalLeftAction χ ha hR hz
    (relativeDiscreteCentralCharacterModules.{w} χ).ι.LeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hR hz
  inferInstance

/-- The twists on the fiber of a relative strict character are `R`-linear. -/
instance linear_actionLeft_relativeCharacterMonoidalLeftAction (c : Discrete H) :
    letI := a.relativeCharacterMonoidalLeftAction χ ha hR hz
    (actionLeft (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory c).Linear R :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hR hz
  haveI := a.linear_actionLeft_restrictScalarsMonoidalLeftAction.{w} R hR c
  inferInstance

end MonoidHom

namespace CommAlgCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {H : Type*} [Monoid H] {R S T : CommAlgCat.{u} k}
  {aR : H →* RingAut (R ⊗[k] Λ)} {aS : H →* RingAut (S ⊗[k] Λ)} {aT : H →* RingAut (T ⊗[k] Λ)}
  {χ : Subalgebra.center k Λ →ₐ[k] R} {ψ : Subalgebra.center k Λ →ₐ[k] S}
  {φ : Subalgebra.center k Λ →ₐ[k] T}
  (haR : ∀ h, IsCoefficientwiseContinuous fun l => (aR h).symm ((1 : R) ⊗ₜ[k] l))
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hzR : ∀ h (z : Subalgebra.center k Λ), aR h ((1 : R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  (haS : ∀ h, IsCoefficientwiseContinuous fun l => (aS h).symm ((1 : S) ⊗ₜ[k] l))
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hzS : ∀ h (z : Subalgebra.center k Λ), aS h ((1 : S) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  (haT : ∀ h, IsCoefficientwiseContinuous fun l => (aT h).symm ((1 : T) ⊗ₜ[k] l))
  (hT : ∀ h t, aT h (algebraMap T (T ⊗[k] Λ) t) = algebraMap T (T ⊗[k] Λ) t)
  (hzT : ∀ h (z : Subalgebra.center k Λ), aT h ((1 : T) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  {f : R ⟶ S} {g : S ⟶ T} {fg : R ⟶ T}
  (hf : ∀ h x, Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x))
  (hg : ∀ h x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (aS h x) =
    aT h (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))
  (hχ : f.hom.comp χ = ψ) (hψ : g.hom.comp ψ = φ)

/-- Base change between the fibers of relative strict characters is equivariant for the twisting
actions. Its lineators are those of `CommAlgCat.moduleCatBaseChangeLeftLinear`, which are the
identity on tensors. -/
@[instance_reducible]
noncomputable def characterFiberBaseChangeLeftLinear :
    letI := aR.relativeCharacterMonoidalLeftAction.{u} χ haR hR hzR
    letI := aS.relativeCharacterMonoidalLeftAction.{u} ψ haS hS hzS
    (characterFiberBaseChange f hχ).LeftLinear (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := aS.restrictScalarsMonoidalLeftAction.{u}
  letI := aR.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} χ haR hR hzR
  letI := aS.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} ψ haS hS hzS
  letI := moduleCatBaseChangeLeftLinear hR hS hf
  ObjectProperty.leftLinearLift _ _ _

/-- The lax lineators of base change between character fibers are those of base change of all
modules. -/
lemma characterFiberBaseChangeLeftLinear_μₗ_hom (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    letI := aR.relativeCharacterMonoidalLeftAction.{u} χ haR hR hzR
    letI := aS.relativeCharacterMonoidalLeftAction.{u} ψ haS hS hzS
    letI := characterFiberBaseChangeLeftLinear haR hR hzR haS hS hzS hf hχ
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    (μₗ (characterFiberBaseChange f hχ) c M).hom = μₗ (moduleCatBaseChange Λ f) c M.obj := by
  let := aR.restrictScalarsMonoidalLeftAction.{u}
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := aR.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} χ haR hR hzR
  let := aS.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} ψ haS hS hzS
  let := moduleCatBaseChangeLeftLinear hR hS hf
  -- The inclusion of the fiber of `χ` has identity lineators.
  refine (ObjectProperty.lift_μₗ_hom _
    ((relativeDiscreteCentralCharacterModules χ).ι ⋙ moduleCatBaseChange Λ f) _ c M).trans ?_
  rw [Functor.LaxLeftLinear.comp_μₗ, ObjectProperty.ι_μₗ]
  simp

/-- The oplax lineators of base change between character fibers are those of base change of all
modules. -/
lemma characterFiberBaseChangeLeftLinear_δₗ_hom (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    letI := aR.relativeCharacterMonoidalLeftAction.{u} χ haR hR hzR
    letI := aS.relativeCharacterMonoidalLeftAction.{u} ψ haS hS hzS
    letI := characterFiberBaseChangeLeftLinear haR hR hzR haS hS hzS hf hχ
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    (δₗ (characterFiberBaseChange f hχ) c M).hom = δₗ (moduleCatBaseChange Λ f) c M.obj := by
  let := aR.restrictScalarsMonoidalLeftAction.{u}
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := aR.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} χ haR hR hzR
  let := aS.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} ψ haS hS hzS
  let := moduleCatBaseChangeLeftLinear hR hS hf
  -- The inclusion of the fiber of `χ` has identity lineators.
  refine (ObjectProperty.lift_δₗ_hom _
    ((relativeDiscreteCentralCharacterModules χ).ι ⋙ moduleCatBaseChange Λ f) _ c M).trans ?_
  rw [Functor.OplaxLeftLinear.comp_δₗ, ObjectProperty.ι_δₗ]
  simp

/-- The unit comparison of base change between character fibers is equivariant. -/
lemma isLeftLinear_characterFiberBaseChangeId_hom :
    letI := aR.relativeCharacterMonoidalLeftAction.{u} χ haR hR hzR
    letI := characterFiberBaseChangeLeftLinear haR hR hzR haR hR hzR
      (semiconj_tensorProductMap_id · ·) (AlgHom.id_comp χ)
    NatTrans.IsLeftLinear (characterFiberBaseChangeId χ).hom (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear hR hR (semiconj_tensorProductMap_id · ·)
  haveI := isLeftLinear_moduleCatBaseChangeId_hom hR
  letI := aR.relativeCharacterMonoidalLeftAction.{u} χ haR hR hzR
  letI := characterFiberBaseChangeLeftLinear haR hR hzR haR hR hzR
    (semiconj_tensorProductMap_id · ·) (AlgHom.id_comp χ)
  ⟨fun c M => by
    ext1
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      characterFiberBaseChangeLeftLinear_μₗ_hom, characterFiberBaseChangeId_hom_app_hom,
      MonoidHom.relativeCharacterMonoidalLeftAction_actionHomRight_hom,
      characterFiberBaseChangeId_hom_app_hom]
    exact NatTrans.IsLeftLinear.μₗ_comp_app (moduleCatBaseChangeId Λ R).hom c M.obj⟩

/-- The composition comparison of base change between character fibers is equivariant. -/
lemma isLeftLinear_characterFiberBaseChangeComp_hom (hfg : f ≫ g = fg) :
    letI := aR.relativeCharacterMonoidalLeftAction.{u} χ haR hR hzR
    letI := aS.relativeCharacterMonoidalLeftAction.{u} ψ haS hS hzS
    letI := aT.relativeCharacterMonoidalLeftAction.{u} φ haT hT hzT
    letI := characterFiberBaseChangeLeftLinear haR hR hzR haS hS hzS hf hχ
    letI := characterFiberBaseChangeLeftLinear haS hS hzS haT hT hzT hg hψ
    letI := characterFiberBaseChangeLeftLinear haR hR hzR haT hT hzT
      (semiconj_tensorProductMap_comp hf hg hfg · ·)
      (show fg.hom.comp χ = φ by subst hfg hχ hψ; exact AlgHom.comp_assoc _ _ _)
    NatTrans.IsLeftLinear (characterFiberBaseChangeComp f g fg hfg hχ hψ).hom
      (Discrete H) :=
  have hφ : fg.hom.comp χ = φ := by subst hfg hχ hψ; exact AlgHom.comp_assoc _ _ _
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := aS.restrictScalarsMonoidalLeftAction.{u}
  letI := aT.restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear hR hS hf
  letI := moduleCatBaseChangeLeftLinear hS hT hg
  letI := moduleCatBaseChangeLeftLinear hR hT (semiconj_tensorProductMap_comp hf hg hfg · ·)
  haveI := isLeftLinear_moduleCatBaseChangeComp_hom hR hS hT hf hg fg hfg
  letI := aR.relativeCharacterMonoidalLeftAction.{u} χ haR hR hzR
  letI := aS.relativeCharacterMonoidalLeftAction.{u} ψ haS hS hzS
  letI := aT.relativeCharacterMonoidalLeftAction.{u} φ haT hT hzT
  letI := characterFiberBaseChangeLeftLinear haR hR hzR haS hS hzS hf hχ
  letI := characterFiberBaseChangeLeftLinear haS hS hzS haT hT hzT hg hψ
  letI := characterFiberBaseChangeLeftLinear haR hR hzR haT hT hzT
    (semiconj_tensorProductMap_comp hf hg hfg · ·) hφ
  ⟨fun c M => by
    ext1
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      characterFiberBaseChangeLeftLinear_μₗ_hom, Functor.LaxLeftLinear.comp_μₗ,
      ObjectProperty.FullSubcategory.comp_hom, characterFiberBaseChangeLeftLinear_μₗ_hom,
      characterFiberBaseChange_map_hom, characterFiberBaseChangeLeftLinear_μₗ_hom,
      characterFiberBaseChangeComp_hom_app_hom,
      MonoidHom.relativeCharacterMonoidalLeftAction_actionHomRight_hom,
      characterFiberBaseChangeComp_hom_app_hom]
    exact NatTrans.IsLeftLinear.μₗ_comp_app (moduleCatBaseChangeComp Λ f g fg hfg).hom c M.obj⟩

end CommAlgCat
