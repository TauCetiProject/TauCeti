/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.DualCoalgebra
public import TauCeti.Algebra.Coalgebra.Comodule.DirectLimit
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
public import TauCeti.CategoryTheory.Tannaka.Hull.Algebra

/-!
# The coalgebra of a fibre functor

Let `C` be an essentially small abelian category and `ω : C ⥤ ModuleCat K` an exact functor with
finite-dimensional values to vector spaces over a field `K`. This file constructs the coalgebra
`B = ω.ReconstructionCoalgebra` of `ω` and lifts `ω` to a functor
`ω.toReconstructionComodule : C ⥤ FGComoduleCat K B` to finite right `B`-comodules, whose
underlying vector spaces are the values of `ω`
(`CategoryTheory.Functor.toReconstructionComoduleCompForget₂Iso`).

The coalgebra is the directed colimit of finite-dimensional coalgebras indexed by the finite sets
`s` of objects of a small model of `C`. To `s` belongs the direct sum
`TauCeti.Tannaka.smallModelBiproduct C s` of the objects of `s`, the algebra
`A_s = ω.hullAlgebra (smallModelBiproduct C s)` of endomorphisms of its fibre that come from
natural endomorphisms of `ω` on its hull `⟨X_s⟩` (`CategoryTheory.Functor.hullEndAlgEquiv`), and
the dual coalgebra `A_s^∨ = TauCeti.ConvolutionDual K A_s`. For `s ⊆ t` the hull of `X_s` lies in
the hull of `X_t`; restriction of natural endomorphisms is an algebra map `A_t → A_s`
(`CategoryTheory.Functor.hullRestrict`), whose dual coalgebra map `A_s^∨ → A_t^∨` is the
transition map. These maps need not be injective.

Every object `Y` of `C` lies in some hull `⟨X_s⟩`, so `A_s` acts on `ω Y`, making `ω Y` a right
`A_s^∨`-comodule (`TauCeti.Comodule.ofAlgebraAction`) and, through the canonical map
`A_s^∨ → B`, a `B`-comodule. The resulting coaction does not depend on `s`
(`CategoryTheory.Functor.reconstructionComodule_coact`), and `ω g` is a comodule morphism for
every morphism `g`. No tensor structure on `C` is used.

## Main definitions

* `TauCeti.Tannaka.smallModelBiproduct`: the direct sum of a finite set of objects of a small
  model.
* `CategoryTheory.Functor.ReconstructionStage`: the dual coalgebra `A_s^∨` of a stage.
* `CategoryTheory.Functor.reconstructionTransition`: the transition coalgebra maps.
* `CategoryTheory.Functor.ReconstructionCoalgebra`: the coalgebra `B` of `ω`.
* `CategoryTheory.Functor.toReconstructionCoalgebra`: the canonical coalgebra maps `A_s^∨ → B`.
* `CategoryTheory.Functor.liftReconstructionCoalgebra`: the coalgebra map out of `B` induced by
  compatible coalgebra maps out of the stages, unique by
  `CategoryTheory.Functor.reconstructionCoalgebra_coalgHom_ext`.
* `CategoryTheory.Functor.reconstructionStageComodule`: the `A_s^∨`-comodule structure on `ω Y`
  for `Y` in the hull of `X_s`.
* `CategoryTheory.Functor.reconstructionComodule`: the `B`-comodule structure on `ω Y`.
* `CategoryTheory.Functor.reconstructionStage_matrixCoefficient_apply`: evaluation of stage
  coefficients as `φ (a y)`.
* `CategoryTheory.Functor.iSup_matrixCoefficientSubmodule_reconstructionComodule_eq_top`:
  fibre coefficients span `B`.
* `CategoryTheory.Functor.exists_toReconstructionCoalgebra_eq`: every element comes from a stage.
* `CategoryTheory.Functor.exists_reconstructionStage_comodule`: finite comodules descend to stages.
* `CategoryTheory.Functor.exists_le_map_comp_reconstructionStageComodule_coact_eq`: morphisms
  between fibre comodules descend to a common later stage.
* `CategoryTheory.Functor.toReconstructionComodule`: the lift of `ω` to finite `B`-comodules.
* `CategoryTheory.Functor.reconstructionCoalgebra_linearMap_ext`: linear maps out of `B` are
  determined by their values on the matrix coefficients of these comodules.
* `CategoryTheory.Functor.toReconstructionComoduleCompForget₂Iso`: its underlying vector spaces
  are the values of `ω`.
* `CategoryTheory.Functor.reconstructionFiberIso`: the same comparison, with values in
  `SemimoduleCat K`.

## References

* P. Deligne, J. S. Milne, *Tannakian categories*, Lemma 2.13 and the proof of Proposition 2.14.
* A. Huber, S. Müller-Stach, *Periods and Nori motives*, §§7.1–7.4.
-/

public section

open CategoryTheory Limits TauCeti WithConv
open scoped TensorProduct

universe w v u

namespace TauCeti.Tannaka

section SmallModel

variable (C : Type v) [Category.{w} C] [EssentiallySmall.{u} C] [Preadditive C]
  [HasFiniteBiproducts C]

/-- The direct sum of the objects of a finite set `s` of objects of the small model of `C`,
regarded as objects of `C`. -/
noncomputable abbrev smallModelBiproduct (s : Finset (SmallModel.{u} C)) : C :=
  ⨁ fun x : s ↦ (equivSmallModel C).inverse.obj x

variable {C}

/-- Every object of a finite set `s` of objects of the small model lies in the hull of
`smallModelBiproduct C s`. -/
theorem subquotientHull_smallModelBiproduct_of_mem {s : Finset (SmallModel.{u} C)}
    {x : SmallModel.{u} C} (hx : x ∈ s) :
    subquotientHull (smallModelBiproduct C s) ((equivSmallModel C).inverse.obj x) :=
  subquotientHull.of_mono (biproduct.ι (fun x : s ↦ (equivSmallModel C).inverse.obj x) ⟨x, hx⟩ ≫
    biproduct.ι (fun _ : Unit ↦ smallModelBiproduct C s) ())

/-- For `s ⊆ t`, the direct sum over `s` lies in the hull of the direct sum over `t`: it is a
direct summand. -/
theorem subquotientHull_smallModelBiproduct_of_le {s t : Finset (SmallModel.{u} C)}
    (h : s ≤ t) : subquotientHull (smallModelBiproduct C t) (smallModelBiproduct C s) := by
  classical
  let e := (Finset.equivFin s).symm
  exact (subquotientHull _).prop_of_epi
    (biproduct.whiskerEquiv e (fun _ ↦ Iso.refl _)).hom
    (subquotientHull_biproduct _ fun i ↦
      subquotientHull_smallModelBiproduct_of_mem (h (e i).property))

/-- An object `Y` of `C` lies in the hull of the direct sum over every finite set containing its
image in the small model. -/
theorem subquotientHull_smallModelBiproduct {s : Finset (SmallModel.{u} C)} {Y : C}
    (hY : (equivSmallModel C).functor.obj Y ∈ s) :
    subquotientHull (smallModelBiproduct C s) Y :=
  (subquotientHull _).prop_of_epi ((equivSmallModel C).unitIso.inv.app Y)
    (subquotientHull_smallModelBiproduct_of_mem hY)

/-- Any two objects of `C` lie in the hull of a common stage. -/
theorem exists_subquotientHull_smallModelBiproduct (Y Y' : C) :
    ∃ s : Finset (SmallModel.{u} C), subquotientHull (smallModelBiproduct C s) Y ∧
      subquotientHull (smallModelBiproduct C s) Y' := by
  classical
  exact ⟨{(equivSmallModel C).functor.obj Y, (equivSmallModel C).functor.obj Y'},
    subquotientHull_smallModelBiproduct (by simp), subquotientHull_smallModelBiproduct (by simp)⟩

end SmallModel

end TauCeti.Tannaka

namespace CategoryTheory.Functor

open TauCeti.Tannaka

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive]

/-- The dual coalgebra `A_s^∨` of the stage `s` of the coalgebra of `ω`: the convolution dual of
the algebra `ω.hullAlgebra (smallModelBiproduct C s)`. -/
@[expose] def ReconstructionStage (s : Finset (SmallModel.{u} C)) : Type u :=
  ConvolutionDual K (ω.hullAlgebra (smallModelBiproduct C s))

noncomputable instance (s : Finset (SmallModel.{u} C)) : AddCommGroup (ω.ReconstructionStage s) :=
  inferInstanceAs (AddCommGroup (ConvolutionDual K (ω.hullAlgebra (smallModelBiproduct C s))))

noncomputable instance (s : Finset (SmallModel.{u} C)) : Module K (ω.ReconstructionStage s) :=
  inferInstanceAs (Module K (ConvolutionDual K (ω.hullAlgebra (smallModelBiproduct C s))))

variable [∀ X, Module.Finite K (ω.obj X)]

/-- The stage `s` is the dual coalgebra of the finite-dimensional algebra
`ω.hullAlgebra (smallModelBiproduct C s)`. -/
noncomputable instance (s : Finset (SmallModel.{u} C)) : Coalgebra K (ω.ReconstructionStage s) :=
  inferInstanceAs (Coalgebra K (ConvolutionDual K (ω.hullAlgebra (smallModelBiproduct C s))))

/-- Every reconstruction stage is finite-dimensional. -/
noncomputable instance (s : Finset (SmallModel.{u} C)) :
    Module.Finite K (ω.ReconstructionStage s) :=
  inferInstanceAs (Module.Finite K
    (ConvolutionDual K (ω.hullAlgebra (smallModelBiproduct C s))))

variable [PreservesFiniteLimits ω] [ω.PreservesEpimorphisms]

/-- The transition map of the coalgebra of `ω` from the stage `s` to a larger stage `t`: the
dual of the restriction map `hullAlgebra X_t → hullAlgebra X_s` between the algebras of the
direct sums `X_s` and `X_t`. -/
noncomputable def reconstructionTransition (s t : Finset (SmallModel.{u} C))
    (h : s ≤ t) : ω.ReconstructionStage s →ₗc[K] ω.ReconstructionStage t :=
  ConvolutionDual.coalgMap K (ω.hullRestrict (subquotientHull_smallModelBiproduct_of_le h))

/-- A transition map evaluates a stage functional by precomposing with hull restriction. -/
@[simp]
theorem reconstructionTransition_apply_apply (s t : Finset (SmallModel.{u} C)) (h : s ≤ t)
    (φ : ω.ReconstructionStage s) (x : ω.hullAlgebra (smallModelBiproduct C t)) :
    (ω.reconstructionTransition s t h φ).ofConv x =
      φ.ofConv (ω.hullRestrict (subquotientHull_smallModelBiproduct_of_le h) x) :=
  ConvolutionDual.coalgMap_apply_apply K _ φ x

/-- The transition map from a stage to itself is the identity. -/
@[simp]
theorem reconstructionTransition_self (s : Finset (SmallModel.{u} C)) (h : s ≤ s) :
    ω.reconstructionTransition s s h = CoalgHom.id K _ := by
  simp only [reconstructionTransition, hullRestrict_self]
  exact ConvolutionDual.coalgMap_id K

/-- The transition maps compose. -/
@[simp]
theorem reconstructionTransition_comp {s t u : Finset (SmallModel.{u} C)} (hst : s ≤ t)
    (htu : t ≤ u) :
    (ω.reconstructionTransition t u htu).comp (ω.reconstructionTransition s t hst) =
      ω.reconstructionTransition s u (hst.trans htu) := by
  have := ConvolutionDual.coalgMap_comp K (ω.hullRestrict
    (subquotientHull_smallModelBiproduct_of_le hst))
    (ω.hullRestrict (subquotientHull_smallModelBiproduct_of_le htu))
  rw [hullRestrict_comp] at this
  exact this.symm

/-- The stages and transition maps form a directed system. -/
instance : DirectedSystem ω.ReconstructionStage
    fun s t h ↦ (ω.reconstructionTransition s t h : ω.ReconstructionStage s →ₗ[K] _) where
  map_self s x := by
    rw [CoalgHom.coe_linearMapOfClass, reconstructionTransition_self, CoalgHom.id_apply]
  map_map {u t s} hst htu x := by
    rw [CoalgHom.coe_linearMapOfClass, CoalgHom.coe_linearMapOfClass,
      CoalgHom.coe_linearMapOfClass, ← reconstructionTransition_comp ω hst htu,
      CoalgHom.comp_apply]

open scoped Classical in
/-- **The coalgebra of a fibre functor.** The directed colimit, over the finite sets `s` of
objects of the small model of `C`, of the dual coalgebras of the algebras
`ω.hullAlgebra (smallModelBiproduct C s)`, along `reconstructionTransition`. -/
-- The module compiler needs the underlying type to compile the inherited instances.
@[expose] def ReconstructionCoalgebra : Type u :=
  Module.DirectLimit ω.ReconstructionStage
    fun s t h ↦ (ω.reconstructionTransition s t h : ω.ReconstructionStage s →ₗ[K] _)

open scoped Classical in
noncomputable instance : AddCommGroup ω.ReconstructionCoalgebra :=
  inferInstanceAs (AddCommGroup (Module.DirectLimit ω.ReconstructionStage
    fun s t h ↦ (ω.reconstructionTransition s t h : ω.ReconstructionStage s →ₗ[K] _)))

open scoped Classical in
noncomputable instance : Module K ω.ReconstructionCoalgebra :=
  inferInstanceAs (Module K (Module.DirectLimit ω.ReconstructionStage
    fun s t h ↦ (ω.reconstructionTransition s t h : ω.ReconstructionStage s →ₗ[K] _)))

open scoped Classical in
/-- The coalgebra structure of the directed colimit of the stages
(`Module.DirectLimit.instCoalgebra`). -/
noncomputable instance : Coalgebra K ω.ReconstructionCoalgebra :=
  Module.DirectLimit.instCoalgebra (C := ω.ReconstructionStage) ω.reconstructionTransition

open scoped Classical in
/-- The canonical coalgebra map from the dual coalgebra of the stage `s` to the coalgebra of
`ω`. -/
noncomputable def toReconstructionCoalgebra (s : Finset (SmallModel.{u} C)) :
    ω.ReconstructionStage s →ₗc[K] ω.ReconstructionCoalgebra :=
  Module.DirectLimit.ofCoalgHom (C := ω.ReconstructionStage) ω.reconstructionTransition s

/-- The canonical maps are compatible with the transition maps. -/
@[simp]
theorem toReconstructionCoalgebra_comp_reconstructionTransition {s t : Finset (SmallModel.{u} C)}
    (h : s ≤ t) :
    (ω.toReconstructionCoalgebra t).comp (ω.reconstructionTransition s t h) =
      ω.toReconstructionCoalgebra s := by
  classical
  unfold toReconstructionCoalgebra
  exact Module.DirectLimit.ofCoalgHom_comp (C := ω.ReconstructionStage)
    ω.reconstructionTransition h

/-- The canonical maps are compatible with the transition maps, evaluated at an element. -/
@[simp]
theorem toReconstructionCoalgebra_reconstructionTransition_apply
    {s t : Finset (SmallModel.{u} C)} (h : s ≤ t) (x : ω.ReconstructionStage s) :
    ω.toReconstructionCoalgebra t (ω.reconstructionTransition s t h x) =
      ω.toReconstructionCoalgebra s x :=
  CoalgHom.congr_fun (ω.toReconstructionCoalgebra_comp_reconstructionTransition h) x

/-- Every element of the reconstructed coalgebra is the image of an element of a stage. -/
theorem exists_toReconstructionCoalgebra_eq (b : ω.ReconstructionCoalgebra) :
    ∃ s x, ω.toReconstructionCoalgebra s x = b := by
  classical
  obtain ⟨s, x, hx⟩ := Module.DirectLimit.exists_of b
  refine ⟨s, x, ?_⟩
  unfold toReconstructionCoalgebra
  exact (Module.DirectLimit.ofCoalgHom_apply
    (fun s t h ↦ ω.reconstructionTransition s t h) s x).trans hx

section Lift

variable {D : Type*} [AddCommMonoid D] [Module K D] [Coalgebra K D]
  (g : ∀ s, ω.ReconstructionStage s →ₗc[K] D)
  (hg : ∀ s t h, (g t).comp (ω.reconstructionTransition s t h) = g s)

open scoped Classical in
/-- **The universal property of the coalgebra of `ω`.** A family of coalgebra maps out of the
stages, compatible with the transition maps, induces a coalgebra map out of the coalgebra
of `ω` (`Module.DirectLimit.liftCoalgHom`). -/
noncomputable def liftReconstructionCoalgebra : ω.ReconstructionCoalgebra →ₗc[K] D :=
  Module.DirectLimit.liftCoalgHom (C := ω.ReconstructionStage) ω.reconstructionTransition g hg

/-- The coalgebra map induced by compatible stage maps restricts to them on each stage. -/
@[simp]
theorem liftReconstructionCoalgebra_comp_toReconstructionCoalgebra
    (s : Finset (SmallModel.{u} C)) :
    (ω.liftReconstructionCoalgebra g hg).comp (ω.toReconstructionCoalgebra s) = g s := by
  classical
  unfold liftReconstructionCoalgebra toReconstructionCoalgebra
  exact Module.DirectLimit.liftCoalgHom_comp_ofCoalgHom (C := ω.ReconstructionStage)
    ω.reconstructionTransition g hg s

/-- The coalgebra map induced by compatible stage maps, evaluated on the image of a stage. -/
@[simp]
theorem liftReconstructionCoalgebra_toReconstructionCoalgebra_apply
    (s : Finset (SmallModel.{u} C)) (x : ω.ReconstructionStage s) :
    ω.liftReconstructionCoalgebra g hg (ω.toReconstructionCoalgebra s x) = g s x :=
  CoalgHom.congr_fun (ω.liftReconstructionCoalgebra_comp_toReconstructionCoalgebra g hg s) x

/-- Coalgebra maps out of the coalgebra of `ω` agree when they agree on every stage. -/
@[ext]
theorem reconstructionCoalgebra_coalgHom_ext {φ ψ : ω.ReconstructionCoalgebra →ₗc[K] D}
    (h : ∀ s, φ.comp (ω.toReconstructionCoalgebra s) = ψ.comp (ω.toReconstructionCoalgebra s)) :
    φ = ψ := by
  classical
  unfold toReconstructionCoalgebra at h
  exact Module.DirectLimit.coalgHom_ext (C := ω.ReconstructionStage) ω.reconstructionTransition h

end Lift

/-! ### The comodules of the values of `ω` -/

/-- For `Y` in the hull of `X_s`, the right comodule over the dual coalgebra `A_s^∨` of the stage
`s` on the fibre `ω Y` defined by the action of `A_s = ω.hullAlgebra X_s`
(`CategoryTheory.Functor.hullAction`). -/
@[expose, implicit_reducible]
noncomputable def reconstructionStageComodule {s : Finset (SmallModel.{u} C)} {Y : C}
    (h : subquotientHull (smallModelBiproduct C s) Y) :
    Comodule K (ω.ReconstructionStage s) (ω.obj Y) :=
  Comodule.ofAlgebraAction (ω.hullAction h)

/-- The stage comodules are compatible with the transition maps: corestricting the comodule of
the stage `s` along the transition map to a larger stage `t` gives the comodule of `t`. -/
theorem lTensor_reconstructionTransition_comp_coact {s t : Finset (SmallModel.{u} C)}
    (hst : s ≤ t) {Y : C} (h : subquotientHull (smallModelBiproduct C s) Y)
    (h' : subquotientHull (smallModelBiproduct C t) Y) :
    (ω.reconstructionTransition s t hst).toLinearMap.lTensor (ω.obj Y) ∘ₗ
        (ω.reconstructionStageComodule h).coact = (ω.reconstructionStageComodule h').coact := by
  -- `reconstructionStageComodule h` is by definition `Comodule.ofAlgebraAction (ω.hullAction h)`.
  let := Comodule.ofAlgebraAction (ω.hullAction h)
  have hc := congrArg (·.coact) (Comodule.corestrict_ofAlgebraAction
    (ω.hullRestrict (subquotientHull_smallModelBiproduct_of_le hst)) (ω.hullAction h))
  rw [ω.hullAction_comp_hullRestrict, Comodule.corestrict_coact,
    Comodule.corestrictCoact_eq_lTensor] at hc
  exact hc

/-- A stage matrix coefficient evaluates at an algebra element by applying its action and
then the fibre functional. -/
@[simp]
theorem reconstructionStage_matrixCoefficient_apply {s : Finset (SmallModel.{u} C)} {Y : C}
    (h : subquotientHull (smallModelBiproduct C s) Y) (φ : Module.Dual K (ω.obj Y))
    (y : ω.obj Y) (a : ω.hullAlgebra (smallModelBiproduct C s)) :
    (letI := ω.reconstructionStageComodule h
     (Comodule.matrixCoefficient (C := ω.ReconstructionStage s) φ y).ofConv a) =
      φ (ω.hullAction h a y) :=
  Comodule.matrixCoefficient_ofAlgebraAction_apply (ω.hullAction h) φ y a

/-- A linear map between the fibres of two members of the hull of `X_s` is a morphism of the
stage comodules exactly when it commutes with the actions of `ω.hullAlgebra X_s`. -/
theorem map_comp_reconstructionStageComodule_coact_iff {s : Finset (SmallModel.{u} C)}
    {Y Y' : C} (h : subquotientHull (smallModelBiproduct C s) Y)
    (h' : subquotientHull (smallModelBiproduct C s) Y') (φ : ω.obj Y →ₗ[K] ω.obj Y') :
    TensorProduct.map φ LinearMap.id ∘ₗ (ω.reconstructionStageComodule h).coact =
        (ω.reconstructionStageComodule h').coact ∘ₗ φ ↔
      ∀ a, φ ∘ₗ ω.hullAction h a = ω.hullAction h' a ∘ₗ φ :=
  Comodule.map_coact_ofAlgebraAction_iff (ω.hullAction h) (ω.hullAction h') φ

/-- For a morphism `g` between members of the hull of `X_s`, the linear map `ω g` is a morphism of
the stage comodules. -/
theorem map_comp_reconstructionStageComodule_coact {s : Finset (SmallModel.{u} C)} {Y Y' : C}
    (h : subquotientHull (smallModelBiproduct C s) Y)
    (h' : subquotientHull (smallModelBiproduct C s) Y') (g : Y ⟶ Y') :
    TensorProduct.map (ω.map g).hom LinearMap.id ∘ₗ (ω.reconstructionStageComodule h).coact =
      (ω.reconstructionStageComodule h').coact ∘ₗ (ω.map g).hom :=
  (ω.map_comp_reconstructionStageComodule_coact_iff h h' (ω.map g).hom).2
    fun a ↦ LinearMap.ext fun y ↦ ω.map_hullAction_apply h h' g a y

/-- Passing from the stage `s` to a larger stage `t` does not change the `B`-coaction of the
fibre of a member `Y` of the hull of `X_s`. -/
private theorem lTensor_comp_coact_of_le {s t : Finset (SmallModel.{u} C)} (hst : s ≤ t)
    {Y : C} (h : subquotientHull (smallModelBiproduct C s) Y)
    (h' : subquotientHull (smallModelBiproduct C t) Y) :
    (ω.toReconstructionCoalgebra s).toLinearMap.lTensor (ω.obj Y) ∘ₗ
        (ω.reconstructionStageComodule h).coact =
      (ω.toReconstructionCoalgebra t).toLinearMap.lTensor (ω.obj Y) ∘ₗ
        (ω.reconstructionStageComodule h').coact := by
  let := ω.reconstructionStageComodule h
  have hc := Comodule.corestrictCoact_comp (M := ω.obj Y)
    (ω.reconstructionTransition s t hst) (ω.toReconstructionCoalgebra t)
  simp only [ω.toReconstructionCoalgebra_comp_reconstructionTransition hst,
    Comodule.corestrictCoact_eq_lTensor, Comodule.corestrict_coact,
    ω.lTensor_reconstructionTransition_comp_coact hst h h'] at hc
  exact hc

/-- The right `B`-comodule structure on the fibre `ω Y`, for the coalgebra `B` of `ω`: the
comodule `reconstructionStageComodule` of a stage `s` with `Y` in the hull of `X_s`, corestricted
along the canonical map to `B`. It does not depend on `s`
(`CategoryTheory.Functor.reconstructionComodule_coact`). -/
@[expose, implicit_reducible]
noncomputable def reconstructionComodule (Y : C) :
    Comodule K ω.ReconstructionCoalgebra (ω.obj Y) :=
  letI := ω.reconstructionStageComodule
    (subquotientHull_smallModelBiproduct (Y := Y) (Finset.mem_singleton_self _))
  Comodule.Corestrict (C := ω.ReconstructionStage {(equivSmallModel C).functor.obj Y})
    (ω.toReconstructionCoalgebra _)

/-- **Finite-piece comodules.** For every stage `s` whose hull contains `Y`, the coaction of
`ω Y` is the coaction of the comodule of the stage `s`, followed by the canonical map to `B`. -/
theorem reconstructionComodule_coact {s : Finset (SmallModel.{u} C)} {Y : C}
    (h : subquotientHull (smallModelBiproduct C s) Y) :
    (ω.reconstructionComodule Y).coact =
      (ω.toReconstructionCoalgebra s).toLinearMap.lTensor (ω.obj Y) ∘ₗ
        (ω.reconstructionStageComodule h).coact := by
  classical
  let := ω.reconstructionStageComodule
    (subquotientHull_smallModelBiproduct (Y := Y) (Finset.mem_singleton_self _))
  have hu : subquotientHull (smallModelBiproduct C ({(equivSmallModel C).functor.obj Y} ∪ s)) Y :=
    subquotientHull_le_of_mem (subquotientHull_smallModelBiproduct_of_le
      Finset.subset_union_right) _ h
  exact (Comodule.corestrictCoact_eq_lTensor _).trans
    ((lTensor_comp_coact_of_le ω Finset.subset_union_left _ hu).trans
      (lTensor_comp_coact_of_le ω Finset.subset_union_right h hu).symm)

/-- Fibre matrix coefficients are the images of the coefficients of any stage containing
the object in its hull. -/
theorem matrixCoefficient_reconstructionComodule {s : Finset (SmallModel.{u} C)} {Y : C}
    (h : subquotientHull (smallModelBiproduct C s) Y) (φ : Module.Dual K (ω.obj Y))
    (y : ω.obj Y) :
    (letI := ω.reconstructionComodule Y
     Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) φ y) =
      ω.toReconstructionCoalgebra s
        (letI := ω.reconstructionStageComodule h
         Comodule.matrixCoefficient (C := ω.ReconstructionStage s) φ y) := by
  let := ω.reconstructionStageComodule h
  exact (ω.toReconstructionCoalgebra s).matrixCoefficient_eq_of_coact_eq
    (ω.reconstructionComodule_coact h) φ y

/-- Matrix coefficients of the fibres span the reconstructed coalgebra. -/
theorem iSup_matrixCoefficientSubmodule_reconstructionComodule_eq_top :
    (⨆ Y, letI := ω.reconstructionComodule Y
      Comodule.matrixCoefficientSubmodule (R := K) (C := ω.ReconstructionCoalgebra)
        (M := ω.obj Y)) = ⊤ := by
  refine ConvolutionDual.submodule_eq_top_of_forall_ofConv_eq_zero
    (A := fun s : Finset (SmallModel.{u} C) ↦ ω.hullAlgebra (smallModelBiproduct C s))
    (fun s ↦ (ω.toReconstructionCoalgebra s).toLinearMap) ω.exists_toReconstructionCoalgebra_eq
    fun s a ha ↦ Subtype.ext (LinearMap.ext fun y ↦ ?_)
  -- `a` is killed by the coefficients of `X_s` at the stage `s`, as their images lie among the
  -- fibre coefficients; so `a` acts by zero on `ω X_s`.
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ ↦ ?_
  let := ω.reconstructionStageComodule (subquotientHull_self (X := smallModelBiproduct C s))
  have hc := ha (Comodule.matrixCoefficient (C := ω.ReconstructionStage s) φ y) <| by
    -- View the linear map out of the convolution dual as the coalgebra map out of the stage.
    change ω.toReconstructionCoalgebra s _ ∈ _
    rw [← ω.matrixCoefficient_reconstructionComodule]
    let := ω.reconstructionComodule (smallModelBiproduct C s)
    exact Submodule.mem_iSup_of_mem _
      (Comodule.matrixCoefficient_mem_submodule (C := ω.ReconstructionCoalgebra) φ y)
  rwa [ω.reconstructionStage_matrixCoefficient_apply, ω.hullAction_self] at hc

/-- A linear map from a stage fibre that commutes with the stage coactions also commutes with
the reconstructed fibre coaction and the target coaction corestricted to the reconstructed
coalgebra. -/
theorem map_comp_reconstructionComodule_coact_of_stage
    {s : Finset (SmallModel.{u} C)} {Y : C} (h : subquotientHull (smallModelBiproduct C s) Y)
    {M : Type*} [AddCommMonoid M] [Module K M] (σ : Comodule K (ω.ReconstructionStage s) M)
    {φ : ω.obj Y →ₗ[K] M}
    (hφ : TensorProduct.map φ LinearMap.id ∘ₗ (ω.reconstructionStageComodule h).coact =
      σ.coact ∘ₗ φ) :
    TensorProduct.map φ LinearMap.id ∘ₗ (ω.reconstructionComodule Y).coact =
      (ω.toReconstructionCoalgebra s).toLinearMap.lTensor M ∘ₗ σ.coact ∘ₗ φ := by
  let := ω.reconstructionStageComodule h
  let f : Comodule.Hom K (ω.ReconstructionStage s) (ω.obj Y) M := ⟨φ, hφ⟩
  -- The projection `map_coact` needs both corestricted instances in scope.
  let := Comodule.Corestrict (M := ω.obj Y) (ω.toReconstructionCoalgebra s)
  let := Comodule.Corestrict (M := M) (ω.toReconstructionCoalgebra s)
  have hf := (Comodule.corestrictHom (ω.toReconstructionCoalgebra s) f).map_coact
  simpa only [Comodule.corestrictHom_toLinearMap, Comodule.corestrict_coact,
    Comodule.corestrictCoact_eq_lTensor, ← ω.reconstructionComodule_coact h,
    LinearMap.comp_assoc] using hf

/-- For every morphism `g`, the linear map `ω g` commutes with the coactions of
`reconstructionComodule`. -/
theorem map_comp_reconstructionComodule_coact {Y Y' : C} (g : Y ⟶ Y') :
    TensorProduct.map (ω.map g).hom LinearMap.id ∘ₗ (ω.reconstructionComodule Y).coact =
      (ω.reconstructionComodule Y').coact ∘ₗ (ω.map g).hom := by
  obtain ⟨s, h, h'⟩ := exists_subquotientHull_smallModelBiproduct Y Y'
  rw [ω.reconstructionComodule_coact h', LinearMap.comp_assoc]
  exact ω.map_comp_reconstructionComodule_coact_of_stage h (ω.reconstructionStageComodule h')
    (ω.map_comp_reconstructionStageComodule_coact h h' g)

/-- A finite comodule over the coalgebra of `ω` descends to the dual coalgebra of a stage. -/
theorem exists_reconstructionStage_comodule (M : Type*) [AddCommGroup M] [Module K M]
    [σ : Comodule K ω.ReconstructionCoalgebra M] [Module.Finite K M] :
    ∃ s, ∃ σ' : Comodule K (ω.ReconstructionStage s) M,
      (ω.toReconstructionCoalgebra s).toLinearMap.lTensor M ∘ₗ σ'.coact = σ.coact := by
  classical
  have := Module.finitePresentation_of_finite K M
  -- Instance search for descent uses the underlying direct limit as the coalgebra type.
  let : Comodule K (Module.DirectLimit ω.ReconstructionStage fun s t h ↦
    (ω.reconstructionTransition s t h : ω.ReconstructionStage s →ₗ[K] _)) M := σ
  unfold toReconstructionCoalgebra
  exact Comodule.exists_comoduleFactor_ofCoalgHom (C := ω.ReconstructionStage)
    (f := ω.reconstructionTransition) (M := M)

/-- A morphism of comodules over the coalgebra of `ω` between the fibres of two members of the
hull of `X_s` is a morphism of the comodules of some larger stage. -/
theorem exists_le_map_comp_reconstructionStageComodule_coact_eq
    {s : Finset (SmallModel.{u} C)} {Y Y' : C}
    (h : subquotientHull (smallModelBiproduct C s) Y)
    (h' : subquotientHull (smallModelBiproduct C s) Y') (φ : ω.obj Y →ₗ[K] ω.obj Y')
    (hφ : TensorProduct.map φ LinearMap.id ∘ₗ (ω.reconstructionComodule Y).coact =
      (ω.reconstructionComodule Y').coact ∘ₗ φ) :
    ∃ t, ∃ hst : s ≤ t, TensorProduct.map φ LinearMap.id ∘ₗ (ω.reconstructionStageComodule
        (subquotientHull_le_of_mem (subquotientHull_smallModelBiproduct_of_le hst) _ h)).coact =
      (ω.reconstructionStageComodule (subquotientHull_le_of_mem
        (subquotientHull_smallModelBiproduct_of_le hst) _ h')).coact ∘ₗ φ := by
  classical
  -- State the instances over the underlying direct limit so descent can synthesize them.
  let B := Module.DirectLimit ω.ReconstructionStage fun s t h ↦
    (ω.reconstructionTransition s t h : ω.ReconstructionStage s →ₗ[K] _)
  let : Comodule K B (ω.obj Y) := ω.reconstructionComodule Y
  let : Comodule K B (ω.obj Y') := ω.reconstructionComodule Y'
  let g : Comodule.Hom K B (ω.obj Y) (ω.obj Y') := ⟨φ, hφ⟩
  have hc := (ω.reconstructionComodule_coact h).symm
  have hc' := (ω.reconstructionComodule_coact h').symm
  unfold toReconstructionCoalgebra at hc hc'
  obtain ⟨t, hst, ht⟩ := Comodule.Hom.exists_map_lTensor_comp_coact_eq
    (C := ω.ReconstructionStage) (f := ω.reconstructionTransition) g
    (ω.reconstructionStageComodule h) (ω.reconstructionStageComodule h') hc hc'
  refine ⟨t, hst, ?_⟩
  rw [← ω.lTensor_reconstructionTransition_comp_coact hst h,
    ← ω.lTensor_reconstructionTransition_comp_coact hst h', LinearMap.comp_assoc]
  exact ht

/-- **The lift of a fibre functor to comodules.** The functor sending `Y` to the fibre `ω Y` with
the coaction `reconstructionComodule` of the coalgebra of `ω`, and a morphism `g` to `ω g`. -/
@[expose] noncomputable def toReconstructionComodule :
    C ⥤ FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra where
  obj Y :=
    letI := ω.reconstructionComodule Y
    FGComoduleCat.of (ω.obj Y)
  map {Y Y'} g :=
    letI := ω.reconstructionComodule Y
    letI := ω.reconstructionComodule Y'
    FGComoduleCat.ofHom
      { toLinearMap := (ω.map g).hom
        map_coact := ω.map_comp_reconstructionComodule_coact g }
  -- Identities and composites of comodule morphisms act as identities and composites of
  -- functions (`TauCeti.ComoduleCat.id_apply`, `TauCeti.ComoduleCat.ofHom_comp`).
  map_id Y := by
    ext y
    simp only [FGComoduleCat.of_obj, map_id, ModuleCat.hom_id, ObjectProperty.homMk_hom,
      ComoduleCat.hom_ofHom, Comodule.Hom.coe_mk, LinearMap.id_coe, id_eq,
      ObjectProperty.FullSubcategory.id_hom]
    exact (ComoduleCat.id_apply K ω.ReconstructionCoalgebra _ y).symm
  map_comp g g' := by
    ext y
    simp [← ComoduleCat.ofHom_comp]

/-- The comodule attached to `Y` has the coaction `reconstructionComodule`. -/
theorem coact_toReconstructionComodule_obj (Y : C) :
    Comodule.coact (R := K) (C := ω.ReconstructionCoalgebra)
        (M := ω.toReconstructionComodule.obj Y) = (ω.reconstructionComodule Y).coact :=
  (rfl)

variable {ω} in
/-- Linear maps out of the coalgebra of `ω` are equal if they agree on the matrix coefficients of
the comodules attached to the objects of `C`. -/
theorem reconstructionCoalgebra_linearMap_ext {P : Type*} [AddCommMonoid P] [Module K P]
    {f g : ω.ReconstructionCoalgebra →ₗ[K] P}
    (h : ∀ (X : C) (φ : Module.Dual K (ω.toReconstructionComodule.obj X))
      (x : ω.toReconstructionComodule.obj X),
      f (Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) φ x) =
        g (Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) φ x)) : f = g := by
  refine LinearMap.eqLocus_eq_top.1 (top_le_iff.1 ?_)
  rw [← ω.iSup_matrixCoefficientSubmodule_reconstructionComodule_eq_top]
  -- `ω.toReconstructionComodule.obj X` is `FGComoduleCat.of (ω.obj X)` with the coaction
  -- `ω.reconstructionComodule X` (`coact_toReconstructionComodule_obj`), so the matrix coefficients
  -- of `h X` are by definition those of `ω.obj X` with this comodule structure.
  exact iSup_le fun X ↦
    letI := ω.reconstructionComodule X
    Comodule.matrixCoefficientSubmodule_le (h X)

/-- The comodule morphism attached to `g` acts as `ω g`. -/
@[simp]
theorem toReconstructionComodule_map_apply {Y Y' : C} (g : Y ⟶ Y')
    (y : ω.toReconstructionComodule.obj Y) :
    ω.toReconstructionComodule.map g y = (ω.map g).hom y :=
  (rfl)

/-- **The comparison of fibre functors.** The vector space underlying the comodule attached to
`Y` is `ω Y`; the components are the identity on elements. -/
noncomputable def toReconstructionComoduleCompForget₂Iso :
    ω.toReconstructionComodule ⋙
        forget₂ (FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra) (ModuleCat.{u} K) ≅ ω :=
  NatIso.ofComponents (fun _ ↦
    { hom := ModuleCat.homEquiv.symm LinearMap.id
      inv := ModuleCat.homEquiv.symm LinearMap.id })
    -- The components are identities on elements, so naturality is the equation `ω g = ω g`.
    fun _ ↦ by
      ext
      rfl

/-- The components of `toReconstructionComoduleCompForget₂Iso` are the identity on elements. -/
@[simp]
theorem toReconstructionComoduleCompForget₂Iso_hom_app_hom_apply (Y : C)
    (y : (ω.toReconstructionComodule ⋙
      forget₂ (FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra) (ModuleCat.{u} K)).obj Y) :
    dsimp% (ω.toReconstructionComoduleCompForget₂Iso.hom.app Y).hom y = y :=
  (rfl)

/-- The inverse components of `toReconstructionComoduleCompForget₂Iso` are the identity on
elements. -/
@[simp]
theorem toReconstructionComoduleCompForget₂Iso_inv_app_hom_apply (Y : C) (y : ω.obj Y) :
    dsimp% (ω.toReconstructionComoduleCompForget₂Iso.inv.app Y).hom y = y :=
  (rfl)

/-- **The comparison of fibre functors**, with values in `SemimoduleCat K`: the vector space
underlying the comodule attached to `Y` is `ω Y`, and the components are the identity on
elements. This is `toReconstructionComoduleCompForget₂Iso` read through
`ModuleCat.equivalenceSemimoduleCat`, the target of the braided forgetful functor of finite
comodules. -/
noncomputable def reconstructionFiberIso :
    ω.toReconstructionComodule ⋙
        forget₂ (FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra) (SemimoduleCat.{u} K) ≅
      ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor :=
  -- The forgetful functor to `SemimoduleCat K` is the one to `ModuleCat K` followed by
  -- `ModuleCat.equivalenceSemimoduleCat.functor`.
  isoWhiskerRight ω.toReconstructionComoduleCompForget₂Iso
    ModuleCat.equivalenceSemimoduleCat.functor

/-- The components of `reconstructionFiberIso` are the identity on elements. -/
@[simp]
theorem reconstructionFiberIso_hom_app_hom_apply (Y : C) (y : ω.obj Y) :
    dsimp% (ω.reconstructionFiberIso.hom.app Y).hom y = y :=
  (rfl)

/-- The inverse components of `reconstructionFiberIso` are the identity on elements. -/
@[simp]
theorem reconstructionFiberIso_inv_app_hom_apply (Y : C) (y : ω.obj Y) :
    dsimp% (ω.reconstructionFiberIso.inv.app Y).hom y = y :=
  (rfl)

end CategoryTheory.Functor
