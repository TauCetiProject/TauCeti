/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.Along
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.IsoChain
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.Pi

/-!
# The stack of chains of modifications of `𝒢`-bundles

Let `𝒢` be a group scheme affine over a scheme `X`; in the code it is written `G`. Let `Y` be a
scheme over `S` with a morphism `y : Y ⟶ X`, and let `U₀, …, U_{k-1}` be open subschemes of `Y`.
This file defines the stack `torsorModificationChainStack G Y y U` over `S` which classifies chains
`P₀ ⤳ P₁ ⤳ ⋯ ⤳ P_k` of `𝒢`-bundles on `Y`, where `P_j ⤳ P_{j + 1}` is an isomorphism over `U_j`. It
is a stack in groupoids for the fppf topology, and nothing is assumed about `Y` or the `U_j`.

A point over a scheme `T` over `S` consists of `𝒢`-bundles on `T ×_S Y` and isomorphisms between
their restrictions to the opens `T ×_S U_j`. Points are constructed by `TauCeti.Stack.isoChain.mk`,
and morphisms of points are described by `TauCeti.Stack.isoChain.exists_map_proj_eq_iff`.

Every `T` carries the trivial chain, all of whose bundles are trivial and all of whose modifications
are identities. An automorphism of it is a family of sections `s₀, …, s_k` of `𝒢` over `T ×_S Y`
such that `s_j` and `s_{j + 1}` agree on `T ×_S U_j`
(`torsorModificationChainStack.exists_autTrivialSection_eq_iff`).

If `Y` is the product of `S` with a curve `X` and `U_j` is the complement of the graphs of some
`S`-points of the curve, this is the stack of Hecke modifications at these points, see
`TauCeti/AlgebraicGeometry/Stack/PrincipalBundle/GlobalHecke.lean`. The corresponding stack for
vector bundles is `TauCeti.AlgebraicGeometry.modificationChainStack`.

## Main declarations

* `TauCeti.GroupScheme.torsorModificationChainStack`: the stack of chains of modifications;
* `TauCeti.GroupScheme.torsorModificationChainStack.isStack`: it is a stack for the fppf topology;
* `TauCeti.GroupScheme.torsorModificationChainStack.bundle`: the projection to the `j`-th bundle;
* `TauCeti.GroupScheme.torsorModificationChainStack.isEquivalence_bundle_app`: a chain of length
  zero is a `𝒢`-bundle;
* `TauCeti.GroupScheme.torsorModificationChainStack.trivial`: the trivial chain;
* `TauCeti.GroupScheme.torsorModificationChainStack.exists_autTrivialSection_eq_iff`: its
  automorphisms;
* `TauCeti.GroupScheme.torsorModificationChainStack.mapTrivialIso`,
  `TauCeti.GroupScheme.torsorModificationChainStack.autTrivialSection_autMulEquivOfIso_mapAut`: the
  base change of the trivial chain and of its automorphisms.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 1.2.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans MonObj

universe u

namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

noncomputable section

variable {S X : Scheme.{u}} (G : Grp (Over X)) [IsAffineHom G.X.hom] (Y : Over S) (y : Y.left ⟶ X)
  {k : ℕ} (U : Fin k → Y.left.Opens)

/-- The **stack of chains of modifications** `P₀ ⤳ P₁ ⤳ ⋯ ⤳ P_k` of `𝒢`-bundles on a scheme `Y` over
`S`, in which `P_j ⤳ P_{j + 1}` is an isomorphism over the open subscheme `U_j`. It abbreviates the
pseudofunctor of chains of objects of `torsorStackAlong G Y y` with isomorphisms between their
restrictions to the `U_j`, so the API of `Stack.isoChain` applies. -/
abbrev torsorModificationChainStack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Stack.isoChain.{u + 1, u} fun j ↦ torsorStackAlong.restrictOpens G y (U j)

namespace torsorModificationChainStack

/-! ### Base change of the trivial chain, for arbitrary pseudofunctors

The base change of the trivial chain is computed here for an arbitrary pseudofunctor `M` in place of
the stack of `𝒢`-bundles, which the kernel would otherwise unfold when it compares morphisms in the
fibres. -/

section ConstChain

universe v₁ u₁ v₂ u₂

variable {D : Type u₁} [Category.{v₁} D]
  {M : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v₂, max u₂ v₂}}
  {R : Fin k → Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v₂, max u₂ v₂}} (r : ∀ j, M ⟶ R j)
  (x : ∀ T : D, M.obj (.mk (op T)))
  (e : ∀ ⦃T T' : D⦄ (g : T' ⟶ T), (M.map g.op.toLoc).toFunctor.obj (x T) ≅ x T')

/-- The chain whose objects are all `x T` and whose isomorphisms are identities. -/
private abbrev constChain (T : D) : (Stack.isoChain.{u₂, v₂} r).obj (.mk (op T)) :=
  Stack.isoChain.mk.{u₂, v₂} (fun _ ↦ x T) fun _ ↦ Iso.refl _

/-- Isomorphisms `e g` from the pullbacks of the objects `x T` to `x T'` give isomorphisms between
the pullbacks of the constant chains and the constant chains. -/
private noncomputable def mapConstChainIso {T T' : D} (g : T' ⟶ T) :
    ((Stack.isoChain.{u₂, v₂} r).map g.op.toLoc).toFunctor.obj (constChain r x T) ≅
      constChain r x T' :=
  Stack.isoChain.objIsoMk.{u₂, v₂} (fun _ ↦ e g) fun j ↦ by
    -- The statement for the pullback functor of `R j`. The naturality isomorphisms cancel.
    have key {C C' : Type _} [Category C] [Category C'] (F : C ⥤ C') {a b : C'} {c : C}
        (n : a ≅ F.obj c) (f : a ⟶ b) : f ≫ 𝟙 b = (n.hom ≫ F.map (𝟙 c) ≫ n.inv) ≫ f := by simp
    rw [Stack.isoChain.stepIso_map_obj_hom, Stack.isoChain.stepIso_mk, Stack.isoChain.stepIso_mk]
    exact key ((R j).map g.op.toLoc).toFunctor
      ((Cat.Hom.toNatIso ((r j).naturality g.op.toLoc)).app (x T)) _

/-- `mapConstChainIso` consists of the isomorphisms `e g`. -/
private lemma proj_app_mapIso_mapConstChainIso {T T' : D} (g : T' ⟶ T) (j : Fin (k + 1)) :
    ((Stack.isoChain.proj.{u₂, v₂} r j).app (.mk (op T'))).toFunctor.mapIso
      (mapConstChainIso r x e g) = e g :=
  Iso.ext (Stack.isoChain.proj_app_map_objIsoMk_hom.{u₂, v₂} _ _ j)

/-- Under `mapConstChainIso`, the pullback of an automorphism of a constant chain acts on every
object as the pullback of the automorphism of that object. -/
private lemma mapAut_proj_app_autMulEquivOfIso {T T' : D} (g : T' ⟶ T) (j : Fin (k + 1))
    (φ : Aut (constChain r x T)) :
    Functor.mapAut _ ((Stack.isoChain.proj.{u₂, v₂} r j).app (.mk (op T'))).toFunctor
        (Aut.autMulEquivOfIso (mapConstChainIso r x e g) (Functor.mapAut _ _ φ)) =
      Aut.autMulEquivOfIso (e g) (Functor.mapAut _ (M.map g.op.toLoc).toFunctor
        (Functor.mapAut _ ((Stack.isoChain.proj.{u₂, v₂} r j).app (.mk (op T))).toFunctor φ)) := by
  refine Aut.ext (Iso.ext ?_)
  rw [Functor.mapAut_apply_asIso, Aut.autMulEquivOfIso_apply_asIso,
    Aut.autMulEquivOfIso_apply_asIso, Functor.mapIso_trans, Functor.mapIso_trans,
    Functor.mapIso_symm, proj_app_mapIso_mapConstChainIso]
  -- `proj r j` commutes with pullback along `g` by definition.
  rfl

end ConstChain

/-- The fibres of the stack of chains of modifications are groupoids. This is not an instance,
because instance search already finds it. -/
theorem isGroupoid_obj (T : LocallyDiscrete (Over S)ᵒᵖ) :
    IsGroupoid ((torsorModificationChainStack G Y y U).obj T) :=
  inferInstance

/-- **Chains of modifications of `𝒢`-bundles form an fppf stack.** This is not an instance, because
instance search already finds it. -/
theorem isStack : (torsorModificationChainStack G Y y U).IsStack (Scheme.fppfTopology.over S) :=
  inferInstance

/-- The projection of the stack of chains of modifications which sends a chain to its `j`-th
bundle. -/
abbrev bundle (j : Fin (k + 1)) : torsorModificationChainStack G Y y U ⟶ torsorStackAlong G Y y :=
  Stack.isoChain.proj.{u + 1, u} _ j

/-- **A chain of length zero is a `𝒢`-bundle.** This is not an instance, because instance search
already finds it. -/
theorem isEquivalence_bundle_app (U : Fin 0 → Y.left.Opens) (j : Fin 1)
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    ((bundle G Y y U j).app T).toFunctor.IsEquivalence :=
  inferInstance

/-- The **trivial chain** over `T`: its bundles are the trivial `𝒢`-bundle on `T ×_S Y` and its
modifications are identities. -/
-- The body is exposed so that the bundles of the trivial chain are trivial by definition.
@[expose]
def trivial (T : Over S) : (torsorModificationChainStack G Y y U).obj (.mk (op T)) :=
  Stack.isoChain.mk.{u + 1, u} (fun _ ↦ torsorStackAlong.trivial G Y y T) fun _ ↦ Iso.refl _

variable {T : Over S}

/-- The bundles of the trivial chain are trivial. -/
@[simp]
lemma bundle_app_obj_trivial (j : Fin (k + 1)) :
    ((bundle G Y y U j).app (.mk (op T))).toFunctor.obj (trivial G Y y U T) =
      torsorStackAlong.trivial G Y y T :=
  (rfl)

/-- The modifications of the trivial chain are identities. -/
@[simp]
lemma stepIso_trivial (j : Fin k) :
    Stack.isoChain.stepIso.{u + 1, u} (trivial G Y y U T) j = Iso.refl _ :=
  Stack.isoChain.stepIso_mk _ _ j

/-- The section of `𝒢` over `T ×_S Y` by which an automorphism of the trivial chain acts on the
`j`-th bundle, as a group homomorphism. The bundle is the trivial `𝒢`-bundle, and its automorphisms
are sections of `𝒢` by `torsorStackAlong.autTrivialMulEquiv`. -/
def autTrivialSection (j : Fin (k + 1)) :
    Aut (trivial G Y y U T) →* ((Over.fiberProductOver Y y).obj T ⟶ G.X) :=
  (torsorStackAlong.autTrivialMulEquiv G Y y T).toMonoidHom.comp
    (Functor.mapAut (trivial G Y y U T) ((bundle G Y y U j).app (.mk (op T))).toFunctor)

/-- The section `autTrivialSection G Y y U j φ` is the one given by the automorphism that `φ`
induces on the `j`-th bundle. -/
lemma autTrivialSection_apply (j : Fin (k + 1)) (φ : Aut (trivial G Y y U T)) :
    autTrivialSection G Y y U j φ = torsorStackAlong.autTrivialMulEquiv G Y y T
      (Functor.mapAut (trivial G Y y U T) ((bundle G Y y U j).app (.mk (op T))).toFunctor φ) :=
  (rfl)

/-- **Base change of the trivial chain.** The pullback of the trivial chain over `T` along
`g : T' ⟶ T` is the trivial chain over `T'`. On every bundle the isomorphism is
`torsorStackAlong.mapTrivialIso` (`bundle_app_mapIso_mapTrivialIso`). -/
def mapTrivialIso {T T' : Over S} (g : T' ⟶ T) :
    ((torsorModificationChainStack G Y y U).map g.op.toLoc).toFunctor.obj (trivial G Y y U T) ≅
      trivial G Y y U T' :=
  mapConstChainIso _ (torsorStackAlong.trivial G Y y)
    (@torsorStackAlong.mapTrivialIso _ _ G _ Y y) g

/-- On the `j`-th bundle, the base change of the trivial chain is that of the trivial
`𝒢`-bundle. -/
@[simp]
lemma bundle_app_mapIso_mapTrivialIso {T T' : Over S} (g : T' ⟶ T) (j : Fin (k + 1)) :
    ((bundle G Y y U j).app (.mk (op T'))).toFunctor.mapIso (mapTrivialIso G Y y U g) =
      torsorStackAlong.mapTrivialIso G Y y g :=
  proj_app_mapIso_mapConstChainIso _ (torsorStackAlong.trivial G Y y)
    (@torsorStackAlong.mapTrivialIso _ _ G _ Y y) g j

/-- **Base change of automorphisms of the trivial chain.** If an automorphism `φ` of the trivial
chain over `T` acts on the `j`-th bundle through the section `s` of `𝒢`, its pullback along
`g : T' ⟶ T` acts through the composite of `T' ×_S Y ⟶ T ×_S Y` with `s`. -/
theorem autTrivialSection_autMulEquivOfIso_mapAut {T T' : Over S} (g : T' ⟶ T) (j : Fin (k + 1))
    (φ : Aut (trivial G Y y U T)) :
    autTrivialSection G Y y U j
        (Aut.autMulEquivOfIso (mapTrivialIso G Y y U g) (Functor.mapAut _ _ φ)) =
      (Over.fiberProductOver Y y).map g ≫ autTrivialSection G Y y U j φ := by
  have h := mapAut_proj_app_autMulEquivOfIso
    (r := fun j ↦ torsorStackAlong.restrictOpens G y (U j)) (torsorStackAlong.trivial G Y y)
    (@torsorStackAlong.mapTrivialIso _ _ G _ Y y) g j φ
  -- The trivial chain is a constant chain and its `j`-th bundle is trivial, by definition.
  exact (autTrivialSection_apply G Y y U j _).trans
    ((congrArg (torsorStackAlong.autTrivialMulEquiv G Y y T') h).trans
      ((torsorStackAlong.autTrivialMulEquiv_autMulEquivOfIso_mapAut G Y y g _).trans
        (congrArg (_ ≫ ·) (autTrivialSection_apply G Y y U j φ).symm)))

variable {G Y y U}

/-- An automorphism of the trivial chain acts on the `j`-th bundle through the section `s` if and
only if it induces the automorphism of the trivial `𝒢`-bundle given by `s`. -/
lemma autTrivialSection_eq_iff {j : Fin (k + 1)} {φ : Aut (trivial G Y y U T)}
    {s : (Over.fiberProductOver Y y).obj T ⟶ G.X} :
    autTrivialSection G Y y U j φ = s ↔
      ((bundle G Y y U j).app (.mk (op T))).toFunctor.map φ.asIso.hom =
        ((torsorStackAlong.autTrivialMulEquiv G Y y T).symm s).asIso.hom := by
  refine (torsorStackAlong.autTrivialMulEquiv G Y y T).eq_symm_apply.symm.trans ?_
  rw [Aut.ext_iff, Iso.ext_iff]
  -- The isomorphism underlying the image of `φ` under `Functor.mapAut` is the image of `φ`.
  rfl

/-- An automorphism of the trivial chain is determined by the sections of `𝒢` through which it acts
on the bundles. -/
lemma aut_trivial_ext {φ ψ : Aut (trivial G Y y U T)}
    (h : ∀ j, autTrivialSection G Y y U j φ = autTrivialSection G Y y U j ψ) : φ = ψ :=
  Aut.ext <| Iso.ext <| Stack.isoChain.obj_hom_ext.{u + 1, u} fun j ↦
    (autTrivialSection_eq_iff.mp (h j)).trans (autTrivialSection_eq_iff.mp rfl).symm

/-- **The automorphisms of the trivial chain.** Sections `s₀, …, s_k` of `𝒢` over `T ×_S Y` come
from an automorphism of the trivial chain if and only if `s_j` and `s_{j + 1}` agree on `T ×_S U_j`
for every `j`. -/
theorem exists_autTrivialSection_eq_iff
    (s : Fin (k + 1) → ((Over.fiberProductOver Y y).obj T ⟶ G.X)) :
    (∃ φ : Aut (trivial G Y y U T), ∀ j, autTrivialSection G Y y U j φ = s j) ↔
      ∀ j : Fin k, (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T ≫ s j.castSucc =
        (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T ≫ s j.succ := by
  let e := torsorStackAlong.autTrivialMulEquiv G Y y T
  have h := Stack.isoChain.exists_map_proj_eq_iff.{u + 1, u} (x := trivial G Y y U T)
    (y := trivial G Y y U T) fun j ↦ (e.symm (s j)).asIso.hom
  simp only [autTrivialSection_eq_iff]
  refine Iff.trans ?_ (h.trans (forall_congr' fun j ↦ ?_))
  · exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.asIso.hom, hφ⟩,
      fun ⟨g, hg⟩ ↦ ⟨.of (@asIso _ _ _ _ g (IsGroupoid.all_isIso g)), hg⟩⟩
  · have hj := torsorStackAlong.pullback_app_map_asIso_hom_eq_iff G
      (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j)))
      (e.symm (s j.castSucc)) (e.symm (s j.succ))
    rw [e.apply_symm_apply, e.apply_symm_apply] at hj
    rw [stepIso_trivial]
    -- The modifications of the trivial chain are identities.
    exact (Iff.of_eq (congrArg₂ Eq (Category.comp_id _) (Category.id_comp _))).trans hj

end torsorModificationChainStack

end

end TauCeti.GroupScheme
