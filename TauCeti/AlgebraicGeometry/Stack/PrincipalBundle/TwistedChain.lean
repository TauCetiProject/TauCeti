/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.ModificationChain
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Chains of modifications of `𝒢`-bundles with a twisted identification of their ends

Let `𝒢` be a group scheme affine over a scheme `X`; in the code it is written `G`. Let `Y` be a
scheme over `S` with a morphism `y : Y ⟶ X`, let `U₀, …, U_{k-1}` be open subschemes of `Y`, and let
`β_T` be endomorphisms of `T ×_S Y` over `X` that are natural in the scheme `T` over `S`. This file
defines the stack `twistedChainStack G Y y U β` over `S`. It classifies chains of modifications
`P₀ ⤳ P₁ ⤳ ⋯ ⤳ P_k` of `𝒢`-bundles on `Y`, as in `torsorModificationChainStack`, together with an
isomorphism `β^* P₀ ≅ P_k`. It is a stack in groupoids for the fppf topology.

The case of interest is that `Y` is the product of `S` with a scheme `X` over a finite field and
`β_T` is the partial Frobenius `Frob_T × id_X`. Then these are global `𝒢`-shtukas, see
`TauCeti/AlgebraicGeometry/Shtuka/Global/Stack/PrincipalBundle.lean`. The results here use nothing
about `β`.

Every `T` carries the trivial point, given by the trivial chain and the identification of `β_T^*` of
the trivial bundle with the trivial bundle. Its automorphisms are families of sections `s₀, …, s_k`
of `𝒢` over `T ×_S Y` such that `s_j` and `s_{j + 1}` agree on `T ×_S U_j` and `s_k` is the
composite of `β_T` with `s₀`. If every `T ×_S U_j` is scheme-theoretically dense in `T ×_S Y`, all
the `s_j` are equal, and the automorphism group is the group of sections of `𝒢` that are fixed by
`β_T`.

## Main declarations

* `TauCeti.GroupScheme.twistedChainStack`: the stack of chains with an isomorphism `β^* P₀ ≅ P_k`;
* `TauCeti.GroupScheme.twistedChainStack.isStack`: it is a stack for the fppf topology;
* `TauCeti.GroupScheme.twistedChainStack.chain`, `TauCeti.GroupScheme.twistedChainStack.bundle`: the
  projections to the chain and to its bundles;
* `TauCeti.GroupScheme.twistedChainStack.twistIso`: the universal isomorphism `β^* P₀ ≅ P_k`;
* `TauCeti.GroupScheme.twistedChainStack.trivial`: the trivial point;
* `TauCeti.GroupScheme.twistedChainStack.exists_autTrivialSection_eq_iff`,
  `TauCeti.GroupScheme.twistedChainStack.autTrivialMulEquiv`: its automorphisms;
* `TauCeti.GroupScheme.twistedChainStack.mapTrivialIso`,
  `TauCeti.GroupScheme.twistedChainStack.autTrivialSection_autMulEquivOfIso_mapAut`,
  `TauCeti.GroupScheme.twistedChainStack.coe_autTrivialMulEquiv_autMulEquivOfIso_mapAut`: the base
  change of the trivial point and of its automorphisms.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans MonObj

universe u

namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

noncomputable section

variable {S X : Scheme.{u}} (G : Grp (Over X)) [IsAffineHom G.X.hom] (Y : Over S) (y : Y.left ⟶ X)
  {k : ℕ} (U : Fin k → Y.left.Opens) (β : Over.fiberProductOver Y y ⟶ Over.fiberProductOver Y y)

/-- The **stack of twisted chains**. It classifies chains of modifications `P₀ ⤳ P₁ ⤳ ⋯ ⤳ P_k` of
`𝒢`-bundles on a scheme `Y` over `S`, in which `P_j ⤳ P_{j + 1}` is an isomorphism over the open
subscheme `U_j`, with an isomorphism `β^* P₀ ≅ P_k`. Here `β_T` are endomorphisms of `T ×_S Y` over
`X`, natural in the scheme `T` over `S`. It abbreviates an iso-inserter, so the API of
`Stack.isoInserter` applies. -/
abbrev twistedChainStack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Stack.isoInserter.{u + 1, u}
    (torsorModificationChainStack.bundle G Y y U 0 ≫ torsorStackAlong.pullback G β)
    (torsorModificationChainStack.bundle G Y y U (Fin.last k))

namespace twistedChainStack

/-! ### Base change of the trivial point, for arbitrary pseudofunctors

As for the trivial chain, the base change of the trivial point is computed for an arbitrary
pseudofunctor `M` in place of the stack of `𝒢`-bundles. -/

section ConstTwistedChain

universe v₁ u₁ v₂ u₂

variable {D : Type u₁} [Category.{v₁} D]
  {M : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v₂, max u₂ v₂}}
  {R : Fin k → Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v₂, max u₂ v₂}} {r : ∀ j, M ⟶ R j}
  {θ : M ⟶ M} {x : ∀ T : D, M.obj (.mk (op T))}
  {e : ∀ ⦃T T' : D⦄ (g : T' ⟶ T), (M.map g.op.toLoc).toFunctor.obj (x T) ≅ x T'}
  (c : ∀ T : D, (θ.app (.mk (op T))).toFunctor.obj (x T) ≅ x T)
  (hc : ∀ ⦃T T' : D⦄ (g : T' ⟶ T), (θ.app (.mk (op T'))).toFunctor.map (e g).hom ≫ (c T').hom =
    (θ.naturality g.op.toLoc).hom.toNatTrans.app (x T) ≫
      (M.map g.op.toLoc).toFunctor.map (c T).hom ≫ (e g).hom)

/-- The chain whose objects are all `x T` and whose isomorphisms are identities, with the
isomorphism `c T` between its first object, twisted by `θ`, and its last object. -/
private abbrev constTwistedChain (T : D) :
    (Stack.isoInserter.{u₂, v₂} (Stack.isoChain.proj.{u₂, v₂} r 0 ≫ θ)
      (Stack.isoChain.proj.{u₂, v₂} r (Fin.last k))).obj (.mk (op T)) :=
  Stack.isoInserter.mk.{u₂, v₂} (Stack.isoChain.mk.{u₂, v₂} (fun _ ↦ x T) fun _ ↦ Iso.refl _) (c T)

variable (i : ∀ ⦃T T' : D⦄ (g : T' ⟶ T),
    ((Stack.isoChain.{u₂, v₂} r).map g.op.toLoc).toFunctor.obj
      (Stack.isoChain.mk.{u₂, v₂} (fun _ ↦ x T) fun _ ↦ Iso.refl _) ≅
        Stack.isoChain.mk.{u₂, v₂} (fun _ ↦ x T') fun _ ↦ Iso.refl _)
  (hi : ∀ ⦃T T' : D⦄ (g : T' ⟶ T) (j : Fin (k + 1)),
    ((Stack.isoChain.proj.{u₂, v₂} r j).app (.mk (op T'))).toFunctor.mapIso (i g) = e g)

include hc hi in
/-- Let `e g` be isomorphisms from the pullbacks of the objects `x T` to `x T'`, and `i g` the
isomorphisms of constant chains that they give. If the isomorphisms `c T` are compatible with the
`e g`, the `i g` give isomorphisms between the pullbacks of the constant twisted chains and the
constant twisted chains. -/
private noncomputable def mapConstTwistedChainIso {T T' : D} (g : T' ⟶ T) :
    ((Stack.isoInserter.{u₂, v₂} (Stack.isoChain.proj.{u₂, v₂} r 0 ≫ θ)
      (Stack.isoChain.proj.{u₂, v₂} r (Fin.last k))).map g.op.toLoc).toFunctor.obj
        (constTwistedChain c T) ≅ constTwistedChain c T' :=
  Stack.isoInserter.objIsoMk.{u₂, v₂} (i g) (by
    have h₀ : ((Stack.isoChain.proj.{u₂, v₂} r 0).app (.mk (op T'))).toFunctor.map (i g).hom =
      (e g).hom := congrArg Iso.hom (hi g 0)
    have h₁ : ((Stack.isoChain.proj.{u₂, v₂} r (Fin.last k)).app (.mk (op T'))).toFunctor.map
      (i g).hom = (e g).hom := congrArg Iso.hom (hi g _)
    have hs (T : D) : Stack.isoInserter.structureIso.{u₂, v₂} (constTwistedChain (r := r) c T) =
      c T := Stack.isoInserter.structureIso_mk _ _
    -- The compatibility `hc`, with the identities that the naturality isomorphisms of the
    -- projections contribute.
    have key {A B : Type _} [Category A] [Category B] (F : A ⥤ B) {a a' : A} {b₁ b₂ b₃ : B}
        {p : a ⟶ a'} {w : F.obj a' ⟶ b₃} {n : F.obj a ⟶ b₁} {m : b₁ ⟶ b₂} {q : b₂ ⟶ b₃}
        (h : F.map p ≫ w = n ≫ m ≫ q) : F.map p ≫ w = ((F.map (𝟙 a) ≫ n) ≫ m ≫ 𝟙 _) ≫ q := by
      simp [h]
    rw [Stack.isoInserter.structureIso_map_obj_hom,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Stack.isoChain.proj_naturality_hom_app, Stack.isoChain.proj_naturality_inv_app, hs, hs]
    exact (congrArg ((θ.app _).toFunctor.map · ≫ _) h₀).trans
      ((key _ (hc g)).trans (congrArg (_ ≫ ·) h₁.symm)))

/-- The isomorphism of chains underlying `mapConstTwistedChainIso` is `i g`. -/
private lemma forget_app_mapIso_mapConstTwistedChainIso {T T' : D} (g : T' ⟶ T) :
    ((Stack.isoInserter.forget.{u₂, v₂} _ _).app (.mk (op T'))).toFunctor.mapIso
      (mapConstTwistedChainIso c hc i hi g) = i g :=
  Iso.ext (Stack.isoInserter.forget_app_map_objIsoMk_hom.{u₂, v₂} _ _)

/-- On the `j`-th object, `mapConstTwistedChainIso` is `e g`. -/
private lemma proj_app_mapIso_mapConstTwistedChainIso {T T' : D} (g : T' ⟶ T) (j : Fin (k + 1)) :
    ((Stack.isoInserter.forget.{u₂, v₂} _ _ ≫ Stack.isoChain.proj.{u₂, v₂} r j).app
      (.mk (op T'))).toFunctor.mapIso (mapConstTwistedChainIso c hc i hi g) = e g :=
  (congrArg ((Stack.isoChain.proj.{u₂, v₂} r j).app (.mk (op T'))).toFunctor.mapIso
    (forget_app_mapIso_mapConstTwistedChainIso c hc i hi g)).trans (hi g j)

/-- Under `mapConstTwistedChainIso`, the pullback of an automorphism of a constant twisted chain
acts on the underlying chain as the pullback of the automorphism of that chain. -/
private lemma mapAut_forget_app_autMulEquivOfIso {T T' : D} (g : T' ⟶ T)
    (φ : Aut (constTwistedChain (r := r) c T)) :
    Functor.mapAut _ ((Stack.isoInserter.forget.{u₂, v₂} _ _).app (.mk (op T'))).toFunctor
        (Aut.autMulEquivOfIso (mapConstTwistedChainIso c hc i hi g) (Functor.mapAut _ _ φ)) =
      Aut.autMulEquivOfIso (i g)
        (Functor.mapAut _ ((Stack.isoChain.{u₂, v₂} r).map g.op.toLoc).toFunctor
          (Functor.mapAut _ ((Stack.isoInserter.forget.{u₂, v₂} _ _).app (.mk (op T))).toFunctor
            φ)) := by
  refine Aut.ext (Iso.ext ?_)
  rw [Functor.mapAut_apply_asIso, Aut.autMulEquivOfIso_apply_asIso,
    Aut.autMulEquivOfIso_apply_asIso, Functor.mapIso_trans, Functor.mapIso_trans,
    Functor.mapIso_symm, forget_app_mapIso_mapConstTwistedChainIso]
  -- `forget` commutes with pullback along `g` by definition.
  rfl

end ConstTwistedChain

/-- The fibres of the stack of twisted chains are groupoids. This is not an instance, because
instance search already finds it. -/
theorem isGroupoid_obj (T : LocallyDiscrete (Over S)ᵒᵖ) :
    IsGroupoid ((twistedChainStack G Y y U β).obj T) :=
  inferInstance

/-- **Twisted chains of `𝒢`-bundles form an fppf stack.** This is not an instance, because instance
search already finds it. -/
theorem isStack : (twistedChainStack G Y y U β).IsStack (Scheme.fppfTopology.over S) :=
  inferInstance

/-- The projection to the stack of chains of modifications, which forgets the isomorphism
`β^* P₀ ≅ P_k`. -/
abbrev chain : twistedChainStack G Y y U β ⟶ torsorModificationChainStack G Y y U :=
  Stack.isoInserter.forget.{u + 1, u} _ _

/-- The projection to the stack of `𝒢`-bundles on `Y`, which sends a twisted chain to its `j`-th
bundle. -/
abbrev bundle (j : Fin (k + 1)) : twistedChainStack G Y y U β ⟶ torsorStackAlong G Y y :=
  chain G Y y U β ≫ torsorModificationChainStack.bundle G Y y U j

/-- The universal isomorphism `β^* P₀ ≅ P_k` between the twist of the first bundle and the last
bundle. -/
def twistIso :
    bundle G Y y U β 0 ≫ torsorStackAlong.pullback G β ≅ bundle G Y y U β (Fin.last k) :=
  α_ _ _ _ ≪≫ Stack.isoInserter.iso.{u + 1, u} _ _

/-- On points `twistIso` is the structure isomorphism of the iso-inserter. -/
@[simp]
theorem twistIso_hom_as_app_toNatTrans_app (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (twistedChainStack G Y y U β).obj T) :
    ((twistIso G Y y U β).hom.as.app T).toNatTrans.app z =
      (Stack.isoInserter.structureIso.{u + 1, u} z).hom :=
  -- The associator has identities as components, by definition.
  (Category.id_comp _).trans (Stack.isoInserter.iso_hom_as_app_toNatTrans_app z)

/-- On points the inverse of `twistIso` is the inverse of the structure isomorphism of the
iso-inserter. -/
@[simp]
theorem twistIso_inv_as_app_toNatTrans_app (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (twistedChainStack G Y y U β).obj T) :
    ((twistIso G Y y U β).inv.as.app T).toNatTrans.app z =
      (Stack.isoInserter.structureIso.{u + 1, u} z).inv :=
  -- The associator has identities as components, by definition.
  (Category.comp_id _).trans (Stack.isoInserter.iso_inv_as_app_toNatTrans_app z)

/-! ### The trivial point and its automorphisms -/

/-- The **trivial point** of the stack of twisted chains over `T`: the trivial chain, with the
identification of `β_T^*` of the trivial `𝒢`-bundle with the trivial `𝒢`-bundle. -/
-- The body is exposed so that the chain of the trivial point is the trivial chain by definition.
@[expose]
def trivial (T : Over S) : (twistedChainStack G Y y U β).obj (.mk (op T)) :=
  Stack.isoInserter.mk.{u + 1, u} (torsorModificationChainStack.trivial G Y y U T)
    (torsorStackAlong.pullbackTrivialIso G β T)

variable (T : Over S)

/-- The chain of the trivial point is the trivial chain. -/
@[simp]
lemma chain_app_obj_trivial :
    ((chain G Y y U β).app (.mk (op T))).toFunctor.obj (trivial G Y y U β T) =
      torsorModificationChainStack.trivial G Y y U T :=
  (rfl)

/-- The isomorphism `β_T^* P₀ ≅ P_k` of the trivial point is
`torsorStackAlong.pullbackTrivialIso`. -/
@[simp]
lemma structureIso_trivial :
    Stack.isoInserter.structureIso.{u + 1, u} (trivial G Y y U β T) =
      torsorStackAlong.pullbackTrivialIso G β T :=
  Stack.isoInserter.structureIso_mk _ _

variable {T}

/-- The section of `𝒢` over `T ×_S Y` by which an automorphism of the trivial point acts on the
`j`-th bundle, as a group homomorphism. -/
def autTrivialSection (j : Fin (k + 1)) :
    Aut (trivial G Y y U β T) →* ((Over.fiberProductOver Y y).obj T ⟶ G.X) :=
  (torsorModificationChainStack.autTrivialSection G Y y U j).comp
    (Functor.mapAut (trivial G Y y U β T) ((chain G Y y U β).app (.mk (op T))).toFunctor)

/-- The section `autTrivialSection G Y y U β j φ` is the one given by the automorphism of the
trivial chain that underlies `φ`. -/
lemma autTrivialSection_apply (j : Fin (k + 1)) (φ : Aut (trivial G Y y U β T)) :
    autTrivialSection G Y y U β j φ = torsorModificationChainStack.autTrivialSection G Y y U j
      (Functor.mapAut (trivial G Y y U β T) ((chain G Y y U β).app (.mk (op T))).toFunctor φ) :=
  (rfl)

/-- **Base change of the trivial point.** The pullback of the trivial point over `T` along
`g : T' ⟶ T` is the trivial point over `T'`. On every bundle the isomorphism is
`torsorStackAlong.mapTrivialIso` (`bundle_app_mapIso_mapTrivialIso`). -/
def mapTrivialIso {T T' : Over S} (g : T' ⟶ T) :
    ((twistedChainStack G Y y U β).map g.op.toLoc).toFunctor.obj (trivial G Y y U β T) ≅
      trivial G Y y U β T' :=
  -- The trivial point is a constant twisted chain, by definition.
  mapConstTwistedChainIso (torsorStackAlong.pullbackTrivialIso G β)
    (fun _ _ g ↦ torsorStackAlong.pullback_app_map_mapTrivialIso_hom_comp_pullbackTrivialIso_hom
      G β g)
    (@torsorModificationChainStack.mapTrivialIso _ _ G _ Y y _ U)
    (fun _ _ g j ↦ torsorModificationChainStack.bundle_app_mapIso_mapTrivialIso G Y y U g j) g

-- This is not a `simp` lemma, because `simp` rewrites the component of the composite `bundle`
-- first.
/-- On the `j`-th bundle, the base change of the trivial point is that of the trivial
`𝒢`-bundle. -/
lemma bundle_app_mapIso_mapTrivialIso {T T' : Over S} (g : T' ⟶ T) (j : Fin (k + 1)) :
    ((bundle G Y y U β j).app (.mk (op T'))).toFunctor.mapIso (mapTrivialIso G Y y U β g) =
      torsorStackAlong.mapTrivialIso G Y y g := by
  have h := proj_app_mapIso_mapConstTwistedChainIso (torsorStackAlong.pullbackTrivialIso G β)
    (fun _ _ g ↦ torsorStackAlong.pullback_app_map_mapTrivialIso_hom_comp_pullbackTrivialIso_hom
      G β g)
    (@torsorModificationChainStack.mapTrivialIso _ _ G _ Y y _ U)
    (fun _ _ g j ↦ torsorModificationChainStack.bundle_app_mapIso_mapTrivialIso G Y y U g j) g j
  -- As for `mapTrivialIso`, the trivial point is a constant twisted chain by definition.
  exact h

/-- **Base change of automorphisms of the trivial point.** If an automorphism `φ` of the trivial
point over `T` acts on the `j`-th bundle through the section `s` of `𝒢`, its pullback along
`g : T' ⟶ T` acts through the composite of `T' ×_S Y ⟶ T ×_S Y` with `s`. -/
theorem autTrivialSection_autMulEquivOfIso_mapAut {T T' : Over S} (g : T' ⟶ T) (j : Fin (k + 1))
    (φ : Aut (trivial G Y y U β T)) :
    autTrivialSection G Y y U β j
        (Aut.autMulEquivOfIso (mapTrivialIso G Y y U β g) (Functor.mapAut _ _ φ)) =
      (Over.fiberProductOver Y y).map g ≫ autTrivialSection G Y y U β j φ := by
  have h := mapAut_forget_app_autMulEquivOfIso (torsorStackAlong.pullbackTrivialIso G β)
    (fun _ _ g ↦ torsorStackAlong.pullback_app_map_mapTrivialIso_hom_comp_pullbackTrivialIso_hom
      G β g)
    (@torsorModificationChainStack.mapTrivialIso _ _ G _ Y y _ U)
    (fun _ _ g j ↦ torsorModificationChainStack.bundle_app_mapIso_mapTrivialIso G Y y U g j) g φ
  -- As above, the trivial point is a constant twisted chain by definition.
  exact (autTrivialSection_apply G Y y U β j _).trans
    ((congrArg (torsorModificationChainStack.autTrivialSection G Y y U j) h).trans
      ((torsorModificationChainStack.autTrivialSection_autMulEquivOfIso_mapAut G Y y U g j _).trans
        (congrArg (_ ≫ ·) (autTrivialSection_apply G Y y U β j φ).symm)))

variable {G Y y U β}

/-- An automorphism of the trivial point is determined by the sections of `𝒢` through which it acts
on the bundles. -/
lemma aut_trivial_ext {φ ψ : Aut (trivial G Y y U β T)}
    (hs : ∀ j, autTrivialSection G Y y U β j φ = autTrivialSection G Y y U β j ψ) : φ = ψ :=
  Aut.ext <| Iso.ext <| ((chain G Y y U β).app (.mk (op T))).toFunctor.map_injective <|
    congrArg (fun φ ↦ φ.asIso.hom) (torsorModificationChainStack.aut_trivial_ext hs)

/-- **The automorphisms of the trivial point.** Sections `s₀, …, s_k` of `𝒢` over `T ×_S Y` come
from an automorphism of the trivial point if and only if `s_j` and `s_{j + 1}` agree on `T ×_S U_j`
for every `j` and `s_k` is the composite of `β_T` with `s₀`. -/
theorem exists_autTrivialSection_eq_iff
    (s : Fin (k + 1) → ((Over.fiberProductOver Y y).obj T ⟶ G.X)) :
    (∃ φ : Aut (trivial G Y y U β T), ∀ j, autTrivialSection G Y y U β j φ = s j) ↔
      (∀ j : Fin k, (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T ≫ s j.castSucc =
        (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T ≫ s j.succ) ∧
      β.app T ≫ s 0 = s (Fin.last k) := by
  rw [← torsorModificationChainStack.exists_autTrivialSection_eq_iff]
  -- An automorphism of the trivial chain is compatible with `β` if and only if its first and its
  -- last section are.
  have key (ψ : Aut (torsorModificationChainStack.trivial G Y y U T)) :
      (∃ φ : Aut (trivial G Y y U β T), Functor.mapAut (trivial G Y y U β T)
        ((chain G Y y U β).app (.mk (op T))).toFunctor φ = ψ) ↔
      β.app T ≫ torsorModificationChainStack.autTrivialSection G Y y U 0 ψ =
        torsorModificationChainStack.autTrivialSection G Y y U (Fin.last k) ψ := by
    rw [torsorModificationChainStack.autTrivialSection_apply,
      torsorModificationChainStack.autTrivialSection_apply]
    refine Iff.trans ?_ (torsorStackAlong.pullback_app_map_comp_pullbackTrivialIso_hom_eq_iff
      G β _ _)
    have H := Stack.isoInserter.exists_map_forget_eq_iff.{u + 1, u}
      (k := trivial G Y y U β T) (l := trivial G Y y U β T) ψ.asIso.hom
    rw [structureIso_trivial] at H
    refine Iff.trans ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.asIso.hom, congrArg (fun φ ↦ φ.asIso.hom) hφ⟩, ?_⟩ H
    exact fun ⟨g, hg⟩ ↦ ⟨.of (@asIso _ _ _ _ g (IsGroupoid.all_isIso g)), Aut.ext (Iso.ext hg)⟩
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨⟨_, hφ⟩, ?_⟩
    rw [← hφ, ← hφ]
    exact (key _).mp ⟨φ, rfl⟩
  · rintro ⟨⟨ψ, hψ⟩, h₀⟩
    rw [← hψ, ← hψ] at h₀
    obtain ⟨φ, rfl⟩ := (key ψ).mpr h₀
    exact ⟨φ, hψ⟩

variable (G β) in
/-- The group of sections of `𝒢` over `T ×_S Y` that are fixed by precomposition with the
endomorphism `β_T` of `T ×_S Y`. -/
def fixedSections (T : Over S) : Subgroup ((Over.fiberProductOver Y y).obj T ⟶ G.X) :=
  ((yonedaGrpObj G.X).map (β.app T).op).hom.eqLocus (.id _)

omit [IsAffineHom G.X.hom] in
/-- A section `s` belongs to `fixedSections G β T` if and only if `β_T ≫ s = s`. -/
@[simp]
lemma mem_fixedSections_iff {s : (Over.fiberProductOver Y y).obj T ⟶ G.X} :
    s ∈ fixedSections G β T ↔ β.app T ≫ s = s :=
  -- The group of points `yonedaGrpObj G.X` acts on morphisms by precomposition, by definition.
  Iff.rfl

variable (hU : ∀ j, IsSchemeTheoreticallyDominant
  ((Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T).left)

include hU

/-- If every `T ×_S U_j` is scheme-theoretically dense in `T ×_S Y`, an automorphism of the trivial
point acts on all bundles through the same section of `𝒢`. -/
lemma autTrivialSection_eq_of_isSchemeTheoreticallyDominant (i j : Fin (k + 1)) :
    autTrivialSection G Y y U β (T := T) i = autTrivialSection G Y y U β j := by
  ext φ : 1
  have hφ := ((exists_autTrivialSection_eq_iff _).mp ⟨φ, fun j ↦ rfl⟩).1
  have key (j) : autTrivialSection G Y y U β j φ = autTrivialSection G Y y U β 0 φ := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have := hU j
      rw [← ih]
      exact (Over.OverMorphism.ext (ext_of_isSchemeTheoreticallyDominant _ G.X.hom
        ((Over.w _).trans (Over.w _).symm) (congrArg Over.Hom.left (hφ j)))).symm
  rw [key i, key j]

/-- **The automorphism group of the trivial point.** If every `T ×_S U_j` is scheme-theoretically
dense in `T ×_S Y`, it is the group of sections of `𝒢` over `T ×_S Y` that are fixed by `β_T`. -/
def autTrivialMulEquiv : Aut (trivial G Y y U β T) ≃* fixedSections G β T :=
  MulEquiv.ofBijective ((autTrivialSection G Y y U β 0).codRestrict _ fun φ ↦ by
      rw [mem_fixedSections_iff, ((exists_autTrivialSection_eq_iff _).mp ⟨φ, fun j ↦ rfl⟩).2,
        autTrivialSection_eq_of_isSchemeTheoreticallyDominant hU])
    ⟨fun φ ψ hφ ↦ aut_trivial_ext fun j ↦ by
        rw [autTrivialSection_eq_of_isSchemeTheoreticallyDominant hU j 0]
        exact congrArg Subtype.val hφ,
      fun s ↦ by
        obtain ⟨φ, hφ⟩ := (exists_autTrivialSection_eq_iff (U := U) fun _ ↦ s.val).mpr
          ⟨fun _ ↦ rfl, mem_fixedSections_iff.mp s.property⟩
        exact ⟨φ, Subtype.ext (hφ 0)⟩⟩

/-- The section corresponding to an automorphism of the trivial point is the one through which it
acts on any of the bundles. -/
lemma coe_autTrivialMulEquiv_apply (φ : Aut (trivial G Y y U β T)) (j : Fin (k + 1)) :
    (autTrivialMulEquiv hU φ : (Over.fiberProductOver Y y).obj T ⟶ G.X) =
      autTrivialSection G Y y U β j φ :=
  congr($(autTrivialSection_eq_of_isSchemeTheoreticallyDominant hU 0 j) φ)

-- This is not a `simp` lemma, because `simp` unfolds the object `(Over.fiberProductOver Y y).obj T`
-- in the type of its left-hand side, so that the `simpNF` linter rejects it.
/-- The automorphism of the trivial point corresponding to a fixed section `s` acts on every bundle
through `s`. -/
lemma autTrivialSection_autTrivialMulEquiv_symm_apply (s : fixedSections G β T)
    (j : Fin (k + 1)) :
    autTrivialSection G Y y U β j ((autTrivialMulEquiv hU).symm s) = s := by
  rw [← coe_autTrivialMulEquiv_apply hU, MulEquiv.apply_symm_apply]

/-- **Base change of the automorphism group of the trivial point.** Let every `T ×_S U_j` be
scheme-theoretically dense in `T ×_S Y`, and likewise for `T'`. The fixed section of `𝒢` given by
the pullback along `g : T' ⟶ T` of an automorphism `φ` of the trivial point is the composite of
`T' ×_S Y ⟶ T ×_S Y` with the fixed section given by `φ`. -/
theorem coe_autTrivialMulEquiv_autMulEquivOfIso_mapAut {T' : Over S}
    (hU' : ∀ j, IsSchemeTheoreticallyDominant
      ((Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T').left)
    (g : T' ⟶ T) (φ : Aut (trivial G Y y U β T)) :
    (autTrivialMulEquiv hU' (Aut.autMulEquivOfIso (mapTrivialIso G Y y U β g)
        (Functor.mapAut _ _ φ)) : (Over.fiberProductOver Y y).obj T' ⟶ G.X) =
      (Over.fiberProductOver Y y).map g ≫ (autTrivialMulEquiv hU φ).val := by
  rw [coe_autTrivialMulEquiv_apply hU' _ 0, coe_autTrivialMulEquiv_apply hU _ 0,
    autTrivialSection_autMulEquivOfIso_mapAut]

end twistedChainStack

end

end TauCeti.GroupScheme
