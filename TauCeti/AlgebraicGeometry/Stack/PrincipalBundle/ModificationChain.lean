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

-- The body is exposed because the statement of `stepIso_trivial_app_obj_hom` compares morphisms
-- whose sources and targets involve the bundles of the image of a point.
/-- The **trivial chain**, as a point of the stack of chains: its bundles are the trivial `𝒢`-bundle
and its modifications are identities. -/
@[expose]
def trivial : Stack.terminal.{u + 1, u} ⟶ torsorModificationChainStack G Y y U :=
  Stack.isoChain.lift.{u + 1, u} _ (fun _ ↦ torsorStackAlong.trivial G Y y) fun _ ↦ Iso.refl _

/-- The bundles of the trivial chain are the trivial `𝒢`-bundle, as an isomorphism of points. -/
def trivialCompBundle (j : Fin (k + 1)) :
    trivial G Y y U ≫ bundle G Y y U j ≅ torsorStackAlong.trivial G Y y :=
  Stack.isoChain.liftCompProj.{u + 1, u} _ (fun _ ↦ torsorStackAlong.trivial G Y y)
    (fun _ ↦ Iso.refl _) j

/-- The isomorphism `trivialCompBundle G Y y U j` is the comparison `Stack.isoChain.liftCompProj`
for the chain of identities that defines `trivial G Y y U`. -/
lemma trivialCompBundle_def (j : Fin (k + 1)) :
    trivialCompBundle G Y y U j =
      Stack.isoChain.liftCompProj.{u + 1, u} _ (fun _ ↦ torsorStackAlong.trivial G Y y)
        (fun _ ↦ Iso.refl _) j := (rfl)

/-- The components of `trivialCompBundle` are identities. -/
@[simp]
lemma trivialCompBundle_hom_as_app (j : Fin (k + 1)) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (trivialCompBundle G Y y U j).hom.as.app T = 𝟙 _ :=
  Stack.isoChain.liftCompProj_hom_as_app.{u + 1, u} _ _ _ j T

/-- The components of the inverse of `trivialCompBundle` are identities. -/
@[simp]
lemma trivialCompBundle_inv_as_app (j : Fin (k + 1)) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (trivialCompBundle G Y y U j).inv.as.app T = 𝟙 _ :=
  Stack.isoChain.liftCompProj_inv_as_app.{u + 1, u} _ _ _ j T

/-- The bundles of the trivial chain are trivial. -/
@[simp]
lemma bundle_app_obj_trivial_app_obj (j : Fin (k + 1)) (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S)).obj T) :
    ((bundle G Y y U j).app T).toFunctor.obj (((trivial G Y y U).app T).toFunctor.obj z) =
      torsorPseudofunctor.trivial G ((Over.fiberProductOver Y y).obj T.as.unop) := (rfl)

/-- The modifications of the trivial chain are identities. -/
@[simp]
lemma stepIso_trivial_app_obj_hom (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S)).obj T) (j : Fin k) :
    (Stack.isoChain.stepIso.{u + 1, u} (((trivial G Y y U).app T).toFunctor.obj z) j).hom = 𝟙 _ :=
  -- `trivial` is by definition the morphism `isoChain.lift` given by identities.
  Stack.isoChain.stepIso_lift_app_obj_hom.{u + 1, u} _ _ _ T z j

/-- The inverses of the modifications of the trivial chain are identities. -/
@[simp]
lemma stepIso_trivial_app_obj_inv (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S)).obj T) (j : Fin k) :
    (Stack.isoChain.stepIso.{u + 1, u} (((trivial G Y y U).app T).toFunctor.obj z) j).inv = 𝟙 _ :=
  -- As for `stepIso_trivial_app_obj_hom`.
  Stack.isoChain.stepIso_lift_app_obj_inv.{u + 1, u} _ _ _ T z j

/-! ### Automorphisms of the trivial chain

Over `T` the trivial chain is the image under `trivial G Y y U` of the only object `z` of the fibre
of the terminal stack. -/

variable {T : Over S} {z : (Stack.terminal.{u + 1, u} (C := Over S)).obj (.mk (op T))}

/-- The section of `𝒢` over `T ×_S Y` by which an automorphism of the trivial chain acts on the
`j`-th bundle, as a group homomorphism. The bundle is the trivial `𝒢`-bundle, and its automorphisms
are sections of `𝒢` by `torsorStackAlong.autTrivialMulEquiv`. -/
def autTrivialSection (j : Fin (k + 1)) :
    Aut (((trivial G Y y U).app (.mk (op T))).toFunctor.obj z) →*
      ((Over.fiberProductOver Y y).obj T ⟶ G.X) :=
  (torsorStackAlong.autTrivialMulEquiv G Y y T).toMonoidHom.comp
    (((bundle G Y y U j).app (.mk (op T))).toFunctor.mapAut _)

/-- The section `autTrivialSection G Y y U j φ` is the one given by the automorphism that `φ`
induces on the `j`-th bundle. -/
lemma autTrivialSection_apply (j : Fin (k + 1))
    (φ : Aut (((trivial G Y y U).app (.mk (op T))).toFunctor.obj z)) :
    autTrivialSection G Y y U j φ = torsorStackAlong.autTrivialMulEquiv G Y y T
      (((bundle G Y y U j).app (.mk (op T))).toFunctor.mapAut _ φ) :=
  (rfl)

variable (z) in
/-- **Base change of the trivial chain.** The pullback of the trivial chain over `T` along
`g : T' ⟶ T` is the trivial chain over `T'`. This is the inverse of the naturality isomorphism of
the point `trivial G Y y U`. On every bundle it is `torsorStackAlong.mapTrivialIso`
(`bundle_app_mapIso_mapTrivialIso`). -/
abbrev mapTrivialIso {T' : Over S} (g : T' ⟶ T) :
    ((torsorModificationChainStack G Y y U).map g.op.toLoc).toFunctor.obj
        (((trivial G Y y U).app (.mk (op T))).toFunctor.obj z) ≅
      ((trivial G Y y U).app (.mk (op T'))).toFunctor.obj
        ((Stack.terminal.map g.op.toLoc).toFunctor.obj z) :=
  ((Cat.Hom.toNatIso ((trivial G Y y U).naturality g.op.toLoc)).app z).symm

variable (z) in
/-- On the `j`-th bundle, the base change of the trivial chain is that of the trivial
`𝒢`-bundle. -/
lemma bundle_app_mapIso_mapTrivialIso {T' : Over S} (g : T' ⟶ T) (j : Fin (k + 1)) :
    ((bundle G Y y U j).app (.mk (op T'))).toFunctor.mapIso (mapTrivialIso G Y y U z g) =
      torsorStackAlong.mapTrivialIso G Y y g := by
  have h := Stack.isoChain.proj_app_map_lift_naturality_inv_app.{u + 1, u}
    (fun j ↦ torsorStackAlong.restrictOpens G y (U j)) (fun _ ↦ torsorStackAlong.trivial G Y y)
    (fun _ ↦ Iso.refl _) j g.op.toLoc z
  rw [torsorPseudofunctor.trivialPoint_naturality_inv_app] at h
  -- `trivial` is by definition the morphism `isoChain.lift` in `h`.
  exact Iso.ext h

/-- **Base change of automorphisms of the trivial chain.** If an automorphism `φ` of the trivial
chain over `T` acts on the `j`-th bundle through the section `s` of `𝒢`, its pullback along
`g : T' ⟶ T` acts through the composite of `T' ×_S Y ⟶ T ×_S Y` with `s`. -/
theorem autTrivialSection_autMulEquivOfIso_mapAut {T' : Over S} (g : T' ⟶ T) (j : Fin (k + 1))
    (φ : Aut (((trivial G Y y U).app (.mk (op T))).toFunctor.obj z)) :
    autTrivialSection G Y y U j
        (Aut.autMulEquivOfIso (mapTrivialIso G Y y U z g) (Functor.mapAut _ _ φ)) =
      (Over.fiberProductOver Y y).map g ≫ autTrivialSection G Y y U j φ := by
  have h := Stack.isoChain.mapAut_proj_app_autMulEquivOfIso_lift_naturality.{u + 1, u}
    (fun j ↦ torsorStackAlong.restrictOpens G y (U j)) (fun _ ↦ torsorStackAlong.trivial G Y y)
    (fun _ ↦ Iso.refl _) j g.op.toLoc z φ
  -- `trivial` is by definition the morphism `isoChain.lift` in `h`, and the naturality isomorphisms
  -- of the trivial `𝒢`-bundle are the inverses of `torsorStackAlong.mapTrivialIso`.
  exact (autTrivialSection_apply G Y y U j _).trans
    ((congrArg (torsorStackAlong.autTrivialMulEquiv G Y y T') h).trans
      ((torsorStackAlong.autTrivialMulEquiv_autMulEquivOfIso_mapAut G Y y g _).trans
        (congrArg (_ ≫ ·) (autTrivialSection_apply G Y y U j φ).symm)))

variable {G Y y U}

/-- An automorphism of the trivial chain acts on the `j`-th bundle through the section `s` if and
only if it induces the automorphism of the trivial `𝒢`-bundle given by `s`. -/
lemma autTrivialSection_eq_iff {j : Fin (k + 1)}
    {φ : Aut (((trivial G Y y U).app (.mk (op T))).toFunctor.obj z)}
    {s : (Over.fiberProductOver Y y).obj T ⟶ G.X} :
    autTrivialSection G Y y U j φ = s ↔
      ((bundle G Y y U j).app (.mk (op T))).toFunctor.map φ.asIso.hom =
        ((torsorStackAlong.autTrivialMulEquiv G Y y T).symm s).asIso.hom := by
  rw [autTrivialSection_apply]
  -- The `j`-th bundle of the trivial chain is the trivial `𝒢`-bundle only by definition, so the
  -- lemmas are applied as terms.
  exact (torsorStackAlong.autTrivialMulEquiv G Y y T).eq_symm_apply.symm.trans <|
    Aut.ext_iff.trans <| Iso.ext_iff.trans <|
      Eq.congr_left (congrArg Iso.hom (Functor.mapAut_apply_asIso _ _ φ))

/-- An automorphism of the trivial chain is determined by the sections of `𝒢` through which it acts
on the bundles. -/
lemma aut_trivial_ext {φ ψ : Aut (((trivial G Y y U).app (.mk (op T))).toFunctor.obj z)}
    (h : ∀ j, autTrivialSection G Y y U j φ = autTrivialSection G Y y U j ψ) : φ = ψ :=
  Aut.ext <| Iso.ext <| Stack.isoChain.obj_hom_ext.{u + 1, u} fun j ↦
    (autTrivialSection_eq_iff.mp (h j)).trans (autTrivialSection_eq_iff.mp rfl).symm

/-- **The automorphisms of the trivial chain.** Sections `s₀, …, s_k` of `𝒢` over `T ×_S Y` come
from an automorphism of the trivial chain if and only if `s_j` and `s_{j + 1}` agree on `T ×_S U_j`
for every `j`. -/
theorem exists_autTrivialSection_eq_iff
    (s : Fin (k + 1) → ((Over.fiberProductOver Y y).obj T ⟶ G.X)) :
    (∃ φ : Aut (((trivial G Y y U).app (.mk (op T))).toFunctor.obj z),
        ∀ j, autTrivialSection G Y y U j φ = s j) ↔
      ∀ j : Fin k, (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T ≫ s j.castSucc =
        (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T ≫ s j.succ := by
  let e := torsorStackAlong.autTrivialMulEquiv G Y y T
  have h := Stack.isoChain.exists_map_proj_eq_iff.{u + 1, u}
    (x := ((trivial G Y y U).app (.mk (op T))).toFunctor.obj z)
    (y := ((trivial G Y y U).app (.mk (op T))).toFunctor.obj z) fun j ↦ (e.symm (s j)).asIso.hom
  simp only [autTrivialSection_eq_iff]
  refine Iff.trans ?_ (h.trans (forall_congr' fun j ↦ ?_))
  · exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.asIso.hom, hφ⟩,
      fun ⟨g, hg⟩ ↦ ⟨.of (@asIso _ _ _ _ g (IsGroupoid.all_isIso g)), hg⟩⟩
  · have hj := torsorStackAlong.pullback_app_map_asIso_hom_eq_iff G
      (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j)))
      (e.symm (s j.castSucc)) (e.symm (s j.succ))
    rw [e.apply_symm_apply, e.apply_symm_apply] at hj
    rw [stepIso_trivial_app_obj_hom]
    -- The bundles of the trivial chain, which are the sources and targets here, agree with the
    -- trivial `𝒢`-bundle in `hj` only by definition (`bundle_app_obj_trivial_app_obj`). So the
    -- identities are removed by terms, and not by `rw`.
    exact (Iff.of_eq (congrArg₂ Eq (Category.comp_id _) (Category.id_comp _))).trans hj

end torsorModificationChainStack

end

end TauCeti.GroupScheme
