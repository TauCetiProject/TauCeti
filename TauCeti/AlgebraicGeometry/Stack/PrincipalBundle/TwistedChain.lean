/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.ModificationChain
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.CategoryTheory.Endomorphism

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

-- The body is exposed because the statement of `structureIso_trivial_app_obj_hom` compares
-- morphisms whose sources and targets involve the bundles of the image of a point.
/-- The **trivial point** of the stack of twisted chains: the trivial chain, with the identification
of `β^*` of the trivial `𝒢`-bundle with the trivial `𝒢`-bundle. -/
@[expose]
def trivial : Stack.terminal.{u + 1, u} ⟶ twistedChainStack G Y y U β :=
  Stack.isoInserter.lift.{u + 1, u} _ _ (torsorModificationChainStack.trivial G Y y U)
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (torsorModificationChainStack.trivialCompBundle G Y y U 0) _ ≪≫
        torsorStackAlong.trivialCompPullback G β ≪≫
          (torsorModificationChainStack.trivialCompBundle G Y y U (Fin.last k)).symm)

/-- The chain of the trivial point is the trivial chain. -/
@[simp]
lemma chain_app_obj_trivial_app_obj (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S)).obj T) :
    ((chain G Y y U β).app T).toFunctor.obj (((trivial G Y y U β).app T).toFunctor.obj z) =
      ((torsorModificationChainStack.trivial G Y y U).app T).toFunctor.obj z :=
  (rfl)

/-- The isomorphism `β_T^* P₀ ≅ P_k` of the trivial point is the identification
`torsorPseudofunctor.mapTrivialIso` of the pullback of the trivial `𝒢`-bundle along `β_T` with the
trivial `𝒢`-bundle. -/
@[simp]
lemma structureIso_trivial_app_obj_hom (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S)).obj T) :
    (Stack.isoInserter.structureIso.{u + 1, u}
        (((trivial G Y y U β).app T).toFunctor.obj z)).hom =
      (torsorPseudofunctor.mapTrivialIso G (β.app T.as.unop)).hom := by
  rw [← torsorStackAlong.trivialCompPullback_hom_as_app_toNatTrans_app G β T z]
  unfold trivial
  rw [torsorModificationChainStack.trivialCompBundle_def,
    torsorModificationChainStack.trivialCompBundle_def]
  -- The trivial chain is by definition the morphism `isoChain.lift` in the lemma.
  exact Stack.isoChain.structureIso_lift_lift_app_obj_hom.{u + 1, u} _ _ _ _ _ z

/-- The inverse of the isomorphism `β_T^* P₀ ≅ P_k` of the trivial point, as in
`structureIso_trivial_app_obj_hom`. -/
@[simp]
lemma structureIso_trivial_app_obj_inv (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S)).obj T) :
    (Stack.isoInserter.structureIso.{u + 1, u}
        (((trivial G Y y U β).app T).toFunctor.obj z)).inv =
      (torsorPseudofunctor.mapTrivialIso G (β.app T.as.unop)).inv := by
  rw [← torsorStackAlong.trivialCompPullback_inv_as_app_toNatTrans_app G β T z]
  unfold trivial
  rw [torsorModificationChainStack.trivialCompBundle_def,
    torsorModificationChainStack.trivialCompBundle_def]
  -- The trivial chain is by definition the morphism `isoChain.lift` in the lemma.
  exact Stack.isoChain.structureIso_lift_lift_app_obj_inv.{u + 1, u} _ _ _ _ _ z

variable {T : Over S} {z : (Stack.terminal.{u + 1, u} (C := Over S)).obj (.mk (op T))}

/-- The section of `𝒢` over `T ×_S Y` by which an automorphism of the trivial point acts on the
`j`-th bundle, as a group homomorphism. As for the trivial chain, `z` is the only object of the
fibre of the terminal stack over `T`. -/
def autTrivialSection (j : Fin (k + 1)) :
    Aut (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z) →*
      ((Over.fiberProductOver Y y).obj T ⟶ G.X) :=
  (torsorModificationChainStack.autTrivialSection G Y y U (z := z) j).comp
    (((chain G Y y U β).app (.mk (op T))).toFunctor.mapAut _)

/-- The section `autTrivialSection G Y y U β j φ` is the one given by the automorphism of the
trivial chain that underlies `φ`. -/
lemma autTrivialSection_apply (j : Fin (k + 1))
    (φ : Aut (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z)) :
    autTrivialSection G Y y U β j φ =
      torsorModificationChainStack.autTrivialSection G Y y U (z := z) j
        (((chain G Y y U β).app (.mk (op T))).toFunctor.mapAut _ φ) :=
  (rfl)

variable (z) in
/-- **Base change of the trivial point.** The pullback of the trivial point over `T` along
`g : T' ⟶ T` is the trivial point over `T'`. This is the inverse of the naturality isomorphism of
the point `trivial G Y y U β`. On every bundle it is `torsorStackAlong.mapTrivialIso`
(`bundle_app_mapIso_mapTrivialIso`). -/
abbrev mapTrivialIso {T' : Over S} (g : T' ⟶ T) :
    ((twistedChainStack G Y y U β).map g.op.toLoc).toFunctor.obj
        (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z) ≅
      ((trivial G Y y U β).app (.mk (op T'))).toFunctor.obj
        ((Stack.terminal.map g.op.toLoc).toFunctor.obj z) :=
  ((Cat.Hom.toNatIso ((trivial G Y y U β).naturality g.op.toLoc)).app z).symm

variable (z) in
/-- On the `j`-th bundle, the base change of the trivial point is that of the trivial
`𝒢`-bundle. -/
lemma bundle_app_mapIso_mapTrivialIso {T' : Over S} (g : T' ⟶ T) (j : Fin (k + 1)) :
    ((bundle G Y y U β j).app (.mk (op T'))).toFunctor.mapIso (mapTrivialIso G Y y U β z g) =
      torsorStackAlong.mapTrivialIso G Y y g := by
  -- `trivial` is by definition a morphism `isoInserter.lift`. So on underlying chains its
  -- naturality isomorphisms are those of the trivial chain, by
  -- `Stack.isoInserter.forget_app_map_lift_naturality_inv_app`, which holds by definition as well.
  exact torsorModificationChainStack.bundle_app_mapIso_mapTrivialIso G Y y U z g j

/-- **Base change of automorphisms of the trivial point.** If an automorphism `φ` of the trivial
point over `T` acts on the `j`-th bundle through the section `s` of `𝒢`, its pullback along
`g : T' ⟶ T` acts through the composite of `T' ×_S Y ⟶ T ×_S Y` with `s`. -/
theorem autTrivialSection_autMulEquivOfIso_mapAut {T' : Over S} (g : T' ⟶ T) (j : Fin (k + 1))
    (φ : Aut (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z)) :
    autTrivialSection G Y y U β j
        (Aut.autMulEquivOfIso (mapTrivialIso G Y y U β z g) (Functor.mapAut _ _ φ)) =
      (Over.fiberProductOver Y y).map g ≫ autTrivialSection G Y y U β j φ := by
  have h := Stack.isoInserter.mapAut_forget_app_autMulEquivOfIso_lift_naturality.{u + 1, u}
    (torsorModificationChainStack.bundle G Y y U 0 ≫ torsorStackAlong.pullback G β)
    (torsorModificationChainStack.bundle G Y y U (Fin.last k))
    (torsorModificationChainStack.trivial G Y y U) _ g.op.toLoc z φ
  -- `trivial` is by definition the morphism `isoInserter.lift` in `h`.
  exact (autTrivialSection_apply G Y y U β j _).trans
    ((congrArg (torsorModificationChainStack.autTrivialSection G Y y U j) h).trans
      ((torsorModificationChainStack.autTrivialSection_autMulEquivOfIso_mapAut G Y y U g j _).trans
        (congrArg (_ ≫ ·) (autTrivialSection_apply G Y y U β j φ).symm)))

variable {G Y y U β}

/-- An automorphism of the trivial point is determined by the sections of `𝒢` through which it acts
on the bundles. -/
lemma aut_trivial_ext {φ ψ : Aut (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z)}
    (hs : ∀ j, autTrivialSection G Y y U β j φ = autTrivialSection G Y y U β j ψ) : φ = ψ :=
  ((chain G Y y U β).app (.mk (op T))).toFunctor.mapAut_injective _ <|
    torsorModificationChainStack.aut_trivial_ext fun j ↦ by
      rw [← autTrivialSection_apply, ← autTrivialSection_apply]
      exact hs j

/-- **The automorphisms of the trivial point.** Sections `s₀, …, s_k` of `𝒢` over `T ×_S Y` come
from an automorphism of the trivial point if and only if `s_j` and `s_{j + 1}` agree on `T ×_S U_j`
for every `j` and `s_k` is the composite of `β_T` with `s₀`. -/
theorem exists_autTrivialSection_eq_iff
    (s : Fin (k + 1) → ((Over.fiberProductOver Y y).obj T ⟶ G.X)) :
    (∃ φ : Aut (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z),
        ∀ j, autTrivialSection G Y y U β j φ = s j) ↔
      (∀ j : Fin k, (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T ≫ s j.castSucc =
        (Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T ≫ s j.succ) ∧
      β.app T ≫ s 0 = s (Fin.last k) := by
  rw [← torsorModificationChainStack.exists_autTrivialSection_eq_iff (z := z)]
  -- An automorphism of the trivial chain is compatible with `β` if and only if its first and its
  -- last section are.
  have key (ψ : Aut
      (((torsorModificationChainStack.trivial G Y y U).app (.mk (op T))).toFunctor.obj z)) :
      ψ ∈ (((chain G Y y U β).app (.mk (op T))).toFunctor.mapAut
        (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z)).range ↔
      β.app T ≫ torsorModificationChainStack.autTrivialSection G Y y U 0 ψ =
        torsorModificationChainStack.autTrivialSection G Y y U (Fin.last k) ψ := by
    rw [torsorModificationChainStack.autTrivialSection_apply,
      torsorModificationChainStack.autTrivialSection_apply]
    refine Iff.trans ?_ (torsorStackAlong.pullback_app_map_comp_mapTrivialIso_hom_eq_iff
      G β _ _)
    have H := Stack.isoInserter.exists_map_forget_eq_iff.{u + 1, u}
      (k := ((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z)
      (l := ((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z) ψ.asIso.hom
    rw [structureIso_trivial_app_obj_hom] at H
    -- In a groupoid, morphisms from the trivial point to itself are automorphisms. The last step
    -- is by definition: `H` has the component at `T` of the composite of `bundle 0` and `pullback
    -- G β`, and the goal has the composite of the components, applied to the automorphisms
    -- `mapAut _ ψ` of the trivial `𝒢`-bundle, whose underlying morphisms are the images of `ψ` in
    -- `H`. The objects are bundles of the trivial chain in `H`, and the trivial `𝒢`-bundle in the
    -- goal, so `rw` fails.
    exact (Functor.mem_range_mapAut_iff _).trans <| Iff.trans ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.asIso.hom, hφ⟩,
      fun ⟨g, hg⟩ ↦ ⟨.of (@asIso _ _ _ _ g (IsGroupoid.all_isIso g)), hg⟩⟩ H
  constructor
  · rintro ⟨φ, hφ⟩
    simp only [autTrivialSection_apply] at hφ
    refine ⟨⟨((chain G Y y U β).app (.mk (op T))).toFunctor.mapAut _ φ, hφ⟩, ?_⟩
    rw [← hφ, ← hφ]
    exact (key _).mp ⟨φ, rfl⟩
  · rintro ⟨⟨ψ, hψ⟩, h₀⟩
    rw [← hψ, ← hψ] at h₀
    obtain ⟨φ, rfl⟩ := (key ψ).mpr h₀
    exact ⟨φ, fun j ↦ (autTrivialSection_apply G Y y U β j φ).trans (hψ j)⟩

variable (G β) in
/-- The group of sections of `𝒢` over `T ×_S Y` that are fixed by precomposition with the
endomorphism `β_T` of `T ×_S Y`. -/
def fixedSections (T : Over S) : Subgroup ((Over.fiberProductOver Y y).obj T ⟶ G.X) :=
  fixedSubgroup ((yonedaGrpObj G.X).map (β.app T).op).hom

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
    autTrivialSection G Y y U β (z := z) i = autTrivialSection G Y y U β j := by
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
def autTrivialMulEquiv :
    Aut (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z) ≃*
      fixedSections G β T :=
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
lemma coe_autTrivialMulEquiv_apply
    (φ : Aut (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z)) (j : Fin (k + 1)) :
    (autTrivialMulEquiv hU φ : (Over.fiberProductOver Y y).obj T ⟶ G.X) =
      autTrivialSection G Y y U β j φ :=
  congr($(autTrivialSection_eq_of_isSchemeTheoreticallyDominant hU 0 j) φ)

-- This is not a `simp` lemma, because `simp` unfolds the object `(Over.fiberProductOver Y y).obj T`
-- in the type of its left-hand side, so that the `simpNF` linter rejects it.
/-- The automorphism of the trivial point corresponding to a fixed section `s` acts on every bundle
through `s`. -/
lemma autTrivialSection_autTrivialMulEquiv_symm_apply (s : fixedSections G β T)
    (j : Fin (k + 1)) :
    autTrivialSection G Y y U β j ((autTrivialMulEquiv hU (z := z)).symm s) = s := by
  rw [← coe_autTrivialMulEquiv_apply hU, MulEquiv.apply_symm_apply]

/-- **Base change of the automorphism group of the trivial point.** Let every `T ×_S U_j` be
scheme-theoretically dense in `T ×_S Y`, and likewise for `T'`. The fixed section of `𝒢` given by
the pullback along `g : T' ⟶ T` of an automorphism `φ` of the trivial point is the composite of
`T' ×_S Y ⟶ T ×_S Y` with the fixed section given by `φ`. -/
theorem coe_autTrivialMulEquiv_autMulEquivOfIso_mapAut {T' : Over S}
    (hU' : ∀ j, IsSchemeTheoreticallyDominant
      ((Over.fiberProductOverMap y (Scheme.overOpensι Y (U j))).app T').left)
    (g : T' ⟶ T) (φ : Aut (((trivial G Y y U β).app (.mk (op T))).toFunctor.obj z)) :
    (autTrivialMulEquiv hU' (Aut.autMulEquivOfIso (mapTrivialIso G Y y U β z g)
        (Functor.mapAut _ _ φ)) : (Over.fiberProductOver Y y).obj T' ⟶ G.X) =
      (Over.fiberProductOver Y y).map g ≫ (autTrivialMulEquiv hU φ).val := by
  rw [coe_autTrivialMulEquiv_apply hU' _ 0, coe_autTrivialMulEquiv_apply hU _ 0,
    autTrivialSection_autMulEquivOfIso_mapAut]

end twistedChainStack

end

end TauCeti.GroupScheme
