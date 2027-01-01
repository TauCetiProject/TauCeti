/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Level
public import TauCeti.AlgebraicGeometry.Shtuka.Global.LineBundleAction.Pullback

/-!
# Line bundles act on level structures of shtukas

Let `X` be a scheme over a finite field `k`, let `i : N ⟶ X` be a level, and let `E` be a global
shtuka of rank `n` over `S` whose legs avoid `N`. A line bundle `L` on `X` acts on shtukas by
`E ↦ L ⊙ₗ E`, but it does not act on shtukas with a level structure: a trivialization of `E` on `N`
gives one of `L ⊙ₗ E` only if `L` is trivialized on `N` as well. This file defines, for a line
bundle `P` on `X` with a trivialization on `N`, the bijection `φ ↦ tensor P φ` from the level
structures of `E` to those of `P ⊙ₗ E`. It is an action of the rigidified line bundles, it commutes
with changes of the level structure by automorphisms of the trivial shtuka, and it is compatible
with isomorphisms of shtukas and with restriction to a smaller level.

A line bundle with a trivialization on `N` is a `RigidifiedLineBundle` for `N ⟶ X`. If `X` is a
smooth projective curve with function field `F` and `N` is a finite subscheme, their isomorphism
classes form the ray class group `F^× \ 𝔸^× / K_N`, where `K_N` is the congruence subgroup of level
`N`. These are the central translations of the stack of shtukas for `GL_n` with level `N`.

## Main declarations

* `GlobalShtuka.LevelStructure.tensor`: the level structure `tensor P φ` of `P ⊙ₗ E`, with
  trivializations `trivialization_tensor_hom`; `LevelStructure.tensorEquiv` is the bijection.
* `LevelStructure.tensor_tensorProduct`, `LevelStructure.tensor_trivial`,
  `LevelStructure.mapIso_trans_tensor`: this is an action of the rigidified line bundles.
* `LevelStructure.tensor_smul`: it commutes with changes of the level structure.
* `LevelStructure.tensor_mapIso_trans`, `LevelStructure.restrict_tensor`: it is natural in the
  shtuka and compatible with restriction to a smaller level. The level structures that
  `restrict_tensor` produces are simplified by `tensor_restrict_id`, `tensor_restrict_restrict`,
  `tensor_restrict_trivial` and `tensor_restrict_tensorProduct`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), §2, for shtukas with level structure and the quotient by `Ξ`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

namespace GlobalShtuka

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))} {I : Type w} [Fintype I] {m : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ} {c : I → Fin m} {x : I → (S ⟶ Over.mk f)}
  {N N' : Over (Spec (.of k))} {i : N ⟶ Over.mk f} {i' : N' ⟶ Over.mk f}
  {h : LegsAvoid c x i} {E F : GlobalShtuka ha c n x}

namespace LevelStructure

/-- **Line bundles with a trivialization on the level act on level structures.** Let `P` be a line
bundle on `X` with a trivialization on `N`. Then `P ⊙ₗ E` and `E` have the same restriction to `N`,
and a level structure `φ` of `E` is a level structure of `P ⊙ₗ E`. On bundles it is the tensor
product of the two trivializations, see `trivialization_tensor_hom`. -/
def tensor (P : RigidifiedLineBundle i.left) (φ : LevelStructure h E) :
    LevelStructure h (P.lineBundle ⊙ₗ E) :=
  pullbackRigidifiedActionIso (partialFrobenius_comp_levelMap ha i) _ (levelMap_commSq S i) P E ≪≫ φ

variable (P Q : RigidifiedLineBundle i.left) (φ : LevelStructure h E)

/-- The level structure `tensor P φ` is the isomorphism `(P ⊙ₗ E)|_N ≅ E|_N` given by the
trivialization of `P`, followed by `φ`. -/
theorem tensor_def : tensor P φ = pullbackRigidifiedActionIso
    (partialFrobenius_comp_levelMap ha i) _ (levelMap_commSq S i) P E ≪≫ φ :=
  (rfl)

/-- The trivializations of `tensor P φ` are the isomorphisms `(P ⊗ E_j)|_{S × N} ≅ E_j|_{S × N}`
given by the trivialization of `P`, followed by the trivializations of `φ`. -/
@[simp]
theorem trivialization_tensor_hom (j : Fin (m + 1)) :
    (trivialization (tensor P φ) j).hom =
      (P.pullbackRigidifiedTensorIso (levelMap_commSq S i) (E.chain.bundle j).obj).hom ≫
        (trivialization φ j).hom := by
  rw [trivialization_hom, trivialization_hom]
  -- Components of a composite of morphisms of shtukas are composites of components, by definition.
  exact congrArg (· ≫ _) (pullbackRigidifiedActionIso_hom_hom_hom_app _ _ P E j)

/-- The inverse form of `trivialization_tensor_hom`. -/
@[simp]
theorem trivialization_tensor_inv (j : Fin (m + 1)) :
    (trivialization (tensor P φ) j).inv = (trivialization φ j).inv ≫
      (P.pullbackRigidifiedTensorIso (levelMap_commSq S i) (E.chain.bundle j).obj).inv := by
  rw [trivialization_inv, trivialization_inv]
  -- Components of a composite of morphisms of shtukas are composites of components, by definition.
  exact congrArg (_ ≫ ·) (pullbackRigidifiedActionIso_inv_hom_hom_app _ _ P E j)

/-! In the next proofs a statement on level structures is one on isomorphisms of shtukas,
after unfolding `tensor` to a composite with `pullbackRigidifiedActionIso` and `restrictLevel i h`
to `GlobalShtuka.pullback` along `levelMap S i`. These unfoldings cannot be rewriting steps, since
the types of the level structures contain `restrictLevel i h`. -/

/-- Tensoring level structures with `P` commutes with transport along an isomorphism of shtukas. -/
@[simp]
theorem tensor_mapIso_trans (e : E ≅ F) (φ : LevelStructure h F) :
    tensor (E := E) P ((restrictLevel i h).mapIso e ≪≫ φ) =
      (restrictLevel i h).mapIso ((actionLeft _ P.lineBundle).mapIso e) ≪≫ tensor P φ :=
  -- Unfolds `tensor`, `restrictLevel`, and `(actionLeft _ L).map e.hom` to `L ⊴ₗ e.hom`.
  Iso.ext (pullbackRigidifiedActionIso_hom_naturality_assoc _ _ P e.hom φ.hom).symm

/-- **Tensoring with `P` is equivariant for changes of the level structure**, that is, for the
automorphisms of the trivial shtuka on `N`. Over a connected affine base these are the elements of
`GL_n(Γ(N, 𝒪_N))`, by `levelGroupMulEquiv`. -/
@[simp]
theorem tensor_smul (σ : Aut (GlobalShtuka.trivial ha (PEmpty.elim : PEmpty.{1} → Fin m) n
    (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom)))) :
    tensor P (σ • φ) = σ • tensor P φ :=
  -- Unfolds `tensor`, as in `tensor_def`.
  Iso.trans_smul _ σ φ

/-- Isomorphic rigidified line bundles act in the same way: an isomorphism `e : P ≅ Q` that
preserves the trivializations carries `tensor P φ` to `tensor Q φ`. -/
theorem mapIso_trans_tensor {P Q} (e : RigidifiedIso P Q) :
    (restrictLevel i h).mapIso ((actionRight (InvertibleSheaf X) E).mapIso
      (ObjectProperty.isoMk _ e.iso : P.lineBundle ≅ Q.lineBundle)) ≪≫ tensor Q φ = tensor P φ :=
  -- Unfolds `tensor`, `restrictLevel`, and `(actionRight _ E).map u` to `u ⊵ₗ E`.
  Iso.ext (pullback_map_comp_pullbackRigidifiedActionIso_hom_assoc _ _ e E φ.hom)

/-- The canonically rigidified structure sheaf acts trivially, through the isomorphism
`𝒪_X ⊙ₗ E ≅ E`. -/
-- The source of the isomorphism is written with the line bundle of `trivial i.left`, which is the
-- unit only by definition, so that the two sides have the same type also for `simp`.
@[simp]
theorem tensor_trivial :
    tensor (.trivial i.left) φ = (restrictLevel i h).mapIso
      (X := (RigidifiedLineBundle.trivial i.left).lineBundle ⊙ₗ E) (λₗ[InvertibleSheaf X] E) ≪≫ φ :=
  -- Unfolds `tensor` and `restrictLevel`.
  Iso.ext (congrArg (· ≫ φ.hom) (pullbackRigidifiedActionIso_trivial_hom _ _ E))

/-- Tensoring with `P ⊗ Q` is tensoring with `Q` and then with `P`, through the isomorphism
`(P ⊗ Q) ⊙ₗ E ≅ P ⊙ₗ (Q ⊙ₗ E)`. -/
theorem tensor_tensorProduct :
    tensor (P.tensorProduct Q) φ = (restrictLevel i h).mapIso
      ((actionRight (InvertibleSheaf X) E).mapIso
          (InvertibleSheaf.tensorProductIsoTensor P.lineBundle Q.lineBundle) ≪≫
        αₗ P.lineBundle Q.lineBundle E) ≪≫ tensor P (tensor Q φ) :=
  -- Unfolds `tensor`, `restrictLevel`, and `(actionRight _ E).map u` to `u ⊵ₗ E`.
  Iso.ext (pullbackRigidifiedActionIso_tensorProduct_hom_assoc
    (hΦ := partialFrobenius_comp_levelMap ha i) _ (levelMap_commSq S i) P Q E φ.hom)

/-! The types of level structures contain the line bundle of `P`. So `simp` cannot rewrite `P` in
`tensor P φ`, and the next lemmas state the laws of `RigidifiedLineBundle.restrict` for `tensor`.
They normalize the terms that `restrict_tensor` produces. -/

section Restrict

variable {T T' : Scheme.{u}} {s : T ⟶ X} {s' : T' ⟶ X}

/-- Equal trivializations of a line bundle `L` define the same operation on level structures. -/
private theorem tensor_mk_congr {L : InvertibleSheaf X}
    {α β : (Scheme.Modules.pullback i.left).obj L.obj ≅ 𝟙_ N.left.Modules} (e : α = β) :
    tensor ⟨L, α⟩ φ = tensor ⟨L, β⟩ φ := by
  subst e
  rfl

/-- Restricting the trivialization of `P` along the identity does not change `tensor P φ`. -/
@[simp]
theorem tensor_restrict_id (hs : 𝟙 N.left ≫ i.left = i.left) :
    tensor (P.restrict (𝟙 N.left) hs) φ = tensor P φ :=
  tensor_mk_congr φ (RigidifiedLineBundle.restrictRigidification_id hs _ P.rigidification)

/-- Restricting the trivialization of `P` in two steps gives the same level structure as restricting
it along the composite. -/
@[simp]
theorem tensor_restrict_restrict (P : RigidifiedLineBundle s) (g : T' ⟶ T) (hs : g ≫ s = s')
    (g' : N.left ⟶ T') (hs' : g' ≫ s' = i.left) :
    tensor ((P.restrict g hs).restrict g' hs') φ =
      tensor (P.restrict (g' ≫ g) (by rw [Category.assoc, hs, hs'])) φ :=
  tensor_mk_congr φ (RigidifiedLineBundle.restrictRigidification_restrictRigidification g hs g' hs'
    _ P.rigidification)

/-- A restriction of the canonically rigidified structure sheaf acts trivially, as in
`tensor_trivial`. -/
@[simp]
theorem tensor_restrict_trivial (g : N.left ⟶ T) (hs : g ≫ s = i.left) :
    tensor ((RigidifiedLineBundle.trivial s).restrict g hs) φ = (restrictLevel i h).mapIso
      (X := (RigidifiedLineBundle.trivial s).lineBundle ⊙ₗ E) (λₗ[InvertibleSheaf X] E) ≪≫ φ :=
  -- The line bundles of `trivial s` and `trivial i.left` are both the unit, by definition.
  (tensor_mk_congr φ (β := (RigidifiedLineBundle.trivial i.left).rigidification)
    (RigidifiedLineBundle.restrictRigidification_pullbackObjUnitIso g hs)).trans (tensor_trivial φ)

/-- A restriction of `P ⊗ Q` acts as the tensor product of the restrictions, to which
`tensor_tensorProduct` applies. -/
@[simp]
theorem tensor_restrict_tensorProduct (P Q : RigidifiedLineBundle s) (g : N.left ⟶ T)
    (hs : g ≫ s = i.left) :
    tensor ((P.tensorProduct Q).restrict g hs) φ =
      tensor ((P.restrict g hs).tensorProduct (Q.restrict g hs)) φ :=
  tensor_mk_congr φ (Iso.ext
    (RigidifiedLineBundle.restrictRigidification_tensorProduct_hom g hs P Q))

end Restrict

/-- Tensoring with `P` is a bijection from the level structures of `E` to those of `P ⊙ₗ E`. -/
def tensorEquiv : LevelStructure h E ≃ LevelStructure h (P.lineBundle ⊙ₗ E) :=
  (Iso.isoCongrLeft (pullbackRigidifiedActionIso (partialFrobenius_comp_levelMap ha i) _
    (levelMap_commSq S i) P E)).symm

/-- The bijection `tensorEquiv` is `tensor`. -/
@[simp]
theorem tensorEquiv_apply : tensorEquiv P φ = tensor P φ :=
  -- `Iso.isoCongrLeft` also composes `φ` with the identity of the trivial shtuka.
  congrArg (_ ≪≫ ·) (Iso.trans_refl φ)

/-- `(tensorEquiv P).symm` undoes tensoring with `P`. -/
@[simp]
theorem tensorEquiv_symm_tensor : (tensorEquiv P).symm (tensor P φ) = φ := by
  rw [← tensorEquiv_apply, Equiv.symm_apply_apply]

/-- Tensoring with `P` undoes `(tensorEquiv P).symm`. -/
@[simp]
theorem tensor_tensorEquiv_symm (ψ : LevelStructure h (P.lineBundle ⊙ₗ E)) :
    tensor P ((tensorEquiv P).symm ψ) = ψ := by
  rw [← tensorEquiv_apply, Equiv.apply_symm_apply]

/-- The inverse of `tensorEquiv` on trivializations: untwist by the trivialization of `P`. -/
@[simp]
theorem trivialization_tensorEquiv_symm_hom (ψ : LevelStructure h (P.lineBundle ⊙ₗ E))
    (j : Fin (m + 1)) :
    (trivialization ((tensorEquiv P).symm ψ) j).hom =
      (P.pullbackRigidifiedTensorIso (levelMap_commSq S i) (E.chain.bundle j).obj).inv ≫
        (trivialization ψ j).hom := by
  obtain ⟨φ, rfl⟩ := (tensorEquiv P).surjective ψ
  rw [Equiv.symm_apply_apply, tensorEquiv_apply, trivialization_tensor_hom, Iso.inv_hom_id_assoc]

/-- The inverse form of `trivialization_tensorEquiv_symm_hom`. -/
@[simp]
theorem trivialization_tensorEquiv_symm_inv (ψ : LevelStructure h (P.lineBundle ⊙ₗ E))
    (j : Fin (m + 1)) :
    (trivialization ((tensorEquiv P).symm ψ) j).inv = (trivialization ψ j).inv ≫
      (P.pullbackRigidifiedTensorIso (levelMap_commSq S i) (E.chain.bundle j).obj).hom := by
  obtain ⟨φ, rfl⟩ := (tensorEquiv P).surjective ψ
  rw [Equiv.symm_apply_apply, tensorEquiv_apply]
  exact ((Iso.eq_comp_inv _).mp (trivialization_tensor_inv P φ j)).symm

/-- Tensoring level structures commutes with restriction to a smaller level `u : N' ⟶ N`: the
trivialization of `P` is restricted to `N'` too. -/
-- Also `simp↓`: for the trivial bundle, `tensor_trivial` would otherwise rewrite `tensor P φ`
-- first, and `restrict_mapIso_trans` does not apply to the result, as the unit has to be unfolded.
@[simp, simp↓]
theorem restrict_tensor (u : N' ⟶ N) (hu : u ≫ i = i') (h' : LegsAvoid c x i') :
    (tensor P φ).restrict u hu h' =
      tensor (P.restrict u.left (congrArg Over.Hom.left hu)) (φ.restrict u hu h') := by
  refine ext_of_trivialization 0 (Iso.ext ?_)
  have := P.pullbackCompIsoOfEq_inv_app_comp_map_pullbackRigidifiedTensorIso_hom_assoc
    (levelMap_commSq S i) (levelMap_commSq S (i := (u : N' ⟶ Over.mk N.hom))) (levelMap_comp hu)
    (congrArg Over.Hom.left hu) (levelMap_commSq S i') (E.chain.bundle 0).obj
    ((FiniteLocallyFreeSheaf.pullback (levelMap S u)).map (trivialization φ 0).hom ≫
          (FiniteLocallyFreeSheaf.pullbackFreeIso (levelMap S u) _).hom)
  refine ((trivialization_restrict_hom _ u hu h' 0).trans ?_).trans
    (trivialization_tensor_hom (E := E) (P.restrict u.left (congrArg Over.Hom.left hu))
      (φ.restrict u hu h') 0).symm
  rw [trivialization_tensor_hom, trivialization_restrict_hom]
  refine (congrArg (_ ≫ ·) ?_).trans this
  -- The bundles of `P ⊙ₗ E` are `P_S ⊗ E_j` by definition, which the functoriality has to unfold.
  exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)

end LevelStructure

end GlobalShtuka

end

end TauCeti.AlgebraicGeometry
