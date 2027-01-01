/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Patching
import TauCeti.LinearAlgebra.Basis.ToMatrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Pullback

/-!
# Patching linearized Frobenius modules over a fibre product of rings

Let `f' ∘ i = j ∘ f` be a commutative square of commutative rings, equivariant for endomorphisms
`σ₁, …, σ₄`, which is a fibre product: every pair `(a, b)` with `f' a = j b` is `(i r, f r)` for
exactly one `r : R₁`. A linearized Frobenius module `M` over `R₁` has scalar extensions to `R₂` and
to `R₃`, whose extensions to `R₄` are identified by `extendScalarsSquareIso`. This file compares `M`
with this pair.

* Horizontal maps patch: a pair of horizontal maps over `R₂` and `R₃` which agree over `R₄` comes
  from exactly one horizontal map over `R₁`, when the target is flat
  (`existsUnique_extendScalars_map_eq_and_map_eq`). So the functor from finite projective modules
  over `R₁` to the categorical pullback of the finite projective modules over `R₂` and `R₃` is fully
  faithful (`fullyFaithfulFiniteProjectivePatchingFunctor`).
* The comparison isomorphism of the image of `M` under this functor is the square comparison of `M`
  (`finiteProjectivePatchingFunctor_obj_iso_hom_hom`). A pair of maps between the components of two
  objects is a morphism of the categorical pullback exactly when the underlying horizontal maps
  form a commutative square (`extendScalarsFiniteProjective_map_comp_iso_hom_eq_iff`, and
  `finiteProjectivePatchingFunctor_map_comp_iso_hom_eq_iff` for maps out of the image of `M`).
* An object `T` of the categorical pullback comes from a module over `R₁` as soon as its two
  components have bases which its comparison isomorphism matches
  (`exists_finiteProjectivePatchingFunctor_iso_of_basis`). Equivalently, the matrix `P` of the
  comparison isomorphism in two bases with the same finite index type has the form `G⁻¹ F` with `F`
  invertible over `R₂` and `G` invertible over `R₃`; the system matrix over `R₁` is then the common
  gauge transform by `F` and by `G`
  (`exists_finiteProjectivePatchingFunctor_iso_of_mul_toMatrix_eq`). When finite projective modules
  over `R₁` are free, this condition is also necessary
  (`essImage_finiteProjectivePatchingFunctor_iff_of_le`), for instance over a principal ideal domain
  (`essImage_finiteProjectivePatchingFunctor_iff`).

No map in the square has to be surjective, so not every object of the categorical pullback comes
from `R₁` in general. In the applications `R₁` is a ring of rational functions on the projective
line, and `R₂`, `R₃` and `R₄` are rings of functions on two charts and on their overlap.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoricalPullback Module
open scoped ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

open ModuleCat.ExtendScalars (oneTmul)

variable {R₁ R₂ R₃ R₄ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
  {σ₁ : R₁ →+* R₁} {σ₂ : R₂ →+* R₂} {σ₃ : R₃ →+* R₃} {σ₄ : R₄ →+* R₄}
  {i : R₁ →+* R₂} {hi : i.comp σ₁ = σ₂.comp i} {f' : R₂ →+* R₄} {hf' : f'.comp σ₂ = σ₄.comp f'}
  {f : R₁ →+* R₃} {hf : f.comp σ₁ = σ₃.comp f} {j : R₃ →+* R₄} {hj : j.comp σ₃ = σ₄.comp j}
  (hsq : f'.comp i = j.comp f)

section Morphisms

variable (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
include hcart

/-- **Patching horizontal maps.** Over a fibre-product square, a pair of horizontal maps between the
scalar extensions of `M` and of a flat module `N` to `R₂` and to `R₃` which agree over `R₄` comes
from exactly one horizontal map `M ⟶ N`. -/
theorem existsUnique_extendScalars_map_eq_and_map_eq {M N : FrobeniusModuleCat σ₁}
    [Module.Flat R₁ N.carrier] (u : (extendScalars i hi).obj M ⟶ (extendScalars i hi).obj N)
    (v : (extendScalars f hf).obj M ⟶ (extendScalars f hf).obj N)
    (huv : (extendScalars f' hf').map u ≫
        (extendScalarsSquareIso (hf := hf) (hi := hi) (hj := hj) hsq).hom.app N =
      (extendScalarsSquareIso (hf' := hf') (hf := hf) (hi := hi) hsq).hom.app M ≫
        (extendScalars j hj).map v) :
    ∃! g : M ⟶ N, (extendScalars i hi).map g = u ∧ (extendScalars f hf).map g = v := by
  have huv' : (ModuleCat.extendScalars f').map u.hom.f ≫
        (ModuleCat.extendScalarsSquareIso i f' f j hsq).hom.app N.carrier =
      (ModuleCat.extendScalarsSquareIso i f' f j hsq).hom.app M.carrier ≫
        (ModuleCat.extendScalars j).map v.hom.f := by
    have h := congr(($huv).hom.f)
    rw [comp_hom_f, comp_hom_f, extendScalarsSquareIso_hom_app_hom_f,
      extendScalarsSquareIso_hom_app_hom_f, extendScalars_map_hom_f, extendScalars_map_hom_f] at h
    exact h
  obtain ⟨g, ⟨hgu, hgv⟩, huniq⟩ :=
    ModuleCat.existsUnique_extendScalars_map_eq_and_map_eq hsq hcart u.hom.f v.hom.f huv'
  refine ⟨homMkOfFrobenius g fun m ↦ ?_, ⟨hom_ext ?_, hom_ext ?_⟩, fun g' hg' ↦ hom_ext ?_⟩
  · -- Both sides have the same images `1 ⊗ _` over `R₂` and over `R₃`.
    refine (ModuleCat.existsUnique_oneTmul_eq_and_oneTmul_eq hsq hcart N.carrier
      (ModuleCat.extendScalarsSquareIso_hom_app_oneTmul_oneTmul _ _ _ _ hsq N.carrier
        (N.frobenius (g m)))).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · exact oneTmul_map_frobenius i hi g u hgu m
    · exact oneTmul_map_frobenius f hf g v hgv m
  · rw [extendScalars_map_hom_f, homMkOfFrobenius_hom_f, hgu]
  · rw [extendScalars_map_hom_f, homMkOfFrobenius_hom_f, hgv]
  · rw [homMkOfFrobenius_hom_f]
    exact huniq _ ⟨by rw [← extendScalars_map_hom_f i hi, hg'.1],
      by rw [← extendScalars_map_hom_f f hf, hg'.2]⟩

end Morphisms

/-! ### The patching functor on finite projective modules -/

variable (hf hf' hi hj) in
/-- The **patching functor** of an equivariant commutative square: it sends a finite projective
module `M` over `R₁` to its scalar extensions to `R₂` and `R₃` with the comparison
`extendScalarsFiniteProjectiveSquareIso` of their extensions to `R₄`, and a horizontal map to the
pair of its extensions. -/
noncomputable abbrev finiteProjectivePatchingFunctor :
    (isFiniteProjective σ₁).FullSubcategory ⥤
      (extendScalarsFiniteProjective f' hf') ⊡ (extendScalarsFiniteProjective j hj) :=
  CategoricalPullback.patchingFunctor
    (extendScalarsFiniteProjectiveSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq)

/-- The comparison isomorphism of the image of `M` is the square comparison of `M`. -/
theorem finiteProjectivePatchingFunctor_obj_iso_hom_hom
    (M : (isFiniteProjective σ₁).FullSubcategory) :
    ((finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M).iso.hom.hom =
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M.obj := by
  rw [patchingFunctor_obj_iso, Iso.app_hom, extendScalarsFiniteProjectiveSquareIso_hom_app_hom]

-- `simp↓`: `extendScalarsSquareIso_hom_app` would otherwise expand the comparison first.
/-- The underlying module map of the comparison isomorphism of the image of `M` is
`ModuleCat.extendScalarsSquareIso`. -/
@[simp↓]
theorem finiteProjectivePatchingFunctor_obj_iso_hom_hom_hom_f
    (M : (isFiniteProjective σ₁).FullSubcategory) :
    ((finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M).iso.hom.hom.hom.f =
      (ModuleCat.extendScalarsSquareIso i f' f j hsq).hom.app M.obj.carrier := by
  rw [finiteProjectivePatchingFunctor_obj_iso_hom_hom, extendScalarsSquareIso_hom_app_hom_f]

-- `simp↓`: `extendScalarsSquareIso_hom_app` would otherwise expand the comparison first.
/-- The comparison isomorphism of the image of `M` sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
@[simp↓]
theorem finiteProjectivePatchingFunctor_obj_iso_hom_oneTmul_oneTmul
    (M : (isFiniteProjective σ₁).FullSubcategory) (m : M.obj.carrier) :
    ((finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M).iso.hom.hom.hom.f.hom
        (oneTmul f' _ (oneTmul i M.obj.carrier m)) =
      oneTmul j _ (oneTmul f M.obj.carrier m) := by
  rw [finiteProjectivePatchingFunctor_obj_iso_hom_hom]
  exact extendScalarsSquareIso_hom_app_oneTmul_oneTmul hsq M.obj m

variable {T : (extendScalarsFiniteProjective f' hf') ⊡ (extendScalarsFiniteProjective j hj)}

/-- The compatibility of a pair of maps with the comparison isomorphisms of two objects of the
categorical pullback, in terms of the underlying horizontal maps. -/
theorem extendScalarsFiniteProjective_map_comp_iso_hom_eq_iff
    {X Y : (extendScalarsFiniteProjective f' hf') ⊡ (extendScalarsFiniteProjective j hj)}
    (u : X.fst ⟶ Y.fst) (v : X.snd ⟶ Y.snd) :
    (extendScalarsFiniteProjective f' hf').map u ≫ Y.iso.hom =
        X.iso.hom ≫ (extendScalarsFiniteProjective j hj).map v ↔
      (extendScalars f' hf').map u.hom ≫ Y.iso.hom.hom =
        X.iso.hom.hom ≫ (extendScalars j hj).map v.hom := by
  rw [← extendScalarsFiniteProjective_map_hom, ← extendScalarsFiniteProjective_map_hom,
    ← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom]
  exact ⟨congrArg _, ObjectProperty.hom_ext _⟩

/-- Two maps out of the components of the image of `M` are compatible with the comparison
isomorphisms exactly when their underlying horizontal maps form a square over the square comparison
of `M`. -/
theorem finiteProjectivePatchingFunctor_map_comp_iso_hom_eq_iff
    {M : (isFiniteProjective σ₁).FullSubcategory}
    (u : ((finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M).fst ⟶ T.fst)
    (v : ((finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M).snd ⟶ T.snd) :
    (extendScalarsFiniteProjective f' hf').map u ≫ T.iso.hom =
        ((finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M).iso.hom ≫
          (extendScalarsFiniteProjective j hj).map v ↔
      (extendScalars f' hf').map u.hom ≫ T.iso.hom.hom =
        (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M.obj ≫
          (extendScalars j hj).map v.hom :=
  (extendScalarsFiniteProjective_map_comp_iso_hom_eq_iff u v).trans (Eq.congr_right
    (congrArg (· ≫ _) (finiteProjectivePatchingFunctor_obj_iso_hom_hom hsq M)))

section FullyFaithful

variable (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
include hcart

private theorem existsUnique_finiteProjectivePatchingFunctor_map_eq
    {M N : (isFiniteProjective σ₁).FullSubcategory}
    (φ : (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ⟶
      (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj N) :
    ∃! g : M ⟶ N, (finiteProjectivePatchingFunctor hi hf' hf hj hsq).map g = φ := by
  have : Module.Projective R₁ N.obj.carrier := (isFiniteProjective_iff.mp N.property).2
  have h := (finiteProjectivePatchingFunctor_map_comp_iso_hom_eq_iff hsq φ.fst φ.snd).mp φ.w
  rw [finiteProjectivePatchingFunctor_obj_iso_hom_hom] at h
  obtain ⟨g, hg, huniq⟩ := existsUnique_extendScalars_map_eq_and_map_eq (M := M.obj) (N := N.obj)
    hsq hcart φ.fst.hom φ.snd.hom h
  refine ⟨ObjectProperty.homMk g, CategoricalPullback.hom_ext (ObjectProperty.hom_ext _ ?_)
    (ObjectProperty.hom_ext _ ?_), fun g' hg' ↦ ObjectProperty.hom_ext _ (huniq _ ⟨?_, ?_⟩)⟩
  · rw [patchingFunctor_map_fst, extendScalarsFiniteProjective_map_hom, ObjectProperty.homMk_hom,
      hg.1]
  · rw [patchingFunctor_map_snd, extendScalarsFiniteProjective_map_hom, ObjectProperty.homMk_hom,
      hg.2]
  · rw [← hg', patchingFunctor_map_fst, extendScalarsFiniteProjective_map_hom]
  · rw [← hg', patchingFunctor_map_snd, extendScalarsFiniteProjective_map_hom]

/-- **The patching functor of a fibre-product square is fully faithful.** -/
noncomputable def fullyFaithfulFiniteProjectivePatchingFunctor :
    (finiteProjectivePatchingFunctor hi hf' hf hj hsq).FullyFaithful :=
  ((Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr fun _ _ ↦
    (Function.bijective_iff_existsUnique _).mpr
      (existsUnique_finiteProjectivePatchingFunctor_map_eq hsq hcart)).some

end FullyFaithful

section EssImage

section ModuleIso

variable {X Y : (extendScalarsFiniteProjective f' hf') ⊡ (extendScalarsFiniteProjective j hj)}

/-- The isomorphism of underlying modules over `R₂` of an isomorphism in the categorical
pullback. -/
private noncomputable def fstModuleIso (e : X ≅ Y) : X.fst.obj.carrier ≅ Y.fst.obj.carrier :=
  (π₁ _ _ ⋙ (isFiniteProjective σ₂).ι ⋙ forget σ₂).mapIso e

/-- The isomorphism of underlying modules over `R₃` of an isomorphism in the categorical
pullback. -/
private noncomputable def sndModuleIso (e : X ≅ Y) : X.snd.obj.carrier ≅ Y.snd.obj.carrier :=
  (π₂ _ _ ⋙ (isFiniteProjective σ₃).ι ⋙ forget σ₃).mapIso e

private theorem fstModuleIso_hom (e : X ≅ Y) : (fstModuleIso e).hom = e.hom.fst.hom.hom.f := by
  rw [fstModuleIso, Functor.mapIso_hom, Functor.comp_map, Functor.comp_map, forget_map,
    ObjectProperty.ι_map, π₁_map]

private theorem fstModuleIso_inv (e : X ≅ Y) : (fstModuleIso e).inv = e.inv.fst.hom.hom.f := by
  rw [fstModuleIso, Functor.mapIso_inv, Functor.comp_map, Functor.comp_map, forget_map,
    ObjectProperty.ι_map, π₁_map]

private theorem sndModuleIso_hom (e : X ≅ Y) : (sndModuleIso e).hom = e.hom.snd.hom.hom.f := by
  rw [sndModuleIso, Functor.mapIso_hom, Functor.comp_map, Functor.comp_map, forget_map,
    ObjectProperty.ι_map, π₂_map]

private theorem sndModuleIso_inv (e : X ≅ Y) : (sndModuleIso e).inv = e.inv.snd.hom.hom.f := by
  rw [sndModuleIso, Functor.mapIso_inv, Functor.comp_map, Functor.comp_map, forget_map,
    ObjectProperty.ι_map, π₂_map]

end ModuleIso

section Reconstruction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Patching along matched bases.** Over a fibre-product square, let the components of an object
`T` of the categorical pullback have bases `b` and `c` with the same finite index type, such that
the comparison isomorphism over `R₄` sends `1 ⊗ bₖ` to `1 ⊗ cₖ`. Then `T` comes from a module over
`R₁` with a basis `d` in which its system matrix restricts to the system matrices of the two
components in `b` and `c`. The isomorphism sends `1 ⊗ dₖ` to `bₖ` over `R₂` and to `cₖ` over
`R₃`. -/
theorem exists_finiteProjectivePatchingFunctor_iso_of_basis
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    (b : Basis ι R₂ T.fst.obj.carrier) (c : Basis ι R₃ T.snd.obj.carrier)
    (hbc : ∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b k)) = oneTmul j _ (c k)) :
    ∃ (M : (isFiniteProjective σ₁).FullSubcategory) (d : Basis ι R₁ M.obj.carrier)
      (e : (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ≅ T),
      Matrix.GeneralLinearGroup.map i (M.obj.systemMatrix d) = T.fst.obj.systemMatrix b ∧
      Matrix.GeneralLinearGroup.map f (M.obj.systemMatrix d) = T.snd.obj.systemMatrix c ∧
      (∀ k, e.hom.fst.hom.hom.f.hom (oneTmul i M.obj.carrier (d k)) = b k) ∧
      ∀ k, e.hom.snd.hom.hom.f.hom (oneTmul f M.obj.carrier (d k)) = c k := by
  -- The system matrices in the two bases agree over `R₄`, so they come from a matrix `A` over `R₁`.
  have hBC : Matrix.GeneralLinearGroup.map f' (T.fst.obj.systemMatrix b) =
      Matrix.GeneralLinearGroup.map j (T.snd.obj.systemMatrix c) := by
    rw [← systemMatrix_extendScalarsBasis b f' hf', ← systemMatrix_extendScalarsBasis c j hj]
    refine Units.ext (Matrix.ext fun k l ↦ systemMatrix_apply_eq_of_map_basis _ _ T.iso.hom.hom
      (.refl _) (fun k ↦ ?_) k l)
    exact (congrArg _ (extendScalarsBasis_apply f' hf' b k)).trans
      ((hbc k).trans (extendScalarsBasis_apply j hj c k).symm)
  obtain ⟨A, ⟨hAB, hAC⟩, -⟩ :=
    Matrix.GeneralLinearGroup.existsUnique_map_eq_and_map_eq hcart hBC
  -- The module `M` with matrix `A` extends to the two components of `T`.
  obtain ⟨M, d, rfl⟩ := exists_systemMatrix_eq σ₁ A
  let M' : (isFiniteProjective σ₁).FullSubcategory :=
    ⟨M, isFiniteProjective_iff.mpr ⟨Module.Finite.of_basis d, Module.Projective.of_basis d⟩⟩
  have hu := extendScalarsIsoOfSystemMatrixEq_hom_hom_f_oneTmul d i hi b hAB
  have hv := extendScalarsIsoOfSystemMatrixEq_hom_hom_f_oneTmul d f hf c hAC
  have hw := (map_comp_eq_extendScalarsSquareIso_hom_app_comp_map_iff d hsq
    T.iso.hom.hom _ _).mpr fun k ↦
      (congrArg (fun x ↦ T.iso.hom.hom.hom.f.hom (oneTmul f' _ x)) (hu k)).trans
        ((hbc k).trans (congrArg (oneTmul j _) (hv k).symm))
  exact ⟨M', d, CategoricalPullback.mkIso
    ((isFiniteProjective σ₂).isoMk (extendScalarsIsoOfSystemMatrixEq d i hi b hAB))
    ((isFiniteProjective σ₃).isoMk (extendScalarsIsoOfSystemMatrixEq d f hf c hAC))
    ((finiteProjectivePatchingFunctor_map_comp_iso_hom_eq_iff hsq (M := M') _ _).mpr hw),
      hAB, hAC, hu, hv⟩

/-- For bases `b`, `c` of the two components of `T` and matched bases `b'`, `c'`, all with the same
index type, the matrix `P` of the comparison isomorphism in `b` and `c` is `G⁻¹ F` for the changes
of basis `F` and `G`. -/
private theorem forall_iso_hom_eq_iff_mul_toMatrix_eq (b b' : Basis ι R₂ T.fst.obj.carrier)
    (c c' : Basis ι R₃ T.snd.obj.carrier) :
    (∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b' k)) = oneTmul j _ (c' k)) ↔
      (c'.toMatrix c).map j * LinearMap.toMatrix (extendScalarsBasis f' hf' b)
        (extendScalarsBasis j hj c) T.iso.hom.hom.hom.f.hom = (b'.toMatrix b).map f' := by
  have hiff : (∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b' k)) = oneTmul j _ (c' k)) ↔
      LinearMap.toMatrix (extendScalarsBasis f' hf' b') (extendScalarsBasis j hj c')
        T.iso.hom.hom.hom.f.hom = 1 := by
    rw [LinearMap.toMatrix_eq_one_iff]
    exact forall_congr' fun k ↦ Eq.congr
      (congrArg T.iso.hom.hom.hom.f.hom (extendScalarsBasis_apply f' hf' b' k).symm)
      (extendScalarsBasis_apply j hj c' k).symm
  rw [hiff, ← extendScalarsBasis_toMatrix_extendScalarsBasis j hj,
    basis_toMatrix_mul_linearMap_toMatrix,
    ← linearMap_toMatrix_mul_basis_toMatrix (extendScalarsBasis f' hf' b)
      (extendScalarsBasis f' hf' b'),
    extendScalarsBasis_toMatrix_extendScalarsBasis, (b'.isUnit_toMatrix_map b f').mul_eq_right]

/-- **Patching along a matrix factorization.** Over a fibre-product square, let the components of an
object `T` of the categorical pullback have bases `b` and `c` with the same finite index type and
with system matrices `B` and `C`, and let `P` be the matrix of the comparison isomorphism in the
bases `1 ⊗ bₖ` and `1 ⊗ cₖ`. If `G P = F` over `R₄` for invertible matrices `F` over `R₂` and `G`
over `R₃`, then `T` comes from a module over `R₁` with a basis `d` in which its system matrix
restricts to the gauge transforms `σ₂(F) B F⁻¹` and `σ₃(G) C G⁻¹`. The inverse of the isomorphism
has matrix `F` in the bases `b` and `1 ⊗ dₖ`, and matrix `G` in the bases `c` and `1 ⊗ dₖ`. -/
theorem exists_finiteProjectivePatchingFunctor_iso_of_mul_toMatrix_eq
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    (b : Basis ι R₂ T.fst.obj.carrier) (c : Basis ι R₃ T.snd.obj.carrier)
    {F : GL ι R₂} {G : GL ι R₃}
    (h : G.val.map j * LinearMap.toMatrix (extendScalarsBasis f' hf' b)
      (extendScalarsBasis j hj c) T.iso.hom.hom.hom.f.hom = F.val.map f') :
    ∃ (M : (isFiniteProjective σ₁).FullSubcategory) (d : Basis ι R₁ M.obj.carrier)
      (e : (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ≅ T),
      Matrix.GeneralLinearGroup.map i (M.obj.systemMatrix d) =
        Matrix.GeneralLinearGroup.map σ₂ F * T.fst.obj.systemMatrix b * F⁻¹ ∧
      Matrix.GeneralLinearGroup.map f (M.obj.systemMatrix d) =
        Matrix.GeneralLinearGroup.map σ₃ G * T.snd.obj.systemMatrix c * G⁻¹ ∧
      LinearMap.toMatrix b (extendScalarsBasis i hi d) e.inv.fst.hom.hom.f.hom = F.val ∧
      LinearMap.toMatrix c (extendScalarsBasis f hf d) e.inv.snd.hom.hom.f.hom = G.val := by
  obtain ⟨b', hb'⟩ := b.exists_toMatrix_eq F
  obtain ⟨c', hc'⟩ := c.exists_toMatrix_eq G
  obtain ⟨M, d, e, hB, hC, hb, hc⟩ := exists_finiteProjectivePatchingFunctor_iso_of_basis hsq hcart
    b' c' ((forall_iso_hom_eq_iff_mul_toMatrix_eq b b' c c').mpr (by rw [hb', hc', h]))
  refine ⟨M, d, e, hB.trans (systemMatrix_eq_map_mul_mul_inv b b' hb'),
    hC.trans (systemMatrix_eq_map_mul_mul_inv c c' hc'), ?_, ?_⟩
  · rw [← hb']
    refine LinearMap.toMatrix_eq_basisToMatrix_of_forall_apply_eq b b' _ fun k ↦ ?_
    rw [← hb k, extendScalarsBasis_apply, ← fstModuleIso_hom, ← fstModuleIso_inv]
    exact (fstModuleIso e).hom_inv_id_apply _
  · rw [← hc']
    refine LinearMap.toMatrix_eq_basisToMatrix_of_forall_apply_eq c c' _ fun k ↦ ?_
    rw [← hc k, extendScalarsBasis_apply, ← sndModuleIso_hom, ← sndModuleIso_inv]
    exact (sndModuleIso e).hom_inv_id_apply _

end Reconstruction

/-- An object isomorphic to the image of `M` has bases, coming from a basis of `M`, which are
matched by its comparison isomorphism. -/
private theorem exists_basis_of_iso {ι : Type*} {M : (isFiniteProjective σ₁).FullSubcategory}
    (e : (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ≅ T)
    (d : Basis ι R₁ M.obj.carrier) :
    ∃ (b : Basis ι R₂ T.fst.obj.carrier) (c : Basis ι R₃ T.snd.obj.carrier),
      ∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b k)) = oneTmul j _ (c k) := by
  have hw := (map_comp_eq_extendScalarsSquareIso_hom_app_comp_map_iff d hsq T.iso.hom.hom _ _).mp
    ((finiteProjectivePatchingFunctor_map_comp_iso_hom_eq_iff hsq e.hom.fst e.hom.snd).mp e.hom.w)
  let b : Basis ι R₂ T.fst.obj.carrier :=
    (extendScalarsBasis i hi d).map (fstModuleIso e).toLinearEquiv
  let c : Basis ι R₃ T.snd.obj.carrier :=
    (extendScalarsBasis f hf d).map (sndModuleIso e).toLinearEquiv
  have hb (k : ι) : b k = e.hom.fst.hom.hom.f.hom (oneTmul i M.obj.carrier (d k)) := by
    refine (Basis.map_apply _ _ _).trans ((congrArg _ (extendScalarsBasis_apply i hi d k)).trans ?_)
    exact (Iso.toLinearEquiv_apply _ _).trans congr($(fstModuleIso_hom e).hom _)
  have hc (k : ι) : c k = e.hom.snd.hom.hom.f.hom (oneTmul f M.obj.carrier (d k)) := by
    refine (Basis.map_apply _ _ _).trans ((congrArg _ (extendScalarsBasis_apply f hf d k)).trans ?_)
    exact (Iso.toLinearEquiv_apply _ _).trans congr($(sndModuleIso_hom e).hom _)
  refine ⟨b, c, fun k ↦ ?_⟩
  rw [hb, hc]
  exact hw k

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over a fibre-product square for which finite projective modules over `R₁` are free, let `T` be
an object of the categorical pullback whose components have bases `b` and `c` with the same finite
index type, and let `P` be the matrix of its comparison isomorphism in the bases `1 ⊗ bₖ` and
`1 ⊗ cₖ`. Then `T` comes from a module over `R₁` exactly when `G P = F` over `R₄` for some
invertible matrices `F` over `R₂` and `G` over `R₃`. For a local ring `R₁` the hypothesis `hfree` is
`isFiniteProjective_eq_isFiniteFree`. -/
theorem essImage_finiteProjectivePatchingFunctor_iff_of_le
    (hfree : isFiniteProjective σ₁ ≤ isFiniteFree σ₁)
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    (b : Basis ι R₂ T.fst.obj.carrier) (c : Basis ι R₃ T.snd.obj.carrier) :
    (finiteProjectivePatchingFunctor hi hf' hf hj hsq).essImage T ↔
      ∃ (F : GL ι R₂) (G : GL ι R₃),
        G.val.map j * LinearMap.toMatrix (extendScalarsBasis f' hf' b)
          (extendScalarsBasis j hj c) T.iso.hom.hom.hom.f.hom = F.val.map f' := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    rcases subsingleton_or_nontrivial R₄ with h₄ | h₄
    · -- Any two matrices over the zero ring agree.
      exact ⟨1, 1, Subsingleton.elim _ _⟩
    have := f'.domain_nontrivial
    have := i.domain_nontrivial
    obtain ⟨_, _⟩ := isFiniteFree_iff.mp (hfree _ M.property)
    obtain ⟨b₀, c₀, hbc⟩ := exists_basis_of_iso hsq e (Module.finBasis R₁ M.obj.carrier)
    let g := b₀.indexEquiv b
    refine ⟨(LinearEquiv.refl R₂ _).toMatrixGL b (b₀.reindex g),
      (LinearEquiv.refl R₃ _).toMatrixGL c (c₀.reindex g), ?_⟩
    rw [LinearEquiv.coe_toMatrixGL, LinearEquiv.coe_toMatrixGL, LinearEquiv.refl_toLinearMap,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id_eq_basis_toMatrix,
      LinearMap.toMatrix_id_eq_basis_toMatrix]
    exact (forall_iso_hom_eq_iff_mul_toMatrix_eq b _ c _).mp fun k ↦ by
      rw [Basis.reindex_apply, Basis.reindex_apply]
      exact hbc _
  · rintro ⟨F, G, h⟩
    obtain ⟨M, -, e, -⟩ :=
      exists_finiteProjectivePatchingFunctor_iso_of_mul_toMatrix_eq hsq hcart b c h
    exact ⟨M, ⟨e⟩⟩

/-- Over a fibre-product square whose corner `R₁` is a principal ideal domain, let `T` be an object
of the categorical pullback whose components have bases `b` and `c` with the same finite index type,
and let `P` be the matrix of its comparison isomorphism in the bases `1 ⊗ bₖ` and `1 ⊗ cₖ`. Then `T`
comes from a module over `R₁` exactly when `G P = F` over `R₄` for some invertible matrices `F` over
`R₂` and `G` over `R₃`. -/
theorem essImage_finiteProjectivePatchingFunctor_iff [IsDomain R₁] [IsPrincipalIdealRing R₁]
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    (b : Basis ι R₂ T.fst.obj.carrier) (c : Basis ι R₃ T.snd.obj.carrier) :
    (finiteProjectivePatchingFunctor hi hf' hf hj hsq).essImage T ↔
      ∃ (F : GL ι R₂) (G : GL ι R₃),
        G.val.map j * LinearMap.toMatrix (extendScalarsBasis f' hf' b)
          (extendScalarsBasis j hj c) T.iso.hom.hom.hom.f.hom = F.val.map f' :=
  essImage_finiteProjectivePatchingFunctor_iff_of_le hsq (fun M hM ↦ by
    obtain ⟨_, _⟩ := isFiniteProjective_iff.mp hM
    exact isFiniteFree_iff.mpr ⟨inferInstance, Module.free_of_finite_type_torsion_free'⟩)
    hcart b c

end EssImage

end TauCeti.FrobeniusModuleCat
