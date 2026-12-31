/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PrincipalIdealDomain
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

section FullyFaithful

variable (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
include hcart

private theorem existsUnique_finiteProjectivePatchingFunctor_map_eq
    {M N : (isFiniteProjective σ₁).FullSubcategory}
    (φ : (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ⟶
      (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj N) :
    ∃! g : M ⟶ N, (finiteProjectivePatchingFunctor hi hf' hf hj hsq).map g = φ := by
  have : Module.Projective R₁ N.obj.carrier := (isFiniteProjective_iff.mp N.property).2
  have h : (extendScalars f' hf').map φ.fst.hom ≫
        (extendScalarsSquareIso (hf := hf) (hi := hi) (hj := hj) hsq).hom.app N.obj =
      (extendScalarsSquareIso (hf' := hf') (hf := hf) (hi := hi) hsq).hom.app M.obj ≫
        (extendScalars j hj).map φ.snd.hom := by
    rw [← extendScalarsFiniteProjectiveSquareIso_hom_app_hom_eq,
      ← extendScalarsFiniteProjectiveSquareIso_hom_app_hom_eq]
    exact congr(($(φ.w)).hom)
  obtain ⟨g, hg, huniq⟩ := existsUnique_extendScalars_map_eq_and_map_eq (M := M.obj) (N := N.obj)
    hsq hcart φ.fst.hom φ.snd.hom h
  refine ⟨ObjectProperty.homMk g, CategoricalPullback.hom_ext ?_ ?_, fun g' hg' ↦ ?_⟩
  · exact ObjectProperty.hom_ext _ ((extendScalarsFiniteProjective_map_hom i hi _).trans hg.1)
  · exact ObjectProperty.hom_ext _ ((extendScalarsFiniteProjective_map_hom f hf _).trans hg.2)
  · subst hg'
    exact ObjectProperty.hom_ext _ (huniq _ ⟨(extendScalarsFiniteProjective_map_hom i hi _).symm,
      (extendScalarsFiniteProjective_map_hom f hf _).symm⟩)

/-- **The patching functor of a fibre-product square is fully faithful.** -/
noncomputable def fullyFaithfulFiniteProjectivePatchingFunctor :
    (finiteProjectivePatchingFunctor hi hf' hf hj hsq).FullyFaithful :=
  ((Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr fun _ _ ↦
    (Function.bijective_iff_existsUnique _).mpr
      (existsUnique_finiteProjectivePatchingFunctor_map_eq hsq hcart)).some

end FullyFaithful

section EssImage

/-- A square of horizontal maps over the square comparison of `M` commutes exactly when the basis
vectors `1 ⊗ dₖ` of the two scalar extensions of `M` have the same images over `R₄`. -/
private theorem map_comp_eq_squareIso_comp_map_iff {ι : Type*} {M : FrobeniusModuleCat σ₁}
    (d : Basis ι R₁ M.carrier) {N₂ : FrobeniusModuleCat σ₂} {N₃ : FrobeniusModuleCat σ₃}
    (θ : (extendScalars f' hf').obj N₂ ⟶ (extendScalars j hj).obj N₃)
    (u : (extendScalars i hi).obj M ⟶ N₂) (v : (extendScalars f hf).obj M ⟶ N₃) :
    (extendScalars f' hf').map u ≫ θ =
        (extendScalarsSquareIso (hf := hf) (hi := hi) hsq).hom.app M ≫ (extendScalars j hj).map v ↔
      ∀ k, θ.hom.f.hom (oneTmul f' _ (u.hom.f.hom (oneTmul i M.carrier (d k)))) =
        oneTmul j _ (v.hom.f.hom (oneTmul f M.carrier (d k))) := by
  let B := extendScalarsBasis f' hf' (extendScalarsBasis i hi d)
  have hB (k : ι) : B k = oneTmul f' _ (oneTmul i M.carrier (d k)) :=
    (extendScalarsBasis_apply f' hf' _ k).trans
      (congrArg (oneTmul f' _) (extendScalarsBasis_apply i hi d k))
  have hcomp {A B C : FrobeniusModuleCat σ₄} (φ : A ⟶ B) (ψ : B ⟶ C) (x : A.carrier) :
      (φ ≫ ψ).hom.f.hom x = ψ.hom.f.hom (φ.hom.f.hom x) := by
    rw [comp_hom_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- The values of the two composites on the basis `1 ⊗ (1 ⊗ dₖ)`.
  have hl (k : ι) : ((extendScalars f' hf').map u ≫ θ).hom.f.hom (B k) =
      θ.hom.f.hom (oneTmul f' _ (u.hom.f.hom (oneTmul i M.carrier (d k)))) := by
    refine (congrArg _ (hB k)).trans ((hcomp _ _ _).trans ?_)
    exact congrArg θ.hom.f.hom (extendScalars_map_hom_f_oneTmul f' hf' u _)
  have hr (k : ι) : ((extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) hsq).hom.app M ≫
      (extendScalars j hj).map v).hom.f.hom (B k) =
        oneTmul j _ (v.hom.f.hom (oneTmul f M.carrier (d k))) := by
    refine (congrArg _ (hB k)).trans ((hcomp _ _ _).trans ?_)
    exact (congrArg ((extendScalars j hj).map v).hom.f.hom
      (extendScalarsSquareIso_hom_app_oneTmul_oneTmul hsq M (d k))).trans
        (extendScalars_map_hom_f_oneTmul j hj v _)
  refine ⟨fun h k ↦ (hl k).symm.trans (h ▸ hr k), fun h ↦ ?_⟩
  exact hom_ext (ModuleCat.hom_ext (B.ext fun k ↦ (hl k).trans ((h k).trans (hr k).symm)))

/-- The linear equivalence underlying an isomorphism of finite projective modules. -/
private theorem exists_linearEquiv_of_iso {R : Type u} [CommRing R] {σ : R →+* R}
    {X Y : (isFiniteProjective σ).FullSubcategory} (e : X ≅ Y) :
    ∃ E : X.obj.carrier ≃ₗ[R] Y.obj.carrier, (∀ x, E x = e.hom.hom.hom.f.hom x) ∧
      ∀ y, E.symm y = e.inv.hom.hom.f.hom y := by
  let e' := (forget σ).mapIso ((isFiniteProjective σ).ι.mapIso e)
  have hhom : e'.hom = e.hom.hom.hom.f := by
    rw [Functor.mapIso_hom, Functor.mapIso_hom, forget_map, ObjectProperty.ι_map]
  have hinv : e'.symm.hom = e.inv.hom.hom.f := by
    rw [Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_inv, forget_map, ObjectProperty.ι_map]
  exact ⟨e'.toLinearEquiv, fun x ↦ (Iso.toLinearEquiv_apply e' x).trans congr(($hhom).hom x),
    fun y ↦ (congr($(Iso.toLinearEquiv_symm e') y)).trans
      ((Iso.toLinearEquiv_apply e'.symm y).trans congr(($hinv).hom y))⟩

variable {T : (extendScalarsFiniteProjective f' hf') ⊡ (extendScalarsFiniteProjective j hj)}

/-- The linear equivalences underlying the two components of an isomorphism from the image of `M`,
as maps out of the scalar extensions of `M`. -/
private theorem exists_linearEquiv_of_patchingFunctor_obj_iso
    {M : (isFiniteProjective σ₁).FullSubcategory}
    (e : (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ≅ T) :
    ∃ (E₂ : ((extendScalars i hi).obj M.obj).carrier ≃ₗ[R₂] T.fst.obj.carrier)
      (E₃ : ((extendScalars f hf).obj M.obj).carrier ≃ₗ[R₃] T.snd.obj.carrier),
      (∀ x, E₂ x = e.hom.fst.hom.hom.f.hom x) ∧ (∀ y, E₂.symm y = e.inv.fst.hom.hom.f.hom y) ∧
        (∀ x, E₃ x = e.hom.snd.hom.hom.f.hom x) ∧ ∀ y, E₃.symm y = e.inv.snd.hom.hom.f.hom y := by
  obtain ⟨E₂, hE₂, hE₂'⟩ := exists_linearEquiv_of_iso ((π₁ _ _).mapIso e)
  obtain ⟨E₃, hE₃, hE₃'⟩ := exists_linearEquiv_of_iso ((π₂ _ _).mapIso e)
  simp only [Functor.mapIso_hom, Functor.mapIso_inv, π₁_map, π₂_map] at hE₂ hE₂' hE₃ hE₃'
  exact ⟨E₂, E₃, hE₂, hE₂', hE₃, hE₃'⟩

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
  have hw := (map_comp_eq_squareIso_comp_map_iff hsq d T.iso.hom.hom _ _).mpr fun k ↦
    (congrArg (fun x ↦ T.iso.hom.hom.hom.f.hom (oneTmul f' _ x)) (hu k)).trans
      ((hbc k).trans (congrArg (oneTmul j _) (hv k).symm))
  exact ⟨M', d, CategoricalPullback.mkIso
    ((isFiniteProjective σ₂).isoMk (extendScalarsIsoOfSystemMatrixEq d i hi b hAB))
    ((isFiniteProjective σ₃).isoMk (extendScalarsIsoOfSystemMatrixEq d f hf c hAC))
    (ObjectProperty.hom_ext _ (hw.trans (congrArg (· ≫ _)
      (extendScalarsFiniteProjectiveSquareIso_hom_app_hom_eq hsq M').symm))), hAB, hAC, hu, hv⟩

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
  obtain ⟨E₂, E₃, hE₂, hE₂', hE₃, hE₃'⟩ := exists_linearEquiv_of_patchingFunctor_obj_iso hsq e
  refine ⟨M, d, e, hB.trans (systemMatrix_eq_map_mul_mul_inv b b' hb'),
    hC.trans (systemMatrix_eq_map_mul_mul_inv c c' hc'), ?_, ?_⟩
  · rw [← hb']
    refine LinearMap.toMatrix_eq_basisToMatrix_of_forall_apply_eq b b' _ fun k ↦ ?_
    refine (hE₂' _).symm.trans (E₂.symm_apply_eq.mpr ?_)
    exact ((congrArg E₂ (extendScalarsBasis_apply i hi d k)).trans ((hE₂ _).trans (hb k))).symm
  · rw [← hc']
    refine LinearMap.toMatrix_eq_basisToMatrix_of_forall_apply_eq c c' _ fun k ↦ ?_
    refine (hE₃' _).symm.trans (E₃.symm_apply_eq.mpr ?_)
    exact ((congrArg E₃ (extendScalarsBasis_apply f hf d k)).trans ((hE₃ _).trans (hc k))).symm

end Reconstruction

/-- An object isomorphic to the image of `M` has bases, coming from a basis of `M`, which are
matched by its comparison isomorphism. -/
private theorem exists_basis_of_iso {ι : Type*} {M : (isFiniteProjective σ₁).FullSubcategory}
    (e : (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ≅ T)
    (d : Basis ι R₁ M.obj.carrier) :
    ∃ (b : Basis ι R₂ T.fst.obj.carrier) (c : Basis ι R₃ T.snd.obj.carrier),
      ∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b k)) = oneTmul j _ (c k) := by
  obtain ⟨E₂, E₃, hE₂, -, hE₃, -⟩ := exists_linearEquiv_of_patchingFunctor_obj_iso hsq e
  have hw : (extendScalars f' hf').map e.hom.fst.hom ≫ T.iso.hom.hom =
      (extendScalarsSquareIso (hf := hf) (hi := hi) (hf' := hf') (hj := hj) hsq).hom.app M.obj ≫
        (extendScalars j hj).map e.hom.snd.hom := by
    rw [← extendScalarsFiniteProjectiveSquareIso_hom_app_hom_eq]
    exact congr(($(e.hom.w)).hom)
  refine ⟨(extendScalarsBasis i hi d).map E₂, (extendScalarsBasis f hf d).map E₃, fun k ↦ ?_⟩
  rw [Basis.map_apply, Basis.map_apply, extendScalarsBasis_apply, extendScalarsBasis_apply]
  exact (congrArg (fun x ↦ T.iso.hom.hom.hom.f.hom (oneTmul f' _ x)) (hE₂ _)).trans
    (((map_comp_eq_squareIso_comp_map_iff hsq d T.iso.hom.hom _ _).mp hw k).trans
      (congrArg (oneTmul j _) (hE₃ _).symm))

/-- Over a fibre-product square with nonzero corner `R₁`, one of `R₂` and `R₃` is nonzero. So if a
module over `R₂` and a module over `R₃` have bases indexed by `κ`, and also have bases indexed by
`ι`, then `κ` and `ι` are in bijection, by comparing the bases over a nonzero side. -/
private theorem nonempty_equiv_of_basis_of_basis [Nontrivial R₁]
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    {M₂ M₃ ι κ : Type*} [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup M₃] [Module R₃ M₃]
    (b : Basis κ R₂ M₂) (b' : Basis ι R₂ M₂) (c : Basis κ R₃ M₃) (c' : Basis ι R₃ M₃) :
    Nonempty (κ ≃ ι) := by
  rcases subsingleton_or_nontrivial R₂ with h₂ | h₂
  · rcases subsingleton_or_nontrivial R₃ with h₃ | h₃
    · exact absurd ((hcart 0 0 (by simp)).unique ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩) (zero_ne_one' R₁)
    · exact ⟨c.indexEquiv c'⟩
  · exact ⟨b.indexEquiv b'⟩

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
    rcases subsingleton_or_nontrivial R₁ with h₁ | h₁
    · -- All four rings are zero, so any two matrices over `R₄` agree.
      have := (f'.comp i).codomain_trivial
      exact ⟨1, 1, Subsingleton.elim _ _⟩
    obtain ⟨_, _⟩ := isFiniteFree_iff.mp (hfree _ M.property)
    obtain ⟨b₀, c₀, hbc⟩ := exists_basis_of_iso hsq e (Module.finBasis R₁ M.obj.carrier)
    obtain ⟨g⟩ := nonempty_equiv_of_basis_of_basis hcart b₀ b c₀ c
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
