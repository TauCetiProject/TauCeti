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
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Patching
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Pullback
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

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
  comparison isomorphism in any two bases has the form `G⁻¹ F` with `F` invertible over `R₂` and `G`
  invertible over `R₃`; the system matrix over `R₁` is then the common gauge transform by `F` and
  by `G` (`exists_finiteProjectivePatchingFunctor_iso_of_mul_toMatrix_eq`). Over a principal ideal
  domain `R₁` this condition is also necessary (`essImage_finiteProjectivePatchingFunctor_iff`).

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

/-- The square comparison sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
theorem extendScalarsSquareIso_hom_app_oneTmul_oneTmul (M : FrobeniusModuleCat σ₁)
    (m : M.carrier) :
    ((extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app
        M).hom.f.hom (oneTmul f' _ (oneTmul i M.carrier m)) =
      oneTmul j _ (oneTmul f M.carrier m) := by
  rw [extendScalarsSquareIso_hom_app_hom_f]
  exact ModuleCat.extendScalarsSquareIso_hom_app_oneTmul_oneTmul hsq M.carrier m

section Morphisms

/-- If the scalar extension of a linear map is horizontal, then the map is horizontal after passing
to the elements `1 ⊗ n`. -/
private theorem oneTmul_map_frobenius {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R}
    {τ : S →+* S} (k : R →+* S) (hk : k.comp σ = τ.comp k) {M N : FrobeniusModuleCat σ}
    (g : M.carrier ⟶ N.carrier) (w : (extendScalars k hk).obj M ⟶ (extendScalars k hk).obj N)
    (hw : (ModuleCat.extendScalars k).map g = w.hom.f) (m : M.carrier) :
    oneTmul k N.carrier (g (M.frobenius m)) = oneTmul k N.carrier (N.frobenius (g m)) := by
  have hg (x : M.carrier) : oneTmul k N.carrier (g x) = w.hom.f (oneTmul k M.carrier x) :=
    (ModuleCat.ExtendScalars.map_oneTmul k g x).symm.trans congr(($hw).hom (oneTmul k _ x))
  rw [hg, ← extendScalars_frobenius_oneTmul k hk N, hg]
  exact (congrArg _ (extendScalars_frobenius_oneTmul k hk M m).symm).trans (map_frobenius w _)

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
      (ModuleCat.extendScalarsSquareIso_hom_app_oneTmul_oneTmul hsq N.carrier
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

variable {T : (extendScalarsFiniteProjective f' hf') ⊡ (extendScalarsFiniteProjective j hj)} {n : ℕ}

/-- Isomorphisms from the two scalar extensions of `M` to the components of `T` which send the
extensions of a basis of `M` to matched bases are compatible with the comparison isomorphism. -/
private theorem map_comp_iso_hom_eq_of_basis {M : FrobeniusModuleCat σ₁}
    {d : Basis (Fin n) R₁ M.carrier} {b : Fin n → T.fst.obj.carrier} {c : Fin n → T.snd.obj.carrier}
    (hbc : ∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b k)) = oneTmul j _ (c k))
    (u : (extendScalars i hi).obj M ⟶ T.fst.obj)
    (hu : ∀ k, u.hom.f.hom (oneTmul i M.carrier (d k)) = b k)
    (v : (extendScalars f hf).obj M ⟶ T.snd.obj)
    (hv : ∀ k, v.hom.f.hom (oneTmul f M.carrier (d k)) = c k) :
    (extendScalars f' hf').map u ≫ T.iso.hom.hom =
      (extendScalarsSquareIso (hf := hf) (hi := hi) (hf' := hf') (hj := hj) hsq).hom.app M ≫
        (extendScalars j hj).map v := by
  refine hom_ext (ModuleCat.hom_ext
    ((extendScalarsBasis f' hf' (extendScalarsBasis i hi d)).ext fun k ↦ ?_))
  rw [extendScalarsBasis_apply, extendScalarsBasis_apply]
  -- Both composites send `1 ⊗ (1 ⊗ dₖ)` to `1 ⊗ cₖ`.
  refine Eq.trans (b := oneTmul j _ (c k)) ?_ (Eq.symm ?_)
  · refine (congrArg T.iso.hom.hom.hom.f.hom
      (extendScalars_map_hom_f_oneTmul f' hf' u _)).trans ?_
    exact (congrArg (fun x ↦ T.iso.hom.hom.hom.f.hom (oneTmul f' _ x)) (hu k)).trans (hbc k)
  · refine (congrArg ((extendScalars j hj).map v).hom.f.hom
      (extendScalarsSquareIso_hom_app_oneTmul_oneTmul hsq M (d k))).trans ?_
    exact (extendScalars_map_hom_f_oneTmul j hj v _).trans (congrArg (oneTmul j _) (hv k))

/-- **Patching along matched bases.** Over a fibre-product square, let the components of an object
`T` of the categorical pullback have bases `b` and `c` such that the comparison isomorphism over
`R₄` sends `1 ⊗ bₖ` to `1 ⊗ cₖ`. Then `T` comes from a module over `R₁` with a basis in which its
system matrix restricts to the system matrices of the two components in `b` and `c`. -/
theorem exists_finiteProjectivePatchingFunctor_iso_of_basis
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    (b : Basis (Fin n) R₂ T.fst.obj.carrier) (c : Basis (Fin n) R₃ T.snd.obj.carrier)
    (hbc : ∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b k)) = oneTmul j _ (c k)) :
    ∃ (M : (isFiniteProjective σ₁).FullSubcategory) (d : Basis (Fin n) R₁ M.obj.carrier),
      Matrix.GeneralLinearGroup.map i (M.obj.systemMatrix d) = T.fst.obj.systemMatrix b ∧
      Matrix.GeneralLinearGroup.map f (M.obj.systemMatrix d) = T.snd.obj.systemMatrix c ∧
      Nonempty ((finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ≅ T) := by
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
  obtain ⟨M, d, rfl⟩ : ∃ (M : FrobeniusModuleCat σ₁) (d : Basis (Fin n) R₁ M.carrier),
      M.systemMatrix d = A :=
    ⟨ofSystemMatrix σ₁ (P := ModuleCat.of R₁ (Fin n → R₁)) (Pi.basisFun R₁ (Fin n)) A,
      Pi.basisFun R₁ (Fin n), systemMatrix_ofSystemMatrix σ₁ _ A⟩
  let M' : (isFiniteProjective σ₁).FullSubcategory :=
    ⟨M, isFiniteProjective_iff.mpr ⟨Module.Finite.of_basis d, Module.Projective.of_basis d⟩⟩
  have hw := map_comp_iso_hom_eq_of_basis hsq hbc _
    (extendScalarsIsoOfSystemMatrixEq_hom_hom_f_oneTmul d i hi b hAB) _
    (extendScalarsIsoOfSystemMatrixEq_hom_hom_f_oneTmul d f hf c hAC)
  refine ⟨M', d, hAB, hAC, ⟨CategoricalPullback.mkIso
    ((isFiniteProjective σ₂).isoMk (extendScalarsIsoOfSystemMatrixEq d i hi b hAB))
    ((isFiniteProjective σ₃).isoMk (extendScalarsIsoOfSystemMatrixEq d f hf c hAC))
    (ObjectProperty.hom_ext _ (hw.trans (congrArg (· ≫ _)
      (extendScalarsFiniteProjectiveSquareIso_hom_app_hom_eq hsq M').symm)))⟩⟩

/-- An object isomorphic to the image of `M` has bases, coming from a basis of `M`, which are
matched by its comparison isomorphism. -/
private theorem exists_basis_of_iso {ι : Type*} {M : (isFiniteProjective σ₁).FullSubcategory}
    (e : (finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ≅ T)
    (d : Basis ι R₁ M.obj.carrier) :
    ∃ (b : Basis ι R₂ T.fst.obj.carrier) (c : Basis ι R₃ T.snd.obj.carrier),
      ∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b k)) = oneTmul j _ (c k) := by
  -- The two components of `e`, as linear equivalences of the underlying modules.
  obtain ⟨E₂, hE₂⟩ : ∃ E : ((extendScalars i hi).obj M.obj).carrier ≃ₗ[R₂] T.fst.obj.carrier,
      ∀ x, E x = e.hom.fst.hom.hom.f.hom x :=
    ⟨((forget σ₂).mapIso ((isFiniteProjective σ₂).ι.mapIso
      ((π₁ _ _).mapIso e))).toLinearEquiv, fun _ ↦ rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ E : ((extendScalars f hf).obj M.obj).carrier ≃ₗ[R₃] T.snd.obj.carrier,
      ∀ x, E x = e.hom.snd.hom.hom.f.hom x :=
    ⟨((forget σ₃).mapIso ((isFiniteProjective σ₃).ι.mapIso
      ((π₂ _ _).mapIso e))).toLinearEquiv, fun _ ↦ rfl⟩
  refine ⟨(extendScalarsBasis i hi d).map E₂, (extendScalarsBasis f hf d).map E₃, fun k ↦ ?_⟩
  rw [Basis.map_apply, Basis.map_apply, extendScalarsBasis_apply, extendScalarsBasis_apply]
  have hw : (extendScalars f' hf').map e.hom.fst.hom ≫ T.iso.hom.hom =
      (extendScalarsSquareIso (hf := hf) (hi := hi) (hf' := hf') (hj := hj) hsq).hom.app M.obj ≫
        (extendScalars j hj).map e.hom.snd.hom := by
    rw [← extendScalarsFiniteProjectiveSquareIso_hom_app_hom_eq]
    exact congr(($(e.hom.w)).hom)
  refine (congrArg T.iso.hom.hom.hom.f.hom ((congrArg (oneTmul f' _) (hE₂ _)).trans
    (extendScalars_map_hom_f_oneTmul f' hf' e.hom.fst.hom _).symm)).trans ?_
  refine congr(($hw).hom.f.hom (oneTmul f' _ (oneTmul i _ (d k)))).trans ?_
  refine (congrArg ((extendScalars j hj).map e.hom.snd.hom).hom.f.hom
    (extendScalarsSquareIso_hom_app_oneTmul_oneTmul hsq M.obj (d k))).trans ?_
  exact (extendScalars_map_hom_f_oneTmul j hj e.hom.snd.hom _).trans
    (congrArg (oneTmul j _) (hE₃ _).symm)

/-- Over a fibre-product square with nonzero corner, the sizes of bases of a module over `R₂` and of
a module over `R₃` are determined by either module. -/
private theorem card_eq_of_basis_of_basis [Nontrivial R₁]
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    {M₂ M₃ : Type*} [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup M₃] [Module R₃ M₃] {m n : ℕ}
    (b : Basis (Fin m) R₂ M₂) (b' : Basis (Fin n) R₂ M₂) (c : Basis (Fin m) R₃ M₃)
    (c' : Basis (Fin n) R₃ M₃) : m = n := by
  rcases subsingleton_or_nontrivial R₂ with h₂ | h₂
  · rcases subsingleton_or_nontrivial R₃ with h₃ | h₃
    · exact absurd ((hcart 0 0 (by simp)).unique ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩) (zero_ne_one' R₁)
    · simpa using Fintype.card_congr (c.indexEquiv c')
  · simpa using Fintype.card_congr (b.indexEquiv b')

/-- For bases `b`, `c` of the two components of `T` and matched bases `b'`, `c'`, the matrix `P` of
the comparison isomorphism in `b` and `c` is `G⁻¹ F` for the changes of basis `F` and `G`. -/
private theorem forall_iso_hom_eq_iff_mul_toMatrix_eq (b b' : Basis (Fin n) R₂ T.fst.obj.carrier)
    (c c' : Basis (Fin n) R₃ T.snd.obj.carrier) :
    (∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b' k)) = oneTmul j _ (c' k)) ↔
      (c'.toMatrix c).map j * LinearMap.toMatrix (extendScalarsBasis f' hf' b)
        (extendScalarsBasis j hj c) T.iso.hom.hom.hom.f.hom = (b'.toMatrix b).map f' := by
  set Q := LinearMap.toMatrix (extendScalarsBasis f' hf' b') (extendScalarsBasis j hj c')
    T.iso.hom.hom.hom.f.hom with hQ
  have hiff : (∀ k, T.iso.hom.hom.hom.f.hom (oneTmul f' _ (b' k)) = oneTmul j _ (c' k)) ↔
      Q = 1 := by
    rw [hQ, LinearMap.toMatrix_eq_basisToMatrix, ← (extendScalarsBasis j hj c').toMatrix_self]
    refine ⟨fun h ↦ congrArg _ (funext fun k ↦ ?_), fun h k ↦ ?_⟩
    · rw [Function.comp_apply, extendScalarsBasis_apply, extendScalarsBasis_apply]
      exact h k
    · have hk := (extendScalarsBasis j hj c').repr.injective
        (Finsupp.ext fun l ↦ congr($h l k) :
          (extendScalarsBasis j hj c').repr (T.iso.hom.hom.hom.f.hom
            (extendScalarsBasis f' hf' b' k)) = _)
      rwa [extendScalarsBasis_apply, extendScalarsBasis_apply] at hk
  have hQB : (c'.toMatrix c).map j * LinearMap.toMatrix (extendScalarsBasis f' hf' b)
      (extendScalarsBasis j hj c) T.iso.hom.hom.hom.f.hom = Q * (b'.toMatrix b).map f' := by
    rw [← extendScalarsBasis_toMatrix_extendScalarsBasis j hj,
      ← extendScalarsBasis_toMatrix_extendScalarsBasis f' hf',
      basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]
  have hinv : (b'.toMatrix b).map f' * (b.toMatrix b').map f' = 1 := by
    rw [← Matrix.map_mul, b'.toMatrix_mul_toMatrix_flip b,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hiff, hQB]
  refine ⟨fun h ↦ by rw [h, Matrix.one_mul], fun h ↦ ?_⟩
  rw [← Matrix.mul_one Q, ← hinv, ← Matrix.mul_assoc, h, hinv]

/-- Every invertible matrix is the change of basis from a given basis to another one. -/
private theorem exists_basis_toMatrix_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) (F : GL (Fin n) R) :
    ∃ b' : Basis (Fin n) R M, b'.toMatrix b = F.val := by
  obtain ⟨e, rfl⟩ := b.toGL.surjective F
  refine ⟨b.map e.symm, (b.toMatrix_map e.symm b).trans ?_⟩
  rw [b.coe_toGL, LinearMap.toMatrix_eq_basisToMatrix]
  rfl

/-- **Patching along a matrix factorization.** Over a fibre-product square, let the components of an
object `T` of the categorical pullback have bases `b` and `c` with system matrices `B` and `C`, and
let `P` be the matrix of the comparison isomorphism in the bases `1 ⊗ bₖ` and `1 ⊗ cₖ`. If `G P = F`
over `R₄` for invertible matrices `F` over `R₂` and `G` over `R₃`, then `T` comes from a module over
`R₁` with a basis in which its system matrix restricts to the gauge transforms `σ₂(F) B F⁻¹` and
`σ₃(G) C G⁻¹`. -/
theorem exists_finiteProjectivePatchingFunctor_iso_of_mul_toMatrix_eq
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    (b : Basis (Fin n) R₂ T.fst.obj.carrier) (c : Basis (Fin n) R₃ T.snd.obj.carrier)
    {F : GL (Fin n) R₂} {G : GL (Fin n) R₃}
    (h : G.val.map j * LinearMap.toMatrix (extendScalarsBasis f' hf' b)
      (extendScalarsBasis j hj c) T.iso.hom.hom.hom.f.hom = F.val.map f') :
    ∃ (M : (isFiniteProjective σ₁).FullSubcategory) (d : Basis (Fin n) R₁ M.obj.carrier),
      Matrix.GeneralLinearGroup.map i (M.obj.systemMatrix d) =
        Matrix.GeneralLinearGroup.map σ₂ F * T.fst.obj.systemMatrix b * F⁻¹ ∧
      Matrix.GeneralLinearGroup.map f (M.obj.systemMatrix d) =
        Matrix.GeneralLinearGroup.map σ₃ G * T.snd.obj.systemMatrix c * G⁻¹ ∧
      Nonempty ((finiteProjectivePatchingFunctor hi hf' hf hj hsq).obj M ≅ T) := by
  obtain ⟨b', hb'⟩ := exists_basis_toMatrix_eq b F
  obtain ⟨c', hc'⟩ := exists_basis_toMatrix_eq c G
  rw [← systemMatrix_eq_map_mul_mul_inv b b' hb', ← systemMatrix_eq_map_mul_mul_inv c c' hc']
  exact exists_finiteProjectivePatchingFunctor_iso_of_basis hsq hcart b' c'
    ((forall_iso_hom_eq_iff_mul_toMatrix_eq b b' c c').mpr (by rw [hb', hc', h]))

/-- Over a fibre-product square whose corner `R₁` is a principal ideal domain, let `T` be an object
of the categorical pullback whose components have bases `b` and `c`, and let `P` be the matrix of
its comparison isomorphism in the bases `1 ⊗ bₖ` and `1 ⊗ cₖ`. Then `T` comes from a module over
`R₁` exactly when `G P = F` over `R₄` for some invertible matrices `F` over `R₂` and `G` over
`R₃`. -/
theorem essImage_finiteProjectivePatchingFunctor_iff [IsDomain R₁] [IsPrincipalIdealRing R₁]
    (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
    (b : Basis (Fin n) R₂ T.fst.obj.carrier) (c : Basis (Fin n) R₃ T.snd.obj.carrier) :
    (finiteProjectivePatchingFunctor hi hf' hf hj hsq).essImage T ↔
      ∃ (F : GL (Fin n) R₂) (G : GL (Fin n) R₃),
        G.val.map j * LinearMap.toMatrix (extendScalarsBasis f' hf' b)
          (extendScalarsBasis j hj c) T.iso.hom.hom.hom.f.hom = F.val.map f' := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    have := (isFiniteProjective_iff.mp M.property).1
    have := (isFiniteProjective_iff.mp M.property).2
    have : Module.Free R₁ M.obj.carrier := Module.free_of_finite_type_torsion_free'
    obtain ⟨b', c', hbc⟩ := exists_basis_of_iso hsq e (Module.finBasis R₁ M.obj.carrier)
    have hn := card_eq_of_basis_of_basis hcart b' b c' c
    let b'' := b'.reindex (finCongr hn)
    let c'' := c'.reindex (finCongr hn)
    refine ⟨(LinearEquiv.refl R₂ _).toMatrixGL b b'', (LinearEquiv.refl R₃ _).toMatrixGL c c'', ?_⟩
    rw [LinearEquiv.coe_toMatrixGL, LinearEquiv.coe_toMatrixGL, LinearEquiv.refl_toLinearMap,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id_eq_basis_toMatrix,
      LinearMap.toMatrix_id_eq_basis_toMatrix]
    exact (forall_iso_hom_eq_iff_mul_toMatrix_eq b b'' c c'').mp fun k ↦ by
      rw [Basis.reindex_apply, Basis.reindex_apply]
      exact hbc _
  · rintro ⟨F, G, h⟩
    obtain ⟨M, -, -, -, e⟩ :=
      exists_finiteProjectivePatchingFunctor_iso_of_mul_toMatrix_eq hsq hcart b c h
    exact ⟨M, e⟩

end EssImage

end TauCeti.FrobeniusModuleCat
