/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Algebra.Homology.Involution.Poincare.Basic
public import TauCeti.Algebra.Homology.Involution.WuClass
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.ModuleCat.Single
import TauCeti.Algebra.Homology.Single.Basic

/-!
# Symmetric Poincaré complexes of dimension zero

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. A zero-dimensional symmetric Poincaré complex consists of a
finitely generated projective module in degree `0` and a Poincaré symmetric structure on it. This
file constructs such a complex from each nonsingular symmetric `M`-valued form `b : P ≃ DP` on a
finitely generated projective module `P`, and shows that a zero-dimensional symmetric Poincaré
complex `X` arises in this way, up to isomorphism, exactly when evaluation `X_0 → DD(X_0)` is
bijective.

**The Poincaré condition.** The class of a symmetric form on a module in degree `0` is Poincaré
exactly when the form is nonsingular
(`TauCeti.ModuleWithInvolution.isPoincare_singleFormClass_iff`). For the form `⟨u⟩` of rank one over
a commutative ring this says that `u` is a unit.

**The complex of a form.** A symmetric structure on a complex `C` is a symmetric class on the dual
complex `DC`. So the Poincaré complex of a nonsingular form `b` on `P`
(`TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.ofForm`) has `P` in degree `0`, and its
structure is the *inverse form* `b⁻¹` on `DP`
(`TauCeti.ModuleWithInvolution.inverseForm`), which corresponds to `b` under `b : P ≃ DP`.
Isometries of forms correspond to isomorphisms of complexes preserving the symmetric structures, and
orthogonal sums and negatives of forms to those of Poincaré complexes.

**Classification.** A Poincaré complex `X` of dimension zero is isomorphic to the complex of a form
on `X_0` if and only if evaluation `X_0 → DD(X_0)` is bijective. Bijectivity of evaluation is
necessary because a nonsingular symmetric form makes its module reflexive. Evaluation is bijective
for every `X` when the second action of `J` identifies `R` with `End_R(M)`, in particular for an
invertible coefficient.

## Main definitions

* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.ofForm`: the zero-dimensional symmetric
  Poincaré complex of a nonsingular symmetric form.

## Main results

* `TauCeti.ModuleWithInvolution.isPoincare_symmetricFormClass_iff` and
  `TauCeti.ModuleWithInvolution.isPoincare_singleFormClass_iff`: the class of a symmetric form is
  Poincaré if and only if the form is nonsingular.
* `TauCeti.ModuleWithInvolution.isNonsingularPairing_homologyMap_singleFormClass_iff`: the pullback
  of the class of `b` along linear maps `f` and `g` is nonsingular if and only if the pairing
  `(x, y) ↦ b(f x, g y)` is.
* `TauCeti.ModuleWithInvolution.isPoincare_singleFormClass_smul_mul_iff`: the case of `⟨u⟩`.
* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.exists_iso_ofForm_ofForm_iff`: the
  complexes of two forms are isomorphic, with their structures, if and only if the forms are
  isometric.
* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.exists_iso_orthogonalSum_ofForm` and
  `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.ofForm_trans_neg`: orthogonal sums and
  negatives.
* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.wuClass_ofForm_form_eq_zero_iff`: the Wu
  class vanishes if and only if every `b(x, x)` is a norm.
* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.exists_iso_ofForm_iff` and
  `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.exists_iso_ofForm`: the zero-dimensional
  Poincaré complexes which come from forms, and the case where all of them do.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M}

/-! ### The Poincaré condition for a form -/

/-- The pullback along `φ` and `ψ` of the class of pairings underlying the class of a symmetric form
`b` is nonsingular if and only if the pullback of `b` is. Here `b` is a symmetric form on the term
`K_0` of a complex, and the sources of `φ` and `ψ` are concentrated in degree `0`. -/
theorem isNonsingularPairing_homologyMap_symmetricFormClass_iff
    {K K' L' : ChainComplex (ModuleCat.{v} R) ℤ} (hK' : ∀ i, i ≠ 0 → IsZero (K'.X i))
    (hL' : ∀ i, i ≠ 0 → IsZero (L'.X i)) (φ : K' ⟶ K) (ψ : L' ⟶ K)
    (b : K.X 0 →ₗ[R] J.FormDual (K.X 0)) (hb : J.formTranspose b = b)
    (hd : ∀ x y, b ((K.d 1 0).hom x) y = 0) :
    IsNonsingularPairing ((homologyMap (J.pairingComplexMap φ ψ) 0).hom
        (J.symmetricPairingHomologyForget K 0 (symmetricFormClass b hb hd))) ↔
      Function.Bijective (J.formDualMap (ψ.f 0).hom ∘ₗ b ∘ₗ (φ.f 0).hom) := by
  have hs : ((J.pairingTranspose K K).f 0).hom (J.formPairing K K b) = J.formPairing K K b := by
    rw [pairingTranspose_formPairing, hb]
  have hc : ((J.pairingComplex K K).d 0 (0 - 1)).hom (J.formPairing K K b) = 0 :=
    d_formPairing_eq_zero b hd (fun x y ↦ by rw [← hb, formTranspose_apply, hd, map_zero]) _
  rw [symmetricFormClass_def b hb hd hs hc, symmetricPairingHomologyForget_strictSymmetricClass,
    homologyMap_homologyπ_addCommGrpCatCyclesMk,
    isNonsingularPairing_homologyπ_iff_bijective_of_isZero_X hK' hL', iCycles_addCommGrpCatCyclesMk]
  exact iff_of_eq (congrArg _ (funext fun x ↦ FormDual.ext fun y ↦ by
    rw [pairingComplexMap_f_apply, LinearMap.comp_apply, LinearMap.comp_apply, formDualMap_apply]
    exact formPairing_apply b _ _ _))

/-- **The class of a symmetric form is Poincaré exactly when the form is nonsingular.** Here `b` is
a symmetric form on the term `K_0` of a complex concentrated in degree `0`. -/
theorem isPoincare_symmetricFormClass_iff {K : ChainComplex (ModuleCat.{v} R) ℤ}
    (hK : ∀ i, i ≠ 0 → IsZero (K.X i)) (b : K.X 0 →ₗ[R] J.FormDual (K.X 0))
    (hb : J.formTranspose b = b) (hd : ∀ x y, b ((K.d 1 0).hom x) y = 0) :
    IsPoincare (symmetricFormClass b hb hd) ↔ Function.Bijective b := by
  simpa [isPoincare_iff] using
    isNonsingularPairing_homologyMap_symmetricFormClass_iff hK hK (𝟙 K) (𝟙 K) b hb hd

/-- The pullback along `S.map f` and `S.map g`, for `S` the functor placing a module in degree `0`,
of the class of pairings underlying the class of a symmetric form `b` is nonsingular if and only if
the pairing `(x, y) ↦ b(f x, g y)` is. -/
theorem isNonsingularPairing_homologyMap_singleFormClass_iff {P P' P'' : ModuleCat.{v} R}
    (f : P' ⟶ P) (g : P'' ⟶ P) (b : P →ₗ[R] J.FormDual P) (hb : J.formTranspose b = b) :
    IsNonsingularPairing ((homologyMap (J.pairingComplexMap
        ((single (ModuleCat.{v} R) (down ℤ) 0).map f)
        ((single (ModuleCat.{v} R) (down ℤ) 0).map g)) 0).hom
          (J.symmetricPairingHomologyForget _ 0 (singleFormClass b hb))) ↔
      Function.Bijective (J.formDualMap g.hom ∘ₗ b ∘ₗ f.hom) := by
  have he (N : ModuleCat.{v} R) : Function.Bijective (singleObjXSelf (down ℤ) 0 N).hom.hom :=
    ConcreteCategory.bijective_of_isIso _
  have h (N : ModuleCat.{v} R) (i : ℤ) (hi : i ≠ 0) := isZero_single_obj_X (down ℤ) 0 N i hi
  rw [singleFormClass_def _ _ (by rw [formTranspose_formDualMap_comp_comp, hb]) (by simp),
    isNonsingularPairing_homologyMap_symmetricFormClass_iff (h P') (h P'')]
  have key : J.formDualMap (((single (ModuleCat.{v} R) (down ℤ) 0).map g).f 0).hom ∘ₗ
      (J.formDualMap (singleObjXSelf (down ℤ) 0 P).hom.hom ∘ₗ b ∘ₗ
        (singleObjXSelf (down ℤ) 0 P).hom.hom) ∘ₗ
          (((single (ModuleCat.{v} R) (down ℤ) 0).map f).f 0).hom =
      J.formDualMap (singleObjXSelf (down ℤ) 0 P'').hom.hom ∘ₗ
        (J.formDualMap g.hom ∘ₗ b ∘ₗ f.hom) ∘ₗ (singleObjXSelf (down ℤ) 0 P').hom.hom := by
    ext x y
    simp [single_map_f_self]
  rw [key, LinearMap.coe_comp, LinearMap.coe_comp,
    (J.formDualMap_bijective_of_bijective (he P'')).of_comp_iff',
    Function.Bijective.of_comp_iff _ (he P')]

/-- **The class of a symmetric form on a module is Poincaré exactly when it is nonsingular.** -/
@[simp]
theorem isPoincare_singleFormClass_iff {P : ModuleCat.{v} R} (b : P →ₗ[R] J.FormDual P)
    (hb : J.formTranspose b = b) :
    IsPoincare (singleFormClass b hb) ↔ Function.Bijective b := by
  simpa [isPoincare_iff] using
    isNonsingularPairing_homologyMap_singleFormClass_iff (𝟙 P) (𝟙 P) b hb

/-- **Rank one forms.** For the identity involution of a commutative ring `S` and `u : S`, the class
of the form `⟨u⟩`, `(x, y) ↦ u x y`, on the module `S` is Poincaré exactly when `u` is a unit. For
instance `⟨2⟩` gives a zero-dimensional symmetric class on `ℤ` which is not Poincaré. -/
theorem isPoincare_singleFormClass_smul_mul_iff {S : Type u} [CommRing S] (u : S) :
    IsPoincare (singleFormClass (J := trivial S S) (P := .of S S)
      ((formDualTrivialEquiv (S := S) S).symm.toLinearMap ∘ₗ (u • LinearMap.mul S S))
      (by ext; simp)) ↔ IsUnit u := by
  rw [isPoincare_singleFormClass_iff, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    (formDualTrivialEquiv (S := S) S).symm.bijective.of_comp_iff',
    ← (LinearMap.ringLmapEquivSelf S S S).bijective.of_comp_iff',
    IsUnit.isUnit_iff_mulLeft_bijective]
  refine iff_of_eq (congrArg _ (funext fun x ↦ ?_))
  simp

/-! ### The Poincaré complex of a nonsingular form -/

namespace SymmetricPoincareComplex

section OfForm

variable {P P' : ModuleCat.{v} R} [Module.Finite R P] [Module.Projective R P] [Module.Finite R P']
  [Module.Projective R P']

variable (P) in
/-- **The zero-dimensional symmetric Poincaré complex of a nonsingular symmetric form**
`b : P ≃ DP` on a finitely generated projective module `P`: the module `P` in degree `0`, whose dual
complex is `DP` in degree `0`, with the symmetric structure given by the inverse form of `b` on
`DP`. -/
-- The body is exposed because the type of `form` depends on `complex`: the lemma computing the
-- symmetric structure could not be stated otherwise. It is implicitly reducible so that lemmas
-- about symmetric classes on the complex with `P` in degree `0` apply to `form`.
@[expose, implicit_reducible] def ofForm (b : P ≃ₗ[R] J.FormDual P)
    (hb : J.formTranspose b.toLinearMap = b.toLinearMap) : J.SymmetricPoincareComplex 0 where
  complex := (single (ModuleCat.{v} R) (down ℤ) 0).obj P
  isZero_X i hi := by exact isZero_single_obj_X (down ℤ) 0 P i (by omega)
  finite i := by exact finite_single_obj_X (down ℤ) P 0 i
  projective i := by exact projective_single_obj_X (down ℤ) P 0 i
  form := (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexSingleIso P).hom) 0).hom
    (singleFormClass (P := .of R (J.FormDual P)) (J.inverseForm b) (formTranspose_inverseForm hb))
  isPoincare := by
    exact (isPoincare_homologyMap_iff (.ofIso (J.formDualComplexSingleIso P)) _).2
      ((isPoincare_singleFormClass_iff _ _).2 (inverseForm_bijective hb))

variable {b : P ≃ₗ[R] J.FormDual P} (hb : J.formTranspose b.toLinearMap = b.toLinearMap)
  {b' : P' ≃ₗ[R] J.FormDual P'} (hb' : J.formTranspose b'.toLinearMap = b'.toLinearMap)

/-- The underlying complex of `ofForm P b` is `P` in degree `0`. -/
@[simp]
theorem ofForm_complex :
    (ofForm P b hb).complex = (single (ModuleCat.{v} R) (down ℤ) 0).obj P :=
  rfl

/-- The symmetric structure of `ofForm P b` is the class of the inverse form of `b`, on the complex
with `DP` in degree `0`. -/
@[simp]
theorem ofForm_form :
    (ofForm P b hb).form =
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexSingleIso P).hom) 0).hom
        (singleFormClass (P := .of R (J.FormDual P)) (J.inverseForm b)
          (formTranspose_inverseForm hb)) :=
  rfl

/-- The complex of the negative of a form is the negative of its complex. -/
theorem ofForm_trans_neg (h : J.formTranspose (b.trans (LinearEquiv.neg R)).toLinearMap =
      (b.trans (LinearEquiv.neg R)).toLinearMap) :
    ofForm P (b.trans (LinearEquiv.neg R)) h = -ofForm P b hb := by
  refine SymmetricPoincareComplex.ext rfl (heq_of_eq ?_)
  rw [neg_form, ofForm_form, ofForm_form, ← map_neg, ← singleFormClass_neg]
  simp only [inverseForm_trans_neg]

omit [Module.Finite R P'] [Module.Projective R P'] in
/-- The image of the symmetric structure of `ofForm P b` under a linear map `g : P ⟶ P'` is the
class of the pullback of the inverse form of `b` along the dual `DP' ⟶ DP` of `g`. -/
theorem homologyMap_ofForm_form (g : P ⟶ P') :
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap
        ((single (ModuleCat.{v} R) (down ℤ) 0).map g))) 0).hom (ofForm P b hb).form =
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexSingleIso P').hom) 0).hom
        (singleFormClass (P := .of R (J.FormDual P'))
          (J.formDualMap (J.formDualMap g.hom) ∘ₗ J.inverseForm b ∘ₗ J.formDualMap g.hom)
          (by rw [formTranspose_formDualMap_comp_comp, formTranspose_inverseForm hb])) := by
  rw [ofForm_form, homologyMap_symmetricPairingComplexMap_comp_apply,
    formDualComplexMap_single_map_comp_formDualComplexSingleIso_hom,
    ← homologyMap_symmetricPairingComplexMap_comp_apply,
    homologyMap_symmetricPairingComplexMap_singleFormClass]
  simp only [ModuleCat.hom_ofHom]

omit [Module.Finite R P] [Module.Projective R P] in
/-- A symmetric form on `DP` is determined by the symmetric structure it gives on the complex with
`P` in degree `0`. -/
private lemma homologyMap_singleFormClass_inj
    {c c' : J.FormDual P →ₗ[R] J.FormDual (J.FormDual P)} {hc : J.formTranspose c = c}
    {hc' : J.formTranspose c' = c'} :
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexSingleIso P).hom) 0).hom
        (singleFormClass (P := .of R (J.FormDual P)) c hc) =
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexSingleIso P).hom) 0).hom
        (singleFormClass (P := .of R (J.FormDual P)) c' hc') ↔ c = c' := by
  refine ⟨fun h ↦ (singleFormClass_inj (P := .of R (J.FormDual P)) c hc (hb' := hc')).1 ?_,
    fun h ↦ by subst h; rfl⟩
  have h' := congrArg (homologyMap (J.symmetricPairingComplexMap
    (J.formDualComplexSingleIso P).inv) 0).hom h
  simpa [homologyMap_symmetricPairingComplexMap_comp_apply] using h'

/-- **An isomorphism of modules carries one Poincaré complex to the other exactly when it is an
isometry of the forms.** -/
theorem homologyMap_ofForm_form_eq_iff (g : P ≅ P') :
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap
        ((single (ModuleCat.{v} R) (down ℤ) 0).map g.hom))) 0).hom (ofForm P b hb).form =
      (ofForm P' b' hb').form ↔ ∀ x y, b' (g.hom x) (g.hom y) = b x y := by
  rw [homologyMap_ofForm_form, ofForm_form, homologyMap_singleFormClass_inj]
  constructor
  · intro h x y
    have h' : g.hom (b.symm (J.formDualMap g.hom.hom (b' (g.hom x)))) = g.hom x := by
      apply (J.formDualEval_bijective_of_formTranspose_eq hb' b'.bijective).injective
      ext f
      simpa using congr($h (b' (g.hom x)) f)
    have h'' : J.formDualMap g.hom.hom (b' (g.hom x)) = b x := by
      rw [← b.symm_apply_eq]
      exact (ConcreteCategory.bijective_of_isIso g.hom).injective h'
    simpa using DFunLike.congr_fun h'' y
  · intro h
    ext f f'
    obtain ⟨x, rfl⟩ :=
      (b'.bijective.comp (ConcreteCategory.bijective_of_isIso g.hom)).surjective f
    have hx : J.formDualMap g.hom.hom (b' (g.hom x)) = b x := FormDual.ext fun y ↦ by
      simpa using h x y
    simp [hx]

/-- **Isometric forms and isomorphic Poincaré complexes.** There is an isomorphism of the complexes
`ofForm P b` and `ofForm P' b'` which carries one symmetric structure to the other if and only if
the forms `b` and `b'` are isometric. -/
theorem exists_iso_ofForm_ofForm_iff :
    (∃ e : (ofForm P b hb).complex ≅ (ofForm P' b' hb').complex,
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) 0).hom
        (ofForm P b hb).form = (ofForm P' b' hb').form) ↔
      ∃ g : P ≃ₗ[R] P', ∀ x y, b' (g x) (g y) = b x y := by
  constructor
  · rintro ⟨e, he⟩
    let g : P ≅ P' := (single (ModuleCat.{v} R) (down ℤ) 0).preimageIso e
    have hg : (single (ModuleCat.{v} R) (down ℤ) 0).map g.hom = e.hom := by simp [g]
    exact ⟨g.toLinearEquiv, (homologyMap_ofForm_form_eq_iff hb hb' g).1 (by rwa [hg])⟩
  · rintro ⟨g, hg⟩
    exact ⟨(single (ModuleCat.{v} R) (down ℤ) 0).mapIso g.toModuleIso,
      (homologyMap_ofForm_form_eq_iff hb hb' g.toModuleIso).2 hg⟩

/-- **Orthogonal sums.** The orthogonal sum of the Poincaré complexes of two forms is isomorphic to
the Poincaré complex of the orthogonal sum of the forms. -/
theorem exists_iso_orthogonalSum_ofForm :
    ∃ e : ((ofForm P b hb).orthogonalSum (ofForm P' b' hb')).complex ≅
        (ofForm (.of R (P × P')) (J.prodForm b b') (formTranspose_prodForm hb hb')).complex,
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) 0).hom
          ((ofForm P b hb).orthogonalSum (ofForm P' b' hb')).form =
        (ofForm (.of R (P × P')) (J.prodForm b b') (formTranspose_prodForm hb hb')).form := by
  let S := single (ModuleCat.{v} R) (down ℤ) 0
  have := preservesBinaryBiproducts_of_preservesBiproducts S
  let e : (S.obj P ⊞ S.obj P') ≅ S.obj (.of R (P × P')) :=
    (S.mapBiprod P P').symm ≪≫ S.mapIso (ModuleCat.biprodIsoProd P P')
  have hl : biprod.inl ≫ e.hom = S.map (ModuleCat.ofHom (LinearMap.inl R P P')) := by
    rw [Iso.trans_hom, Iso.symm_hom, Functor.mapBiprod_inv, biprod.inl_desc_assoc,
      Functor.mapIso_hom, ← S.map_comp, ModuleCat.inl_comp_biprodIsoProd_hom]
  have hr : biprod.inr ≫ e.hom = S.map (ModuleCat.ofHom (LinearMap.inr R P P')) := by
    rw [Iso.trans_hom, Iso.symm_hom, Functor.mapBiprod_inv, biprod.inr_desc_assoc,
      Functor.mapIso_hom, ← S.map_comp, ModuleCat.inr_comp_biprodIsoProd_hom]
  have key : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) 0).hom
      ((homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap
          (biprod.inl : S.obj P ⟶ S.obj P ⊞ S.obj P'))) 0).hom
          (ofForm P b hb).form +
        (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap
          (biprod.inr : S.obj P' ⟶ S.obj P ⊞ S.obj P'))) 0).hom
          (ofForm P' b' hb').form) =
      (ofForm (.of R (P × P')) (J.prodForm b b') (formTranspose_prodForm hb hb')).form := by
    rw [map_add, homologyMap_symmetricPairingComplexMap_comp_apply,
      homologyMap_symmetricPairingComplexMap_comp_apply, ← formDualComplexMap_comp,
      ← formDualComplexMap_comp, hl, hr, homologyMap_ofForm_form hb, homologyMap_ofForm_form hb',
      ← map_add, ← singleFormClass_add, ofForm_form]
    congr 2
    refine LinearMap.ext fun f ↦ FormDual.ext fun f' ↦ ?_
    rw [inverseForm_prodForm]
    simp
  -- The complex and the structure of an orthogonal sum are the biproduct and the sum by definition.
  exact ⟨e, key⟩

/-- **Even forms.** The Wu class of `ofForm P b` vanishes if and only if `b` is even, that is, all
the values `b(x, x)` are norms `a + J a`. -/
theorem wuClass_ofForm_form_eq_zero_iff :
    J.wuClass _ 0 Nat.cast_zero (add_zero 0) (ofForm P b hb).form = 0 ↔
      ∀ x, ∃ a, a + J a = b x x := by
  rw [ofForm_form, wuClass_homologyMap_symmetricPairingComplexMap_eq_zero_iff,
    wuClass_singleFormClass_eq_zero_iff, b.surjective.forall]
  simp only [inverseForm_apply_apply hb]

end OfForm

/-! ### The zero-dimensional Poincaré complexes which come from forms -/

/-- **Classification in dimension zero.** A zero-dimensional symmetric Poincaré complex `X` is
isomorphic, with its symmetric structure, to the complex of a nonsingular symmetric form on `X_0` if
and only if evaluation of `X_0` into its coefficient bidual is bijective. -/
theorem exists_iso_ofForm_iff (X : J.SymmetricPoincareComplex 0) :
    (∃ (b : X.complex.X 0 ≃ₗ[R] J.FormDual (X.complex.X 0))
        (hb : J.formTranspose b.toLinearMap = b.toLinearMap)
        (e : X.complex ≅ (ofForm (X.complex.X 0) b hb).complex),
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) 0).hom X.form =
        (ofForm (X.complex.X 0) b hb).form) ↔
      Function.Bijective (J.formDualEval (X.complex.X 0)) := by
  refine ⟨fun ⟨b, hb, _⟩ ↦ J.formDualEval_bijective_of_formTranspose_eq hb b.bijective, fun h ↦ ?_⟩
  let P := X.complex.X 0
  let e : X.complex ≅ (single (ModuleCat.{v} R) (down ℤ) 0).obj P :=
    X.complex.isoSingle 0 (fun i hi ↦ X.isZero_X i (by omega)) (X.complex.shape _ _ (by simp))
  -- Transported to the complex with `DP` in degree `0`, the structure of `X` is that of a form `c`.
  let E := (J.formDualComplexSingleIso P).symm ≪≫ J.formDualComplexFunctor.mapIso e.op
  obtain ⟨⟨c, hc⟩, hcX⟩ := (J.singleFormClassEquiv (.of R (J.FormDual P))).surjective
    ((homologyMap (J.symmetricPairingComplexMap E.hom) 0).hom X.form)
  rw [mem_symmetricPairings] at hc
  rw [singleFormClassEquiv_apply] at hcX
  have hcb : Function.Bijective c := by
    rw [← isPoincare_singleFormClass_iff (P := .of R (J.FormDual P)) c hc, hcX]
    exact (isPoincare_homologyMap_iff (.ofIso E) X.form).2 X.isPoincare
  -- The form `b` with inverse form `c` is evaluation followed by the inverse of `c`.
  let b : P ≃ₗ[R] J.FormDual P := (LinearEquiv.ofBijective _ h).trans (.symm (.ofBijective c hcb))
  have hcv (x : P) : c (b x) = J.formDualEval P x :=
    (LinearEquiv.ofBijective c hcb).apply_symm_apply _
  have hb : J.formTranspose b.toLinearMap = b.toLinearMap := by
    ext x y
    have h₁ := apply_eq_apply_swap_of_formTranspose_eq hc (b y) (b x)
    rw [hcv, hcv, formDualEval_apply, formDualEval_apply, J.apply_apply] at h₁
    simpa using h₁.symm
  have hbc : J.inverseForm b = c := by
    ext f f'
    obtain ⟨x, rfl⟩ := b.surjective f
    rw [inverseForm_apply, b.symm_apply_apply, hcv, formDualEval_apply]
  have hE : (J.formDualComplexSingleIso P).hom ≫ E.hom = J.formDualComplexMap e.hom := by
    simp [E]
  refine ⟨b, hb, e, ?_⟩
  rw [ofForm_form]
  simp only [hbc, hcX, homologyMap_symmetricPairingComplexMap_comp_apply]
  exact congr((homologyMap (J.symmetricPairingComplexMap $hE) 0).hom X.form).symm

/-- **Zero-dimensional symmetric Poincaré complexes are nonsingular symmetric forms.** When the
second action of `J` identifies `R` with `End_R(M)`, every zero-dimensional symmetric Poincaré
complex is isomorphic, with its symmetric structure, to the complex of a nonsingular symmetric form
on its term of degree `0`. The form is unique up to isometry by `exists_iso_ofForm_ofForm_iff`. -/
theorem exists_iso_ofForm (h : Function.Bijective J.secondAction)
    (X : J.SymmetricPoincareComplex 0) :
    ∃ (b : X.complex.X 0 ≃ₗ[R] J.FormDual (X.complex.X 0))
      (hb : J.formTranspose b.toLinearMap = b.toLinearMap)
      (e : X.complex ≅ (ofForm (X.complex.X 0) b hb).complex),
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) 0).hom X.form =
        (ofForm (X.complex.X 0) b hb).form :=
  X.exists_iso_ofForm_iff.2 (J.formDualEval_bijective h)

end SymmetricPoincareComplex

end TauCeti.ModuleWithInvolution
