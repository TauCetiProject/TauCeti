/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Norm
public import TauCeti.Algebra.Homology.Involution.WuClass
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Quadratic structures and symmetrization

Let `J` be a module with involution on `M` over a ring `R`, and let `K` be a chain complex of left
`R`-modules indexed by `ℤ`. The transposition of pairings is an involution of the complex
`Hom_R(K, DK)` of pairings of `K` with itself (`TauCeti.ModuleWithInvolution.pairingTranspose`). Its
homotopy fixed points are the complex of symmetric structures
(`TauCeti.ModuleWithInvolution.symmetricPairingComplex`). This file studies its homotopy orbits
`Hom_R(K, DK)_{hC₂}` (`TauCeti.ModuleWithInvolution.quadraticPairingComplex`), the complex of
**quadratic structures**. For `K = DC`, when the bidual map `C ⟶ DDC` is an isomorphism, its
homology groups are Ranicki's groups `Q_n(C) = H_n(Hom_R(DC, C)_{hC₂})`.

An element of degree `n` is a finite sum of terms `f ⊗ e_s` with `f` a pairing of degree `n - s`,
and `d (f ⊗ e_{s + 1}) = d f ⊗ e_{s + 1} ± (f + (-1)^(s + 1) T f) ⊗ e_s`. The pullback along a chain
map `K' ⟶ K` is functorial, and a homotopy equivalence induces a quasi-isomorphism.

**Symmetrization.** The norm map of the transposition is Ranicki's symmetrization map `1 + T` from
quadratic to symmetric structures (`TauCeti.ModuleWithInvolution.symmetrization`). The Wu classes of
a symmetrization vanish.

**Dimension zero.** Let `K` be a module `P` in degree `0`. Every form `b` on `P`, symmetric or not,
has a class in `H_0(Hom_R(K, DK)_{hC₂})`. Every class is of this form, and the class of `b` vanishes
if and only if `b = a - aᵗ` for a form `a`. So zero-dimensional quadratic structures on `P` are the
forms on `P` modulo the differences `a - aᵗ`, the classical description of quadratic forms by
bilinear forms. The symmetrization of the class of `b` is the class of the symmetric form `b + bᵗ`.

## Main definitions

* `TauCeti.ModuleWithInvolution.quadraticPairingComplex`: the homotopy orbits `Hom_R(K, DK)_{hC₂}`
  of the transposition of pairings.
* `TauCeti.ModuleWithInvolution.quadraticPairingComplexMap`: the map induced by a chain map.
* `TauCeti.ModuleWithInvolution.symmetrization`: symmetrization, from quadratic to symmetric
  structures.
* `TauCeti.ModuleWithInvolution.singleQuadraticFormClass`: the quadratic structure of a form on a
  module.

## Main results

* `TauCeti.ModuleWithInvolution.quasiIso_quadraticPairingComplexMap`: homotopy invariance.
* `TauCeti.ModuleWithInvolution.wuClass_homologyMap_symmetrization`: the Wu classes of a
  symmetrization vanish.
* `TauCeti.ModuleWithInvolution.singleQuadraticFormClass_surjective` and
  `TauCeti.ModuleWithInvolution.singleQuadraticFormClass_eq_zero_iff`: zero-dimensional quadratic
  structures on a module `P` are forms on `P` modulo the differences `a - aᵗ`.
* `TauCeti.ModuleWithInvolution.homologyMap_symmetrization_singleQuadraticFormClass`: the
  symmetrization of the quadratic structure of `b` is given by `b + bᵗ`.
* `TauCeti.ModuleWithInvolution.not_surjective_homologyMap_symmetrization`: symmetrization is not
  surjective when `1` is not of the form `a + a`.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M) (K : ChainComplex (ModuleCat.{v} R) ℤ)
  {K' K'' : ChainComplex (ModuleCat.{v} R) ℤ}

/-! ### Homotopy orbits of the transposition -/

/-- The **homotopy orbits** `Hom_R(K, DK)_{hC₂}` of the transposition of pairings of a chain complex
`K` with itself, formed with the standard resolution of `ℤ` over `ℤ[C₂]`. For `K = DC`, when the
bidual map `C ⟶ DDC` is an isomorphism, its `n`-cycles correspond to Ranicki's `n`-dimensional
quadratic structures on `C`. It is an abbreviation, so that the API of homotopy orbits applies to
it. -/
abbrev quadraticPairingComplex : ChainComplex AddCommGrpCat.{v} ℤ :=
  (J.pairingComplex K K).homotopyOrbits (J.pairingTranspose K K)
    (J.pairingTranspose_comp_pairingTranspose K K)

/-- The inclusion `f ↦ f ⊗ e_s` of the pairings of degree `p` in the elements of
`Hom_R(K, DK)_{hC₂}` of degree `n = p + s`. It is an abbreviation, so that the API of the inclusions
in homotopy orbits applies to it. -/
abbrev quadraticPairingIncl (s : ℕ) {p n : ℤ} (h : p + s = n) :
    (J.pairingComplex K K).X p ⟶ (J.quadraticPairingComplex K).X n :=
  (J.pairingComplex K K).homotopyOrbitsIncl (J.pairingTranspose K K)
    (J.pairingTranspose_comp_pairingTranspose K K) s h

variable {K} in
/-- The chain map `Hom_R(K, DK)_{hC₂} ⟶ Hom_R(K', DK')_{hC₂}` induced by pulling back pairings
along a chain map `φ : K' ⟶ K`. -/
def quadraticPairingComplexMap (φ : K' ⟶ K) :
    J.quadraticPairingComplex K ⟶ J.quadraticPairingComplex K' :=
  ChainComplex.homotopyOrbitsMap _ _ (J.pairingComplexMap φ φ)
    (J.pairingComplexMap_comp_pairingTranspose φ φ).symm

/-- Pulling back elements of `Hom_R(K, DK)_{hC₂}` along the identity is the identity. -/
@[simp]
theorem quadraticPairingComplexMap_id : J.quadraticPairingComplexMap (𝟙 K) = 𝟙 _ := by
  simp only [quadraticPairingComplexMap, pairingComplexMap_id]
  exact ChainComplex.homotopyOrbitsMap_id _

variable {K}

/-- Pulling back elements of `Hom_R(K, DK)_{hC₂}` along a composite is the composite of the
pullbacks, in the opposite order. -/
@[reassoc]
theorem quadraticPairingComplexMap_comp (φ : K'' ⟶ K') (φ' : K' ⟶ K) :
    J.quadraticPairingComplexMap (φ ≫ φ') =
      J.quadraticPairingComplexMap φ' ≫ J.quadraticPairingComplexMap φ := by
  simp only [quadraticPairingComplexMap, pairingComplexMap_comp]
  exact ChainComplex.homotopyOrbitsMap_comp _ _ _ _

/-- The pullback of `f ⊗ e_s`, for a pairing `f`, is the pullback of `f` tensored with `e_s`. -/
@[reassoc (attr := simp)]
theorem quadraticPairingIncl_quadraticPairingComplexMap_f (φ : K' ⟶ K) (s : ℕ) {p n : ℤ}
    (h : p + s = n) :
    J.quadraticPairingIncl K s h ≫ (J.quadraticPairingComplexMap φ).f n =
      (J.pairingComplexMap φ φ).f p ≫ J.quadraticPairingIncl K' s h :=
  ChainComplex.homotopyOrbitsIncl_map_f _ _ s h

/-- **Homotopy invariance of the homotopy orbits of the transposition.** A homotopy equivalence
`K' ≃ K` induces a quasi-isomorphism `Hom_R(K, DK)_{hC₂} ⟶ Hom_R(K', DK')_{hC₂}`, although the
homotopies witnessing the equivalence of complexes of pairings need not commute with
transposition. -/
theorem quasiIso_quadraticPairingComplexMap (e : HomotopyEquiv K' K) :
    QuasiIso (J.quadraticPairingComplexMap e.hom) :=
  have : QuasiIso (J.pairingComplexMap e.hom e.hom) := by
    simpa using (e.pairingComplex e J).quasiIso_hom
  ChainComplex.quasiIso_homotopyOrbitsMap _ _ _ _

/-- **The homology of `Hom_R(DC, DDC)_{hC₂}` depends only on the homotopy type of `C`.**
A homotopy equivalence `C' ≃ C` induces a quasi-isomorphism
`Hom_R(DC', DDC')_{hC₂} ⟶ Hom_R(DC, DDC)_{hC₂}`, by pulling back pairings along the dual map
`DC ⟶ DC'`. When the bidual maps are isomorphisms, these are the groups of Ranicki's quadratic
structure classes. -/
theorem quasiIso_quadraticPairingComplexMap_formDualComplexMap
    {C C' : ChainComplex (ModuleCat.{v} R) ℤ} (e : HomotopyEquiv C' C) :
    QuasiIso (J.quadraticPairingComplexMap (J.formDualComplexMap e.hom)) := by
  simpa using J.quasiIso_quadraticPairingComplexMap (e.formDualComplex J)

/-! ### Symmetrization -/

variable (K) in
/-- **Symmetrization** `Hom_R(K, DK)_{hC₂} ⟶ Hom_R(K, DK)^{hC₂}`, Ranicki's map `1 + T` from
quadratic to symmetric structures: the norm map of the transposition. It sends `f ⊗ e₀` to the
symmetric structure with coefficients `(f + T f, 0, 0, …)`, and `f ⊗ e_s` to `0` for `s > 0`. It is
an abbreviation, so that the API of the norm map applies to it. -/
abbrev symmetrization : J.quadraticPairingComplex K ⟶ J.symmetricPairingComplex K :=
  (J.pairingComplex K K).homotopyOrbitsNorm (J.pairingTranspose K K)
    (J.pairingTranspose_comp_pairingTranspose K K)

/-- Symmetrization commutes with pulling back along a chain map. -/
@[reassoc]
theorem quadraticPairingComplexMap_comp_symmetrization (φ : K' ⟶ K) :
    J.quadraticPairingComplexMap φ ≫ J.symmetrization K' =
      J.symmetrization K ≫ J.symmetricPairingComplexMap φ := by
  ext n : 1
  refine ChainComplex.homotopyFixedPoints_hom_ext fun s ↦ ?_
  rw [comp_f, comp_f, Category.assoc, Category.assoc, symmetricPairingComplexMap_f_coeff]
  rcases s with _ | s
  · rw [ChainComplex.homotopyOrbitsNorm_f_coeff_zero,
      ChainComplex.homotopyOrbitsNorm_f_coeff_zero_assoc, ← XIsoOfEq_hom_naturality,
      ← comp_f_assoc, ← comp_f_assoc, quadraticPairingComplexMap,
      ChainComplex.homotopyOrbitsMap_transfer]
  · rw [ChainComplex.homotopyOrbitsNorm_f_coeff_succ,
      ChainComplex.homotopyOrbitsNorm_f_coeff_succ_assoc, comp_zero, zero_comp]

variable {J} in
/-- **The Wu classes of a symmetrization vanish.** So a symmetric structure with a nonzero Wu class
is not the symmetrization of a quadratic structure. -/
@[simp]
theorem wuClass_homologyMap_symmetrization (n : ℕ) {m p : ℤ} (hm : (n : ℤ) = m) (hp : p + m = 0)
    (q : (J.quadraticPairingComplex K).homology m) :
    J.wuClass K n hm hp ((homologyMap (J.symmetrization K) m).hom q) = 0 := by
  obtain ⟨φ, rfl⟩ := addCommGrpCat_homologyπ_surjective _ _ q
  refine moduleCat_linearMap_ext_homologyπ fun y ↦ ?_
  rw [addCommGrpCat_homologyMap_homologyπ_apply, wuClass_homologyπ_homologyπ,
    LinearMap.zero_apply, TateZero.mk_eq_zero_iff, addCommGrpCat_iCycles_cyclesMap_apply,
    ← AddCommGrpCat.comp_apply]
  rcases n with _ | n
  · obtain rfl : m = 0 := by simpa using hm.symm
    obtain rfl : p = 0 := by simpa using hp
    obtain ⟨g, hg⟩ := ChainComplex.exists_homotopyOrbitsTransfer_f_eq
      (hT := J.pairingTranspose_comp_pairingTranspose K K) 0
    refine ⟨(g.hom (((J.quadraticPairingComplex K).iCycles 0).hom φ)) 0 0 ⟨by simp⟩
      (K.iCycles 0 y) (K.iCycles 0 y), ?_⟩
    rw [ChainComplex.homotopyOrbitsNorm_f_coeff_zero, hg]
    have hT (f : (J.pairingComplex K K).X 0) (x : K.X 0) :
        ((J.pairingTranspose K K).f 0).hom f 0 0 ⟨by simp⟩ x x = J (f 0 0 ⟨by simp⟩ x x) := by
      simpa using pairingTranspose_f_apply (J := J) 0 f 0 0 (by simp) x x
    simp [hT]
  · rw [ChainComplex.homotopyOrbitsNorm_f_coeff_succ]
    exact ⟨0, by simp⟩

/-! ### Quadratic forms on a module -/

section Single

variable {P : ModuleCat.{v} R}

variable (P) in
/-- The complex with `P` in degree `0`. -/
private abbrev singleComplex : ChainComplex (ModuleCat.{v} R) ℤ :=
  (single (ModuleCat.{v} R) (down ℤ) 0).obj P

/-- The form on the term of degree `0` of the complex with `P` in degree `0` which corresponds to a
form on `P`. -/
private abbrev singleForm (b : P →ₗ[R] J.FormDual P) :
    (singleComplex P).X 0 →ₗ[R] J.FormDual ((singleComplex P).X 0) :=
  J.formDualMap (singleObjXSelf (down ℤ) 0 P).hom.hom ∘ₗ b ∘ₗ
    (singleObjXSelf (down ℤ) 0 P).hom.hom

private lemma formPairing_singleForm_apply (b : P →ₗ[R] J.FormDual P) (h : (0 : ℤ) + 0 + 0 = 0)
    (x y : (singleComplex P).X 0) :
    J.formPairing (singleComplex P) (singleComplex P) (J.singleForm b) 0 0 ⟨h⟩ x y =
      b ((singleObjXSelf (down ℤ) 0 P).hom.hom x) ((singleObjXSelf (down ℤ) 0 P).hom.hom y) := by
  rw [formPairing_apply]
  simp

private lemma eq_zero_of_single_X {p : ℤ} (hp : p ≠ 0) (x : (singleComplex P).X p) : x = 0 :=
  have := ModuleCat.subsingleton_of_isZero (isZero_single_obj_X (down ℤ) 0 P p hp)
  Subsingleton.elim _ _

/-- Pairings of degree `n ≠ 0` of the complex with `P` in degree `0` with itself vanish. -/
private lemma isZero_pairingComplex_single_X {n : ℤ} (hn : n ≠ 0) :
    IsZero ((J.pairingComplex (singleComplex P) (singleComplex P)).X n) := by
  have : Subsingleton ((J.pairingComplex (singleComplex P) (singleComplex P)).X n) := by
    refine ⟨fun f g ↦ pairingComplex_X_ext fun p q h x y ↦ ?_⟩
    by_cases hp : p = 0
    · rw [eq_zero_of_single_X (by omega) y, map_zero, map_zero]
    · rw [eq_zero_of_single_X hp x, map_zero, map_zero]
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Pairings of degree `0` of the complex with `P` in degree `0` with itself agree when they agree
in degrees `(0, 0)`. -/
private lemma pairingComplex_single_X_zero_ext
    {f g : (J.pairingComplex (singleComplex P) (singleComplex P)).X 0}
    (hfg : ∀ x y, f 0 0 ⟨by simp⟩ x y = g 0 0 ⟨by simp⟩ x y) : f = g :=
  pairingComplex_X_ext fun p q h x y ↦ by
    by_cases hp : p = 0
    · subst hp
      obtain rfl : q = 0 := by omega
      exact hfg x y
    · rw [eq_zero_of_single_X hp x, map_zero, map_zero]

private lemma pairingComplex_single_d_eq_zero (n : ℤ) {m : ℤ} (hm : m ≠ 0) :
    (J.pairingComplex (singleComplex P) (singleComplex P)).d n m = 0 :=
  (J.isZero_pairingComplex_single_X hm).eq_zero_of_tgt _

variable (P) in
/-- Pairings of degree `0` of the complex with `P` in degree `0` with itself are forms on `P`. -/
private def singlePairingEquiv :
    (P →ₗ[R] J.FormDual P) ≃+ (J.pairingComplex (singleComplex P) (singleComplex P)).X 0 where
  toFun b := J.formPairing _ _ (J.singleForm b)
  invFun f := J.formDualMap (singleObjXSelf (down ℤ) 0 P).inv.hom ∘ₗ f 0 0 ⟨by simp⟩ ∘ₗ
    (singleObjXSelf (down ℤ) 0 P).inv.hom
  left_inv b := by
    ext x y
    simp only [LinearMap.comp_apply, formDualMap_apply]
    rw [formPairing_singleForm_apply]
    simp
  right_inv f := J.pairingComplex_single_X_zero_ext fun x y ↦ by
    rw [formPairing_singleForm_apply]
    simp
  map_add' b b' := J.pairingComplex_single_X_zero_ext fun x y ↦ by
    rw [pairingComplex_X_add_apply, LinearMap.add_apply, add_apply]
    iterate 3 rw [formPairing_singleForm_apply]
    simp

private lemma singlePairingEquiv_apply (b : P →ₗ[R] J.FormDual P) :
    J.singlePairingEquiv P b = J.formPairing _ _ (J.singleForm b) := rfl

private lemma pairingTranspose_singlePairingEquiv (b : P →ₗ[R] J.FormDual P) :
    ((J.pairingTranspose (singleComplex P) (singleComplex P)).f 0).hom (J.singlePairingEquiv P b) =
      J.singlePairingEquiv P (J.formTranspose b) := by
  rw [singlePairingEquiv_apply, pairingTranspose_formPairing, singlePairingEquiv_apply]
  congr 1
  ext
  simp

/-- The only nonzero summand of `Hom_R(K, DK)_{hC₂}` in degree `s` is that in position `s`. -/
private lemma isIso_quadraticPairingIncl_single (s : ℕ) {n : ℤ} (h : 0 + s = n) :
    IsIso (J.quadraticPairingIncl (singleComplex P) s h) :=
  ChainComplex.isIso_homotopyOrbitsIncl _ _ _ s h fun t q hq ht ↦
    J.isZero_pairingComplex_single_X (by omega)

/-- The element `b ⊗ e₀` is a cycle. -/
private lemma d_quadraticPairingIncl_formPairing (b : P →ₗ[R] J.FormDual P) :
    ((J.quadraticPairingComplex (singleComplex P)).d 0 (-1)).hom
      ((J.quadraticPairingIncl (singleComplex P) 0 (add_zero 0)).hom
        (J.formPairing _ _ (J.singleForm b))) = 0 := by
  rw [← AddCommGrpCat.comp_apply,
    ChainComplex.homotopyOrbitsIncl_zero_d _ _ _ _ (show (-1 : ℤ) + (0 : ℕ) = -1 by simp),
    J.pairingComplex_single_d_eq_zero _ (by simp),
    zero_comp, AddCommGrpCat.zero_apply]

/-- **The quadratic structure of a form.** The class in `H_0(Hom_R(K, DK)_{hC₂})` of a form `b` on
a module `P`, for the complex `K` with `P` in degree `0`: the class of the cycle `b ⊗ e₀`. The form
`b` need not be symmetric. -/
def singleQuadraticFormClass :
    (P →ₗ[R] J.FormDual P) →+
      (J.quadraticPairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)).homology 0 :=
  AddMonoidHom.mk' (fun b ↦ ((J.quadraticPairingComplex (singleComplex P)).homologyπ 0).hom <|
    (J.quadraticPairingComplex (singleComplex P)).addCommGrpCatCyclesMk _ (-1) (by simp)
      (J.d_quadraticPairingIncl_formPairing b)) fun b b' ↦ by
      rw [← map_add]
      congr 1
      exact addCommGrpCat_iCycles_injective _ _ (by simp [← singlePairingEquiv_apply])

/-- The quadratic structure of a form `b` is the class of the cycle `b ⊗ e₀`. The hypothesis `h`
always holds; it is needed to state the equation. -/
theorem singleQuadraticFormClass_apply (b : P →ₗ[R] J.FormDual P)
    (h : ((J.quadraticPairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)).d 0 (-1)).hom
      ((J.quadraticPairingIncl ((single (ModuleCat.{v} R) (down ℤ) 0).obj P) 0 (add_zero 0)).hom
        (J.formPairing _ _ (J.formDualMap (singleObjXSelf (down ℤ) 0 P).hom.hom ∘ₗ b ∘ₗ
          (singleObjXSelf (down ℤ) 0 P).hom.hom))) = 0) :
    J.singleQuadraticFormClass b =
      ((J.quadraticPairingComplex _).homologyπ 0).hom
        ((J.quadraticPairingComplex _).addCommGrpCatCyclesMk _ (-1) (by simp) h) :=
  (rfl)

/-- Every zero-dimensional quadratic structure on a module `P` is given by a form on `P`. -/
theorem singleQuadraticFormClass_surjective :
    Function.Surjective (J.singleQuadraticFormClass (P := P)) := by
  intro q
  obtain ⟨z, rfl⟩ := addCommGrpCat_homologyπ_surjective _ _ q
  have := J.isIso_quadraticPairingIncl_single (P := P) 0 (add_zero 0)
  obtain ⟨f, hf⟩ := (AddCommGrpCat.epi_iff_surjective
    (J.quadraticPairingIncl (singleComplex P) 0 (add_zero 0))).1 inferInstance
      (((J.quadraticPairingComplex (singleComplex P)).iCycles 0).hom z)
  obtain ⟨b, rfl⟩ := (J.singlePairingEquiv P).surjective f
  refine ⟨b, (J.singleQuadraticFormClass_apply b (J.d_quadraticPairingIncl_formPairing b)).trans ?_⟩
  congr 1
  apply addCommGrpCat_iCycles_injective
  rw [iCycles_addCommGrpCatCyclesMk, ← hf, singlePairingEquiv_apply]

/-- The boundary of `a ⊗ e₁`, for a form `a` on `P`, is `(a - aᵗ) ⊗ e₀`. -/
private lemma d_quadraticPairingIncl_one (a : P →ₗ[R] J.FormDual P) :
    ((J.quadraticPairingComplex (singleComplex P)).d 1 0).hom
        ((J.quadraticPairingIncl (singleComplex P) 1 (by simp)).hom (J.singlePairingEquiv P a)) =
      (J.quadraticPairingIncl (singleComplex P) 0 (add_zero 0)).hom
        (J.singlePairingEquiv P (a - J.formTranspose a)) := by
  rw [← AddCommGrpCat.comp_apply, ChainComplex.homotopyOrbitsIncl_succ_d _ _ _ 0 _
      (show (-1 : ℤ) + (0 + 1 : ℕ) = 0 by simp) (add_zero 0),
    J.pairingComplex_single_d_eq_zero _ (by simp)]
  simp [pairingTranspose_singlePairingEquiv, sub_eq_add_neg]

/-- **Forms with the same quadratic structure.** The quadratic structure of a form `b` on a module
`P` vanishes if and only if `b` is a difference `a - aᵗ` of a form and its transpose. Hence the
zero-dimensional quadratic structures on `P` are the coinvariants of transposition on forms. -/
theorem singleQuadraticFormClass_eq_zero_iff (b : P →ₗ[R] J.FormDual P) :
    J.singleQuadraticFormClass b = 0 ↔ ∃ a, a - J.formTranspose a = b := by
  have h₀ := J.isIso_quadraticPairingIncl_single (P := P) 0 (add_zero 0)
  have h₁ := J.isIso_quadraticPairingIncl_single (P := P) 1 (n := 1) (zero_add _)
  have hinj := (AddCommGrpCat.mono_iff_injective
    (J.quadraticPairingIncl (singleComplex P) 0 (add_zero 0))).1 inferInstance
  rw [singleQuadraticFormClass_apply _ _ (J.d_quadraticPairingIncl_formPairing b),
    addCommGrpCat_homologyπ_eq_zero_iff _ ((down ℤ).prev_eq' (show (down ℤ).Rel 1 0 by simp)),
    iCycles_addCommGrpCatCyclesMk, ← singlePairingEquiv_apply]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨f, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
      (J.quadraticPairingIncl (singleComplex P) 1 (zero_add _))).1 h₁.epi_of_iso y
    obtain ⟨a, rfl⟩ := (J.singlePairingEquiv P).surjective f
    rw [d_quadraticPairingIncl_one] at hy
    exact ⟨a, (J.singlePairingEquiv P).injective (hinj hy)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, J.d_quadraticPairingIncl_one a⟩

/-- **The symmetrization of the quadratic structure of a form `b`** is the symmetric structure of
the symmetric form `b + bᵗ`. -/
theorem homologyMap_symmetrization_singleQuadraticFormClass (b : P →ₗ[R] J.FormDual P) :
    (homologyMap (J.symmetrization ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)) 0).hom
        (J.singleQuadraticFormClass b) =
      singleFormClass (b + J.formTranspose b)
        (by rw [map_add, formTranspose_formTranspose, add_comm]) := by
  rw [singleQuadraticFormClass_apply _ _ (J.d_quadraticPairingIncl_formPairing b),
    homologyMap_homologyπ_addCommGrpCatCyclesMk]
  have hs : J.formTranspose (J.singleForm (b + J.formTranspose b)) =
      J.singleForm (b + J.formTranspose b) := by
    ext x y
    simp [add_comm]
  have ht : ((J.pairingTranspose (singleComplex P) (singleComplex P)).f 0).hom
      (J.formPairing _ _ (J.singleForm (b + J.formTranspose b))) =
        J.formPairing _ _ (J.singleForm (b + J.formTranspose b)) := by
    rw [pairingTranspose_formPairing, hs]
  have hd : ((J.pairingComplex (singleComplex P) (singleComplex P)).d 0 (0 - 1)).hom
      (J.formPairing _ _ (J.singleForm (b + J.formTranspose b))) = 0 := by
    rw [J.pairingComplex_single_d_eq_zero _ (by simp), AddCommGrpCat.zero_apply]
  rw [singleFormClass_def _ _ hs (by simp), symmetricFormClass_def _ _ _ ht hd,
    strictSymmetricClass_def _ _ _ (by
      rw [← AddCommGrpCat.comp_apply, ChainComplex.homotopyFixedPointsι_d (sub_add_cancel 0 1)]
      simp [ht, pairingComplex_single_d_eq_zero])]
  congr 1
  apply addCommGrpCat_iCycles_injective
  rw [iCycles_addCommGrpCatCyclesMk, iCycles_addCommGrpCatCyclesMk, ← AddCommGrpCat.comp_apply,
    ChainComplex.homotopyOrbitsNorm_f, ChainComplex.homotopyOrbitsIncl_zero_transfer_f_assoc,
    XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp, AddCommGrpCat.comp_apply]
  congr 1
  rw [← singlePairingEquiv_apply, ← singlePairingEquiv_apply, map_add,
    ← pairingTranspose_singlePairingEquiv]
  simp

end Single

/-- **Not every symmetric structure is a symmetrization.** Let `S` be a commutative ring in which
`1` is not of the form `a + a`, for instance `ℤ` or `𝔽₂`. Then symmetrization is not surjective on
zero-dimensional structures on the module `S`: the class of the form `⟨1⟩`, `(x, y) ↦ x y`, has a
nonzero Wu class. -/
theorem not_surjective_homologyMap_symmetrization {S : Type u} [CommRing S] (h : ¬Even (1 : S)) :
    ¬Function.Surjective (homologyMap ((trivial S S).symmetrization
      ((single (ModuleCat.{u} S) (down ℤ) 0).obj (.of S S))) 0).hom := by
  intro hs
  obtain ⟨q, hq⟩ := hs (singleFormClass (P := .of S S)
    ((formDualTrivialEquiv (S := S) S).symm.toLinearMap ∘ₗ LinearMap.mul S S) (by ext; simp))
  refine wuClass_singleFormClass_mul_ne_zero h ?_
  rw [← hq, wuClass_homologyMap_symmetrization]

end TauCeti.ModuleWithInvolution
