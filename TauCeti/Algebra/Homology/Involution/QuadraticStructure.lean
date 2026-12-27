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
map `K' ⟶ K` is functorial, homotopic maps induce homotopic pullbacks, and a homotopy equivalence
induces a homotopy equivalence.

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
* `Homotopy.quadraticPairingComplexMap`, `HomotopyEquiv.quadraticPairingComplex`: the pullback of
  elements of `Hom_R(K, DK)_{hC₂}` along homotopies and homotopy equivalences.
* `TauCeti.ModuleWithInvolution.symmetrization`: symmetrization, from quadratic to symmetric
  structures.
* `TauCeti.ModuleWithInvolution.singleQuadraticFormClass`: the quadratic structure of a form on a
  module.

## Main results

* `Homotopy.quadraticPairingIncl_zero_quadraticPairingComplexMap_hom`,
  `Homotopy.quadraticPairingIncl_succ_quadraticPairingComplexMap_hom`: the homotopy between
  pullbacks of quadratic structures on the summands.
* `TauCeti.ModuleWithInvolution.quasiIso_quadraticPairingComplexMap`: homotopy invariance.
* `TauCeti.ModuleWithInvolution.homologyMap_symmetrization_homologyMap_homotopyOrbitsι`: the
  symmetrization of the quadratic structure `b ⊗ e₀` of a closed pairing `b` is given by `b + T b`.
* `TauCeti.ModuleWithInvolution.wuClass_homologyMap_symmetrization_eq_zero`: the Wu classes of a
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

/-- The pullback of elements of `Hom_R(K, DK)_{hC₂}` is the map of homotopy orbits induced by the
pullback of pairings. -/
theorem quadraticPairingComplexMap_def (φ : K' ⟶ K) :
    J.quadraticPairingComplexMap φ = ChainComplex.homotopyOrbitsMap
      (J.pairingTranspose_comp_pairingTranspose K K)
      (J.pairingTranspose_comp_pairingTranspose K' K') (J.pairingComplexMap φ φ)
      (J.pairingComplexMap_comp_pairingTranspose φ φ).symm :=
  (rfl)

/-- Pulling back elements of `Hom_R(K, DK)_{hC₂}` along the identity is the identity. -/
@[simp]
theorem quadraticPairingComplexMap_id : J.quadraticPairingComplexMap (𝟙 K) = 𝟙 _ := by
  simp only [quadraticPairingComplexMap, pairingComplexMap_id]
  exact ChainComplex.homotopyOrbitsMap_id _

variable {K}

/-- Pulling back elements of `Hom_R(K, DK)_{hC₂}` along the zero map is zero. -/
@[simp]
theorem quadraticPairingComplexMap_zero : J.quadraticPairingComplexMap (0 : K' ⟶ K) = 0 := by
  simp only [quadraticPairingComplexMap, pairingComplexMap_zero_left]
  exact ChainComplex.homotopyOrbitsMap_zero _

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
  ChainComplex.homotopyOrbitsIncl_homotopyOrbitsMap_f _ _ s h

end TauCeti.ModuleWithInvolution

namespace Homotopy

open TauCeti TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {K K' : ChainComplex (ModuleCat.{v} R) ℤ} {φ₁ φ₂ : K' ⟶ K}

/-- **Homotopic chain maps induce homotopic maps on quadratic structures.** A homotopy from `φ₁` to
`φ₂` gives a homotopy between the pullbacks `Hom_R(K, DK)_{hC₂} ⟶ Hom_R(K', DK')_{hC₂}` along `φ₁`
and `φ₂`, although the homotopy between the pullbacks of pairings does not commute with
transposition. -/
def quadraticPairingComplexMap (h : Homotopy φ₁ φ₂) (J : ModuleWithInvolution R M) :
    Homotopy (J.quadraticPairingComplexMap φ₁) (J.quadraticPairingComplexMap φ₂) :=
  (h.pairingComplexMap h J).homotopyOrbitsMap _ _ (h.pairingSquare J)
    (fun _ _ _ _ hki _ ↦ h.transpose_pairingComplexMap_hom J hki)
    fun i j _ ↦ h.transpose_pairingSquare J i j

/-- **The homotopy between pullbacks of quadratic structures, in position `0`.** It sends `f ⊗ e₀`
to `H f ⊗ e₀`, for the homotopy `H` between the pullbacks of pairings. -/
@[reassoc]
theorem quadraticPairingIncl_zero_quadraticPairingComplexMap_hom (h : Homotopy φ₁ φ₂)
    (J : ModuleWithInvolution R M) {n m p q : ℤ} (hp : p + (0 : ℕ) = n) (hq : q + (0 : ℕ) = m) :
    J.quadraticPairingIncl K 0 hp ≫ (h.quadraticPairingComplexMap J).hom n m =
      (h.pairingComplexMap h J).hom p q ≫ J.quadraticPairingIncl K' 0 hq :=
  homotopyOrbitsIncl_zero_homotopyOrbitsMap_hom _ _ _ _ _ _ hp hq

/-- **The homotopy between pullbacks of quadratic structures, in position `s + 1`.** It sends
`f ⊗ e_{s + 1}`, of degree `n`, to `H f ⊗ e_{s + 1} + (-1)ⁿ G (T f) ⊗ e_s`, for the homotopy `H`
between the pullbacks of pairings, the transposition `T` and the family
`G = Homotopy.pairingSquare`. -/
@[reassoc]
theorem quadraticPairingIncl_succ_quadraticPairingComplexMap_hom (h : Homotopy φ₁ φ₂)
    (J : ModuleWithInvolution R M) {n m p q r : ℤ} (hnm : n + 1 = m) (s : ℕ)
    (hp : p + (s + 1 : ℕ) = n) (hq : q + (s + 1 : ℕ) = m) (hr : r + s = m) :
    J.quadraticPairingIncl K (s + 1) hp ≫ (h.quadraticPairingComplexMap J).hom n m =
      (h.pairingComplexMap h J).hom p q ≫ J.quadraticPairingIncl K' (s + 1) hq +
        n.negOnePow • (J.pairingTranspose K K).f p ≫ h.pairingSquare J p r ≫
          J.quadraticPairingIncl K' s hr :=
  homotopyOrbitsIncl_succ_homotopyOrbitsMap_hom _ _ _ _ _ _ hnm s hp hq hr

end Homotopy

namespace HomotopyEquiv

open TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {K K' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- **Homotopy invariance of the homotopy orbits of the transposition.** A homotopy equivalence
`K' ≃ K` induces a homotopy equivalence `Hom_R(K, DK)_{hC₂} ≃ Hom_R(K', DK')_{hC₂}`. -/
def quadraticPairingComplex (e : HomotopyEquiv K' K) (J : TauCeti.ModuleWithInvolution R M) :
    HomotopyEquiv (J.quadraticPairingComplex K) (J.quadraticPairingComplex K') where
  hom := J.quadraticPairingComplexMap e.hom
  inv := J.quadraticPairingComplexMap e.inv
  homotopyHomInvId := (Homotopy.ofEq (quadraticPairingComplexMap_comp J _ _).symm).trans <|
    (e.homotopyInvHomId.quadraticPairingComplexMap J).trans
      (.ofEq (quadraticPairingComplexMap_id J K))
  homotopyInvHomId := (Homotopy.ofEq (quadraticPairingComplexMap_comp J _ _).symm).trans <|
    (e.homotopyHomInvId.quadraticPairingComplexMap J).trans
      (.ofEq (quadraticPairingComplexMap_id J K'))

/-- The homotopy equivalence of homotopy orbits is the pullback along the forward map. -/
@[simp]
theorem quadraticPairingComplex_hom (e : HomotopyEquiv K' K)
    (J : TauCeti.ModuleWithInvolution R M) :
    (e.quadraticPairingComplex J).hom = J.quadraticPairingComplexMap e.hom :=
  (rfl)

/-- Its inverse is the pullback along the inverse map. -/
@[simp]
theorem quadraticPairingComplex_inv (e : HomotopyEquiv K' K)
    (J : TauCeti.ModuleWithInvolution R M) :
    (e.quadraticPairingComplex J).inv = J.quadraticPairingComplexMap e.inv :=
  (rfl)

end HomotopyEquiv

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M) {K K' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- A homotopy equivalence `K' ≃ K` induces a quasi-isomorphism
`Hom_R(K, DK)_{hC₂} ⟶ Hom_R(K', DK')_{hC₂}`. -/
theorem quasiIso_quadraticPairingComplexMap (e : HomotopyEquiv K' K) :
    QuasiIso (J.quadraticPairingComplexMap e.hom) :=
  (e.quadraticPairingComplex J).quasiIso_hom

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
  rw [quadraticPairingComplexMap_def, symmetricPairingComplexMap_def]
  exact ChainComplex.homotopyOrbitsMap_comp_homotopyOrbitsNorm _ _

/-- **The symmetrization of the quadratic structure `b ⊗ e₀` of a closed pairing `b`** is the class
of the closed symmetric pairing `b + T b`. The hypotheses `hs` and `hd'` always hold; they are
needed to state the equation. -/
theorem homologyMap_symmetrization_homologyMap_homotopyOrbitsι {m : ℤ}
    (b : (J.pairingComplex K K).X m) (hd : ((J.pairingComplex K K).d m (m - 1)).hom b = 0)
    (hs : ((J.pairingTranspose K K).f m).hom (b + ((J.pairingTranspose K K).f m).hom b) =
      b + ((J.pairingTranspose K K).f m).hom b)
    (hd' : ((J.pairingComplex K K).d m (m - 1)).hom
      (b + ((J.pairingTranspose K K).f m).hom b) = 0) :
    (homologyMap (J.symmetrization K) m).hom
        ((homologyMap ((J.pairingComplex K K).homotopyOrbitsι (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)) m).hom
            (((J.pairingComplex K K).homologyπ m).hom
              ((J.pairingComplex K K).addCommGrpCatCyclesMk b (m - 1) (by simp) hd))) =
      strictSymmetricClass (b + ((J.pairingTranspose K K).f m).hom b) hs hd' := by
  rw [homologyMap_homologyπ_addCommGrpCatCyclesMk, homologyMap_homologyπ_addCommGrpCatCyclesMk,
    strictSymmetricClass_def _ _ _ (by
      rw [← AddCommGrpCat.comp_apply, ChainComplex.homotopyFixedPointsι_d (sub_add_cancel m 1)]
      simp [Units.smul_def, hs, hd'])]
  congr 1
  apply addCommGrpCat_iCycles_injective
  rw [iCycles_addCommGrpCatCyclesMk, iCycles_addCommGrpCatCyclesMk, ← AddCommGrpCat.comp_apply]
  simp [ChainComplex.homotopyOrbitsNorm_f]

variable {J} in
/-- **The Wu classes of a symmetrization vanish.** So a symmetric structure with a nonzero Wu class
is not the symmetrization of a quadratic structure. -/
@[simp]
theorem wuClass_homologyMap_symmetrization_eq_zero (n : ℕ) {m p : ℤ} (hm : (n : ℤ) = m)
    (hp : p + m = 0) (q : (J.quadraticPairingComplex K).homology m) :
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
`P` vanishes if and only if `b` is a difference `a - aᵗ` of a form and its transpose. Together with
`singleQuadraticFormClass_surjective`, this identifies the zero-dimensional quadratic structures on
`P` with the coinvariants of transposition on forms. -/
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
  have hd (f : (J.pairingComplex (singleComplex P) (singleComplex P)).X 0) :
      ((J.pairingComplex (singleComplex P) (singleComplex P)).d 0 (0 - 1)).hom f = 0 := by
    rw [J.pairingComplex_single_d_eq_zero _ (by simp), AddCommGrpCat.zero_apply]
  have hs : J.formTranspose (J.singleForm (b + J.formTranspose b)) =
      J.singleForm (b + J.formTranspose b) := by
    ext x y
    simp [add_comm]
  have ht : ((J.pairingTranspose (singleComplex P) (singleComplex P)).f 0).hom
      (J.formPairing _ _ (J.singleForm (b + J.formTranspose b))) =
        J.formPairing _ _ (J.singleForm (b + J.formTranspose b)) := by
    rw [pairingTranspose_formPairing, hs]
  have hb : J.formPairing _ _ (J.singleForm b) +
      ((J.pairingTranspose (singleComplex P) (singleComplex P)).f 0).hom
        (J.formPairing _ _ (J.singleForm b)) =
      J.formPairing _ _ (J.singleForm (b + J.formTranspose b)) := by
    simp only [← singlePairingEquiv_apply, pairingTranspose_singlePairingEquiv, map_add]
  have hc : J.singleQuadraticFormClass b =
      (homologyMap ((J.pairingComplex (singleComplex P) (singleComplex P)).homotopyOrbitsι
        (J.pairingTranspose _ _) (J.pairingTranspose_comp_pairingTranspose _ _)) 0).hom
        (((J.pairingComplex _ _).homologyπ 0).hom
          ((J.pairingComplex _ _).addCommGrpCatCyclesMk _ (0 - 1) (by simp)
            (hd (J.formPairing _ _ (J.singleForm b))))) := by
    rw [singleQuadraticFormClass_apply _ _ (J.d_quadraticPairingIncl_formPairing b),
      homologyMap_homologyπ_addCommGrpCatCyclesMk]
    congr 1
    apply addCommGrpCat_iCycles_injective
    rw [iCycles_addCommGrpCatCyclesMk, iCycles_addCommGrpCatCyclesMk,
      ChainComplex.homotopyOrbitsι_f]
  rw [hc, homologyMap_symmetrization_homologyMap_homotopyOrbitsι _ _ _ (by rw [hb, ht]) (hd _),
    singleFormClass_def _ _ hs (by simp), symmetricFormClass_def _ _ _ ht (hd _)]
  congr 1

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
  rw [← hq, wuClass_homologyMap_symmetrization_eq_zero]

end TauCeti.ModuleWithInvolution
