/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Norm
public import TauCeti.Algebra.Homology.Involution.Pairing.Single
public import TauCeti.Algebra.Homology.Involution.WuClass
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
* `TauCeti.ModuleWithInvolution.d_quadraticPairingIncl_one_singlePairingEquiv`: for a form `a` on a
  module, the boundary of `a ⊗ e₁` is `(a - aᵗ) ⊗ e₀`.
* `TauCeti.ModuleWithInvolution.singleQuadraticFormClass_surjective` and
  `TauCeti.ModuleWithInvolution.singleQuadraticFormClass_eq_zero_iff`: zero-dimensional quadratic
  structures on a module `P` are forms on `P` modulo the differences `a - aᵗ`.
* `TauCeti.ModuleWithInvolution.homologyMap_quadraticPairingComplexMap_singleQuadraticFormClass`:
  pulling back the quadratic structure of `b` along a linear map pulls back `b`.
* `TauCeti.ModuleWithInvolution.homologyMap_symmetrization_singleQuadraticFormClass`: the
  symmetrization of the quadratic structure of `b` is given by `b + bᵗ`.
* `TauCeti.ModuleWithInvolution.not_surjective_homologyMap_symmetrization`: for a commutative ring
  `S` with the identity involution, symmetrization is not surjective on zero-dimensional structures
  on the module `S` when `1` is not of the form `a + a`.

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

/-- Pulling back a quadratic class along `φ'` and then along `φ` is pulling it back along the
composite `φ ≫ φ'`. -/
theorem homologyMap_quadraticPairingComplexMap_comp_apply (φ : K'' ⟶ K') (φ' : K' ⟶ K) {n : ℤ}
    (q : (J.quadraticPairingComplex K).homology n) :
    (homologyMap (J.quadraticPairingComplexMap φ) n).hom
        ((homologyMap (J.quadraticPairingComplexMap φ') n).hom q) =
      (homologyMap (J.quadraticPairingComplexMap (φ ≫ φ')) n).hom q := by
  rw [quadraticPairingComplexMap_comp, homologyMap_comp, AddCommGrpCat.comp_apply]

/-- Transport of quadratic structures along a composite is the composite of the transports. -/
theorem homologyMap_quadraticPairingComplexMap_formDualComplexMap_comp_apply
    {C C' C'' : ChainComplex (ModuleCat.{v} R) ℤ} (φ : C ⟶ C') (ψ : C' ⟶ C'') {n : ℤ}
    (q : (J.quadraticPairingComplex (J.formDualComplex C)).homology n) :
    (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap (φ ≫ ψ))) n).hom q =
      (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap ψ)) n).hom
        ((homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap φ)) n).hom q) := by
  rw [formDualComplexMap_comp, homologyMap_quadraticPairingComplexMap_comp_apply]

/-- The pullback of `f ⊗ e_s`, for a pairing `f`, is the pullback of `f` tensored with `e_s`. -/
@[reassoc (attr := simp)]
theorem quadraticPairingIncl_quadraticPairingComplexMap_f (φ : K' ⟶ K) (s : ℕ) {p n : ℤ}
    (h : p + s = n) :
    J.quadraticPairingIncl K s h ≫ (J.quadraticPairingComplexMap φ).f n =
      (J.pairingComplexMap φ φ).f p ≫ J.quadraticPairingIncl K' s h :=
  ChainComplex.homotopyOrbitsIncl_homotopyOrbitsMap_f _ _ s h

/-- The chain map `f ↦ f ⊗ e₀` commutes with pulling back along a chain map. -/
@[reassoc (attr := simp)]
theorem homotopyOrbitsι_comp_quadraticPairingComplexMap (φ : K' ⟶ K) :
    (J.pairingComplex K K).homotopyOrbitsι (J.pairingTranspose K K)
        (J.pairingTranspose_comp_pairingTranspose K K) ≫ J.quadraticPairingComplexMap φ =
      J.pairingComplexMap φ φ ≫ (J.pairingComplex K' K').homotopyOrbitsι
        (J.pairingTranspose K' K') (J.pairingTranspose_comp_pairingTranspose K' K') := by
  rw [quadraticPairingComplexMap_def, ChainComplex.homotopyOrbitsι_comp_homotopyOrbitsMap]

/-- The transfer `f ⊗ e₀ ↦ f + T f` commutes with pulling back along a chain map. -/
@[reassoc (attr := simp)]
theorem quadraticPairingComplexMap_comp_homotopyOrbitsTransfer (φ : K' ⟶ K) :
    J.quadraticPairingComplexMap φ ≫ (J.pairingComplex K' K').homotopyOrbitsTransfer
        (J.pairingTranspose K' K') (J.pairingTranspose_comp_pairingTranspose K' K') =
      (J.pairingComplex K K).homotopyOrbitsTransfer (J.pairingTranspose K K)
        (J.pairingTranspose_comp_pairingTranspose K K) ≫ J.pairingComplexMap φ φ := by
  rw [quadraticPairingComplexMap_def, ChainComplex.homotopyOrbitsMap_comp_homotopyOrbitsTransfer]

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
    (fun _ _ _ _ hki _ ↦
      h.pairingTranspose_comp_pairingComplexMap_hom_comp_pairingTranspose_sub J hki)
    fun i j _ ↦ h.pairingTranspose_comp_pairingSquare_comp_pairingTranspose J i j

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
    (J : ModuleWithInvolution R M) {n m p q r : ℤ} (s : ℕ) (hp : p + (s + 1 : ℕ) = n)
    (hq : q + (s + 1 : ℕ) = m) (hr : r + s = m) :
    J.quadraticPairingIncl K (s + 1) hp ≫ (h.quadraticPairingComplexMap J).hom n m =
      (h.pairingComplexMap h J).hom p q ≫ J.quadraticPairingIncl K' (s + 1) hq +
        n.negOnePow • (J.pairingTranspose K K).f p ≫ h.pairingSquare J p r ≫
          J.quadraticPairingIncl K' s hr := by
  by_cases hnm : n + 1 = m
  · exact homotopyOrbitsIncl_succ_homotopyOrbitsMap_hom _ _ _ _ _ _ hnm s hp hq hr
  · rw [Homotopy.zero _ n m (by simpa using hnm), Homotopy.zero _ p q (by simp; omega),
      h.pairingSquare_eq_zero J (by omega)]
    simp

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
@[reassoc (attr := simp)]
theorem quadraticPairingComplexMap_comp_symmetrization (φ : K' ⟶ K) :
    J.quadraticPairingComplexMap φ ≫ J.symmetrization K' =
      J.symmetrization K ≫ J.symmetricPairingComplexMap φ := by
  rw [quadraticPairingComplexMap_def, symmetricPairingComplexMap_def]
  exact ChainComplex.homotopyOrbitsMap_comp_homotopyOrbitsNorm _ _

/-- Symmetrization of quadratic classes commutes with pulling back along a chain map. -/
theorem homologyMap_symmetrization_homologyMap_quadraticPairingComplexMap (φ : K' ⟶ K) {n : ℤ}
    (q : (J.quadraticPairingComplex K).homology n) :
    (homologyMap (J.symmetrization K') n).hom
        ((homologyMap (J.quadraticPairingComplexMap φ) n).hom q) =
      (homologyMap (J.symmetricPairingComplexMap φ) n).hom
        ((homologyMap (J.symmetrization K) n).hom q) := by
  rw [← AddCommGrpCat.comp_apply, ← homologyMap_comp,
    quadraticPairingComplexMap_comp_symmetrization, homologyMap_comp, AddCommGrpCat.comp_apply]

/-- **The symmetrization of the quadratic structure `b ⊗ e₀` of a closed pairing `b`** is the class
of the closed symmetric pairing `b + T b`. -/
theorem homologyMap_symmetrization_homologyMap_homotopyOrbitsι {m : ℤ}
    (b : (J.pairingComplex K K).X m) (hd : ((J.pairingComplex K K).d m (m - 1)).hom b = 0) :
    (homologyMap (J.symmetrization K) m).hom
        ((homologyMap ((J.pairingComplex K K).homotopyOrbitsι (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)) m).hom
            (((J.pairingComplex K K).homologyπ m).hom
              ((J.pairingComplex K K).addCommGrpCatCyclesMk b (m - 1) (by simp) hd))) =
      strictSymmetricClass (b + ((J.pairingTranspose K K).f m).hom b)
        (J.pairingTranspose_f_add_pairingTranspose_f b)
        (J.pairingComplex_d_add_pairingTranspose_f_eq_zero hd) := by
  have hs := J.pairingTranspose_f_add_pairingTranspose_f b
  have hd' := J.pairingComplex_d_add_pairingTranspose_f_eq_zero hd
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

/-- For the complex `K` with `P` in degree `0`, the inclusion of the pairings of degree `0` in
position `s` is an isomorphism: this is the only nonzero summand of `Hom_R(K, DK)_{hC₂}` in degree
`s`. -/
lemma isIso_quadraticPairingIncl_single (s : ℕ) {n : ℤ} (h : 0 + s = n) :
    IsIso (J.quadraticPairingIncl ((single (ModuleCat.{v} R) (down ℤ) 0).obj P) s h) :=
  ChainComplex.isIso_homotopyOrbitsIncl _ _ _ s h fun t q hq ht ↦
    J.isZero_pairingComplex_single_X (by omega)

/-- For a form `b` on `P`, the element `b ⊗ e₀` is a cycle. -/
@[simp]
lemma d_quadraticPairingIncl_zero_singlePairingEquiv (b : P →ₗ[R] J.FormDual P) :
    ((J.quadraticPairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)).d 0 (-1)).hom
      ((J.quadraticPairingIncl ((single (ModuleCat.{v} R) (down ℤ) 0).obj P) 0 (add_zero 0)).hom
        (J.singlePairingEquiv P P b)) = 0 := by
  rw [← AddCommGrpCat.comp_apply,
    ChainComplex.homotopyOrbitsIncl_zero_d _ _ _ _ (show (-1 : ℤ) + (0 : ℕ) = -1 by simp),
    pairingComplex_single_d_eq_zero, zero_comp, AddCommGrpCat.zero_apply]

/-- **The quadratic structure of a form.** The class in `H_0(Hom_R(K, DK)_{hC₂})` of a form `b` on
a module `P`, for the complex `K` with `P` in degree `0`: the class of the cycle `b ⊗ e₀`. The form
`b` need not be symmetric. -/
def singleQuadraticFormClass :
    (P →ₗ[R] J.FormDual P) →+
      (J.quadraticPairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)).homology 0 :=
  AddMonoidHom.mk' (fun b ↦ ((J.quadraticPairingComplex (singleComplex P)).homologyπ 0).hom <|
    (J.quadraticPairingComplex (singleComplex P)).addCommGrpCatCyclesMk _ (-1) (by simp)
      (J.d_quadraticPairingIncl_zero_singlePairingEquiv b)) fun b b' ↦ by
      rw [← map_add]
      congr 1
      exact addCommGrpCat_iCycles_injective _ _ (by simp)

/-- The quadratic structure of a form `b` is the class of the cycle `b ⊗ e₀`. -/
theorem singleQuadraticFormClass_apply (b : P →ₗ[R] J.FormDual P) :
    J.singleQuadraticFormClass b =
      ((J.quadraticPairingComplex _).homologyπ 0).hom
        ((J.quadraticPairingComplex _).addCommGrpCatCyclesMk _ (-1) (by simp)
          (J.d_quadraticPairingIncl_zero_singlePairingEquiv b)) :=
  (rfl)

/-- **Pulling back the quadratic structure of a form** `b` on `P` along a linear map `g : P' ⟶ P`
gives the quadratic structure of the form `(x, y) ↦ b (g x, g y)`. -/
@[simp]
theorem homologyMap_quadraticPairingComplexMap_singleQuadraticFormClass {P' : ModuleCat.{v} R}
    (g : P' ⟶ P) (b : P →ₗ[R] J.FormDual P) :
    (homologyMap (J.quadraticPairingComplexMap ((single (ModuleCat.{v} R) (down ℤ) 0).map g))
        0).hom (J.singleQuadraticFormClass b) =
      J.singleQuadraticFormClass (J.formDualMap g.hom ∘ₗ b ∘ₗ g.hom) := by
  rw [singleQuadraticFormClass_apply, singleQuadraticFormClass_apply,
    homologyMap_homologyπ_addCommGrpCatCyclesMk]
  congr 1
  apply addCommGrpCat_iCycles_injective
  rw [iCycles_addCommGrpCatCyclesMk, iCycles_addCommGrpCatCyclesMk, ← AddCommGrpCat.comp_apply,
    quadraticPairingIncl_quadraticPairingComplexMap_f, AddCommGrpCat.comp_apply,
    pairingComplexMap_singlePairingEquiv]

/-- Every zero-dimensional quadratic structure on a module `P` is given by a form on `P`. -/
theorem singleQuadraticFormClass_surjective :
    Function.Surjective (J.singleQuadraticFormClass (P := P)) := by
  intro q
  obtain ⟨z, rfl⟩ := addCommGrpCat_homologyπ_surjective _ _ q
  have := J.isIso_quadraticPairingIncl_single (P := P) 0 (add_zero 0)
  obtain ⟨f, hf⟩ := (AddCommGrpCat.epi_iff_surjective
    (J.quadraticPairingIncl (singleComplex P) 0 (add_zero 0))).1 inferInstance
      (((J.quadraticPairingComplex (singleComplex P)).iCycles 0).hom z)
  obtain ⟨b, rfl⟩ := (J.singlePairingEquiv P P).surjective f
  refine ⟨b, (J.singleQuadraticFormClass_apply b).trans ?_⟩
  congr 1
  apply addCommGrpCat_iCycles_injective
  rw [iCycles_addCommGrpCatCyclesMk, ← hf]

/-- The boundary of `a ⊗ e₁`, for a form `a` on `P`, is `(a - aᵗ) ⊗ e₀`. -/
@[simp]
lemma d_quadraticPairingIncl_one_singlePairingEquiv (a : P →ₗ[R] J.FormDual P) :
    ((J.quadraticPairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)).d 1 0).hom
        ((J.quadraticPairingIncl ((single (ModuleCat.{v} R) (down ℤ) 0).obj P) 1
          (by simp)).hom (J.singlePairingEquiv P P a)) =
      (J.quadraticPairingIncl ((single (ModuleCat.{v} R) (down ℤ) 0).obj P) 0 (add_zero 0)).hom
        (J.singlePairingEquiv P P (a - J.formTranspose a)) := by
  rw [← AddCommGrpCat.comp_apply, ChainComplex.homotopyOrbitsIncl_succ_d _ _ _ 0 _
      (show (-1 : ℤ) + (0 + 1 : ℕ) = 0 by simp) (add_zero 0),
    pairingComplex_single_d_eq_zero]
  simp [sub_eq_add_neg]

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
  rw [singleQuadraticFormClass_apply,
    addCommGrpCat_homologyπ_eq_zero_iff _ ((down ℤ).prev_eq' (show (down ℤ).Rel 1 0 by simp)),
    iCycles_addCommGrpCatCyclesMk]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨f, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
      (J.quadraticPairingIncl (singleComplex P) 1 (zero_add _))).1 h₁.epi_of_iso y
    obtain ⟨a, rfl⟩ := (J.singlePairingEquiv P P).surjective f
    rw [d_quadraticPairingIncl_one_singlePairingEquiv] at hy
    exact ⟨a, (J.singlePairingEquiv P P).injective (hinj hy)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, J.d_quadraticPairingIncl_one_singlePairingEquiv a⟩

/-- **The symmetrization of the quadratic structure of a form `b`** is the symmetric structure of
the symmetric form `b + bᵗ`. -/
@[simp]
theorem homologyMap_symmetrization_singleQuadraticFormClass (b : P →ₗ[R] J.FormDual P) :
    (homologyMap (J.symmetrization ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)) 0).hom
        (J.singleQuadraticFormClass b) =
      singleFormClass (b + J.formTranspose b) (J.formTranspose_add_formTranspose_self b) := by
  have hd (f : (J.pairingComplex (singleComplex P) (singleComplex P)).X 0) :
      ((J.pairingComplex (singleComplex P) (singleComplex P)).d 0 (0 - 1)).hom f = 0 := by
    rw [pairingComplex_single_d_eq_zero, AddCommGrpCat.zero_apply]
  have hc : J.singleQuadraticFormClass b =
      (homologyMap ((J.pairingComplex (singleComplex P) (singleComplex P)).homotopyOrbitsι
        (J.pairingTranspose _ _) (J.pairingTranspose_comp_pairingTranspose _ _)) 0).hom
        (((J.pairingComplex _ _).homologyπ 0).hom
          ((J.pairingComplex _ _).addCommGrpCatCyclesMk _ (0 - 1) (by simp)
            (hd (J.singlePairingEquiv P P b)))) := by
    rw [singleQuadraticFormClass_apply, homologyMap_homologyπ_addCommGrpCatCyclesMk]
    congr 1
    apply addCommGrpCat_iCycles_injective
    rw [iCycles_addCommGrpCatCyclesMk, iCycles_addCommGrpCatCyclesMk,
      ChainComplex.homotopyOrbitsι_f]
  have hs := J.formTranspose_add_formTranspose_self b
  have ht : ((J.pairingTranspose (singleComplex P) (singleComplex P)).f 0).hom
      (J.singlePairingEquiv P P (b + J.formTranspose b)) =
        J.singlePairingEquiv P P (b + J.formTranspose b) := by
    rw [pairingTranspose_singlePairingEquiv, hs]
  have hb : J.singlePairingEquiv P P b +
      ((J.pairingTranspose (singleComplex P) (singleComplex P)).f 0).hom
        (J.singlePairingEquiv P P b) = J.singlePairingEquiv P P (b + J.formTranspose b) := by
    rw [pairingTranspose_singlePairingEquiv, map_add]
  rw [hc, homologyMap_symmetrization_homologyMap_homotopyOrbitsι _ _ (hd _),
    singleFormClass_def _ _ (by ext x y; simp [add_comm]) (by simp),
    symmetricFormClass_def _ _ _ (by rw [← singlePairingEquiv_apply, ht]) (hd _)]
  congr 1
  rw [hb, singlePairingEquiv_apply]

end Single

/-- **Not every symmetric structure is a symmetrization.** Let `S` be a commutative ring, with the
identity involution, in which `1` is not of the form `a + a`, for instance `ℤ` or `𝔽₂`. Then
symmetrization is not surjective on zero-dimensional structures on the module `S`: the class of the
form `⟨1⟩`, `(x, y) ↦ x y`, has a nonzero Wu class. -/
theorem not_surjective_homologyMap_symmetrization {S : Type u} [CommRing S] (h : ¬Even (1 : S)) :
    ¬Function.Surjective (homologyMap ((trivial S S).symmetrization
      ((single (ModuleCat.{u} S) (down ℤ) 0).obj (.of S S))) 0).hom := by
  intro hs
  obtain ⟨q, hq⟩ := hs (singleFormClass (P := .of S S)
    ((formDualEquivDual S (secondAction_trivial S S)).symm.toLinearMap ∘ₗ LinearMap.mul S S)
    (by ext; simp))
  refine wuClass_singleFormClass_mul_ne_zero h ?_
  rw [← hq, wuClass_homologyMap_symmetrization_eq_zero]

end TauCeti.ModuleWithInvolution
