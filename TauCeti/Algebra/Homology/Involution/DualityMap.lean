/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import TauCeti.Algebra.Homology.Embedding.Regrade
public import TauCeti.Algebra.Homology.Involution.PairingComplex
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.HomComplex.Cohomology

/-!
# The duality map of a pairing of chain complexes

Let `J` be a module with involution on `M` over a ring `R`, and let `K` and `L` be chain complexes
of left `R`-modules. A cycle `f` of degree `n` in the complex of pairings `Hom_R(K, DL)`
(`TauCeti.ModuleWithInvolution.pairingComplex`) is a family of maps `K_p → D(L_q) = (DL)_(p + n)`,
for `p + q + n = 0`, commuting with the differentials up to the sign `(-1)ⁿ`. This is a chain map
`K ⟶ DL[-n]`, the **duality map** of `f`, and pairings which differ by a boundary have homotopic
duality maps. This file constructs the duality map and shows that it identifies the homology of the
complex of pairings with homotopy classes of chain maps:

`H_n(Hom_R(K, DL)) ≃ [K, DL[-n]]`  (`TauCeti.ModuleWithInvolution.pairingHomologyEquiv`).

For `K = L = DC` the group on the left contains the class underlying an `n`-dimensional symmetric
structure on `C`, and its duality map `DC ⟶ DDC[-n]` is, up to the shift and the bidual map of `C`,
Ranicki's map `C^(n-*) → C`.

**Grading.** Mathlib provides the shift, the Hom complex and the triangulated homotopy category for
cochain complexes. The chain complexes `K` and `DL` are therefore regraded to cochain complexes by
`Kⁱ = K_(-i)`, the restriction along `ComplexShape.embeddingUpIntDownInt`; the homological shift
`[-n]` is then the shift `⟦-n⟧`. With this convention no sign is needed: the pairing `f` is
literally the family of components of its duality map, and the complex of pairings is the regraded
Hom complex (`TauCeti.ModuleWithInvolution.pairingComplexIso`).

The complex of pairings has values in `AddCommGrpCat`, like Mathlib's `CochainComplex.HomComplex`,
which is therefore the Hom complex used here. For `CochainComplex.linearHomComplex`, with values in
modules, the comparison with homotopy classes is
`TauCeti.restrictionLinearHomComplexHomologyLinearEquiv`.

## Main definitions

* `TauCeti.ModuleWithInvolution.pairingCochain`: a pairing of degree `n` as a cochain of degree
  `-n` from `K` to `DL`.
* `TauCeti.ModuleWithInvolution.pairingComplexIso`: the complex of pairings is the Hom complex from
  `K` to `DL`.
* `TauCeti.ModuleWithInvolution.dualityMap`: the duality map `K ⟶ DL⟦-n⟧` of a cycle.
* `TauCeti.ModuleWithInvolution.pairingHomologyEquiv`: homology classes of pairings are homotopy
  classes of maps `K ⟶ DL⟦-n⟧`.

## Main results

* `TauCeti.ModuleWithInvolution.pairingHomologyEquiv_homologyπ`: the class of a cycle corresponds to
  the homotopy class of its duality map.
* `TauCeti.ModuleWithInvolution.pairingHomologyEquiv_homologyMap_pairingComplexMap`: pulling back a
  pairing along `φ` and `ψ` composes its duality map with `φ` and with the dual of `ψ`.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape CochainComplex
  CochainComplex.HomComplex

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} {K L K' L' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- The values of a cochain `K ⟶ DL` do not depend on how its degrees are written. -/
-- The terms of the regraded `DL` are by definition the coefficient duals of the terms of `L`; the
-- `show`s make their elements functions.
private lemma cochain_v_apply_XIsoOfEq {n : ℤ}
    (z : Cochain (K.restriction embeddingUpIntDownInt)
      ((J.formDualComplex L).restriction embeddingUpIntDownInt) n) {p p' q q' : ℤ}
    (hp : p = p') (hq : q = q') (h : p' + n = q') (x : K.X (-p)) (y : L.X (-(-q))) :
    (show J.FormDual (L.X (-(-q'))) from
      (z.v p' q' h).hom ((K.XIsoOfEq (congrArg Neg.neg hp)).hom.hom x))
        ((L.XIsoOfEq (congrArg (- -·) hq)).hom.hom y) =
      (show J.FormDual (L.X (-(-q))) from (z.v p q (by omega)).hom x) y := by
  subst hp hq
  simp

variable (J K L) in
/-- A pairing of degree `n` of `K` with `L`, regarded as a **cochain** of degree `-n` from `K` to
`DL`, after regrading both to cochain complexes: its component from degree `p` to degree `q = p - n`
is the map `K_(-p) → D(L_q) = (DL)_(-q)` given by the pairing. -/
def pairingCochain (n : ℤ) : (J.pairingComplex K L).X n ≃+
    Cochain (K.restriction embeddingUpIntDownInt)
      ((J.formDualComplex L).restriction embeddingUpIntDownInt) (-n) where
  toFun f := Cochain.mk fun p q hpq ↦ ModuleCat.ofHom (f (-p) (-(-q)) ⟨by omega⟩)
  invFun z a b h := J.formDualMap (L.XIsoOfEq (neg_neg b).symm).hom.hom ∘ₗ
    (z.v (-a) b (by have := h.down; omega)).hom ∘ₗ (K.XIsoOfEq (neg_neg a).symm).hom.hom
  left_inv f := pairingComplex_X_ext fun p q h x y ↦
    (formDualMap_apply ..).trans (pairingComplex_X_apply_XIsoOfEq f _ _ _ x y)
  right_inv z := by
    ext p q hpq x
    exact FormDual.ext (J := J) fun y ↦ (formDualMap_apply ..).trans
      (cochain_v_apply_XIsoOfEq z (neg_neg p).symm (neg_neg q).symm _ x y)
  map_add' f g := by
    ext p q hpq x
    simp

/-- The components of the cochain of a pairing are the maps `K_(-p) → D(L_q)` of the pairing. -/
@[simp]
theorem pairingCochain_v {n : ℤ} (f : (J.pairingComplex K L).X n) (p q : ℤ)
    (hpq : p + -n = q) :
    (J.pairingCochain K L n f).v p q hpq = ModuleCat.ofHom (f (-p) (-(-q)) ⟨by omega⟩) :=
  (rfl)

/-- The components of the pairing of a cochain are the components of the cochain, transported along
`a = -(-a)` and `b = -(-b)`. -/
@[simp]
theorem pairingCochain_symm_apply {n : ℤ}
    (z : Cochain (K.restriction embeddingUpIntDownInt)
      ((J.formDualComplex L).restriction embeddingUpIntDownInt) (-n)) (a b : ℤ)
    (h : PLift (a + b + n = 0)) :
    (J.pairingCochain K L n).symm z a b h =
      J.formDualMap (L.XIsoOfEq (neg_neg b).symm).hom.hom ∘ₗ
        (z.v (-a) b (by have := h.down; omega)).hom ∘ₗ (K.XIsoOfEq (neg_neg a).symm).hom.hom :=
  (rfl)

/-- The differential of the complex of pairings is the differential of the Hom complex. -/
theorem δ_pairingCochain {n m : ℤ} (hnm : m + 1 = n) (f : (J.pairingComplex K L).X n) :
    δ (-n) (-m) (J.pairingCochain K L n f) =
      J.pairingCochain K L m (((J.pairingComplex K L).d n m).hom f) := by
  ext p q hpq : 1
  rw [δ_v (-n) (-m) (by omega) _ p q hpq (q - 1) (p + 1) rfl rfl,
    pairingCochain_v, pairingCochain_v, pairingCochain_v,
    pairingComplex_d_eq f (p' := -(p + 1)) (q' := -(-(q - 1))) _ (by omega) (by omega),
    show (-(-q)).negOnePow = (-(q - 1) + 1).negOnePow from
      (Int.negOnePow_eq_iff _ _).2 ⟨q - 1, by ring⟩,
    show -p + -(-q) = -m by omega]
  refine ModuleCat.hom_ext ?_
  simp [Units.smul_def]

variable (J K L) in
/-- **The complex of pairings `Hom_R(K, DL)` is the Hom complex** from `K` to `DL` of Mathlib,
regraded homologically. -/
def pairingComplexIso : J.pairingComplex K L ≅
    (HomComplex (K.restriction embeddingUpIntDownInt)
      ((J.formDualComplex L).restriction embeddingUpIntDownInt)).restriction
        embeddingDownIntUpInt :=
  Hom.isoOfComponents (fun n ↦ (J.pairingCochain K L n).toAddCommGrpIso) fun n m hnm ↦ by
    ext f
    -- The differential of the regraded Hom complex is `δ (-n) (-m)` by definition.
    exact δ_pairingCochain hnm f

/-- The components of the isomorphism `pairingComplexIso` send a pairing to its cochain. -/
@[simp]
theorem pairingComplexIso_hom_f (n : ℤ) : (J.pairingComplexIso K L).hom.f n =
    AddCommGrpCat.ofHom (J.pairingCochain K L n).toAddMonoidHom :=
  (rfl)

/-- The components of the inverse of `pairingComplexIso` send a cochain to its pairing. -/
@[simp]
theorem pairingComplexIso_inv_f (n : ℤ) : (J.pairingComplexIso K L).inv.f n =
    AddCommGrpCat.ofHom (J.pairingCochain K L n).symm.toAddMonoidHom :=
  (rfl)

/-- The cocycle of degree `-n` from `K` to `DL` given by a cycle of degree `n` of pairings. -/
private def pairingCocycle (n : ℤ) : (J.pairingComplex K L).cycles n →+
    Cocycle (K.restriction embeddingUpIntDownInt)
      ((J.formDualComplex L).restriction embeddingUpIntDownInt) (-n) where
  toFun z := Cocycle.mk (J.pairingCochain K L n (((J.pairingComplex K L).iCycles n).hom z))
    (-(n - 1)) (by omega) (by rw [δ_pairingCochain (by omega), addCommGrpCat_d_iCycles_apply,
      map_zero])
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- The cochain underlying `pairingCocycle` is the cochain of the pairing. -/
private lemma coe_pairingCocycle {n : ℤ} (z : (J.pairingComplex K L).cycles n) :
    (pairingCocycle n z : Cochain _ _ _) =
      J.pairingCochain K L n (((J.pairingComplex K L).iCycles n).hom z) :=
  rfl

variable (J K L) in
/-- The **duality map** `K ⟶ DL⟦-n⟧` of a cycle of degree `n` in the complex of pairings of `K` with
`L`, sending `x` of degree `p` to the functional `y ↦ f (x, y)` on `L_(-p-n)`. Both complexes are
regraded to cochain complexes. -/
def dualityMap (n : ℤ) : (J.pairingComplex K L).cycles n →+
    (K.restriction embeddingUpIntDownInt ⟶
      ((J.formDualComplex L).restriction embeddingUpIntDownInt)⟦-n⟧) :=
  Cocycle.equivHomShift.symm.toAddMonoidHom.comp (pairingCocycle n)

/-- The components of the duality map of a cycle are the maps `K_(-p) → D(L_(p-n))` of the
pairing. -/
@[simp]
theorem dualityMap_f {n : ℤ} (z : (J.pairingComplex K L).cycles n) (p : ℤ) :
    (J.dualityMap K L n z).f p =
      ModuleCat.ofHom (((J.pairingComplex K L).iCycles n).hom z (-p) (-(-(p + -n)))
        ⟨by omega⟩) := by
  simp [dualityMap, Cocycle.equivHomShift_symm_apply,
    Cochain.rightShift_v _ _ _ _ _ _ _ (p + -n) rfl, coe_pairingCocycle, shiftFunctorObjXIso]

variable (J K L) in
/-- **Homology classes of pairings are homotopy classes of maps**: `H_n(Hom_R(K, DL))` is the group
of morphisms `K ⟶ DL⟦-n⟧` in the homotopy category. The class of a cycle corresponds to the class of
its duality map (`pairingHomologyEquiv_homologyπ`). -/
def pairingHomologyEquiv (n : ℤ) : (J.pairingComplex K L).homology n ≃+
    ((HomotopyCategory.quotient _ _).obj (K.restriction embeddingUpIntDownInt) ⟶
      (HomotopyCategory.quotient _ _).obj
        (((J.formDualComplex L).restriction embeddingUpIntDownInt)⟦-n⟧)) :=
  ((homologyMapIso (J.pairingComplexIso K L) n ≪≫
    restrictionDownIntUpIntHomologyIso _ n (-n) (by omega)).addCommGroupIsoToAddEquiv.trans
      (homologyAddEquiv _ _ _)).trans CohomologyClass.homAddEquiv

/-- The homology class of a cycle corresponds to the homotopy class of its duality map. -/
@[simp]
theorem pairingHomologyEquiv_homologyπ {n : ℤ} (z : (J.pairingComplex K L).cycles n) :
    J.pairingHomologyEquiv K L n (((J.pairingComplex K L).homologyπ n).hom z) =
      (HomotopyCategory.quotient _ _).map (J.dualityMap K L n z) := by
  let E := (J.pairingComplexIso K L).hom
  let H := HomComplex (K.restriction embeddingUpIntDownInt)
    ((J.formDualComplex L).restriction embeddingUpIntDownInt)
  let w := (H.restrictionDownIntUpIntCyclesIso n (-n) (by omega)).hom.hom ((cyclesMap E n).hom z)
  have hw : (H.iCycles (-n)).hom w = (pairingCocycle n z : Cochain _ _ _) := by
    simp only [w, H, E, ← AddCommGrpCat.comp_apply, Category.assoc, cyclesMap_i_assoc,
      restrictionDownIntUpIntCyclesIso_hom_iCycles, pairingComplexIso_hom_f, coe_pairingCocycle]
    rfl -- the regrading isomorphism of the terms is the identity by definition
  have hc : (H.restrictionDownIntUpIntHomologyIso n (-n) (by omega)).hom.hom
      ((homologyMap E n).hom (((J.pairingComplex K L).homologyπ n).hom z)) =
        (H.homologyπ (-n)).hom w := by
    rw [addCommGrpCat_homologyMap_homologyπ_apply, ← AddCommGrpCat.comp_apply,
      homologyπ_restrictionDownIntUpIntHomologyIso_hom, AddCommGrpCat.comp_apply]
  simp only [pairingHomologyEquiv, AddEquiv.trans_apply, Iso.addCommGroupIsoToAddEquiv_apply,
    Iso.trans_hom, homologyMapIso_hom, AddCommGrpCat.comp_apply]
  rw [hc, homologyAddEquiv_homologyπ w _ hw, CohomologyClass.homAddEquiv_apply,
    CohomologyClass.toHom_mk, dualityMap, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]

/-- **Naturality of the duality map.** The duality map of the pullback of a pairing along
`φ : K' ⟶ K` and `ψ : L' ⟶ L` is the composite of `φ`, the duality map and the dual of `ψ`. -/
@[simp]
theorem dualityMap_cyclesMap (φ : K' ⟶ K) (ψ : L' ⟶ L) {n : ℤ}
    (z : (J.pairingComplex K L).cycles n) :
    J.dualityMap K' L' n ((cyclesMap (J.pairingComplexMap φ ψ) n).hom z) =
      restrictionMap φ embeddingUpIntDownInt ≫ J.dualityMap K L n z ≫
        (restrictionMap (J.formDualComplexMap ψ) embeddingUpIntDownInt)⟦-n⟧' := by
  ext p : 1
  rw [comp_f, comp_f, dualityMap_f, dualityMap_f, addCommGrpCat_iCycles_cyclesMap_apply]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ FormDual.ext (J := J) fun y ↦ ?_)
  simp only [restrictionMap_f, CochainComplex.shiftFunctor_map_f', ModuleCat.hom_comp,
    ModuleCat.hom_ofHom, LinearMap.comp_apply]
  rw [formDualComplexMap_f_apply, pairingComplexMap_f_apply]
  rfl -- `embeddingUpIntDownInt.f p` is `-p` by definition

/-- **Naturality of the identification of classes of pairings with homotopy classes of maps.** -/
@[simp]
theorem pairingHomologyEquiv_homologyMap_pairingComplexMap (φ : K' ⟶ K) (ψ : L' ⟶ L) {n : ℤ}
    (c : (J.pairingComplex K L).homology n) :
    J.pairingHomologyEquiv K' L' n ((homologyMap (J.pairingComplexMap φ ψ) n).hom c) =
      (HomotopyCategory.quotient _ _).map (restrictionMap φ embeddingUpIntDownInt) ≫
        J.pairingHomologyEquiv K L n c ≫ (HomotopyCategory.quotient _ _).map
          ((restrictionMap (J.formDualComplexMap ψ) embeddingUpIntDownInt)⟦-n⟧') := by
  obtain ⟨z, rfl⟩ := addCommGrpCat_homologyπ_surjective _ n c
  rw [addCommGrpCat_homologyMap_homologyπ_apply, pairingHomologyEquiv_homologyπ,
    pairingHomologyEquiv_homologyπ, dualityMap_cyclesMap, Functor.map_comp, Functor.map_comp]

end TauCeti.ModuleWithInvolution
