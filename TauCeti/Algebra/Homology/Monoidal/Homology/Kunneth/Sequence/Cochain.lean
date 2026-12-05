/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Regrade
public import TauCeti.CategoryTheory.GradedObject.Monoidal
import TauCeti.Algebra.Homology.Bifunctor.Basic
import TauCeti.CategoryTheory.Monoidal.Epi

/-!
# The Künneth short exact sequence of cochain complexes

Let `K` and `L` be cochain complexes of modules over a commutative ring `R`, indexed by `ℤ`, with
differentials `d : Cⁿ ⟶ Cⁿ⁺¹`, and suppose that the cycles `Z^q(L)` and the quotients
`L^q / Z^q(L)` are projective, for instance a complex `L` of projective modules over a principal
ideal domain. Then the **Künneth sequence**

`0 ⟶ ⨁_{p + q = n} Hᵖ(K) ⊗ H^q(L) ⟶ Hⁿ(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(K), H^q(L)) ⟶ 0`

is exact (`CochainComplex.homologyKunnethShortComplex_shortExact`). Here `K ⊗ L` carries the
differential `d (x ⊗ y) = d x ⊗ y + (-1)ᵖ x ⊗ d y` on `Kᵖ ⊗ L^q`, the first map is the Künneth map
`HomologicalComplex.homologyKunneth` assembled from the cross products, and `Tor₁` is Mathlib's
`CategoryTheory.Tor`. The `Tor` term sits in degree `n + 1` because the differential raises the
degree: in the homological grading `H_k = H⁻ᵏ` it is the usual term
`⨁_{a + b = k - 1} Tor₁(H_a(K), H_b(L))` of the Künneth sequence of `H_k(K ⊗ L)`.

This is the counterpart for cochain complexes of the Künneth sequence of chain complexes
(`HomologicalComplex.homologyKunnethShortComplex_shortExact`), from which it is deduced. A cochain
complex `K` is read as the chain complex `K⁻` with `K⁻ᵢ = K⁻ⁱ`, its restriction along
`ComplexShape.embeddingDownIntUpInt`, whose homology in degree `i` is that of `K` in degree `-i`
(`CochainComplex.restrictionDownIntUpIntHomologyIso`). Regrading `K⁻` by `0` gives back `K`
(`CochainComplex.regradeRestrictionDownIntUpIntIso`), and the regrading by `0` commutes with tensor
products without signs (`ChainComplex.regradeTensorIso`), so `Hⁿ(K ⊗ L)` is `H₋ₙ(K⁻ ⊗ L⁻)`
(`CochainComplex.restrictionTensorHomologyIso`). Under these identifications the cross products of
`K⁻` and `L⁻` are those of `K` and `L`
(`CochainComplex.homologyCross_comp_restrictionTensorHomologyIso_hom`), and the coproducts over
`p + q = -n` of the summands for `K⁻` and `L⁻` are the coproducts over `a + b = n` of those for `K`
and `L` (`CochainComplex.restrictionHomologyBifunctorIso`, through
`CategoryTheory.GradedObject.mapBifunctorMapObjNegIso`). So the Künneth short complex of `K⁻` and
`L⁻` in degree `-n` is isomorphic to that of `K` and `L` in degree `n`
(`CochainComplex.restrictionHomologyKunnethShortComplexIso`).

## Main definitions and results

* `CochainComplex.homologyTor`: the module `⨁_{p + q = n} Tor₁(Hᵖ(K), H^q(L))`.
* `CochainComplex.homologyToTor`: the map `Hⁿ(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(K), H^q(L))`,
  characterized by `CochainComplex.restrictionTensorHomologyIso_hom_comp_homologyToTor`.
* `CochainComplex.homologyKunnethShortComplex` and
  `CochainComplex.homologyKunnethShortComplex_shortExact`: **the Künneth short exact sequence** of
  cochain complexes.
* `CochainComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat`: the Künneth map is an isomorphism
  when `K` has zero differentials and flat terms, over any commutative ring.
* `CochainComplex.homologyKunnethShortComplexSplitting`: its splitting when the cycles of `K` split
  off as well.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.3, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex ComplexShape

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R] (K L : CochainComplex (ModuleCat.{u} R) ℤ)

/-! ### The tensor product of the restrictions along `n ↦ -n` -/

/-- The homology of the tensor product of the chain complexes `K⁻` and `L⁻`, with `K⁻ᵢ = K⁻ⁱ` and
`L⁻ᵢ = L⁻ⁱ`, in degree `j` is the homology of the tensor product of the cochain complexes `K` and
`L` in degree `n = -j`. It is induced by `ChainComplex.regradeTensorIso` and
`CochainComplex.regradeRestrictionDownIntUpIntIso`, which carry no signs. -/
def restrictionTensorHomologyIso (j n : ℤ) (h : j + n = 0) :
    (HomologicalComplex.tensorObj (K.restriction embeddingDownIntUpInt)
        (L.restriction embeddingDownIntUpInt)).homology j ≅
      (HomologicalComplex.tensorObj K L).homology n :=
  ((HomologicalComplex.tensorObj (K.restriction embeddingDownIntUpInt)
      (L.restriction embeddingDownIntUpInt)).restrictionHomologyIso
    (embeddingUpIntDownIntSub (0 + 0)) (n - 1) n (n + 1) (by simp) (by simp)
    (i' := j + 1) (j' := j) (k' := j - 1) (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp) (by simp)).symm ≪≫
    -- The tensor product of the two identifications is written with `HomologicalComplex.tensorHom`
    -- rather than the monoidal `tensorIso`, so that its target is the complex
    -- `HomologicalComplex.tensorObj K L` of `homologyKunneth`, not the monoidal `K ⊗ L`.
    homologyMapIso ((ChainComplex.regradeTensorIso 0 0 _ _).symm ≪≫
      { hom := HomologicalComplex.tensorHom K.regradeRestrictionDownIntUpIntIso.hom
          L.regradeRestrictionDownIntUpIntIso.hom
        inv := HomologicalComplex.tensorHom K.regradeRestrictionDownIntUpIntIso.inv
          L.regradeRestrictionDownIntUpIntIso.inv
        hom_inv_id := by simp [← mapBifunctorMap_comp]
        inv_hom_id := by simp [← mapBifunctorMap_comp] }) n

/-- On the summand `K⁻_p ⊗ L⁻_q`, the map of complexes inducing `restrictionTensorHomologyIso` is
the inclusion of the summand `K^(-p) ⊗ L^(-q)` of `K ⊗ L`. -/
private lemma ιTensorObj_comp_restrictionTensorHom_f (p q j n : ℤ) (hpq : p + q = j)
    (h : j + n = 0) :
    ιTensorObj (K.restriction embeddingDownIntUpInt) (L.restriction embeddingDownIntUpInt)
        p q j hpq ≫
        ((HomologicalComplex.tensorObj (K.restriction embeddingDownIntUpInt)
          (L.restriction embeddingDownIntUpInt)).restrictionXIso
            (embeddingUpIntDownIntSub (0 + 0)) (by simp; omega)).inv ≫
        ((ChainComplex.regradeTensorIso 0 0 _ _).inv ≫
          HomologicalComplex.tensorHom K.regradeRestrictionDownIntUpIntIso.hom
            L.regradeRestrictionDownIntUpIntIso.hom).f n =
      ((K.restrictionXIso embeddingDownIntUpInt
          (show embeddingDownIntUpInt.f p = -p by simp)).hom ⊗ₘ
        (L.restrictionXIso embeddingDownIntUpInt
          (show embeddingDownIntUpInt.f q = -q by simp)).hom) ≫
        ιTensorObj K L (-p) (-q) n (by omega) := by
  rw [comp_f, ChainComplex.ιTensorObj_restrictionXIso_inv_comp_regradeTensorIso_inv_f_assoc _ _ _ _
    hpq, ChainComplex.regradeTensorInvSummand_def]
  -- up to identifications of indices, both sides are the inclusion of the summand
  simp only [zero_mul, Int.negOnePow_zero, one_smul, Category.assoc, ι_tensorHom,
    tensorHom_comp_tensorHom_assoc,
    restrictionXIso_inv_comp_regradeRestrictionDownIntUpIntIso_hom_f]
  rw [← tensorHom_comp_tensorHom_assoc, XIsoOfEq_hom_tensorHom_XIsoOfEq_hom_ιTensorObj]

/-- On cycles, the map inducing `restrictionTensorHomologyIso` sends the product of cycles of `K⁻`
and `L⁻` to that of `K` and `L`, through `Z_p(K⁻) ≅ Z^(-p)(K)` and `Z_q(L⁻) ≅ Z^(-q)(L)`. -/
@[reassoc]
private lemma cyclesCross_comp_restrictionTensorCyclesMap (p q j n : ℤ) (hpq : p + q = j)
    (h : j + n = 0) :
    cyclesCross (K.restriction embeddingDownIntUpInt) (L.restriction embeddingDownIntUpInt)
        p q j hpq ≫
        ((HomologicalComplex.tensorObj (K.restriction embeddingDownIntUpInt)
          (L.restriction embeddingDownIntUpInt)).restrictionCyclesIso
            (embeddingUpIntDownIntSub (0 + 0)) n (n + 1) (by simp)
            (j' := j) (k' := j - 1) (by simp; omega) (by simp; omega) (by simp)).inv ≫
        cyclesMap ((ChainComplex.regradeTensorIso 0 0 _ _).inv ≫
          HomologicalComplex.tensorHom K.regradeRestrictionDownIntUpIntIso.hom
            L.regradeRestrictionDownIntUpIntIso.hom) n =
      ((K.restrictionDownIntUpIntCyclesIso p (-p) (add_neg_cancel p)).hom ⊗ₘ
        (L.restrictionDownIntUpIntCyclesIso q (-q) (add_neg_cancel q)).hom) ≫
        cyclesCross K L (-p) (-q) n (by omega) := by
  rw [← cancel_mono ((HomologicalComplex.tensorObj K L).iCycles n)]
  simp only [Category.assoc, cyclesMap_i, restrictionCyclesIso_inv_iCycles_assoc,
    cyclesCross_iCycles_assoc, cyclesCross_iCycles,
    ιTensorObj_comp_restrictionTensorHom_f K L p q j n hpq h, tensorHom_comp_tensorHom_assoc,
    restrictionDownIntUpIntCyclesIso_hom_iCycles]

/-- **The cross products of `K⁻` and `L⁻` are those of `K` and `L`.** Under the identifications
`Hₚ(K⁻) ≅ H^(-p)(K)`, `H_q(L⁻) ≅ H^(-q)(L)` and `Hⱼ(K⁻ ⊗ L⁻) ≅ H^(-j)(K ⊗ L)`, the cross product
`Hₚ(K⁻) ⊗ H_q(L⁻) ⟶ Hⱼ(K⁻ ⊗ L⁻)` is the cross product `H^(-p)(K) ⊗ H^(-q)(L) ⟶ H^(-j)(K ⊗ L)`. -/
theorem homologyCross_comp_restrictionTensorHomologyIso_hom (p q j n : ℤ) (hpq : p + q = j)
    (h : j + n = 0) :
    homologyCross (K.restriction embeddingDownIntUpInt) (L.restriction embeddingDownIntUpInt)
        p q j hpq ≫ (restrictionTensorHomologyIso K L j n h).hom =
      ((K.restrictionDownIntUpIntHomologyIso p (-p) (add_neg_cancel p)).hom ⊗ₘ
        (L.restrictionDownIntUpIntHomologyIso q (-q) (add_neg_cancel q)).hom) ≫
        homologyCross K L (-p) (-q) n (by omega) := by
  -- tensoring is a left adjoint in `ModuleCat`, so it preserves epimorphisms
  have := Functor.preservesEpimorphisms_of_isLeftAdjoint
    (tensorRight ((L.restriction embeddingDownIntUpInt).cycles q))
  have := Functor.preservesEpimorphisms_of_isLeftAdjoint
    (tensorLeft ((K.restriction embeddingDownIntUpInt).homology p))
  -- on classes of cycles, the identifications of homology are those of cycles
  have hπ : ((K.restriction embeddingDownIntUpInt).homologyπ p ⊗ₘ
      (L.restriction embeddingDownIntUpInt).homologyπ q) ≫
      ((K.restrictionDownIntUpIntHomologyIso p (-p) (add_neg_cancel p)).hom ⊗ₘ
        (L.restrictionDownIntUpIntHomologyIso q (-q) (add_neg_cancel q)).hom) =
      ((K.restrictionDownIntUpIntCyclesIso p (-p) (add_neg_cancel p)).hom ⊗ₘ
        (L.restrictionDownIntUpIntCyclesIso q (-q) (add_neg_cancel q)).hom) ≫
        (K.homologyπ (-p) ⊗ₘ L.homologyπ (-q)) := by
    simp
  -- both sides are determined by the classes of pairs of cycles
  rw [← cancel_epi ((K.restriction embeddingDownIntUpInt).homologyπ p ⊗ₘ
    (L.restriction embeddingDownIntUpInt).homologyπ q), reassoc_of% hπ]
  simp only [homologyπ_tensorHom_homologyCross_assoc, homologyπ_tensorHom_homologyCross,
    restrictionTensorHomologyIso, Iso.trans_hom, Iso.symm_hom, homologyMapIso_hom,
    homologyπ_restrictionHomologyIso_inv_assoc, homologyπ_naturality,
    cyclesCross_comp_restrictionTensorCyclesMap_assoc K L p q j n hpq h]

/-- The graded object of the homology of the chain complex `K⁻`, with `K⁻ᵢ = K⁻ⁱ`, is that of the
cochain complex `K` reindexed by `p ↦ -p`. -/
private def restrictionHomologyGradedIso :
    (fun p ↦ (K.restriction embeddingDownIntUpInt).homology p) ≅ fun p ↦ K.homology (-p) :=
  GradedObject.isoMk _ _ fun p ↦ K.restrictionDownIntUpIntHomologyIso p (-p) (add_neg_cancel p)

/-- For a bifunctor `F`, the coproduct of the `F(Hₚ(K⁻), H_q(L⁻))` with `p + q = j` is the coproduct
of the `F(Hᵃ(K), Hᵇ(L))` with `a + b = n`, for `j + n = 0`, through `Hₚ(K⁻) ≅ H^(-p)(K)` and
`H_q(L⁻) ≅ H^(-q)(L)`. For the tensor product and for `Tor₁` these are the outer terms of the
Künneth sequences. -/
def restrictionHomologyBifunctorIso {C : Type*} [Category* C]
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤ C) [HasCoproducts.{0} C] (j n : ℤ) (h : j + n = 0) :
    GradedObject.mapBifunctorMapObj F (fun x ↦ x.1 + x.2)
        (fun p ↦ (K.restriction embeddingDownIntUpInt).homology p)
        (fun q ↦ (L.restriction embeddingDownIntUpInt).homology q) j ≅
      GradedObject.mapBifunctorMapObj F (fun x ↦ x.1 + x.2) (fun p ↦ K.homology p)
        (fun q ↦ L.homology q) n :=
  Pi.isoApp (GradedObject.mapBifunctorMapMapIso F (fun x ↦ x.1 + x.2)
      (restrictionHomologyGradedIso K) (restrictionHomologyGradedIso L)) j ≪≫
    GradedObject.mapBifunctorMapObjNegIso F (fun p ↦ K.homology p) (fun q ↦ L.homology q) h

/-- `restrictionHomologyBifunctorIso` sends the summand of `p` and `q` to the summand of `-p` and
`-q`, through the identifications `Hₚ(K⁻) ≅ H^(-p)(K)` and `H_q(L⁻) ≅ H^(-q)(L)`. -/
@[reassoc (attr := simp)]
lemma ι_restrictionHomologyBifunctorIso_hom {C : Type*} [Category* C]
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤ C) [HasCoproducts.{0} C] (j n : ℤ) (h : j + n = 0)
    (p q : ℤ) (hpq : p + q = j) :
    GradedObject.ιMapBifunctorMapObj F (fun x ↦ x.1 + x.2)
        (fun p ↦ (K.restriction embeddingDownIntUpInt).homology p)
        (fun q ↦ (L.restriction embeddingDownIntUpInt).homology q) p q j hpq ≫
        (restrictionHomologyBifunctorIso K L F j n h).hom =
      (F.map (K.restrictionDownIntUpIntHomologyIso p (-p) (add_neg_cancel p)).hom).app _ ≫
        (F.obj _).map (L.restrictionDownIntUpIntHomologyIso q (-q) (add_neg_cancel q)).hom ≫
        GradedObject.ιMapBifunctorMapObj F (fun x ↦ x.1 + x.2) (fun p ↦ K.homology p)
          (fun q ↦ L.homology q) (-p) (-q) n (by omega) := by
  simp [restrictionHomologyBifunctorIso, Pi.isoApp, GradedObject.ι_mapBifunctorMapMap_assoc,
    restrictionHomologyGradedIso,
    GradedObject.ι_mapBifunctorMapObjNegIso_hom F (fun p ↦ K.homology p) (fun q ↦ L.homology q) h]

/-- **The Künneth map of `K⁻` and `L⁻` in degree `j` is that of `K` and `L` in degree `n = -j`**,
through `restrictionHomologyBifunctorIso` and `restrictionTensorHomologyIso`. -/
theorem homologyKunneth_comp_restrictionTensorHomologyIso_hom (j n : ℤ) (h : j + n = 0) :
    homologyKunneth (K.restriction embeddingDownIntUpInt) (L.restriction embeddingDownIntUpInt) j ≫
        (restrictionTensorHomologyIso K L j n h).hom =
      (restrictionHomologyBifunctorIso K L (curriedTensor _) j n h).hom ≫
        homologyKunneth K L n := by
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
  rw [ι_homologyKunneth_assoc,
    homologyCross_comp_restrictionTensorHomologyIso_hom _ _ p q j n hpq h]
  refine Eq.trans ?_ (ι_restrictionHomologyBifunctorIso_hom_assoc K L (curriedTensor _) j n h
    p q hpq _).symm
  rw [← ι_homologyKunneth K L n (-p) (-q), curriedTensor_map_app, curriedTensor_obj_map,
    tensorHom_def_assoc, GradedObject.Monoidal.ιTensorObj]

/-- The Künneth map of `K` and `L` in degree `n` is that of `K⁻` and `L⁻` in degree `j = -n`. -/
@[reassoc]
theorem homologyKunneth_comp_restrictionTensorHomologyIso_inv (j n : ℤ) (h : j + n = 0) :
    homologyKunneth K L n ≫ (restrictionTensorHomologyIso K L j n h).inv =
      (restrictionHomologyBifunctorIso K L (curriedTensor _) j n h).inv ≫
        homologyKunneth (K.restriction embeddingDownIntUpInt)
          (L.restriction embeddingDownIntUpInt) j := by
  rw [Iso.comp_inv_eq, Category.assoc, homologyKunneth_comp_restrictionTensorHomologyIso_hom,
    Iso.inv_hom_id_assoc]

/-! ### The Künneth sequence -/

/-- The module `⨁_{p + q = n} Tor₁(Hᵖ(K), H^q(L))`, the third term of the Künneth short exact
sequence of cochain complexes (`CochainComplex.homologyKunnethShortComplex_shortExact`). -/
abbrev homologyTor (n : ℤ) : ModuleCat.{u} R :=
  GradedObject.mapBifunctorMapObj (Tor (ModuleCat.{u} R) 1) (fun x ↦ x.1 + x.2)
    (fun p ↦ K.homology p) (fun q ↦ L.homology q) n

section Projective

variable [∀ q, Projective (cokernel (L.iCycles q))] [∀ q, Projective (L.cycles q)]

/-- The second map `Hⁿ(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(K), H^q(L))` of the Künneth short exact
sequence of cochain complexes (`CochainComplex.homologyKunnethShortComplex_shortExact`). It is the
map `HomologicalComplex.homologyToTor` of the chain complexes `K⁻` and `L⁻`, with `K⁻ᵢ = K⁻ⁱ` and
`L⁻ᵢ = L⁻ⁱ`, read through `Hⁿ(K ⊗ L) ≅ H₋ₙ(K⁻ ⊗ L⁻)` and `Hₚ(K⁻) ≅ H^(-p)(K)`, `H_q(L⁻) ≅ H^(-q)(L)`
(`CochainComplex.restrictionTensorHomologyIso_hom_comp_homologyToTor`). -/
def homologyToTor (n : ℤ) :
    (HomologicalComplex.tensorObj K L).homology n ⟶ homologyTor K L (n + 1) :=
  (restrictionTensorHomologyIso K L (-(n + 1) + 1) n (by omega)).inv ≫
    HomologicalComplex.homologyToTor (K.restriction embeddingDownIntUpInt)
      (L.restriction embeddingDownIntUpInt) (-(n + 1)) ≫
    (restrictionHomologyBifunctorIso K L (Tor _ 1) (-(n + 1)) (n + 1) (by omega)).hom

/-- **The characterization of `CochainComplex.homologyToTor`**: under the identifications of
`H₋ₙ(K⁻ ⊗ L⁻)` with `Hⁿ(K ⊗ L)` and of the `Tor₁` terms, it is the map
`HomologicalComplex.homologyToTor` of the chain complexes `K⁻` and `L⁻`. -/
@[reassoc (attr := simp)]
lemma restrictionTensorHomologyIso_hom_comp_homologyToTor (n : ℤ) :
    (restrictionTensorHomologyIso K L (-(n + 1) + 1) n (by omega)).hom ≫ homologyToTor K L n =
      HomologicalComplex.homologyToTor (K.restriction embeddingDownIntUpInt)
          (L.restriction embeddingDownIntUpInt) (-(n + 1)) ≫
        (restrictionHomologyBifunctorIso K L (Tor _ 1) (-(n + 1)) (n + 1) (by omega)).hom := by
  rw [homologyToTor, Iso.hom_inv_id_assoc]

/-- The Künneth map followed by the map to `⨁ Tor₁(Hᵖ(K), H^q(L))` vanishes. -/
@[reassoc (attr := simp)]
lemma homologyKunneth_comp_homologyToTor (n : ℤ) :
    homologyKunneth K L n ≫ homologyToTor K L n = 0 := by
  rw [homologyToTor, homologyKunneth_comp_restrictionTensorHomologyIso_inv_assoc,
    HomologicalComplex.homologyKunneth_comp_homologyToTor_assoc, zero_comp, comp_zero]

/-- The Künneth short complex of cochain complexes
`⨁_{p + q = n} Hᵖ(K) ⊗ H^q(L) ⟶ Hⁿ(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(K), H^q(L))`, formed by
the Künneth map and `CochainComplex.homologyToTor`. -/
abbrev homologyKunnethShortComplex (n : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk _ _ (homologyKunneth_comp_homologyToTor K L n)

/-- The Künneth short complex of the chain complexes `K⁻` and `L⁻`, with `K⁻ᵢ = K⁻ⁱ` and
`L⁻ᵢ = L⁻ⁱ`, with its `Tor₁` term in degree `-(n + 1)`, is isomorphic to the Künneth short complex
of the cochain complexes `K` and `L` in degree `n`. -/
def restrictionHomologyKunnethShortComplexIso (n : ℤ) :
    HomologicalComplex.homologyKunnethShortComplex (K.restriction embeddingDownIntUpInt)
        (L.restriction embeddingDownIntUpInt) (-(n + 1)) ≅
      homologyKunnethShortComplex K L n :=
  ShortComplex.isoMk (restrictionHomologyBifunctorIso K L (curriedTensor _) _ n (by omega))
    (restrictionTensorHomologyIso K L _ n (by omega))
    (restrictionHomologyBifunctorIso K L (Tor _ 1) _ (n + 1) (by omega))
    (homologyKunneth_comp_restrictionTensorHomologyIso_hom K L _ n _).symm
    (restrictionTensorHomologyIso_hom_comp_homologyToTor K L n)

/-- **The Künneth short exact sequence of cochain complexes.** Let `K` and `L` be cochain complexes
of modules over a commutative ring, indexed by `ℤ`, such that the cycles `Z^q(L)` and the quotients
`L^q / Z^q(L)` are projective, for instance a complex `L` of projective modules over a principal
ideal domain. Then

`0 ⟶ ⨁_{p + q = n} Hᵖ(K) ⊗ H^q(L) ⟶ Hⁿ(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(K), H^q(L)) ⟶ 0`

is exact, the first map being the Künneth map and the second `CochainComplex.homologyToTor`. -/
theorem homologyKunnethShortComplex_shortExact (n : ℤ) :
    (homologyKunnethShortComplex K L n).ShortExact :=
  ShortComplex.shortExact_of_iso (restrictionHomologyKunnethShortComplexIso K L n)
    (HomologicalComplex.homologyKunnethShortComplex_shortExact _ _ _)

section Splitting

variable [∀ p, IsSplitMono (K.iCycles p)]

/-- **The Künneth short exact sequence of cochain complexes splits** when, in addition, the cycles
of `K` split off its terms; for instance for complexes `K` and `L` of projective modules over a
principal ideal domain. The splitting is transported from that of the chain complexes `K⁻` and `L⁻`
(`HomologicalComplex.homologyKunnethShortComplexSplitting`), which is built from chosen splittings
of the cycles and need not be natural in `K` and `L`. -/
def homologyKunnethShortComplexSplitting (n : ℤ) :
    (homologyKunnethShortComplex K L n).Splitting :=
  (HomologicalComplex.homologyKunnethShortComplexSplitting _ _ _).ofIso
    (restrictionHomologyKunnethShortComplexIso K L n)

end Splitting

end Projective

/-! ### A factor with zero differentials and flat terms -/

/-- **The Künneth theorem for cochain complexes when one factor has zero differentials and flat
terms.** If `K` is a cochain complex of flat modules with zero differentials, so that
`Hᵖ(K) = Kᵖ`, then for every cochain complex `L` the Künneth map
`⨁_{p + q = n} Hᵖ(K) ⊗ H^q(L) ⟶ Hⁿ(K ⊗ L)` is an isomorphism. This is the counterpart of
`HomologicalComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat` for chain complexes, read through
`Hⁿ(K ⊗ L) ≅ H₋ₙ(K⁻ ⊗ L⁻)` as above. -/
theorem isIso_homologyKunneth_of_d_eq_zero_of_flat [∀ p, Module.Flat R (K.X p)]
    (hK : ∀ i j, K.d i j = 0) (n : ℤ) : IsIso (homologyKunneth K L n) := by
  have : ∀ p, Module.Flat R ((K.restriction embeddingDownIntUpInt).X p) := fun p ↦
    Module.Flat.of_linearEquiv (K.restrictionXIso embeddingDownIntUpInt rfl).toLinearEquiv
  have := HomologicalComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat
    (K := K.restriction embeddingDownIntUpInt) (L := L.restriction embeddingDownIntUpInt)
    (fun i j ↦ hK _ _) (-n)
  have key := homologyKunneth_comp_restrictionTensorHomologyIso_hom K L (-n) n (by omega)
  rw [← Iso.inv_comp_eq] at key
  rw [← key]
  infer_instance

end CochainComplex
