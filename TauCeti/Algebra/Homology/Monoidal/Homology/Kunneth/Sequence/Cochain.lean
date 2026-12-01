/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Regrade

/-!
# The Künneth short exact sequence for cochain complexes indexed by `ℤ`

Let `K` and `L` be cochain complexes of modules over a commutative ring `R`, indexed by `ℤ`, such
that the cocycles `Z^q(L)` and the quotients `L^q / Z^q(L)` are projective. Then the
**Künneth sequence**

`0 ⟶ ⨁_{p + q = n} H^p(K) ⊗ H^q(L) ⟶ H^n(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(H^p(K), H^q(L)) ⟶ 0`

is exact (`CochainComplex.homologyKunnethShortComplex_shortExact`), where the first map is the
Künneth map `HomologicalComplex.homologyKunneth` assembled from the cross products. Since the
differential raises the degree, the `Tor₁` terms sit in total degree `n + 1`, one above the degree
of the middle term, whereas for chain complexes they sit one below it.

The sequence is deduced from the Künneth sequence of chain complexes
(`HomologicalComplex.homologyKunnethShortComplex_shortExact`). A cochain complex `K` is the
regrading by `0` (`ChainComplex.regradeEquivalence`) of the chain complex `K⁻` with
`K⁻ᵢ = K^(-i)` and the same differential, so `H^p(K)` is `H_(-p)(K⁻)`. The tensor product of
regradings is the regrading of the tensor product (`ChainComplex.regradeTensorIso`), and the cross
products correspond under these identifications
(`ChainComplex.homologyCross_homologyMap_regradeTensorHom`): for regradings by `n₁` and `n₂` up to
the sign `(-1)^(n₁ (n₂ - b))` of the comparison, which is `1` here. The direct sums over the pairs
`(p, q)` with `p + q = n` are reindexed along `(p, q) ↦ (-p, -q)` by
`CategoryTheory.GradedObject.mapBifunctorMapObjSubIso`. The map
`CochainComplex.homologyToTor` to the `Tor₁` terms is the map `HomologicalComplex.homologyToTor`
of `K⁻` and `L⁻` read through these identifications.

## Main definitions and results

* `CategoryTheory.GradedObject.mapBifunctorMapObjSubIso`: the summands of `mapBifunctorMapObj`
  for the sum of degrees, reindexed along `p ↦ n₁ - p` and `q ↦ n₂ - q`.
* `ChainComplex.homologyCross_homologyMap_regradeTensorHom`: the cross product commutes with
  regrading.
* `CochainComplex.homologyTor`: the module `⨁_{p + q = n} Tor₁(H^p(K), H^q(L))`.
* `CochainComplex.homologyToTor`: the map `H^n(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(H^p(K), H^q(L))`.
* `CochainComplex.homologyKunnethShortComplex_shortExact`: **the Künneth short exact sequence**
  for cochain complexes.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.3, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace CategoryTheory.GradedObject

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] (F : C₁ ⥤ C₂ ⥤ C₃)
  (s : ℤ × ℤ → ℤ) (hs : ∀ i j, s (i, j) = i + j)
  {X X' : GradedObject ℤ C₁} {Y Y' : GradedObject ℤ C₂} {n₁ n₂ : ℤ}
  (eX : ∀ p, X p ≅ X' (n₁ - p)) (eY : ∀ q, Y q ≅ Y' (n₂ - q))
  [HasMap (((mapBifunctor F ℤ ℤ).obj X).obj Y) s]
  [HasMap (((mapBifunctor F ℤ ℤ).obj X').obj Y') s]

/-- The inclusions of summands of `mapBifunctorMapObj` along equalities of indices. -/
@[reassoc]
private lemma map_eqToHom_ιMapBifunctorMapObj {i i' j j' k : ℤ} (hi : i = i') (hj : j = j')
    (h : s (i, j) = k) (h' : s (i', j') = k) :
    (F.map (eqToHom (congrArg X hi))).app (Y j) ≫ (F.obj (X i')).map (eqToHom (congrArg Y hj)) ≫
        ιMapBifunctorMapObj F s X Y i' j' k h' =
      ιMapBifunctorMapObj F s X Y i j k h := by
  subst hi hj
  simp

/-- Composites of the components of `F.map` and of `(F.obj _).map` combine into one. -/
@[reassoc]
private lemma map_app_map_map_app_map {A A' A'' : C₁} {B B' B'' : C₂} (a : A ⟶ A') (b : B ⟶ B')
    (c : A' ⟶ A'') (d : B' ⟶ B'') :
    (F.map a).app B ≫ (F.obj A').map b ≫ (F.map c).app B' ≫ (F.obj A'').map d =
      (F.map (a ≫ c)).app B ≫ (F.obj A'').map (b ≫ d) := by
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

omit [HasMap (((mapBifunctor F ℤ ℤ).obj X).obj Y) s]
  [HasMap (((mapBifunctor F ℤ ℤ).obj X').obj Y') s] in
/-- An identification `X p ≅ X' (n₁ - p)` followed by the inverse identification at an equal
index is the identity, up to the equality of indices. -/
private lemma hom_eqToHom_inv {E : Type*} [Category* E] {Z Z' : GradedObject ℤ E}
    (e : ∀ p, Z p ≅ Z' (n₁ - p)) {p p' : ℤ} (hp : p = p') (h : Z' (n₁ - p) = Z' (n₁ - p')) :
    (e p).hom ≫ eqToHom h ≫ (e p').inv = eqToHom (congrArg Z hp) := by
  subst hp
  simp

include hs in
/-- Reindexing `mapBifunctorMapObj` for the sum of degrees along `p ↦ n₁ - p` and `q ↦ n₂ - q`:
given identifications `X p ≅ X' (n₁ - p)` and `Y q ≅ Y' (n₂ - q)`, the summands of degree `n`
of `X` and `Y` are those of degree `n'` of `X'` and `Y'` when `n + n' = n₁ + n₂`. -/
def mapBifunctorMapObjSubIso (n n' : ℤ) (hn : n + n' = n₁ + n₂) :
    mapBifunctorMapObj F s X Y n ≅ mapBifunctorMapObj F s X' Y' n' where
  hom := mapBifunctorMapObjDesc fun p q h ↦ (F.map (eX p).hom).app (Y q) ≫
    (F.obj (X' (n₁ - p))).map (eY q).hom ≫
      ιMapBifunctorMapObj F s X' Y' (n₁ - p) (n₂ - q) n' (by rw [hs] at h ⊢; omega)
  inv := mapBifunctorMapObjDesc fun p' q' h ↦
    (F.map (eqToHom (congrArg X' (by omega : p' = n₁ - (n₁ - p'))) ≫
        (eX (n₁ - p')).inv)).app (Y' q') ≫
      (F.obj (X (n₁ - p'))).map (eqToHom (congrArg Y' (by omega : q' = n₂ - (n₂ - q'))) ≫
        (eY (n₂ - q')).inv) ≫
      ιMapBifunctorMapObj F s X Y (n₁ - p') (n₂ - q') n (by rw [hs] at h ⊢; omega)
  hom_inv_id := by
    ext p q h
    rw [ι_mapBifunctorMapObjDesc_assoc, Category.assoc, Category.assoc, ι_mapBifunctorMapObjDesc,
      Category.comp_id, map_app_map_map_app_map_assoc, hom_eqToHom_inv eX (by omega),
      hom_eqToHom_inv eY (by omega), map_eqToHom_ιMapBifunctorMapObj _ _ (by omega) (by omega)]
  inv_hom_id := by
    ext p' q' h
    rw [ι_mapBifunctorMapObjDesc_assoc, Category.assoc, Category.assoc, ι_mapBifunctorMapObjDesc,
      Category.comp_id, map_app_map_map_app_map_assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, Category.comp_id, Category.comp_id,
      map_eqToHom_ιMapBifunctorMapObj _ _ (by omega) (by omega)]

/-- On the summand of degrees `(p, q)`, `CategoryTheory.GradedObject.mapBifunctorMapObjSubIso` is
the identification of `F (X p) (Y q)` with the summand `F (X' (n₁ - p)) (Y' (n₂ - q))`. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorMapObjSubIso_hom (n n' : ℤ) (hn : n + n' = n₁ + n₂) (p q : ℤ)
    (h : s (p, q) = n) :
    ιMapBifunctorMapObj F s X Y p q n h ≫ (mapBifunctorMapObjSubIso F s hs eX eY n n' hn).hom =
      (F.map (eX p).hom).app (Y q) ≫ (F.obj (X' (n₁ - p))).map (eY q).hom ≫
        ιMapBifunctorMapObj F s X' Y' (n₁ - p) (n₂ - q) n' (by rw [hs] at h ⊢; omega) :=
  by simp only [mapBifunctorMapObjSubIso, ι_mapBifunctorMapObjDesc]

end CategoryTheory.GradedObject

namespace ChainComplex

open HomologicalComplex ComplexShape

variable {R : Type u} [CommRing R] (n₁ n₂ : ℤ) (K L : ChainComplex (ModuleCat.{u} R) ℤ)

/-- The tensor product of cycles of the regradings of `K` and `L` is that of `K` and `L`, through
the comparison `ChainComplex.regradeTensorHom` and its sign `(-1)^(n₁ (n₂ - b))`. -/
private lemma cyclesCross_cyclesMap_regradeTensorHom (a b k : ℤ) (h : a + b = k) :
    cyclesCross (K.restriction (embeddingUpIntDownIntSub n₁))
        (L.restriction (embeddingUpIntDownIntSub n₂)) a b k h ≫
      cyclesMap (regradeTensorHom n₁ n₂ K L) k ≫
        ((HomologicalComplex.tensorObj K L).restrictionCyclesIso _ k (k + 1) (by simp) (by simp)
          (by simp) (j' := n₁ + n₂ - k) (k' := n₁ + n₂ - (k + 1)) (by simp; omega)).hom =
      (n₁ * (n₂ - b)).negOnePow •
        ((K.restrictionCyclesIso _ a (a + 1) (by simp) (by simp) (by simp)
            (j' := n₁ - a) (k' := n₁ - (a + 1)) (by simp; omega)).hom ⊗ₘ
          (L.restrictionCyclesIso _ b (b + 1) (by simp) (by simp) (by simp)
            (j' := n₂ - b) (k' := n₂ - (b + 1)) (by simp; omega)).hom) ≫
        cyclesCross K L (n₁ - a) (n₂ - b) (n₁ + n₂ - k) (by omega) := by
  rw [← cancel_mono ((HomologicalComplex.tensorObj K L).iCycles _)]
  simp only [Category.assoc, restrictionCyclesIso_hom_iCycles, cyclesMap_i_assoc,
    cyclesCross_iCycles_assoc, ι_regradeTensorHom_f_assoc, regradeTensorSummand_def,
    Linear.units_smul_comp, cyclesCross_iCycles,
    tensorHom_comp_tensorHom_assoc]
  -- The identifications `restrictionXIso` along `e.f j = n - j` are identities, since the
  -- regraded complexes have `C^j = K_(n-j)` by definition of `HomologicalComplex.restriction`.
  erw [HomologicalComplex.restrictionXIso, HomologicalComplex.restrictionXIso,
    HomologicalComplex.restrictionXIso]
  simp only [eqToIso.hom]
  erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id,
    Category.comp_id]
  exact Linear.comp_units_smul _ _ _

/-- **The cross product commutes with regrading**: the cross product of the regradings of `K` by
`n₁` and of `L` by `n₂`, followed by the comparison `ChainComplex.regradeTensorHom` with the
regrading of `K ⊗ L` by `n₁ + n₂`, is the cross product of `K` and `L` in the corresponding
degrees, up to the sign `(-1)^(n₁ (n₂ - b))` of the comparison. -/
@[reassoc]
theorem homologyCross_homologyMap_regradeTensorHom (a b k : ℤ) (h : a + b = k) :
    homologyCross (K.restriction (embeddingUpIntDownIntSub n₁))
        (L.restriction (embeddingUpIntDownIntSub n₂)) a b k h ≫
      homologyMap (regradeTensorHom n₁ n₂ K L) k ≫
        (regradeHomologyIso (n₁ + n₂) (HomologicalComplex.tensorObj K L) k).hom =
      (n₁ * (n₂ - b)).negOnePow •
        ((regradeHomologyIso n₁ K a).hom ⊗ₘ (regradeHomologyIso n₂ L b).hom) ≫
          homologyCross K L (n₁ - a) (n₂ - b) (n₁ + n₂ - k) (by omega) := by
  refine homology_tensor_homology_hom_ext _ _ a b ?_
  simp only [homologyπ_tensorHom_homologyCross_assoc, homologyπ_naturality_assoc,
    homologyπ_regradeHomologyIso_hom, Linear.comp_units_smul]
  rw [reassoc_of% cyclesCross_cyclesMap_regradeTensorHom, Linear.units_smul_comp, Category.assoc,
    tensorHom_comp_tensorHom_assoc, homologyπ_regradeHomologyIso_hom,
    homologyπ_regradeHomologyIso_hom, ← tensorHom_comp_tensorHom_assoc,
    homologyπ_tensorHom_homologyCross]

end ChainComplex

namespace CochainComplex

open HomologicalComplex ComplexShape ChainComplex

variable {R : Type u} [CommRing R] (K L : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The module `⨁_{p + q = n} Tor₁(H^p(K), H^q(L))`, the third term of the Künneth short exact
sequence of cochain complexes (`CochainComplex.homologyKunnethShortComplex_shortExact`). -/
abbrev homologyTor (n : ℤ) : ModuleCat.{u} R :=
  GradedObject.mapBifunctorMapObj (Tor (ModuleCat.{u} R) 1) (fun x ↦ x.1 + x.2)
    (fun p ↦ K.homology p) (fun q ↦ L.homology q) n

/-- The chain complex `K⁻` with `K⁻ᵢ = K^(-i)`, whose regrading by `0` is `K`. -/
private abbrev chain : ChainComplex (ModuleCat.{u} R) ℤ :=
  (regradeEquivalence (ModuleCat.{u} R) 0).inverse.obj K

/-- The regrading by `0` of the chain complex `K⁻` is `K`. -/
private abbrev chainRegradeIso : (chain K).restriction (embeddingUpIntDownIntSub 0) ≅ K :=
  (regradeEquivalence (ModuleCat.{u} R) 0).counitIso.app K

/-- The cohomology of `K` in degree `p` is the homology of `K⁻` in degree `0 - p`. -/
private def homologyChainIso (p : ℤ) : K.homology p ≅ (chain K).homology (0 - p) :=
  (homologyFunctor _ _ p).mapIso (chainRegradeIso K).symm ≪≫ regradeHomologyIso 0 (chain K) p

/-- The cycles of `K⁻` in degree `i` are those of `K` in degree `0 - i`. -/
private abbrev chainCyclesIso (i : ℤ) : (chain K).cycles i ≅ K.cycles (0 - i) :=
  K.restrictionCyclesIso (embeddingDownIntUpIntSub 0) i (i - 1) (by simp) (by simp)
    (j' := 0 - i) (k' := 0 - i + 1) (by simp; omega) (by simp)

/-- The cycles of `K⁻` are projective when the cocycles of `K` are. -/
private instance [∀ q, Projective (K.cycles q)] (i : ℤ) : Projective ((chain K).cycles i) :=
  Projective.of_iso (chainCyclesIso K i).symm inferInstance

/-- The quotients of the terms of `K⁻` by its cycles are projective when those of `K` by its
cocycles are. -/
private instance [∀ q, Projective (cokernel (K.iCycles q))] (i : ℤ) :
    Projective (cokernel ((chain K).iCycles i)) :=
  Projective.of_iso (cokernel.mapIso _ _ (chainCyclesIso K i)
    (K.restrictionXIso (embeddingDownIntUpIntSub 0) (by simp))
    (K.restrictionCyclesIso_hom_iCycles ..).symm).symm inferInstance

/-- The tensor product `K ⊗ L` is the regrading by `0 + 0` of `K⁻ ⊗ L⁻`. -/
private def tensorChainIso :
    HomologicalComplex.tensorObj K L ≅
      (HomologicalComplex.tensorObj (chain K) (chain L)).restriction
        (embeddingUpIntDownIntSub (0 + 0)) :=
  ((chainRegradeIso K).symm ⊗ᵢ (chainRegradeIso L).symm) ≪≫
    regradeTensorIso 0 0 (chain K) (chain L)

/-- The cohomology of `K ⊗ L` in degree `n` is the homology of `K⁻ ⊗ L⁻` in degree
`0 - (n + 1) + 1`, the middle term of the Künneth sequence of `K⁻` and `L⁻` in degree
`0 - (n + 1)`. -/
private def homologyTensorChainIso (n : ℤ) :
    (HomologicalComplex.tensorObj K L).homology n ≅
      (HomologicalComplex.tensorObj (chain K) (chain L)).homology (0 - (n + 1) + 1) :=
  (homologyFunctor _ _ n).mapIso (tensorChainIso K L) ≪≫
    regradeHomologyIso (0 + 0) (HomologicalComplex.tensorObj (chain K) (chain L)) n ≪≫
      eqToIso (by rw [show (0 + 0 - n : ℤ) = 0 - (n + 1) + 1 by omega])

/-- The cross product transported along an equality of total degrees. -/
private lemma homologyCross_comp_eqToHom (K' L' : ChainComplex (ModuleCat.{u} R) ℤ) (p q k k' : ℤ)
    (h : p + q = k) (hk : k = k') (e : (HomologicalComplex.tensorObj K' L').homology k =
      (HomologicalComplex.tensorObj K' L').homology k') :
    homologyCross K' L' p q k h ≫ eqToHom e = homologyCross K' L' p q k' (hk ▸ h) := by
  subst hk
  simp

/-- The identification of the summands `H^p(K) ⊗ H^q(L)` with the summands
`H_(0 - p)(K⁻) ⊗ H_(0 - q)(L⁻)`. -/
private abbrev tensorHomologyChainIso (n : ℤ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ K.homology p) (fun q ↦ L.homology q) n ≅
      GradedObject.Monoidal.tensorObj (fun p ↦ (chain K).homology p)
        (fun q ↦ (chain L).homology q) (0 - (n + 1) + 1) :=
  GradedObject.mapBifunctorMapObjSubIso (curriedTensor (ModuleCat.{u} R)) _ (fun _ _ ↦ rfl)
    (homologyChainIso K) (homologyChainIso L) n _ (by omega)

/-- The Künneth maps of `K` and `L` and of `K⁻` and `L⁻` agree through the identifications of
their homology. -/
private lemma homologyKunneth_comp_homologyTensorChainIso (n : ℤ) :
    homologyKunneth K L n ≫ (homologyTensorChainIso K L n).hom =
      (tensorHomologyChainIso K L n).hom ≫
        homologyKunneth (chain K) (chain L) (0 - (n + 1) + 1) := by
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
  rw [ι_homologyKunneth_assoc]
  erw [GradedObject.ι_mapBifunctorMapObjSubIso_hom_assoc, ι_homologyKunneth]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, ← tensorHom_def_assoc,
    homologyTensorChainIso, tensorChainIso, homologyChainIso, Iso.trans_hom, Functor.mapIso_hom,
    homologyFunctor_map, eqToIso.hom, Iso.symm_hom, tensorIso_hom, regradeTensorIso_hom,
    homologyMap_comp, Category.assoc]
  erw [← homologyCross_naturality_assoc]
  rw [homologyCross_homologyMap_regradeTensorHom_assoc]
  simp only [zero_mul, Int.negOnePow_zero, one_smul, Category.assoc]
  rw [homologyCross_comp_eqToHom _ _ _ _ _ _ _ (by omega), ← tensorHom_comp_tensorHom_assoc]

variable [∀ q, Projective (cokernel (L.iCycles q))] [∀ q, Projective (L.cycles q)]

/-- The second map `H^n(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(H^p(K), H^q(L))` of the Künneth short exact
sequence of cochain complexes (`CochainComplex.homologyKunnethShortComplex_shortExact`): the map
`HomologicalComplex.homologyToTor` of the chain complexes `K⁻` and `L⁻` with `K⁻ᵢ = K^(-i)` and
`L⁻ᵢ = L^(-i)`, read through the identification of their homology with the cohomology of `K`, `L`
and `K ⊗ L`. -/
def homologyToTor (n : ℤ) :
    (HomologicalComplex.tensorObj K L).homology n ⟶ homologyTor K L (n + 1) :=
  (homologyTensorChainIso K L n).hom ≫
    HomologicalComplex.homologyToTor (chain K) (chain L) (0 - (n + 1)) ≫
      (GradedObject.mapBifunctorMapObjSubIso (Tor (ModuleCat.{u} R) 1) (fun x ↦ x.1 + x.2)
        (fun _ _ ↦ rfl) (homologyChainIso K) (homologyChainIso L) (n + 1) (0 - (n + 1))
          (by omega)).inv

/-- The Künneth map followed by the map to `⨁ Tor₁(H^p(K), H^q(L))` vanishes. -/
@[reassoc (attr := simp)]
lemma homologyKunneth_comp_homologyToTor (n : ℤ) :
    homologyKunneth K L n ≫ homologyToTor K L n = 0 := by
  rw [homologyToTor, reassoc_of% homologyKunneth_comp_homologyTensorChainIso,
    homologyKunneth_comp_homologyToTor_assoc, zero_comp, comp_zero]

/-- The Künneth short complex of cochain complexes
`⨁_{p + q = n} H^p(K) ⊗ H^q(L) ⟶ H^n(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(H^p(K), H^q(L))`, formed by
the Künneth map and `CochainComplex.homologyToTor`. -/
abbrev homologyKunnethShortComplex (n : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk _ _ (homologyKunneth_comp_homologyToTor K L n)

/-- The Künneth short complex of `K` and `L` in degree `n` is that of `K⁻` and `L⁻` in degree
`0 - (n + 1)`. -/
private def homologyKunnethShortComplexChainIso (n : ℤ) :
    homologyKunnethShortComplex K L n ≅
      HomologicalComplex.homologyKunnethShortComplex (chain K) (chain L) (0 - (n + 1)) :=
  ShortComplex.isoMk (tensorHomologyChainIso K L n) (homologyTensorChainIso K L n)
    (GradedObject.mapBifunctorMapObjSubIso (Tor (ModuleCat.{u} R) 1) (fun x ↦ x.1 + x.2)
      (fun _ _ ↦ rfl) (homologyChainIso K) (homologyChainIso L) (n + 1) (0 - (n + 1)) (by omega))
    (homologyKunneth_comp_homologyTensorChainIso K L n).symm (by simp [homologyToTor])

/-- **The Künneth short exact sequence for cochain complexes.** Let `K` and `L` be cochain
complexes of modules over a commutative ring, indexed by `ℤ`, such that the cocycles `Z^q(L)` and
the quotients `L^q / Z^q(L)` are projective, for instance a complex `L` of projective modules over
a principal ideal domain. Then

`0 ⟶ ⨁_{p + q = n} H^p(K) ⊗ H^q(L) ⟶ H^n(K ⊗ L) ⟶ ⨁_{p + q = n + 1} Tor₁(H^p(K), H^q(L)) ⟶ 0`

is exact, the first map being the Künneth map and the second `CochainComplex.homologyToTor`. -/
theorem homologyKunnethShortComplex_shortExact (n : ℤ) :
    (homologyKunnethShortComplex K L n).ShortExact :=
  ShortComplex.shortExact_of_iso (homologyKunnethShortComplexChainIso K L n).symm
    (HomologicalComplex.homologyKunnethShortComplex_shortExact (chain K) (chain L) _)

end CochainComplex
