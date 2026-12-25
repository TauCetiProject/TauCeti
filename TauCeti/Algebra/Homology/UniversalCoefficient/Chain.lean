/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Commutative
public import TauCeti.Algebra.Homology.Monoidal.Homology.Coefficients.Cross
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Left
import TauCeti.Algebra.Homology.Single.MapBifunctor

/-!
# The universal coefficient sequence of a chain complex

Let `K` be a chain complex of modules over a commutative ring `R` and `M` an `R`-module. Write
`K ⊗ M` for the complex with terms `Kₙ ⊗ M`. If the cycles `Zₙ(K)` and the quotients `Kₙ / Zₙ(K)`
are projective, for instance if `K` is a complex of projective modules and every `R`-module has
projective dimension at most one, then the **universal coefficient sequence**

`0 ⟶ Hₙ₊₁(K) ⊗ M ⟶ Hₙ₊₁(K ⊗ M) ⟶ Tor₁(Hₙ(K), M) ⟶ 0`

is exact (`HomologicalComplex.homologyUniversalCoefficientShortComplex_shortExact`), and it splits
(`HomologicalComplex.homologyUniversalCoefficientShortComplexSplitting`). No hypothesis is imposed
on `M`. The splitting depends on choices.

The first map `HomologicalComplex.homologyTensorToHomology` sends the class of a cycle `z`, tensored
with `m`, to the class of `z ⊗ m`. The file
`TauCeti.Algebra.Homology.Monoidal.Homology.Coefficients.Basic` defines it for complexes of every
shape and gives the cases in which it is an isomorphism over every commutative ring.

The sequence is the Künneth sequence of `K` and `M[0]`
(`HomologicalComplex.homologyKunnethShortComplexLeft`), because `K ⊗ M[0]` is `K ⊗ M`
(`HomologicalComplex.tensorSingleIso`). Under this identification the first map is the homology
cross product with `M = H₀(M[0])` (`HomologicalComplex.homologyTensorToHomology_eq_homologyCross`),
and the second map `HomologicalComplex.homologyTensorToTor` is the map
`HomologicalComplex.homologyToTorLeft` to the Künneth `Tor` term
(`HomologicalComplex.homologyTensorToTor_eq_homologyToTorLeft`), which is `Tor₁(Hₙ(K), M)` by
`HomologicalComplex.homologyTorLeftSingleIso`. The isomorphism of the two short complexes is
`HomologicalComplex.homologyKunnethShortComplexLeftSingleIso`.

Both maps are natural in `K` and in `M`. For the second map see
`HomologicalComplex.homologyTensorToTor_naturality_left` and
`HomologicalComplex.homologyTensorToTor_naturality_right`. So a chain map and a linear map induce a
morphism of the sequences (`HomologicalComplex.homologyUniversalCoefficientShortComplexMap`).

The file `TauCeti.Algebra.Homology.UniversalCoefficient.Tensor` treats `M[0] ⊗ L` for a cochain
complex `L` indexed by `ℤ`.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.2, the universal coefficient
  theorem for homology.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

universe u

section Tor

variable {R : Type u} [CommRing R] {I : Type*} [AddRightCancelMonoid I] [One I] [Small.{u} I]
  [DecidableEq I] (K : ChainComplex (ModuleCat.{u} R) I) (M : ModuleCat.{u} R)

/-- The first term `⨁_{p + q = n} Hₚ(K) ⊗ H_q(M[0])` of the Künneth sequence of `K` and `M[0]` is
`Hₙ(K) ⊗ M`. On the summand with `q = 0` it is the identification of `H₀(M[0])` with `M`; see
`HomologicalComplex.ι_homologyKunnethLeftSingleIso_hom`. -/
def homologyKunnethLeftSingleIso (n : I) :
    GradedObject.mapBifunctorMapObj (curriedTensor (ModuleCat.{u} R)) (fun x ↦ x.1 + x.2)
        (fun p ↦ K.homology p) (fun q ↦ ((single _ (.down I) 0).obj M).homology q) n ≅
      K.homology n ⊗ M :=
  mapBifunctorMapObjHomologySingleIso _ (fun p ↦ K.homology p) M (curriedTensor _)
    (fun X _ hZ ↦ (tensorLeft X).map_isZero hZ) n

/-- On the summand with `q = 0`, the identification
`HomologicalComplex.homologyKunnethLeftSingleIso` is `Hₙ(K)` tensored with the identification of
`H₀(M[0])` with `M`. -/
@[reassoc (attr := simp)]
lemma ι_homologyKunnethLeftSingleIso_hom (n : I) :
    GradedObject.ιMapBifunctorMapObj (curriedTensor (ModuleCat.{u} R)) (fun x : I × I ↦ x.1 + x.2)
        (fun p ↦ K.homology p) (fun q ↦ ((single _ (.down I) 0).obj M).homology q) n 0 n
          (add_zero n) ≫ (homologyKunnethLeftSingleIso K M n).hom =
      K.homology n ◁ (singleObjHomologySelfIso (.down I) 0 M).hom :=
  ι_mapBifunctorMapObjHomologySingleIso_hom _ _ _ _ _ n

variable {K M} in
/-- The identification `HomologicalComplex.homologyKunnethLeftSingleIso` is natural in `K` and in
`M`: the map induced by `Hₚ(φ)` and `H_q(f[0])` corresponds to `Hₙ(φ) ⊗ f`. -/
@[reassoc]
lemma homologyKunnethLeftSingleIso_hom_naturality {K' : ChainComplex (ModuleCat.{u} R) I}
    {M' : ModuleCat.{u} R} (φ : K ⟶ K') (f : M ⟶ M') (n : I) :
    GradedObject.Monoidal.tensorHom (fun p ↦ homologyMap φ p)
        (fun q ↦ homologyMap ((single _ (.down I) 0).map f) q) n ≫
      (homologyKunnethLeftSingleIso K' M' n).hom =
    (homologyKunnethLeftSingleIso K M n).hom ≫ (homologyMap φ n ▷ M) ≫ (K'.homology n ◁ f) :=
  -- `GradedObject.Monoidal.tensorHom` is by definition `GradedObject.mapBifunctorMapMap` for the
  -- bifunctor `curriedTensor _`
  mapBifunctorMapObjHomologySingleIso_hom_naturality _ _ _ (fun p ↦ homologyMap φ p) f n

/-- The third term `⨁_{p + q = n} Tor'₁(Hₚ(K), H_q(M[0]))` of the Künneth sequence of `K` and `M[0]`
is `Tor₁(Hₙ(K), M)`. On the summand with `q = 0` it is the balance `TauCeti.torIsoTor'` of `Tor`;
see `HomologicalComplex.ι_homologyTorLeftSingleIso_hom`. -/
def homologyTorLeftSingleIso (n : I) :
    homologyTorLeft K ((single _ (.down I) 0).obj M) n ≅
      ((Tor (ModuleCat.{u} R) 1).obj (K.homology n)).obj M :=
  mapBifunctorMapObjHomologySingleIso _ (fun p ↦ K.homology p) M (Tor' _ 1)
    (fun X _ hZ ↦ ((Tor' (ModuleCat.{u} R) 1).obj X).map_isZero hZ) n ≪≫
      (((TauCeti.torIsoTor' R 1).app (K.homology n)).app M).symm

/-- On the summand with `q = 0`, the identification `HomologicalComplex.homologyTorLeftSingleIso` is
induced by the identification of `H₀(M[0])` with `M` and by the balance of `Tor`. -/
@[reassoc (attr := simp)]
lemma ι_homologyTorLeftSingleIso_hom (n : I) :
    GradedObject.ιMapBifunctorMapObj (Tor' (ModuleCat.{u} R) 1) (fun x : I × I ↦ x.1 + x.2)
        (fun p ↦ K.homology p) (fun q ↦ ((single _ (.down I) 0).obj M).homology q) n 0 n
          (add_zero n) ≫ (homologyTorLeftSingleIso K M n).hom =
      ((Tor' (ModuleCat.{u} R) 1).obj (K.homology n)).map
          (singleObjHomologySelfIso (.down I) 0 M).hom ≫
        ((TauCeti.torIsoTor' R 1).inv.app (K.homology n)).app M := by
  simp [homologyTorLeftSingleIso]

variable {K M} in
/-- The identification `HomologicalComplex.homologyTorLeftSingleIso` is natural in `K` and in `M`:
the map induced by `Hₚ(φ)` and `H_q(f[0])` corresponds to `Tor₁(Hₙ(φ), f)`. -/
@[reassoc]
lemma homologyTorLeftSingleIso_hom_naturality {K' : ChainComplex (ModuleCat.{u} R) I}
    {M' : ModuleCat.{u} R} (φ : K ⟶ K') (f : M ⟶ M') (n : I) :
    GradedObject.mapBifunctorMapMap (Tor' (ModuleCat.{u} R) 1) (fun x ↦ x.1 + x.2)
        (fun p ↦ homologyMap φ p) (fun q ↦ homologyMap ((single _ (.down I) 0).map f) q) n ≫
      (homologyTorLeftSingleIso K' M' n).hom =
    (homologyTorLeftSingleIso K M n).hom ≫ ((Tor (ModuleCat.{u} R) 1).map (homologyMap φ n)).app M ≫
      ((Tor (ModuleCat.{u} R) 1).obj (K'.homology n)).map f := by
  have h := NatTrans.congr_app ((TauCeti.torIsoTor' R 1).inv.naturality (homologyMap φ n)) M
  simp only [NatTrans.comp_app] at h
  simp only [homologyTorLeftSingleIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [mapBifunctorMapObjHomologySingleIso_hom_naturality_assoc, NatTrans.naturality,
    reassoc_of% h]

end Tor

section Chain

variable {R : Type u} [CommRing R] {I : Type*} [AddCancelCommMonoid I] [One I] [Small.{u} I]
  [DecidableEq I] (K : ChainComplex (ModuleCat.{u} R) I) (M : ModuleCat.{u} R)
  [(ComplexShape.down I).TensorSigns]

/-- The map `HomologicalComplex.homologyTensorToHomology` is the Künneth map
`HomologicalComplex.homologyKunneth` of `K` and `M[0]`, under the identifications
`HomologicalComplex.homologyKunnethLeftSingleIso` and `HomologicalComplex.tensorSingleIso`. -/
lemma homologyTensorToHomology_eq_homologyKunneth (n : I) :
    homologyTensorToHomology K M n = (homologyKunnethLeftSingleIso K M n).inv ≫
      homologyKunneth K ((single _ (.down I) 0).obj M) n ≫
        homologyMap (tensorSingleIso K M).inv n := by
  rw [homologyKunnethLeftSingleIso, mapBifunctorMapObjHomologySingleIso_inv,
    homologyTensorToHomology_eq_homologyCross, ← ι_homologyKunneth]
  simp only [Category.assoc]
  -- Both sides agree by definition: `GradedObject.Monoidal.ιTensorObj` is
  -- `GradedObject.ιMapBifunctorMapObj` for the bifunctor `curriedTensor _`, and
  -- `((curriedTensor _).obj X).map f` is `X ◁ f`.
  rfl

section Projective

variable [∀ p, Projective (cokernel (K.iCycles p))] [∀ p, Projective (K.cycles p)]

/-- The map `Hₙ₊₁(K ⊗ M) ⟶ Tor₁(Hₙ(K), M)` of the universal coefficient sequence: the map
`HomologicalComplex.homologyToTorLeft` of the Künneth sequence of `K` and `M[0]`. -/
def homologyTensorToTor (n : I) :
    (((tensorRight M).mapHomologicalComplex _).obj K).homology (n + 1) ⟶
      ((Tor (ModuleCat.{u} R) 1).obj (K.homology n)).obj M :=
  homologyMap (tensorSingleIso K M).hom (n + 1) ≫
    homologyToTorLeft K ((single _ (.down I) 0).obj M) n ≫ (homologyTorLeftSingleIso K M n).hom

/-- The map `HomologicalComplex.homologyTensorToTor` is the map
`HomologicalComplex.homologyToTorLeft` of the Künneth sequence of `K` and `M[0]`, under the
identifications `HomologicalComplex.tensorSingleIso` and
`HomologicalComplex.homologyTorLeftSingleIso`. -/
lemma homologyTensorToTor_eq_homologyToTorLeft (n : I) :
    homologyTensorToTor K M n = homologyMap (tensorSingleIso K M).hom (n + 1) ≫
      homologyToTorLeft K ((single _ (.down I) 0).obj M) n ≫
        (homologyTorLeftSingleIso K M n).hom :=
  (rfl)

section Naturality

variable {K M}

/-- The map `HomologicalComplex.homologyTensorToTor` is natural in the complex. -/
@[reassoc]
theorem homologyTensorToTor_naturality_left {K' : ChainComplex (ModuleCat.{u} R) I}
    [∀ p, Projective (cokernel (K'.iCycles p))] [∀ p, Projective (K'.cycles p)] (φ : K ⟶ K')
    (n : I) :
    homologyMap (((tensorRight M).mapHomologicalComplex _).map φ) (n + 1) ≫
        homologyTensorToTor K' M n =
      homologyTensorToTor K M n ≫ ((Tor (ModuleCat.{u} R) 1).map (homologyMap φ n)).app M := by
  have h := homologyTorLeftSingleIso_hom_naturality φ (𝟙 M) n
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
  simp only [homologyTensorToTor, Category.assoc]
  rw [← homologyMap_comp_assoc, ← tensorSingleIso_hom_naturality_left, homologyMap_comp_assoc,
    homologyToTorLeft_naturality_assoc, h]

/-- The map `HomologicalComplex.homologyTensorToTor` is natural in the module. -/
@[reassoc]
theorem homologyTensorToTor_naturality_right {M' : ModuleCat.{u} R} (f : M ⟶ M') (n : I) :
    homologyMap ((NatTrans.mapHomologicalComplex ((tensoringRight _).map f) _).app K) (n + 1) ≫
        homologyTensorToTor K M' n =
      homologyTensorToTor K M n ≫ ((Tor (ModuleCat.{u} R) 1).obj (K.homology n)).map f := by
  have h := homologyTorLeftSingleIso_hom_naturality (𝟙 K) f n
  rw [homologyMap_id K n, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  simp only [homologyTensorToTor, Category.assoc]
  rw [← homologyMap_comp_assoc, ← tensorSingleIso_hom_naturality_right, homologyMap_comp_assoc,
    homologyToTorLeft_naturality_assoc, h]

end Naturality

/-- For every cycle `z` of `K` and every `m : M`, the class of `z ⊗ m` goes to zero in `Tor₁`. -/
@[reassoc (attr := simp)]
lemma homologyTensorToHomology_homologyTensorToTor (n : I) :
    homologyTensorToHomology K M (n + 1) ≫ homologyTensorToTor K M n = 0 := by
  have h : homologyMap (tensorSingleIso K M).inv (n + 1) ≫
      homologyMap (tensorSingleIso K M).hom (n + 1) = 𝟙 _ :=
    (homologyMapIso (tensorSingleIso K M) (n + 1)).inv_hom_id
  rw [homologyTensorToHomology_eq_homologyKunneth, homologyTensorToTor_eq_homologyToTorLeft]
  simp [reassoc_of% h]

/-- The universal coefficient short complex `Hₙ₊₁(K) ⊗ M ⟶ Hₙ₊₁(K ⊗ M) ⟶ Tor₁(Hₙ(K), M)`. -/
abbrev homologyUniversalCoefficientShortComplex (n : I) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk _ _ (homologyTensorToHomology_homologyTensorToTor K M n)

section Map

variable {K M} {K' : ChainComplex (ModuleCat.{u} R) I} [∀ p, Projective (cokernel (K'.iCycles p))]
  [∀ p, Projective (K'.cycles p)] {M' : ModuleCat.{u} R} (φ : K ⟶ K') (f : M ⟶ M') (n : I)

/-- **Naturality of the universal coefficient sequence**: a chain map `φ : K ⟶ K'` and a linear map
`f : M ⟶ M'` induce a morphism of the universal coefficient short complexes. -/
def homologyUniversalCoefficientShortComplexMap :
    homologyUniversalCoefficientShortComplex K M n ⟶
      homologyUniversalCoefficientShortComplex K' M' n where
  τ₁ := (homologyMap φ (n + 1) ▷ M) ≫ (K'.homology (n + 1) ◁ f)
  τ₂ := homologyMap (((tensorRight M).mapHomologicalComplex _).map φ) (n + 1) ≫
    homologyMap ((NatTrans.mapHomologicalComplex ((tensoringRight _).map f) _).app K') (n + 1)
  τ₃ := ((Tor (ModuleCat.{u} R) 1).map (homologyMap φ n)).app M ≫
    ((Tor (ModuleCat.{u} R) 1).obj (K'.homology n)).map f
  comm₁₂ := by
    rw [Category.assoc, homologyTensorToHomology_naturality_right,
      homologyTensorToHomology_naturality_left_assoc]
  comm₂₃ := by
    rw [Category.assoc, homologyTensorToTor_naturality_right,
      homologyTensorToTor_naturality_left_assoc]

/-- On `Hₙ₊₁(K) ⊗ M`, the morphism of universal coefficient sequences is `Hₙ₊₁(φ) ⊗ f`. -/
@[simp]
lemma homologyUniversalCoefficientShortComplexMap_τ₁ :
    (homologyUniversalCoefficientShortComplexMap φ f n).τ₁ =
      (homologyMap φ (n + 1) ▷ M) ≫ (K'.homology (n + 1) ◁ f) :=
  (rfl)

/-- On `Hₙ₊₁(K ⊗ M)`, the morphism of universal coefficient sequences is induced by `φ ⊗ f`. -/
@[simp]
lemma homologyUniversalCoefficientShortComplexMap_τ₂ :
    (homologyUniversalCoefficientShortComplexMap φ f n).τ₂ =
      homologyMap (((tensorRight M).mapHomologicalComplex _).map φ) (n + 1) ≫
        homologyMap ((NatTrans.mapHomologicalComplex ((tensoringRight _).map f) _).app K')
          (n + 1) :=
  (rfl)

/-- On `Tor₁(Hₙ(K), M)`, the morphism of universal coefficient sequences is `Tor₁(Hₙ(φ), f)`. -/
@[simp]
lemma homologyUniversalCoefficientShortComplexMap_τ₃ :
    (homologyUniversalCoefficientShortComplexMap φ f n).τ₃ =
      ((Tor (ModuleCat.{u} R) 1).map (homologyMap φ n)).app M ≫
        ((Tor (ModuleCat.{u} R) 1).obj (K'.homology n)).map f :=
  (rfl)

end Map

/-- The Künneth short complex of `K` and `M[0]` is isomorphic to the universal coefficient short
complex, through `HomologicalComplex.homologyKunnethLeftSingleIso`,
`HomologicalComplex.tensorSingleIso` and `HomologicalComplex.homologyTorLeftSingleIso`. -/
def homologyKunnethShortComplexLeftSingleIso (n : I) :
    homologyKunnethShortComplexLeft K ((single _ (.down I) 0).obj M) n ≅
      homologyUniversalCoefficientShortComplex K M n :=
  ShortComplex.isoMk (homologyKunnethLeftSingleIso K M (n + 1))
    (homologyMapIso (tensorSingleIso K M).symm (n + 1)) (homologyTorLeftSingleIso K M n)
    ((congrArg _ (homologyTensorToHomology_eq_homologyKunneth K M (n + 1))).trans
      (Iso.hom_inv_id_assoc _ _))
    (Iso.inv_hom_id_assoc (homologyMapIso (tensorSingleIso K M) (n + 1)) _)

/-- On the first terms, `HomologicalComplex.homologyKunnethShortComplexLeftSingleIso` is
`HomologicalComplex.homologyKunnethLeftSingleIso`. -/
@[simp]
lemma homologyKunnethShortComplexLeftSingleIso_hom_τ₁ (n : I) :
    (homologyKunnethShortComplexLeftSingleIso K M n).hom.τ₁ =
      (homologyKunnethLeftSingleIso K M (n + 1)).hom :=
  (rfl)

/-- On the middle terms, `HomologicalComplex.homologyKunnethShortComplexLeftSingleIso` is induced by
`HomologicalComplex.tensorSingleIso`. -/
@[simp]
lemma homologyKunnethShortComplexLeftSingleIso_hom_τ₂ (n : I) :
    (homologyKunnethShortComplexLeftSingleIso K M n).hom.τ₂ =
      homologyMap (tensorSingleIso K M).inv (n + 1) :=
  (rfl)

/-- On the third terms, `HomologicalComplex.homologyKunnethShortComplexLeftSingleIso` is
`HomologicalComplex.homologyTorLeftSingleIso`. -/
@[simp]
lemma homologyKunnethShortComplexLeftSingleIso_hom_τ₃ (n : I) :
    (homologyKunnethShortComplexLeftSingleIso K M n).hom.τ₃ =
      (homologyTorLeftSingleIso K M n).hom :=
  (rfl)

/-- **The universal coefficient theorem for chain complexes.** Let `K` be a chain complex of
modules over a commutative ring whose cycles `Zₙ(K)` and quotients `Kₙ / Zₙ(K)` are projective, for
instance a complex of projective modules over a principal ideal domain. For every module `M`,

`0 ⟶ Hₙ₊₁(K) ⊗ M ⟶ Hₙ₊₁(K ⊗ M) ⟶ Tor₁(Hₙ(K), M) ⟶ 0`

is exact. -/
theorem homologyUniversalCoefficientShortComplex_shortExact (n : I) :
    (homologyUniversalCoefficientShortComplex K M n).ShortExact :=
  ShortComplex.shortExact_of_iso (homologyKunnethShortComplexLeftSingleIso K M n)
    (homologyKunnethShortComplexLeft_shortExact K _ n)

/-- **The universal coefficient sequence of a chain complex splits.** The splitting is built from
chosen splittings of the cycles of `K` and need not be natural. -/
def homologyUniversalCoefficientShortComplexSplitting (n : I) :
    (homologyUniversalCoefficientShortComplex K M n).Splitting :=
  haveI (q : I) : IsSplitMono (((single (ModuleCat.{u} R) (.down I) 0).obj M).iCycles q) :=
    haveI := ((single (ModuleCat.{u} R) (.down I) 0).obj M).isIso_iCycles q _ rfl
      (single_obj_d _ _ _ _ _)
    IsSplitMono.of_iso _
  (homologyKunnethShortComplexLeftSplitting K _ n).ofIso
    (homologyKunnethShortComplexLeftSingleIso K M n)

end Projective

end Chain

end HomologicalComplex
