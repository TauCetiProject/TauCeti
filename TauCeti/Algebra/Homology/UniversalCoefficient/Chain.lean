/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Left
import TauCeti.Algebra.Category.ModuleCat.Flat.Homology
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.Monoidal.Tensor.Single
import TauCeti.Algebra.Homology.Single.MapBifunctor
import TauCeti.CategoryTheory.Monoidal.Epi

/-!
# The universal coefficient sequence of a chain complex

Let `K` be a chain complex of modules over a commutative ring `R` and `M` an `R`-module. Write
`K ⊗ M` for the complex with terms `Kₙ ⊗ M`. If the cycles `Zₙ(K)` and the quotients `Kₙ / Zₙ(K)`
are projective, for instance if `K` is a complex of projective modules and every `R`-module has
projective dimension at most one, then the **universal coefficient sequence**

`0 ⟶ Hₙ₊₁(K) ⊗ M ⟶ Hₙ₊₁(K ⊗ M) ⟶ Tor₁(Hₙ(K), M) ⟶ 0`

is exact (`HomologicalComplex.homologyTensorShortComplex_shortExact`), and it splits
(`HomologicalComplex.homologyTensorShortComplexSplitting`). No hypothesis is imposed on `M`. The
splitting depends on choices.

The first map `HomologicalComplex.homologyTensorToHomology` sends the class of a cycle `z`, tensored
with `m`, to the class of `z ⊗ m`. It is defined for complexes of every shape with tensor signs. It
is an isomorphism when `M` is flat, and in each degree out of which the differential of `K` is zero,
with no hypothesis on the ring.

The sequence is the Künneth sequence of `K` and `M[0]`
(`HomologicalComplex.homologyKunnethShortComplexLeft`), because `K ⊗ M[0]` is `K ⊗ M`
(`HomologicalComplex.tensorSingleIso`). The file
`TauCeti.Algebra.Homology.UniversalCoefficient.Tensor` treats `M[0] ⊗ L` for a cochain complex `L`
indexed by `ℤ`.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.2, the universal coefficient
  theorem for homology.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

open scoped TensorProduct

namespace HomologicalComplex

universe u

section Cycles

variable {R : Type u} [CommRing R] {I : Type*} {c : ComplexShape I}
  (K : HomologicalComplex (ModuleCat.{u} R) c) (M : ModuleCat.{u} R)

/-- The map `Zₙ(K) ⊗ M ⟶ Zₙ(K ⊗ M)` which sends `z ⊗ m` to the cycle `z ⊗ m`. -/
def cyclesTensorToCycles (n : I) :
    K.cycles n ⊗ M ⟶ (((tensorRight M).mapHomologicalComplex c).obj K).cycles n :=
  liftCycles _ (K.iCycles n ▷ M) (c.next n) rfl <|
    (comp_whiskerRight _ _ _).symm.trans <| by rw [iCycles_d, MonoidalPreadditive.zero_whiskerRight]

@[reassoc (attr := simp)]
lemma cyclesTensorToCycles_iCycles (n : I) :
    cyclesTensorToCycles K M n ≫ (((tensorRight M).mapHomologicalComplex c).obj K).iCycles n =
      K.iCycles n ▷ M :=
  liftCycles_i _ _ _ _ _

end Cycles

section Map

variable {R : Type u} [CommRing R] {I : Type*} [Small.{u} I] [AddMonoid I] {c : ComplexShape I}
  [c.TensorSigns] [DecidableEq I] (K : HomologicalComplex (ModuleCat.{u} R) c) (M : ModuleCat.{u} R)

/-- The map `Hₙ(K) ⊗ M ⟶ Hₙ(K ⊗ M)` which sends the class of a cycle `z`, tensored with `m`, to
the class of `z ⊗ m`; see `HomologicalComplex.homologyπ_homologyTensorToHomology`. It is the cross
product with `M = H₀(M[0])`. -/
def homologyTensorToHomology (n : I) :
    K.homology n ⊗ M ⟶ (((tensorRight M).mapHomologicalComplex c).obj K).homology n :=
  (K.homology n ◁ (singleObjHomologySelfIso c 0 M).inv) ≫
    homologyCross K ((single _ c 0).obj M) n 0 n (add_zero n) ≫
      homologyMap (tensorSingleIso K M).inv n

private lemma cyclesCross_tensorSingleIso_inv (n : I) :
    (K.cycles n ◁ (singleObjCyclesSelfIso c 0 M).inv) ≫
        cyclesCross K ((single _ c 0).obj M) n 0 n (add_zero n) ≫
          cyclesMap (tensorSingleIso K M).inv n =
      cyclesTensorToCycles K M n := by
  rw [← cancel_mono (iCycles _ n), cyclesTensorToCycles_iCycles]
  simp only [Category.assoc, cyclesMap_i, cyclesCross_iCycles_assoc,
    ιTensorObj_tensorSingleIso_inv_f]
  rw [tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc, singleObjCyclesSelfIso_inv_iCycles,
    ← whisker_exchange, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- The class of a cycle `z`, tensored with `m`, goes to the class of `z ⊗ m`. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyTensorToHomology (n : I) :
    (K.homologyπ n ▷ M) ≫ homologyTensorToHomology K M n =
      cyclesTensorToCycles K M n ≫
        (((tensorRight M).mapHomologicalComplex c).obj K).homologyπ n := by
  have h : (K.homologyπ n ▷ M) ≫ (K.homology n ◁ (singleObjHomologySelfIso c 0 M).inv) =
      (K.cycles n ◁ (singleObjCyclesSelfIso c 0 M).inv) ≫
        (K.homologyπ n ⊗ₘ ((single _ c 0).obj M).homologyπ 0) := by
    rw [tensorHom_def', ← whiskerLeft_comp_assoc, singleObjCyclesSelfIso_inv_homologyπ,
      whisker_exchange]
  rw [homologyTensorToHomology, reassoc_of% h, homologyπ_tensorHom_homologyCross_assoc,
    homologyπ_naturality, ← cyclesCross_tensorSingleIso_inv]
  simp only [Category.assoc]

variable {K M} in
/-- Let `e : K ⊗ M ⟶ L` and `ψ : K ⟶ L` be chain maps with `e (x ⊗ m) = ψ x` for a fixed `m` and
every chain `x` of degree `n`. Then `Hₙ(K) ⊗ M ⟶ Hₙ(K ⊗ M) ⟶ Hₙ(L)` sends `y ⊗ m` to the image of
`y` under `ψ`. -/
lemma homologyMap_homologyTensorToHomology_tmul {L : HomologicalComplex (ModuleCat.{u} R) c}
    (e : ((tensorRight M).mapHomologicalComplex c).obj K ⟶ L) (ψ : K ⟶ L) (n : I) (m : M)
    (h : ∀ x : K.X n, e.f n (x ⊗ₜ[R] m) = ψ.f n x) (y : K.homology n) :
    homologyMap e n (homologyTensorToHomology K M n (y ⊗ₜ[R] m)) = homologyMap ψ n y := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n y
  have hz : cyclesMap e n (cyclesTensorToCycles K M n (z ⊗ₜ[R] m)) = cyclesMap ψ n z := by
    refine L.moduleCat_iCycles_injective n ?_
    rw [moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply, ← h]
    exact congrArg (e.f n) (ConcreteCategory.congr_hom (cyclesTensorToCycles_iCycles K M n) _)
  have hy := ConcreteCategory.congr_hom (homologyπ_homologyTensorToHomology K M n) (z ⊗ₜ[R] m)
  refine (congrArg (homologyMap e n) hy).trans ?_
  refine (moduleCat_homologyMap_homologyπ e n _).trans ?_
  exact (congrArg (L.homologyπ n) hz).trans (moduleCat_homologyMap_homologyπ ψ n z).symm

/-- `HomologicalComplex.homologyTensorToHomology` is natural in the complex. -/
@[reassoc]
lemma homologyTensorToHomology_naturality {K K' : HomologicalComplex (ModuleCat.{u} R) c}
    (φ : K ⟶ K') (n : I) :
    (homologyMap φ n ▷ M) ≫ homologyTensorToHomology K' M n =
      homologyTensorToHomology K M n ≫
        homologyMap (((tensorRight M).mapHomologicalComplex c).map φ) n := by
  have h : (cyclesMap φ n ▷ M) ≫ cyclesTensorToCycles K' M n =
      cyclesTensorToCycles K M n ≫
        cyclesMap (((tensorRight M).mapHomologicalComplex c).map φ) n := by
    rw [← cancel_mono (iCycles _ n), Category.assoc, Category.assoc, cyclesMap_i,
      cyclesTensorToCycles_iCycles, cyclesTensorToCycles_iCycles_assoc, ← comp_whiskerRight,
      cyclesMap_i]
    exact comp_whiskerRight _ _ _
  have := Functor.preservesEpimorphisms_of_isLeftAdjoint (tensorRight M)
  have := TauCeti.epi_whiskerRight (K.homologyπ n) M
  rw [← cancel_epi (K.homologyπ n ▷ M), ← comp_whiskerRight_assoc, homologyπ_naturality,
    comp_whiskerRight_assoc, homologyπ_homologyTensorToHomology,
    homologyπ_homologyTensorToHomology_assoc, homologyπ_naturality, reassoc_of% h]

/-- If `- ⊗ M` preserves the left homology of `K` in degree `n`, then
`HomologicalComplex.homologyTensorToHomology` is an isomorphism in this degree: it is the inverse
of the canonical comparison `Hₙ(K ⊗ M) ≅ Hₙ(K) ⊗ M`. -/
theorem isIso_homologyTensorToHomology_of_preservesLeftHomologyOf (n : I)
    [(tensorRight M).PreservesLeftHomologyOf (K.sc n)] :
    IsIso (homologyTensorToHomology K M n) := by
  have : ((K.sc n).map (tensorRight M)).HasHomology := CategoryWithHomology.hasHomology _
  have := Functor.preservesEpimorphisms_of_isLeftAdjoint (tensorRight M)
  have := TauCeti.epi_whiskerRight (K.homologyπ n) M
  have hZ : cyclesTensorToCycles K M n = ((K.sc n).mapCyclesIso (tensorRight M)).inv := by
    rw [← cancel_mono (iCycles _ n), cyclesTensorToCycles_iCycles]
    exact ((tensorRight M).mapCyclesIso_inv_comp_iCycles c n K).symm
  have h : homologyTensorToHomology K M n = ((K.sc n).mapHomologyIso (tensorRight M)).inv := by
    rw [← cancel_epi (K.homologyπ n ▷ M), homologyπ_homologyTensorToHomology, hZ]
    exact ((K.sc n).map_homologyπ_comp_mapHomologyIso_inv (tensorRight M)).symm
  rw [h]
  exact ((K.sc n).mapHomologyIso (tensorRight M)).isIso_inv

/-- `HomologicalComplex.homologyTensorToHomology` is an isomorphism in each degree out of which the
differential is zero, since the tensor product preserves cokernels. -/
theorem isIso_homologyTensorToHomology_of_d_eq_zero (n : I) (hn : K.d n (c.next n) = 0) :
    IsIso (homologyTensorToHomology K M n) :=
  have : PreservesColimitsOfSize.{0, 0} (tensorRight M) :=
    (Adjunction.ofIsLeftAdjoint (tensorRight M)).leftAdjoint_preservesColimits
  have := (tensorRight M).preservesLeftHomology_of_zero_g (K.sc n) hn
  isIso_homologyTensorToHomology_of_preservesLeftHomologyOf K M n

/-- **Flat coefficients**: over every commutative ring, if `M` is flat, then
`Hₙ(K) ⊗ M ⟶ Hₙ(K ⊗ M)` is an isomorphism in every degree. -/
theorem isIso_homologyTensorToHomology_of_flat [Module.Flat R M] (n : I) :
    IsIso (homologyTensorToHomology K M n) :=
  have := TauCeti.ModuleCat.preservesHomology_tensorRight M
  isIso_homologyTensorToHomology_of_preservesLeftHomologyOf K M n

end Map

section Chain

variable {R : Type u} [CommRing R] {I : Type*} [AddCancelCommMonoid I] [One I] [Small.{u} I]
  [(ComplexShape.down I).TensorSigns] [DecidableEq I] (K : ChainComplex (ModuleCat.{u} R) I)
  (M : ModuleCat.{u} R)

/-- The first term `⨁_{p + q = n} Hₚ(K) ⊗ H_q(M[0])` of the Künneth sequence of `K` and `M[0]` is
`Hₙ(K) ⊗ M`. -/
private def kunnethTensorIso (n : I) :
    GradedObject.mapBifunctorMapObj (curriedTensor (ModuleCat.{u} R)) (fun x ↦ x.1 + x.2)
        (fun p ↦ K.homology p) (fun q ↦ ((single _ (.down I) 0).obj M).homology q) n ≅
      K.homology n ⊗ M :=
  mapBifunctorMapObjHomologySingleIso _ (fun p ↦ K.homology p) M (curriedTensor _)
    (fun X _ hZ ↦ (tensorLeft X).map_isZero hZ) n

/-- The third term `⨁_{p + q = n} Tor'₁(Hₚ(K), H_q(M[0]))` of the Künneth sequence of `K` and `M[0]`
is `Tor₁(Hₙ(K), M)`. -/
private def kunnethTorIso (n : I) :
    homologyTorLeft K ((single _ (.down I) 0).obj M) n ≅
      ((Tor (ModuleCat.{u} R) 1).obj (K.homology n)).obj M :=
  mapBifunctorMapObjHomologySingleIso _ (fun p ↦ K.homology p) M (Tor' _ 1)
    (fun X _ hZ ↦ ((Tor' (ModuleCat.{u} R) 1).obj X).map_isZero hZ) n ≪≫
      (((TauCeti.torIsoTor' R 1).app (K.homology n)).app M).symm

/-- The map `HomologicalComplex.homologyTensorToHomology` is the Künneth map of `K` and `M[0]`. -/
private lemma homologyTensorToHomology_eq (n : I) :
    homologyTensorToHomology K M n = (kunnethTensorIso K M n).inv ≫
      homologyKunneth K ((single _ (.down I) 0).obj M) n ≫
        homologyMap (tensorSingleIso K M).inv n := by
  rw [kunnethTensorIso, mapBifunctorMapObjHomologySingleIso_inv, homologyTensorToHomology,
    ← ι_homologyKunneth]
  simp only [Category.assoc]
  rfl

section Projective

variable [∀ p, Projective (cokernel (K.iCycles p))] [∀ p, Projective (K.cycles p)]

/-- The map `Hₙ₊₁(K ⊗ M) ⟶ Tor₁(Hₙ(K), M)` of the universal coefficient sequence: the map
`HomologicalComplex.homologyToTorLeft` of the Künneth sequence of `K` and `M[0]`. -/
def homologyTensorToTor (n : I) :
    (((tensorRight M).mapHomologicalComplex _).obj K).homology (n + 1) ⟶
      ((Tor (ModuleCat.{u} R) 1).obj (K.homology n)).obj M :=
  homologyMap (tensorSingleIso K M).hom (n + 1) ≫
    homologyToTorLeft K ((single _ (.down I) 0).obj M) n ≫ (kunnethTorIso K M n).hom

/-- The classes of the cycles `z ⊗ m` go to zero in `Tor₁`. -/
@[reassoc (attr := simp)]
lemma homologyTensorToHomology_homologyTensorToTor (n : I) :
    homologyTensorToHomology K M (n + 1) ≫ homologyTensorToTor K M n = 0 := by
  rw [homologyTensorToHomology_eq, homologyTensorToTor]
  simp only [Category.assoc]
  rw [← homologyMap_comp_assoc, Iso.inv_hom_id, homologyMap_id, Category.id_comp,
    homologyKunneth_comp_homologyToTorLeft_assoc, zero_comp, comp_zero]

/-- The universal coefficient short complex `Hₙ₊₁(K) ⊗ M ⟶ Hₙ₊₁(K ⊗ M) ⟶ Tor₁(Hₙ(K), M)`. -/
abbrev homologyTensorShortComplex (n : I) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk _ _ (homologyTensorToHomology_homologyTensorToTor K M n)

/-- The Künneth short complex of `K` and `M[0]` is the universal coefficient short complex. -/
private def kunnethShortComplexIso (n : I) :
    homologyKunnethShortComplexLeft K ((single _ (.down I) 0).obj M) n ≅
      homologyTensorShortComplex K M n :=
  ShortComplex.isoMk (kunnethTensorIso K M (n + 1))
    (homologyMapIso (tensorSingleIso K M).symm (n + 1)) (kunnethTorIso K M n)
    ((congrArg _ (homologyTensorToHomology_eq K M (n + 1))).trans (Iso.hom_inv_id_assoc _ _))
    (Iso.inv_hom_id_assoc (homologyMapIso (tensorSingleIso K M) (n + 1)) _)

/-- **The universal coefficient theorem for chain complexes.** Let `K` be a chain complex of
modules over a commutative ring whose cycles `Zₙ(K)` and quotients `Kₙ / Zₙ(K)` are projective, for
instance a complex of projective modules over a principal ideal domain. For every module `M`,

`0 ⟶ Hₙ₊₁(K) ⊗ M ⟶ Hₙ₊₁(K ⊗ M) ⟶ Tor₁(Hₙ(K), M) ⟶ 0`

is exact. -/
theorem homologyTensorShortComplex_shortExact (n : I) :
    (homologyTensorShortComplex K M n).ShortExact :=
  ShortComplex.shortExact_of_iso (kunnethShortComplexIso K M n)
    (homologyKunnethShortComplexLeft_shortExact K _ n)

/-- **The universal coefficient sequence of a chain complex splits.** The splitting is built from
chosen splittings of the cycles of `K` and need not be natural. -/
def homologyTensorShortComplexSplitting (n : I) : (homologyTensorShortComplex K M n).Splitting :=
  haveI (q : I) : IsSplitMono (((single (ModuleCat.{u} R) (.down I) 0).obj M).iCycles q) :=
    haveI := ((single (ModuleCat.{u} R) (.down I) 0).obj M).isIso_iCycles q _ rfl
      (single_obj_d _ _ _ _ _)
    IsSplitMono.of_iso _
  (homologyKunnethShortComplexLeftSplitting K _ n).ofIso (kunnethShortComplexIso K M n)

end Projective

end Chain

end HomologicalComplex
