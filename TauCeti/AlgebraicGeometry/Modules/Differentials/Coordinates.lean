/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.SectionEvaluation
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Modules.Differentials.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections
import TauCeti.RingTheory.Kaehler.Basic

/-!
# The differentials of a family of functions

Let `X` be a scheme over `Spec R` and `x : ι → Γ(X, ⊤)` a finite family of functions on `X`, for
instance the coordinates of a morphism from `X` to an affine space. The differentials `dx_j` define
a morphism `𝒪_X^ι ⟶ Ω_{X/R}`, `e_j ↦ dx_j`
(`TauCeti.AlgebraicGeometry.coordinateDifferentials`). It is compatible with pullback: for
`f : X ⟶ Y` over `Spec R` and functions `y` on `Y`, the pullback of `e_j ↦ dy_j` followed by the
cotangent map `f^* Ω_{Y/R} ⟶ Ω_{X/R}` is `e_j ↦ d(f^♯ y_j)`.

The differentials `dx_j` generate `Ω_{X/R}` if `X` is affine and the `x_j` generate its ring of
functions as an `R`-algebra. The differentials of the coordinates of an immersion
`X ⟶ 𝔸(ι; Spec R)` also generate `Ω_{X/R}`, because the cotangent map of an immersion is an
epimorphism.

## Main definitions

* `TauCeti.AlgebraicGeometry.coordinateDifferentials R x`: the morphism `𝒪_X^ι ⟶ Ω_{X/R}` with
  `e_j ↦ dx_j`.

## Main results

* `TauCeti.AlgebraicGeometry.pullback_map_coordinateDifferentials_comp_cotangentMap`: compatibility
  with pullback.
* `TauCeti.AlgebraicGeometry.freeMatrixHom_comp_coordinateDifferentials`: linear changes of
  coordinates.
* `TauCeti.AlgebraicGeometry.epi_coordinateDifferentials_of_adjoin_eq_top`: generators of the ring
  of functions of an affine scheme.
* `TauCeti.AlgebraicGeometry.epi_coordinateDifferentials_of_isImmersion`: coordinates of an
  immersion into affine space.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] {ι : Type u} [Finite ι]

/-- The morphism `𝒪_X^ι ⟶ Ω_{X/R}`, `e_j ↦ dx_j`, of a finite family `x` of functions on `X`. -/
def coordinateDifferentials (x : ι → Γ(X, ⊤)) :
    (FiniteLocallyFreeSheaf.free X ι).obj ⟶ X.relativeDifferentials R :=
  (X.relativeDifferentials R).sectionEvaluation fun j ↦
    (X.universalDerivation R).d (X := op ⊤) (x j)

theorem coordinateDifferentials_def (x : ι → Γ(X, ⊤)) :
    coordinateDifferentials R x = (X.relativeDifferentials R).sectionEvaluation fun j ↦
      (X.universalDerivation R).d (X := op ⊤) (x j) :=
  (rfl)

/-- The morphism `𝒪_X^ι ⟶ Ω_{X/R}` sends the `j`-th generator to `dx_j`. -/
@[simp, reassoc]
theorem ιFree_coordinateDifferentials (x : ι → Γ(X, ⊤)) (j : ι) :
    SheafOfModules.ιFree j ≫ coordinateDifferentials R x =
      (X.relativeDifferentials R).unitHomEquivTop.symm
        ((X.universalDerivation R).d (X := op ⊤) (x j)) :=
  Scheme.Modules.ιFree_sectionEvaluation _ _ _

/-- For `f : X ⟶ Y` over `Spec R` and a family `y` of functions on `Y`, the pullback of `e_j ↦ dy_j`
followed by the cotangent map `f^* Ω_{Y/R} ⟶ Ω_{X/R}` is `e_j ↦ d(f^♯ y_j)`. -/
@[reassoc]
theorem pullback_map_coordinateDifferentials_comp_cotangentMap (f : X ⟶ Y)
    [f.IsOver (Spec (.of R))] (y : ι → Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (coordinateDifferentials R y) ≫ cotangentMap R f =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι).hom ≫
        coordinateDifferentials R fun j ↦ f.appTop (y j) := by
  rw [coordinateDifferentials_def]
  -- Composites with Mathlib's `pullbackObjFreeIso` are not reducibly composites in `X.Modules`, so
  -- the pullback rule enters by `Eq.trans`.
  refine (congrArg (· ≫ cotangentMap R f)
    (Scheme.Modules.pullback_map_sectionEvaluation f _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (Scheme.Modules.sectionEvaluation_comp _ _ _).trans ?_
  rw [coordinateDifferentials_def]
  exact congrArg _ (funext fun j ↦ cotangentMap_app_pullbackSections_d R f ⊤ (y j))

/-- **Linear changes of coordinates.** For a matrix `A` of functions with `dA_{kj} = 0`, for
instance with entries in `R`, the morphism `𝒪_X^κ' ⟶ 𝒪_X^κ` with matrix `A` followed by
`e_k ↦ dy_k` is `e_j ↦ d(∑ k, A_{kj} y_k)`. -/
@[reassoc]
theorem freeMatrixHom_comp_coordinateDifferentials {κ κ' : Type u} [Fintype κ] [Fintype κ']
    (A : Matrix κ κ' Γ(X, ⊤)) (hA : ∀ k j, (X.universalDerivation R).d (X := op ⊤) (A k j) = 0)
    (y : κ → Γ(X, ⊤)) :
    (FiniteLocallyFreeSheaf.freeMatrixHom A).hom ≫ coordinateDifferentials R y =
      coordinateDifferentials R fun j ↦ ∑ k, A k j * y k := by
  let M := X.relativeDifferentials R
  -- Evaluation at the unit section is additive.
  let ev : (𝟙_ X.Modules ⟶ M) →+ Γ(M, ⊤) := AddMonoidHom.mk' M.unitHomEquivTop fun f g ↦
    ((M.unitHomEquivTop_apply _).trans rfl).trans
      (congrArg₂ (· + ·) (M.unitHomEquivTop_apply f) (M.unitHomEquivTop_apply g)).symm
  refine FiniteLocallyFreeSheaf.free_obj_hom_ext fun j ↦ ?_
  refine Eq.trans ?_ (ιFree_coordinateDifferentials R _ j).symm
  refine (FiniteLocallyFreeSheaf.ιFree_freeMatrixHom_assoc A j _).trans ?_
  refine (Equiv.eq_symm_apply _).mpr ?_
  rw [FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply, map_sum]
  refine (congrArg ev (Preadditive.sum_comp (C := X.Modules) _ _ _)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ (Equiv.eq_symm_apply _).mp ?_
  have hd := ((X.universalDerivation R).d_mul (X := op ⊤) (A k j) (y k)).trans
    (by rw [hA k j, smul_zero, add_zero])
  -- Multiplication by `A k j` on the source of `dy_k` is multiplication on its target.
  have hs : M.unitHomEquivTop.symm (A k j • (X.universalDerivation R).d (X := op ⊤) (y k)) =
      M.unitHomEquivTop.symm ((X.universalDerivation R).d (X := op ⊤) (y k)) ≫
        M.globalSectionsSmul (A k j) :=
    ((M.unitHomEquivTop_symm_comp _ _).trans
      (congrArg _ (M.globalSectionsSmul_app_top_apply _ _))).symm
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (ιFree_coordinateDifferentials R y k)).trans ?_)
  exact (Scheme.Modules.globalSectionsSmul_naturality _ _).trans
    (hs.symm.trans (congrArg M.unitHomEquivTop.symm hd.symm))

/-- If the differentials of a family of functions on `Y` generate `Ω_{Y/R}`, then the differentials
of their pullbacks along an immersion `f : X ⟶ Y` generate `Ω_{X/R}`. -/
theorem epi_coordinateDifferentials_appTop (f : X ⟶ Y) [f.IsOver (Spec (.of R))] [IsImmersion f]
    (y : ι → Γ(Y, ⊤)) [Epi (coordinateDifferentials R y)] :
    Epi (coordinateDifferentials R fun j ↦ f.appTop (y j)) := by
  have := epi_cotangentMap_of_isImmersion R f
  have : (Scheme.Modules.pullback f).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction _).isLeftAdjoint
  have h := (Iso.inv_comp_eq _).mpr
    (pullback_map_coordinateDifferentials_comp_cotangentMap R f y)
  rw [← h]
  let e : (Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.free Y ι).obj ≅
      (FiniteLocallyFreeSheaf.free X ι).obj :=
    SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι
  exact epi_comp e.inv _

/-- If a family of functions generates the ring of functions of an affine scheme `X` as an
`R`-algebra, then their differentials generate `Ω_{X/R}`. -/
theorem epi_coordinateDifferentials_of_adjoin_eq_top [IsAffine X] (x : ι → Γ(X, ⊤))
    (hx : letI : Algebra R Γ(X, ⊤) :=
        ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
      Algebra.adjoin R (Set.range x) = ⊤) :
    Epi (coordinateDifferentials R x) := by
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  refine Scheme.Modules.epi_freeHomEquiv_symm_of_span_eq_top (X.relativeDifferentials R) _
    (V := fun _ : Unit ↦ ⊤) (fun _ ↦ isAffineOpen_top X) (by simp) fun _ ↦ ?_
  let e := relativeDifferentialsSectionsEquiv R X ⟨⊤, isAffineOpen_top X⟩
  have h := congrArg (Submodule.map e.toLinearMap)
    (KaehlerDifferential.span_image_D_eq_top_of_adjoin_eq_top hx)
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at h
  rw [← h, ← Set.range_comp, ← Set.range_comp]
  exact congrArg (Submodule.span _ <| Set.range ·)
    (funext fun j ↦ (ConcreteCategory.congr_hom
      ((X.relativeDifferentials R).presheaf.map_id (op ⊤)) _).trans
        (relativeDifferentialsSectionsEquiv_D R X ⟨⊤, isAffineOpen_top X⟩ (x j)).symm)

/-- The differentials of the coordinates of affine space over `Spec R` generate its sheaf of
differentials. -/
instance epi_coordinateDifferentials_affineSpace :
    Epi (coordinateDifferentials R (X := 𝔸(ι; Spec (.of R))) (AffineSpace.coord _)) := by
  refine epi_coordinateDifferentials_of_adjoin_eq_top R _ ?_
  let X := 𝔸(ι; Spec (.of R))
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  have halg : algebraMap R Γ(X, ⊤) =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appTop).hom := by
    rw [RingHom.algebraMap_toAlgebra, X.baseRingToStructurePresheaf_app_top R]
    ext r
    exact Scheme.Modules.baseRingToGlobalSections_apply R X r
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  intro s
  -- The coordinate isomorphism with the spectrum of a polynomial ring is evaluation at the `x_j`.
  have : IsIso (AffineSpace.SpecIso ι (.of R)).hom.appTop :=
    inferInstanceAs (IsIso ((AffineSpace.SpecIso ι (.of R)).hom.app ⊤))
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (AffineSpace.SpecIso ι (.of R)).hom.appTop).surjective s
  refine ⟨(Scheme.ΓSpecIso _).hom t, ?_⟩
  rw [AffineSpace.SpecIso_hom_appTop, MvPolynomial.aeval_def, halg]
  rfl

/-- The differentials of the coordinates of an immersion `i : X ⟶ 𝔸(ι; Spec R)` over `Spec R`
generate `Ω_{X/R}`. -/
instance epi_coordinateDifferentials_of_isImmersion (i : X ⟶ 𝔸(ι; Spec (.of R)))
    [i.IsOver (Spec (.of R))] [IsImmersion i] :
    Epi (coordinateDifferentials R fun j ↦ i.appTop (AffineSpace.coord _ j)) :=
  epi_coordinateDifferentials_appTop R i _

end

end TauCeti.AlgebraicGeometry
