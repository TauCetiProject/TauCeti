/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.DiscreteSeriesType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Coordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.SecondMoment.MainSecondMoment

/-!
# Weyl–Bessel coordinates and source-form dimension of filling data

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`) on `κ = Fin k`, with
Bessel systems `S.besselSystem v` at each infinite place `v`. Suppose that at every infinite place
`v`, `(S.besselSystem v).type` has Schur type `(diagram v, detExp v)` (`TauCeti.HasSchurType`).

This file builds the global change of coordinates between the Weyl coordinate space
`DualWeylModule.WeylCoord (fun _ ↦ k) diagram` and the global Bessel coordinate space
`S.BesselCoord → ℂ` (`TauCeti.SecondMoment.Filling.weylBesselEquiv`), intertwining the product
Schur representation `DualWeylModule.prodSchurRep` at transposes (and hence `CMType.schurWeightRep`
at inverses) with right multiplication by the Kronecker product of the local `U(k)`-representations
`(S.besselSystem v).type`.

Composing evaluation at class representatives
(`FramedHermitianSpace.algebraicModularFormsOfLevelCoordEquiv`) with `weylBesselEquiv` identifies
the algebraic modular forms `S.levelForms (Φ.schurWeightRep k diagram detExp)` on `U(X₀)` of
weight `(diagram, detExp)` and level `K_X` with `EuclideanSpace ℂ (S.Classes × S.BesselCoord)`
(`TauCeti.SecondMoment.Filling.sourceFormCoords`). Their dimension is `S.sourceDim`, equal to
`#Classes · dim(WeylCoord)` (`TauCeti.SecondMoment.Filling.finrank_levelForms_schurWeightRep`,
`TauCeti.SecondMoment.Filling.sourceDim_eq_card_mul_finrank`). When each local Bessel system
furthermore has discrete-series type `(l v, diagram v, detExp v)`
(`TauCeti.IsDiscreteSeriesBessel`), the global Bessel degree is the product of the extended Weyl
dimensions `DiscreteSeries.weylDimensionOfParam (l v)` at `λ_v = l v / 2`
(`TauCeti.SecondMoment.Filling.besselDegree_eq_prod_weylDimensionOfParam`).

## Main definitions

* `TauCeti.SecondMoment.Filling.weylBesselEquiv`: linear isomorphism
  `WeylCoord (fun _ ↦ k) diagram ≃ₗ[ℂ] (S.BesselCoord → ℂ)` intertwining `prodSchurRep` with the
  Kronecker product of the local Bessel types.
* `TauCeti.SecondMoment.Filling.sourceFormCoords`: linear isomorphism
  `S.levelForms (Φ.schurWeightRep k diagram detExp) ≃ₗ[ℂ]
    EuclideanSpace ℂ (S.Classes × S.BesselCoord)`.

## Main results

* `TauCeti.SecondMoment.Filling.besselDegree_eq_prod_weylDimensionOfParam`:
  `S.besselDegree = ∏ v, (DiscreteSeries.weylDimensionOfParam (l v) : ℝ)`.
* `TauCeti.SecondMoment.Filling.exists_weylBesselEquiv`,
  `TauCeti.SecondMoment.Filling.weylBesselEquiv_vecMul`,
  `TauCeti.SecondMoment.Filling.weylBesselEquiv_schurWeightRep`: the intertwining laws of
  `weylBesselEquiv`.
* `TauCeti.SecondMoment.Filling.sourceFormCoords_apply`,
  `TauCeti.SecondMoment.Filling.sourceFormCoords_symm_apply_rep`: evaluation formulas for
  `sourceFormCoords`.
* `TauCeti.SecondMoment.Filling.sourceDim_eq_card_mul_finrank`,
  `TauCeti.SecondMoment.Filling.finrank_levelForms_schurWeightRep`: the dimension of the source
  forms is `S.sourceDim = #Classes · dim(WeylCoord)`.

## References

* Adapted from `New.Filling.Fits.exists_weylBesselEquiv`, `New.Filling.Fits.weylBesselEquiv`,
  `New.Filling.Fits.weylBesselEquiv_vecMul`, `New.Filling.Fits.sourceFormCoords`,
  `New.Filling.Fits.sourceDim_eq_card_mul_finrank`, and
  `New.Filling.Fits.finrank_levelSpace_eq_sourceDim` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `grh/src/New/Spanning/Unfolding/PoincareSeries.lean`.
-/

public section
noncomputable section

open Matrix MeasureTheory Module NumberField NumberField.IsCMField TauCeti.DualWeylModule

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ k : ℕ}
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ))))}
  (S : Filling E ϱ (Fin k) μ μq)
  {diagram : InfinitePlace E → YoungDiagram} {detExp : InfinitePlace E → ℤ}
  [∀ v, DecidableEq (S.besselSystem v).Index] [∀ v, DecidableEq (BoundedSSYT k (diagram v))]

section DiscreteSeries

variable {ε : BesselIndex ϱ (Fin k) → ℤˣ} {p : GL (BesselIndex ϱ (Fin k)) ℂ}
  {hp : star (p : Matrix (BesselIndex ϱ (Fin k)) (BesselIndex ϱ (Fin k)) ℂ) *
    splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ)) * p = Fock.signMatrix ε}
  [MeasurableSpace (unitaryGroupOf (Fock.signMatrix ε))]
  {μU : InfinitePlace E → Measure (unitaryGroupOf (Fock.signMatrix ε))}
  [MeasurableSpace (besselS ϱ (middleGram (κ := Fin k) (1 : ℂ)))]
  {ν : InfinitePlace E → Measure (besselS ϱ (middleGram (κ := Fin k) (1 : ℂ)))}
  {l : InfinitePlace E → BesselIndex ϱ (Fin k) → ℤ}

/-- When every local Bessel system of `S` has discrete-series type `(l v, diagram v, detExp v)`,
the global Bessel degree `S.besselDegree` is the product of the extended Weyl dimensions
`DiscreteSeries.weylDimensionOfParam (l v)` at `λ_v = l v / 2` (agreeing with Weyl's dimension
polynomial at `λ_v` when the entries of `l v` are distinct). -/
theorem besselDegree_eq_prod_weylDimensionOfParam
    (hB : ∀ v, IsDiscreteSeriesBessel (S.besselSystem v) hp (μU v) (ν v)
      (l v) (diagram v) (detExp v)) :
    S.besselDegree = ∏ v : InfinitePlace E, (DiscreteSeries.weylDimensionOfParam (l v) : ℝ) := by
  rw [besselDegree_def]
  exact Finset.prod_congr rfl fun v _ ↦ (hB v).deg_eq

end DiscreteSeries

/-- When every local Bessel type `(S.besselSystem v).type` has Schur type `(diagram v, detExp v)`,
the source dimension `S.sourceDim` equals `#Classes · dim(WeylCoord)`. -/
theorem sourceDim_eq_card_mul_finrank
    (hB : ∀ v, HasSchurType (S.besselSystem v).type (diagram v) (detExp v)) :
    S.sourceDim =
      Nat.card S.Classes * finrank ℂ (WeylCoord (fun _ : InfinitePlace E ↦ k) diagram) := by
  classical
  rw [sourceDim_def, (WeylCoord.toCoords (fun _ : InfinitePlace E ↦ k) diagram).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi]
  exact Finset.prod_congr rfl fun v _ ↦ (hB v).card_index_eq

variable [DecidableEq (InfinitePlace E)]

/-- **Existence of the global Weyl–Bessel coordinate isomorphism.** When every local Bessel type
`(S.besselSystem v).type` of `S` has Schur type `(diagram v, detExp v)`, there is a linear
isomorphism `L : WeylCoord (fun _ ↦ k) diagram ≃ₗ[ℂ] (S.BesselCoord → ℂ)` intertwining
`prodSchurRep` at `g_vᵀ = conj(g_v⁻¹)` with right multiplication by the Kronecker product of the
local `U(k)`-representation matrices `(S.besselSystem v).type (g v)`. -/
theorem exists_weylBesselEquiv
    (hB : ∀ v, HasSchurType (S.besselSystem v).type (diagram v) (detExp v)) :
    ∃ L : WeylCoord (fun _ : InfinitePlace E ↦ k) diagram ≃ₗ[ℂ] (S.BesselCoord → ℂ),
      ∀ (g : InfinitePlace E → unitaryGroup (Fin k) ℂ)
        (x : WeylCoord (fun _ : InfinitePlace E ↦ k) diagram),
        L x ᵥ* kroneckerPi (fun v : InfinitePlace E ↦
            LinearMap.toMatrix (EuclideanSpace.basisFun (S.besselSystem v).Index ℂ).toBasis
              (EuclideanSpace.basisFun (S.besselSystem v).Index ℂ).toBasis
              ((S.besselSystem v).type (g v)).toLinearMap) =
          L ((WeylCoord.toCoords (fun _ : InfinitePlace E ↦ k) diagram).symm
            ((prodSchurRep (N := fun _ : InfinitePlace E ↦ k) diagram detExp fun v ↦
              GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits (g v)⁻¹)).val *ᵥ
                x.coords)) := by
  choose A A' hAA' hA'A hA using fun v ↦ (hB v).exists_mul_toMatrix_eq_schurRep_transpose_mul
  obtain ⟨M, -, hM⟩ := Matrix.exists_linearEquiv_vecMul_kroneckerPi_eq
    (ρ := fun v (g : unitaryGroup (Fin k) ℂ) ↦
      LinearMap.toMatrix (EuclideanSpace.basisFun (S.besselSystem v).Index ℂ).toBasis
        (EuclideanSpace.basisFun (S.besselSystem v).Index ℂ).toBasis
        ((S.besselSystem v).type g).toLinearMap)
    (σ := fun v (g : unitaryGroup (Fin k) ℂ) ↦
      (schurRep (diagram v) (detExp v)
        (GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits g⁻¹)) :
          Matrix (BoundedSSYT k (diagram v)) (BoundedSSYT k (diagram v)) ℂ)ᵀ)
    A A' hAA' hA'A hA
  refine ⟨(WeylCoord.toCoords (fun _ : InfinitePlace E ↦ k) diagram).trans M, fun g x ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, WeylCoord.toCoords_apply, LinearEquiv.apply_symm_apply]
  refine (hM g x.coords).trans (congrArg M ?_)
  rw [coe_prodSchurRep_eq_kroneckerPi, ← vecMul_transpose, transpose_kroneckerPi]

/-- A chosen global Weyl–Bessel coordinate isomorphism from `exists_weylBesselEquiv`, mapping
`WeylCoord (fun _ ↦ k) diagram` onto `S.BesselCoord → ℂ`. -/
def weylBesselEquiv
    (hB : ∀ v, HasSchurType (S.besselSystem v).type (diagram v) (detExp v)) :
    WeylCoord (fun _ : InfinitePlace E ↦ k) diagram ≃ₗ[ℂ] (S.BesselCoord → ℂ) :=
  (S.exists_weylBesselEquiv hB).choose

/-- `weylBesselEquiv` turns the product Schur matrix at `g_vᵀ = conj(g_v⁻¹)` into right
multiplication by the Kronecker product of the local Bessel representation matrices. -/
theorem weylBesselEquiv_vecMul
    (hB : ∀ v, HasSchurType (S.besselSystem v).type (diagram v) (detExp v))
    (g : InfinitePlace E → unitaryGroup (Fin k) ℂ)
    (x : WeylCoord (fun _ : InfinitePlace E ↦ k) diagram) :
    S.weylBesselEquiv hB x ᵥ* kroneckerPi (fun v : InfinitePlace E ↦
        LinearMap.toMatrix (EuclideanSpace.basisFun (S.besselSystem v).Index ℂ).toBasis
          (EuclideanSpace.basisFun (S.besselSystem v).Index ℂ).toBasis
          ((S.besselSystem v).type (g v)).toLinearMap) =
      S.weylBesselEquiv hB ((WeylCoord.toCoords (fun _ : InfinitePlace E ↦ k) diagram).symm
        ((prodSchurRep (N := fun _ : InfinitePlace E ↦ k) diagram detExp fun v ↦
          GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits (g v)⁻¹)).val *ᵥ
            x.coords)) :=
  (S.exists_weylBesselEquiv hB).choose_spec g x

/-- On the archimedean unitary group `U(k)^Φ`, `weylBesselEquiv` intertwines the inverse action of
`Φ.schurWeightRep k diagram detExp` with right multiplication by the Kronecker product of the local
Bessel representation matrices at the components `Φ.unitaryAt v 1 z`. -/
theorem weylBesselEquiv_schurWeightRep
    (hB : ∀ v, HasSchurType (S.besselSystem v).type (diagram v) (detExp v))
    (Φ : CMType E) (z : infiniteAdelicUnitaryGroup E (1 : Fin k → ℤˣ))
    (x : WeylCoord (fun _ : InfinitePlace E ↦ k) diagram) :
    S.weylBesselEquiv hB (Φ.schurWeightRep k diagram detExp z⁻¹ x) =
      S.weylBesselEquiv hB x ᵥ* kroneckerPi (fun v : InfinitePlace E ↦
        LinearMap.toMatrix (EuclideanSpace.basisFun (S.besselSystem v).Index ℂ).toBasis
          (EuclideanSpace.basisFun (S.besselSystem v).Index ℂ).toBasis
          ((S.besselSystem v).type
            (unitaryEquivOfEq (by simp [diagonal_one, unitaryGroupOf_one])
              (Φ.unitaryAt v 1 z))).toLinearMap) := by
  have hU : unitaryGroupOf (diagonal fun i : Fin k ↦ (((1 : Fin k → ℤˣ) i : ℤ) : ℂ)) =
      unitarySubgroup (GL (Fin k) ℂ) := by
    simp [diagonal_one, unitaryGroupOf_one]
  let g : InfinitePlace E → unitaryGroup (Fin k) ℂ :=
    fun v ↦ unitaryEquivOfEq hU (Φ.unitaryAt v 1 z)
  have hg (v : InfinitePlace E) :
      Unitary.toUnits (g v)⁻¹ = (Φ.unitaryAt v 1 z⁻¹ : GL (Fin k) ℂ) := by
    rw [map_inv, map_inv, Subgroup.coe_inv]
    exact congrArg Inv.inv (Units.ext (by simp [g]))
  rw [S.weylBesselEquiv_vecMul hB g x]
  congr 1
  apply WeylCoord.ext
  rw [CMType.coords_schurWeightRep_apply, WeylCoord.toCoords_symm_apply]
  congr 3
  funext v
  rw [hg v]

/-- **Source-form coordinates.** Evaluation at class representatives `Quotient.out` followed by
`weylBesselEquiv` identifies the algebraic modular forms of weight
`Φ.schurWeightRep k diagram detExp` and level `S.level` with
`EuclideanSpace ℂ (S.Classes × S.BesselCoord)`. -/
def sourceFormCoords
    (hB : ∀ v, HasSchurType (S.besselSystem v).type (diagram v) (detExp v))
    (Φ : CMType E) :
    S.levelForms (Φ.schurWeightRep k diagram detExp) ≃ₗ[ℂ]
      EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
  (FramedHermitianSpace.standard E (Fin k)).algebraicModularFormsOfLevelCoordEquiv
    (Φ.schurWeightRep k diagram detExp) S.isUnitaryLevel.isOpen
    Quotient.out Quotient.out_eq (fun q ↦ S.free (Quotient.out q)) (S.weylBesselEquiv hB)

/-- The `(c, i)`-coordinate of a source form under `sourceFormCoords` is the `i`-th Bessel
coordinate of its value at `Quotient.out c`. -/
@[simp]
theorem sourceFormCoords_apply
    (hB : ∀ v, HasSchurType (S.besselSystem v).type (diagram v) (detExp v))
    (Φ : CMType E) (φ : S.levelForms (Φ.schurWeightRep k diagram detExp))
    (c : S.Classes) (i : S.BesselCoord) :
    S.sourceFormCoords hB Φ φ (c, i) = S.weylBesselEquiv hB (φ.val.val (Quotient.out c)) i :=
  (FramedHermitianSpace.standard E (Fin k)).algebraicModularFormsOfLevelCoordEquiv_apply
    (Φ.schurWeightRep k diagram detExp) S.isUnitaryLevel.isOpen
    Quotient.out Quotient.out_eq (fun q ↦ S.free (Quotient.out q)) (S.weylBesselEquiv hB) φ c i

/-- The source form with prescribed coordinates `x` takes at `Quotient.out c` the Weyl vector
whose Bessel coordinates are `x (c, ·)`. -/
@[simp]
theorem sourceFormCoords_symm_apply_rep
    (hB : ∀ v, HasSchurType (S.besselSystem v).type (diagram v) (detExp v))
    (Φ : CMType E) (x : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (c : S.Classes) :
    ((S.sourceFormCoords hB Φ).symm x).val.val (Quotient.out c) =
      (S.weylBesselEquiv hB).symm fun i ↦ x (c, i) :=
  (FramedHermitianSpace.standard E (Fin k)).algebraicModularFormsOfLevelCoordEquiv_symm_apply_rep
    (Φ.schurWeightRep k diagram detExp) S.isUnitaryLevel.isOpen
    Quotient.out Quotient.out_eq (fun q ↦ S.free (Quotient.out q)) (S.weylBesselEquiv hB) x c

/-- **Dimension of the source forms.** When every local Bessel type `(S.besselSystem v).type` has
Schur type `(diagram v, detExp v)`, the space of algebraic modular forms on `U(X₀)` of weight
`Φ.schurWeightRep k diagram detExp` and level `S.level` has dimension `S.sourceDim`. -/
theorem finrank_levelForms_schurWeightRep
    (hB : ∀ v, HasSchurType (S.besselSystem v).type (diagram v) (detExp v))
    (Φ : CMType E) :
    finrank ℂ (S.levelForms (Φ.schurWeightRep k diagram detExp)) = S.sourceDim :=
  (S.finrank_levelForms (Φ.schurWeightRep k diagram detExp)).trans
    (S.sourceDim_eq_card_mul_finrank hB).symm

end TauCeti.SecondMoment.Filling
