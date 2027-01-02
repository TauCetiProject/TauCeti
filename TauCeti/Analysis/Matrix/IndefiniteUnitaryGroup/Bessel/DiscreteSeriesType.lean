/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Average
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.DiscreteSeries.DoubledParameter
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Frame

/-!
# Bessel systems of discrete-series type

Let `G₁` be the unitary group of the split form `splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ))`
and let `p ∈ GL(BesselIndex ϱ (Fin k), ℂ)` be a sign frame carrying this form to
`Fock.signMatrix ε` (`pᴴ · J₁ · p = diag(ε)`), identifying `G₁` with `U(diag ε)` via
`Matrix.unitaryGroupOf.frameEquiv hp`.

A Bessel system `B : BesselSystem ϱ 1 μ μq b f` has **discrete-series type** `(l, diagram, detExp)`
(`TauCeti.IsDiscreteSeriesBessel`) relative to the sign frame `hp`, a measure `μU` on `U(diag ε)`,
and a measure `ν` on the Bessel subgroup `besselS` if:

1. its degree equals `DiscreteSeries.weylDimensionOfParam l`, the extended Weyl dimension at
   `λ = l / 2` (agreeing with Weyl's dimension polynomial at `λ` when the entries of `l` are
   distinct);
2. its `U(k)`-representation `B.type` has **Schur type** `(diagram, detExp)`
   (`TauCeti.HasSchurType`): after an invertible change of coordinates, its matrix representation
   is given by the transposed Schur matrix `DualWeylModule.schurRep diagram detExp` evaluated at
   `gᵀ` (written as `GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits g⁻¹)` for `g ∈ U(k)`);
3. its full Bessel function `B.full` is fixed by right convolution with the discrete-series kernel
   `z ↦ B.deg · conj (flenstedJensen ε l z)` carried from `U(diag ε)` along `frameEquiv hp`;
4. its full Bessel function is a real scalar multiple of a convergent Bessel average
   (`TauCeti.besselAverage`) of `flenstedJensenInFrame ε l hp` along `besselS` for some unit vector
   `v`.

## Main definitions

* `TauCeti.HasSchurType`: predicate that a `U(k)`-representation on `EuclideanSpace ℂ I` is
  conjugate to the transposed Schur representation of `(diagram, detExp)` at `gᵀ`.
* `TauCeti.HasSchurType.weylCoordEquiv`: linear isomorphism
  `DualWeylModule.WeylCoord N diagram ≃ₗ[ℂ] ((∀ τ, I τ) → ℂ)` for a finite family of
  `U(N τ)`-representations with Schur types `(diagram τ, detExp τ)`, intertwining `prodSchurRep`
  with right multiplication by the Kronecker product of the representation matrices.
* `TauCeti.IsDiscreteSeriesBessel`: predicate that a Bessel system has discrete-series type
  `(l, diagram, detExp)`.

## Main results

* `TauCeti.HasSchurType.card_index_eq`: the number of coordinates `#I` equals the
  number of bounded semistandard tableaux `Fintype.card (BoundedSSYT k diagram)`.
* `TauCeti.HasSchurType.exists_weylCoordEquiv`, `TauCeti.HasSchurType.weylCoordEquiv_vecMul`:
  existence and intertwining law of `weylCoordEquiv`.

## References

* Adapted from `New.Filling.IsDiscreteSeriesBessel` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Bessel/LargeFunction.lean`.
  There the sign frame is a typeclass `New.DiscreteSeries.SignFrame` and the weight of `U(k)` is
  specified by column multiplicities `kw : ℕ → ℕ`; here the sign frame and measures are explicit
  parameters and the weight is specified by a Young diagram and determinant exponent
  `(diagram, detExp)` via `TauCeti.DualWeylModule.schurRep`.
-/

public section
noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

/-- A `U(k)`-representation `π` on `EuclideanSpace ℂ I` has **Schur type** `(diagram, detExp)`
if, after an invertible change of coordinates `A`, its matrix representation is given by the
transposed Schur matrix `DualWeylModule.schurRep diagram detExp` at `gᵀ = conj(g⁻¹)`. -/
structure HasSchurType {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (π : unitaryGroup (Fin k) ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I))
    (diagram : YoungDiagram) (detExp : ℤ)
    [DecidableEq (BoundedSSYT k diagram)] : Prop where
  /-- After an invertible change of coordinates `A`, the matrix of `π` is given by the transposed
  Schur matrix of `(diagram, detExp)` at `gᵀ = conj(g⁻¹)`. -/
  exists_mul_toMatrix_eq_schurRep_transpose_mul :
    ∃ (A : Matrix (BoundedSSYT k diagram) I ℂ)
      (A' : Matrix I (BoundedSSYT k diagram) ℂ),
      A * A' = 1 ∧
      A' * A = 1 ∧
      ∀ g : unitaryGroup (Fin k) ℂ,
        A * LinearMap.toMatrix (EuclideanSpace.basisFun I ℂ).toBasis
            (EuclideanSpace.basisFun I ℂ).toBasis (π g).toLinearMap =
          (DualWeylModule.schurRep diagram detExp
            (GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits g⁻¹)) :
              Matrix (BoundedSSYT k diagram) (BoundedSSYT k diagram) ℂ)ᵀ * A

namespace HasSchurType

/-- If a `U(k)`-representation on `EuclideanSpace ℂ I` has Schur type `(diagram, detExp)`, then
the cardinality of its coordinate index set `I` equals the number of bounded semistandard tableaux
of `diagram`. -/
theorem card_index_eq {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {π : unitaryGroup (Fin k) ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)}
    {diagram : YoungDiagram} {detExp : ℤ}
    [DecidableEq (BoundedSSYT k diagram)]
    (hπ : HasSchurType π diagram detExp) :
    Fintype.card I = Fintype.card (BoundedSSYT k diagram) := by
  obtain ⟨A, A', hAA', hA'A, -⟩ := hπ.exists_mul_toMatrix_eq_schurRep_transpose_mul
  exact Matrix.square_of_invertible A' A hA'A hAA'

/-- **Existence of a product Weyl coordinate isomorphism.** Given a finite family of
`U(N τ)`-representations `π τ` on `EuclideanSpace ℂ (I τ)` with Schur types
`(diagram τ, detExp τ)`, there is a linear isomorphism
`L : DualWeylModule.WeylCoord N diagram ≃ₗ[ℂ] ((∀ τ, I τ) → ℂ)` intertwining
`DualWeylModule.prodSchurRep` at `g_τᵀ = conj(g_τ⁻¹)` with right multiplication by the Kronecker
product of the representation matrices of `π τ (g τ)`. -/
theorem exists_weylCoordEquiv {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N : Φ → ℕ} {I : Φ → Type*} [∀ τ, Fintype (I τ)] [∀ τ, DecidableEq (I τ)]
    {π : ∀ τ, unitaryGroup (Fin (N τ)) ℂ →*
      (EuclideanSpace ℂ (I τ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I τ))}
    {diagram : Φ → YoungDiagram} {detExp : Φ → ℤ}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (diagram τ))]
    (hπ : ∀ τ, HasSchurType (π τ) (diagram τ) (detExp τ)) :
    ∃ L : DualWeylModule.WeylCoord N diagram ≃ₗ[ℂ] ((∀ τ, I τ) → ℂ),
      ∀ (g : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (x : DualWeylModule.WeylCoord N diagram),
        L x ᵥ* kroneckerPi (fun τ ↦
            LinearMap.toMatrix (EuclideanSpace.basisFun (I τ) ℂ).toBasis
              (EuclideanSpace.basisFun (I τ) ℂ).toBasis (π τ (g τ)).toLinearMap) =
          L ((DualWeylModule.WeylCoord.toCoords N diagram).symm
            ((DualWeylModule.prodSchurRep (N := N) diagram detExp fun τ ↦
              GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits (g τ)⁻¹)).val *ᵥ
                x.coords)) := by
  choose A A' hAA' hA'A hA using fun τ ↦ (hπ τ).exists_mul_toMatrix_eq_schurRep_transpose_mul
  obtain ⟨M, -, hM⟩ := Matrix.exists_linearEquiv_vecMul_kroneckerPi_eq
    (ρ := fun τ (g : unitaryGroup (Fin (N τ)) ℂ) ↦
      LinearMap.toMatrix (EuclideanSpace.basisFun (I τ) ℂ).toBasis
        (EuclideanSpace.basisFun (I τ) ℂ).toBasis (π τ g).toLinearMap)
    (σ := fun τ (g : unitaryGroup (Fin (N τ)) ℂ) ↦
      (DualWeylModule.schurRep (diagram τ) (detExp τ)
        (GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits g⁻¹)) :
          Matrix (BoundedSSYT (N τ) (diagram τ)) (BoundedSSYT (N τ) (diagram τ)) ℂ)ᵀ)
    A A' hAA' hA'A hA
  refine ⟨(DualWeylModule.WeylCoord.toCoords N diagram).trans M, fun g x ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, DualWeylModule.WeylCoord.toCoords_apply,
    LinearEquiv.apply_symm_apply]
  refine (hM g x.coords).trans (congrArg M ?_)
  rw [DualWeylModule.coe_prodSchurRep_eq_kroneckerPi, ← vecMul_transpose, transpose_kroneckerPi]

/-- A chosen product Weyl coordinate isomorphism from `exists_weylCoordEquiv`, mapping
`DualWeylModule.WeylCoord N diagram` onto `(∀ τ, I τ) → ℂ`. -/
def weylCoordEquiv {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N : Φ → ℕ} {I : Φ → Type*} [∀ τ, Fintype (I τ)] [∀ τ, DecidableEq (I τ)]
    {π : ∀ τ, unitaryGroup (Fin (N τ)) ℂ →*
      (EuclideanSpace ℂ (I τ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I τ))}
    {diagram : Φ → YoungDiagram} {detExp : Φ → ℤ}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (diagram τ))]
    (hπ : ∀ τ, HasSchurType (π τ) (diagram τ) (detExp τ)) :
    DualWeylModule.WeylCoord N diagram ≃ₗ[ℂ] ((∀ τ, I τ) → ℂ) :=
  (exists_weylCoordEquiv hπ).choose

/-- `weylCoordEquiv` turns the product Schur matrix at `g_τᵀ = conj(g_τ⁻¹)` into right
multiplication by the Kronecker product of the representation matrices of `π τ (g τ)`. -/
theorem weylCoordEquiv_vecMul {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N : Φ → ℕ} {I : Φ → Type*} [∀ τ, Fintype (I τ)] [∀ τ, DecidableEq (I τ)]
    {π : ∀ τ, unitaryGroup (Fin (N τ)) ℂ →*
      (EuclideanSpace ℂ (I τ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I τ))}
    {diagram : Φ → YoungDiagram} {detExp : Φ → ℤ}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (diagram τ))]
    (hπ : ∀ τ, HasSchurType (π τ) (diagram τ) (detExp τ))
    (g : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (x : DualWeylModule.WeylCoord N diagram) :
    weylCoordEquiv hπ x ᵥ* kroneckerPi (fun τ ↦
        LinearMap.toMatrix (EuclideanSpace.basisFun (I τ) ℂ).toBasis
          (EuclideanSpace.basisFun (I τ) ℂ).toBasis (π τ (g τ)).toLinearMap) =
      weylCoordEquiv hπ ((DualWeylModule.WeylCoord.toCoords N diagram).symm
        ((DualWeylModule.prodSchurRep (N := N) diagram detExp fun τ ↦
          GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits (g τ)⁻¹)).val *ᵥ
            x.coords)) :=
  (exists_weylCoordEquiv hπ).choose_spec g x

end HasSchurType

/-- A Bessel system `B` on `G₁ = U(splitGram ϱ (middleGram 1))` has **discrete-series type**
`(l, diagram, detExp)` relative to a sign frame `hp : pᴴ J₁ p = diag(ε)`, a measure `μU` on
`U(diag ε)`, and a measure `ν` on the Bessel subgroup `besselS`: its degree equals
`DiscreteSeries.weylDimensionOfParam l` (the extended Weyl dimension at `λ = l / 2`, agreeing with
Weyl's dimension polynomial at `λ` when the entries of `l` are distinct), its `U(k)`-type has
Schur type `(diagram, detExp)`, its full function is fixed by right convolution with
`B.deg · conj (flenstedJensen ε l)`, and its full function is a real multiple of a convergent
Bessel average of `flenstedJensenInFrame ε l hp` for some unit vector `v`. -/
structure IsDiscreteSeriesBessel {ϱ k : ℕ}
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ))))]
    {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ))))}
    {b : ℝ} {f : ℕ}
    (B : BesselSystem ϱ 1 μ μq b f)
    {ε : BesselIndex ϱ (Fin k) → ℤˣ} {p : GL (BesselIndex ϱ (Fin k)) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ (Fin k)) (BesselIndex ϱ (Fin k)) ℂ) *
      splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ)) * p = Fock.signMatrix ε)
    [MeasurableSpace (unitaryGroupOf (Fock.signMatrix ε))]
    (μU : Measure (unitaryGroupOf (Fock.signMatrix ε)))
    [MeasurableSpace (besselS ϱ (middleGram (κ := Fin k) (1 : ℂ)))]
    (ν : Measure (besselS ϱ (middleGram (κ := Fin k) (1 : ℂ))))
    (l : BesselIndex ϱ (Fin k) → ℤ) (diagram : YoungDiagram) (detExp : ℤ)
    [DecidableEq B.Index] [DecidableEq (BoundedSSYT k diagram)] : Prop where
  /-- The degree of `B` equals `DiscreteSeries.weylDimensionOfParam l`, the extended Weyl dimension
  at `λ = l / 2` (agreeing with Weyl's dimension polynomial at `λ` when the entries of `l` are
  distinct). -/
  deg_eq : B.deg = (DiscreteSeries.weylDimensionOfParam l : ℝ)
  /-- The `U(k)`-representation `B.type` on the values has Schur type `(diagram, detExp)`. -/
  hasSchurType : HasSchurType B.type diagram detExp
  /-- The full Bessel function is fixed by right convolution with
  `B.deg · conj (flenstedJensen ε l)` transported from `U(diag ε)` along `frameEquiv hp`. -/
  integral_deg_mul_conj_flenstedJensen_mul_full
      (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ))))
      (i : B.Index) :
    ∫ z : unitaryGroupOf (Fock.signMatrix ε),
        (B.deg : ℂ) * conj (DiscreteSeries.flenstedJensen ε l
          ((z : GL (BesselIndex ϱ (Fin k)) ℂ) :
            Matrix (BesselIndex ϱ (Fin k)) (BesselIndex ϱ (Fin k)) ℂ)) *
        B.full (y * (unitaryGroupOf.frameEquiv hp).symm z) i ∂μU =
      B.full y i
  /-- The full Bessel function is a real multiple of a convergent Bessel average of
  `flenstedJensenInFrame ε l hp` along `besselS` for some unit vector `v`. -/
  exists_full_eq_smul_besselAverage :
    ∃ (c : ℝ) (x : unitaryGroupOf (splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ))))
      (v : EuclideanSpace ℂ B.Index),
      ‖v‖ = 1 ∧
      ∀ y : unitaryGroupOf (splitGram ϱ (middleGram (κ := Fin k) (1 : ℂ))),
        Integrable (fun s : besselS ϱ (middleGram (κ := Fin k) (1 : ℂ)) ↦
          DiscreteSeries.flenstedJensenInFrame ε l hp (x⁻¹ * s.val * y) •
            besselSRepresentation B.type s⁻¹ v) ν ∧
        B.full y = c • besselAverage ν (besselS ϱ (middleGram (κ := Fin k) (1 : ℂ))).subtype
          (besselSRepresentation B.type) (DiscreteSeries.flenstedJensenInFrame ε l hp) v x y

end TauCeti
