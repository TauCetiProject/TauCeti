/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct.FrameStabilizer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalFramePeriod
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary.SinglePlace
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# The adelic stabilizer of a rational frame

Let `V` be a framed Hermitian space with adelic frame `x_V`, and `X` a rational matrix of columns.
The points of `G(s)` that fix the adelic coordinates `x_V⁻¹ X` form a closed subgroup, which
contains the rational stabilizer of `X`. Integrals over the quotient of `G(s)` by the rational
stabilizer can therefore be computed in stages through it. An element of the unitary group `U(s)` of
the Fock model, placed at one infinite place `w`, lies in the adelic stabilizer exactly when it
fixes the coordinates of `X` at `w`.

## Main definitions

* `TauCeti.FramedHermitianSpace.adelicFrameStabilizer X`: the stabilizer of `x_V⁻¹ X` in `G(s)`.

## Main results

* `TauCeti.FramedHermitianSpace.isClosed_adelicFrameStabilizer`: it is closed.
* `TauCeti.FramedHermitianSpace.rationalFrameStabilizer_le_adelicFrameStabilizer`: it contains the
  rational stabilizer.
* `TauCeti.FramedHermitianSpace.ofFockUnitaryAt_mem_adelicFrameStabilizer_iff`: its elements
  concentrated at one infinite place.
* `TauCeti.FramedHermitianSpace.exists_compactFrameStabilizer_hom_adelicFrameStabilizer`: the
  compact stabilizer of a frame `u X_w` at the place `w`, conjugated by `u`, maps continuously to
  the adelic stabilizer of `X`.
* `TauCeti.FramedHermitianSpace.conjTranspose_mul_signMatrix_mul_map_rationalFrameCoords_fst`: the
  Gram matrix of the coordinates of `X` at an infinite place is the image of that of `X`.

## Attribution

The subgroup, its closedness and the inclusion of the rational stabilizer are adapted from steps of
the proof of `New.Exchange.centreCoeff_eq_zero_of_not_representedBy`, and the elements concentrated
at one infinite place from `New.Exchange.integral_theta_pairWeil_stabilizer_eq_zero`, in
`src/New/Determinant/Exchange/NegativeIndices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix MulAction NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing MatrixGroups

namespace TauCeti.FramedHermitianSpace

universe u

variable {E : Type u} {ι b : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The coordinates of a rational matrix `X` at the infinite place `w`, read through `Φ_w`, have
Gram matrix `Φ_w(Xᴴ J X)` for the form `diag(s)`. -/
theorem conjTranspose_mul_signMatrix_mul_map_rationalFrameCoords_fst (Φ : CMType E)
    (w : InfinitePlace E) (X : Matrix ι b E) :
    ((V.rationalFrameCoords X).1.map (Φ.infiniteAdeleToComplex w))ᴴ * Fock.signMatrix s *
        (V.rationalFrameCoords X).1.map (Φ.infiniteAdeleToComplex w) =
      (Xᴴ * V.gram * X).map (Φ.embedding w) := by
  have h_sign : Fock.signMatrix s = (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)).map
      (Φ.infiniteAdeleToComplex w) := by
    simp [Fock.signMatrix_eq_diagonal, diagonal_map]
  rw [h_sign, conjTranspose_map_mul_mul (Φ.infiniteAdeleToComplex_star w), rationalFrameCoords_fst,
    conjTranspose_inv_mul_mul_mul_inv_mul V.star_mul_gram_mul_fst,
    conjTranspose_map_mul_mul algebraMap_star_comm, Matrix.map_map]
  exact congrArg _ (funext (Φ.infiniteAdeleToComplex_algebraMap w))

/-- The stabilizer in the adelic unitary group of the adelic coordinates `x_V⁻¹ X` of a rational
matrix of columns `X`. -/
noncomputable def adelicFrameStabilizer (X : Matrix ι b E) : Subgroup (adelicUnitaryGroup E s) :=
  ((stabilizer (GL ι (InfiniteAdeleRing E)) (V.rationalFrameCoords X).1).prod
    (stabilizer (GL ι 𝔸ᶠ[E]) (V.rationalFrameCoords X).2)).subgroupOf (adelicUnitaryGroup E s)

/-- A point of the adelic unitary group lies in the adelic stabilizer of `X` exactly when its
archimedean and its finite component fix the coordinates of `X`. -/
theorem mem_adelicFrameStabilizer_iff {X : Matrix ι b E} {h : adelicUnitaryGroup E s} :
    h ∈ V.adelicFrameStabilizer X ↔
      (h.val.1 : Matrix ι ι _) * (V.rationalFrameCoords X).1 = (V.rationalFrameCoords X).1 ∧
        (h.val.2 : Matrix ι ι _) * (V.rationalFrameCoords X).2 = (V.rationalFrameCoords X).2 := by
  simp only [adelicFrameStabilizer, Subgroup.mem_subgroupOf, Subgroup.mem_prod,
    mem_stabilizer_iff, GeneralLinearGroup.smul_def]

/-- The adelic stabilizer of a rational matrix of columns is closed. -/
theorem isClosed_adelicFrameStabilizer (X : Matrix ι b E) :
    IsClosed (V.adelicFrameStabilizer X : Set (adelicUnitaryGroup E s)) := by
  simp only [← SetLike.setOfPred_mem_eq, mem_adelicFrameStabilizer_iff]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- The rational stabilizer of a matrix of columns lies in its adelic stabilizer. -/
theorem rationalFrameStabilizer_le_adelicFrameStabilizer (X : Matrix ι b E) :
    V.rationalFrameStabilizer X ≤ V.adelicFrameStabilizer X := by
  intro h hh
  obtain ⟨δ, hδ, rfl⟩ := (V.mem_rationalFrameStabilizer_iff X h).1 hh
  rw [Subgroup.smul_def, GeneralLinearGroup.smul_def] at hδ
  -- In each component the point is `x⁻¹ δ x`, which fixes `x⁻¹ X` since `δ` fixes `X`.
  have key {R : Type u} [CommRing R] [Algebra E R] (x : GL ι R) :
      ((x⁻¹ * GeneralLinearGroup.map (algebraMap E R) δ * x : GL ι R) : Matrix ι ι R) *
        ((x : Matrix ι ι R)⁻¹ * X.map (algebraMap E R)) =
      (x : Matrix ι ι R)⁻¹ * X.map (algebraMap E R) := by
    conv_rhs => rw [← hδ, Matrix.map_mul]
    simp only [← coe_units_inv, Units.val_mul, Matrix.mul_assoc, GeneralLinearGroup.val_map_apply]
    rw [← Matrix.mul_assoc (x : Matrix ι ι R), ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
  rw [mem_adelicFrameStabilizer_iff, coe_rationalEmbedding, rationalFrameCoords_fst,
    rationalFrameCoords_snd]
  exact ⟨key _, key _⟩

/-- An element `g` of the unitary group of the Fock model, placed at the infinite place `w`, lies in
the adelic stabilizer of `X` exactly when it fixes the coordinates of `X` at `w`, read through
`Φ_w`. -/
theorem ofFockUnitaryAt_mem_adelicFrameStabilizer_iff [DecidableEq (InfinitePlace E)]
    (Φ : CMType E) (w : InfinitePlace E) (g : Fock.unitaryGroup s) (X : Matrix ι b E) :
    adelicUnitaryGroup.ofFockUnitaryAt Φ w s g ∈ V.adelicFrameStabilizer X ↔
      ((g : GL ι ℂ) : Matrix ι ι ℂ) *
          (V.rationalFrameCoords X).1.map (Φ.infiniteAdeleToComplex w) =
        (V.rationalFrameCoords X).1.map (Φ.infiniteAdeleToComplex w) := by
  have h_map (w' : InfinitePlace E) :
      ((adelicUnitaryGroup.ofFockUnitaryAt Φ w s g).val.1 : Matrix ι ι _).map
          (Φ.infiniteAdeleToComplex w') =
        (((Pi.mulSingle w g : InfinitePlace E → Fock.unitaryGroup s) w' : GL ι ℂ) :
          Matrix ι ι ℂ) := by
    rw [← adelicUnitaryGroup.fockUnitaryAt_infinitePart_ofFockUnitaryAt Φ w w' g,
      coe_fockUnitaryAt, Φ.coe_unitaryAt, adelicUnitaryGroup.coe_infinitePart]
  have h_fin : (adelicUnitaryGroup.ofFockUnitaryAt Φ w s g).val.2 = 1 := by
    rw [← adelicUnitaryGroup.coe_finitePart, adelicUnitaryGroup.finitePart_ofFockUnitaryAt,
      Subgroup.coe_one]
  simp only [mem_adelicFrameStabilizer_iff, h_fin, Units.val_one, Matrix.one_mul, and_true]
  refine ⟨fun h ↦ ?_, fun h ↦ Φ.ext_map_infiniteAdeleToComplex fun w' ↦ ?_⟩
  · simpa only [Matrix.map_mul, h_map, Pi.mulSingle_eq_same] using
      congrArg (Matrix.map · (Φ.infiniteAdeleToComplex w)) h
  · rw [Matrix.map_mul, h_map]
    obtain rfl | hw := eq_or_ne w' w
    · rwa [Pi.mulSingle_eq_same]
    · simp [Pi.mulSingle_eq_of_ne hw]

/-- Let `u ∈ U(s)`, and let `X_w` be the coordinates of `X` at the infinite place `w`, read through
`Φ_w`. If `k` lies in the compact stabilizer of `u X_w`, then `u⁻¹ k u`, placed at `w`, lies in the
adelic stabilizer of `X`, and this is a continuous homomorphism in `k`. -/
theorem exists_compactFrameStabilizer_hom_adelicFrameStabilizer [DecidableEq (InfinitePlace E)]
    (Φ : CMType E) (w : InfinitePlace E) (u : Fock.unitaryGroup s) (X : Matrix ι b E) :
    ∃ t : Fock.compactFrameStabilizer s (((u : GL ι ℂ) : Matrix ι ι ℂ) *
        (V.rationalFrameCoords X).1.map (Φ.infiniteAdeleToComplex w)) →ₜ*
          V.adelicFrameStabilizer X,
      ∀ k, (t k : adelicUnitaryGroup E s) = (adelicUnitaryGroup.ofFockUnitaryAt Φ w s u)⁻¹ *
        adelicUnitaryGroup.ofFockUnitaryAt Φ w s k *
          adelicUnitaryGroup.ofFockUnitaryAt Φ w s u := by
  let i := adelicUnitaryGroup.ofFockUnitaryAt Φ w s
  have h_mem (k : Fock.compactFrameStabilizer s (((u : GL ι ℂ) : Matrix ι ι ℂ) *
      (V.rationalFrameCoords X).1.map (Φ.infiniteAdeleToComplex w))) :
      (i u)⁻¹ * i k * i u ∈ V.adelicFrameStabilizer X := by
    rw [← map_inv, ← map_mul, ← map_mul]
    refine (V.ofFockUnitaryAt_mem_adelicFrameStabilizer_iff Φ w _ X).2 ?_
    have hk := (Fock.mem_compactFrameStabilizer_iff.1 k.prop).2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mul_assoc]
    rw [hk, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  exact ⟨{ toFun := fun k ↦ ⟨(i u)⁻¹ * i k * i u, h_mem k⟩
           map_one' := Subtype.ext (by simp)
           map_mul' := fun k l ↦ Subtype.ext (by simp [mul_assoc])
           continuous_toFun := by fun_prop }, fun _ ↦ rfl⟩

end TauCeti.FramedHermitianSpace
