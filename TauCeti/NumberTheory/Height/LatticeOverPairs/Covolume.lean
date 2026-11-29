/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
public import TauCeti.NumberTheory.Height.IndexOverPairs
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Basic
import TauCeti.NumberTheory.Height.FamilyOverPairs.IndexGram
import TauCeti.NumberTheory.Height.FamilyOverPairs.TwistedCovolume
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Index and covolume of a twisted lattice

Complete the given family to a basis and choose a twist at each prime-adic embedding. Integral
changes of basis at an embedding and its complex-conjugate embedding bound the height of the
completed Gram determinant after twisting and scaling. The height of the determinant ratio
then permits the product formula to compare this finite-place bound to the untwisted covolume.

The comparison follows `New.TwistedLattice.covolume_add_index_nonneg` in
`New/Reduction/Lattices/TwistedLattice.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open Matrix TauCeti.PrimePadicIso
open scoped ComplexOrder

namespace TauCeti.TwistedLattice

variable {T C V I J : Type*} [One T] [Fintype C]
variable {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]

section Coordinates

variable [AddCommMonoid V] [Module ℂ V] (L : TwistedLattice S C V)

/-- The columns of the coordinate matrix are the coordinates of the distinguished lifts. -/
noncomputable def coordMatrix (y : I → V) : Matrix C I ℂ :=
  Matrix.of fun i j ↦ L.coord (L.lift 1 (y j)) i

/-- An entry of the distinguished-lift coordinate matrix. -/
@[simp] theorem coordMatrix_apply (y : I → V) (i : C) (j : I) :
    L.coordMatrix y i j = L.coord (L.lift 1 (y j)) i := (rfl)

/-- A column gives the coordinates of the corresponding distinguished lift. -/
@[simp] theorem coordMatrix_col (y : I → V) (j : I) :
    (L.coordMatrix y).col j = L.coord (L.lift 1 (y j)) := by
  funext i
  simp [Matrix.col]

/-- Concatenating families concatenates their coordinate matrices. -/
@[simp] theorem coordMatrix_sumElim (y : I → V) (z : J → V) :
    L.coordMatrix (Sum.elim y z) = fromCols (L.coordMatrix y) (L.coordMatrix z) := by
  ext i (j | j) <;> simp

/-- The Gram matrix of the distinguished lifts uses the rational coordinate pairing. -/
theorem gram_lift_eq_conjTranspose_mul_mul (y : I → V) :
    Matrix.gram ℂ (L.lift 1 ∘ y) =
      (L.coordMatrix y)ᴴ * L.gram.map (algebraMap ℚ ℂ) * L.coordMatrix y := by
  ext i j
  simp only [gram_apply, Function.comp_apply, L.inner_eq_dotProduct, conjTranspose_mul_mul_apply,
    coordMatrix_col]

/-- A diagonal entry of the conjugated Gram matrix has norm equal to the conjugated squared
length of the corresponding vector. -/
theorem norm_conjTranspose_map_coordMatrix_mul_mul_apply_diag (y : I → V) (σ : ℂ ≃+* ℂ) (j : I) :
    ‖(((L.coordMatrix y).map σ)ᴴ * L.gram.map (algebraMap ℚ ℂ) * (L.coordMatrix y).map σ) j j‖ =
      L.normSqAt σ (y j) := by
  let A := (L.coordMatrix y).map σ
  have hv : A.col j = fun i ↦ σ (L.coord (L.lift 1 (y j)) i) := by
    funext i
    simp [A, Matrix.col]
  rw [conjTranspose_mul_mul_apply, L.normSqAt_def, ← hv]
  simpa only [Complex.ofReal_re] using congrArg Complex.re
    (Complex.norm_of_nonneg' (L.posDef_gram.posSemidef.dotProduct_mulVec_nonneg (A.col j)))

end Coordinates

/-- The logarithmic squared covolume budget plus twice the index budget of the first block of a
basis is bounded below by minus its completion and twist costs. For each prime-adic embedding `ι`,
only the chosen twist `ξ ι` needs to make the scaled auxiliary vectors integral at both `ι`
and its conjugate. The two height budgets bound the inverse squared scale and the ratio of
squared norm determinants of the distinguished and chosen lifts. -/
theorem covolume_add_two_mul_index_nonneg [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype I] [DecidableEq I] [Fintype J]
    (L : TwistedLattice S C V) (b : Module.Basis (I ⊕ J) ℂ V) (ξ : PrimePadicIso → T)
    (γ : PrimePadicIso → ℂˣ) (hξ : ∀ ι, L.allowed (ξ ι) ι.primeIndex)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (ξ ι)))
    {c δ denom volume : ℝ} {short : J → ℝ}
    (hc : (L.coordMatrix fun i ↦ b (.inl i)).CovolumeLE L.gram c)
    (hindex : PrimePadicIso.IndexLe L.integralVectors (fun i ↦ b (.inl i)) δ)
    (hshort : ∀ (σ : ℂ ≃+* ℂ) j, L.normSqAt σ (b (.inr j)) ≤ Real.exp (short j))
    (haux : ∀ ι j,
      (γ ι : ℂ) • L.lift (ξ ι) (b (.inr j)) ∈ L.integral (ξ ι) ι.conj (by simpa using hξ ι) ∧
      (γ ι : ℂ) • L.lift (ξ ι) (b (.inr j)) ∈ L.integral (ξ ι) ι (hξ ι))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦ (↑((L.lift 1).normDet ^ 2 / (L.lift (ξ ι)).normDet ^ 2 : ℝ) : ℂ))
      volume) :
    0 ≤ c + 2 * δ + (∑ j, short j) + Fintype.card J * denom + volume := by
  classical
  let y : I → V := fun i ↦ b (.inl i)
  let z : J → V := fun j ↦ b (.inr j)
  have hb : Sum.elim y z = b := by
    funext i
    cases i <;> rfl
  have hcoord := L.gram_lift_eq_conjTranspose_mul_mul (Sum.elim y z)
  rw [L.coordMatrix_sumElim, hb] at hcoord
  refine (L.lift 1).covolumeBudget_add_nonneg_of_heightLe_scaled_det_gram b
    (fun ι ↦ L.lift (ξ ι)) γ href hinj (G := L.gram) L.posDef_gram.posSemidef
    (A := L.coordMatrix y) (B := L.coordMatrix z) hcoord hc
    (fun σ j ↦ (L.norm_conjTranspose_map_coordMatrix_mul_mul_apply_diag z σ j).trans_le
      (hshort σ j)) ?_ hdenom hvolume
  -- Apply the index estimate with the two preimages of the chosen integral submodules.
  have hscaled := hindex.heightLe_scaled_det_gram z (fun ι ↦ L.lift (ξ ι)) (fun ι ↦ (γ ι : ℂ))
    (L₁ := fun ι ↦ L.lift (ξ ι) ⁻¹' ↑(L.integral (ξ ι) ι.conj (by simpa using hξ ι)))
    (L₂ := fun ι ↦ L.lift (ξ ι) ⁻¹' ↑(L.integral (ξ ι) ι (hξ ι)))
    (fun ι u hu ↦ (L.mem_integralVectors_iff ι.conj).mp
      (by
        suffices u ∈ (L.integralVectors ι.conj : Set V) from this
        rw [PrimePadicIso.conj_def]
        exact hu) (ξ ι) (by simpa using hξ ι))
    (fun ι _ hv ↦ (L.mem_integralVectors_iff ι).mp hv (ξ ι) (hξ ι))
    (fun ι j ↦ by simpa only [Set.mem_preimage, SetLike.mem_coe, map_smul] using (haux ι j).1)
    (fun ι j ↦ by simpa only [Set.mem_preimage, SetLike.mem_coe, map_smul] using (haux ι j).2)
    (fun ι _ _ hu hv ↦ L.norm_iso_inner_le_one (ξ ι) ι (hξ ι) hu hv)
  have hcomp (ι : PrimePadicIso) :
      Sum.elim (fun i ↦ L.lift (ξ ι) (b (.inl i))) (fun j ↦ L.lift (ξ ι) (z j)) =
        L.lift (ξ ι) ∘ b := by
    funext i
    cases i <;> rfl
  simpa only [hcomp] using hscaled

end TauCeti.TwistedLattice
