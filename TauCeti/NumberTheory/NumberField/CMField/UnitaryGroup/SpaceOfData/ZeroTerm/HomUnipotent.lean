/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.UnipotentPhase

/-!
# The translated lift in the unipotent action on matrix slices

In the mixed model of Hom(V, T), the lift of a matrix X is X times the projection onto the
isotropic frame. Moving a unipotent element across the Heisenberg operator multiplies this
lift on the right by the unipotent matrix. The remaining calculation in the zero term is
`TauCeti.IsotropicSplitting.homSlice_zero_dataHeisenbergRep_unipotent`. It evaluates the
translated lift using `TauCeti.IsotropicSplitting.homSlice_dataHeisenbergRep` and
`TauCeti.IsotropicSplitting.map_trace_unipotent_slice`. Invariance of the zero term under
the pair Weil action is a separate step.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

private theorem star_vec_dotProduct_diagonal_mulVec {R : Type*} [CommRing R] [StarRing R]
    (a : n' → R)
    (x y : Matrix n' p R) :
    star (vec yᵀ) ⬝ᵥ diagonal (fun i : n' × p ↦ a i.1) *ᵥ vec xᵀ =
      (yᴴ * diagonal a * x).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, Matrix.trace, diag_apply, mulVec_diagonal,
    Pi.star_apply]
  simp_rw [show ∀ i, (yᴴ * diagonal a * x) i i = ∑ j, (yᴴ * diagonal a) i j * x j i from
    fun _ ↦ Matrix.mul_apply, Matrix.mul_diagonal, mul_assoc]
  rw [Finset.sum_comm]
  rfl

open GlobalNumberFields

omit [IsCMField E] [NumberField E] in
private theorem algebraMap_div_two [NeZero (2 : E)] {R : Type*} [CommRing R] [Algebra E R]
    [Invertible (2 : R)]
    (a : E) :
    algebraMap E R (a / 2) = algebraMap E R a * ⅟(2 : R) := by
  rw [div_eq_mul_inv, map_mul]
  congr 1
  symm
  apply invOf_eq_right_inv
  rw [← map_ofNat (algebraMap E R) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]

private theorem adelicHeisenbergDatum_matrix_trace (s' : n' → ℤˣ)
    (X Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicHeisenbergDatum (n' × p) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' 1)
        (adelicUncurry E n' p X) (adelicUncurry E n' p Z) =
      (infiniteAdeleAddChar E (algebraMap E _ W.j * ⅟2 * (Z.1ᴴ *
        diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1).trace) : ℂ) *
      (finiteAdeleAddChar E (algebraMap E _ W.j * ⅟2 * (Z.2ᴴ * X.2).trace) : ℂ) := by
  have hi := star_vec_dotProduct_diagonal_mulVec
    (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) X.1 Z.1
  have hf := star_vec_dotProduct_diagonal_mulVec
    (fun _ ↦ 1) X.2 Z.2
  simp only [diagonal_one, one_mulVec, Matrix.mul_one] at hf
  have hs (i : n' × p) : pairSigns s' 1 i = s' i.1 := by
    obtain ⟨r, t⟩ := i
    simp [pairSigns_apply]
  simp only [adelicHeisenbergDatum_apply, adelicUncurry_apply, hs, hi, hf, algebraMap_div_two]

include hθ hθ₀ in
/-- At the zero matrix, the Heisenberg translate by the lift of `X` multiplied on the right
by the unipotent `n(c,b)` has slice equal to the slice at `X` translated on the core by
`X cᴴ ε₀` and scaled by the character of `tr(b Xᴴ ε′ X) / 2`. The two character factors
are the infinite and finite parts of the adelic character. -/
theorem homSlice_zero_dataHeisenbergRep_unipotent
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    let hj : star ((Units.mk0 W.j W.j_ne_zero : Eˣ) : E) = -(Units.mk0 W.j W.j_ne_zero : Eˣ) :=
      W.star_j
    let g := ((D.infiniteSplitting.unipotent
        (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.1 b.1 : GL n (InfiniteAdeleRing E)),
      (D.finiteSplitting.unipotent
        (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 b.2 : GL n 𝔸ᶠ[E]))
    let Y := (X.1 * D.infiniteSplitting.kCoord * (g.1 : Matrix n n _),
      X.2 * D.finiteSplitting.kCoord * (g.2 : Matrix n n _))
    D.homSlice T W μ θ θ₀ 0
        (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n Y) f) =
      ((infiniteAdeleAddChar E (⅟2 * (b.1 * (X.1ᴴ *
        diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1)).trace) : ℂ) *
      (finiteAdeleAddChar E (⅟2 * (b.2 * (X.2ᴴ * X.2)).trace) : ℂ)) •
      W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
        (X.1 * c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)), X.2 * c.2ᴴ))
        (D.homSlice T W μ θ θ₀ X f) := by
  intro hj g Y
  have hk : (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k) = X := by
    simp only [Y, g, Matrix.mul_assoc,
      unipotent_mul_k, kCoord_mul_k, Matrix.mul_one, Prod.mk.eta]
  have hi : (Y.1 * D.infiniteSplitting.ι, Y.2 * D.finiteSplitting.ι) =
      (X.1 * c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)), X.2 * c.2ᴴ) := by
    simp only [Y, g, Matrix.mul_assoc,
      unipotent_mul_ι, Matrix.mul_add, kCoord_mul_ι, kCoord_mul_k_mul,
      Matrix.mul_one, zero_add]
  rw [D.homSlice_dataHeisenbergRep T W μ hθ hθ₀, hk, hi, zero_add, zero_add]
  refine congrArg₂ (fun (z : ℂ) v ↦ z • v) ?_ rfl
  rw [adelicHeisenbergDatum_matrix_trace]
  have hB : (diagonal fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)).IsHermitian := by
    simp [IsHermitian, diagonal_conjTranspose]
  have h₁ := D.infiniteSplitting.map_trace_unipotent_slice
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (infiniteAdeleAddChar E)
    infiniteAdeleAddChar_star hB X.1 c.1 b.1
  have h₂ := D.finiteSplitting.map_trace_unipotent_slice
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (finiteAdeleAddChar E)
    finiteAdeleAddChar_star (isHermitian_one) X.2 c.2 b.2
  dsimp only at h₁ h₂
  rw [show X.1 * D.infiniteSplitting.kCoord * (g.1 : Matrix n n _) *
    D.infiniteSplitting.k = X.1 from congrArg Prod.fst hk] at h₁
  rw [show X.2 * D.finiteSplitting.kCoord * (g.2 : Matrix n n _) *
    D.finiteSplitting.k = X.2 from congrArg Prod.snd hk] at h₂
  simp only [Matrix.mul_one] at h₂
  exact congrArg₂ (· * ·) (congrArg (fun z : Circle ↦ (z : ℂ)) h₁)
    (congrArg (fun z : Circle ↦ (z : ℂ)) h₂)

end IsotropicSplitting

end TauCeti
