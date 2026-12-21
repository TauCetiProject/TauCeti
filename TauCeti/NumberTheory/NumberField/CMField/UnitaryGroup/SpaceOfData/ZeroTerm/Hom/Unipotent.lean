/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
import TauCeti.Algebra.Ring.Invertible
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.UnipotentPhase

/-!
# The unipotent law of the matrix slices of `Hom(V, T)`

In the mixed model of Hom(V, T), the lift of a matrix X is X times the coordinate map
along the isotropic frame. Moving a unipotent element across the Heisenberg operator multiplies this
lift on the right by the unipotent matrix.
`TauCeti.IsotropicSplitting.homSlice_zero_dataHeisenbergRep_unipotent` evaluates the zero slice of
the translated lift using `TauCeti.IsotropicSplitting.homSlice_dataHeisenbergRep` and
`TauCeti.IsotropicSplitting.map_trace_unipotent_slice`.
`TauCeti.IsotropicSplitting.homSlice_pairWeilRep_adelicUnipotent` combines it with the invariance
of the zero term under the unipotent elements to give the unipotent law of the matrix slices,
`(ω_{a,b}(n(c, z), 1) f)[X] = ψ(½ tr(z X* ε′ X)) · ϱ(X c* ε₀) f[X]`.
`TauCeti.adelicHeisenbergDatum_adelicUncurry_mul_eq_one` shows that the phase of these Heisenberg
translates is trivial along a direction `X` with `X* ε′ X = 0`.

This is `New.Space.Splitting.homSlice_radicalElement` in `src/Lib/Weil/DualPair/MixedModel.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The trivial phase along isotropic
directions is used for the periodicity of the terms in `New.Exchange.hasSum_constTermAt` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of the same repository and commit.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

section Phase

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n₀ n' p : Type*} [Fintype n₀]
  [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p] {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ}

omit [DecidableEq n₀] [DecidableEq n'] in
/-- If `X* P X = 0`, then `tr((X b)ᵀ* Q (X a)ᵀ Pᵀ) = 0`: transposing and cycling the trace
exposes the factor `X* P X`. -/
private theorem trace_conjTranspose_transpose_mul_eq_zero {R : Type*} [CommRing R] [StarRing R]
    {X : Matrix n' p R} {P : Matrix n' n' R} (hX : Xᴴ * P * X = 0) (Q : Matrix n₀ n₀ R)
    (a b : Matrix p n₀ R) : ((X * b)ᵀᴴ * (Q * (X * a)ᵀ * Pᵀ)).trace = 0 := by
  have h : ((X * b)ᵀᴴ * (Q * (X * a)ᵀ * Pᵀ)).trace = (Xᴴ * P * X * a * Qᵀ * bᴴ).trace := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.trace_transpose]
    simp only [transpose_mul, transpose_transpose, conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Xᴴ]
    simp only [Matrix.mul_assoc]
  rw [h, hX, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, trace_zero]

/-- The adelic Heisenberg datum of the signs `(i, k) ↦ s′_i s₀_k` is trivial on two adelic
`n′ × n₀` matrices `X a` and `X b` through a common adelic `n′ × p` matrix `X` with
`X* diag(s′) X = 0` at the infinite places and `X* X = 0` at the finite places. -/
theorem adelicHeisenbergDatum_adelicUncurry_mul_eq_one (t : E) (ht : t ∈ skewAdjoint E)
    {X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]}
    (hX₁ : X.1ᴴ * diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1 = 0)
    (hX₂ : X.2ᴴ * X.2 = 0) (a b : Matrix p n₀ (InfiniteAdeleRing E) × Matrix p n₀ 𝔸ᶠ[E]) :
    adelicHeisenbergDatum (n' × n₀) t ht (pairSigns s' s₀)
      (adelicUncurry E n' n₀ (X.1 * a.1, X.2 * a.2))
      (adelicUncurry E n' n₀ (X.1 * b.1, X.2 * b.2)) = 1 := by
  rw [adelicHeisenbergDatum_apply, adelicUncurry_apply, adelicUncurry_apply, diagonal_pairSigns]
  simp only [kronecker_mulVec_vec, star_vec_dotProduct_vec]
  have h₁ : ((X.1 * b.1)ᵀᴴ * ((diagonal fun c ↦ ((s₀ c : ℤ) : InfiniteAdeleRing E)) *
      (X.1 * a.1)ᵀ * (diagonal fun r ↦ ((s' r : ℤ) : InfiniteAdeleRing E))ᵀ)).trace = 0 :=
    trace_conjTranspose_transpose_mul_eq_zero hX₁ _ a.1 b.1
  have h₂ : ((X.2 * b.2)ᵀᴴ * (X.2 * a.2)ᵀ).trace = 0 := by
    have h := trace_conjTranspose_transpose_mul_eq_zero (X := X.2) (P := 1)
      (by rwa [Matrix.mul_one]) 1 a.2 b.2
    rwa [Matrix.one_mul, transpose_one, Matrix.mul_one] at h
  rw [h₁, h₂, mul_zero, mul_zero,
    AddChar.map_zero_eq_one, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]

end Phase

namespace IsotropicSplitting

open GlobalNumberFields ReproducingModel WeilData FramedHermitianSpace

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

private theorem adelicHeisenbergDatum_matrix_trace (s' : n' → ℤˣ)
    (X Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicHeisenbergDatum (n' × p) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' 1)
        (adelicUncurry E n' p X) (adelicUncurry E n' p Z) =
      (infiniteAdeleAddChar E (algebraMap E _ W.j * ⅟2 * (Z.1ᴴ *
        diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1).trace) : ℂ) *
      (finiteAdeleAddChar E (algebraMap E _ W.j * ⅟2 * (Z.2ᴴ * X.2).trace) : ℂ) := by
  have hi := invOf_eq_right_inv (two_mul_map_invOf_two (algebraMap E (InfiniteAdeleRing E)))
  have hf := invOf_eq_right_inv (two_mul_map_invOf_two (algebraMap E 𝔸ᶠ[E]))
  rw [adelicHeisenbergDatum_apply, adelicUncurry_apply, adelicUncurry_apply, diagonal_pairSigns]
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, kronecker_mulVec_vec,
    Matrix.one_mul, star_vec_dotProduct_vec, div_eq_mul_inv, map_mul, hi, hf, invOf_eq_inv]
  rw [← Matrix.trace_transpose (Z.1ᵀᴴ * _), ← Matrix.trace_transpose (Z.2ᵀᴴ * _)]
  simp only [transpose_mul, transpose_transpose, transpose_conjTranspose,
    ← conjTranspose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ X.1 Z.1ᴴ, Matrix.trace_mul_comm _ Z.1ᴴ,
    Matrix.trace_mul_comm _ Z.2ᴴ]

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
    let g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E] :=
      D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c b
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
  intro g Y
  have hj : star ((Units.mk0 W.j W.j_ne_zero : Eˣ) : E) = -(Units.mk0 W.j W.j_ne_zero : Eˣ) :=
    W.star_j
  have hk : (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k) = X := by
    simp only [Y, g, D.adelicUnipotent_fst hj c b, D.adelicUnipotent_snd hj c b,
      Matrix.mul_assoc,
      unipotent_mul_k, kCoord_mul_k, Matrix.mul_one, Prod.mk.eta]
  have hi : (Y.1 * D.infiniteSplitting.ι, Y.2 * D.finiteSplitting.ι) =
      (X.1 * c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)), X.2 * c.2ᴴ) := by
    simp only [Y, g, D.adelicUnipotent_fst hj c b, D.adelicUnipotent_snd hj c b,
      Matrix.mul_assoc,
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
  simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0] at h₁ h₂
  rw [← D.adelicUnipotent_fst hj c b] at h₁
  rw [← D.adelicUnipotent_snd hj c b] at h₂
  rw [show X.1 * D.infiniteSplitting.kCoord * (g.1 : Matrix n n _) *
    D.infiniteSplitting.k = X.1 from congrArg Prod.fst hk] at h₁
  rw [show X.2 * D.finiteSplitting.kCoord * (g.2 : Matrix n n _) *
    D.finiteSplitting.k = X.2 from congrArg Prod.snd hk] at h₂
  simp only [Matrix.mul_one] at h₂
  exact congrArg₂ (· * ·) (congrArg (fun z : Circle ↦ (z : ℂ)) h₁)
    (congrArg (fun z : Circle ↦ (z : ℂ)) h₂)

section PairAction

open HeckeCharacter

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (a b : normOneAutomorphicCharacters E)

include hθ hθ₀ in
/-- **The unipotent law of the matrix slices of `Hom(V, T)`**: for the adelic unipotent element
`n(c, z)` of `D` for the unit `j` of the Weil data,
`(ω_{a,b}(n(c, z), 1) f)[X] = ψ(½ tr(z X* ε′ X)) · ϱ(X c* ε₀) f[X]`, where `ψ` is the standard
character `ψ_∞ ψ_f` of the adeles, `ε′ = diag(s′)` and `ε₀ = diag(s₀)` at the infinite places and
`ε′ = ε₀ = 1` at the finite places. Here `θ` is invariant under the rational vectors of
`Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a finite right-invariant measure on its
core quotient, `μ` is a right-invariant measure on `𝔸^{n′ × p} / E^{n′ × p}` and `E` contains
primitive fourth and seventh roots of unity. -/
theorem homSlice_pairWeilRep_adelicUnipotent
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s' a b h₄ h₇
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c z, 1) f) =
      ((infiniteAdeleAddChar E (⅟2 * (z.1 * (X.1ᴴ *
          diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1)).trace) : ℂ) *
        (finiteAdeleAddChar E (⅟2 * (z.2 * (X.2ᴴ * X.2)).trace) : ℂ)) •
        W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
          (X.1 * c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)), X.2 * c.2ᴴ))
          (D.homSlice T W μ θ θ₀ X f) := by
  -- Move the pair action across the Heisenberg operator, drop it from the zero term, and evaluate
  -- the zero slice of the translated lift.
  rw [homSlice_pairWeilRep, zeroTerm_homSource_pairWeilRep_adelicUnipotent D T W μ hθ h₄ h₇ hθ₀ a b
    (j := Units.mk0 W.j W.j_ne_zero) W.star_j, ← homSlice_zero,
    ← D.homSlice_zero_dataHeisenbergRep_unipotent T W μ hθ hθ₀ X c z f]
  simp only [OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, inv_one, Units.val_one,
    Matrix.one_mul, ← infiniteSplitting_kCoord, ← finiteSplitting_kCoord]

end PairAction

end IsotropicSplitting

end TauCeti
