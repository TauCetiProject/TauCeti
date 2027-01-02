/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre.SignedAction
import TauCeti.Algebra.Lie.Presentation.Serre.HighestWeight
import TauCeti.Algebra.Lie.Presentation.Serre.SignedAction.SerreSystem
import TauCeti.RepresentationTheory.HighestWeightSystem.SignTwist

/-!
# Highest-weight vectors for the relations of a semisimple Lie algebra up to signs

Let `C` be a Cartan matrix of finite type and `K` a field of characteristic zero. Let `V` be a
finite-dimensional vector space graded by an abelian group `Q`, with operators `Eᵢ` and `Fᵢ` that
satisfy the relations between the Chevalley generators `eᵢ` and `fⱼ` up to signs `σᵢ`
(`TauCeti.IsSignedChevalleyAction`), for degrees `αᵢ` and additive maps `pᵢ : Q → ℤ` with
`pᵢ(αⱼ) = Cᵢⱼ`. Such operators arise from quantized enveloping algebras at parameters `vᵢ = ±1`.

If `σᵢ^(Cᵢⱼ) = σⱼ^(Cⱼᵢ)`, the signs of the operators can be changed on each graded piece so that
they satisfy the relations of the semisimple Lie algebra of `C`
(`TauCeti.IsSignedChevalleyAction.exists_isSerreSystem`). So the comparison of highest-weight
vectors of the same weight holds as for `σᵢ = 1`.

## Main results

* `TauCeti.IsSignedChevalleyAction.lift_apply_eq_zero_iff`: a linear relation between the vectors
  `F_(i₁) ⋯ F_(iᵣ) m` that holds for one nonzero highest-weight vector `m` of degree `λ` holds for
  every other one of the same degree, in any two such spaces with the same signs `σᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33, for the quasi-classical case, in which every `vᵢ` is `±1`.
-/

public section

open _root_.Module

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K Q V V' : Type*} [Field K] [AddCommGroup Q] [DecidableEq Q] [AddCommGroup V]
  [Module K V] [AddCommGroup V'] [Module K V'] {C : Matrix ι ι ℤ} {α : ι → Q} {p : ι → Q →+ ℤ}
  {σ : ι → ℤˣ} {G : InternalGrading K V Q} {G' : InternalGrading K V' Q} {E F : ι → End K V}
  {E' F' : ι → End K V'} {m : V} {m' : V'} {lam : Q}

/-- **The relations between lowering words on a highest-weight vector depend only on the weight,
also up to signs.** Let `C` be of finite type and `K` of characteristic zero, let `pᵢ(αⱼ) = Cᵢⱼ`,
and let the signs satisfy `σᵢ^(Cᵢⱼ) = σⱼ^(Cⱼᵢ)`. On two finite-dimensional graded spaces let `Eᵢ`,
`Fᵢ` and `E'ᵢ`, `F'ᵢ` satisfy the relations between the Chevalley generators up to the signs `σᵢ`.
Let `m` and `m'` be nonzero vectors of the same degree `λ` that are killed by the `Eᵢ` and the
`E'ᵢ`. A noncommutative polynomial in the `Fᵢ` kills `m` if and only if the same polynomial in the
`F'ᵢ` kills `m'`. For Serre systems this is `IsSerreSystem.lift_apply_eq_zero_iff`. -/
theorem IsSignedChevalleyAction.lift_apply_eq_zero_iff [Fintype ι] [DecidableEq ι] [CharZero K]
    [FiniteDimensional K V] [FiniteDimensional K V'] (hEF : IsSignedChevalleyAction α p σ G E F)
    (hEF' : IsSignedChevalleyAction α p σ G' E' F') (hC : C.IsFiniteCartan)
    (hp : ∀ i j, p i (α j) = C i j) (hσ : ∀ i j, σ i ^ C i j = σ j ^ C j i) (hm : m ∈ G.piece lam)
    (hm0 : m ≠ 0) (hEm : ∀ i, E i m = 0) (hm' : m' ∈ G'.piece lam) (hm0' : m' ≠ 0)
    (hEm' : ∀ i, E' i m' = 0) (x : FreeAlgebra K ι) :
    FreeAlgebra.lift K F x m = 0 ↔ FreeAlgebra.lift K F' x m' = 0 := by
  -- The `αᵢ` are linearly independent, as `C` is nondegenerate.
  have hα : LinearIndependent ℤ α := Fintype.linearIndependent_iff.2 fun c hc =>
    congrFun (hC.mulVec_eq_zero_iff.1 (funext fun i => by
      simpa [hp, Matrix.mulVec, dotProduct, mul_comm] using congrArg (p i) hc))
  obtain ⟨e, h, θ, hθ, he, hh, heh⟩ := hα.exists_signs_mul_eq_zpow (σ := σ) (p := p)
    (fun i => by rw [hp, hC.diag, zpow_ofNat, Int.units_sq]) (fun i j => by rw [hp, hp, hσ])
  have he' (i j : ι) (μ : Q) : e i (μ - α j) = e i μ * θ i j := by
    rw [sub_eq_add_neg, ← neg_one_zsmul, he, zpow_neg_one, Int.units_inv_eq_self]
  have hh' (i j : ι) (μ : Q) : h j (μ + α i) = h j μ * θ i j := by
    simpa using hh j i μ 1
  have hne (i j : ι) (μ : Q) (_ : i ≠ j) : h j μ * e i (μ - α j) = e i μ * h j (μ + α i) := by
    rw [he', hh', mul_left_comm]
  have hhe (i : ι) (μ : Q) : h i μ * e i (μ - α i) = σ i ^ (p i μ - 1) := by
    rw [he', hθ, mul_one, mul_comm, heh]
  obtain ⟨H, hS, hH⟩ := hEF.exists_isSerreSystem hC.diag hp hne hhe
  obtain ⟨H', hS', hH'⟩ := hEF'.exists_isSerreSystem hC.diag hp hne hhe
  obtain ⟨y, hy, hy'⟩ :=
    InternalGrading.exists_lift_apply_eq_lift_signTwist h hEF.isHomogeneous_f
      hEF'.isHomogeneous_f hm hm' x
  rw [hy, hy']
  exact hS.lift_apply_eq_zero_iff hS' hC (c := fun i => (p i lam : K)) hm0
    (fun i => by rw [hH i lam m hm, Int.cast_smul_eq_zsmul])
    (fun i => by rw [G.signTwist_apply_of_mem _ _ hm, hEm, smul_zero]) hm0'
    (fun i => by rw [hH' i lam m' hm', Int.cast_smul_eq_zsmul])
    (fun i => by rw [G'.signTwist_apply_of_mem _ _ hm', hEm', smul_zero]) y

end TauCeti
