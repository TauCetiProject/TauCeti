/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Flow
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import TauCeti.Analysis.Polynomial.ProperFlow
public import TauCeti.Algebra.Algebra.Unipotent
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Conjugation on invariant subspaces

A unipotent flow acts on the matrix algebra by conjugation. This action
has polynomial matrix entries on each invariant subspace. The degree
bound is independent of the subspace and its basis.
-/

public section

open Filter Polynomial Matrix TauCeti.Polynomial

variable {ι κ σ : Type*} {d : ℕ}

namespace TauCeti.Polynomial

/-- A linear measurement of a matrix path has the same degree bound. -/
theorem IsPolynomialPath.apply_matrix_linear [Finite ι] [Finite κ]
    {M : ℝ → Matrix ι κ ℝ} (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t)))
    (f : Matrix ι κ ℝ →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (M t) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let w : ι × κ → ℝ := fun ij ↦ f (single ij.1 ij.2 1)
  obtain ⟨p, hp, he⟩ := hM.exists_polynomial_dotProduct (IsPolynomialPath.const w)
  refine ⟨p, hp, fun t ↦ ?_⟩
  rw [he, _root_.dotProduct, Fintype.sum_prod_type]
  conv_rhs => rw [matrix_eq_sum_single (M t), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change M t i j * f (single i j 1) = _
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-- A matrix path lying in a subspace has the same degree bound in every
linear coordinate system on the subspace. -/
theorem IsPolynomialPath.submodule_coordinates [Finite ι] [Finite κ]
    {W : Submodule ℝ (Matrix ι κ ℝ)} {v : ℝ → W}
    (hv : IsPolynomialPath d (fun t ↦ Function.uncurry (v t).val))
    (b : Module.Basis σ ℝ W) :
    IsPolynomialPath d (fun t i ↦ b.repr (v t) i) := by
  refine ⟨fun i ↦ ?_⟩
  obtain ⟨f, hf⟩ := (b.coord i).exists_extend
  obtain ⟨p, hp, he⟩ := hv.apply_matrix_linear f
  refine ⟨p, hp, fun t ↦ ?_⟩
  exact (he t).trans (congrArg (fun g : W →ₗ[ℝ] ℝ ↦ g (v t)) hf)

end TauCeti.Polynomial

namespace Polynomial

variable [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} (hρ : Continuous ρ)
  {u : ℝ → G} (hc : Continuous u) (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hρ hc hm hn

/-- The adjoint orbit of any matrix has polynomial entries. -/
theorem isPolynomialPath_conjLinear (B : Matrix ι ι ℝ) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry (Units.conjLinear ℝ (ρ (u t)) B)) := by
  have h0 : u 0 = 1 := mul_eq_left.mp ((hm 0 0).symm.trans (by rw [add_zero]))
  have hi (t : ℝ) : ρ (u (-t)) = (ρ (u t))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← hm, neg_add_cancel, h0, map_one])
  have h := isPolynomialPath_uncurry_conj_of_unipotent_flow (hρ.comp hc) hm hn B
  simpa only [hi, Units.conjLinear_apply, Units.inv_eq_val_inv] using h

variable {W : Submodule ℝ (Matrix ι ι ℝ)}
  (hW : ∀ t, ∀ v ∈ W, Units.conjLinear ℝ (ρ (u t)) v ∈ W)
  (b : Module.Basis κ ℝ W)

/-- The adjoint orbit of a vector in an invariant subspace is polynomial
in each basis of that subspace. -/
theorem isPolynomialPath_conjLinear_restrict (v : W) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t i ↦ b.repr ((Units.conjLinear ℝ (ρ (u t))).restrict (hW t) v) i) :=
  IsPolynomialPath.submodule_coordinates (v := fun t ↦
    (Units.conjLinear ℝ (ρ (u t))).restrict (hW t) v)
    (isPolynomialPath_conjLinear hρ hc hm hn v.val) b

/-- The matrices of the restricted adjoint representation satisfy the same
degree bound as the unrestricted adjoint action. -/
theorem isPolynomialPath_toMatrix_conjLinear_restrict [Fintype κ] [DecidableEq κ] :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry
        (LinearMap.toMatrix b b ((Units.conjLinear ℝ (ρ (u t))).restrict (hW t)))) := by
  refine ⟨fun ⟨i, j⟩ ↦ ?_⟩
  obtain ⟨p, hp, he⟩ :=
    (isPolynomialPath_conjLinear_restrict hρ hc hm hn hW b (b j)).exists_polynomial i
  exact ⟨p, hp, fun t ↦ (he t).trans (LinearMap.toMatrix_apply b b _ i j).symm⟩

/-- Bounded returns in subspace coordinates force the adjoint orbit
to be a fixed point. -/
theorem fixed_of_frequently_bounded_conjLinear_restrict [Fintype κ] {v : W} {R : ℝ}
    (hb : ∃ᶠ t in atTop,
      ‖fun i ↦ b.repr ((Units.conjLinear ℝ (ρ (u t))).restrict (hW t) v) i‖ ≤ R) (s : ℝ) :
    (Units.conjLinear ℝ (ρ (u s))).restrict (hW s) v = v := by
  have he := (isPolynomialPath_conjLinear_restrict hρ hc hm hn hW b v).eq_of_frequently_bounded
    hb s 0
  have h : (Units.conjLinear ℝ (ρ (u s))).restrict (hW s) v =
      (Units.conjLinear ℝ (ρ (u 0))).restrict (hW 0) v :=
    b.repr.injective (Finsupp.ext fun i ↦ congrFun he i)
  rw [h]
  apply Subtype.ext
  change Units.conjLinear ℝ (ρ (u 0)) v.val = v.val
  have h0 : u 0 = 1 := mul_eq_left.mp ((hm 0 0).symm.trans (by rw [add_zero]))
  rw [h0, map_one, map_one, one_apply_eq_self]

end Polynomial
