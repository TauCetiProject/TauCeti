/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.Algebra.Lie.HighestWeight.Basis
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.Presentation.Serre.FiniteType

/-!
# Highest-weight vectors of Serre systems of operators

Let `C` be a Cartan matrix of finite type, `K` a field of characteristic zero, and let `Hᵢ`, `Eᵢ`,
`Fᵢ` be operators on a vector space `V` that satisfy Serre's relations for `C`. Then `V` is a
representation of the semisimple Lie algebra `Matrix.ToLieAlgebra K C`. A highest-weight vector is
a nonzero `m` with `Eᵢ m = 0` and `Hᵢ m = cᵢ m`.

This file states two facts about highest-weight modules in terms of the operators, without a choice
of Cartan subalgebra or base. They are for representations that are constructed by checking Serre's
relations, such as those obtained from a quantized enveloping algebra at a root of unity.

## Main results

* `TauCeti.IsSerreSystem.lift_apply_eq_zero_iff`: if `V` and `V'` are finite-dimensional, a linear
  relation between the vectors `F_(i₁) ⋯ F_(iᵣ) m` holds if and only if it holds between the vectors
  `F'_(i₁) ⋯ F'_(iᵣ) m'`, for highest-weight vectors `m` and `m'` of the same weight.
* `TauCeti.IsSerreSystem.exists_linearEquiv_of_forall_eq_bot_or_eq_top`: two simple representations
  with highest-weight vectors of the same weight are isomorphic.

## References

* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  §6.3, §18.3, §20.2 and §20.3
-/

public section

open LieAlgebra LieModule
open _root_.Module

namespace TauCeti.IsSerreSystem

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K V V' : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] [AddCommGroup V]
  [Module K V] [AddCommGroup V'] [Module K V'] {C : Matrix ι ι ℤ} {H E F : ι → End K V}
  {H' E' F' : ι → End K V'} {m : V} {m' : V'} {c : ι → K}

omit [Fintype ι] [CharZero K] in
/-- On the module over the Serre algebra defined by a Serre system, the generator `Eᵢ` of the Serre
algebra acts by the operator `Eᵢ`. -/
private theorem lie_serreE (hS : IsSerreSystem K C H E F) (i : ι) (x : V) :
    letI := LieRingModule.compLieHom V (serreLift hS)
    ⁅serreE K C i, x⁆ = E i x := by
  rw [LieRingModule.compLieHom_apply, serreLift_serreE]
  rfl

omit [Fintype ι] [CharZero K] in
/-- On the module over the Serre algebra defined by a Serre system, the generator `Fᵢ` of the Serre
algebra acts by the operator `Fᵢ`. -/
private theorem lie_serreF (hS : IsSerreSystem K C H E F) (i : ι) (x : V) :
    letI := LieRingModule.compLieHom V (serreLift hS)
    ⁅serreF K C i, x⁆ = F i x := by
  rw [LieRingModule.compLieHom_apply, serreLift_serreF]
  rfl

/-- A nonzero vector killed by the `Eᵢ` and with `Hᵢ m = cᵢ m` is a highest-weight vector of the
module over the Serre algebra, for the basis of the Serre algebra given by its generators. -/
private theorem isHighestWeightVector_of_serreLift (hS : IsSerreSystem K C H E F)
    (hC : C.IsFiniteCartan) (hm : m ≠ 0) (hHm : ∀ i, H i m = c i • m) (hEm : ∀ i, E i m = 0) :
    letI := LieRingModule.compLieHom V (serreLift hS)
    haveI := hC.isKilling_toLieAlgebra K
    haveI := hC.finite_toLieAlgebra K
    letI := (hC.toLieAlgebraBasis K).isCartanSubalgebra
    letI := (hC.toLieAlgebraBasis K).isTriangularizable
    IsHighestWeightVector (hC.toLieAlgebraBasis K).base
      ((hC.toLieAlgebraBasis K).cartanBasis.constr K c) m := by
  let _ := LieRingModule.compLieHom V (serreLift hS)
  have _ := LieModule.compLieHom V (serreLift hS)
  have _ := hC.isKilling_toLieAlgebra K
  have _ := hC.finite_toLieAlgebra K
  refine (hC.toLieAlgebraBasis K).isHighestWeightVector_constr_iff.2
    ⟨hm, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.IsFiniteCartan.toLieAlgebraBasis_h, LieRingModule.compLieHom_apply,
      serreLift_serreH]
    exact hHm i
  · rw [Matrix.IsFiniteCartan.toLieAlgebraBasis_e, lie_serreE]
    exact hEm i

omit [Fintype ι] [CharZero K] in
/-- A homomorphism between submodules commutes with every polynomial in the operators `Fᵢ`. -/
private theorem exists_coe_eq_lift_apply (hS : IsSerreSystem K C H E F)
    (hS' : IsSerreSystem K C H' E' F') (p : FreeAlgebra K ι) :
    letI := LieRingModule.compLieHom V (serreLift hS)
    letI := LieRingModule.compLieHom V' (serreLift hS')
    ∀ {N : LieSubmodule K (Matrix.ToLieAlgebra K C) V}
      {N' : LieSubmodule K (Matrix.ToLieAlgebra K C) V'}
      (e : N →ₗ⁅K, Matrix.ToLieAlgebra K C⁆ N') (z : N),
      ∃ y : N, (y : V) = FreeAlgebra.lift K F p z ∧
        (e y : V') = FreeAlgebra.lift K F' p (e z) := by
  intro N N' e z
  induction p using FreeAlgebra.induction generalizing z with
  | grade0 r => exact ⟨r • z, by simp [Module.algebraMap_end_apply]⟩
  | grade1 i =>
    refine ⟨⁅serreF K C i, z⁆, by simp [lie_serreF hS], ?_⟩
    rw [FreeAlgebra.lift_ι_apply, ← lie_serreF hS']
    exact congrArg Subtype.val (e.map_lie (serreF K C i) z)
  | mul p q hp hq =>
    obtain ⟨y, hy, hy'⟩ := hq z
    obtain ⟨x, hx, hx'⟩ := hp y
    exact ⟨x, by simp [hx, hy], by simp [hx', hy']⟩
  | add p q hp hq =>
    obtain ⟨y, hy, hy'⟩ := hp z
    obtain ⟨x, hx, hx'⟩ := hq z
    exact ⟨y + x, by simp [hx, hy], by simp [hx', hy']⟩

omit [Fintype ι] [CharZero K] in
/-- If no nontrivial subspace is stable under the `Eᵢ` and `Fᵢ`, the module over the Serre algebra
is irreducible. -/
private theorem isIrreducible_of_forall_eq_bot_or_eq_top [Nontrivial V]
    (hS : IsSerreSystem K C H E F)
    (hV : ∀ N : Submodule K V, (∀ i, ∀ x ∈ N, E i x ∈ N) → (∀ i, ∀ x ∈ N, F i x ∈ N) →
      N = ⊥ ∨ N = ⊤) :
    letI := LieRingModule.compLieHom V (serreLift hS)
    LieModule.IsIrreducible K (Matrix.ToLieAlgebra K C) V := by
  let _ := LieRingModule.compLieHom V (serreLift hS)
  have _ := LieModule.compLieHom V (serreLift hS)
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  rw [← LieSubmodule.toSubmodule_eq_top]
  exact (hV N.toSubmodule (fun i x hx ↦ lie_serreE hS i x ▸ N.lie_mem hx)
    fun i x hx ↦ lie_serreF hS i x ▸ N.lie_mem hx).resolve_left (by simpa using hN)

/-- **The relations between lowering words on a highest-weight vector depend only on the weight.**
Let `C` be of finite type, `K` of characteristic zero, and let `m` and `m'` be nonzero
highest-weight vectors with the same eigenvalues `cᵢ` in two finite-dimensional representations. A
noncommutative polynomial in the `Fᵢ` kills `m` if and only if the same polynomial in the `F'ᵢ`
kills `m'`. -/
theorem lift_apply_eq_zero_iff [FiniteDimensional K V] [FiniteDimensional K V']
    (hS : IsSerreSystem K C H E F) (hS' : IsSerreSystem K C H' E' F') (hC : C.IsFiniteCartan)
    (hm : m ≠ 0) (hHm : ∀ i, H i m = c i • m) (hEm : ∀ i, E i m = 0)
    (hm' : m' ≠ 0) (hHm' : ∀ i, H' i m' = c i • m') (hEm' : ∀ i, E' i m' = 0)
    (p : FreeAlgebra K ι) :
    FreeAlgebra.lift K F p m = 0 ↔ FreeAlgebra.lift K F' p m' = 0 := by
  -- Regard `V` and `V'` as modules over the Serre algebra `L`.
  let L := Matrix.ToLieAlgebra K C
  let _ : LieRingModule L V := LieRingModule.compLieHom V (serreLift hS)
  have _ : LieModule K L V := LieModule.compLieHom V (serreLift hS)
  let _ : LieRingModule L V' := LieRingModule.compLieHom V' (serreLift hS')
  have _ : LieModule K L V' := LieModule.compLieHom V' (serreLift hS')
  have _ := hC.isKilling_toLieAlgebra K
  have _ := hC.finite_toLieAlgebra K
  let b := hC.toLieAlgebraBasis K
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  have hv := isHighestWeightVector_of_serreLift hS hC hm hHm hEm
  have hv' := isHighestWeightVector_of_serreLift hS' hC hm' hHm' hEm'
  -- The submodules generated by `m` and `m'` are irreducible, hence isomorphic.
  have _ := isIrreducible_lieSpan_of_isHighestWeightVector hv
  have _ := isIrreducible_lieSpan_of_isHighestWeightVector hv'
  let e := lieModuleEquivOfIsHighestWeightVector (isHighestWeightVector_generator hv)
    (isHighestWeightVector_generator hv')
  obtain ⟨y, hy, hy'⟩ :=
    exists_coe_eq_lift_apply hS hS' p e.toLieModuleHom ⟨m, LieSubmodule.subset_lieSpan rfl⟩
  change (e y : V') = FreeAlgebra.lift K F' p (e _) at hy'
  rw [lieModuleEquivOfIsHighestWeightVector_apply] at hy'
  rw [← hy, ← hy', ZeroMemClass.coe_eq_zero, ZeroMemClass.coe_eq_zero,
    EmbeddingLike.map_eq_zero_iff]

/-- **Simple representations with the same highest weight are isomorphic.** Let `C` be of finite
type and `K` of characteristic zero. Let `V` and `V'` be representations without nontrivial
subspaces stable under the `Eᵢ` and `Fᵢ`, with nonzero highest-weight vectors `m` and `m'` that have
the same eigenvalues `cᵢ`. There is an isomorphism `V ≃ V'` that sends `m` to `m'` and commutes with
the `Eᵢ` and `Fᵢ`. The representations need not be finite-dimensional. -/
theorem exists_linearEquiv_of_forall_eq_bot_or_eq_top
    (hS : IsSerreSystem K C H E F) (hS' : IsSerreSystem K C H' E' F') (hC : C.IsFiniteCartan)
    (hV : ∀ N : Submodule K V, (∀ i, ∀ x ∈ N, E i x ∈ N) → (∀ i, ∀ x ∈ N, F i x ∈ N) →
      N = ⊥ ∨ N = ⊤)
    (hV' : ∀ N : Submodule K V', (∀ i, ∀ x ∈ N, E' i x ∈ N) → (∀ i, ∀ x ∈ N, F' i x ∈ N) →
      N = ⊥ ∨ N = ⊤)
    (hm : m ≠ 0) (hHm : ∀ i, H i m = c i • m) (hEm : ∀ i, E i m = 0)
    (hm' : m' ≠ 0) (hHm' : ∀ i, H' i m' = c i • m') (hEm' : ∀ i, E' i m' = 0) :
    ∃ e : V ≃ₗ[K] V', e m = m' ∧ (∀ i x, e (E i x) = E' i (e x)) ∧
      ∀ i x, e (F i x) = F' i (e x) := by
  -- Regard `V` and `V'` as modules over the Serre algebra `L`.
  let L := Matrix.ToLieAlgebra K C
  let _ : LieRingModule L V := LieRingModule.compLieHom V (serreLift hS)
  have _ : LieModule K L V := LieModule.compLieHom V (serreLift hS)
  let _ : LieRingModule L V' := LieRingModule.compLieHom V' (serreLift hS')
  have _ : LieModule K L V' := LieModule.compLieHom V' (serreLift hS')
  have _ : Nontrivial V := nontrivial_of_ne m 0 hm
  have _ : Nontrivial V' := nontrivial_of_ne m' 0 hm'
  have _ := isIrreducible_of_forall_eq_bot_or_eq_top hS hV
  have _ := isIrreducible_of_forall_eq_bot_or_eq_top hS' hV'
  have _ := hC.isKilling_toLieAlgebra K
  have _ := hC.finite_toLieAlgebra K
  let b := hC.toLieAlgebraBasis K
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  let e := lieModuleEquivOfIsHighestWeightVector
    (isHighestWeightVector_of_serreLift hS hC hm hHm hEm)
    (isHighestWeightVector_of_serreLift hS' hC hm' hHm' hEm')
  refine ⟨e.toLinearEquiv, lieModuleEquivOfIsHighestWeightVector_apply _ _, fun i x ↦ ?_,
    fun i x ↦ ?_⟩
  · rw [← lie_serreE hS, ← lie_serreE hS']
    exact e.toLieModuleHom.map_lie _ _
  · rw [← lie_serreF hS, ← lie_serreF hS']
    exact e.toLieModuleHom.map_lie _ _

end TauCeti.IsSerreSystem
