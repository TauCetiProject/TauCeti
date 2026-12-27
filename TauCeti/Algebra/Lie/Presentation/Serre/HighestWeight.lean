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
import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.HighestWeight.Basis
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.Presentation.Serre.FiniteType
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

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
  rw [LieRingModule.compLieHom_apply, serreLift_serreE, Module.End.lie_apply]

omit [Fintype ι] [CharZero K] in
/-- On the module over the Serre algebra defined by a Serre system, the generator `Fᵢ` of the Serre
algebra acts by the operator `Fᵢ`. -/
private theorem lie_serreF (hS : IsSerreSystem K C H E F) (i : ι) (x : V) :
    letI := LieRingModule.compLieHom V (serreLift hS)
    ⁅serreF K C i, x⁆ = F i x := by
  rw [LieRingModule.compLieHom_apply, serreLift_serreF, Module.End.lie_apply]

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
  refine (hC.toLieAlgebraBasis K).isHighestWeightVector_iff_forall_h_e.2
    ⟨hm, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [← LieAlgebra.Basis.cartanBasis_apply, Module.Basis.constr_basis,
      Matrix.IsFiniteCartan.toLieAlgebraBasis_h, LieRingModule.compLieHom_apply, serreLift_serreH,
      Module.End.lie_apply, hHm]
  · rw [Matrix.IsFiniteCartan.toLieAlgebraBasis_e, lie_serreE, hEm]

omit [Fintype ι] [CharZero K] in
/-- A polynomial in the operators `Fᵢ` kills an element of a submodule over the Serre algebra if and
only if the same polynomial in the generators `Fᵢ`, as an element of the enveloping algebra, acts by
zero on it in the submodule. -/
private theorem lift_apply_eq_zero_iff_representation (hS : IsSerreSystem K C H E F)
    (p : FreeAlgebra K ι) :
    letI := LieRingModule.compLieHom V (serreLift hS)
    haveI := LieModule.compLieHom V (serreLift hS)
    ∀ {N : LieSubmodule K (Matrix.ToLieAlgebra K C) V} (z : N),
      FreeAlgebra.lift K F p z = 0 ↔
        UniversalEnvelopingAlgebra.representation K (Matrix.ToLieAlgebra K C) N
          (FreeAlgebra.lift K (fun i ↦ _root_.UniversalEnvelopingAlgebra.ι K (serreF K C i)) p) z =
            0 := by
  let _ := LieRingModule.compLieHom V (serreLift hS)
  have _ := LieModule.compLieHom V (serreLift hS)
  intro N z
  have h : UniversalEnvelopingAlgebra.representation K (Matrix.ToLieAlgebra K C) V
      (FreeAlgebra.lift K (fun i ↦ _root_.UniversalEnvelopingAlgebra.ι K (serreF K C i)) p) =
        FreeAlgebra.lift K F p := by
    rw [FreeAlgebra.hom_map_lift]
    refine congrArg (FreeAlgebra.lift K · p) (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
    rw [Function.comp_apply, UniversalEnvelopingAlgebra.representation_ι_apply, lie_serreF]
  -- The inclusion of `N` into `V` intertwines the actions of the enveloping algebra.
  have h' := UniversalEnvelopingAlgebra.map_representation K (Matrix.ToLieAlgebra K C) N V N.incl
    (FreeAlgebra.lift K (fun i ↦ _root_.UniversalEnvelopingAlgebra.ι K (serreF K C i)) p) z
  rw [N.incl_apply, N.incl_apply, h] at h'
  rw [← h', ZeroMemClass.coe_eq_zero]

omit [Fintype ι] [CharZero K] in
/-- If no nontrivial subspace is stable under the `Eᵢ` and `Fᵢ`, the module over the Serre algebra
is irreducible. -/
private theorem isIrreducible_of_forall_eq_bot_or_eq_top [Nontrivial V]
    (hS : IsSerreSystem K C H E F)
    (hV : ∀ N : Submodule K V, (∀ i, ∀ x ∈ N, E i x ∈ N) → (∀ i, ∀ x ∈ N, F i x ∈ N) →
      N = ⊥ ∨ N = ⊤) :
    letI := LieRingModule.compLieHom V (serreLift hS)
    LieModule.IsIrreducible K (Matrix.ToLieAlgebra K C) V :=
  (LieModule.isIrreducible_compLieHom_iff (serreLift hS)).2 fun N hN ↦
    hV N (fun i x hx ↦ by simpa using hN (serreE K C i) (Submodule.mem_map_of_mem hx))
      fun i x hx ↦ by simpa using hN (serreF K C i) (Submodule.mem_map_of_mem hx)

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
  have hz := isHighestWeightVector_generator hv
  have hz' := isHighestWeightVector_generator hv'
  refine (lift_apply_eq_zero_iff_representation hS p (N := LieSubmodule.lieSpan K L {m})
    ⟨m, LieSubmodule.subset_lieSpan rfl⟩).trans (.trans ?_
      (lift_apply_eq_zero_iff_representation hS' p (N := LieSubmodule.lieSpan K L {m'})
        ⟨m', LieSubmodule.subset_lieSpan rfl⟩).symm)
  rw [← lieModuleEquivOfIsHighestWeightVector_apply hz hz', ← LieModuleEquiv.coe_toLieModuleHom,
    ← UniversalEnvelopingAlgebra.map_representation, LieModuleEquiv.coe_toLieModuleHom]
  exact (EmbeddingLike.map_eq_zero_iff
    (f := lieModuleEquivOfIsHighestWeightVector hz hz')).symm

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
  have he (x : L) (v : V) : e ⁅x, v⁆ = ⁅x, e v⁆ := by
    rw [← LieModuleEquiv.coe_toLieModuleHom, LieModuleHom.map_lie]
  refine ⟨e.toLinearEquiv, ?_, fun i x ↦ ?_, fun i x ↦ ?_⟩ <;>
    simp only [LieModuleEquiv.coe_toLinearEquiv]
  · exact lieModuleEquivOfIsHighestWeightVector_apply _ _
  · rw [← lie_serreE hS, ← lie_serreE hS', he]
  · rw [← lie_serreF hS, ← lie_serreF hS', he]

end TauCeti.IsSerreSystem
