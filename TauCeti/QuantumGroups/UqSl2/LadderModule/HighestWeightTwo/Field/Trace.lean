/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.HighestWeightTwo.Field.Matrices
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ordinary trace for highest-weight-two field actions

For any three-dimensional vector space over an arbitrary field, invariant linear maps
on endomorphisms factor uniquely through ordinary trace. The additive commutator
span is its kernel, and the resulting quotient is canonically the scalar field.
The proofs use matrix units and transvections, without division by the dimension.
The accompanying consumer applies these results to the public E/F/K field tables.
-/

public noncomputable section
namespace TauCeti
open Module

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
local notation "Mat" => Matrix (Fin 3) (Fin 3) K

private theorem matrix_cyclic_eval (f : Mat →ₗ[K] W)
    (hf : ∀ A B : Mat, f (A * B) = f (B * A)) (A : Mat) :
    f A = Matrix.trace A • f (Matrix.single 0 0 1) := by
  have hc (i j : Fin 3) : f (Matrix.single i j 1) =
      if i = j then f (Matrix.single 0 0 1) else 0 := by
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.single_mul_single_same, one_mul, ite_true] using
        hf (Matrix.single i 0 1) (Matrix.single 0 i 1)
    · have h := hf (Matrix.single i i 1) (Matrix.single i j 1)
      simpa [Matrix.single_mul_single_of_ne (1 : K) i j i (Ne.symm hij) 1, hij] using h
  have hs (i j : Fin 3) : Matrix.single i j (A i j) = A i j • Matrix.single i j 1 := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  calc
    f A = f (∑ i : Fin 3, ∑ j : Fin 3, Matrix.single i j (A i j)) :=
      congrArg f (Matrix.matrix_eq_sum_single A)
    _ = ∑ i : Fin 3, ∑ j : Fin 3, A i j • f (Matrix.single i j 1) := by
      simp only [map_sum, hs, map_smul]
    _ = ∑ i : Fin 3, A i i • f (Matrix.single 0 0 1) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∑ j : Fin 3, A i j • f (Matrix.single i j 1)) =
            ∑ j : Fin 3, A i j •
              (if i = j then f (Matrix.single 0 0 1) else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hc i j]
        _ = A i i • f (Matrix.single 0 0 1) := by simp
    _ = Matrix.trace A • f (Matrix.single 0 0 1) := by
      change (∑ i : Fin 3, A i i • f (Matrix.single 0 0 1)) =
        (∑ i : Fin 3, A i i) • f (Matrix.single 0 0 1)
      rw [Finset.sum_smul]

private theorem matrix_unitInvariant_cyclic (f : Mat →ₗ[K] W)
    (hf : ∀ (u : Matˣ) (A : Mat), f ((↑u : Mat) * A * (↑u⁻¹ : Mat)) = f A) :
    ∀ A B : Mat, f (A * B) = f (B * A) := by
  intro A B
  let D : Mat →ₗ[K] W :=
    f.comp (LinearMap.mulRight K A) - f.comp (LinearMap.mulLeft K A)
  have hu (u : Matˣ) : D (↑u : Mat) = 0 := by
    change f ((↑u : Mat) * A) - f (A * (↑u : Mat)) = 0
    apply sub_eq_zero.mpr
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hf u (A * (↑u : Mat))
  have h1 : D 1 = 0 := hu 1
  have hoff (i j : Fin 3) (hij : i ≠ j) : D (Matrix.single i j 1) = 0 := by
    let t : Matrix.TransvectionStruct (Fin 3) K := ⟨i, j, hij, 1⟩
    let u : Matˣ := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩
    have h := hu u
    change D (1 + Matrix.single i j 1) = 0 at h
    simpa only [map_add, h1, zero_add] using h
  have hdiag (i : Fin 3) : D (Matrix.single i i 1) = 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    let t : Matrix.TransvectionStruct (Fin 3) K := ⟨i, j, hj.symm, 1⟩
    let s : Matrix.TransvectionStruct (Fin 3) K := ⟨j, i, hj, 1⟩
    let u : Matˣ := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩
    let v : Matˣ := ⟨s.toMatrix, s.inv.toMatrix, s.mul_inv, s.inv_mul⟩
    have h := hu (u * v)
    change D ((1 + Matrix.single i j 1) * (1 + Matrix.single j i 1)) = 0 at h
    simpa only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
      map_add, h1, hoff i j hj.symm, hoff j i hj, zero_add, add_zero] using h
  have hD : D = 0 := by
    apply (Matrix.stdBasis K (Fin 3) (Fin 3)).ext
    rintro ⟨i, j⟩
    rw [Matrix.stdBasis_eq_single]
    change D (Matrix.single i j 1) = 0
    by_cases hij : i = j
    · subst j; exact hdiag i
    · exact hoff i j hij
  have h := congrArg (fun d : Mat →ₗ[K] W => d B) hD
  change f (B * A) - f (A * B) = 0 at h
  exact (sub_eq_zero.mp h).symm

variable {M : Type*} [AddCommGroup M] [Module K M] (b : Basis (Fin 3) K M)
local notation "P" => Matrix.toLinAlgEquiv b (Matrix.single (0 : Fin 3) 0 (1 : K))

/-- Every cyclic map on actual endomorphisms has ordinary trace/E00 coordinates. -/
theorem highestWeightTwoField_cyclicMap_eq_trace (f : Module.End K M →ₗ[K] W)
    (hf : ∀ A B : Module.End K M, f (A * B) = f (B * A)) (A : Module.End K M) :
    f A = LinearMap.trace K M A • f P := by
  let E := Matrix.toLinAlgEquiv b
  let F : Mat →ₗ[K] W := f.comp E.toLinearMap
  have hc (X Y : Mat) : F (X * Y) = F (Y * X) := by
    simpa [F, map_mul] using hf (E X) (E Y)
  obtain ⟨X, rfl⟩ := E.surjective A
  have ht : LinearMap.trace K M (E X) = Matrix.trace X := Matrix.trace_toLin_eq X b
  simpa only [F, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, ht] using
    matrix_cyclic_eval F hc X

/-- Every unit-invariant endomorphism map has trace coordinates in every characteristic. -/
theorem highestWeightTwoField_invariantMap_eq_trace (f : Module.End K M →ₗ[K] W)
    (hf : ∀ (u : (Module.End K M)ˣ) (A : Module.End K M), f (↑u * A * ↑u⁻¹) = f A)
    (A : Module.End K M) : f A = LinearMap.trace K M A • f P := by
  let E := Matrix.toLinAlgEquiv b
  let F : Mat →ₗ[K] W := f.comp E.toLinearMap
  have hi (u : Matˣ) (X : Mat) : F ((↑u : Mat) * X * (↑u⁻¹ : Mat)) = F X := by
    simpa [F, map_mul] using hf (Units.map E.toAlgHom.toMonoidHom u) (E X)
  obtain ⟨X, rfl⟩ := E.surjective A
  have ht : LinearMap.trace K M (E X) = Matrix.trace X := Matrix.trace_toLin_eq X b
  simpa only [F, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, ht] using
    matrix_cyclic_eval F (matrix_unitInvariant_cyclic F hi) X

include b in
/-- Intrinsic trace is onto by the existing general matrix trace surjectivity API. -/
theorem highestWeightTwoField_trace_surjective : Function.Surjective (LinearMap.trace K M) := by
  intro c
  obtain ⟨A, hA⟩ := Matrix.trace_surjective (n := Fin 3) (R := K) c
  exact ⟨Matrix.toLinAlgEquiv b A, (Matrix.trace_toLin_eq A b).trans hA⟩

include b in
/-- All-unit invariant maps to any field module factor uniquely through intrinsic trace. -/
theorem highestWeightTwoField_invariantMap_iff (f : Module.End K M →ₗ[K] W) :
    (∀ (u : (Module.End K M)ˣ) (A : Module.End K M), f (↑u * A * ↑u⁻¹) = f A) ↔
      ∃! g : K →ₗ[K] W, f = g.comp (LinearMap.trace K M) := by
  constructor
  · intro hf
    let g : K →ₗ[K] W := (LinearMap.id : K →ₗ[K] K).smulRight (f P)
    have hg : f = g.comp (LinearMap.trace K M) := by
      ext A
      exact highestWeightTwoField_invariantMap_eq_trace b f hf A
    refine ⟨g, hg, ?_⟩
    intro h hh
    apply LinearMap.ext
    intro c
    obtain ⟨A, rfl⟩ := highestWeightTwoField_trace_surjective b c
    have h1 := congrArg (fun F : Module.End K M →ₗ[K] W => F A) hh
    have h2 := congrArg (fun F : Module.End K M →ₗ[K] W => F A) hg
    exact (show h (LinearMap.trace K M A) = f A from h1.symm).trans h2
  · rintro ⟨g, rfl, _⟩ u A
    simp only [LinearMap.comp_apply, LinearMap.trace_conj]

/-- The intrinsic relation submodule of actual endomorphisms, independent of any basis. -/
@[expose] def highestWeightTwoFieldCommutatorSpan (K : Type*) [Field K]
    (M : Type*) [AddCommGroup M] [Module K M] : Submodule K (Module.End K M) :=
  Submodule.span K (Set.range fun p : Module.End K M × Module.End K M =>
    p.1 * p.2 - p.2 * p.1)

local notation "S" => highestWeightTwoFieldCommutatorSpan K M

include b in
/-- The actual endomorphism commutator span is exactly the standard trace kernel. -/
theorem highestWeightTwoFieldCommutatorSpan_eq_ker_trace :
    S = LinearMap.ker (LinearMap.trace K M) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro A ⟨⟨B, C⟩, rfl⟩
    change LinearMap.trace K M (B * C - C * B) = 0
    rw [map_sub, LinearMap.trace_mul_comm, sub_self]
  · intro A hA
    change LinearMap.trace K M A = 0 at hA
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S A).mp
    intro f hf
    rw [Submodule.mem_dualAnnihilator] at hf
    have hc (B C : Module.End K M) : f (B * C) = f (C * B) := by
      have h := hf (B * C - C * B) (Submodule.subset_span ⟨(B, C), rfl⟩)
      simpa only [map_sub, sub_eq_zero] using h
    rw [highestWeightTwoField_cyclicMap_eq_trace b f hc A, hA, zero_smul]

/-- The actual endomorphism commutator quotient has intrinsic trace as its field coordinate. -/
@[expose] def highestWeightTwoFieldTraceQuotientEquiv : (Module.End K M ⧸ S) ≃ₗ[K] K :=
  ((S).quotEquivOfEq (LinearMap.ker (LinearMap.trace K M))
    (highestWeightTwoFieldCommutatorSpan_eq_ker_trace b)).trans
      ((LinearMap.trace K M).quotKerEquivOfSurjective (highestWeightTwoField_trace_surjective b))

/-- Every actual endomorphism class evaluates to its intrinsic ordinary trace. -/
theorem highestWeightTwoFieldTraceQuotientEquiv_apply (A : Module.End K M) :
    highestWeightTwoFieldTraceQuotientEquiv b (Submodule.Quotient.mk A) =
      LinearMap.trace K M A := by
  rw [highestWeightTwoFieldTraceQuotientEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Changing the chosen 3-basis leaves the actual trace quotient equivalence unchanged. -/
theorem highestWeightTwoFieldTraceQuotientEquiv_basis_independent (c : Basis (Fin 3) K M) :
    highestWeightTwoFieldTraceQuotientEquiv b = highestWeightTwoFieldTraceQuotientEquiv c := by
  apply LinearEquiv.ext
  intro x
  exact Submodule.Quotient.induction_on S x (fun A => by
    rw [highestWeightTwoFieldTraceQuotientEquiv_apply,
      highestWeightTwoFieldTraceQuotientEquiv_apply])


include b in
/-- Cyclic maps to arbitrary field modules factor uniquely through intrinsic trace. -/
theorem highestWeightTwoField_cyclicMap_iff (f : Module.End K M →ₗ[K] W) :
    (∀ A B : Module.End K M, f (A * B) = f (B * A)) ↔
      ∃! g : K →ₗ[K] W, f = g.comp (LinearMap.trace K M) := by
  constructor
  · intro hf
    apply (highestWeightTwoField_invariantMap_iff b f).mp
    intro u A
    calc
      f (↑u * A * ↑u⁻¹) = LinearMap.trace K M (↑u * A * ↑u⁻¹) • f P :=
        highestWeightTwoField_cyclicMap_eq_trace b f hf _
      _ = LinearMap.trace K M A • f P := by rw [LinearMap.trace_conj]
      _ = f A := (highestWeightTwoField_cyclicMap_eq_trace b f hf A).symm
  · rintro ⟨g, rfl, _⟩ A B
    simp only [LinearMap.comp_apply, LinearMap.trace_mul_comm]

include b in
/-- Two actual commutator quotient classes agree exactly when their traces agree. -/
theorem highestWeightTwoFieldTraceQuotient_mk_eq_mk_iff (A B : Module.End K M) :
    (Submodule.Quotient.mk A : Module.End K M ⧸ S) = Submodule.Quotient.mk B ↔
      LinearMap.trace K M A = LinearMap.trace K M B := by
  constructor
  · intro h
    have ht := congrArg (highestWeightTwoFieldTraceQuotientEquiv b) h
    simpa only [highestWeightTwoFieldTraceQuotientEquiv_apply] using ht
  · intro h
    apply (highestWeightTwoFieldTraceQuotientEquiv b).injective
    simpa only [highestWeightTwoFieldTraceQuotientEquiv_apply] using h

/-- Actual scalar centralizers retain their trace coordinate even when characteristic is three. -/
theorem highestWeightTwoField_centralizer_invariantMap {q : K} (hq0 : q ≠ 0)
    (hq : q ^ 2 ≠ 1) (φ : Module.End K M)
    (hE : LinearMap.toMatrix b b φ * highestWeightTwoFieldE q =
      highestWeightTwoFieldE q * LinearMap.toMatrix b b φ)
    (hF : LinearMap.toMatrix b b φ * highestWeightTwoFieldF q =
      highestWeightTwoFieldF q * LinearMap.toMatrix b b φ)
    (hK : LinearMap.toMatrix b b φ * highestWeightTwoFieldK q =
      highestWeightTwoFieldK q * LinearMap.toMatrix b b φ)
    (f : Module.End K M →ₗ[K] W)
    (hf : ∀ (u : (Module.End K M)ˣ) (A : Module.End K M), f (↑u * A * ↑u⁻¹) = f A) :
    ∃! c : K, φ = c • 1 ∧ f φ = (3 * c) • f P := by
  obtain ⟨c, hc, huniq⟩ := highestWeightTwoField_linearMap_eq_scalar b hq0 hq φ hE hF hK
  refine ⟨c, ⟨hc, ?_⟩, fun d hd => huniq d hd.1⟩
  rw [highestWeightTwoField_invariantMap_eq_trace b f hf φ, hc, map_smul]
  have ht : LinearMap.trace K M (1 : Module.End K M) = (3 : K) := by
    rw [LinearMap.trace_eq_matrix_trace K b, LinearMap.toMatrix_one]
    simp
  rw [ht, smul_eq_mul, mul_comm]


end TauCeti
