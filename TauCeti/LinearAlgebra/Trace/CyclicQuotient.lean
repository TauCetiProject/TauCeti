/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.CyclicQuotient
public import TauCeti.LinearAlgebra.Trace.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Trace factorization of cyclic and all-unit invariant endomorphism maps

The results concern endomorphisms of a finite free module over a commutative ring, and
invariance under its full general linear group. They use the existing commutator submodule
and cyclic quotient. Rank-one coordinate statements use a chosen basis index, without division
by the dimension.
The intrinsic statements choose no basis or index. Faithfulness excludes a zero module over a
nontrivial ring in unique factorization, while allowing the trivial-ring case.
-/

public noncomputable section
namespace TauCeti
open Module
variable {K : Type*} [CommRing K] {W : Type*} [AddCommGroup W] [Module K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι K

private theorem matrix_unitInvariant_cyclic (f : Mat →ₗ[K] W)
    (hf : ∀ (u : Matˣ) (A : Mat), f ((↑u : Mat) * A * (↑u⁻¹ : Mat)) = f A) :
    ∀ A B : Mat, f (A * B) = f (B * A) := by
  intro A B
  let D : Mat →ₗ[K] W :=
    f.comp (LinearMap.mulRight K A) - f.comp (LinearMap.mulLeft K A)
  have hu (u : Matˣ) : D ↑u = 0 := by
    change f (u.val * A) - f (A * u.val) = 0
    apply sub_eq_zero.mpr
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hf u (A * u.val)
  have h1 : D 1 = 0 := hu 1
  have hoff (i j : ι) (hij : i ≠ j) : D (Matrix.single i j 1) = 0 := by
    let t : Matrix.TransvectionStruct ι K := ⟨i, j, hij, 1⟩
    let u : Matˣ := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩
    have h := hu u
    change D (1 + Matrix.single i j 1) = 0 at h
    simpa only [map_add, h1, zero_add] using h
  have hdiag (i : ι) : D (Matrix.single i i 1) = 0 := by
    by_cases hsub : Subsingleton ι
    · let := hsub
      have hs : Matrix.single i i (1 : K) = (1 : Mat) := by
        ext a b
        simp [Matrix.one_apply, Subsingleton.elim a i, Subsingleton.elim b i]
      rw [hs]
      exact h1
    · let : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨j, hj⟩ := exists_ne i
      let t : Matrix.TransvectionStruct ι K := ⟨i, j, hj.symm, 1⟩
      let s : Matrix.TransvectionStruct ι K := ⟨j, i, hj, 1⟩
      let u : Matˣ := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩
      let v : Matˣ := ⟨s.toMatrix, s.inv.toMatrix, s.mul_inv, s.inv_mul⟩
      have h := hu (u * v)
      change D ((1 + Matrix.single i j 1) * (1 + Matrix.single j i 1)) = 0 at h
      simpa only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
        map_add, h1, hoff i j hj.symm, hoff j i hj, zero_add, add_zero] using h
  have hD : D = 0 := by
    apply (Matrix.stdBasis K ι ι).ext
    rintro ⟨i, j⟩
    rw [Matrix.stdBasis_eq_single]
    change D (Matrix.single i j 1) = 0
    by_cases hij : i = j
    · subst j; exact hdiag i
    · exact hoff i j hij
  have h := congrArg (fun d : Mat →ₗ[K] W => d B) hD
  change f (B * A) - f (A * B) = 0 at h
  exact (sub_eq_zero.mp h).symm

variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module.Free K M] [Module.Finite K M]

/-- The commutator submodule of finite free endomorphisms is the kernel of ordinary trace. -/
theorem end_commutatorSubmodule_eq_ker_trace :
    commutatorSubmodule K (Module.End K M) = LinearMap.ker (LinearMap.trace K M) := by
  nontriviality K
  let b := Module.Free.chooseBasis K M
  ext A
  let E := Matrix.toLinAlgEquiv b
  rw [← algEquiv_apply_mem_commutatorSubmodule_iff E.symm]
  rw [mem_commutatorSubmodule_matrix_iff, LinearMap.mem_ker]
  have ht := Matrix.trace_toLin_eq (E.symm A) b
  change LinearMap.trace K M (E (E.symm A)) = Matrix.trace (E.symm A) at ht
  rw [E.apply_symm_apply] at ht
  rw [ht]

/-- Cyclic maps to arbitrary scalar modules factor uniquely through ordinary trace. -/
theorem end_cyclicMap_iff [FaithfulSMul K M] (f : Module.End K M →ₗ[K] W) :
    (∀ A B : Module.End K M, f (A * B) = f (B * A)) ↔
      ∃! g : K →ₗ[K] W, f = g.comp (LinearMap.trace K M) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · let : Subsingleton W := Module.subsingleton K W
    constructor
    · intro _
      exact ⟨0, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
    · intro _ A B
      exact Subsingleton.elim _ _
  · let : Nontrivial M := by
      apply not_subsingleton_iff_nontrivial.mp
      intro hM
      let := hM
      exact zero_ne_one (eq_of_smul_eq_smul (α := M) (m₁ := (0 : K)) (m₂ := (1 : K))
        fun _ => Subsingleton.elim _ _)
    constructor
    · intro hf
      have hker : LinearMap.ker (LinearMap.trace K M) ≤ LinearMap.ker f := by
        rw [← end_commutatorSubmodule_eq_ker_trace (K := K) (M := M)]
        exact (commutatorSubmodule_le_ker_iff f).mpr hf
      let e := (LinearMap.trace K M).quotKerEquivOfSurjective LinearMap.trace_surjective
      let g := ((LinearMap.ker (LinearMap.trace K M)).liftQ f hker).comp e.symm.toLinearMap
      have hg : f = g.comp (LinearMap.trace K M) := by
        ext A
        change f A = (LinearMap.ker (LinearMap.trace K M)).liftQ f hker
          (e.symm (LinearMap.trace K M A))
        have he : e (Submodule.Quotient.mk A) = LinearMap.trace K M A :=
          LinearMap.quotKerEquivOfSurjective_apply_mk _ _ A
        rw [← he, e.symm_apply_apply]
        rfl
      refine ⟨g, hg, ?_⟩
      intro h hh
      apply LinearMap.ext
      intro c
      obtain ⟨A, rfl⟩ := LinearMap.trace_surjective (R := K) (M := M) c
      exact (congrArg (fun F : Module.End K M →ₗ[K] W => F A) hh).symm.trans
        (congrArg (fun F : Module.End K M →ₗ[K] W => F A) hg)
    · rintro ⟨g, rfl, _⟩ A B
      simp only [LinearMap.comp_apply, LinearMap.trace_mul_comm]

/-- All-unit conjugation invariance implies cyclicity on the full endomorphism algebra. -/
theorem end_unitInvariant_cyclic (f : Module.End K M →ₗ[K] W)
    (hf : ∀ (u : (Module.End K M)ˣ) (A : Module.End K M), f (↑u * A * ↑u⁻¹) = f A) :
    ∀ A B : Module.End K M, f (A * B) = f (B * A) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · let : Subsingleton W := Module.subsingleton K W
    intro A B
    exact Subsingleton.elim _ _
  · let b := Module.Free.chooseBasis K M
    let E := Matrix.toLinAlgEquiv b
    let F : Matrix (Module.Free.ChooseBasisIndex K M)
        (Module.Free.ChooseBasisIndex K M) K →ₗ[K] W :=
      f.comp E.toLinearMap
    have hi (u : (Matrix (Module.Free.ChooseBasisIndex K M) (Module.Free.ChooseBasisIndex K M) K)ˣ)
        (X : Matrix (Module.Free.ChooseBasisIndex K M) (Module.Free.ChooseBasisIndex K M) K) :
        F (u.val * X * (u⁻¹).val) = F X := by
      simpa [F, map_mul] using hf (Units.map E.toAlgHom.toMonoidHom u) (E X)
    intro A B
    simpa [F, map_mul] using matrix_unitInvariant_cyclic F hi (E.symm A) (E.symm B)

/-- Maps invariant under every invertible linear change factor uniquely through trace. -/
theorem end_unitInvariant_iff [FaithfulSMul K M] (f : Module.End K M →ₗ[K] W) :
    (∀ (u : (Module.End K M)ˣ) (A : Module.End K M), f (↑u * A * ↑u⁻¹) = f A) ↔
      ∃! g : K →ₗ[K] W, f = g.comp (LinearMap.trace K M) := by
  constructor
  · intro hf
    exact (end_cyclicMap_iff f).mp (end_unitInvariant_cyclic f hf)
  · rintro ⟨g, rfl, _⟩ u A
    simp only [LinearMap.comp_apply, LinearMap.trace_conj]

/-- The standard cyclic quotient of endomorphisms is identified with the scalar ring by trace. -/
@[expose] def endCyclicQuotientTraceEquiv [FaithfulSMul K M] :
    cyclicQuotient K (Module.End K M) ≃ₗ[K] K := by
  classical
  by_cases hK : Subsingleton K
  · let := hK
    let : Subsingleton M := Module.subsingleton K M
    exact LinearEquiv.ofSubsingleton _ _
  · let : Nontrivial K := not_subsingleton_iff_nontrivial.mp hK
    let : Nontrivial M := by
      apply not_subsingleton_iff_nontrivial.mp
      intro hM
      let := hM
      exact zero_ne_one (eq_of_smul_eq_smul (α := M) (m₁ := (0 : K)) (m₂ := (1 : K))
        fun _ => Subsingleton.elim _ _)
    exact (commutatorSubmodule K (Module.End K M)).quotEquivOfEq
      (LinearMap.ker (LinearMap.trace K M)) 
        (end_commutatorSubmodule_eq_ker_trace (K := K) (M := M)) |>.trans
        ((LinearMap.trace K M).quotKerEquivOfSurjective LinearMap.trace_surjective)

/-- The standard cyclic quotient coordinate of an endomorphism is its ordinary trace. -/
theorem endCyclicQuotientTraceEquiv_apply [FaithfulSMul K M] (A : Module.End K M) :
    endCyclicQuotientTraceEquiv (K := K) (M := M) (Submodule.Quotient.mk A) =
      LinearMap.trace K M A := by
  classical
  by_cases hK : Subsingleton K
  · let := hK
    exact Subsingleton.elim _ _
  · simp only [endCyclicQuotientTraceEquiv, dite_eq_right hK, LinearEquiv.trans_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Two standard cyclic quotient classes agree exactly when their traces agree. -/
theorem endCyclicQuotient_mk_eq_mk_iff (A B : Module.End K M) :
    (Submodule.Quotient.mk A : cyclicQuotient K (Module.End K M)) = Submodule.Quotient.mk B ↔
      LinearMap.trace K M A = LinearMap.trace K M B := by
  rw [Submodule.Quotient.eq, end_commutatorSubmodule_eq_ker_trace (K := K) (M := M),
    LinearMap.mem_ker,
    map_sub, sub_eq_zero]

variable (b : Basis ι K M) (i₀ : ι)
local notation "P" => Matrix.toLinAlgEquiv b (Matrix.single i₀ i₀ (1 : K))

omit [Module.Free K M] [Module.Finite K M] in
/-- A cyclic map is determined by its value on one rank-one basis projection. -/
theorem end_cyclicMap_eq_trace (f : Module.End K M →ₗ[K] W)
    (hf : ∀ A B : Module.End K M, f (A * B) = f (B * A)) (A : Module.End K M) :
    f A = LinearMap.trace K M A • f P  := by
  let : Module.Free K M := Module.Free.of_basis b
  let : Module.Finite K M := Module.Finite.of_basis b
  rcases subsingleton_or_nontrivial K with _ | _
  · let : Subsingleton W := Module.subsingleton K W
    exact Subsingleton.elim _ _
  · let : Nontrivial M := ⟨⟨b i₀, 0, b.ne_zero i₀⟩⟩
    let : FaithfulSMul K M := by
      refine ⟨fun {r s} h => ?_⟩
      have hi := congrArg (fun x : M => b.repr x i₀) (h (b i₀))
      simpa using hi
    obtain ⟨g, rfl, _⟩ := (end_cyclicMap_iff f).mp hf
    have hP : LinearMap.trace K M P = 1 := by
      exact (Matrix.trace_toLin_eq (Matrix.single i₀ i₀ (1 : K)) b).trans (by simp)
    simp [hP, ← map_smul]

omit [Module.Free K M] [Module.Finite K M] in
/-- Full-general-linear-group invariance gives the ordinary rank-one trace coordinate. -/
theorem end_unitInvariant_eq_trace (f : Module.End K M →ₗ[K] W)
    (hf : ∀ (u : (Module.End K M)ˣ) (A : Module.End K M), f (↑u * A * ↑u⁻¹) = f A)
    (A : Module.End K M) : f A = LinearMap.trace K M A • f P  := by
  let : Module.Free K M := Module.Free.of_basis b
  let : Module.Finite K M := Module.Finite.of_basis b
  exact end_cyclicMap_eq_trace b i₀ f (end_unitInvariant_cyclic f hf) A


end TauCeti
