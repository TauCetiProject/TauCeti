/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Projection

/-!
# Quantum traces of actual signed Clebsch–Gordan channels

The trace of an arbitrary tensor-module endomorphism is the sum of its channel Schur scalars
weighted by the corresponding signed ladder traces. In particular, the quantum trace of each
normalized channel projector is its signed quantum dimension. Finite weighted channel
observables and arbitrary tensor intertwiners use the same compression formula.

## Main results

* `trace_lsmul_comp_clebschGordanChannel`: arbitrary algebra-element twisted trace localized at a
  normalized signed channel.
* `trace_kInv_comp_clebschGordanChannel`: signed quantum dimension of a normalized projector.
* `trace_kInv_comp_clebschGordanChannel_sum`: finite weighted binary channel observable trace.
* `trace_kInv_comp_clebschGordanTensorEnd`: quantum trace of any actual binary tensor intertwiner.
* `trace_kInv_comp_casimirPolynomial_comp`: polynomial Casimir observable quantum trace followed
  by an arbitrary tensor intertwiner.
* `trace_kInv_comp_casimirPolynomial`: polynomial Casimir quantum trace from signed eigenvalues.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, for the signed
  Clebsch–Gordan decomposition, and Chapter XIV, for quantum traces and quantum dimensions.
-/

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {m n : ℕ} {ε δ : ℤˣ}

private theorem trace_rep_comp_ladderEnd (hq : IsGenericQuantumParameter q)
    {d : ℕ} {σ : ℤˣ} (a : UqSl2 q)
    (f : Module.End (UqSl2 q) (LadderModule q d σ)) :
    LinearMap.trace ℂ _ ((rep q d σ a).comp (f.restrictScalars ℂ)) =
      schurScalar f * LinearMap.trace ℂ _ (rep q d σ a) := by
  have hf : (rep q d σ a).comp (f.restrictScalars ℂ) =
      schurScalar f • rep q d σ a := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      apply_eq_schurScalar_smul hq f, map_smul, LinearMap.smul_apply]
  rw [hf, map_smul]
  rfl

/-- A twisted trace localized at a signed channel is its compression scalar times the ladder
trace of the twisting algebra element. -/
theorem trace_lsmul_comp_clebschGordanChannel (hq : IsGenericQuantumParameter q)
    (a : UqSl2 q) (j : Fin (min m n + 1))
    (φ : Module.End (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))) :
    LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ a ∘ₗ
      (((clebschGordanInclusion hq j).comp (clebschGordanProjection hq j)).comp φ).restrictScalars
        ℂ) =
      schurScalar (((clebschGordanProjection hq j).comp φ).comp
        (clebschGordanInclusion hq j)) *
      LinearMap.trace ℂ _ (rep q (m + n - 2 * (j : ℕ)) (ε * δ) a) := by
  let i := (clebschGordanInclusion (ε := ε) (δ := δ) hq j).restrictScalars ℂ
  let p := (clebschGordanProjection (ε := ε) (δ := δ) hq j).restrictScalars ℂ
  let ρ := Algebra.lsmul ℂ ℂ
    (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) a
  have hcomm : (p.comp (φ.restrictScalars ℂ)).comp (ρ.comp i) =
      (rep q (m + n - 2 * (j : ℕ)) (ε * δ) a).comp
        ((((clebschGordanProjection hq j).comp φ).comp
          (clebschGordanInclusion hq j)).restrictScalars ℂ) := by
    ext x
    simp [p, i, ρ, LinearMap.comp_apply, Algebra.lsmul_apply, ← smul_def]
  calc
    _ = LinearMap.trace ℂ _ ((p.comp (φ.restrictScalars ℂ)).comp (ρ.comp i)) := by
      exact LinearMap.trace_comp_comm' (p.comp (φ.restrictScalars ℂ)) (ρ.comp i)
    _ = _ := by rw [hcomm]; exact trace_rep_comp_ladderEnd hq a _

/-- The quantum trace of a normalized signed channel projector is its signed quantum dimension. -/
theorem trace_kInv_comp_clebschGordanChannel (hq : IsGenericQuantumParameter q)
    (j : Fin (min m n + 1)) :
    LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ
      ((clebschGordanInclusion (ε := ε) (δ := δ) hq j).comp
        (clebschGordanProjection hq j)).restrictScalars ℂ) =
      ((ε * δ : ℤˣ) : ℂ) * quantumInteger q ((m + n - 2 * (j : ℕ) : ℕ) + 1) := by
  simpa only [LinearMap.comp_id, LinearMap.comp_assoc,
    clebschGordanProjection_comp_inclusion_self, schurScalar_id, one_mul] using
    (trace_lsmul_comp_clebschGordanChannel (ε := ε) (δ := δ) hq (kInv q) j LinearMap.id).trans
      (congrArg (schurScalar _ * ·) (trace_rep_kInv hq.sub_inv_ne_zero))

/-- A finite weighted channel observable has the sum of its compressed signed quantum traces. -/
theorem trace_kInv_comp_clebschGordanChannel_sum (hq : IsGenericQuantumParameter q)
    (s : Finset (Fin (min m n + 1))) (c : Fin (min m n + 1) → ℂ)
    (φ : Module.End (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))) :
    LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ
      (∑ j ∈ s, c j • (((clebschGordanInclusion hq j).comp
        (clebschGordanProjection hq j)).comp φ)).restrictScalars ℂ) =
      ∑ j ∈ s, c j * schurScalar (((clebschGordanProjection hq j).comp φ).comp
        (clebschGordanInclusion hq j)) *
        ((ε * δ : ℤˣ) : ℂ) * quantumInteger q ((m + n - 2 * (j : ℕ) : ℕ) + 1) := by
  let T := Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
  let t : Module.End (UqSl2 q) T →ₗ[ℂ] ℂ := (LinearMap.trace ℂ T).comp
    ((LinearMap.llcomp ℂ T T T (Algebra.lsmul ℂ ℂ T (kInv q))).comp
      (LinearMap.restrictScalarsₗ (R := ℂ) (S := UqSl2 q) (R₁ := ℂ) (M := T) (N := T)))
  change t (∑ j ∈ s, c j • (((clebschGordanInclusion hq j).comp
    (clebschGordanProjection hq j)).comp φ)) = _
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  change c j * LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ
    (((clebschGordanInclusion hq j).comp (clebschGordanProjection hq j)).comp φ).restrictScalars
      ℂ) = _
  rw [trace_lsmul_comp_clebschGordanChannel hq, trace_rep_kInv hq.sub_inv_ne_zero]
  push_cast
  ring

/-- Every actual tensor-module endomorphism has the sum of its signed channel quantum traces. -/
theorem trace_kInv_comp_clebschGordanTensorEnd (hq : IsGenericQuantumParameter q)
    (φ : Module.End (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))) :
    LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ φ.restrictScalars ℂ) =
      ∑ j : Fin (min m n + 1),
        schurScalar (((clebschGordanProjection hq j).comp φ).comp
          (clebschGordanInclusion hq j)) * ((ε * δ : ℤˣ) : ℂ) *
          quantumInteger q ((m + n - 2 * (j : ℕ) : ℕ) + 1) := by
  have hφ : ∑ j : Fin (min m n + 1),
      ((clebschGordanInclusion (ε := ε) (δ := δ) hq j).comp
        (clebschGordanProjection hq j)).comp φ = φ := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using
      sum_clebschGordanInclusion_projection hq (φ x)
  simpa only [one_smul, one_mul, hφ] using
    trace_kInv_comp_clebschGordanChannel_sum hq Finset.univ (fun _ => 1) φ

private theorem aeval_casimir_eq_sum_channels (hq : IsGenericQuantumParameter q)
    (p : Polynomial ℂ) :
    Polynomial.aeval
      (Algebra.lsmul ℂ ℂ
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) (casimir q)) p =
      (∑ j : Fin (min m n + 1),
        p.eval (casimirScalar q ((ε * δ : ℤˣ) * q ^ (m + n - 2 * (j : ℕ)))) •
          ((clebschGordanInclusion (ε := ε) (δ := δ) hq j).comp
            (clebschGordanProjection hq j))).restrictScalars ℂ := by
  apply LinearMap.ext
  intro x
  conv_lhs => rw [← sum_clebschGordanInclusion_projection hq x]
  rw [map_sum]
  simp only [LinearMap.restrictScalars_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact Module.End.aeval_apply_of_mem_apply_eq_smul
    (f := Algebra.lsmul ℂ ℂ
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) (casimir q))
    (casimir_smul_clebschGordanInclusion hq j (clebschGordanProjection hq j x))

/-- At a generic parameter, a polynomial Casimir observable followed by any actual tensor
intertwiner has its finite signed channel quantum trace. -/
theorem trace_kInv_comp_casimirPolynomial_comp (hq : IsGenericQuantumParameter q)
    (p : Polynomial ℂ)
    (φ : Module.End (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))) :
    LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ
      (Polynomial.aeval (Algebra.lsmul ℂ ℂ _ (casimir q)) p ∘ₗ φ.restrictScalars ℂ)) =
      ∑ j : Fin (min m n + 1),
        p.eval (casimirScalar q ((ε * δ : ℤˣ) * q ^ (m + n - 2 * (j : ℕ)))) *
          schurScalar (((clebschGordanProjection hq j).comp φ).comp
            (clebschGordanInclusion hq j)) * ((ε * δ : ℤˣ) : ℂ) *
          quantumInteger q ((m + n - 2 * (j : ℕ) : ℕ) + 1) := by
  rw [aeval_casimir_eq_sum_channels hq p]
  have hcomp :
      (∑ j : Fin (min m n + 1),
        p.eval (casimirScalar q ((ε * δ : ℤˣ) * q ^ (m + n - 2 * (j : ℕ)))) •
          ((clebschGordanInclusion hq j).comp (clebschGordanProjection hq j))).comp φ =
        ∑ j : Fin (min m n + 1),
          p.eval (casimirScalar q ((ε * δ : ℤˣ) * q ^ (m + n - 2 * (j : ℕ)))) •
            (((clebschGordanInclusion hq j).comp (clebschGordanProjection hq j)).comp φ) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← LinearMap.restrictScalars_comp, hcomp]
  exact trace_kInv_comp_clebschGordanChannel_sum (ε := ε) (δ := δ) hq Finset.univ
      (fun j => p.eval (casimirScalar q ((ε * δ : ℤˣ) * q ^ (m + n - 2 * (j : ℕ))))) φ

/-- The quantum trace of any polynomial in the actual binary Casimir action is the sum of its
channel eigenvalue evaluations times the signed quantum dimensions. -/
theorem trace_kInv_comp_casimirPolynomial (hq : IsGenericQuantumParameter q) (p : Polynomial ℂ) :
    LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ
      Polynomial.aeval
        (Algebra.lsmul ℂ ℂ
          (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) (casimir q)) p) =
      ∑ j : Fin (min m n + 1),
        p.eval (casimirScalar q ((ε * δ : ℤˣ) * q ^ (m + n - 2 * (j : ℕ)))) *
          ((ε * δ : ℤˣ) : ℂ) * quantumInteger q ((m + n - 2 * (j : ℕ) : ℕ) + 1) := by
  simpa only [LinearMap.restrictScalars_id, LinearMap.comp_id,
    clebschGordanProjection_comp_inclusion_self, schurScalar_id, mul_one] using
    trace_kInv_comp_casimirPolynomial_comp (ε := ε) (δ := δ) hq p LinearMap.id

end TauCeti.UqSl2
