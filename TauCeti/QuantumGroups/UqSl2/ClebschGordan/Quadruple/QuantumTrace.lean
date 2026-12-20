/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Quadruple.Recoupling
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Schur
public import TauCeti.LinearAlgebra.Trace.Pi

/-! # Quantum traces in complete fourfold channel coordinates

Arbitrary native Uq endomorphisms can mix equivalent coupled channels. Their
quantum traces depend on the diagonal channel compressions, weighted by the
signed ladder quantum dimensions. Full recoupling preserves this observable.

## References

* C. Kassel, *Quantum Groups*, Chapters VII and XIV, for recoupling and quantum traces.
-/

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {m n p r : ℕ} {ε δ ζ θ : ℤˣ}

variable (φ : Module.End (UqSl2 q)
  (Tensor ℂ (UqSl2 q)
    (Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (LadderModule q p ζ)) (LadderModule q r θ)))

/-- Diagonal compression of a genuine fourfold endomorphism in a normalized coupled channel. -/
def clebschGordanQuadLeftCompression (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1)) :
    Module.End (UqSl2 q)
      (LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
        (((ε * δ) * ζ) * θ)) := by
  let e := clebschGordanQuadLeftEquiv (m := m) (n := n) (p := p) (r := r)
    (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq
  let f := (e.symm.toLinearMap.comp φ).comp e.toLinearMap
  exact (((LinearMap.proj k).comp (LinearMap.proj j)).comp
    ((LinearMap.proj i).comp f)).comp
      ((LinearMap.single _ _ i).comp ((LinearMap.single _ _ j).comp (LinearMap.single _ _ k)))

/-- Compression is the actual projection of the transported operator applied to one channel. -/
@[simp] theorem clebschGordanQuadLeftCompression_apply (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1))
    (x : LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      (((ε * δ) * ζ) * θ)) :
    clebschGordanQuadLeftCompression φ hq i j k x =
      (clebschGordanQuadLeftEquiv hq).symm
        (φ (clebschGordanQuadLeftEquiv hq (Pi.single i (Pi.single j (Pi.single k x))))) i j k := by
  simp [clebschGordanQuadLeftCompression, LinearMap.comp_apply]

private theorem trace_twist_ladder (hq : IsGenericQuantumParameter q)
    {d : ℕ} {σ : ℤˣ} (f : Module.End (UqSl2 q) (LadderModule q d σ)) :
    LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ f.restrictScalars ℂ) =
      schurScalar f * ((σ : ℂ) * quantumInteger q ((d : ℤ) + 1)) := by
  have hf : Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ f.restrictScalars ℂ =
      schurScalar f • rep q d σ (kInv q) := by
    ext x
    simp [LinearMap.comp_apply, apply_eq_schurScalar_smul hq, ← smul_def]
  rw [hf, map_smul, trace_rep_kInv hq.sub_inv_ne_zero]
  rfl

/-- The quantum trace of every genuine fourfold endomorphism is the finite weighted sum of
its normalized diagonal channel Schur scalars, including all repeated simple channels. -/
theorem trace_kInv_comp_eq_sum_clebschGordanQuadLeft (hq : IsGenericQuantumParameter q) :
    LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ φ.restrictScalars ℂ) =
      ∑ i : Fin (min m n + 1), ∑ j : Fin (min (m + n - 2 * (i : ℕ)) p + 1),
        ∑ k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1),
          schurScalar (clebschGordanQuadLeftCompression φ hq i j k) *
            (((((ε * δ) * ζ) * θ : ℤˣ) : ℂ) * quantumInteger q
              ((m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ) : ℕ) + 1)) := by
  classical
  let e := clebschGordanQuadLeftEquiv (m := m) (n := n) (p := p) (r := r)
    (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq
  let f := (e.symm.toLinearMap.comp φ).comp e.toLinearMap
  let T := Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ f.restrictScalars ℂ
  let b := Pi.basis fun i : Fin (min m n + 1) =>
    Pi.basis fun j : Fin (min (m + n - 2 * (i : ℕ)) p + 1) =>
      Pi.basis fun k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1) =>
        basis q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
          (((ε * δ) * ζ) * θ)
  have ht : LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ φ.restrictScalars ℂ) =
      LinearMap.trace ℂ _ T := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (b.map (e.restrictScalars ℂ)),
      LinearMap.trace_eq_matrix_trace ℂ b]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, T, f]
  rw [ht]
  rw [LinearMap.trace_pi]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_pi]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.trace_pi]
  apply Finset.sum_congr rfl
  intro k _
  have h : (LinearMap.proj k) ∘ₗ
      ((LinearMap.proj j) ∘ₗ ((LinearMap.proj i) ∘ₗ T ∘ₗ LinearMap.single ℂ _ i) ∘ₗ
        LinearMap.single ℂ _ j) ∘ₗ LinearMap.single ℂ _ k =
      Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ
        (clebschGordanQuadLeftCompression φ hq i j k).restrictScalars ℂ := by
    ext x
    simp [T, clebschGordanQuadLeftCompression, f, e, LinearMap.comp_apply]
  rw [h]
  exact trace_twist_ladder hq _

/-- Full normalized recoupling preserves the quantum trace of a genuine fourfold operator.
The right channel operator is the actual conjugate of the left tensor operator. -/
theorem trace_kInv_comp_clebschGordanQuadRecoupling (hq : IsGenericQuantumParameter q) :
    LinearMap.trace ℂ (ClebschGordanQuadRight q m n p r ε δ ζ θ)
      (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ
        (((clebschGordanQuadRecouplingEquiv hq).toLinearMap.comp
          (((clebschGordanQuadLeftEquiv hq).symm.toLinearMap.comp φ).comp
            (clebschGordanQuadLeftEquiv hq).toLinearMap)).comp
              (clebschGordanQuadRecouplingEquiv hq).symm.toLinearMap).restrictScalars ℂ) =
      LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ _ (kInv q) ∘ₗ φ.restrictScalars ℂ) := by
  classical
  let e := clebschGordanQuadLeftEquiv (m := m) (n := n) (p := p) (r := r)
    (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq
  let R := clebschGordanQuadRecouplingEquiv (m := m) (n := n) (p := p) (r := r)
    (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq
  let b := Pi.basis fun i : Fin (min m n + 1) =>
    Pi.basis fun j : Fin (min (m + n - 2 * (i : ℕ)) p + 1) =>
      Pi.basis fun k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1) =>
        basis q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
          (((ε * δ) * ζ) * θ)
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.map (R.restrictScalars ℂ)),
    LinearMap.trace_eq_matrix_trace ℂ (b.map (e.restrictScalars ℂ))]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, R, e]

end TauCeti.UqSl2
