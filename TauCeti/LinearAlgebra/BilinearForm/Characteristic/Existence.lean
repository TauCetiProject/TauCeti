/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Characteristic.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric.BooleanRing
import TauCeti.RingTheory.Ideal.Quotient.BooleanRing

/-!
# Existence of characteristic vectors on finite free modules

Without assuming perfection, every symmetric bilinear form `B` on a finite free `R`-module admits
a characteristic vector (`LinearMap.BilinForm.IsSymm.exists_isCharacteristic_of_finite`), provided
`c ^ 2 ≡ c` modulo `2` for every `c : R`.

Reduction modulo `2` produces a symmetric linear system `A *ᵥ u = A.diag` over the Boolean ring
`R ⧸ (2)`, solved via `Matrix.IsSymm.exists_mulVec_eq_diag`.

## Main results

* `LinearMap.BilinForm.IsSymm.exists_isCharacteristic_of_finite`: any symmetric form on a finite
  free module has a characteristic vector, without assuming perfection.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II and Appendix 4.
-/

public section

open Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

/-- **Existence of characteristic vectors on finite free modules.** If `c ^ 2 ≡ c` modulo `2` for
every `c : R`, then every symmetric bilinear form on a finite free `R`-module has a characteristic
vector, without assuming perfection. -/
theorem IsSymm.exists_isCharacteristic_of_finite [Free R M] [Module.Finite R M]
    (hB : B.IsSymm) (h2 : ∀ c : R, (2 : R) ∣ c ^ 2 - c) : ∃ w, B.IsCharacteristic w := by
  let _ := Module.Free.ChooseBasisIndex.fintype R M
  let b := Free.chooseBasis R M
  let I : Ideal R := Ideal.span {(2 : R)}
  let _ : BooleanRing (R ⧸ I) :=
    Ideal.Quotient.booleanRing I fun c ↦ by
      simpa [sq] using Ideal.mem_span_singleton.mpr (h2 c)
  let A : Matrix (Free.ChooseBasisIndex R M) (Free.ChooseBasisIndex R M) (R ⧸ I) :=
    Matrix.of fun i j ↦ Ideal.Quotient.mk I (B (b i) (b j))
  have hA : A.IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ congrArg (Ideal.Quotient.mk I) (hB.eq (b j) (b i))
  obtain ⟨u, hu⟩ := hA.exists_mulVec_eq_diag
  choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (u i)
  let w : M := ∑ i, c i • b i
  refine ⟨w, (hB.isCharacteristic_iff_forall_basis h2 b).2 fun j ↦ ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have hj : Ideal.Quotient.mk I (∑ i, c i * B (b i) (b j)) =
      Ideal.Quotient.mk I (B (b j) (b j)) := by
    have h := congrFun hu j
    simp only [Matrix.mulVec, dotProduct, Matrix.diag_apply, A, Matrix.of_apply, ← hc, ← map_mul,
      ← map_sum] at h
    refine (congrArg (Ideal.Quotient.mk I) (Finset.sum_congr rfl fun i _ ↦ ?_)).trans h
    rw [mul_comm, hB.eq (b i) (b j)]
  have hwj : B w (b j) = ∑ i, c i * B (b i) (b j) := by
    simp only [w, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hwj]
  exact hj

end LinearMap.BilinForm
