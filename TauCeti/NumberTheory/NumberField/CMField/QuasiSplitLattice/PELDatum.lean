/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PELDatum.Rational
public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice
public import TauCeti.NumberTheory.NumberField.CMField.SymplecticOLattice
import TauCeti.NumberTheory.NumberField.CMField.Trace

/-!
# The PEL datum of a unitary similitude datum

Let `F` be a CM field, `n ≥ 1`, and let `L` be the lattice in `V = F^(2n)` of a unitary similitude
datum: an `𝓞 F`-lattice which is self-dual for the alternating form `(x, y) = tr_{F/ℚ} ⟨x, y⟩`,
where `⟨x, y⟩ = ∑ᵢ (x_i star y_(2n-1-i) - x_(2n-1-i) star y_i)`, the sum over `0 ≤ i < n`. This file
constructs the integral PEL datum `(𝓞 F, star, L, (·,·), h)` for a standard complex structure `h`.

The complex structure is rational: `h(i)` is the real extension of the `F`-linear map
`J : V → V` with `(J x)_i = -x_(2n-1-i)` and `(J x)_(2n-1-i) = x_i` for `0 ≤ i < n`. It preserves
the alternating form, and `(x, J x) = tr_{F/ℚ} ∑ₖ x_k star x_k` is positive for `x ≠ 0`.

At an embedding of `F` in `ℂ`, the space `V` becomes `ℂ^(2n)`, on which `J` acts by `i` on the
subspace `x_i = i x_(2n-1-i)`, `0 ≤ i < n`, and by `-i` on the subspace `x_i = -i x_(2n-1-i)`. Both
have dimension `n`, so the datum has signature `(n, n)` at every embedding.

## Main definitions

* `TauCeti.quasiSplitComplexStructure F n`: the `F`-linear map `J`.
* `TauCeti.UnitarySimilitudeDatum.pelDatum`: the integral PEL datum of a unitary similitude datum
  with the complex structure `J`.

## Main results

* `TauCeti.quasiSplitPairing_quasiSplitComplexStructure_self`: `(x, J x) = ∑ₖ tr (x_k star x_k)`.
* `TauCeti.UnitarySimilitudeDatum.dualIndex_pelDatum`: the lattice of the datum is self-dual.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1.
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField
open scoped TensorProduct

namespace TauCeti

variable (R : Type*) [CommRing R] (n : ℕ)

/-! ### The standard complex structure -/

/-- **The standard complex structure on `R^(2n)`**, for a commutative ring `R`: the `R`-linear map
`J` with matrix `-Q`, for the antidiagonal matrix `Q = TauCeti.JAntidiag n R`. For a CM field `R`,
the matrix `Q` is that of the skew-hermitian form. -/
def quasiSplitComplexStructure : (Fin (n + n) → R) →ₗ[R] (Fin (n + n) → R) :=
  (-JAntidiag n R).mulVecLin

variable {R n}

theorem quasiSplitComplexStructure_apply (x : Fin (n + n) → R) :
    quasiSplitComplexStructure R n x = -(JAntidiag n R *ᵥ x) := by
  simp [quasiSplitComplexStructure]

/-- The first `n` coordinates of `J x` are `(J x)_i = -x_(2n-1-i)`, for `0 ≤ i < n`. -/
@[simp]
theorem quasiSplitComplexStructure_castAdd (x : Fin (n + n) → R) (i : Fin n) :
    quasiSplitComplexStructure R n x (i.castAdd n) = -x (i.rev.addNat n) := by
  simp [quasiSplitComplexStructure_apply]

/-- The last `n` coordinates of `J x` are `(J x)_(n+i) = x_(n-1-i)`, for `0 ≤ i < n`. -/
@[simp]
theorem quasiSplitComplexStructure_addNat (x : Fin (n + n) → R) (i : Fin n) :
    quasiSplitComplexStructure R n x (i.addNat n) = x (i.rev.castAdd n) := by
  simp [quasiSplitComplexStructure_apply]

/-- The standard complex structure has square `-1`. -/
@[simp]
theorem quasiSplitComplexStructure_quasiSplitComplexStructure (x : Fin (n + n) → R) :
    quasiSplitComplexStructure R n (quasiSplitComplexStructure R n x) = -x := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;> simp [Fin.natAdd_eq_addNat]

variable {F : Type*} [Field F]

section Pairing

variable [NumberField F] [IsCMField F]

/-- **The standard complex structure preserves the alternating form.** -/
theorem quasiSplitPairing_quasiSplitComplexStructure_quasiSplitComplexStructure
    (x y : Fin (n + n) → F) :
    quasiSplitPairing F n (quasiSplitComplexStructure F n x) (quasiSplitComplexStructure F n y) =
      quasiSplitPairing F n x y := by
  simp only [quasiSplitPairing_apply, quasiSplitComplexStructure_castAdd,
    quasiSplitComplexStructure_addNat, Fin.rev_rev, star_neg]
  congr! 2 with i
  ring

/-- **The alternating form composed with the standard complex structure** is the sum of the trace
forms `x_k ↦ tr (x_k star x_k)` of the coordinates. -/
theorem quasiSplitPairing_quasiSplitComplexStructure_self (x : Fin (n + n) → F) :
    quasiSplitPairing F n x (quasiSplitComplexStructure F n x) =
      ∑ k, Algebra.trace ℚ F (x k * star (x k)) := by
  rw [quasiSplitPairing_apply, map_sum, Fin.sum_univ_add, ← Equiv.sum_comp Fin.revPerm
    fun i ↦ Algebra.trace ℚ F (x (i.natAdd n) * star (x (i.natAdd n))), ← Finset.sum_add_distrib]
  simp [Fin.natAdd_eq_addNat]

/-- The alternating form composed with the standard complex structure is positive definite. -/
theorem quasiSplitPairing_quasiSplitComplexStructure_self_pos {x : Fin (n + n) → F} (hx : x ≠ 0) :
    0 < quasiSplitPairing F n x (quasiSplitComplexStructure F n x) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  rw [quasiSplitPairing_quasiSplitComplexStructure_self]
  exact Finset.sum_pos' (fun _ _ ↦ trace_mul_star_nonneg _)
    ⟨k, Finset.mem_univ k, trace_mul_star_pos hk⟩

end Pairing

/-! ### The PEL datum -/

namespace UnitarySimilitudeDatum

variable [NumberField F] [IsCMField F] [NeZero n] (D : UnitarySimilitudeDatum F n)

/-- **The integral PEL datum of a unitary similitude datum**: the ring of integers of the CM field
`F` with complex conjugation, the self-dual lattice in `F^(2n)` with the alternating form
`tr_{F/ℚ} ⟨x, y⟩`, and the complex structure which extends
`TauCeti.quasiSplitComplexStructure F n`. -/
def pelDatum : IntegralPELDatum (StarOrder.integralClosure F) (Fin (n + n) → F) :=
  .ofRatComplexStructure (fun _ ↦ semisimpleReducedTrace_mul_star_pos)
    D.ofRingOfIntegers ((quasiSplitComplexStructure F n).restrictScalars ℚ)
    (fun x ↦ by simp)
    -- rewriting keeps the type of this proof as stated, so that `simp` can unfold the datum
    (fun a x ↦ by rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_smul])
    (by simpa using quasiSplitPairing_quasiSplitComplexStructure_quasiSplitComplexStructure)
    (by simpa using fun _ ↦ quasiSplitPairing_quasiSplitComplexStructure_self_pos)

@[simp]
theorem lattice_pelDatum : D.pelDatum.lattice = D.ofRingOfIntegers :=
  IntegralPELDatum.ofRatComplexStructure_lattice ..

/-- The complex structure of the datum is the real extension of the standard one. -/
@[simp]
theorem pelDatum_J_tmul (r : ℝ) (x : Fin (n + n) → F) :
    D.pelDatum.J (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] quasiSplitComplexStructure F n x := by
  simp [pelDatum]

/-- **The lattice of the PEL datum of a unitary similitude datum is self-dual.** -/
theorem dualIndex_pelDatum : D.pelDatum.lattice.dualIndex = 1 := by
  simp

-- The field `F` acts faithfully on `F^(2n)`, so the integral datum determines a rational PEL datum.
example : (D.pelDatum.toRational inferInstance).pairing = quasiSplitPairing F n := by
  simp

end UnitarySimilitudeDatum

end TauCeti
