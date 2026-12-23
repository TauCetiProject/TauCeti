/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The positive factor of the charged Heisenberg field

The inverse variable `t = z⁻¹` is represented by `Polynomial.X`. The positive factor
translates each oscillator generator of index `j` by `-B h v * t^(j+1)`. Extending
this linear assignment by `SymmetricAlgebra.lift` defines the action on every Fock
state without choosing a basis or a finite set of modes. Each output is a polynomial,
so it has finitely many inverse-variable coefficients.

E. Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4, §3.3,
printed page 875-13 writes the positive factor as `exp(-λ Σ n>0 (bₙ/n) z⁻ⁿ)`.
The positive mode `j+1` contracts a generator by `(j+1) B h v`, cancelling its
denominator. The source is over the complex numbers in rank one; the algebraic
translation defined here works over any commutative ring and module. Only this
one factor is constructed here, not the complete charged field.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The scalar contraction polynomial of all positive modes on a finite oscillator
generator vector. The finite support is that of the input, not a fixed mode cutoff. -/
def positiveExponentialContraction (B : LinearMap.BilinForm R H) (h : H) :
    (ℕ →₀ H) →ₗ[R] Polynomial (HeisenbergFockSpace R H) :=
  Finsupp.lsum R fun j =>
    (LinearMap.mulRight R (Polynomial.X ^ (j + 1))).comp
      ((Polynomial.CAlgHom (R := R) (A := HeisenbergFockSpace R H)).toLinearMap.comp
        ((Algebra.linearMap R (HeisenbergFockSpace R H)).comp (B h)))

/-- On a single oscillator the contraction is its pairing times `t^(j+1)`. -/
@[simp]
theorem positiveExponentialContraction_single (B : LinearMap.BilinForm R H)
    (h v : H) (j : ℕ) :
    positiveExponentialContraction B h (Finsupp.single j v) =
      Polynomial.C (algebraMap R (HeisenbergFockSpace R H) (B h v)) *
        Polynomial.X ^ (j + 1) := by
  simp [positiveExponentialContraction, Finsupp.lsum_single]

/-- The complete contraction is its canonical finite sum over the input support. -/
theorem positiveExponentialContraction_apply (B : LinearMap.BilinForm R H) (h : H)
    (v : ℕ →₀ H) :
    positiveExponentialContraction B h v = v.sum (fun j k ↦
      Polynomial.C (algebraMap R (HeisenbergFockSpace R H) (B h k)) *
        Polynomial.X ^ (j + 1)) := by
  simp [positiveExponentialContraction, Finsupp.lsum_apply, Function.comp_def]

/-- The positive exponential factor on all oscillator states, valued in polynomials
in the inverse variable. No rational-algebra assumption is needed for this translation. -/
def positiveExponential (B : LinearMap.BilinForm R H) (h : H) :
    HeisenbergFockSpace R H →ₐ[R] Polynomial (HeisenbergFockSpace R H) :=
  SymmetricAlgebra.lift
    ((Polynomial.CAlgHom (R := R) (A := HeisenbergFockSpace R H)).toLinearMap.comp
      (SymmetricAlgebra.ι R (ℕ →₀ H)) - positiveExponentialContraction B h)

/-- The positive factor on a generator subtracts its full finite-support contraction. -/
theorem positiveExponential_ι (B : LinearMap.BilinForm R H) (h : H) (v : ℕ →₀ H) :
    positiveExponential B h (SymmetricAlgebra.ι R (ℕ →₀ H) v) =
      Polynomial.C (SymmetricAlgebra.ι R (ℕ →₀ H) v) -
        positiveExponentialContraction B h v := by
  simp [positiveExponential]

/-- The generator formula with the source's negative sign. -/
@[simp]
theorem positiveExponential_ι_single (B : LinearMap.BilinForm R H) (h v : H) (j : ℕ) :
    positiveExponential B h (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j v)) =
      Polynomial.C (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j v)) -
        Polynomial.C (algebraMap R (HeisenbergFockSpace R H) (B h v)) *
          Polynomial.X ^ (j + 1) := by
  rw [positiveExponential_ι, positiveExponentialContraction_single]

/-- Multiplication by a generator has the full finite-support contraction as its commutator. -/
theorem positiveExponential_creation (B : LinearMap.BilinForm R H) (h : H)
    (v : ℕ →₀ H) (p : HeisenbergFockSpace R H) :
    Polynomial.C (SymmetricAlgebra.ι R (ℕ →₀ H) v) * positiveExponential B h p -
        positiveExponential B h (SymmetricAlgebra.ι R (ℕ →₀ H) v * p) =
      positiveExponentialContraction B h v * positiveExponential B h p := by
  rw [map_mul, positiveExponential_ι, sub_mul]
  ring

/-- Every positive factor fixes the vacuum. -/
@[simp]
theorem positiveExponential_one (B : LinearMap.BilinForm R H) (h : H) :
    positiveExponential B h 1 = 1 := map_one _

/-- The zero charge leaves each oscillator state as a constant polynomial. -/
@[simp]
theorem positiveExponential_zero (B : LinearMap.BilinForm R H) :
    positiveExponential B 0 = Polynomial.CAlgHom (R := R) := by
  apply SymmetricAlgebra.algHom_ext
  ext v
  simp [positiveExponential, positiveExponentialContraction]

/-- Extend the positive factor to polynomial coefficients while fixing the inverse variable. -/
def positiveExponentialExtend (B : LinearMap.BilinForm R H) (h : H) :
    Polynomial (HeisenbergFockSpace R H) →ₐ[R] Polynomial (HeisenbergFockSpace R H) :=
  Polynomial.eval₂AlgHom (positiveExponential B h) Polynomial.X (fun _ => Commute.all _ _)

/-- The coefficient extension applies the positive factor to constant polynomials. -/
@[simp]
theorem positiveExponentialExtend_C (B : LinearMap.BilinForm R H)
    (h : H) (p : HeisenbergFockSpace R H) :
    positiveExponentialExtend B h (Polynomial.C p) = positiveExponential B h p := by
  -- Expose eval₂AlgHom function projection as Polynomial.eval₂.
  change Polynomial.eval₂ (positiveExponential B h).toRingHom Polynomial.X _ = _
  simp

/-- The coefficient extension fixes the inverse variable. -/
@[simp]
theorem positiveExponentialExtend_X (B : LinearMap.BilinForm R H) (h : H) :
    positiveExponentialExtend B h Polynomial.X = Polynomial.X := by
  -- Expose eval₂AlgHom function projection as Polynomial.eval₂.
  change Polynomial.eval₂ (positiveExponential B h).toRingHom Polynomial.X _ = _
  simp

/-- Adding charges composes the full positive factors, with the inverse variable fixed. -/
theorem positiveExponential_add (B : LinearMap.BilinForm R H) (h k : H) :
    positiveExponential B (h + k) =
      (positiveExponentialExtend B h).comp (positiveExponential B k) := by
  apply SymmetricAlgebra.algHom_ext
  ext j v : 2
  simp
  ring

/-- Evaluating the inverse variable at zero recovers the original oscillator state. -/
theorem positiveExponential_eval_zero (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    (positiveExponential B h p).eval 0 = p := by
  have heq :
      (Polynomial.eval₂AlgHom (AlgHom.id R (HeisenbergFockSpace R H)) 0
        (fun _ => Commute.all _ _)).comp (positiveExponential B h) = AlgHom.id R _ := by
    apply SymmetricAlgebra.algHom_ext
    ext j v : 2
    simp [Polynomial.eval₂AlgHom]
  exact congrArg (fun f => f p) heq

/-- The constant coefficient is the original oscillator state. -/
@[simp]
theorem positiveExponential_coeff_zero (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    (positiveExponential B h p).coeff 0 = p := by
  rw [Polynomial.coeff_zero_eq_eval_zero, positiveExponential_eval_zero]

/-- The coefficient support is finite on every oscillator state. -/
theorem positiveExponential_finite_support (B : LinearMap.BilinForm R H)
    (h : H) (p : HeisenbergFockSpace R H) :
    {n : ℕ | (positiveExponential B h p).coeff n ≠ 0}.Finite := by
  exact (positiveExponential B h p).support.finite_toSet.subset
    fun _ hn => Polynomial.mem_support_iff.mpr hn

/-- Each state has its own finite bound on inverse powers, hence a finite Laurent action
with exponents `-n` after interpreting the polynomial variable as `z⁻¹`. -/
theorem positiveExponential_coeff_eq_zero (B : LinearMap.BilinForm R H)
    (h : H) (p : HeisenbergFockSpace R H) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → (positiveExponential B h p).coeff n = 0 := by
  exact ⟨(positiveExponential B h p).natDegree, fun _ hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt hn⟩

end TauCeti.HeisenbergFockSpace
