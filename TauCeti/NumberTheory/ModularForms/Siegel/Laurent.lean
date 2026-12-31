/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Siegel.FourierIndex
public import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Int.Interval

/-!
# Laurent slices of genus-two Fourier expansions

With a common denominator bound `D`, use the three exponents of `q`, `ζ`, `q'` after
clearing denominators. For each fixed pair `m,n` of outer exponents, the discriminant
bounds the middle exponent by `r² ≤ 4mn`. This realizes supported coefficient functions
as double power series with Laurent polynomial coefficients, even for module coefficients.
The finite support is per slice, with no uniform bound on negative exponents.

See Tilouine, *Siegel varieties and p-adic Siegel modular forms*, §3.1, pp. 806–808,
and Calegari–Geraghty, *Minimal modularity lifting for nonregular symplectic
representations*, §8.2.
-/

public section

namespace TauCeti.SiegelModularForm

variable (D : ℕ+)

variable (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M] [Module R M]

/-- The Laurent exponents in one slice lie between `-(m+n)` and `m+n`. -/
theorem fourier_support_subset_Icc (f : fourierCoefficientSubmodule R M D) (m n : ℕ) :
    Function.support (fun r : ℤ ↦ f.val (fourierTriple D (m, r, n))) ⊆
      Set.Icc (-(m + n : ℤ)) (m + n : ℤ) := by
  intro r hr
  have h := (fourierTriple_mem_fourierIndices D m n r).mp
    (by_contra fun h ↦ hr ((mem_fourierCoefficientSubmodule R M D).mp f.property _ h))
  apply Set.mem_Icc.mpr
  exact abs_le_of_sq_le_sq' (h.trans (four_mul_le_sq_add _ _)) (by omega)

/-- The `q^m q'^n` coefficient as a Laurent polynomial in `ζ`, represented by a finitely
supported family so that the values need only form a module. -/
noncomputable def laurentSlices :
    fourierCoefficientSubmodule R M D →ₗ[R] (ℕ → ℕ → ℤ →₀ M) where
  toFun f m n := Finsupp.ofSupportFinite _
    ((Set.finite_Icc _ _).subset (fourier_support_subset_Icc D R M f m n))
  map_add' f g := by
    ext m n r
    simp [Finsupp.ofSupportFinite_coe]
  map_smul' a f := by
    ext m n r
    simp [Finsupp.ofSupportFinite_coe]

/-- Reading a Laurent coefficient recovers the original rational-index coefficient. -/
@[simp] theorem laurentSlices_apply (f : fourierCoefficientSubmodule R M D)
    (m n : ℕ) (r : ℤ) :
    laurentSlices D R M f m n r = f.val (fourierTriple D (m, r, n)) := by
  simp [laurentSlices, Finsupp.ofSupportFinite_coe]

/-- The Laurent slices determine the entire supported expansion. -/
theorem laurentSlices_injective : Function.Injective (laurentSlices D R M) := by
  intro f g h
  apply (extendFourierCoefficients R M D).symm.injective
  funext Q
  obtain ⟨⟨m, r, n⟩, ht⟩ := exists_fourierTriple_of_mem_fourierIndices D Q.property
  rw [extendFourierCoefficients_symm_apply, extendFourierCoefficients_symm_apply,
    ← ht, ← laurentSlices_apply, ← laurentSlices_apply, h]

/-- A family of Laurent polynomials comes from an expansion exactly when each slice
vanishes outside the discriminant bound. -/
theorem mem_range_laurentSlices (a : ℕ → ℕ → ℤ →₀ M) :
    a ∈ LinearMap.range (laurentSlices D R M) ↔
      ∀ (m n : ℕ) (r : ℤ), 4 * (m : ℤ) * n < r ^ 2 → a m n r = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ m n r h
    rw [laurentSlices_apply]
    exact (mem_fourierCoefficientSubmodule R M D).mp f.property _
      (by simpa using h)
  · intro ha
    let b := fun t : ℕ × ℤ × ℕ ↦ a t.1 t.2.2 t.2.1
    let g := Function.extend (fourierTriple D) b (0 : BinaryQuadraticForm ℚ → M)
    have hg (t) : g (fourierTriple D t) = b t :=
      (fourierTriple_injective D).extend_apply b _ t
    have hs : g ∈ fourierCoefficientSubmodule R M D := by
      refine (mem_fourierCoefficientSubmodule R M D).mpr ?_
      intro Q hQ
      by_contra hne
      obtain ⟨⟨m, r, n⟩, hb, rfl⟩ :=
        Function.support_extend_zero_subset (f := fourierTriple D) (g := b) hne
      exact hb (ha m n r (by simpa using hQ))
    refine ⟨⟨g, hs⟩, ?_⟩
    ext m n r
    rw [laurentSlices_apply]
    exact hg (m, r, n)

/-- A single supported series can have arbitrarily negative Laurent exponents.
Thus inverting one variable in a three-variable power series ring would miss expansions. -/
theorem exists_laurentSlices_unbounded_below [Nontrivial M] :
    ∃ f : fourierCoefficientSubmodule R M D, ∀ b : ℤ, ∃ (m n : ℕ) (r : ℤ),
      r < b ∧ laurentSlices D R M f m n r ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  refine ⟨extendFourierCoefficients R M D (fun _ ↦ x), fun b ↦ ?_⟩
  let m := b.natAbs + 1
  let r := -2 * (m : ℤ)
  have h : fourierTriple D (m, r, m) ∈ fourierIndices D := by
    rw [fourierTriple_mem_fourierIndices]
    unfold r
    exact le_of_eq (by ring)
  refine ⟨m, m, r, by unfold r m; omega, ?_⟩
  rw [laurentSlices_apply]
  exact (extendFourierCoefficients_apply_coe R M D (fun _ ↦ x)
    ⟨_, h⟩).trans_ne hx

end TauCeti.SiegelModularForm
