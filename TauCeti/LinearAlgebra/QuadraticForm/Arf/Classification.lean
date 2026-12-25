/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Arf.FiniteField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.QuadraticForm.Prod

/-!
# Normal forms, Arf's classification theorem, and quadratic Lagrangians over `𝔽₂`

Every binary quadratic form `TauCeti.binaryQuadraticForm (ZMod 2) a b` over `ZMod 2` is explicitly
isometric to `TauCeti.binaryQuadraticForm (ZMod 2) (a * b) (a * b)`: either the hyperbolic plane
`binaryQuadraticForm (ZMod 2) 0 0` (Arf invariant `0`) or the anisotropic form
`binaryQuadraticForm (ZMod 2) 1 1` (Arf invariant `1`). The case `k = ZMod 2` of the
finite-field results in `TauCeti.LinearAlgebra.QuadraticForm.Arf.FiniteField` gives the complete
classification of finite-dimensional quadratic forms over `ZMod 2` with nondegenerate polar form:

1. **Canonical normal forms.** For `Module.finrank (ZMod 2) V = 2 * m` and `Q.polarBilin`
   nondegenerate, `Q.arf = 0` if and only if `Q` is isometric to `m` hyperbolic planes
   `binaryQuadraticForm (ZMod 2) 0 0`, while `Q.arf = 1` if and only if `m = k + 1` and `Q` is
   isometric to `binaryQuadraticForm (ZMod 2) 1 1` orthogonal-summed with `k` hyperbolic planes.
2. **Arf's theorem over `𝔽₂`.** Two finite-dimensional quadratic spaces over `ZMod 2` with
   nondegenerate polar forms are isometric if and only if they have the same dimension and the same
   Arf invariant (`QuadraticMap.equivalent_iff_finrank_eq_and_arf_eq`), the case `k = ZMod 2` of
   `QuadraticMap.equivalent_iff_finrank_eq_and_traceArf_eq`.
3. **Quadratic Lagrangian characterization of `Q.arf = 0`.** A finite-dimensional quadratic space
   `(V, Q)` over `ZMod 2` with nondegenerate polar form satisfies `Q.arf = 0` if and only if `V`
   contains a `Q`-totally-isotropic subspace equal to its own polar orthogonal complement,
   equivalently of half the ambient dimension. These criteria, and the hyperbolic normal form for
   `Q.arf = 0`, are the case `k = ZMod 2` of their `QuadraticMap.traceArf` versions over a finite
   field `k` of characteristic two in `TauCeti.LinearAlgebra.QuadraticForm.Arf.FiniteField`.

## Main definitions

* `TauCeti.isometryEquivBinaryQuadraticFormMul`: explicit involutive isometry from
  `binaryQuadraticForm (ZMod 2) a b` to `binaryQuadraticForm (ZMod 2) (a * b) (a * b)`.

## Main results

* `TauCeti.equivalent_binaryQuadraticForm_iff`: `binaryQuadraticForm (ZMod 2) a b` and
  `binaryQuadraticForm (ZMod 2) c d` are equivalent if and only if `a * b = c * d`.
* `QuadraticMap.arf_eq_zero_iff_equivalent_pi_binaryQuadraticForm_zero`,
  `QuadraticMap.arf_eq_one_iff_exists_equivalent_binaryQuadraticForm_one_prod_pi`,
  `QuadraticMap.arf_eq_one_iff_equivalent_binaryQuadraticForm_one_prod_pi`: normal-form
  characterizations of `Q.arf = 0` and `Q.arf = 1`.
* `QuadraticMap.equivalent_iff_finrank_eq_and_arf_eq`: Arf's classification theorem over `ZMod 2`.
* `QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_orthogonal_eq`,
  `QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq`,
  `QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_finrank_eq`: half-dimensional
  `Q`-totally-isotropic (quadratic Lagrangian) criteria for `Q.arf = 0`.

## References

* C. Arf, *Untersuchungen über quadratische Formen in Körpern der Charakteristik 2 (Teil I)*, J.
  Reine Angew. Math. **183** (1941), 148--167.
* W. Browder, *Surgery on Simply-Connected Manifolds*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 65, Springer (1972), Chapter III, §1.
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56 (2008), Chapter II, §13.
* A. Pyronneau, *The Arf and Rohklin's invariant* (January 2024), §2.1, Lemma 2.13 and
  Theorem 2.15, pp. 4--5.
-/

public section

namespace TauCeti

private def binaryQuadraticFormMulLinearMap (a b : ZMod 2) :
    (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun x := ![x 0 + (1 + a) * b * x 1, a * (1 + b) * x 0 + x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add, add_assoc, add_left_comm]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [mul_add, mul_assoc, mul_left_comm]

private theorem involutive_binaryQuadraticFormMulLinearMap (a b : ZMod 2) :
    Function.Involutive (binaryQuadraticFormMulLinearMap a b) := fun x ↦ by
  have h : ∀ a b x₀ x₁ : ZMod 2,
      (x₀ + (1 + a) * b * x₁ + (1 + a) * b * (a * (1 + b) * x₀ + x₁) = x₀) ∧
      (a * (1 + b) * (x₀ + (1 + a) * b * x₁) + (a * (1 + b) * x₀ + x₁) = x₁) := by decide
  ext i
  fin_cases i <;>
    simp only [binaryQuadraticFormMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (h a b (x 0) (x 1)).1
  · exact (h a b (x 0) (x 1)).2

/-- Over `ZMod 2`, every binary quadratic form `binaryQuadraticForm (ZMod 2) a b` is explicitly
isometric via an involution to `binaryQuadraticForm (ZMod 2) (a * b) (a * b)` (either the
hyperbolic plane `binaryQuadraticForm (ZMod 2) 0 0` or the anisotropic form
`binaryQuadraticForm (ZMod 2) 1 1`). -/
def isometryEquivBinaryQuadraticFormMul (a b : ZMod 2) :
    (binaryQuadraticForm (ZMod 2) a b).IsometryEquiv
      (binaryQuadraticForm (ZMod 2) (a * b) (a * b)) where
  toLinearEquiv := LinearEquiv.ofInvolutive (binaryQuadraticFormMulLinearMap a b)
    (involutive_binaryQuadraticFormMulLinearMap a b)
  map_app' x := by
    have h : ∀ a b x₀ x₁ : ZMod 2,
        a * b * (x₀ + (1 + a) * b * x₁) ^ 2 +
          (x₀ + (1 + a) * b * x₁) * (a * (1 + b) * x₀ + x₁) +
          a * b * (a * (1 + b) * x₀ + x₁) ^ 2 =
        a * x₀ ^ 2 + x₀ * x₁ + b * x₁ ^ 2 := by decide
    simp only [binaryQuadraticFormMulLinearMap, binaryQuadraticForm_apply]
    exact h a b (x 0) (x 1)

/-- Coordinates of `TauCeti.isometryEquivBinaryQuadraticFormMul`. -/
@[simp]
theorem isometryEquivBinaryQuadraticFormMul_apply (a b : ZMod 2) (x : Fin 2 → ZMod 2) :
    isometryEquivBinaryQuadraticFormMul a b x =
      ![x 0 + (1 + a) * b * x 1, a * (1 + b) * x 0 + x 1] :=
  (rfl)

/-- Coordinates of the inverse of `TauCeti.isometryEquivBinaryQuadraticFormMul`. -/
@[simp]
theorem isometryEquivBinaryQuadraticFormMul_symm_apply (a b : ZMod 2) (x : Fin 2 → ZMod 2) :
    (isometryEquivBinaryQuadraticFormMul a b).symm x =
      ![x 0 + (1 + a) * b * x 1, a * (1 + b) * x 0 + x 1] :=
  (rfl)

/-- Binary quadratic forms `[a, b]` and `[c, d]` over `ZMod 2` are isometric if and only if
`a * b = c * d`. -/
theorem equivalent_binaryQuadraticForm_iff {a b c d : ZMod 2} :
    (binaryQuadraticForm (ZMod 2) a b).Equivalent (binaryQuadraticForm (ZMod 2) c d) ↔
      a * b = c * d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.arf_eq
  · exact ⟨(isometryEquivBinaryQuadraticFormMul a b).trans
      (h ▸ (isometryEquivBinaryQuadraticFormMul c d).symm)⟩

/-- The orthogonal sum of `m` hyperbolic planes `binaryQuadraticForm (ZMod 2) 0 0` has Arf
invariant `0`. -/
theorem arf_pi_binaryQuadraticForm_zero (m : ℕ) :
    (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm (ZMod 2) 0 0).arf = 0 := by
  simpa only [QuadraticMap.traceArf_eq_arf] using
    traceArf_pi_binaryQuadraticForm_zero (k := ZMod 2) (ι := Fin m)

/-- The orthogonal sum of one anisotropic binary form `binaryQuadraticForm (ZMod 2) 1 1` and `k`
hyperbolic planes `binaryQuadraticForm (ZMod 2) 0 0` has Arf invariant `1`. -/
@[simp]
theorem arf_binaryQuadraticForm_one_prod_pi_zero (k : ℕ) :
    ((binaryQuadraticForm (ZMod 2) 1 1).prod
      (QuadraticMap.pi fun _ : Fin k ↦ binaryQuadraticForm (ZMod 2) 0 0)).arf = 1 := by
  rw [QuadraticMap.arf_prod (nondegenerate_polarBilin_binaryQuadraticForm 1 1)
    nondegenerate_polarBilin_pi_binaryQuadraticForm_zero,
    arf_binaryQuadraticForm, arf_pi_binaryQuadraticForm_zero]
  simp

end TauCeti

namespace QuadraticMap

open TauCeti

section Classification

variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]

/-- **Hyperbolic normal form (`Q.arf = 0`).** A finite-dimensional quadratic space over `ZMod 2` of
dimension `2 * m` with nondegenerate polar form has `Q.arf = 0` if and only if it is isometric to
the orthogonal sum of `m` hyperbolic planes `binaryQuadraticForm (ZMod 2) 0 0`. -/
theorem arf_eq_zero_iff_equivalent_pi_binaryQuadraticForm_zero [FiniteDimensional (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate) {m : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * m) :
    Q.arf = 0 ↔
      Q.Equivalent (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm (ZMod 2) 0 0) := by
  rw [← traceArf_eq_arf]
  exact traceArf_eq_zero_iff_equivalent_pi_binaryQuadraticForm_zero hQ hdim

/-- When `Module.finrank (ZMod 2) V = 2 * (k + 1)`, `Q.arf = 1` if and only if `Q` is isometric to
`binaryQuadraticForm (ZMod 2) 1 1` orthogonal-summed with `k` hyperbolic planes. -/
theorem arf_eq_one_iff_equivalent_binaryQuadraticForm_one_prod_pi
    {Q : QuadraticForm (ZMod 2) V} {k : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * (k + 1)) :
    Q.arf = 1 ↔
      Q.Equivalent
        ((binaryQuadraticForm (ZMod 2) 1 1).prod
          (QuadraticMap.pi fun _ : Fin k ↦ binaryQuadraticForm (ZMod 2) 0 0)) := by
  rw [← traceArf_eq_arf]
  exact traceArf_eq_one_iff_equivalent_binaryQuadraticForm_prod_pi hdim
    (by rw [one_mul, Algebra.trace_self_apply])

/-- Any quadratic space over `ZMod 2` with `Q.arf = 1` has positive `finrank`. -/
theorem finrank_pos_of_arf_eq_one {Q : QuadraticForm (ZMod 2) V} (harf : Q.arf = 1) :
    0 < Module.finrank (ZMod 2) V := by
  have : FiniteDimensional (ZMod 2) V :=
    Q.finiteDimensional_of_arf_ne_zero (by rw [harf]; decide)
  by_contra h
  have : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos h)
  exact absurd (Q.arf_subsingleton.symm.trans harf) (by decide)

/-- **Anisotropic normal form (`Q.arf = 1`).** A quadratic space over `ZMod 2` with
`Module.finrank (ZMod 2) V = 2 * m` has `Q.arf = 1` if and only if `m = k + 1` and `Q` is isometric
to `binaryQuadraticForm (ZMod 2) 1 1` orthogonal-summed with `k` hyperbolic planes. -/
theorem arf_eq_one_iff_exists_equivalent_binaryQuadraticForm_one_prod_pi
    {Q : QuadraticForm (ZMod 2) V} {m : ℕ} (hdim : Module.finrank (ZMod 2) V = 2 * m) :
    Q.arf = 1 ↔
      ∃ k : ℕ, m = k + 1 ∧
        Q.Equivalent
          ((binaryQuadraticForm (ZMod 2) 1 1).prod
            (QuadraticMap.pi fun _ : Fin k ↦ binaryQuadraticForm (ZMod 2) 0 0)) := by
  refine ⟨fun harf ↦ ?_,
    fun ⟨k, _, h⟩ ↦ h.arf_eq.trans (arf_binaryQuadraticForm_one_prod_pi_zero k)⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
    Nat.exists_eq_add_one.mpr (by have := Q.finrank_pos_of_arf_eq_one harf; omega)
  exact ⟨k, rfl, (arf_eq_one_iff_equivalent_binaryQuadraticForm_one_prod_pi hdim).mp harf⟩

/-- **Arf's theorem over `𝔽₂`.** Two finite-dimensional quadratic spaces over `ZMod 2` with
nondegenerate polar bilinear forms are isometric if and only if they have the same dimension and the
same Arf invariant. This is the case `k = ZMod 2` of
`QuadraticMap.equivalent_iff_finrank_eq_and_traceArf_eq`. -/
theorem equivalent_iff_finrank_eq_and_arf_eq
    [FiniteDimensional (ZMod 2) V₁] [FiniteDimensional (ZMod 2) V₂]
    {Q₁ : QuadraticForm (ZMod 2) V₁} {Q₂ : QuadraticForm (ZMod 2) V₂}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔
      Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) V₂ ∧ Q₁.arf = Q₂.arf := by
  simpa only [traceArf_eq_arf] using equivalent_iff_finrank_eq_and_traceArf_eq hQ₁ hQ₂

/-- **Quadratic Lagrangian criterion for `Q.arf = 0` (fixed half-dimension `m`).** For a quadratic
space over `ZMod 2` with `Module.finrank (ZMod 2) V = 2 * m`, `Q.arf = 0` if and only if `V`
contains an `m`-dimensional `Q`-totally-isotropic subspace. If the polar form is degenerate, then
`Q.arf = 0` by convention, and such a subspace exists. -/
theorem arf_eq_zero_iff_exists_isTotallyIsotropic_finrank_eq
    {Q : QuadraticForm (ZMod 2) V} {m : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * m) :
    Q.arf = 0 ↔
      ∃ U : Submodule (ZMod 2) V, Q.IsTotallyIsotropic U ∧ Module.finrank (ZMod 2) U = m := by
  rw [← traceArf_eq_arf]
  exact traceArf_eq_zero_iff_exists_isTotallyIsotropic_finrank_eq hdim

/-- **Quadratic Lagrangian criterion for `Q.arf = 0` (self-orthogonal form).** For a
finite-dimensional quadratic space over `ZMod 2` with nondegenerate polar form, `Q.arf = 0` if and
only if `V` contains a `Q`-totally-isotropic subspace equal to its own `Q.polarBilin`-orthogonal
complement. -/
theorem arf_eq_zero_iff_exists_isTotallyIsotropic_orthogonal_eq [FiniteDimensional (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate) :
    Q.arf = 0 ↔
      ∃ U : Submodule (ZMod 2) V,
        Q.IsTotallyIsotropic U ∧ LinearMap.BilinForm.orthogonal Q.polarBilin U = U := by
  rw [← traceArf_eq_arf]
  exact traceArf_eq_zero_iff_exists_isTotallyIsotropic_orthogonal_eq hQ

/-- **Quadratic Lagrangian criterion for `Q.arf = 0` (ambient dimension form).** For a quadratic
space over `ZMod 2` with nondegenerate polar form, `Q.arf = 0` if and only if `V` contains a
`Q`-totally-isotropic subspace of half the ambient dimension. In infinite dimension both sides
hold, by the values `0` of `Q.arf` and `Module.finrank (ZMod 2) V`. -/
theorem arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq
    {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate) :
    Q.arf = 0 ↔
      ∃ U : Submodule (ZMod 2) V,
        Q.IsTotallyIsotropic U ∧ 2 * Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V := by
  rw [← traceArf_eq_arf]
  exact traceArf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq hQ

end Classification

end QuadraticMap
