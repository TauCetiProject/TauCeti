/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Genus
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Examples
import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.NumberTheory.QuadraticForm.Global.Rat

/-!
# The rational form of a genus

Lattices in one genus have isometric rational quadratic spaces. The genus fixes the real
signature by definition, and an integral isometry of the localizations at a prime `p` extends to
an isometry of the completed rational spaces `ℚ_p ⊗[ℚ] V`
(`TauCeti.IntegralLattice.SameGenus.completedRationalForm_equivalent`). For nondegenerate
lattices the Hasse–Minkowski theorem over `ℚ`
(`QuadraticForm.equivalent_iff_forall_padic_and_sigPos_eq_and_sigNeg_eq`) assembles these local
isometries into an isometry of the rational forms over `ℚ`.

The converse fails: rational isometry does not imply the genus. `E₈` and `I₈`, or `U` and
`⟨1⟩ ⊕ ⟨-1⟩`, have isometric rational forms, but in each pair one lattice is even and the other is
odd, so their localizations at `2` are not isometric
(`TauCeti.IntegralLattice.exists_form_equivalent_not_sameGenus` proves this for the second pair).
What is true is that on isometric rational spaces the genus is decided by the integral
localizations alone (`TauCeti.IntegralLattice.sameGenus_iff_localIntegralForm_equivalent`), and
together with the theorem here this characterizes the genus of a nondegenerate lattice by its
rational form and its integral localizations.

A consequence is that every lattice in the genus of `L` is isometric to a lattice on the rational
quadratic space `(V, B_L)` of `L` itself, carrying the form of `L`. Such representatives are what
the description of the classes in a genus by double cosets of the orthogonal group of `(V, B_L)`
is stated for.

## Main results

* `TauCeti.IntegralLattice.SameGenus.form_equivalent`: lattices in the genus of a nondegenerate
  lattice have isometric rational forms.
* `TauCeti.IntegralLattice.SameGenus.anisotropic_iff`: lattices in the same genus are either both
  anisotropic or both isotropic over `ℚ`.
* `TauCeti.IntegralLattice.sameGenus_iff_form_equivalent_and_localIntegralForm_equivalent`: a
  lattice lies in the genus of a nondegenerate lattice exactly when their rational forms are
  isometric and their integral localizations are isometric at every prime.
* `TauCeti.IntegralLattice.SameGenus.exists_isometry_form_eq`: every lattice in the genus of a
  nondegenerate lattice `L` is isometric to a lattice in the genus of `L` on the rational
  quadratic space of `L`.
* `TauCeti.IntegralLattice.exists_form_equivalent_not_sameGenus`: isometric rational forms do not
  force the genus, as `U` and `⟨1⟩ ⊕ ⟨-1⟩` show.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 66:4 for the
  Hasse–Minkowski theorem.
-/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W}

/-- **The rational form of a genus.** Lattices in the genus of a nondegenerate lattice have
isometric rational forms: they are isometric over every `ℚ_p` and have the same signature, so
the Hasse–Minkowski theorem makes them isometric over `ℚ`. -/
theorem SameGenus.form_equivalent [L.IsNondegenerate] (h : L.SameGenus M) :
    L.form.Equivalent M.form := by
  have := L.finiteDimensional
  have := M.finiteDimensional
  rw [LinearMap.BilinForm.IsSymm.equivalent_iff_toQuadraticMap_equivalent L.isSymm M.isSymm
      (mem_nonZeroDivisors_of_ne_zero two_ne_zero),
    QuadraticForm.equivalent_iff_forall_padic_and_sigPos_eq_and_sigNeg_eq
      ((LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff L.isSymm).mpr L.form_nondegenerate)]
  refine ⟨fun p _ ↦ ?_, h.sigPos_eq, h.sigNeg_eq⟩
  -- Over `ℚ_p` the completed rational forms are isometric; their quadratic forms are the base
  -- changes of the quadratic forms of `L.form` and `M.form`.
  rw [← QuadraticForm.scalarExtension_eq_baseChange,
    ← QuadraticForm.scalarExtension_eq_baseChange,
    ← LinearMap.BilinForm.toQuadraticMap_baseChange,
    ← LinearMap.BilinForm.toQuadraticMap_baseChange]
  have hp := (h.completedRationalForm_equivalent p).toQuadraticMap
  rwa [completedRationalForm_def, completedRationalForm_def] at hp

/-- Lattices in the same genus are either both anisotropic or both isotropic over `ℚ`. -/
theorem SameGenus.anisotropic_iff (h : L.SameGenus M) :
    L.form.toQuadraticMap.Anisotropic ↔ M.form.toQuadraticMap.Anisotropic := by
  by_cases hL : L.form.Nondegenerate
  · have : L.IsNondegenerate := ⟨hL⟩
    exact QuadraticMap.Equivalent.anisotropic_iff h.form_equivalent.toQuadraticMap
  -- Degenerate forms are isotropic, and the genus determines the null index.
  have hM : ¬M.form.Nondegenerate := by
    rwa [← sigNull_eq_zero_iff_nondegenerate, ← h.sigNull_eq, sigNull_eq_zero_iff_nondegenerate]
  exact iff_of_false (mt L.form.nondegenerate_of_anisotropic hL)
    (mt M.form.nondegenerate_of_anisotropic hM)

/-- **The genus of a nondegenerate lattice by its rational form.** A lattice lies in the genus of
a nondegenerate lattice `L` exactly when their rational forms are isometric and their integral
localizations are isometric at every prime. -/
theorem sameGenus_iff_form_equivalent_and_localIntegralForm_equivalent [L.IsNondegenerate] :
    L.SameGenus M ↔ L.form.Equivalent M.form ∧
      ∀ (p : ℕ) [Fact p.Prime], (L.localIntegralForm p).Equivalent (M.localIntegralForm p) :=
  ⟨fun h ↦ ⟨h.form_equivalent, fun p _ ↦ h.localIntegralForm_equivalent p⟩,
    fun ⟨hform, hloc⟩ ↦ (sameGenus_iff_localIntegralForm_equivalent hform).mpr hloc⟩

/-- **A genus class on the rational space of `L`.** Every lattice `M` in the genus of a
nondegenerate lattice `L` is isometric to a lattice `N` in the genus of `L` on the ambient space
of `L` whose form is the form of `L`. -/
theorem SameGenus.exists_isometry_form_eq [L.IsNondegenerate] (h : L.SameGenus M) :
    ∃ N : IntegralLattice V, N.form = L.form ∧ L.SameGenus N ∧ Nonempty (Isometry M N) := by
  obtain ⟨g⟩ := h.form_equivalent
  refine ⟨M.transport g.symm.toLinearEquiv, ?_, h.trans (M.transportIsometry _).sameGenus,
    ⟨M.transportIsometry _⟩⟩
  ext x y
  simp

open Matrix in
/-- **Rational isometry does not determine the genus.** The hyperbolic plane `U` and the odd
plane `⟨1⟩ ⊕ ⟨-1⟩` are nondegenerate lattices with isometric rational forms, both being the
hyperbolic plane over `ℚ`, but they lie in different genera: `U` is even and `⟨1⟩ ⊕ ⟨-1⟩` is
not. -/
theorem exists_form_equivalent_not_sameGenus :
    ∃ L M : IntegralLattice (Fin 2 → ℚ), L.IsNondegenerate ∧ L.form.Equivalent M.form ∧
      ¬L.SameGenus M := by
  have hG : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let M := ofGramMatrix (Pi.basisFun ℚ (Fin 2)) !![1, 0; 0, -1] hG
  have hM (x y : Fin 2 → ℚ) : M.form x y = x 0 * y 0 - x 1 * y 1 := by
    classical
    simp [M, Matrix.toBilin_apply, Fin.sum_univ_two]
    ring
  refine ⟨hyperbolicPlane, M, ⟨hyperbolicPlane.determinant_ne_zero_iff.mp (by simp)⟩, ⟨?_⟩,
    fun h ↦ ?_⟩
  · -- `x ↦ (x₀ + x₁ / 2, x₀ - x₁ / 2)` carries the form `x₀ y₁ + x₁ y₀` of `U` to `x₀ y₀ - x₁ y₁`.
    let e : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
      .ofLinearMap (mulVecLin !![1, 1 / 2; 1, -1 / 2]) (mulVecLin !![1 / 2, 1 / 2; 1, -1])
        (LinearMap.ext fun x ↦ funext fun i ↦ by
          fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
        (LinearMap.ext fun x ↦ funext fun i ↦ by
          fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
    refine { toLinearEquiv := e, map_app' := fun x y ↦ ?_ }
    simp [e, hM, dotProduct, Fin.sum_univ_two]
    ring
  · -- The first basis vector of `⟨1⟩ ⊕ ⟨-1⟩` has odd norm `1`.
    obtain ⟨z, hz⟩ := (h.isEven_iff.mp isEven_hyperbolicPlane).exists_norm_eq_two_mul
      (ofGramMatrix.basis _ _ hG 0)
    rw [← integralNorm_cast, integralNorm_apply, integralForm_ofGramMatrix_apply] at hz
    have : (1 : ℤ) = 2 * z := by exact_mod_cast hz
    omega

end TauCeti.IntegralLattice
