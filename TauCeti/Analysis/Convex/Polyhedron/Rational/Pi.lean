/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Rational.MinkowskiWeyl

/-!
# Rational polyhedra and polytopes in coordinates

For the standard lattice `ℤ^ι` in `ℝ^ι`, with `ι` finite, a rational polyhedron is the solution set
of finitely many inequalities `∑ i, δ i * x i ≤ a` with rational coefficients, and a rational
polytope is the convex hull of finitely many vectors with rational coordinates. So the convex hulls
of finitely many rational vectors are the bounded solution sets of finitely many rational
inequalities.

## Main results

* `TauCeti.isRationalPolyhedron_pi_iff`: rational polyhedra in `ℝ^ι` in terms of inequalities.
* `Submodule.isRationalPolytope_pi_iff`: rational polytopes in `ℝ^ι` in terms of points.
* `Submodule.isRationalPolytope_pi_iff_exists_dotProduct_le`: rational polytopes in `ℝ^ι` in terms
  of inequalities.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 4.6.2.
* `Submodule.isRationalPolytope_pi_iff_exists_dotProduct_le` is the statement of Colin Defant's
  `EnumerativeCombinatorics.isRationalPolytope_iff_exists_hPolyhedron`, in
  `EnumerativeCombinatorics/Polyhedral/RationalPolytope.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0). The proof is different.
-/

public section

open Set

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- A set in `ℝ^ι` is a rational polyhedron for `ℤ^ι` exactly when it is the solution set of
finitely many inequalities with rational coefficients. -/
theorem isRationalPolyhedron_pi_iff {P : Set (ι → ℝ)} :
    IsRationalPolyhedron (Toric.isIntegralLattice_intCast_compLeft ι) P ↔
      ∃ (n : ℕ) (δ : Fin n → ι → ℚ) (a : Fin n → ℚ),
        P = {x | ∀ k, (fun j => (δ k j : ℝ)) ⬝ᵥ x ≤ a k} := by
  constructor
  · intro hP
    obtain ⟨Q, rfl, hQ⟩ := isRationalPolyhedron_iff.1 hP
    choose δ hδ using fun k =>
      Toric.isRationalFunctional_intCast_compLeft_iff.1 (Q.rational_linear k)
    choose a ha using RationalAffinePolyhedron.hasRationalOffsets_iff.1 hQ
    refine ⟨Q.numConstraints, δ, -a, Set.ext fun x => ?_⟩
    rw [RationalAffinePolyhedron.mem_carrier]
    refine forall_congr' fun k => ?_
    have hdec : Q.inequality k x = (Q.inequality k).toAffineMap.linear x + Q.inequality k 0 :=
      (Q.inequality k).toAffineMap.apply_eq_linear_add_apply_zero x
    rw [hdec, hδ, ha]
    simp [← le_neg_iff_add_nonpos_right]
  · rintro ⟨n, δ, a, rfl⟩
    let g (k : Fin n) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
      (∑ j, (δ k j : ℝ) • ContinuousLinearMap.proj j).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ _ (a k : ℝ)
    have hg (k) : Toric.IsRationalFunctional (Toric.isIntegralLattice_intCast_compLeft ι)
        (g k).toAffineMap.linear := by
      refine Toric.isRationalFunctional_intCast_compLeft_iff.2 ⟨δ k, fun x => ?_⟩
      rw [← ContinuousAffineMap.coe_contLinear_eq_linear]
      simp [g, dotProduct, -ContinuousAffineMap.coe_contLinear]
    convert isRationalPolyhedron_setOf_forall g hg fun k => ⟨-a k, by simp [g]⟩ using 1
    ext x
    simp [g, dotProduct]

end TauCeti

namespace Submodule

/-- A rational polytope for `ℤ^ι` is the convex hull of finitely many vectors with rational
coordinates. -/
theorem isRationalPolytope_pi_iff {ι : Type*} [Finite ι] {P : Set (ι → ℝ)} :
    (LinearMap.range ((Int.castAddHom ℝ).compLeft ι).toIntLinearMap).IsRationalPolytope ℝ P ↔
      ∃ s : Finset (ι → ℚ), convexHull ℝ ((fun q j => (q j : ℝ)) '' (s : Set (ι → ℚ))) = P := by
  classical
  have hsat : ((LinearMap.range
      ((Int.castAddHom ℝ).compLeft ι).toIntLinearMap).toAddSubmonoid.nsmulSaturation :
        Set (ι → ℝ)) = range fun (q : ι → ℚ) j => (q j : ℝ) :=
    Set.ext fun x => by
      rw [AddMonoidHom.toAddSubmonoid_range_toIntLinearMap]
      exact TauCeti.Toric.mem_nsmulSaturation_mrange_intCast_compLeft_iff
  simp only [isRationalPolytope_iff, hsat, ← image_univ, Finset.subset_set_image_iff]
  constructor
  · rintro ⟨_, ⟨s, -, rfl⟩, h⟩
    exact ⟨s, by simpa using h⟩
  · rintro ⟨s, h⟩
    exact ⟨_, ⟨s, subset_univ _, rfl⟩, by simpa using h⟩

/-- **Rational polytopes by inequalities.** A set in `ℝ^ι` is the convex hull of finitely many
vectors with rational coordinates exactly when it is bounded and the solution set of finitely many
inequalities with rational coefficients. -/
theorem isRationalPolytope_pi_iff_exists_dotProduct_le {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} :
    (LinearMap.range ((Int.castAddHom ℝ).compLeft ι).toIntLinearMap).IsRationalPolytope ℝ P ↔
      (∃ (n : ℕ) (δ : Fin n → ι → ℚ) (a : Fin n → ℚ),
        P = {x | ∀ k, (fun j => (δ k j : ℝ)) ⬝ᵥ x ≤ a k}) ∧ Bornology.IsBounded P := by
  rw [isRationalPolytope_iff_isRationalPolyhedron_and_isBounded
    (TauCeti.Toric.isIntegralLattice_intCast_compLeft ι), TauCeti.isRationalPolyhedron_pi_iff]

end Submodule
