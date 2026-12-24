/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Isomorphism

/-!
# Theta evaluation through isomorphisms of line bundles

Let `φ` be a family of complex points of a scheme, analytic everywhere and periodic under a full
lattice, along which two isomorphic line bundles `M` and `N` have theta coordinates of types `D'`
and `D`, both without common zero. Then the isomorphism `M ≅ N` multiplies theta evaluations by a
nonzero constant times the exponential of half the difference of the quadratic forms of `D` and
`D'`; by a constant when the types are the same.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_thetaEval_hom_app_eq`: the theta
  evaluation of the image of a section under an isomorphism `M ≅ N` is
  `c * exp ((D.form z z - D'.form z z) / 2)` times its theta evaluation in `M`.

## References

* D. Mumford, *Abelian Varieties*, §3.
* Compare `New.Variety.exists_theta_evaluation` in `src/Lib/Shimura/ArcExtension.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

variable {X : Scheme.{0}} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : Submodule ℤ V} {M N : X.Modules} {ι κ : Type*}
  {k : Type} [CommRing k] [Algebra k ℂ] {f : X ⟶ Spec (.of k)}
  {φ : V → Points (R := ℂ) f} {s : ι → Γ(N, ⊤)} {t : κ → Γ(M, ⊤)} {D D' : AppellHumbertData L}
  {θ : V → ι → ℂ} {θ' : V → κ → ℂ}

/-- **Theta evaluation through an isomorphism of line bundles.** Let `L` be a full lattice in a
finite-dimensional space `V`, `e : M ≅ N` an isomorphism onto a line bundle `N`, and `φ` a family
of complex points, analytic everywhere and periodic under `L`. If `θ` are theta coordinates of type
`D` for sections of `N` and `θ'` are theta coordinates of type `D'` for sections of `M`, both
without common zero, then for some constant `c ≠ 0` the theta evaluation of `e u` is
`c * exp ((D.form z z - D'.form z z) / 2)` times the theta evaluation of `u`, for every section
`u` of `M`. -/
theorem exists_ne_zero_thetaEval_hom_app_eq [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] [SheafOfModules.isInvertible X N]
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) (hL : ∀ (l : L) (z : V), φ (z + l) = φ z) (e : M ≅ N)
    (h : HasThetaCoordinates N s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (h' : HasThetaCoordinates M t (fun z ↦ (φ z).val) D' θ') (hθ' : ∀ z, ∃ j, θ' z j ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u z, h.thetaEval (e.hom.app ⊤ u) z =
      c * Complex.exp ((D.form z z - D'.form z z) / 2) * h'.thetaEval u z := by
  obtain ⟨-, -, c, hc, hj⟩ := exists_ne_zero_sumElim_exp_of_iso hφ hL e h hθ h' hθ'
  obtain ⟨c', -, hc'⟩ := h'.exists_thetaEval_apply_eq_mul
    ((Scheme.Hom.isSectionLift_id M).comp_iso e) hj id fun z ↦ Category.comp_id _
  refine ⟨c, hc, fun u z ↦ ?_⟩
  -- the factor `c'` is read off at a coordinate section `t j` with `θ' z j ≠ 0`
  have hcz : c' z = c * Complex.exp ((D.form z z - D'.form z z) / 2) := by
    obtain ⟨j, hj'⟩ := hθ' z
    have h1 := hj.thetaEval_section (.inr j) z
    simp only [Sum.elim_inr] at h1
    have := hc' (t j) z
    simp only [id_eq] at this
    rw [h'.thetaEval_section, h1] at this
    exact mul_right_cancel₀ hj' this.symm
  have hu := hc' u z
  simp only [id_eq] at hu
  rw [← hcz, ← hu, h.thetaEval_eq_mul_of_comp hj Sum.inl (fun _ ↦ rfl) (fun _ ↦ 1)
    (fun _ _ ↦ (one_mul _).symm) (hθ z), one_mul]

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
