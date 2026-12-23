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

Two systems of theta coordinates for the same line bundle give theta evaluations that differ by a
nowhere vanishing factor, and along an isomorphism of line bundles the theta evaluation is
multiplied by a constant times an exponential of the difference of the quadratic forms.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_eq_mul_of_comp`: if the coordinate
  sections of one system are among those of another, with proportional coordinates, the theta
  evaluations are proportional.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_thetaEval_hom_app_eq`: the theta
  evaluation of the image of a section under an isomorphism `M ≅ N` is `c * exp (...)` times its
  theta evaluation in `M`.

## References

* D. Mumford, *Abelian Varieties*, §3.
* Compare `New.Variety.exists_theta_evaluation` in `src/Lib/Shimura/ArcExtension.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{0}}

/-- The global sections map of an isomorphism of sheaves of modules is a lift of the identity. -/
theorem isSectionLift_id_hom_app {M N : X.Modules} (e : M ≅ N) :
    IsSectionLift (𝟙 X) M N (e.hom.app ⊤) := by
  obtain ⟨d, hd⟩ := isSectionLift_iff.1 (isSectionLift_id M)
  refine isSectionLift_iff.2 ⟨d ≪≫ e, fun s ↦ ?_⟩
  rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ← hd]
  rfl

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

variable {X : Scheme.{0}} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : Submodule ℤ V} {M N : X.Modules} {ι κ : Type*}

/-- **Theta evaluations for nested coordinate sections.** Let `θ₁` be theta coordinates for
sections `s₁ i` and `θ₂` theta coordinates for sections `s₂ j` of the same sheaf `M`, along the
same family of points, with `s₂ (k i) = s₁ i` and `θ₂ z (k i) = u z * θ₁ z i`. If some `θ₁ z i`
is nonzero, then the theta evaluation of every section for `θ₂` at `z` is `u z` times its theta
evaluation for `θ₁`. -/
theorem thetaEval_eq_mul_of_comp {φ : V → (Spec (.of ℂ) ⟶ X)} {D₁ D₂ : AppellHumbertData L}
    {s₁ : ι → Γ(M, ⊤)} {s₂ : κ → Γ(M, ⊤)} {θ₁ : V → ι → ℂ} {θ₂ : V → κ → ℂ}
    (h₁ : HasThetaCoordinates M s₁ φ D₁ θ₁) (h₂ : HasThetaCoordinates M s₂ φ D₂ θ₂)
    (k : ι → κ) (hk : ∀ i, s₂ (k i) = s₁ i) (u : V → ℂ) (hu : ∀ z i, θ₂ z (k i) = u z * θ₁ z i)
    {z : V} (hz : ∃ i, θ₁ z i ≠ 0) (t : Γ(M, ⊤)) :
    h₂.thetaEval t z = u z * h₁.thetaEval t z := by
  obtain ⟨i, hi⟩ := hz
  have key := h₁.thetaEval_mul_apply (h₂.isHomogeneousCoordinates z).isSectionLift_eval t i
  rw [← hk, Scheme.Hom.IsHomogeneousCoordinates.eval_section, Iso.inv_hom_id_apply, hu,
    ← h₂.thetaEval_def] at key
  refine mul_left_cancel₀ hi ?_
  linear_combination -key

variable {k : Type} [CommRing k] [Algebra k ℂ] {f : X ⟶ Spec (.of k)}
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
    (Scheme.Hom.isSectionLift_id_hom_app e) hj id fun z ↦ Category.comp_id _
  refine ⟨c, hc, fun u z ↦ ?_⟩
  -- the factor `c'` is read off at a coordinate section `t j` with `θ' z j ≠ 0`
  have hcz : c' z = c * Complex.exp ((D.form z z - D'.form z z) / 2) := by
    obtain ⟨j, hj'⟩ := hθ' z
    have h1 := hj.thetaEval_section (.inr j) z
    simp only [Sum.elim_inr] at h1
    have := hc' (t j) z
    rw [h'.thetaEval_section, h1, id_eq] at this
    exact mul_right_cancel₀ hj' this.symm
  have hu := hc' u z
  rw [id_eq] at hu
  rw [← hcz, ← hu, h.thetaEval_eq_mul_of_comp hj Sum.inl (fun _ ↦ rfl) (fun _ ↦ 1)
    (fun _ _ ↦ (one_mul _).symm) (hθ z), one_mul]

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
