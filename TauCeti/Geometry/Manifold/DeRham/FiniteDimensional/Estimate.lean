/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.FiniteDimensional
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path.Length

/-!
# Uniform estimates for the class coordinates of closed one-forms

Let `M` be a manifold whose first de Rham cohomology `H¹_dR(M)` is finite-dimensional, for
instance a compact boundaryless one, and fix an auxiliary continuous Riemannian metric on `M`. A
closed one-form `α` is bounded by `C` when `|α_x(v)| ≤ C ‖v‖` for every tangent vector `v`, in the
Riemannian norm; the least such `C` is the uniform (`C⁰`) norm of `α`. This file shows that the
de Rham class of a closed one-form, read through any linear map out of `H¹_dR(M)`, is controlled by
this norm: for every linear map `L` from `H¹_dR(M)` to a normed space there is one constant `D`
with

`‖L [α]‖ ≤ D ‖α‖_(C⁰)`

for every closed one-form `α` (`TauCeti.deRhamCohomology.exists_forall_norm_apply_mk_le`). In
particular the class coordinates `α ↦ (∫_{c₁} α, …, ∫_{c_b} α)` on the period classes
(`TauCeti.deRhamCohomology.classCoordinates`) form a linear map from closed one-forms to `ℝ^b`
which is bounded, hence continuous, for the uniform norm
(`TauCeti.deRhamCohomology.exists_forall_norm_classCoordinates_le`). These are the period
coordinates in which the flux of a symplectic isotopy is written.

The period classes are integral singular homology classes, on which integration is defined through
continuous paths, along which a line integral is not controlled by the uniform norm of the form.
The bound comes instead from
smooth loops: every linear functional on the finite-dimensional `H¹_dR(M)` is a finite combination
`[α] ↦ Σ_j c_j ∫_{γ_j} α` of line integrals along smooth loops `γ_j`
(`TauCeti.deRhamCohomology.exists_apply_mk_eq_sum_loop_pathIntegral`), and a line integral along a
smooth loop is bounded by the uniform norm of the form times the Riemannian length of the loop
(`TauCeti.norm_pathIntegral_le_mul_toReal_pathELength`). So for a linear functional one can take
`D = Σ_j |c_j| L(γ_j)`, which depends on the functional and the metric but not on `α`, and a
linear map into a normed space is a finite combination of the coordinate functionals of a basis of
`H¹_dR(M)` with vector coefficients.

## Main results

* `TauCeti.deRhamCohomology.exists_forall_norm_apply_mk_le`: every linear map out of `H¹_dR(M)`
  is bounded on closed one-forms by a constant times their uniform norm.
* `TauCeti.deRhamCohomology.exists_forall_norm_classCoordinates_le`: the class coordinates of a
  closed one-form are bounded by a constant times its uniform norm.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Mathematics and its
  Applications 400, Kluwer, 1997, Section 3.1 (the flux homomorphism in period coordinates).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2 (the flux
  homomorphism with values in `H¹(M; ℝ)`).
-/

public section

open Bundle Module
open scoped ENNReal NNReal Manifold ContDiff

namespace TauCeti

namespace deRhamCohomology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]

section LinearMap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ (deRhamCohomology I M 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A linear functional on `H¹_dR(M)` is bounded on closed one-forms by a constant times their
uniform norm: a finite combination of line integrals along smooth loops, each bounded by the
length of its loop. -/
private theorem exists_forall_abs_apply_mk_le (f : Dual ℝ (deRhamCohomology I M 1)) :
    ∃ D : ℝ≥0, ∀ (α : closedForms I M 1) (C : ℝ≥0),
      (∀ x (v : TangentSpace I x), |(α.val : RoughForm I M ℝ 1) x ![v]| ≤ C * ‖v‖) →
      |f (mk I 1 α)| ≤ C * D := by
  obtain ⟨n, γ, c, hγ, hf⟩ := exists_apply_mk_eq_sum_loop_pathIntegral f
  refine ⟨∑ j, ‖c j‖₊ * (Manifold.pathELength I (γ j) 0 1).toNNReal, fun α C hα ↦ ?_⟩
  have hL (j : Fin n) : |pathIntegral (α.val : RoughForm I M ℝ 1) (γ j) 0 1| ≤
      C * (Manifold.pathELength I (γ j) 0 1).toReal := by
    rw [← Real.norm_eq_abs]
    exact norm_pathIntegral_le_mul_toReal_pathELength (fun x v ↦ by simpa using hα x v)
      ((hγ j).1.of_le (by simp)).contMDiffOn zero_le_one
  rw [hf α]
  calc |∑ j, c j * pathIntegral (α.val : RoughForm I M ℝ 1) (γ j) 0 1|
      ≤ ∑ j, |c j| * (C * (Manifold.pathELength I (γ j) 0 1).toReal) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hL j) (abs_nonneg _))
    _ = C * ↑(∑ j, ‖c j‖₊ * (Manifold.pathELength I (γ j) 0 1).toNNReal) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs]
        ring

/-- **The de Rham class of a closed one-form is controlled by its uniform norm.** On a manifold
with finite-dimensional `H¹_dR(M)` and a continuous Riemannian metric, every linear map `L` from
`H¹_dR(M)` to a normed space admits a constant `D` such that `‖L [α]‖ ≤ C D` for every closed
one-form `α` with `|α_x(v)| ≤ C ‖v‖` for all tangent vectors `v`. -/
theorem exists_forall_norm_apply_mk_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : deRhamCohomology I M 1 →ₗ[ℝ] V) :
    ∃ D : ℝ≥0, ∀ (α : closedForms I M 1) (C : ℝ≥0),
      (∀ x (v : TangentSpace I x), |(α.val : RoughForm I M ℝ 1) x ![v]| ≤ C * ‖v‖) →
      ‖L (mk I 1 α)‖ ≤ C * D := by
  -- Expand `L` in a basis `bᵢ` of `H¹_dR(M)`: `L x = Σᵢ bᵢ*(x) L(bᵢ)`.
  let b := Module.finBasis ℝ (deRhamCohomology I M 1)
  choose D hD using fun i ↦ exists_forall_abs_apply_mk_le (I := I) (b.coord i)
  refine ⟨∑ i, D i * ‖L (b i)‖₊, fun α C hα ↦ ?_⟩
  conv_lhs => rw [← b.sum_repr (mk I 1 α), map_sum]
  calc ‖∑ i, L ((b.repr (mk I 1 α)) i • b i)‖
      ≤ ∑ i, |b.coord i (mk I 1 α)| * ‖L (b i)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [map_smul, norm_smul, Real.norm_eq_abs, Basis.coord_apply])
    _ ≤ ∑ i, C * D i * ‖L (b i)‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hD i α C hα) (norm_nonneg _)
    _ = C * ↑(∑ i, D i * ‖L (b i)‖₊) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]

end LinearMap

section ClassCoordinates

-- `classCoordinates` is defined only for `M : Type`, through its integral period classes.
variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ (deRhamCohomology I M 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **The class coordinates are bounded for the uniform norm.** On a manifold with
finite-dimensional `H¹_dR(M)` and a continuous Riemannian metric, there is a constant `D` such that
the class coordinates `(∫_{c₁} α, …, ∫_{c_b} α)` of every closed one-form `α` with
`|α_x(v)| ≤ C ‖v‖` for all tangent vectors `v` have sup norm at most `C D`. -/
theorem exists_forall_norm_classCoordinates_le :
    ∃ D : ℝ≥0, ∀ (α : closedForms I M 1) (C : ℝ≥0),
      (∀ x (v : TangentSpace I x), |(α.val : RoughForm I M ℝ 1) x ![v]| ≤ C * ‖v‖) →
      ‖classCoordinates I M α‖ ≤ C * D := by
  obtain ⟨D, hD⟩ := exists_forall_norm_apply_mk_le (periodDualBasis I M).equivFun.toLinearMap
  refine ⟨D, fun α C hα ↦ ?_⟩
  rw [classCoordinates_eq_repr, ← Basis.equivFun_apply]
  exact hD α C hα

end ClassCoordinates

end deRhamCohomology

end TauCeti
