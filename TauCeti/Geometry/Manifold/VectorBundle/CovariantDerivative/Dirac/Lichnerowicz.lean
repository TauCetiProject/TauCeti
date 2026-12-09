/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Clifford
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.ScalarOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Weitzenbock
import TauCeti.Analysis.InnerProductSpace.Trace.Clifford
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Module.Basic

/-!
# The Lichnerowicz formula for a Clifford connection

Let `V` be a bundle of Clifford modules over a Riemannian manifold `M`: a vector bundle with a
Clifford multiplication `c x : T_x M → End (V x)` satisfying `c(v)² = -⟪v, v⟫`, and a connection
`∇` compatible with `c` and the Levi-Civita connection. The Weitzenböck formula
(`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add`) writes the square of
the Dirac operator as `D² σ = ∇*∇ σ + (1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) R(eᵢ, eⱼ) σ`, with `R` the
curvature of `∇`. This file splits the curvature term into a scalar part, fixed by the Riemannian
geometry, and a part carried by the twisting of `V`.

**The spin curvature.** The Levi-Civita curvature `R(u, v)` is a skew endomorphism of `T_x M`,
and it acts on `V x` through the Clifford multiplication as

`R^S(u, v) = (1 / 4) ∑ₖ c(eₖ) c(R(u, v) eₖ) = (1 / 4) ∑ₖ ∑ₗ ⟪R(u, v) eₖ, eₗ⟫ c(eₖ) c(eₗ)`

(`TauCeti.spinCurvature`, `TauCeti.spinCurvature_eq_sum`, `TauCeti.spinCurvature_apply_eq_sum_sum`),
for any orthonormal basis `eₖ`. On the spinor bundle of a spin manifold this is the curvature of
the spin connection (Lawson–Michelsohn, Theorem II.4.15). Like `R`, it is bilinear and antisymmetric
in `u, v` (`TauCeti.spinCurvature_add_left`, `TauCeti.spinCurvature_smul_left`,
`TauCeti.spinCurvature_antisymm` and their right-hand versions). Two further facts about it hold on
every Clifford module.

* It is the infinitesimal spin action of `R(u, v)`: its commutator with a Clifford
  multiplication is `[R^S(u, v), c(w)] = c(R(u, v) w)`
  (`TauCeti.spinCurvature_apply_clifford_sub`). This is the Clifford-algebra identity
  `TauCeti.sum_ι_mul_ι_lie_ι` for the skew endomorphism `R(u, v)`, carried to `V x`.
* Its Clifford contraction is the scalar curvature:
  `(1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) R^S(eᵢ, eⱼ) = Scal / 4`
  (`TauCeti.sum_sum_clifford_spinCurvature`). This is the algebraic identity
  `TauCeti.FourTensor.sum_sum_inv_two_smul_ι_mul_ι_mul_inv_four_smul_sum_sum_smul_ι_mul_ι` in the
  Clifford algebra of `-‖·‖²`, carried to `V x` by the universal property, since the Levi-Civita
  curvature is an algebraic curvature tensor.

**The twisting curvature.** The difference `K = R - R^S`
(`CovariantDerivative.twistingCurvature`) is the curvature of `V` relative to its Clifford
structure. For a connection compatible with a smooth Clifford multiplication the curvature
satisfies `[R(u, v), c(w)] = c(R(u, v) w)`
(`CovariantDerivative.curvatureTensor_leibniz_of_isCliffordCompatibleAt`), so `K(u, v)` commutes
with every Clifford multiplication (`CovariantDerivative.twistingCurvature_apply_clifford`). For a
twisted spinor bundle `V = S ⊗ W` with the product connection it is the curvature of `W`, and on the
spinor bundle of a `Spinᶜ` structure it is half the curvature of the determinant line acting by `i`
(Lawson–Michelsohn, Theorem II.8.17 and Appendix D); those identifications are not made here. The
twist of `∇` by a
scalar one-form `θ` along a parallel `J` adds `dθ ⊗ J` to it
(`CovariantDerivative.twistingCurvature_addOneForm_smulRightOneForm`). It is bilinear and
antisymmetric in `u, v` (`CovariantDerivative.twistingCurvature_add_left`,
`CovariantDerivative.twistingCurvature_antisymm` and their companions). The Clifford contraction
`∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ)` does not depend on the orthonormal basis
(`CovariantDerivative.sum_sum_clifford_twistingCurvature_eq_sum_sum`), as for every bilinear map
(`TauCeti.sum_sum_clifford_eq_sum_sum`).

**The Lichnerowicz formula.** Hence

`D² σ = ∇*∇ σ + (Scal / 4) σ + (1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) σ`

(`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add_scalarCurvature_add`), and
for a connection with vanishing twisting curvature `D² = ∇*∇ + Scal / 4`
(`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add_scalarCurvature`). For a
metric connection a solution of `D σ = 0` satisfies the Bochner identity

`Δ |σ|² / 2 = ∑ᵢ |∇_{eᵢ} σ|² + (Scal / 4) |σ|² + ⟪(1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) σ, σ⟫`

(`laplaceBeltrami_norm_sq_div_two_eq_sum_add_scalarCurvature_add_of_diracOperator_eq_zero` in
`CovariantDerivative.IsMetricCompatible`).
So on a closed manifold of positive scalar curvature a solution of `D σ = 0` on which the twisting
term is nonnegative vanishes
(`CovariantDerivative.IsMetricCompatible.eq_zero_of_diracOperator_eq_zero_of_scalarCurvature_pos`):
at a maximum of `|σ|` the rough Laplacian pairs nonnegatively with `σ`. For the spin Dirac operator
this gives Lichnerowicz's theorem that a closed spin manifold of positive scalar curvature has no
harmonic spinors, once the curvature of the spin connection is shown to be the spin curvature, so
that its twisting curvature vanishes; that identification is not made here.

## Main definitions

* `TauCeti.spinCurvature`: the spin curvature `R^S(u, v) = (1 / 4) ∑ₖ c(eₖ) c(R(u, v) eₖ)`.
* `CovariantDerivative.twistingCurvature`: the twisting curvature `K = R - R^S` of a connection.

## Main results

* `TauCeti.spinCurvature_apply_clifford_sub`: `[R^S(u, v), c(w)] = c(R(u, v) w)`.
* `TauCeti.sum_sum_clifford_spinCurvature`:
  `(1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) R^S(eᵢ, eⱼ) = Scal / 4`.
* `CovariantDerivative.twistingCurvature_apply_clifford`: the twisting curvature commutes with
  Clifford multiplication.
* `CovariantDerivative.sum_sum_clifford_twistingCurvature_eq_sum_sum`: the Clifford contraction of
  the twisting curvature does not depend on the orthonormal basis.
* `CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add_scalarCurvature_add`: the
  Lichnerowicz formula `D² = ∇*∇ + Scal / 4 + (1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ)`.
* `CovariantDerivative.IsMetricCompatible.eq_zero_of_diracOperator_eq_zero_of_scalarCurvature_pos`:
  the vanishing theorem in positive scalar curvature.

## References

* A. Lichnerowicz, *Spineurs harmoniques*, C. R. Acad. Sci. Paris 257 (1963), 7–9.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Theorems II.4.15, II.8.8 and II.8.17, and Appendix D.
* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 2nd ed., World Scientific, 2007,
  Theorem 12.2.33 and Exercise 12.1.68.
-/

public section

noncomputable section

open Bundle Filter Set CliffordAlgebra
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti

open CovariantDerivative (leviCivitaConnection)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x)

/-- **The spin curvature** of a Clifford multiplication `c` at `x`: the Levi-Civita curvature
`R(u, v)`, a skew endomorphism of `T_x M`, acting through the Clifford multiplication as
`R^S(u, v) = (1 / 4) ∑ₖ c(eₖ) c(R(u, v) eₖ)` for an orthonormal basis `eₖ`
(`TauCeti.spinCurvature_eq_sum`). On the spinor bundle of a spin manifold it is the curvature of
the spin connection (Lawson–Michelsohn, Theorem II.4.15). -/
def spinCurvature (x : M) (u v : TangentSpace I x) : V x →L[ℝ] V x :=
  (4 : ℝ)⁻¹ • LinearMap.BilinMap.metricTrace
    (LinearMap.mk₂ ℝ
      (fun p q ↦ (c x p).comp (c x ((leviCivitaConnection I M).curvatureTensor x u v q)))
      (fun p p' q ↦ by simp only [map_add, ContinuousLinearMap.add_comp])
      (fun a p q ↦ by simp only [map_smul, ContinuousLinearMap.smul_comp])
      (fun p q q' ↦ by simp only [map_add, ContinuousLinearMap.comp_add])
      (fun a p q ↦ by simp only [map_smul, ContinuousLinearMap.comp_smul]))

variable {c} {x : M}

/-- The spin curvature in an orthonormal basis: `R^S(u, v) = (1 / 4) ∑ₖ c(eₖ) c(R(u, v) eₖ)`. -/
theorem spinCurvature_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    spinCurvature c x u v =
      (4 : ℝ)⁻¹ • ∑ k,
        (c x (b k)).comp (c x ((leviCivitaConnection I M).curvatureTensor x u v (b k))) := by
  rw [spinCurvature, LinearMap.BilinMap.metricTrace_eq_sum _ b]
  rfl

/-- The spin curvature as a double sum over an orthonormal basis,
`R^S(u, v) s = (1 / 4) ∑ₖ ∑ₗ ⟪R(u, v) eₖ, eₗ⟫ c(eₖ) c(eₗ) s`, with the coefficients written
through the curvature four-tensor `r(u, v, z, w) = ⟪R(u, v) w, z⟫`. -/
theorem spinCurvature_apply_eq_sum_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) (s : V x) :
    spinCurvature c x u v s = (4 : ℝ)⁻¹ • ∑ k, ∑ l,
      (leviCivitaConnection I M).curvatureFourTensor x ![u, v, b l, b k] •
        c x (b k) (c x (b l) s) := by
  rw [spinCurvature_eq_sum b]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    CovariantDerivative.curvatureFourTensor_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [← b.sum_repr' ((leviCivitaConnection I M).curvatureTensor x u v (b k))]
  simp only [map_sum, map_smul, sum_apply, smul_apply, real_inner_comm]

/-- The spin curvature is additive in its first argument. -/
theorem spinCurvature_add_left (u u' v : TangentSpace I x) :
    spinCurvature c x (u + u') v = spinCurvature c x u v + spinCurvature c x u' v := by
  simp only [spinCurvature_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x)), map_add,
    LinearMap.add_apply, ContinuousLinearMap.comp_add, Finset.sum_add_distrib, smul_add]

/-- The spin curvature is homogeneous in its first argument. -/
theorem spinCurvature_smul_left (a : ℝ) (u v : TangentSpace I x) :
    spinCurvature c x (a • u) v = a • spinCurvature c x u v := by
  simp only [spinCurvature_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x)), map_smul,
    LinearMap.smul_apply, ContinuousLinearMap.comp_smul, ← Finset.smul_sum, smul_comm a]

/-- The spin curvature is additive in its second argument. -/
theorem spinCurvature_add_right (u v v' : TangentSpace I x) :
    spinCurvature c x u (v + v') = spinCurvature c x u v + spinCurvature c x u v' := by
  simp only [spinCurvature_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x)), map_add,
    LinearMap.add_apply, ContinuousLinearMap.comp_add, Finset.sum_add_distrib, smul_add]

/-- The spin curvature is homogeneous in its second argument. -/
theorem spinCurvature_smul_right (a : ℝ) (u v : TangentSpace I x) :
    spinCurvature c x u (a • v) = a • spinCurvature c x u v := by
  simp only [spinCurvature_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x)), map_smul,
    LinearMap.smul_apply, ContinuousLinearMap.comp_smul, ← Finset.smul_sum, smul_comm a]

/-- Swapping the two tangent-vector arguments negates the spin curvature. -/
theorem spinCurvature_antisymm (u v : TangentSpace I x) :
    spinCurvature c x u v = -spinCurvature c x v u := by
  rw [spinCurvature_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x)) u v,
    spinCurvature_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x)) v u,
    (leviCivitaConnection I M).curvatureTensor_antisymm x u v]
  simp only [LinearMap.neg_apply, map_neg, ContinuousLinearMap.comp_neg, Finset.sum_neg_distrib,
    smul_neg]

variable (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
include hcl

/-- **The spin curvature is the infinitesimal spin action of the curvature.** Under the Clifford
relation `c(v)² = -⟪v, v⟫`, the commutator of the spin curvature with a Clifford multiplication is
the Clifford multiplication by the curvature: `[R^S(u, v), c(w)] = c(R(u, v) w)`. -/
theorem spinCurvature_apply_clifford_sub (u v w : TangentSpace I x) (s : V x) :
    spinCurvature c x u v (c x w s) - c x w (spinCurvature c x u v s) =
      c x ((leviCivitaConnection I M).curvatureTensor x u v w) s := by
  -- This is `TauCeti.sum_ι_mul_ι_lie_ι` for the skew `R(u, v)`, carried to `V x` by the action
  -- of the Clifford algebra of `Q v = -‖v‖²` through `c`.
  set φ := liftEnd (-LinearMap.BilinMap.toQuadraticMap (innerₗ (TangentSpace I x)))
    ((ContinuousLinearMap.coeLM ℝ).comp (c x : TangentSpace I x →ₗ[ℝ] V x →L[ℝ] V x))
    (fun v s ↦ by simp [hcl])
  have hφ (v : TangentSpace I x) (s : V x) : φ (CliffordAlgebra.ι _ v) s = c x v s := by
    simp [φ]
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set A := (leviCivitaConnection I M).curvatureTensor x u v
  have hskew (p q : TangentSpace I x) : ⟪A p, q⟫ = -⟪p, A q⟫ :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg
      x u v p q
  have key := LinearMap.congr_fun (congrArg φ
    (sum_ι_mul_ι_lie_ι (fun v ↦ by simp) b hskew w)) s
  simp only [Ring.lie_def, map_sub, map_mul, map_sum, map_smul, LinearMap.sub_apply,
    mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply, hφ] at key
  rw [spinCurvature_eq_sum b]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, map_smul, map_sum]
  linear_combination (norm := module) (4 : ℝ)⁻¹ • key

/-- **The spin curvature contracts to the scalar curvature.** Under the Clifford relation
`c(v)² = -⟪v, v⟫`, for every orthonormal basis `eᵢ` of `T_x M`,
`(1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) R^S(eᵢ, eⱼ) s = (Scal / 4) s`, where `Scal` is the scalar curvature of
the Levi-Civita connection. This is the scalar term of the Lichnerowicz formula. -/
theorem sum_sum_clifford_spinCurvature {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (s : V x) :
    (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (spinCurvature c x (b i) (b j) s)) =
      ((leviCivitaConnection I M).scalarCurvature x / 4) • s := by
  -- The Clifford algebra of `Q v = -‖v‖²` acts on `V x` through `c`.
  set φ := liftEnd (-LinearMap.BilinMap.toQuadraticMap (innerₗ (TangentSpace I x)))
    ((ContinuousLinearMap.coeLM ℝ).comp (c x : TangentSpace I x →ₗ[ℝ] V x →L[ℝ] V x))
    (fun v s ↦ by simp [hcl])
  have hφ (v : TangentSpace I x) (s : V x) : φ (CliffordAlgebra.ι _ v) s = c x v s := by
    simp [φ]
  have hQ (v : TangentSpace I x) :
      (-LinearMap.BilinMap.toQuadraticMap (innerₗ (TangentSpace I x))) v = -‖v‖ ^ 2 := by
    simp
  have hr := CovariantDerivative.IsMetricCompatible.isAlgebraicCurvature_curvatureFourTensor _
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I)
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x
  have key := LinearMap.congr_fun (congrArg φ
    (FourTensor.sum_sum_inv_two_smul_ι_mul_ι_mul_inv_four_smul_sum_sum_smul_ι_mul_ι hQ hr b)) s
  simp only [map_sum, map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, hφ, AlgHom.commutes, Module.algebraMap_end_apply,
    CovariantDerivative.scalar_curvatureFourTensor] at key
  rw [← key]
  simp only [spinCurvature_apply_eq_sum_sum b, map_smul, map_sum, Finset.smul_sum]

end TauCeti

namespace CovariantDerivative

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section Twisting

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x)

/-- **The twisting curvature** `K = R - R^S` of a connection `∇` on a bundle of Clifford modules:
its curvature `R` minus the spin curvature `R^S` (`TauCeti.spinCurvature`) of the Clifford
multiplication `c`. For a connection compatible with `c` it commutes with Clifford multiplication
(`CovariantDerivative.twistingCurvature_apply_clifford`); it is the curvature term of the
Lichnerowicz formula beyond the scalar curvature. -/
def twistingCurvature (x : M) (u v : TangentSpace I x) : V x →ₗ[ℝ] V x :=
  cov.curvatureTensor x u v - (spinCurvature c x u v : V x →ₗ[ℝ] V x)

@[simp]
theorem twistingCurvature_apply (x : M) (u v : TangentSpace I x) (s : V x) :
    cov.twistingCurvature c x u v s = cov.curvatureTensor x u v s - spinCurvature c x u v s :=
  (rfl)

/-- The curvature is the sum of the spin curvature and the twisting curvature. -/
theorem curvatureTensor_apply_eq_spinCurvature_add (x : M) (u v : TangentSpace I x) (s : V x) :
    cov.curvatureTensor x u v s = spinCurvature c x u v s + cov.twistingCurvature c x u v s := by
  rw [twistingCurvature_apply, add_sub_cancel]

variable {cov c} {x : M}

/-- The twisting curvature is additive in its first argument. -/
theorem twistingCurvature_add_left (u u' v : TangentSpace I x) :
    cov.twistingCurvature c x (u + u') v =
      cov.twistingCurvature c x u v + cov.twistingCurvature c x u' v := by
  ext s
  simp only [twistingCurvature_apply, spinCurvature_add_left, map_add, LinearMap.add_apply,
    add_apply]
  abel

/-- The twisting curvature is homogeneous in its first argument. -/
theorem twistingCurvature_smul_left (a : ℝ) (u v : TangentSpace I x) :
    cov.twistingCurvature c x (a • u) v = a • cov.twistingCurvature c x u v := by
  ext s
  simp only [twistingCurvature_apply, spinCurvature_smul_left, map_smul, LinearMap.smul_apply,
    smul_apply, smul_sub]

/-- The twisting curvature is additive in its second argument. -/
theorem twistingCurvature_add_right (u v v' : TangentSpace I x) :
    cov.twistingCurvature c x u (v + v') =
      cov.twistingCurvature c x u v + cov.twistingCurvature c x u v' := by
  ext s
  simp only [twistingCurvature_apply, spinCurvature_add_right, map_add, LinearMap.add_apply,
    add_apply]
  abel

/-- The twisting curvature is homogeneous in its second argument. -/
theorem twistingCurvature_smul_right (a : ℝ) (u v : TangentSpace I x) :
    cov.twistingCurvature c x u (a • v) = a • cov.twistingCurvature c x u v := by
  ext s
  simp only [twistingCurvature_apply, spinCurvature_smul_right, map_smul, LinearMap.smul_apply,
    smul_apply, smul_sub]

/-- Swapping the two tangent-vector arguments negates the twisting curvature. -/
theorem twistingCurvature_antisymm (u v : TangentSpace I x) :
    cov.twistingCurvature c x u v = -cov.twistingCurvature c x v u := by
  ext s
  rw [twistingCurvature_apply, cov.curvatureTensor_antisymm x u v, spinCurvature_antisymm u v]
  simp only [LinearMap.neg_apply, neg_apply, twistingCurvature_apply]
  abel

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Clifford contraction `∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) R(eᵢ, eⱼ) s` of the curvature does not depend on
the orthonormal basis `eᵢ` of `T_x M`. -/
theorem sum_sum_clifford_curvatureTensor_eq_sum_sum {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (b' : OrthonormalBasis ι' ℝ (TangentSpace I x))
    (s : V x) :
    ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) s)) =
      ∑ i, ∑ j, c x (b' i) (c x (b' j) (cov.curvatureTensor x (b' i) (b' j) s)) :=
  sum_sum_clifford_eq_sum_sum
    ((ContinuousLinearMap.coeLM ℝ).comp (c x : TangentSpace I x →ₗ[ℝ] V x →L[ℝ] V x))
    ((cov.curvatureTensor x).compr₂ (LinearMap.applyₗ s)) b b'

/-- The Clifford contraction `∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) s` of the twisting curvature does not
depend on the orthonormal basis `eᵢ` of `T_x M`. -/
theorem sum_sum_clifford_twistingCurvature_eq_sum_sum {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (b' : OrthonormalBasis ι' ℝ (TangentSpace I x))
    (s : V x) :
    ∑ i, ∑ j, c x (b i) (c x (b j) (cov.twistingCurvature c x (b i) (b j) s)) =
      ∑ i, ∑ j, c x (b' i) (c x (b' j) (cov.twistingCurvature c x (b' i) (b' j) s)) :=
  sum_sum_clifford_eq_sum_sum
    ((ContinuousLinearMap.coeLM ℝ).comp (c x : TangentSpace I x →ₗ[ℝ] V x →L[ℝ] V x))
    (LinearMap.mk₂ ℝ (fun u v ↦ cov.twistingCurvature c x u v s)
      (fun u u' v ↦ by rw [twistingCurvature_add_left, LinearMap.add_apply])
      (fun a u v ↦ by rw [twistingCurvature_smul_left, LinearMap.smul_apply])
      (fun u v v' ↦ by rw [twistingCurvature_add_right, LinearMap.add_apply])
      (fun a u v ↦ by rw [twistingCurvature_smul_right, LinearMap.smul_apply])) b b'

variable (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
include hcl

/-- **The twisting curvature commutes with Clifford multiplication.** If the curvature of `∇`
acts on Clifford multiplication as a derivation,
`R(u, v) (c(w) e) = c(R(u, v) w) e + c(w) R(u, v) e` with `R(u, v) w` the Levi-Civita curvature,
as it does for a connection compatible with a smooth Clifford multiplication
(`CovariantDerivative.curvatureTensor_leibniz_of_isCliffordCompatibleAt`), then
`K(u, v) (c(w) e) = c(w) K(u, v) e`. -/
theorem twistingCurvature_apply_clifford {u v : TangentSpace I x}
    (hleib : ∀ (w : TangentSpace I x) (e : V x), cov.curvatureTensor x u v (c x w e) =
      c x ((leviCivitaConnection I M).curvatureTensor x u v w) e +
        c x w (cov.curvatureTensor x u v e))
    (w : TangentSpace I x) (e : V x) :
    cov.twistingCurvature c x u v (c x w e) = c x w (cov.twistingCurvature c x u v e) := by
  have h := spinCurvature_apply_clifford_sub hcl u v w e
  rw [twistingCurvature_apply, twistingCurvature_apply, hleib, map_sub]
  linear_combination (norm := module) -h

/-- **The curvature term of the Lichnerowicz formula.** Under the Clifford relation
`c(v)² = -⟪v, v⟫`, for every orthonormal basis `eᵢ` of `T_x M`,
`(1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) R(eᵢ, eⱼ) s = (Scal / 4) s + (1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) s`,
where `R` is the curvature of `∇`, `K` its twisting curvature and `Scal` the scalar curvature. -/
theorem sum_sum_clifford_curvatureTensor_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (s : V x) :
    (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) s)) =
      ((leviCivitaConnection I M).scalarCurvature x / 4) • s +
        (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.twistingCurvature c x (b i) (b j) s)) := by
  rw [← sum_sum_clifford_spinCurvature hcl b s, ← smul_add]
  simp only [curvatureTensor_apply_eq_spinCurvature_add cov c, map_add,
    Finset.sum_add_distrib]

variable {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
  (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
      c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
include hσ hcd hcomp

/-- **The Lichnerowicz formula.** Let the Clifford multiplication `c` satisfy `c(v)² = -⟪v, v⟫` at
`x` and be differentiable and compatible with `∇` and the Levi-Civita connection there. Then for
every smooth section `σ` and every orthonormal basis `eᵢ` of `T_x M`,

`D (D σ) = ∇*∇ σ + (Scal / 4) σ + (1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) σ`

at `x`, where `Scal` is the scalar curvature and `K` the twisting curvature of `∇`. -/
theorem diracOperator_diracOperator_eq_roughLaplacian_add_scalarCurvature_add {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.diracOperator c (cov.diracOperator c σ) x =
      cov.roughLaplacian (leviCivitaConnection I M) σ x +
        ((leviCivitaConnection I M).scalarCurvature x / 4) • σ x +
          (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.twistingCurvature c x (b i) (b j) (σ x)))
    := by
  rw [diracOperator_diracOperator_eq_roughLaplacian_add cov c (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) hσ hcd hcomp
    (by rw [torsion_leviCivitaConnection_eq_zero]; rfl) hcl b,
    sum_sum_clifford_curvatureTensor_eq hcl b, add_assoc]

/-- **The Lichnerowicz formula for a connection without twisting curvature**: if the twisting
curvature of `∇` vanishes on `σ` at `x`, then `D (D σ) = ∇*∇ σ + (Scal / 4) σ` at `x`. -/
theorem diracOperator_diracOperator_eq_roughLaplacian_add_scalarCurvature
    (hK : ∀ u v, cov.twistingCurvature c x u v (σ x) = 0) :
    cov.diracOperator c (cov.diracOperator c σ) x =
      cov.roughLaplacian (leviCivitaConnection I M) σ x +
        ((leviCivitaConnection I M).scalarCurvature x / 4) • σ x := by
  rw [diracOperator_diracOperator_eq_roughLaplacian_add_scalarCurvature_add hcl hσ hcd hcomp
    (stdOrthonormalBasis ℝ (TangentSpace I x))]
  simp [hK]

/-- **The Lichnerowicz equation of a solution of the Dirac equation.** Under the hypotheses of
`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add_scalarCurvature_add`, if
`D σ` vanishes near `x`, then
`∇*∇ σ + (Scal / 4) σ + (1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) σ = 0` at `x`. -/
theorem roughLaplacian_add_scalarCurvature_add_eq_zero_of_diracOperator_eq_zero {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hD : ∀ᶠ y in 𝓝 x, cov.diracOperator c σ y = 0) :
    cov.roughLaplacian (leviCivitaConnection I M) σ x +
        ((leviCivitaConnection I M).scalarCurvature x / 4) • σ x +
          (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.twistingCurvature c x (b i) (b j) (σ x)))
      = 0 := by
  rw [add_assoc, ← sum_sum_clifford_curvatureTensor_eq hcl b]
  exact roughLaplacian_add_eq_zero_of_diracOperator_eq_zero cov c (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) hσ hcd hcomp
    (by rw [torsion_leviCivitaConnection_eq_zero]; rfl) hcl b hD

end Twisting

section NormedFibre

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {σ : Π y : M, V y}

/-- **The twisting curvature of a connection twisted by a scalar one-form.** If `J` is a smooth
field of endomorphisms parallel along the smooth section `σ` at `x`, then twisting `∇` by the
one-form `θ` along `J` adds `dθ ⊗ J` to its twisting curvature:
`K^(∇ + θ ⊗ J)(u, v) σ = K^∇(u, v) σ + dθ(u, v) J σ` at `x`. For the spinor bundle of a
`Spinᶜ` structure, changing the connection on the determinant line by `2 i θ` changes the
twisting curvature by `dθ` acting through `i`. -/
theorem twistingCurvature_addOneForm_smulRightOneForm (θ : SmoothForm I M ℝ 1)
    {J : Π x : M, V x →L[ℝ] V x}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hσ : CMDiff ∞ (T% σ)) {x : M} (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v))
    (u v : TangentSpace I x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).twistingCurvature c x u v (σ x) =
      cov.twistingCurvature c x u v (σ x) + mextDeriv θ.val x ![u, v] • J x (σ x) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  rw [twistingCurvature_apply, twistingCurvature_apply,
    curvatureTensor_addOneForm_smulRightOneForm cov θ hJs hσ hJ]
  abel

end NormedFibre

section Metric

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {σ : Π y : M, V y}

namespace IsMetricCompatible

/-- **The Bochner identity with scalar curvature.** Let `∇` be a metric connection and `c` a
Clifford multiplication satisfying `c(v)² = -⟪v, v⟫` at `x`, differentiable there and compatible
with `∇` and the Levi-Civita connection. If `D σ` vanishes near `x` for a smooth section `σ`, then
for every orthonormal basis `eᵢ` of `T_x M`

`Δ |σ|² / 2 = ∑ᵢ |∇_{eᵢ} σ|² + (Scal / 4) |σ|² + ⟪(1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) σ, σ⟫`

at `x`, where `Δ = div ∘ grad`, `Scal` is the scalar curvature and `K` the twisting curvature of
`∇`. -/
theorem laplaceBeltrami_norm_sq_div_two_eq_sum_add_scalarCurvature_add_of_diracOperator_eq_zero
    (hcov : cov.IsMetricCompatible) (hσ : CMDiff ∞ (T% σ)) {x : M}
    (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
    (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
    (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hD : ∀ᶠ y in 𝓝 x, cov.diracOperator c σ y = 0) :
    TauCeti.Manifold.laplaceBeltrami I (fun y ↦ ‖σ y‖ ^ 2) x / 2 =
      ∑ i, ‖cov σ x (b i)‖ ^ 2 + (leviCivitaConnection I M).scalarCurvature x / 4 * ‖σ x‖ ^ 2 +
        ⟪(2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.twistingCurvature c x (b i) (b j) (σ x))),
          σ x⟫ := by
  rw [hcov.laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_eq_zero c hσ hcd hcomp hcl b hD,
    sum_sum_clifford_curvatureTensor_eq hcl b, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, add_assoc]

/-- **Lichnerowicz's vanishing theorem.** On a compact boundaryless Riemannian manifold of
positive scalar curvature, let `∇` be a metric connection on a bundle of Clifford modules,
compatible with the Clifford multiplication `c` and the Levi-Civita connection, with
`c(v)² = -⟪v, v⟫`. If a smooth section `σ` solves `D σ = 0` and its twisting term
`⟪(1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) σ, σ⟫` is nonnegative in some field of orthonormal bases
`eᵢ`, then `σ = 0`. The twisting term does not depend on the basis
(`CovariantDerivative.sum_sum_clifford_twistingCurvature_eq_sum_sum`). -/
theorem eq_zero_of_diracOperator_eq_zero_of_scalarCurvature_pos [CompactSpace M] [I.Boundaryless]
    (hcov : cov.IsMetricCompatible) (hσ : CMDiff ∞ (T% σ))
    (hcd : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
    (hcomp : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
    (hcl : ∀ (x : M) (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hD : ∀ y, cov.diracOperator c σ y = 0)
    (hscal : ∀ y, 0 < (leviCivitaConnection I M).scalarCurvature y)
    {ι : Type*} [Fintype ι] (b : ∀ y : M, OrthonormalBasis ι ℝ (TangentSpace I y))
    (hK : ∀ y, 0 ≤ ⟪(2 : ℝ)⁻¹ • ∑ i, ∑ j, c y (b y i) (c y (b y j)
      (cov.twistingCurvature c y (b y i) (b y j) (σ y))), σ y⟫)
    (x : M) : σ x = 0 := by
  -- `|σ|` attains its maximum at some point `x₀`.
  have hcont : Continuous fun y ↦ ‖σ y‖ := by
    have h2 : Continuous fun y ↦ ‖σ y‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using (hσ.inner_bundle hσ).continuous
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h2.sqrt
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩ hcont.continuousOn
  -- There `⟪∇*∇σ, σ⟫ ≥ 0`, while the Lichnerowicz equation makes it at most `-(Scal / 4) |σ|²`.
  have hlap := hcov.sum_norm_sq_le_inner_roughLaplacian_of_isLocalMax hσ
    (hx₀.isLocalMax Filter.univ_mem) (b x₀)
  have heq := roughLaplacian_add_scalarCurvature_add_eq_zero_of_diracOperator_eq_zero (hcl x₀) hσ
    (hcd x₀) (hcomp x₀) (b x₀) (Filter.Eventually.of_forall hD)
  have hinner := congrArg (⟪·, σ x₀⟫) heq
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_zero_left] at hinner
  have hnonneg : 0 ≤ ⟪cov.roughLaplacian (leviCivitaConnection I M) σ x₀, σ x₀⟫ :=
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hlap
  have hK₀ := hK x₀
  rw [real_inner_smul_left] at hK₀
  have hx₀0 : ‖σ x₀‖ ^ 2 = 0 := by
    refine le_antisymm (not_lt.1 fun h ↦ ?_) (sq_nonneg _)
    have := mul_pos (div_pos (hscal x₀) four_pos) h
    linarith
  have hle : ‖σ x‖ ≤ ‖σ x₀‖ := hx₀ (Set.mem_univ x)
  rw [← norm_eq_zero]
  exact le_antisymm (hle.trans (by simpa using hx₀0)) (norm_nonneg _)

/-- **Vanishing in positive scalar curvature without twisting curvature.** On a compact
boundaryless Riemannian manifold of positive scalar curvature, let `∇` be a metric connection on a
bundle of Clifford modules, compatible with the Clifford multiplication `c` and the Levi-Civita
connection, with `c(v)² = -⟪v, v⟫`. Then every smooth solution of `D σ = 0` on which the twisting
curvature of `∇` vanishes is zero. For the spin connection on the spinor bundle of a spin manifold
this is Lichnerowicz's theorem once its curvature is shown to be the spin curvature, which is not
done here. -/
theorem eq_zero_of_diracOperator_eq_zero_of_twistingCurvature_eq_zero [CompactSpace M]
    [I.Boundaryless] (hcov : cov.IsMetricCompatible) (hσ : CMDiff ∞ (T% σ))
    (hcd : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
    (hcomp : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
    (hcl : ∀ (x : M) (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hD : ∀ y, cov.diracOperator c σ y = 0)
    (hscal : ∀ y, 0 < (leviCivitaConnection I M).scalarCurvature y)
    (hK : ∀ (y : M) (u v : TangentSpace I y), cov.twistingCurvature c y u v (σ y) = 0)
    (x : M) : σ x = 0 :=
  -- Any field of orthonormal bases will do; the tangent spaces all have the dimension of `E`.
  hcov.eq_zero_of_diracOperator_eq_zero_of_scalarCurvature_pos hσ hcd hcomp hcl hD hscal
    (fun y ↦ (stdOrthonormalBasis ℝ (TangentSpace I y)).reindex
      (finCongr (show Module.finrank ℝ (TangentSpace I y) = Module.finrank ℝ E by rfl)))
    (fun y ↦ by simp [hK]) x

end IsMetricCompatible

end Metric

end CovariantDerivative
