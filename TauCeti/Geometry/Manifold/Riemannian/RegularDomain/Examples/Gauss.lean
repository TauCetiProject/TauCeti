/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Gauss
public import TauCeti.Geometry.Manifold.Riemannian.ClosedBall.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.ProjectionSublevel
import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Examples
import TauCeti.Geometry.Manifold.Riemannian.ClosedBall.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# The Gauss equation for the sphere and the cylinder

For a regular domain `M` of a flat inner product space `F`, embedded by a local Riemannian
isometry `j : M → F`, the ambient curvature term of the Gauss equation vanishes, and the
sectional curvature of the boundary is
`K^{∂M}(X, Y) = (II(X, X) II(Y, Y) - II(X, Y)²) / det Gram(X, Y)`
(`TauCeti.IsBoundaryDefiningFunctionOn.sectionalCurvature_eq_of_flat`), for any smooth
Levi-Civita connection of a metric on `∂M` that is the induced metric near the base point.

Two Checks of RiemannianManifoldsWithConvexBoundary §3.6:

* the unit sphere bounding the closed unit ball of `E`, `dim E = n + 1`: `II = h` gives sectional
  curvature `0 + 1 · 1 - 0 = 1` on every pair of linearly independent tangent vectors
  (`TauCeti.sectionalCurvature_boundary_closedBall`);
* the boundary of the solid cylinder `{x₀² + x₁² ≤ 1}` of `ℝ³`: its second fundamental form has
  the axis direction in its kernel, so `II(X, X) II(Y, Y) = II(X, Y)²`
  (`TauCeti.boundarySecondFundamentalForm_solidCylinder_mul_self`), and the Gauss equation gives
  the flat cylinder, sectional curvature `0`
  (`TauCeti.sectionalCurvature_boundary_solidCylinder`).

The `B` halves of these Checks are in
`TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Immersion`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

/-! ### Flat ambient space -/

section Flat

attribute [local instance] isManifold_boundary

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : (𝓡∂ (n + 1)).boundary M ↦
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  {covM : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)}
  [ContMDiffCovariantDerivative covM ∞]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {j : M → F} {ρ : F → ℝ} {U : Set M} {q : (𝓡∂ (n + 1)).boundary M}
  {V : Set ((𝓡∂ (n + 1)).boundary M)}

/-- **The Gauss equation in a flat ambient space.** Let `j : M → F` be a local Riemannian
isometry into a flat inner product space, `ρ` be `C²` at `j q` with `ρ ∘ j` a boundary defining
function of `M` near `q ∈ ∂M`, and let the metric of `∂M` be the induced metric on an open set
`V ∋ q`. Then the sectional curvature of `∂M` at `q` is
`K(X, Y) = (II(X, X) II(Y, Y) - II(X, Y)²) / det Gram(X, Y)`. -/
theorem IsBoundaryDefiningFunctionOn.sectionalCurvature_eq_of_flat
    (h : covM.IsLeviCivitaConnection) (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) 𝓘(ℝ, F) j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 ρ (j q)) (hV : IsOpen V) (hqV : q ∈ V)
    (hh : ∀ y ∈ V, ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y,
      ⟪u, w⟫_ℝ = boundaryInducedForm y u w)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    covM.sectionalCurvature h.isMetricCompatible q u v =
      (boundarySecondFundamentalForm q u u * boundarySecondFundamentalForm q v v -
        boundarySecondFundamentalForm q u v ^ 2) / (Matrix.gram ℝ ![u, v]).det := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1
      (EuclideanSpace ℝ (Fin n))
      (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y) :=
    IsContMDiffRiemannianBundle.of_le one_le_two
  rw [hρU.sectionalCurvature_eq_sectionalCurvature_add h hj hqU hρ hV hqV hh u v,
    sectionalCurvature_apply, curvatureTensor_leviCivitaConnection_model_space]
  simp

end Flat

/-! ### Umbilic and degenerate second fundamental forms -/

section Algebra

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- If a bilinear form is `c` times the inner product, then
`(B(u, u) B(v, v) - B(u, v)²) / det Gram(u, v) = c²` on linearly independent vectors. -/
theorem mul_self_sub_sq_div_det_gram_of_eq_smul_inner {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} {c : ℝ}
    (hB : ∀ u w, B u w = c * ⟪u, w⟫_ℝ) {u v : W} (huv : LinearIndependent ℝ ![u, v]) :
    (B u u * B v v - B u v ^ 2) / (Matrix.gram ℝ ![u, v]).det = c ^ 2 := by
  have hdet := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).2 huv
  rw [Matrix.real_det_gram_fin_two] at hdet ⊢
  rw [hB, hB, hB, div_eq_iff hdet]
  ring

/-- A symmetric bilinear form on a plane with a nonzero vector in its kernel has
`B(u, u) B(v, v) = B(u, v)²` for all `u`, `v`. -/
theorem mul_self_eq_sq_of_finrank_eq_two {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hW : finrank ℝ W = 2) (hBs : ∀ u w, B u w = B w u) {z : W} (hz : z ≠ 0)
    (hBz : ∀ w, B z w = 0) (u v : W) :
    B u u * B v v = B u v ^ 2 := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by rw [hW]; norm_num)
  -- Extend `z` to a basis `![e, z]` of the plane.
  have hlt : ℝ ∙ z < ⊤ := by
    refine Submodule.lt_top_of_finrank_lt_finrank ?_
    rw [hW, finrank_span_singleton hz]
    norm_num
  obtain ⟨e, -, he⟩ := IsConcreteLE.exists_of_lt hlt
  have hli : LinearIndependent ℝ ![e, z] := by
    refine linearIndependent_fin2.2 ⟨hz, fun a hae ↦ he ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hae
    exact hae ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hW])
  have hrepr (x : W) : x = b.repr x 0 • e + b.repr x 1 • z := by
    conv_lhs => rw [← b.sum_repr x]
    simp [Fin.sum_univ_two, b]
  have hBz' (w : W) : B w z = 0 := by rw [hBs, hBz]
  rw [hrepr u, hrepr v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hBz,
    hBz']
  ring

end Algebra

/-! ### The unit sphere -/

section Sphere

attribute [local instance] isManifold_boundary

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = n + 1)]
  [RiemannianBundle (fun y : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) ↦
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  {covM : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)}
  [ContMDiffCovariantDerivative covM ∞]
  {q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)}
  {V : Set ((𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))}

/-- **The unit sphere has sectional curvature `1`.** For the boundary of the closed unit ball of
`E`, `dim E = n + 1`, with a metric that is the induced metric on an open set `V ∋ q` and a
smooth Levi-Civita connection, the sectional curvature at `q` of any two linearly independent
tangent vectors is `1`: the Gauss equation gives `0 + 1 · 1 - 0`. -/
theorem sectionalCurvature_boundary_closedBall (h : covM.IsLeviCivitaConnection)
    (hV : IsOpen V) (hqV : q ∈ V)
    (hh : ∀ y ∈ V, ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y,
      ⟪u, w⟫_ℝ = boundaryInducedForm y u w)
    {u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q}
    (huv : LinearIndependent ℝ ![u, v]) :
    covM.sectionalCurvature h.isMetricCompatible q u v = 1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ (Fact.out : finrank ℝ E = n + 1)
  have hρ : IsBoundaryDefiningFunctionOn n
      ((fun y : E ↦ 1 - ‖y‖ ^ 2) ∘ (Subtype.val : closedBall (0 : E) 1 → E)) univ := by
    have he : closedBallDefiningFunction (E := E) =
        (fun y : E ↦ 1 - ‖y‖ ^ 2) ∘ (Subtype.val : closedBall (0 : E) 1 → E) :=
      funext fun x ↦ closedBallDefiningFunction_apply x
    exact he ▸ isBoundaryDefiningFunctionOn_closedBall
  rw [hρ.sectionalCurvature_eq_of_flat h
      (isLocalRiemannianIsometry_subtypeVal_closedBall (n := n + 1))
      (mem_univ _) (contDiff_const.sub (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt hV hqV hh u v]
  refine (mul_self_sub_sq_div_det_gram_of_eq_smul_inner (c := 1) (fun u w ↦ ?_) huv).trans
    (one_pow 2)
  rw [boundarySecondFundamentalForm_closedBall_eq_boundaryInducedForm, one_mul,
    hh q hqV]

end Sphere

/-! ### The solid cylinder -/

section SolidCylinder

/-- **The second fundamental form of the cylinder is degenerate:** at a boundary point of the
solid cylinder `{x₀² + x₁² ≤ 1} ⊆ ℝ³`, `II(u, u) II(v, v) = II(u, v)²`, since the axis direction
lies in the kernel of `II`. -/
theorem boundarySecondFundamentalForm_solidCylinder_mul_self
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_solidCylinder
    boundarySecondFundamentalForm q u u * boundarySecondFundamentalForm q v v =
      boundarySecondFundamentalForm q u v ^ 2 := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_solidCylinder
  -- The axis `e₂`, read in `ℝ³`, is the image of a tangent vector `uz` of the boundary.
  obtain ⟨uz, huz⟩ := (exists_mfderiv_boundary_starProjectionSublevel_eq_iff cylinderPlane one_pos
    finrank_euclideanSpace_fin q (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).2 (by
      rw [cylinderPlane_starProjection_apply]
      simp)
  have hax : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ cylinderPlaneᗮ := by
    rw [← Submodule.starProjection_apply_eq_zero_iff, cylinderPlane_starProjection_apply]
    simp
  have hSz : boundaryWeingarten q uz = 0 :=
    boundaryWeingarten_starProjectionSublevel_eq_zero_of_mem_orthogonal cylinderPlane one_pos
      finrank_euclideanSpace_fin q uz (huz ▸ hax)
  have hz : uz ≠ 0 := by
    rintro rfl
    simp only [map_zero] at huz
    exact (by simp : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0) huz.symm
  refine mul_self_eq_sq_of_finrank_eq_two (boundarySecondFundamentalForm q)
    finrank_euclideanSpace_fin
    (fun u w ↦ (boundarySecondFundamentalForm_isSymm q).eq u w) hz (fun w ↦ ?_) u v
  rw [← boundaryInducedForm_boundaryWeingarten, hSz, map_zero, LinearMap.zero_apply]

/-- **The cylinder is flat.** For the boundary of the solid cylinder `{x₀² + x₁² ≤ 1} ⊆ ℝ³`
with a metric `g` that is the induced metric on an open set `V ∋ q` and a smooth Levi-Civita
connection, the sectional curvature at `q` is `0`: the Gauss equation gives `0 + 1 · 0 - 0`
(on linearly dependent `u`, `v` the defining quotient is `0 / 0 = 0`). The boundary carries no
metric instance, so `g`, its smoothness and the smoothness of the connection are explicit
arguments. -/
theorem sectionalCurvature_boundary_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder)
    (g : letI := solidCylinderChartedSpace;
      RiemannianBundle (fun y : (𝓡∂ (2 + 1)).boundary solidCylinder ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
    (hg : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
      letI := g;
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 (EuclideanSpace ℝ (Fin 2))
        (fun y : (𝓡∂ (2 + 1)).boundary solidCylinder ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
    (covM : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
      CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (fun y : (𝓡∂ (2 + 1)).boundary solidCylinder ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
    (hcov : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
      ContMDiffCovariantDerivative covM ∞)
    (h : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
      letI := g;
      covM.IsLeviCivitaConnection)
    {V : letI := solidCylinderChartedSpace; Set ((𝓡∂ (2 + 1)).boundary solidCylinder)}
    (hV : letI := solidCylinderChartedSpace; IsOpen V) (hqV : q ∈ V)
    (hh : letI := solidCylinderChartedSpace;
      haveI := isManifold_solidCylinder;
      letI := solidCylinderRiemannianBundle;
      haveI := isContMDiffRiemannianBundle_solidCylinder;
      letI := g;
      ∀ y ∈ V, ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y,
        ⟪u, w⟫_ℝ = boundaryInducedForm y u w)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    letI := solidCylinderChartedSpace;
    haveI := isManifold_solidCylinder;
    haveI := isManifold_boundary (n := 2) (k := ∞) solidCylinder;
    letI := g;
    haveI := hg;
    haveI := hcov;
    covM.sectionalCurvature h.isMetricCompatible q u v = 0 := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  have := isManifold_boundary (n := 2) (k := ∞) solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_solidCylinder
  let := g
  have := hg
  have := hcov
  have hf := cylinderPlane.contMDiff_norm_sq_starProjection
  have hreg := cylinderPlane.isRegularValue_norm_sq_starProjection (one_ne_zero (α := ℝ))
  rw [IsBoundaryDefiningFunctionOn.sectionalCurvature_eq_of_flat
      (ρ := fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 - ‖cylinderPlane.starProjection y‖ ^ 2)
      (j := (Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3))) h
      (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg finrank_euclideanSpace_fin)
      (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg
        finrank_euclideanSpace_fin)
      (mem_univ _) (contMDiffAt_const.sub ((hf.of_le (by simp)) _)) hV hqV hh u v,
    boundarySecondFundamentalForm_solidCylinder_mul_self q u v, sub_self, zero_div]

end SolidCylinder

end TauCeti
