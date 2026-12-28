/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.Calculus.TangentCone.HalfSpace
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ExteriorSquare
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Algebra.Order.BigOperators.Sum.PairwiseAdd
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Dimension
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sectional
import TauCeti.Analysis.InnerProductSpace.BilinearForm.Spectrum
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Compact
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector
import TauCeti.Analysis.InnerProductSpace.Trace.Positive
import TauCeti.Analysis.Normed.Module.HalfSpace

/-!
# Basic cones of algebraic curvature tensors

On a finite-dimensional real inner product space `V`, the basic curvature-positivity conditions,
which appear as curvature hypotheses in the convergence theorems of Hamilton and Böhm–Wilking for
the Ricci flow, cut out closed convex cones in the space `algebraicCurvatureSubmodule V` of
algebraic curvature tensors. Writing `R` for the bivector operator `curvatureEndomorphism r` of
`r`, this file defines, as `ProperCone ℝ` objects:

* `nonnegCurvatureOperatorCone V`: `⟪R ω, ω⟫ ≥ 0` for every bivector `ω`;
* `twoNonnegCurvatureOperatorCone V`: `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ ≥ 0` for every orthonormal pair of
  bivectors, that is, the two smallest eigenvalues of `R` have nonnegative sum;
* `nonnegSectionalCurvatureCone V`: `r(u, v, u, v) ≥ 0` for all `u, v` (this one needs no inner
  product, and is defined over any real normed space `V`);
* `nonnegRicciCone V`: `Ric(u, u) ≥ 0` for all `u`, the case `Φ = ricci` of
  `nonnegDiagonalCone Φ`, the tensors `r` with `Φ r u u ≥ 0` for all `u`;
* `nonnegScalarCone V`: `Scal ≥ 0`.

Each is the intersection of the closed half-spaces of a family of continuous linear functionals of
the tensor. They are nested,

`nonnegCurvatureOperatorCone ≤ twoNonnegCurvatureOperatorCone ≤ nonnegRicciCone ≤ nonnegScalarCone`

and `nonnegCurvatureOperatorCone ≤ nonnegSectionalCurvatureCone ≤ nonnegRicciCone`, where the
inclusion of the 2-nonnegative cone in the Ricci cone needs `dim V ≠ 2`: in dimension two `⋀²V`
is a line, so every tensor is 2-nonnegative, while `-constantCurvature V` has negative Ricci
curvature. The constant-curvature tensor of the unit sphere has nonnegative curvature operator,
so by these inclusions it lies in all five cones, and the curvature-operator and sectional cones
are salient; outside dimension two so is the 2-nonnegative cone. A nonzero tensor with
nonnegative sectional curvature has positive scalar curvature, since it is determined by its
sectional values, each of which lies between `0` and the scalar curvature.

In finite dimensions each cone is cut out by a compact continuous family of linear inequalities,
so its interior is described by the corresponding strict inequalities: positive definite curvature
operator, 2-positive curvature operator, positive sectional curvature on linearly independent
pairs, positive definite Ricci contraction (outside dimension one) and positive scalar contraction
(in dimension at least two). The positive multiples of the round tensor lie in the interior of the
nonnegative-curvature-operator cone, hence in the interiors of all five cones, which therefore
have nonempty interior.

All five cones are invariant under the orthogonal group: for a linear isometric equivalence
`e : W ≃ₗᵢ[ℝ] V`, the preimage of each cone on `W` under the pullback
`algebraicCurvaturePullback e` is the corresponding cone on `V`. In particular, whether the
curvature tensor of a tangent space, transported to a model space by an orthonormal frame, lies in
one of these cones does not depend on the frame. Nonnegativity of the curvature operator and of
sectional curvature is preserved by pullback along every continuous linear map, so these two cones
are invariant under every continuous linear equivalence; 2-nonnegativity is preserved by pullback
along every linear isometric embedding.

## Main definitions

* `TauCeti.FourTensor.nonnegCurvatureOperatorCone`,
  `TauCeti.FourTensor.twoNonnegCurvatureOperatorCone`,
  `TauCeti.FourTensor.nonnegSectionalCurvatureCone`, `TauCeti.FourTensor.nonnegRicciCone`, and
  `TauCeti.FourTensor.nonnegScalarCone`.

## Main results

* `TauCeti.FourTensor.mem_nonnegCurvatureOperatorCone_iff_isPositive`: a tensor has nonnegative
  curvature operator exactly when its bivector operator is a positive endomorphism.
* `TauCeti.FourTensor.nonnegCurvatureOperatorCone_le_twoNonnegCurvatureOperatorCone`,
  `TauCeti.FourTensor.nonnegCurvatureOperatorCone_le_nonnegSectionalCurvatureCone`,
  `TauCeti.FourTensor.nonnegSectionalCurvatureCone_le_nonnegRicciCone`,
  `TauCeti.FourTensor.twoNonnegCurvatureOperatorCone_le_nonnegRicciCone`, and
  `TauCeti.FourTensor.nonnegRicciCone_le_nonnegScalarCone`: the inclusions.
* `TauCeti.FourTensor.apply_le_scalar_of_mem_nonnegSectionalCurvatureCone` and
  `TauCeti.FourTensor.scalar_pos_of_mem_nonnegSectionalCurvatureCone`: with nonnegative sectional
  curvature, every sectional value on an orthonormal pair is at most the scalar curvature, and
  nonzero tensors have positive scalar curvature.
* `TauCeti.FourTensor.comap_algebraicCurvaturePullback_nonnegCurvatureOperatorCone` and its
  analogues for the other four cones: orthogonal invariance.
* `TauCeti.FourTensor.salient_nonnegCurvatureOperatorCone`,
  `TauCeti.FourTensor.salient_nonnegSectionalCurvatureCone` and
  `TauCeti.FourTensor.salient_twoNonnegCurvatureOperatorCone`: these cones are salient, the last
  outside dimension two.
* `TauCeti.FourTensor.mem_interior_nonnegCurvatureOperatorCone`,
  `TauCeti.FourTensor.mem_interior_twoNonnegCurvatureOperatorCone`,
  `TauCeti.FourTensor.mem_interior_nonnegSectionalCurvatureCone`,
  `TauCeti.FourTensor.mem_interior_nonnegRicciCone` and
  `TauCeti.FourTensor.mem_interior_nonnegScalarCone`: the interiors are the strict conditions.
* `TauCeti.FourTensor.smul_roundTensor_mem_interior_nonnegCurvatureOperatorCone` and its
  analogues for the other four cones: the round ray lies in each interior.
* `TauCeti.FourTensor.nonempty_interior_nonnegCurvatureOperatorCone` and its analogues for the
  other four cones: each cone has nonempty interior.
* `TauCeti.FourTensor.kulkarniNomizu_innerₗ_mem_nonnegCurvatureOperatorCone`: the Kulkarni–Nomizu
  product of a positive semidefinite symmetric form with the inner product has nonnegative
  curvature operator.
* `TauCeti.FourTensor.planeCurvature_mem_nonnegCurvatureOperatorCone` and
  `TauCeti.FourTensor.planeCurvature_add_planeCurvature_mem_frontier_nonnegCurvatureOperatorCone`:
  the curvature tensor of `S² × ℝⁿ⁻²` has nonnegative curvature operator, and that of `S² × S²`
  lies on the boundary of the cone.
* `TauCeti.FourTensor.comap_algebraicCurvaturePullback_eq_of_comp_eq_id`: a cone is invariant under
  pullback along an invertible map once pullback along the map and along its inverse preserve it.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 2.
* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*,
  Ann. of Math. 167 (2008), 1079–1097, Section 2.
* P. Topping, *Lectures on the Ricci flow*, LMS Lecture Note Series 325, Cambridge University
  Press (2006), Chapter 9.
-/

public section

open scoped RealInnerProductSpace

noncomputable section

namespace TauCeti.FourTensor

section NormedSpace

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-! ### Invariance under invertible pullbacks -/

/-- A cone `C` on `V` is the preimage of a cone `D` on `W` under pullback along `f : W →L[ℝ] V` as
soon as `f` has a right inverse `g`, pullback along `f` maps `C` into `D`, and pullback along `g`
maps `D` into `C`. -/
theorem comap_algebraicCurvaturePullback_eq_of_comp_eq_id {f : W →L[ℝ] V} {g : V →L[ℝ] W}
    (hfg : f.comp g = .id ℝ V) {C : ProperCone ℝ (algebraicCurvatureSubmodule V)}
    {D : ProperCone ℝ (algebraicCurvatureSubmodule W)}
    (hf : ∀ r ∈ C, algebraicCurvaturePullback f r ∈ D)
    (hg : ∀ r ∈ D, algebraicCurvaturePullback g r ∈ C) :
    D.comap (algebraicCurvaturePullback f) = C := by
  ext r
  refine ⟨fun h ↦ ?_, hf r⟩
  rw [← algebraicCurvaturePullback_algebraicCurvaturePullback_of_comp_eq_id hfg r]
  exact hg _ h

/-! ### The sectional curvature cone -/

variable (V) in
/-- The cone of algebraic curvature tensors with nonnegative sectional curvature:
`r(u, v, u, v) ≥ 0` for all `u, v`. -/
def nonnegSectionalCurvatureCone : ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  ⨅ (u : V) (v : V), (ProperCone.nonneg ℝ ℝ).comap
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ V) ℝ ![u, v, u, v]).comp
      (algebraicCurvatureSubmodule V).subtypeL)

@[simp]
theorem mem_nonnegSectionalCurvatureCone {r : algebraicCurvatureSubmodule V} :
    r ∈ nonnegSectionalCurvatureCone V ↔ ∀ u v, 0 ≤ r.val ![u, v, u, v] := by
  simp [nonnegSectionalCurvatureCone]

/-- The nonnegative-sectional-curvature cone is salient: it contains no line through the origin,
since an algebraic curvature tensor is determined by its sectional values. -/
theorem eq_zero_of_mem_nonnegSectionalCurvatureCone_of_neg_mem
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ nonnegSectionalCurvatureCone V)
    (hr' : -r ∈ nonnegSectionalCurvatureCone V) : r = 0 := by
  have h₁ := mem_nonnegSectionalCurvatureCone.mp hr
  have h₂ := mem_nonnegSectionalCurvatureCone.mp hr'
  refine Subtype.ext ((mem_algebraicCurvatureSubmodule.mp r.property).eq_of_apply_self_eq
    (mem_algebraicCurvatureSubmodule.mp (algebraicCurvatureSubmodule V).zero_mem) fun u v ↦ ?_)
  have := h₂ u v
  simp only [NegMemClass.coe_neg, neg_apply] at this
  simp only [Submodule.coe_zero, zero_apply]
  exact le_antisymm (by linarith) (h₁ u v)

/-- The nonnegative-sectional-curvature cone is salient. -/
theorem salient_nonnegSectionalCurvatureCone :
    ConvexCone.Salient (R := ℝ) (G := algebraicCurvatureSubmodule V)
      (nonnegSectionalCurvatureCone V : ConvexCone ℝ _) :=
  fun _ hr hr₀ hr' ↦ hr₀ (eq_zero_of_mem_nonnegSectionalCurvatureCone_of_neg_mem hr hr')

/-- Pullback along any continuous linear map preserves nonnegativity of sectional curvature. -/
theorem algebraicCurvaturePullback_mem_nonnegSectionalCurvatureCone (f : W →L[ℝ] V)
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ nonnegSectionalCurvatureCone V) :
    algebraicCurvaturePullback f r ∈ nonnegSectionalCurvatureCone W :=
  mem_nonnegSectionalCurvatureCone.mpr fun u v ↦ by
    rw [coe_algebraicCurvaturePullback, compContinuousLinearMap_apply_vec]
    exact mem_nonnegSectionalCurvatureCone.mp hr _ _

/-- Nonnegativity of sectional curvature is invariant under every continuous linear equivalence,
in particular under the orthogonal group. -/
theorem comap_algebraicCurvaturePullback_nonnegSectionalCurvatureCone (e : W ≃L[ℝ] V) :
    (nonnegSectionalCurvatureCone W).comap (algebraicCurvaturePullback (e : W →L[ℝ] V)) =
      nonnegSectionalCurvatureCone V :=
  comap_algebraicCurvaturePullback_eq_of_comp_eq_id (g := (e.symm : V →L[ℝ] W)) (by ext; simp)
    (fun _ ↦ algebraicCurvaturePullback_mem_nonnegSectionalCurvatureCone _)
    (fun _ ↦ algebraicCurvaturePullback_mem_nonnegSectionalCurvatureCone _)

end NormedSpace

section InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-! ### The defining functionals -/

/-- The value `⟪R ω, ω⟫` of the bivector operator of `r` on `ω`, as a continuous linear functional
of the algebraic curvature tensor `r`. -/
private def curvatureOperatorEvalL (ω : ⋀[ℝ]^2 V) : algebraicCurvatureSubmodule V →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap
    (innerₗ (⋀[ℝ]^2 V) ω ∘ₗ LinearMap.applyₗ ω ∘ₗ curvatureEndomorphism)).comp
      (algebraicCurvatureSubmodule V).subtypeL

private theorem curvatureOperatorEvalL_apply (ω : ⋀[ℝ]^2 V) (r : algebraicCurvatureSubmodule V) :
    curvatureOperatorEvalL ω r = ⟪curvatureEndomorphism r.val ω, ω⟫ := by
  simp [curvatureOperatorEvalL, real_inner_comm]

private theorem curvatureOperatorEvalL_smul (c : ℝ) (ω : ⋀[ℝ]^2 V) :
    curvatureOperatorEvalL (c • ω) = c ^ 2 • curvatureOperatorEvalL ω := by
  ext r
  simp only [curvatureOperatorEvalL_apply, map_smul, inner_smul_left, inner_smul_right,
    conj_trivial, smul_apply, smul_eq_mul]
  ring

/-! ### The cones -/

variable (V) in
/-- The cone of algebraic curvature tensors with nonnegative curvature operator:
`⟪R ω, ω⟫ ≥ 0` for every bivector `ω`, where `R = curvatureEndomorphism r`. -/
def nonnegCurvatureOperatorCone : ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  ⨅ ω : ⋀[ℝ]^2 V, (ProperCone.nonneg ℝ ℝ).comap (curvatureOperatorEvalL ω)

@[simp]
theorem mem_nonnegCurvatureOperatorCone {r : algebraicCurvatureSubmodule V} :
    r ∈ nonnegCurvatureOperatorCone V ↔ ∀ ω, 0 ≤ ⟪curvatureEndomorphism r.val ω, ω⟫ := by
  simp [nonnegCurvatureOperatorCone, curvatureOperatorEvalL_apply]

/-- An algebraic curvature tensor has nonnegative curvature operator exactly when its bivector
operator is a positive endomorphism of `⋀² V`. -/
theorem mem_nonnegCurvatureOperatorCone_iff_isPositive {r : algebraicCurvatureSubmodule V} :
    r ∈ nonnegCurvatureOperatorCone V ↔ (curvatureEndomorphism r.val).IsPositive := by
  rw [mem_nonnegCurvatureOperatorCone, LinearMap.isPositive_iff]
  exact ⟨fun h ↦ ⟨(mem_algebraicCurvatureSubmodule.mp r.property).isBivectorSymmetric
    |>.isSymmetric_curvatureEndomorphism, h⟩, And.right⟩

variable (V) in
/-- The cone of algebraic curvature tensors with 2-nonnegative curvature operator:
`⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ ≥ 0` for every orthonormal pair of bivectors `ω₁, ω₂`, where
`R = curvatureEndomorphism r`; equivalently, the two smallest eigenvalues of `R` have nonnegative
sum. When `⋀[ℝ]^2 V` has dimension at most one there is no orthonormal pair and the condition is
vacuous. -/
def twoNonnegCurvatureOperatorCone : ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  ⨅ (ω : ⋀[ℝ]^2 V × ⋀[ℝ]^2 V) (_ : Orthonormal ℝ ![ω.fst, ω.snd]),
    (ProperCone.nonneg ℝ ℝ).comap (curvatureOperatorEvalL ω.fst + curvatureOperatorEvalL ω.snd)

@[simp]
theorem mem_twoNonnegCurvatureOperatorCone {r : algebraicCurvatureSubmodule V} :
    r ∈ twoNonnegCurvatureOperatorCone V ↔ ∀ ω₁ ω₂, Orthonormal ℝ ![ω₁, ω₂] →
      0 ≤ ⟪curvatureEndomorphism r.val ω₁, ω₁⟫ + ⟪curvatureEndomorphism r.val ω₂, ω₂⟫ := by
  simp [twoNonnegCurvatureOperatorCone, curvatureOperatorEvalL_apply]

/-- The functional `r ↦ ⟪R ω₀, ω₀⟫ + ⟪R ω₁, ω₁⟫` of the algebraic curvature tensor `r`, for a pair
of bivectors `ω`. -/
private def twoPlaneEvalL (ω : Fin 2 → ⋀[ℝ]^2 V) : algebraicCurvatureSubmodule V →L[ℝ] ℝ :=
  curvatureOperatorEvalL (ω 0) + curvatureOperatorEvalL (ω 1)

private theorem twoPlaneEvalL_apply (ω : Fin 2 → ⋀[ℝ]^2 V) (r : algebraicCurvatureSubmodule V) :
    twoPlaneEvalL ω r = ⟪curvatureEndomorphism r.val (ω 0), ω 0⟫ +
      ⟪curvatureEndomorphism r.val (ω 1), ω 1⟫ := by
  simp [twoPlaneEvalL, curvatureOperatorEvalL_apply]

/-- The 2-nonnegative cone is cut out by the functionals `twoPlaneEvalL ω` over the compact set of
orthonormal pairs `ω`. -/
private theorem coe_twoNonnegCurvatureOperatorCone :
    (twoNonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) =
      {q | ∀ ω ∈ {ω : Fin 2 → ⋀[ℝ]^2 V | Orthonormal ℝ ω}, 0 ≤ twoPlaneEvalL ω q} := by
  ext q
  simp only [SetLike.mem_coe, mem_twoNonnegCurvatureOperatorCone, Set.mem_ofPred_eq,
    twoPlaneEvalL_apply]
  exact ⟨fun h ω hω ↦ h _ _ (hω.pair zero_ne_one), fun h ω₁ ω₂ hω ↦ by simpa using h _ hω⟩

private theorem continuous_twoPlaneEvalL_apply (q : algebraicCurvatureSubmodule V) :
    Continuous fun ω : Fin 2 → ⋀[ℝ]^2 V ↦ twoPlaneEvalL ω q := by
  have hR : Continuous fun ω : ⋀[ℝ]^2 V ↦ ⟪curvatureEndomorphism q.val ω, ω⟫ :=
    (LinearMap.continuous_of_finiteDimensional _).inner continuous_id
  simp only [twoPlaneEvalL_apply]
  exact (hR.comp (continuous_apply 0)).add (hR.comp (continuous_apply 1))

/-- On an orthonormal pair, the round tensor, whose curvature operator is the identity, has
`⟪ω₀, ω₀⟫ + ⟪ω₁, ω₁⟫ = 2 > 0`. -/
private theorem twoPlaneEvalL_roundTensor_pos {ω : Fin 2 → ⋀[ℝ]^2 V} (hω : Orthonormal ℝ ω) :
    0 < twoPlaneEvalL ω (roundTensor V) := by
  simp only [twoPlaneEvalL_apply, coe_roundTensor, curvatureEndomorphism_constantCurvature,
    LinearMap.id_apply, real_inner_self_eq_norm_sq, hω.1]
  norm_num

/-- The diagonal evaluation `r ↦ Φ r u u` on algebraic curvature tensors, as a continuous linear
functional. -/
private def diagonalEvalL (Φ : FourTensor V →ₗ[ℝ] LinearMap.BilinForm ℝ V) (u : V) :
    algebraicCurvatureSubmodule V →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (LinearMap.applyₗ u ∘ₗ LinearMap.applyₗ u ∘ₗ Φ)).comp
    (algebraicCurvatureSubmodule V).subtypeL

private theorem diagonalEvalL_apply (Φ : FourTensor V →ₗ[ℝ] LinearMap.BilinForm ℝ V) (u : V)
    (r : algebraicCurvatureSubmodule V) : diagonalEvalL Φ u r = Φ r.val u u := by
  simp [diagonalEvalL]

/-- The cone of algebraic curvature tensors whose image under a linear map `Φ` to bilinear forms
is nonnegative on the diagonal: `Φ r u u ≥ 0` for all `u`. It is the intersection of the closed
half-spaces `{r | 0 ≤ Φ r u u}`. The nonnegative-Ricci cone is the case `Φ = ricci`. -/
def nonnegDiagonalCone (Φ : FourTensor V →ₗ[ℝ] LinearMap.BilinForm ℝ V) :
    ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  ⨅ u : V, (ProperCone.nonneg ℝ ℝ).comap (diagonalEvalL Φ u)

/-- Membership in `nonnegDiagonalCone Φ` is nonnegativity of the image form on every diagonal
pair: `0 ≤ Φ r u u` for all `u`. -/
@[simp]
theorem mem_nonnegDiagonalCone {Φ : FourTensor V →ₗ[ℝ] LinearMap.BilinForm ℝ V}
    {r : algebraicCurvatureSubmodule V} :
    r ∈ nonnegDiagonalCone Φ ↔ ∀ u, 0 ≤ Φ r.val u u := by
  simp [nonnegDiagonalCone, diagonalEvalL_apply]

/-- A cone lies in `nonnegDiagonalCone Φ` exactly when the image form of each of its members is
nonnegative on the diagonal. -/
theorem le_nonnegDiagonalCone_iff {Φ : FourTensor V →ₗ[ℝ] LinearMap.BilinForm ℝ V}
    {C : ProperCone ℝ (algebraicCurvatureSubmodule V)} :
    C ≤ nonnegDiagonalCone Φ ↔ ∀ r ∈ C, ∀ u, 0 ≤ Φ r.val u u :=
  ⟨fun h _ hr ↦ mem_nonnegDiagonalCone.mp (h hr), fun h _ hr ↦ mem_nonnegDiagonalCone.mpr (h _ hr)⟩

variable (V) in
/-- The cone of algebraic curvature tensors with nonnegative Ricci contraction:
`Ric(u, u) ≥ 0` for all `u`. -/
def nonnegRicciCone : ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  nonnegDiagonalCone ricci

@[simp]
theorem mem_nonnegRicciCone {r : algebraicCurvatureSubmodule V} :
    r ∈ nonnegRicciCone V ↔ ∀ u, 0 ≤ ricci r.val u u := by
  simp [nonnegRicciCone]

variable (V) in
/-- The cone of algebraic curvature tensors with nonnegative scalar contraction. -/
def nonnegScalarCone : ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  (ProperCone.nonneg ℝ ℝ).comap
    ((LinearMap.toContinuousLinearMap scalar).comp (algebraicCurvatureSubmodule V).subtypeL)

@[simp]
theorem mem_nonnegScalarCone {r : algebraicCurvatureSubmodule V} :
    r ∈ nonnegScalarCone V ↔ 0 ≤ scalar r.val := by
  simp [nonnegScalarCone]

/-! ### Inclusions -/

/-- A nonnegative curvature operator is 2-nonnegative. -/
theorem nonnegCurvatureOperatorCone_le_twoNonnegCurvatureOperatorCone :
    nonnegCurvatureOperatorCone V ≤ twoNonnegCurvatureOperatorCone V := fun _ hr ↦
  mem_twoNonnegCurvatureOperatorCone.mpr fun ω₁ ω₂ _ ↦
    add_nonneg (mem_nonnegCurvatureOperatorCone.mp hr ω₁) (mem_nonnegCurvatureOperatorCone.mp hr ω₂)

/-- A nonnegative curvature operator has nonnegative sectional curvature: `r(u, v, u, v)` is the
value of the operator on the bivector `u ∧ v`. -/
theorem nonnegCurvatureOperatorCone_le_nonnegSectionalCurvatureCone :
    nonnegCurvatureOperatorCone V ≤ nonnegSectionalCurvatureCone V := fun r hr ↦
  mem_nonnegSectionalCurvatureCone.mpr fun u v ↦
    ((mem_algebraicCurvatureSubmodule.mp r.property).inner_curvatureEndomorphism_ιMulti u v u v) ▸
      mem_nonnegCurvatureOperatorCone.mp hr _

/-- Nonnegative sectional curvature implies nonnegative Ricci curvature:
`Ric(u, u) = ∑ᵢ r(eᵢ, u, eᵢ, u)`. -/
theorem nonnegSectionalCurvatureCone_le_nonnegRicciCone :
    nonnegSectionalCurvatureCone V ≤ nonnegRicciCone V := fun r hr ↦
  mem_nonnegRicciCone.mpr fun u ↦ by
    rw [ricci_apply_orthonormalBasis (stdOrthonormalBasis ℝ V)]
    exact Finset.sum_nonneg fun _ _ ↦ mem_nonnegSectionalCurvatureCone.mp hr _ _

/-- Nonnegative Ricci curvature implies nonnegative scalar curvature: the scalar contraction is
the metric trace of the Ricci contraction. -/
theorem nonnegRicciCone_le_nonnegScalarCone : nonnegRicciCone V ≤ nonnegScalarCone V :=
  fun r hr ↦ mem_nonnegScalarCone.mpr <| by
    rw [scalar_apply]
    exact LinearMap.BilinMap.metricTrace_nonneg (mem_nonnegRicciCone.mp hr)

/-- For an algebraic curvature tensor with nonnegative sectional curvature, the sectional value
`r(u, v, u, v)` on an orthonormal pair `(u, v)` is at most the scalar curvature. -/
theorem apply_le_scalar_of_mem_nonnegSectionalCurvatureCone
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ nonnegSectionalCurvatureCone V) {u v : V}
    (huv : Orthonormal ℝ ![u, v]) : r.val ![u, v, u, v] ≤ scalar r.val := by
  have h2 : 2 ≤ Module.finrank ℝ V := by
    simpa using huv.linearIndependent.fintype_card_le_finrank
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_fin_apply_castLE_eq rfl h2 huv
  have hnn := mem_nonnegSectionalCurvatureCone.mp hr
  set i := Fin.castLE h2 0
  set j := Fin.castLE h2 1
  have hu : b i = u := hb 0
  have hv : b j = v := hb 1
  rw [scalar_apply_orthonormalBasis b, ← hu, ← hv]
  calc r.val ![b i, b j, b i, b j] ≤ ∑ k, r.val ![b k, b j, b k, b j] :=
        Finset.single_le_sum (fun k _ ↦ hnn _ _) (Finset.mem_univ i)
    _ ≤ ∑ l, ∑ k, r.val ![b k, b l, b k, b l] :=
        Finset.single_le_sum (f := fun l ↦ ∑ k, r.val ![b k, b l, b k, b l])
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _) (Finset.mem_univ j)

/-- A nonzero algebraic curvature tensor with nonnegative sectional curvature has positive scalar
curvature. -/
theorem scalar_pos_of_mem_nonnegSectionalCurvatureCone {r : algebraicCurvatureSubmodule V}
    (hr : r ∈ nonnegSectionalCurvatureCone V) (hr₀ : r ≠ 0) : 0 < scalar r.val := by
  refine (mem_nonnegScalarCone.mp (nonnegRicciCone_le_nonnegScalarCone
    (nonnegSectionalCurvatureCone_le_nonnegRicciCone hr))).lt_of_ne fun h ↦ hr₀ ?_
  have hR := mem_algebraicCurvatureSubmodule.mp r.property
  refine Subtype.ext (hR.eq_of_apply_self_eq_of_linearIndependent
    (mem_algebraicCurvatureSubmodule.mp (algebraicCurvatureSubmodule V).zero_mem)
    fun u v huv ↦ ?_)
  obtain ⟨e₀, e₁, he, -, -, heq⟩ := hR.exists_orthonormal_apply_self_eq_det_gram_mul huv
  have h₀ : r.val ![e₀, e₁, e₀, e₁] = 0 :=
    le_antisymm (h ▸ apply_le_scalar_of_mem_nonnegSectionalCurvatureCone hr he)
      (mem_nonnegSectionalCurvatureCone.mp hr e₀ e₁)
  simp [heq, h₀]

/-- On a unit vector `e`, 2-nonnegativity of the curvature operator gives `Ric(e, e) ≥ 0` unless
`dim V = 2`: in an orthonormal basis `(e, b₂, …, bₙ)`, `Ric(e, e) = ∑ⱼ ⟪R (e ∧ bⱼ), e ∧ bⱼ⟫` is
a sum of `n - 1 ≠ 1` terms, any two of which have nonnegative sum. -/
private theorem ricci_apply_self_nonneg_of_mem_twoNonneg (hn : Module.finrank ℝ V ≠ 2)
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ twoNonnegCurvatureOperatorCone V) {e : V}
    (he : ‖e‖ = 1) : 0 ≤ ricci r.val e e := by
  have hR := mem_algebraicCurvatureSubmodule.mp r.property
  have hpos : 0 < Module.finrank ℝ V :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e, norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)⟩
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨b, hb₀⟩ := exists_orthonormalBasis_fin_apply_zero_eq hn' he
  -- The term at `b 0 = e`, `r(e, e, e, e)`, vanishes by antisymmetry.
  have hself : r.val ![e, e, e, e] = 0 := by linarith [hR.antisymm_first e e e e]
  -- Each remaining term is the value of the operator on `e ∧ bⱼ`.
  have hterm (j : Fin (n + 1)) :
      r.val ![b j, e, b j, e] =
        ⟪curvatureEndomorphism r.val (exteriorPower.ιMulti ℝ 2 ![e, b j]),
          exteriorPower.ιMulti ℝ 2 ![e, b j]⟫ := by
    rw [hR.inner_curvatureEndomorphism_ιMulti, hR.antisymm_first, hR.antisymm_last, neg_neg]
  rw [ricci_apply_orthonormalBasis b, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hb₀,
    hself, zero_add]
  refine Finset.sum_nonneg_of_pairwise_add_nonneg ?_ fun i hi j hj hij ↦ ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [hterm, hterm]
    have hi₀ := Finset.ne_of_mem_erase hi
    have hj₀ := Finset.ne_of_mem_erase hj
    rw [← hb₀]
    refine mem_twoNonnegCurvatureOperatorCone.mp hr _ _
      (exteriorPower.orthonormal_ιMulti_two_of_orthonormal ?_)
    rw [orthonormal_iff_ite]
    intro a c
    fin_cases a <;> fin_cases c <;>
      simp [b.inner_eq_ite, hi₀.symm, hj₀.symm, hij, hi₀, hj₀, hij.symm]

/-- Outside dimension two, a 2-nonnegative curvature operator has nonnegative Ricci curvature.
In dimension two every tensor is 2-nonnegative, so the inclusion fails there. -/
theorem twoNonnegCurvatureOperatorCone_le_nonnegRicciCone (hn : Module.finrank ℝ V ≠ 2) :
    twoNonnegCurvatureOperatorCone V ≤ nonnegRicciCone V := fun r hr ↦
  mem_nonnegRicciCone.mpr fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    rw [ricci_apply_self_eq_norm_sq_mul _ u]
    exact mul_nonneg (sq_nonneg _) (ricci_apply_self_nonneg_of_mem_twoNonneg hn hr <| by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)])

/-! ### The round tensor and salience -/

/-- The constant-curvature tensor of the unit sphere, whose curvature operator is the identity,
has nonnegative curvature operator. -/
theorem roundTensor_mem_nonnegCurvatureOperatorCone :
    roundTensor V ∈ nonnegCurvatureOperatorCone V :=
  mem_nonnegCurvatureOperatorCone.mpr fun _ ↦ by simp

/-- The plane curvature tensor `planeCurvature u v`, the curvature tensor of `S² × ℝⁿ⁻²` for an
orthonormal pair `u, v`, has nonnegative curvature operator: the operator is
`ω ↦ ⟪u ∧ v, ω⟫ • (u ∧ v)`. -/
theorem planeCurvature_mem_nonnegCurvatureOperatorCone (u v : V) :
    (⟨planeCurvature u v, mem_algebraicCurvatureSubmodule.mpr
      (isAlgebraicCurvature_planeCurvature u v)⟩ :
      algebraicCurvatureSubmodule V) ∈ nonnegCurvatureOperatorCone V :=
  mem_nonnegCurvatureOperatorCone.mpr fun ω ↦ by
    rw [inner_curvatureEndomorphism_planeCurvature]
    exact sq_nonneg _

/-- The Kulkarni–Nomizu product `h ⊙ g` of a positive semidefinite symmetric bilinear form `h`
with the inner product `g` has nonnegative curvature operator: in an orthonormal eigenbasis `e` of
`h`, with eigenvalues `αᵢ ≥ 0`, it is `∑ᵢ ∑ⱼ αᵢ planeCurvature (e i) (e j)`. Its curvature operator
is `2 h♯ ∧ id`, so this is the positivity of `A ∧ id` for a positive semidefinite `A`. -/
theorem kulkarniNomizu_innerₗ_mem_nonnegCurvatureOperatorCone {h : LinearMap.BilinForm ℝ V}
    (hh : h.IsSymm) (hpos : ∀ u, 0 ≤ h u u) :
    (⟨kulkarniNomizu h (innerₗ V), mem_algebraicCurvatureSubmodule.mpr
      (isAlgebraicCurvature_kulkarniNomizu hh isSymm_innerₗ)⟩ :
      algebraicCurvatureSubmodule V) ∈ nonnegCurvatureOperatorCone V := by
  have hT := isSymmetric_bilinFormToEnd_iff.mpr hh
  set e := hT.eigenvectorBasis rfl
  set α := hT.eigenvalues rfl
  have hh_e (i) (x : V) : h (e i) x = α i * ⟪e i, x⟫ :=
    hT.bilinForm_apply_eigenvectorBasis rfl i x
  have hg_e (i) (x : V) : innerₗ V (e i) x = 1 * ⟪e i, x⟫ := by simp
  have hα (i) : 0 ≤ α i := by
    simpa [hh_e, real_inner_self_eq_norm_sq, e.orthonormal.1 i] using hpos (e i)
  have hsum : (⟨kulkarniNomizu h (innerₗ V), mem_algebraicCurvatureSubmodule.mpr
      (isAlgebraicCurvature_kulkarniNomizu hh isSymm_innerₗ)⟩ :
      algebraicCurvatureSubmodule V) = ∑ i, ∑ j, (α i * 1) •
        (⟨planeCurvature (e i) (e j), mem_algebraicCurvatureSubmodule.mpr
          (isAlgebraicCurvature_planeCurvature _ _)⟩ : algebraicCurvatureSubmodule V) := by
    ext1
    simp [kulkarniNomizu_eq_sum_planeCurvature e hh_e hg_e]
  rw [hsum]
  exact Submodule.sum_mem (nonnegCurvatureOperatorCone V).toPointedCone fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ (nonnegCurvatureOperatorCone V).toPointedCone.smul_mem
      (by simpa using hα i) (planeCurvature_mem_nonnegCurvatureOperatorCone _ _)

/-- The nonnegative-curvature-operator cone is salient: it contains no line through the origin. An
algebraic curvature tensor whose curvature operator has vanishing quadratic form is zero, since the
operator is symmetric. -/
theorem eq_zero_of_mem_nonnegCurvatureOperatorCone_of_neg_mem {r : algebraicCurvatureSubmodule V}
    (hr : r ∈ nonnegCurvatureOperatorCone V) (hr' : -r ∈ nonnegCurvatureOperatorCone V) :
    r = 0 := by
  have h₁ := mem_nonnegCurvatureOperatorCone.mp hr
  have h₂ := mem_nonnegCurvatureOperatorCone.mp hr'
  refine curvatureEndomorphismEquiv.injective (Subtype.ext ?_)
  have hsymm := (mem_algebraicCurvatureSubmodule.mp r.property).isSymmetric_curvatureEndomorphism
  rw [coe_curvatureEndomorphismEquiv, map_zero, Submodule.coe_zero, ← hsymm.inner_map_self_eq_zero]
  intro ω
  have := h₂ ω
  simp only [NegMemClass.coe_neg, map_neg, LinearMap.neg_apply, inner_neg_left] at this
  exact le_antisymm (by linarith) (h₁ ω)

/-- The nonnegative-curvature-operator cone is salient. -/
theorem salient_nonnegCurvatureOperatorCone :
    ConvexCone.Salient (R := ℝ) (G := algebraicCurvatureSubmodule V)
      (nonnegCurvatureOperatorCone V : ConvexCone ℝ _) :=
  fun _ hr hr₀ hr' ↦ hr₀ (eq_zero_of_mem_nonnegCurvatureOperatorCone_of_neg_mem hr hr')

/-- Outside dimension two, the 2-nonnegative cone contains no line through the origin: if `r` and
`-r` are both 2-nonnegative, then `r = 0`. The hypothesis is needed: in dimension two, where
`⋀[ℝ]^2 V` is a line, every tensor is 2-nonnegative and the cone is the whole space. -/
theorem eq_zero_of_mem_twoNonnegCurvatureOperatorCone_of_neg_mem (hn : Module.finrank ℝ V ≠ 2)
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ twoNonnegCurvatureOperatorCone V)
    (hr' : -r ∈ twoNonnegCurvatureOperatorCone V) : r = 0 := by
  classical
  rcases le_or_gt (Module.finrank ℝ V) 1 with h1 | h1
  · exact Subtype.ext (eq_zero_of_finrank_le_one_of_antisymm_first h1
      (mem_algebraicCurvatureSubmodule.mp r.property).antisymm_first)
  replace hn : 3 ≤ Module.finrank ℝ V := by omega
  have h₁ := mem_twoNonnegCurvatureOperatorCone.mp hr
  have h₂ := mem_twoNonnegCurvatureOperatorCone.mp hr'
  simp only [NegMemClass.coe_neg, map_neg, LinearMap.neg_apply, inner_neg_left] at h₂
  have hdim : 2 < Module.finrank ℝ (⋀[ℝ]^2 V) := by
    rw [exteriorPower.finrank_eq]
    exact (by decide : 2 < Nat.choose 3 2).trans_le (Nat.choose_le_choose 2 hn)
  -- In dimension at least three, the values `aᵢ = ⟪R ωᵢ, ωᵢ⟫` on an orthonormal triple of
  -- bivectors satisfy `aᵢ + aⱼ = 0` for `i ≠ j`, so they vanish. Every unit bivector `ω` lies in
  -- such a triple `ω, ω₂, ω₃`, so the quadratic form of `R` vanishes on unit bivectors.
  have hunit (ω : ⋀[ℝ]^2 V) (hω : ω ∈ Metric.sphere 0 1) : curvatureOperatorEvalL ω r = 0 := by
    rw [mem_sphere_zero_iff_norm] at hω
    rw [curvatureOperatorEvalL_apply]
    obtain ⟨ω₂, hω₂, hω₂o⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
      ({ω} : Finset _) (by rw [Finset.card_singleton]; omega)
    obtain ⟨ω₃, hω₃, hω₃o⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
      ({ω, ω₂} : Finset _) (Finset.card_le_two.trans_lt hdim)
    have h₁₂ : ⟪ω, ω₂⟫ = 0 := hω₂o ω (by simp)
    have h₁₃ : ⟪ω, ω₃⟫ = 0 := hω₃o ω (by simp)
    have h₂₃ : ⟪ω₂, ω₃⟫ = 0 := hω₃o ω₂ (by simp)
    have hpair {a b : ⋀[ℝ]^2 V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
        Orthonormal ℝ ![a, b] := by
      simp [orthonormal_vecCons_iff, ha, hb, hab]
    linarith [h₁ _ _ (hpair hω hω₂ h₁₂), h₂ _ _ (hpair hω hω₂ h₁₂), h₁ _ _ (hpair hω hω₃ h₁₃),
      h₂ _ _ (hpair hω hω₃ h₁₃), h₁ _ _ (hpair hω₂ hω₃ h₂₃), h₂ _ _ (hpair hω₂ hω₃ h₂₃)]
  -- By homogeneity, `r` and `-r` then have nonnegative curvature operator.
  have hmem (s : algebraicCurvatureSubmodule V)
      (hs : ∀ ω ∈ Metric.sphere (0 : ⋀[ℝ]^2 V) 1, 0 ≤ curvatureOperatorEvalL ω s) :
      s ∈ nonnegCurvatureOperatorCone V :=
    mem_nonnegCurvatureOperatorCone.mpr fun ω ↦ by
      simpa only [curvatureOperatorEvalL_apply] using (Set.ext_iff.mp
        (setOf_forall_mem_sphere_nonneg_apply (φ := curvatureOperatorEvalL (V := V))
          curvatureOperatorEvalL_smul) s).mp hs ω
  exact eq_zero_of_mem_nonnegCurvatureOperatorCone_of_neg_mem
    (hmem r fun ω hω ↦ (hunit ω hω).ge) (hmem (-r) fun ω hω ↦ by
      have := (curvatureOperatorEvalL ω).map_neg r
      rw [hunit ω hω, neg_zero] at this
      exact this.ge)

/-- Outside dimension two, the 2-nonnegative cone is salient. -/
theorem salient_twoNonnegCurvatureOperatorCone (hn : Module.finrank ℝ V ≠ 2) :
    ConvexCone.Salient (R := ℝ) (G := algebraicCurvatureSubmodule V)
      (twoNonnegCurvatureOperatorCone V : ConvexCone ℝ _) :=
  fun _ hr hr₀ hr' ↦ hr₀ (eq_zero_of_mem_twoNonnegCurvatureOperatorCone_of_neg_mem hn hr hr')

/-! ### Orthogonal invariance -/

/-- Pullback along any continuous linear map preserves nonnegativity of the curvature operator:
the pulled-back operator evaluates the original one on the image bivector. -/
theorem algebraicCurvaturePullback_mem_nonnegCurvatureOperatorCone (f : W →L[ℝ] V)
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ nonnegCurvatureOperatorCone V) :
    algebraicCurvaturePullback f r ∈ nonnegCurvatureOperatorCone W :=
  mem_nonnegCurvatureOperatorCone.mpr fun ω ↦ by
    rw [coe_algebraicCurvaturePullback, f.inner_curvatureEndomorphism_compContinuousLinearMap]
    exact mem_nonnegCurvatureOperatorCone.mp hr _

/-- Pullback along a linear isometric embedding preserves 2-nonnegativity of the curvature
operator, since the induced map on bivectors preserves orthonormal pairs. -/
theorem algebraicCurvaturePullback_mem_twoNonnegCurvatureOperatorCone (f : W →ₗᵢ[ℝ] V)
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ twoNonnegCurvatureOperatorCone V) :
    algebraicCurvaturePullback f.toContinuousLinearMap r ∈ twoNonnegCurvatureOperatorCone W :=
  mem_twoNonnegCurvatureOperatorCone.mpr fun ω₁ ω₂ hω ↦ by
    let F : ⋀[ℝ]^2 W →ₗᵢ[ℝ] ⋀[ℝ]^2 V :=
      (exteriorPower.map 2 f.toLinearMap).isometryOfInner (exteriorPower.inner_map_map f)
    simp only [coe_algebraicCurvaturePullback,
      ContinuousLinearMap.inner_curvatureEndomorphism_compContinuousLinearMap]
    refine mem_twoNonnegCurvatureOperatorCone.mp hr _ _ ?_
    convert hω.comp_linearIsometry F using 1
    ext i
    fin_cases i <;> simp [F]

/-- Nonnegativity of the curvature operator is invariant under every continuous linear
equivalence, in particular under the orthogonal group. -/
theorem comap_algebraicCurvaturePullback_nonnegCurvatureOperatorCone (e : W ≃L[ℝ] V) :
    (nonnegCurvatureOperatorCone W).comap (algebraicCurvaturePullback (e : W →L[ℝ] V)) =
      nonnegCurvatureOperatorCone V :=
  comap_algebraicCurvaturePullback_eq_of_comp_eq_id (g := (e.symm : V →L[ℝ] W)) (by ext; simp)
    (fun _ ↦ algebraicCurvaturePullback_mem_nonnegCurvatureOperatorCone _)
    (fun _ ↦ algebraicCurvaturePullback_mem_nonnegCurvatureOperatorCone _)

/-- The 2-nonnegative-curvature-operator cone is invariant under linear isometric
equivalences. -/
theorem comap_algebraicCurvaturePullback_twoNonnegCurvatureOperatorCone (e : W ≃ₗᵢ[ℝ] V) :
    (twoNonnegCurvatureOperatorCone W).comap
        (algebraicCurvaturePullback e.toLinearIsometry.toContinuousLinearMap) =
      twoNonnegCurvatureOperatorCone V :=
  comap_algebraicCurvaturePullback_eq_of_comp_eq_id
    (g := e.symm.toLinearIsometry.toContinuousLinearMap) (by ext; simp)
    (fun _ ↦ algebraicCurvaturePullback_mem_twoNonnegCurvatureOperatorCone _)
    (fun _ ↦ algebraicCurvaturePullback_mem_twoNonnegCurvatureOperatorCone _)

/-- The nonnegative-Ricci cone is invariant under linear isometric equivalences. -/
theorem comap_algebraicCurvaturePullback_nonnegRicciCone (e : W ≃ₗᵢ[ℝ] V) :
    (nonnegRicciCone W).comap
        (algebraicCurvaturePullback e.toLinearIsometry.toContinuousLinearMap) =
      nonnegRicciCone V := by
  ext r
  simp only [ProperCone.mem_comap, mem_nonnegRicciCone, coe_algebraicCurvaturePullback,
    ricci_compContinuousLinearMap_linearIsometryEquiv]
  exact (e.surjective.forall (p := fun u ↦ 0 ≤ ricci r.val u u)).symm

/-- The nonnegative-scalar cone is invariant under linear isometric equivalences. -/
theorem comap_algebraicCurvaturePullback_nonnegScalarCone (e : W ≃ₗᵢ[ℝ] V) :
    (nonnegScalarCone W).comap
        (algebraicCurvaturePullback e.toLinearIsometry.toContinuousLinearMap) =
      nonnegScalarCone V := by
  ext r
  simp only [ProperCone.mem_comap, mem_nonnegScalarCone, coe_algebraicCurvaturePullback,
    scalar_compContinuousLinearMap_linearIsometryEquiv]

/-! ### Interiors -/

/-- An algebraic curvature tensor lies in the interior of the nonnegative-curvature-operator cone
exactly when its curvature operator is positive definite. -/
@[simp]
theorem mem_interior_nonnegCurvatureOperatorCone {r : algebraicCurvatureSubmodule V} :
    r ∈ interior (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) ↔
      ∀ ω, ω ≠ 0 → 0 < ⟪curvatureEndomorphism r.val ω, ω⟫ := by
  have hset : (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) =
      {q | ∀ ω, 0 ≤ curvatureOperatorEvalL ω q} := by
    ext q
    simp only [SetLike.mem_coe, mem_nonnegCurvatureOperatorCone, Set.mem_ofPred_eq,
      curvatureOperatorEvalL_apply]
  rw [hset, interior_setOf_forall_nonneg_apply (E := algebraicCurvatureSubmodule V)
    (continuous_clm_apply.mpr fun q ↦ by
      simp only [curvatureOperatorEvalL_apply]
      exact (LinearMap.continuous_of_finiteDimensional _).inner continuous_id)
    curvatureOperatorEvalL_smul
    fun ω hω h ↦ hω (by
      simpa [curvatureOperatorEvalL_apply, coe_roundTensor] using congr($h (roundTensor V)))]
  simp only [Set.mem_ofPred_eq, curvatureOperatorEvalL_apply]

/-- An algebraic curvature tensor lies in the interior of the 2-nonnegative cone exactly when its
curvature operator is 2-positive: `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ > 0` for every orthonormal pair of
bivectors, that is, the two smallest eigenvalues of `R` have positive sum. When `⋀[ℝ]^2 V` has
dimension at most one both sides hold for every tensor. -/
@[simp]
theorem mem_interior_twoNonnegCurvatureOperatorCone {r : algebraicCurvatureSubmodule V} :
    r ∈ interior (twoNonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) ↔
      ∀ ω₁ ω₂, Orthonormal ℝ ![ω₁, ω₂] →
        0 < ⟪curvatureEndomorphism r.val ω₁, ω₁⟫ + ⟪curvatureEndomorphism r.val ω₂, ω₂⟫ := by
  rw [coe_twoNonnegCurvatureOperatorCone,
    interior_setOf_forall_mem_nonneg_apply (E := algebraicCurvatureSubmodule V)
      isCompact_setOfPred_orthonormal
      (continuousOn_clm_apply.mpr fun q ↦ (continuous_twoPlaneEvalL_apply q).continuousOn)
      fun ω hω h ↦ by
        have := twoPlaneEvalL_roundTensor_pos (V := V) hω
        simp [h] at this]
  simp only [Set.mem_ofPred_eq, twoPlaneEvalL_apply]
  exact ⟨fun h ω₁ ω₂ hω ↦ by simpa using h _ hω, fun h ω hω ↦ h _ _ (hω.pair zero_ne_one)⟩

/-- **Tangent vectors of the 2-nonnegative cone.** Let `r` have 2-nonnegative curvature operator
`R`. An algebraic curvature tensor `q` with curvature operator `S` is a positive tangent vector of
the 2-nonnegative cone at `r` as soon as `⟪S ω₁, ω₁⟫ + ⟪S ω₂, ω₂⟫ ≥ 0` for the orthonormal pairs
of bivectors at which `R` is extremal, `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0`. -/
theorem mem_posTangentConeAt_twoNonnegCurvatureOperatorCone {r q : algebraicCurvatureSubmodule V}
    (hr : r ∈ twoNonnegCurvatureOperatorCone V)
    (hq : ∀ ω₁ ω₂, Orthonormal ℝ ![ω₁, ω₂] →
      ⟪curvatureEndomorphism r.val ω₁, ω₁⟫ + ⟪curvatureEndomorphism r.val ω₂, ω₂⟫ = 0 →
        0 ≤ ⟪curvatureEndomorphism q.val ω₁, ω₁⟫ + ⟪curvatureEndomorphism q.val ω₂, ω₂⟫) :
    q ∈ posTangentConeAt
      (twoNonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) r := by
  rw [coe_twoNonnegCurvatureOperatorCone]
  refine mem_posTangentConeAt_setOf_forall_mem_nonneg_apply isCompact_setOfPred_orthonormal
    (continuousOn_clm_apply.mpr fun q ↦ (continuous_twoPlaneEvalL_apply q).continuousOn)
    (e := roundTensor V) (fun ω hω ↦ ?_)
    (fun ω hω ↦ twoPlaneEvalL_roundTensor_pos hω) fun ω hω h ↦ ?_
  · rw [twoPlaneEvalL_apply]
    exact mem_twoNonnegCurvatureOperatorCone.mp hr _ _ (hω.pair zero_ne_one)
  · rw [twoPlaneEvalL_apply] at h ⊢
    exact hq _ _ (hω.pair zero_ne_one) h

/-- An algebraic curvature tensor lies in the interior of the nonnegative-sectional-curvature cone
exactly when its sectional curvature is positive: `r(u, v, u, v) > 0` for every linearly
independent pair `u, v`. -/
@[simp]
theorem mem_interior_nonnegSectionalCurvatureCone {r : algebraicCurvatureSubmodule V} :
    r ∈ interior (nonnegSectionalCurvatureCone V : Set (algebraicCurvatureSubmodule V)) ↔
      ∀ u v, LinearIndependent ℝ ![u, v] → 0 < r.val ![u, v, u, v] := by
  set φ : (Fin 2 → V) → algebraicCurvatureSubmodule V →L[ℝ] ℝ := fun f ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ V) ℝ ![f 0, f 1, f 0, f 1]).comp
      (algebraicCurvatureSubmodule V).subtypeL
  -- On a linearly independent pair, `r(u, v, u, v)` is a positive multiple of the value of `r` on
  -- an orthonormal pair.
  have hgram (q : algebraicCurvatureSubmodule V) {u v : V} (huv : LinearIndependent ℝ ![u, v]) :
      ∃ e₀ e₁ : V, Orthonormal ℝ ![e₀, e₁] ∧ ∃ c : ℝ, 0 < c ∧
        q.val ![u, v, u, v] = c * q.val ![e₀, e₁, e₀, e₁] := by
    obtain ⟨e₀, e₁, he, -, -, heq⟩ :=
      (mem_algebraicCurvatureSubmodule.mp q.property).exists_orthonormal_apply_self_eq_det_gram_mul
        huv
    exact ⟨e₀, e₁, he, _, (Matrix.posDef_gram_of_linearIndependent huv).det_pos, heq⟩
  have hset : (nonnegSectionalCurvatureCone V : Set (algebraicCurvatureSubmodule V)) =
      {q | ∀ f ∈ {f : Fin 2 → V | Orthonormal ℝ f}, 0 ≤ φ f q} := by
    ext q
    simp only [SetLike.mem_coe, mem_nonnegSectionalCurvatureCone, Set.mem_ofPred_eq, φ,
      ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.subtypeL_apply,
      ContinuousMultilinearMap.apply_apply]
    refine ⟨fun h f _ ↦ h _ _, fun h u v ↦ ?_⟩
    by_cases huv : LinearIndependent ℝ ![u, v]
    · obtain ⟨e₀, e₁, he, c, hc, heq⟩ := hgram q huv
      rw [heq]
      exact mul_nonneg hc.le (by simpa using h _ he)
    · rw [(mem_algebraicCurvatureSubmodule.mp
        q.property).apply_self_eq_zero_of_not_linearIndependent huv]
  rw [hset, interior_setOf_forall_mem_nonneg_apply (E := algebraicCurvatureSubmodule V)
    isCompact_setOfPred_orthonormal
    (continuousOn_clm_apply.mpr fun q ↦ (q.val.cont.comp (continuous_pi fun k ↦ by
      fin_cases k <;> exact continuous_apply _)).continuousOn)
    fun f hf h ↦ by
      have := congr($h (roundTensor V))
      simp only [φ, ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.subtypeL_apply,
        ContinuousMultilinearMap.apply_apply, coe_roundTensor, constantCurvature_apply_self, hf.1,
        hf.2 zero_ne_one, zero_apply] at this
      norm_num at this]
  simp only [Set.mem_ofPred_eq, φ, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Submodule.subtypeL_apply, ContinuousMultilinearMap.apply_apply]
  refine ⟨fun h u v huv ↦ ?_, fun h f hf ↦ h _ _ (hf.pair zero_ne_one).linearIndependent⟩
  obtain ⟨e₀, e₁, he, c, hc, heq⟩ := hgram r huv
  rw [heq]
  exact mul_pos hc (by simpa using h _ he)

/-- An algebraic curvature tensor lies in the interior of the cone `nonnegDiagonalCone Φ` exactly
when its image under `Φ` is positive on the diagonal away from zero, provided no diagonal
evaluation `r ↦ Φ r u u`, `u ≠ 0`, vanishes identically on algebraic curvature tensors. -/
theorem mem_interior_nonnegDiagonalCone {Φ : FourTensor V →ₗ[ℝ] LinearMap.BilinForm ℝ V}
    (hΦ : ∀ u : V, u ≠ 0 → ∃ q : algebraicCurvatureSubmodule V, Φ q.val u u ≠ 0)
    {r : algebraicCurvatureSubmodule V} :
    r ∈ interior (nonnegDiagonalCone Φ : Set (algebraicCurvatureSubmodule V)) ↔
      ∀ u, u ≠ 0 → 0 < Φ r.val u u := by
  have hset : (nonnegDiagonalCone Φ : Set (algebraicCurvatureSubmodule V)) =
      {q | ∀ u, 0 ≤ diagonalEvalL Φ u q} := by
    ext q
    simp only [SetLike.mem_coe, mem_nonnegDiagonalCone, Set.mem_ofPred_eq, diagonalEvalL_apply]
  rw [hset, interior_setOf_forall_nonneg_apply (E := algebraicCurvatureSubmodule V)
    (continuous_clm_apply.mpr fun q ↦ by
      simp only [diagonalEvalL_apply, ← LinearMap.toContinuousBilinearMap_apply]
      exact ((Φ q.val).toContinuousBilinearMap.continuous).clm_apply continuous_id)
    (fun c u ↦ by
      ext q
      simp only [diagonalEvalL_apply, map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul]
      ring)
    fun u hu h ↦ by
      obtain ⟨q, hq⟩ := hΦ u hu
      exact hq (by simpa only [diagonalEvalL_apply, zero_apply] using congr($h q))]
  simp only [Set.mem_ofPred_eq, diagonalEvalL_apply]

/-- Outside dimension one, an algebraic curvature tensor lies in the interior of the
nonnegative-Ricci cone exactly when its Ricci contraction is positive definite. In dimension one
the only algebraic curvature tensor is zero, which lies in the interior but has vanishing Ricci
contraction. -/
theorem mem_interior_nonnegRicciCone (hn : Module.finrank ℝ V ≠ 1)
    {r : algebraicCurvatureSubmodule V} :
    r ∈ interior (nonnegRicciCone V : Set (algebraicCurvatureSubmodule V)) ↔
      ∀ u, u ≠ 0 → 0 < ricci r.val u u := by
  rw [nonnegRicciCone]
  refine mem_interior_nonnegDiagonalCone fun u hu ↦ ⟨roundTensor V, ?_⟩
  simp only [coe_roundTensor, ricci_constantCurvature, LinearMap.smul_apply, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))

/-- In dimension at least two, an algebraic curvature tensor lies in the interior of the
nonnegative-scalar cone exactly when its scalar contraction is positive. In dimension at most one
the only algebraic curvature tensor is zero, which lies in the interior. -/
theorem mem_interior_nonnegScalarCone (hn : 2 ≤ Module.finrank ℝ V)
    {r : algebraicCurvatureSubmodule V} :
    r ∈ interior (nonnegScalarCone V : Set (algebraicCurvatureSubmodule V)) ↔
      0 < scalar r.val := by
  set φ : Unit → algebraicCurvatureSubmodule V →L[ℝ] ℝ := fun _ ↦
    (LinearMap.toContinuousLinearMap scalar).comp (algebraicCurvatureSubmodule V).subtypeL
  have hset : (nonnegScalarCone V : Set (algebraicCurvatureSubmodule V)) =
      {q | ∀ i ∈ (Set.univ : Set Unit), 0 ≤ φ i q} := by
    ext q
    simp [φ]
  rw [hset, interior_setOf_forall_mem_nonneg_apply (E := algebraicCurvatureSubmodule V)
    isCompact_univ continuousOn_const
    fun _ _ h ↦ by
      have := congr($h (roundTensor V))
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.subtypeL_apply,
        LinearMap.coe_toContinuousLinearMap', coe_roundTensor, scalar_constantCurvature,
        zero_apply] at this
      have h2 : (2 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
      nlinarith]
  simp

/-- Every positive multiple of the constant-curvature tensor of the unit sphere lies in the
interior of the nonnegative-curvature-operator cone. -/
theorem smul_roundTensor_mem_interior_nonnegCurvatureOperatorCone {κ : ℝ} (hκ : 0 < κ) :
    κ • roundTensor V ∈
      interior (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) :=
  mem_interior_nonnegCurvatureOperatorCone.mpr fun ω hω ↦ by
    simp only [Submodule.coe_smul, coe_roundTensor, map_smul,
      curvatureEndomorphism_constantCurvature, LinearMap.smul_apply, LinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos hκ (pow_pos (norm_pos_iff.mpr hω) 2)

/-- Every positive multiple of the constant-curvature tensor of the unit sphere lies in the
interior of the 2-nonnegative cone. -/
theorem smul_roundTensor_mem_interior_twoNonnegCurvatureOperatorCone {κ : ℝ} (hκ : 0 < κ) :
    κ • roundTensor V ∈
      interior (twoNonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) :=
  interior_mono nonnegCurvatureOperatorCone_le_twoNonnegCurvatureOperatorCone
    (smul_roundTensor_mem_interior_nonnegCurvatureOperatorCone hκ)

/-- Every positive multiple of the constant-curvature tensor of the unit sphere lies in the
interior of the nonnegative-sectional-curvature cone. -/
theorem smul_roundTensor_mem_interior_nonnegSectionalCurvatureCone {κ : ℝ} (hκ : 0 < κ) :
    κ • roundTensor V ∈
      interior (nonnegSectionalCurvatureCone V : Set (algebraicCurvatureSubmodule V)) :=
  interior_mono nonnegCurvatureOperatorCone_le_nonnegSectionalCurvatureCone
    (smul_roundTensor_mem_interior_nonnegCurvatureOperatorCone hκ)

/-- Every positive multiple of the constant-curvature tensor of the unit sphere lies in the
interior of the nonnegative-Ricci cone, in every dimension. -/
theorem smul_roundTensor_mem_interior_nonnegRicciCone {κ : ℝ} (hκ : 0 < κ) :
    κ • roundTensor V ∈
      interior (nonnegRicciCone V : Set (algebraicCurvatureSubmodule V)) :=
  interior_mono nonnegSectionalCurvatureCone_le_nonnegRicciCone
    (smul_roundTensor_mem_interior_nonnegSectionalCurvatureCone hκ)

/-- Every positive multiple of the constant-curvature tensor of the unit sphere lies in the
interior of the nonnegative-scalar cone, in every dimension. -/
theorem smul_roundTensor_mem_interior_nonnegScalarCone {κ : ℝ} (hκ : 0 < κ) :
    κ • roundTensor V ∈
      interior (nonnegScalarCone V : Set (algebraicCurvatureSubmodule V)) :=
  interior_mono nonnegRicciCone_le_nonnegScalarCone
    (smul_roundTensor_mem_interior_nonnegRicciCone hκ)

/-- **The product of two round spheres lies on the boundary of the cone of nonnegative curvature
operators.** For an orthonormal four-frame `f`, the curvature tensor
`planeCurvature (f 0) (f 1) + planeCurvature (f 2) (f 3)` of `S² × S²` has nonnegative curvature
operator, but the operator vanishes on the mixed bivector `f 0 ∧ f 2`, so the tensor is not in the
interior of the cone. -/
theorem planeCurvature_add_planeCurvature_mem_frontier_nonnegCurvatureOperatorCone
    {f : Fin 4 → V} (hf : Orthonormal ℝ f) :
    (⟨planeCurvature (f 0) (f 1) + planeCurvature (f 2) (f 3),
      (algebraicCurvatureSubmodule V).add_mem
        (mem_algebraicCurvatureSubmodule.mpr (isAlgebraicCurvature_planeCurvature _ _))
        (mem_algebraicCurvatureSubmodule.mpr (isAlgebraicCurvature_planeCurvature _ _))⟩ :
      algebraicCurvatureSubmodule V) ∈
      frontier (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) := by
  rw [(nonnegCurvatureOperatorCone V).isClosed.frontier_eq]
  refine ⟨add_mem (planeCurvature_mem_nonnegCurvatureOperatorCone (f 0) (f 1))
    (planeCurvature_mem_nonnegCurvatureOperatorCone (f 2) (f 3)), fun hint ↦ ?_⟩
  have hself :
      ⟪exteriorPower.ιMulti ℝ 2 ![f 0, f 2], exteriorPower.ιMulti ℝ 2 ![f 0, f 2]⟫ = 1 := by
    rw [exteriorPower.inner_ιMulti_two]
    simp [orthonormal_iff_ite.mp hf, hf.1]
  have hne : exteriorPower.ιMulti ℝ 2 ![f 0, f 2] ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hself
    exact zero_ne_one hself
  have := mem_interior_nonnegCurvatureOperatorCone.mp hint _ hne
  simp only [map_add, LinearMap.add_apply, inner_add_left,
    inner_curvatureEndomorphism_planeCurvature, exteriorPower.inner_ιMulti_two] at this
  simp [orthonormal_iff_ite.mp hf] at this

/-- The nonnegative-curvature-operator cone has nonempty interior. -/
theorem nonempty_interior_nonnegCurvatureOperatorCone :
    (interior (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V))).Nonempty :=
  ⟨_, smul_roundTensor_mem_interior_nonnegCurvatureOperatorCone one_pos⟩

/-- The 2-nonnegative cone has nonempty interior. -/
theorem nonempty_interior_twoNonnegCurvatureOperatorCone :
    (interior (twoNonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V))).Nonempty :=
  ⟨_, smul_roundTensor_mem_interior_twoNonnegCurvatureOperatorCone one_pos⟩

/-- The nonnegative-sectional-curvature cone has nonempty interior. -/
theorem nonempty_interior_nonnegSectionalCurvatureCone :
    (interior (nonnegSectionalCurvatureCone V : Set (algebraicCurvatureSubmodule V))).Nonempty :=
  ⟨_, smul_roundTensor_mem_interior_nonnegSectionalCurvatureCone one_pos⟩

/-- The nonnegative-Ricci cone has nonempty interior. -/
theorem nonempty_interior_nonnegRicciCone :
    (interior (nonnegRicciCone V : Set (algebraicCurvatureSubmodule V))).Nonempty :=
  ⟨_, smul_roundTensor_mem_interior_nonnegRicciCone one_pos⟩

/-- The nonnegative-scalar cone has nonempty interior. -/
theorem nonempty_interior_nonnegScalarCone :
    (interior (nonnegScalarCone V : Set (algebraicCurvatureSubmodule V))).Nonempty :=
  ⟨_, smul_roundTensor_mem_interior_nonnegScalarCone one_pos⟩

end InnerProductSpace

end TauCeti.FourTensor
