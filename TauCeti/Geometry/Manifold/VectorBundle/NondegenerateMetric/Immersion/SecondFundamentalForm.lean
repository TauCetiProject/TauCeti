/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# The second fundamental form of a nondegenerate immersion

Let `f : M → N` be a map into a manifold with a nondegenerate metric `g` of any signature and a
covariant derivative `∇` on its tangent bundle, and suppose that the form induced on `T_x M` is
strong, so that `T_{f x} N` splits into `range df_x` and the normal space. The derivative along `f`
of a field `ν` along `f` in the direction `v` splits accordingly as

`∇_v ν = - df_x (S_ν v) + ∇^⊥_v ν`,

with the *shape operator* `S_ν : T_x M → T_x M` and the *normal connection* `∇^⊥`.

Suppose in addition that `f` is `C²` at `x`. For `ν = df Y` with a vector field `Y` on `M`
differentiable at `x`, the normal part depends on `Y` only through `Y x`, and this defines the
*second fundamental form*

`B_x : T_x M × T_x M → (range df_x)^⊥`, `B_x (v, Y x) = (∇_v (df Y))^⊥`.

It is symmetric if `∇` is torsion free. Now let `∇` be compatible with `g`, and let `g` have class
`C^k` with `k ≠ 0`, that is, at least `C¹`. Then the normal connection is compatible with the metric
on fields along `f` that are normal and differentiable at `x`. If `ν` is a field along `f` which is
differentiable at `x` and normal near `x`, the Weingarten equation
`g (df (S_ν v), df w) = g (B (v, w), ν)` holds at `x`. So for such fields `S_ν` at `x` depends only
on `ν x`, and it is self-adjoint for the induced form when `∇` is the Levi-Civita connection. Over
an indefinite induced metric it need not be diagonalizable.

The *scalar second fundamental form* of a field `ν` along `f` is the bilinear form
`k (v, w) = g (∇_v ν, df w)` on `T_x M`. It is defined for every map. For a normal field `ν` and the
Levi-Civita connection it is symmetric, even if the induced form is degenerate, as for a null
hypersurface.

For the metric of a Riemannian bundle the corresponding form is
`TauCeti.immersionSecondFundamentalFormAt`.

## Main definitions

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `normalConnection`: the normal part of the covariant derivative of a field along `f`.
* `shapeOperator`: minus its tangential part.
* `secondFundamentalForm`: the second fundamental form, zero where the map is not `C²` or the
  induced form is not strong.
* `scalarSecondFundamentalForm`: the form `k` of a field along a map.

## Main results

* `IsMetricCompatible.mvfderiv_apply_normalConnection`: metric compatibility of the normal
  connection.
* `secondFundamentalForm_apply`: its value on a differentiable vector field.
* `secondFundamentalForm_comm`: symmetry for torsion-free connections.
* `apply_mfderiv_shapeOperator`, `apply_mfderiv_shapeOperator_comm`: the Weingarten equation and
  self-adjointness of the shape operator.
* `eq_shapeOperator_iff`, `shapeOperator_eq_of_apply_eq`: the Weingarten equation determines the
  shape operator, which depends only on the value of the normal field at the point.
* `scalarSecondFundamentalForm_add`, `scalarSecondFundamentalForm_smul`,
  `scalarSecondFundamentalForm_comm`: dependence of `k` on the field, and its symmetry.
* `contMDiffAt_secondFundamentalForm_apply`, `mdifferentiableAt_secondFundamentalForm_apply`:
  regularity.
* `mdifferentiableAt_normalConnection_apply`, `mdifferentiableAt_shapeOperator_apply`:
  differentiability of `∇^⊥_X ν` and `S_ν X` for a differentiable vector field `X`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (the shape tensor of a semi-Riemannian submanifold).
-/

public section

noncomputable section

open Bundle Filter CovariantDerivative
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := J) (M := N) k)
  (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (f : M → N)

/-! ### The normal connection and the shape operator -/

/-- The **normal connection** `∇^⊥_v ν` of a map `f` at `x`: the normal part of the covariant
derivative along `f` of a field `ν` along `f`, in the direction `v`. -/
def normalConnection (ν : Π y : M, TangentSpace J (f y)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace J (f x) :=
  g.normalPart I f x ∘L cov.alongMap I f ν x

@[simp]
theorem normalConnection_apply (ν : Π y : M, TangentSpace J (f y)) (x : M)
    (v : TangentSpace I x) :
    g.normalConnection I cov f ν x v = g.normalPart I f x (cov.alongMap I f ν x v) := (rfl)

/-- The **shape operator** `S_ν v` of a map `f` at `x`: minus the tangential part of the covariant
derivative along `f` of a field `ν` along `f`, in the direction `v`. It is a vector of `T_x M`. -/
def shapeOperator (ν : Π y : M, TangentSpace J (f y)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(g.tangentialPart I f x ∘L cov.alongMap I f ν x)

@[simp]
theorem shapeOperator_apply (ν : Π y : M, TangentSpace J (f y)) (x : M) (v : TangentSpace I x) :
    g.shapeOperator I cov f ν x v = -g.tangentialPart I f x (cov.alongMap I f ν x v) := (rfl)

/-- **The Weingarten decomposition.** The covariant derivative of a field along `f` is the sum of
minus the image of the shape operator and the normal connection. -/
theorem neg_mfderiv_shapeOperator_add_normalConnection (ν : Π y : M, TangentSpace J (f y)) (x : M)
    (v : TangentSpace I x) :
    -mfderiv I J f x (g.shapeOperator I cov f ν x v) + g.normalConnection I cov f ν x v =
      cov.alongMap I f ν x v := by
  rw [shapeOperator_apply, map_neg, neg_neg, normalConnection_apply,
    mfderiv_tangentialPart_add_normalPart]

variable {I g cov f} {x : M}

/-- The normal connection takes values in the normal space. -/
theorem normalConnection_mem (hx : (g.inducedFormL I f x).IsInvertible)
    (ν : Π y : M, TangentSpace J (f y)) (v : TangentSpace I x) :
    g.normalConnection I cov f ν x v ∈ g.orthogonalNormalSpace I f x :=
  normalPart_mem hx _

section Algebra

variable {ν ν' : Π y : M, TangentSpace J (f y)}

/-- The normal connection is additive on differentiable fields along `f`. -/
theorem normalConnection_add
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hν' : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν' y)) x) :
    g.normalConnection I cov f (ν + ν') x =
      g.normalConnection I cov f ν x + g.normalConnection I cov f ν' x := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  ext v
  simp only [normalConnection_apply,
    cov.alongMap_add f _ _ (mdifferentiableAt_sectionCoord f ν hν hb)
      (mdifferentiableAt_sectionCoord f ν' hν' hb), add_apply, map_add]

/-- The shape operator is additive on differentiable fields along `f`. -/
theorem shapeOperator_add
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hν' : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν' y)) x) :
    g.shapeOperator I cov f (ν + ν') x =
      g.shapeOperator I cov f ν x + g.shapeOperator I cov f ν' x := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  ext v
  simp only [shapeOperator_apply,
    cov.alongMap_add f _ _ (mdifferentiableAt_sectionCoord f ν hν hb)
      (mdifferentiableAt_sectionCoord f ν' hν' hb), add_apply, map_add, neg_add]

/-- **The Leibniz rule for the normal connection** on a field `ν` along `f` that is normal at
`x`: `∇^⊥_v (φ ν) = φ ∇^⊥_v ν + (v φ) ν`. -/
theorem normalConnection_smul {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνx : ν x ∈ g.orthogonalNormalSpace I f x) (v : TangentSpace I x) :
    g.normalConnection I cov f (φ • ν) x v =
      φ x • g.normalConnection I cov f ν x v + mvfderiv I φ x v • ν x := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  simp only [normalConnection_apply,
    cov.alongMap_smul f ν φ hφ (mdifferentiableAt_sectionCoord f ν hν hb), add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, normalPart_eq_self_of_mem hνx]

/-- The shape operator is linear over functions in fields `ν` that are normal at `x`:
`S_{φ ν} = φ S_ν`. -/
theorem shapeOperator_smul {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνx : ν x ∈ g.orthogonalNormalSpace I f x) :
    g.shapeOperator I cov f (φ • ν) x = φ x • g.shapeOperator I cov f ν x := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  ext v
  simp only [shapeOperator_apply,
    cov.alongMap_smul f ν φ hφ (mdifferentiableAt_sectionCoord f ν hν hb), add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, tangentialPart_eq_zero_of_mem hνx,
    smul_zero, add_zero, smul_neg]

/-- **Metric compatibility of the normal connection**: `v (g (ν, ν')) = g (∇^⊥_v ν, ν') +
g (ν, ∇^⊥_v ν')` for fields `ν`, `ν'` along `f` that are differentiable and normal at `x`, a
covariant derivative compatible with `g`, and a metric of class at least `C¹`. -/
theorem IsMetricCompatible.mvfderiv_apply_normalConnection (hcov : g.IsMetricCompatible cov)
    (hk : k ≠ 0)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hν' : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν' y)) x)
    (hνx : ν x ∈ g.orthogonalNormalSpace I f x) (hνx' : ν' x ∈ g.orthogonalNormalSpace I f x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g (f y) (ν y) (ν' y)) x v =
      g (f x) (g.normalConnection I cov f ν x v) (ν' x) +
        g (f x) (ν x) (g.normalConnection I cov f ν' x v) := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hf : MDifferentiableAt I J f x := (mdifferentiableAt_proj (TangentSpace J)).comp x hν
  rw [hcov.mvfderiv_apply_alongMap hk hf (mdifferentiableAt_sectionCoord f ν hν hb)
      (mdifferentiableAt_sectionCoord f ν' hν' hb) v,
    normalConnection_apply, normalConnection_apply, apply_normalPart_of_mem hνx',
    g.apply_comm (f x) (ν x) (g.normalPart I f x _), apply_normalPart_of_mem hνx,
    g.apply_comm (f x) (ν x)]

end Algebra

/-! ### The second fundamental form -/

section SecondFundamentalForm

variable [IsManifold I 2 M]

private theorem tensorialAt_normalConnection_mfderiv (hf : ContMDiffAt I J 2 f x)
    (hx : (g.inducedFormL I f x).IsInvertible) (X : Π y : M, TangentSpace I y) :
    TensorialAt I E (fun Y : Π y : M, TangentSpace I y ↦
      g.normalConnection I cov f (fun y ↦ mfderiv I J f y (Y y)) x (X x)) x := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  refine ⟨fun hφ hY ↦ ?_, fun hY hZ ↦ ?_⟩
  · simp only [normalConnection_apply, cov.alongMap_mfderiv_smul hf hφ hY, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, normalPart_mfderiv hx, smul_zero,
      add_zero]
  · simp only [normalConnection_apply, cov.alongMap_mfderiv_add hf hY hZ, add_apply, map_add]

/-- The bilinear map given by the normal connection on the fields `df Y`, at a point where `f` is
`C²` and the induced form is strong. It is the value of the second fundamental form there. -/
private def normalConnectionMFDerivHom [FiniteDimensional ℝ E] (cov : CovariantDerivative J F
      (fun y : N ↦ TangentSpace J y)) (hf : ContMDiffAt I J 2 f x)
    (hx : (g.inducedFormL I f x).IsInvertible) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace J (f x) :=
  TensorialAt.mkHom₂ (fun X Y : Π y : M, TangentSpace I y ↦
      g.normalConnection I cov f (fun y ↦ mfderiv I J f y (Y y)) x (X x)) x
    (fun Y _ ↦ LinearMap.tensorialAt_apply (F := E) (V := fun y : M ↦ TangentSpace I y)
      (g.normalConnection I cov f (fun y ↦ mfderiv I J f y (Y y)) x).toLinearMap)
    (fun X _ ↦ tensorialAt_normalConnection_mfderiv hf hx X)

private theorem normalConnectionMFDerivHom_apply [FiniteDimensional ℝ E]
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    normalConnectionMFDerivHom cov hf hx (X x) (Y x) =
      g.normalConnection I cov f (fun y ↦ mfderiv I J f y (Y y)) x (X x) :=
  TensorialAt.mkHom₂_apply _ _ hX hY

variable (I g cov f x) in
open Classical in
/-- The **second fundamental form** of a map `f : M → N` at `x`, for a nondegenerate metric `g` and
a covariant derivative `∇` on `N`: the bilinear map `B` with `B (v, Y x) = (∇_v (df Y))^⊥` for
vector fields `Y` differentiable at `x`. It is defined where `f` is `C²` and the induced form is
strong, and is zero elsewhere. -/
def secondFundamentalForm : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace J (f x) :=
  if h : ContMDiffAt I J 2 f x ∧ (g.inducedFormL I f x).IsInvertible then
    have : FiniteDimensional ℝ E :=
      finiteDimensional_of_injective_mfderiv (injective_mfderiv_of_isInvertible_inducedFormL h.2)
    normalConnectionMFDerivHom cov h.1 h.2
  else 0

private theorem secondFundamentalForm_eq_normalConnectionMFDerivHom [FiniteDimensional ℝ E]
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible) :
    g.secondFundamentalForm I cov f x = normalConnectionMFDerivHom cov hf hx := by
  rw [secondFundamentalForm, dite_eq_left ⟨hf, hx⟩]

/-- The second fundamental form at `(v, Y x)` is the normal part of the covariant derivative of
`df Y` in the direction `v`. -/
theorem secondFundamentalForm_apply (hf : ContMDiffAt I J 2 f x)
    (hx : (g.inducedFormL I f x).IsInvertible) {Y : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    g.secondFundamentalForm I cov f x v (Y x) =
      g.normalPart I f x (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v) := by
  have : FiniteDimensional ℝ E :=
    finiteDimensional_of_injective_mfderiv (injective_mfderiv_of_isInvertible_inducedFormL hx)
  have h := normalConnectionMFDerivHom_apply (cov := cov) hf hx
    (FiberBundle.mdifferentiableAt_extend I E v) hY
  rwa [FiberBundle.extend_apply_self, ← secondFundamentalForm_eq_normalConnectionMFDerivHom,
    normalConnection_apply] at h

/-- The second fundamental form is zero at a point where the map is not `C²` or the induced form is
not strong. -/
theorem secondFundamentalForm_of_not
    (h : ¬(ContMDiffAt I J 2 f x ∧ (g.inducedFormL I f x).IsInvertible)) :
    g.secondFundamentalForm I cov f x = 0 := by
  rw [secondFundamentalForm, dite_eq_right h]

/-- The second fundamental form is zero at a point where the map is not `C²`. -/
theorem secondFundamentalForm_of_not_contMDiffAt (hf : ¬ContMDiffAt I J 2 f x) :
    g.secondFundamentalForm I cov f x = 0 :=
  secondFundamentalForm_of_not fun h ↦ hf h.1

/-- The second fundamental form is zero at a point where the induced form is not strong. -/
theorem secondFundamentalForm_of_not_isInvertible (hx : ¬(g.inducedFormL I f x).IsInvertible) :
    g.secondFundamentalForm I cov f x = 0 :=
  secondFundamentalForm_of_not fun h ↦ hx h.2

/-- The second fundamental form takes values in the normal space. -/
theorem secondFundamentalForm_mem (v w : TangentSpace I x) :
    g.secondFundamentalForm I cov f x v w ∈ g.orthogonalNormalSpace I f x := by
  by_cases h : ContMDiffAt I J 2 f x ∧ (g.inducedFormL I f x).IsInvertible
  · have hB := secondFundamentalForm_apply (cov := cov) h.1 h.2
      (FiberBundle.mdifferentiableAt_extend I E w) v
    rw [FiberBundle.extend_apply_self] at hB
    exact hB ▸ normalPart_mem h.2 _
  · rw [secondFundamentalForm_of_not h, zero_apply, zero_apply]
    exact Submodule.zero_mem _

/-- The second fundamental form pairs with a normal vector as the covariant derivative of `df Y`
does. -/
theorem apply_secondFundamentalForm_of_mem (hf : ContMDiffAt I J 2 f x)
    (hx : (g.inducedFormL I f x).IsInvertible) {Y : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) {n : TangentSpace J (f x)}
    (hn : n ∈ g.orthogonalNormalSpace I f x) :
    g (f x) (g.secondFundamentalForm I cov f x v (Y x)) n =
      g (f x) (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v) n := by
  rw [secondFundamentalForm_apply hf hx hY, apply_normalPart_of_mem hn]

/-- **Symmetry of the second fundamental form** for a torsion-free covariant derivative. -/
theorem secondFundamentalForm_comm (ht : cov.IsTorsionFree)
    (v w : TangentSpace I x) :
    g.secondFundamentalForm I cov f x v w = g.secondFundamentalForm I cov f x w v := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  by_cases h : ContMDiffAt I J 2 f x ∧ (g.inducedFormL I f x).IsInvertible
  · obtain ⟨hf, hx⟩ := h
    have : CompleteSpace E := completeSpace_of_isInvertible_inducedFormL hx
    have hV := FiberBundle.mdifferentiableAt_extend I E v
    have hW := FiberBundle.mdifferentiableAt_extend I E w
    have h1 := secondFundamentalForm_apply (cov := cov) hf hx hW v
    have h2 := secondFundamentalForm_apply (cov := cov) hf hx hV w
    have h3 := congrArg (g.normalPart I f x)
      (cov.alongMap_mfderiv_sub_alongMap_mfderiv ht hf hV hW)
    rw [normalPart_mfderiv hx, map_sub, sub_eq_zero] at h3
    simp only [FiberBundle.extend_apply_self] at h1 h2 h3
    rw [h1, h2, h3]
  · simp only [secondFundamentalForm_of_not h, zero_apply]

/-! ### The Weingarten equation -/

section Weingarten

variable {ν : Π y : M, TangentSpace J (f y)}

/-- **The Weingarten equation.** Let `f` be `C²` at `x` with strong induced form there, let `g` have
class at least `C¹`, and let `ν` be a field along `f` which is differentiable at `x` and normal near
`x`. Then `g (∇_v ν, df w) = - g (B (v, w), ν)` at `x` for a covariant derivative compatible with
`g`. -/
theorem apply_alongMap_mfderiv_of_eventually_mem (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) (v w : TangentSpace I x) :
    g (f x) (cov.alongMap I f ν x v) (mfderiv I J f x w) =
      -g (f x) (g.secondFundamentalForm I cov f x v w) (ν x) := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  have hW := FiberBundle.mdifferentiableAt_extend I E w
  have hd := hcov.apply_alongMap_mfderiv_eq_neg hk hf
    (mdifferentiableAt_sectionCoord f ν hν
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))) hW
    (hνn.mono fun y hy ↦ mem_orthogonalNormalSpace_iff.1 hy _) v
  rw [g.apply_comm (f x) (ν x),
    ← apply_secondFundamentalForm_of_mem hf hx hW v hνn.self_of_nhds] at hd
  simpa only [FiberBundle.extend_apply_self] using hd

/-- **The Weingarten equation** for the shape operator. Let `f` be `C²` at `x` with strong induced
form there, let `g` have class at least `C¹`, and let `ν` be a field along `f` which is
differentiable at `x` and normal near `x`. Then `g (df (S_ν v), df w) = g (B (v, w), ν)` at `x` for
a covariant derivative compatible with `g`. -/
theorem apply_mfderiv_shapeOperator (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) (v w : TangentSpace I x) :
    g (f x) (mfderiv I J f x (g.shapeOperator I cov f ν x v)) (mfderiv I J f x w) =
      g (f x) (g.secondFundamentalForm I cov f x v w) (ν x) := by
  rw [shapeOperator_apply, map_neg, map_neg, neg_apply, apply_mfderiv_tangentialPart_left hx,
    apply_alongMap_mfderiv_of_eventually_mem hcov hk hf hx hν hνn, neg_neg]

/-- **The Weingarten equation determines the shape operator** at a point `x` where `f` is `C²` and
the induced form is strong, for a metric of class at least `C¹`, a covariant derivative compatible
with `g` and a field `ν` along `f` which is differentiable at `x` and normal near `x`. -/
theorem eq_shapeOperator_iff (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) {u v : TangentSpace I x} :
    u = g.shapeOperator I cov f ν x v ↔
      ∀ w, g (f x) (mfderiv I J f x u) (mfderiv I J f x w) =
        g (f x) (g.secondFundamentalForm I cov f x v w) (ν x) := by
  rw [shapeOperator_apply, ← map_neg, eq_tangentialPart_iff hx]
  simp only [map_neg, neg_apply, apply_alongMap_mfderiv_of_eventually_mem hcov hk hf hx hν hνn,
    neg_neg]

/-- **The shape operator at `x` depends only on the normal vector `ν x`** if `f` is `C²` at `x` with
strong induced form there, for a metric of class at least `C¹`, a covariant derivative compatible
with `g` and fields `ν`, `ν'` along `f` which are differentiable at `x` and normal near `x`. -/
theorem shapeOperator_eq_of_apply_eq (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    {ν' : Π y : M, TangentSpace J (f y)}
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hν' : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν' y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y)
    (hνn' : ∀ᶠ y in 𝓝 x, ν' y ∈ g.orthogonalNormalSpace I f y) (h : ν x = ν' x) :
    g.shapeOperator I cov f ν x = g.shapeOperator I cov f ν' x := by
  ext v
  refine (eq_shapeOperator_iff hcov hk hf hx hν' hνn').2 fun w ↦ ?_
  rw [apply_mfderiv_shapeOperator hcov hk hf hx hν hνn, h]

/-- **The shape operator is self-adjoint** for the induced form at a point `x` where `f` is `C²` and
the induced form is strong, for a metric of class at least `C¹`, a Levi-Civita connection of `g` and
a field `ν` along `f` which is differentiable at `x` and normal near `x`. -/
theorem apply_mfderiv_shapeOperator_comm (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x)
    (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) (v w : TangentSpace I x) :
    g (f x) (mfderiv I J f x (g.shapeOperator I cov f ν x v)) (mfderiv I J f x w) =
      g (f x) (mfderiv I J f x v) (mfderiv I J f x (g.shapeOperator I cov f ν x w)) := by
  have h := hcov.isMetricCompatible
  rw [apply_mfderiv_shapeOperator h hk hf hx hν hνn, g.apply_comm (f x) (mfderiv I J f x v),
    apply_mfderiv_shapeOperator h hk hf hx hν hνn,
    secondFundamentalForm_comm hcov.isTorsionFree]

end Weingarten

end SecondFundamentalForm

/-! ### The scalar second fundamental form -/

section Scalar

variable (ν : Π y : M, TangentSpace J (f y))

variable (I g cov f) in
/-- The **scalar second fundamental form** `k (v, w) = g (∇_v ν, df w)` of a map `f` at `x` with
respect to a field `ν` along `f`, for which one takes a unit normal of a hypersurface. -/
def scalarSecondFundamentalForm (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp ((g (f x)).comp (cov.alongMap I f ν x))

variable (I g cov f) in
@[simp]
theorem scalarSecondFundamentalForm_apply (x : M) (v w : TangentSpace I x) :
    g.scalarSecondFundamentalForm I cov f ν x v w =
      g (f x) (cov.alongMap I f ν x v) (mfderiv I J f x w) := (rfl)

variable (I g cov f) in
/-- The opposite normal field has the opposite scalar second fundamental form. -/
@[simp]
theorem scalarSecondFundamentalForm_neg (x : M) :
    g.scalarSecondFundamentalForm I cov f (-ν) x = -g.scalarSecondFundamentalForm I cov f ν x := by
  ext v w
  simp only [scalarSecondFundamentalForm_apply, alongMap_neg, neg_apply, map_neg]

variable {ν}

/-- The scalar second fundamental form is additive in differentiable fields along `f`. -/
theorem scalarSecondFundamentalForm_add {ν' : Π y : M, TangentSpace J (f y)}
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hν' : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν' y)) x) :
    g.scalarSecondFundamentalForm I cov f (ν + ν') x =
      g.scalarSecondFundamentalForm I cov f ν x + g.scalarSecondFundamentalForm I cov f ν' x := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  ext v w
  simp only [scalarSecondFundamentalForm_apply,
    cov.alongMap_add f _ _ (mdifferentiableAt_sectionCoord f ν hν hb)
      (mdifferentiableAt_sectionCoord f ν' hν' hb), add_apply, map_add]

/-- The scalar second fundamental form is linear over functions in fields `ν` along `f` that are
normal at `x`: the form of `φ ν` is `φ k`. -/
theorem scalarSecondFundamentalForm_smul {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνx : ν x ∈ g.orthogonalNormalSpace I f x) :
    g.scalarSecondFundamentalForm I cov f (φ • ν) x =
      φ x • g.scalarSecondFundamentalForm I cov f ν x := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  ext v w
  simp only [scalarSecondFundamentalForm_apply,
    cov.alongMap_smul f ν φ hφ (mdifferentiableAt_sectionCoord f ν hν hb), add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    mem_orthogonalNormalSpace_iff.1 hνx w, smul_zero, add_zero]

/-- The scalar second fundamental form of a normal field is symmetric, for a Levi-Civita connection.
The induced form may be degenerate. -/
theorem scalarSecondFundamentalForm_comm [CompleteSpace E] [IsManifold I 2 M]
    (hcov : g.IsLeviCivitaConnection cov) (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) (v w : TangentSpace I x) :
    g.scalarSecondFundamentalForm I cov f ν x v w =
      g.scalarSecondFundamentalForm I cov f ν x w v :=
  hcov.apply_alongMap_mfderiv_comm hk hf
    (mdifferentiableAt_sectionCoord f ν hν
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)))
    (hνn.mono fun _ ↦ mem_orthogonalNormalSpace_iff.1) v w

end Scalar

/-! ### Regularity -/

section Regularity

variable [T2Space N] {n : ℕ∞ω} [ENat.LEInfty n]
  [ContMDiffCovariantDerivative cov n]

/-- **Regularity of the normal connection.** For a `C^{n+1}` field `ν` along `f` and a `C^n` vector
field `X`, the field `∇^⊥_X ν` is `C^n` at a point where the induced form is strong, for a metric
and a covariant derivative of class `C^n`. -/
theorem contMDiffAt_normalConnection_apply [IsManifold I 1 M] (hnk : n ≤ k)
    (hx : (g.inducedFormL I f x).IsInvertible) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent (n + 1) (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y} (hX : CMDiffAt n (T% X) x) :
    ContMDiffAt I J.tangent n
      (fun y ↦ TotalSpace.mk' F (f y) (g.normalConnection I cov f ν y (X y))) x := by
  have hf : ContMDiffAt I J (n + 1) f x := (contMDiffAt_proj (TangentSpace J)).comp x hν
  simpa only [normalConnection_apply] using
    contMDiffAt_normalPart_apply hf hnk le_rfl hx (cov.contMDiffAt_alongMap_apply hν hX)

/-- **Regularity of the shape operator.** For a `C^{n+1}` field `ν` along `f` and a `C^n` vector
field `X`, the vector field `S_ν X` is `C^n` at a point where the induced form is strong, for a
metric and a covariant derivative of class `C^n`. -/
theorem contMDiffAt_shapeOperator_apply [IsManifold I 1 M] (hnk : n ≤ k)
    (hx : (g.inducedFormL I f x).IsInvertible) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent (n + 1) (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y} (hX : CMDiffAt n (T% X) x) :
    CMDiffAt n (T% fun y ↦ g.shapeOperator I cov f ν y (X y)) x := by
  have hf : ContMDiffAt I J (n + 1) f x := (contMDiffAt_proj (TangentSpace J)).comp x hν
  -- The sign is taken in the field `∇_X ν` along `f`, so the tangent bundle of `M` need not be
  -- `C^n`.
  have hW := (contMDiffAt_const (c := (-1 : ℝ))).smul_totalSpace
    (cov.contMDiffAt_alongMap_apply hν hX)
  simpa only [shapeOperator_apply, neg_one_smul, map_neg] using
    contMDiffAt_tangentialPart_apply hf hnk le_rfl hx hW

/-- **Regularity of the second fundamental form.** For a `C^{n+2}` map, a `C^n` vector field `X` and
a `C^{n+1}` vector field `Y`, the field `B (X, Y)` along `f` is `C^n` at a point where the induced
form is strong, for a metric and a covariant derivative of class `C^n`. -/
theorem contMDiffAt_secondFundamentalForm_apply [IsManifold I 2 M] (hnk : n ≤ k)
    (hf : ContMDiffAt I J (n + 1 + 1) f x) (hx : (g.inducedFormL I f x).IsInvertible)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiffAt n (T% X) x) (hY : CMDiffAt (n + 1) (T% Y) x) :
    ContMDiffAt I J.tangent n (fun y ↦ TotalSpace.mk' F (f y)
      (g.secondFundamentalForm I cov f y (X y) (Y y))) x := by
  have hdf : ContMDiffAt I J.tangent (n + 1)
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Y y))) x := by
    simpa only [id_eq] using hf.mfderiv_apply_sectionAlong (b := id) hY le_rfl
  have h2 : (2 : ℕ∞ω) ≤ n + 1 + 1 := by
    rw [← one_add_one_eq_two]; gcongr; exact le_add_self
  have hY1 : ∀ᶠ y in 𝓝 x, MDiffAt (T% Y) y :=
    (hY.of_le le_add_self).eventually_mdifferentiableAt one_ne_zero
  refine (contMDiffAt_normalConnection_apply (cov := cov) hnk hx hdf hX).congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 (hf.of_le h2),
    eventually_isInvertible_inducedFormL (hf.of_le (le_add_self)) hx, hY1] with y hfy hxy hYy
  rw [secondFundamentalForm_apply hfy hxy hYy, normalConnection_apply]

end Regularity

section Differentiability

variable [T2Space N] [IsManifold I 1 M] {n : ℕ∞ω} [ENat.LEInfty n]
  [ContMDiffCovariantDerivative cov n]

/-- The field `∇^⊥_X ν` along `f` is differentiable at `x` for a field `ν` along `f` which is `C²`
at `x` and a vector field `X` which is differentiable at `x`, if the induced form is strong there,
for a metric of class at least `C¹` and a covariant derivative of class `C^n`, `1 ≤ n`. -/
theorem mdifferentiableAt_normalConnection_apply (hn : 1 ≤ n) (hk : k ≠ 0)
    (hx : (g.inducedFormL I f x).IsInvertible) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) :
    MDifferentiableAt I J.tangent
      (fun y ↦ TotalSpace.mk' F (f y) (g.normalConnection I cov f ν y (X y))) x := by
  have hf : ContMDiffAt I J 2 f x := (contMDiffAt_proj (TangentSpace J)).comp x hν
  simpa only [normalConnection_apply] using
    mdifferentiableAt_normalPart_apply hk hf hx (cov.mdifferentiableAt_alongMap_apply hn hν hX)

/-- The vector field `S_ν X` is differentiable at `x` for a field `ν` along `f` which is `C²` at `x`
and a vector field `X` which is differentiable at `x`, if the induced form is strong there, for a
metric of class at least `C¹` and a covariant derivative of class `C^n`, `1 ≤ n`. -/
theorem mdifferentiableAt_shapeOperator_apply (hn : 1 ≤ n) (hk : k ≠ 0)
    (hx : (g.inducedFormL I f x).IsInvertible) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) :
    MDiffAt (T% fun y ↦ g.shapeOperator I cov f ν y (X y)) x := by
  have hf : ContMDiffAt I J 2 f x := (contMDiffAt_proj (TangentSpace J)).comp x hν
  simpa only [shapeOperator_apply, Pi.neg_apply] using mdifferentiableAt_neg_section
    (mdifferentiableAt_tangentialPart_apply hk hf hx
      (cov.mdifferentiableAt_alongMap_apply hn hν hX))

end Differentiability

/-- The field `B (X, Y)` along a map which is `C³` at `x` is differentiable at `x` if the induced
form is strong there, for a metric and a covariant derivative of class `C¹` and vector fields `X` of
class `C¹` and `Y` of class `C²` at `x`. -/
theorem mdifferentiableAt_secondFundamentalForm_apply [T2Space N] [IsManifold I 2 M]
    [ContMDiffCovariantDerivative cov 1] (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hx : (g.inducedFormL I f x).IsInvertible) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiffAt 1 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) :
    MDifferentiableAt I J.tangent
      (fun y ↦ TotalSpace.mk' F (f y) (g.secondFundamentalForm I cov f y (X y) (Y y))) x :=
  (contMDiffAt_secondFundamentalForm_apply (n := 1) (ENat.one_le_iff_ne_zero_withTop.2 hk)
    (hf.of_le (by norm_num)) hx hX (hY.of_le one_add_one_eq_two.le)).mdifferentiableAt one_ne_zero

end TauCeti.Manifold.ContMDiffNondegenerateMetric
