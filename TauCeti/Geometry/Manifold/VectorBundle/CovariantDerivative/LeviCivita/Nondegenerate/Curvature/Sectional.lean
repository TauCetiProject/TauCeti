/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.LocalIsometry
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal
public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Symmetry
import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu
import TauCeti.LinearAlgebra.BilinearMap.Gram.Nondegenerate.Basic
import TauCeti.LinearAlgebra.BilinearMap.Gram.Nondegenerate.Plane

/-!
# Sectional curvature of nondegenerate planes

Let `g` be a nondegenerate metric of any signature on a manifold `M`, and let `∇` be a `C¹`
connection on its tangent bundle. The sectional curvature of the plane spanned by `u, v ∈ T_x M` is

`K(u, v) = g(R(u, v)v, u) / (g(u, u) g(v, v) - g(u, v)²)`.

The denominator is nonzero exactly when `u` and `v` span a plane on which `g` is nondegenerate. It
is negative when `g` is indefinite on the plane, so it cannot be left out for orthogonal unit
vectors: on such a plane `g(R(u, v)v, u)` is `-K`. If `∇` is compatible with `g`, then `K(u, v)`
depends only on the plane.

The sectional curvatures of the nondegenerate planes determine the curvature tensor of a
torsion-free connection compatible with `g`; the algebraic statement is
`LinearMap.eq_of_apply_self_eq_of_gramDet_pair_ne_zero`. This file proves the case of constant
curvature: for such a connection, all nondegenerate planes at `x` have sectional curvature `κ`
exactly when

`R(u, v)w = κ (g(v, w) u - g(u, w) v)`

there, and then `Ric = (d - 1) κ g` in dimension `d`. No hypothesis on the dimension is needed: for
`d ≤ 1` there are no planes and both sides of the equation vanish. The formula `S = d (d - 1) κ`
holds at a point of constant sectional curvature `κ` for every `C¹` connection.

The metric is of class `C^k`. The dependence on the plane only, the formula for the curvature tensor
of constant curvature and the formula for `Ric` use the compatibility of `∇` with `g`, and assume
`2 ≤ k`. The results on local isometries are for smooth metrics and their Levi-Civita connections.
The other results hold for every `k`; the agreement with the Riemannian sectional curvature is for a
Riemannian metric of class `C^2` and a connection compatible with it.

For a positive-definite metric this is `CovariantDerivative.sectionalCurvature`.

## Main definitions

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `sectionalCurvature`: the quotient above, equal to `0` when the denominator vanishes.
* `HasSectionalCurvatureAt`: all nondegenerate planes at a point have a given sectional curvature.
* `HasConstantSectionalCurvature`: the same at all points, with one constant.

## Main results

* `IsMetricCompatible.sectionalCurvature_eq_of_span_eq`: the sectional curvature depends only on the
  plane.
* `IsMetricCompatible.hasSectionalCurvatureAt_iff_curvatureTensor_eq_smul_apply_sub`: the
  characterization of constant curvature at a point by the curvature tensor, and
  `IsMetricCompatible.hasConstantSectionalCurvature_iff_curvatureTensor_eq_smul_apply_sub` on the
  whole manifold.
* `IsMetricCompatible.hasSectionalCurvatureAt_zero_iff`,
  `IsMetricCompatible.hasConstantSectionalCurvature_zero_iff`: sectional curvature `0` means that
  the curvature tensor vanishes, at a point and on the whole manifold.
* `HasSectionalCurvatureAt.ricciTensor_eq`, `HasSectionalCurvatureAt.scalarCurvature_eq`: the Ricci
  tensor and the scalar curvature of constant curvature.
* `sectionalCurvature_eq_of_apply_eq_inner`, `hasSectionalCurvatureAt_iff_of_apply_eq_inner`,
  `hasConstantSectionalCurvature_iff_of_apply_eq_inner`: agreement with the Riemannian sectional
  curvature.
* `sectionalCurvature_rescale`: for the same connection, `f g` has sectional curvature `K / f`.
* `hasSectionalCurvatureAt_rescale_iff`, `hasConstantSectionalCurvature_rescale_const_iff`: `f g`
  has sectional curvature `κ` at `x` exactly when `g` has sectional curvature `f(x) κ` there, and
  the same for constant curvature and a constant factor.
* `IsLocalIsometry.sectionalCurvature_mfderiv`, `IsLocalIsometry.hasConstantSectionalCurvature_iff`:
  naturality under local isometries.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3.
* J. Barzen, F. Leymann, *Mathematics of Spacetime: A Guided Tour Through The Underlying
  Differential Topology and Differential Geometry*,
  [arXiv:2606.02616](https://arxiv.org/abs/2606.02616), Theorem 8, for constant curvature.
-/

public section

open Bundle Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

section Basic

variable [CovariantDerivative.ContMDiffCovariantDerivative cov 1]

/-- The **sectional curvature** `K(u, v) = g(R(u, v)v, u) / (g(u, u) g(v, v) - g(u, v)²)` of a
`C¹` connection on the tangent bundle with respect to a nondegenerate metric `g`. Its geometric
use is on vectors that span a plane on which `g` is nondegenerate; on other pairs it is `0`. -/
def sectionalCurvature (x : M) (u v : TangentSpace I x) : ℝ :=
  g x (cov.curvatureTensor x u v v) u / (g x).toBilinForm.gramDet ![u, v]

/-- The sectional curvature with the Gram determinant of the pair in the denominator. -/
theorem sectionalCurvature_def (x : M) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x u v =
      g x (cov.curvatureTensor x u v v) u / (g x).toBilinForm.gramDet ![u, v] := (rfl)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The Gram determinant of a pair for the metric, `g(u, u) g(v, v) - g(u, v)²`. -/
theorem gramDet_toBilinForm_pair (x : M) (u v : TangentSpace I x) :
    (g x).toBilinForm.gramDet ![u, v] = g x u u * g x v v - g x u v ^ 2 := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using (g.symm x).gramDet_pair u v

/-- The defining quotient of the sectional curvature. -/
theorem sectionalCurvature_apply (x : M) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x u v =
      g x (cov.curvatureTensor x u v v) u / (g x u u * g x v v - g x u v ^ 2) := by
  rw [sectionalCurvature_def, gramDet_toBilinForm_pair]

/-- The sectional curvature is `0` on the pairs with zero Gram determinant, which do not span a
nondegenerate plane. -/
theorem sectionalCurvature_of_gramDet_eq_zero {x : M} {u v : TangentSpace I x}
    (h : (g x).toBilinForm.gramDet ![u, v] = 0) : g.sectionalCurvature cov x u v = 0 := by
  rw [sectionalCurvature_def, h, div_zero]

/-- On a pair that spans a nondegenerate plane, the curvature `g(R(u, v)v, u)` is the sectional
curvature times the Gram determinant. -/
theorem sectionalCurvature_mul_gramDet {x : M} {u v : TangentSpace I x}
    (h : (g x).toBilinForm.gramDet ![u, v] ≠ 0) :
    g.sectionalCurvature cov x u v * (g x).toBilinForm.gramDet ![u, v] =
      g x (cov.curvatureTensor x u v v) u := by
  rw [sectionalCurvature_def, div_mul_cancel₀ _ h]

/-- With respect to the inner product of a Riemannian bundle, the sectional curvature of a
connection is `CovariantDerivative.sectionalCurvature`. -/
theorem sectionalCurvature_eq_of_apply_eq_inner [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov) {x : M}
    (hg : ∀ v w : TangentSpace I x, g x v w = inner ℝ v w) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x u v = cov.sectionalCurvature hcov x u v := by
  rw [sectionalCurvature_apply, cov.sectionalCurvature_apply, Matrix.real_det_gram_fin_two]
  simp only [hg]

/-- Multiplying the metric by a nowhere vanishing function `f`, of either sign, divides the
sectional curvatures of a fixed connection by `f`. For constant `f` the two metrics have the same
Levi-Civita connections. -/
@[simp]
theorem sectionalCurvature_rescale (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    (g.rescale f hf hf0).sectionalCurvature cov x u v = g.sectionalCurvature cov x u v / f x := by
  have hx := hf0 x
  rw [sectionalCurvature_def, sectionalCurvature_def, toBilinForm_rescale,
    LinearMap.BilinForm.gramDet_smul_left, rescale_apply, Fintype.card_fin]
  field_simp
  ring

/-! ### Dependence on the plane -/

section Plane

variable {g cov}

/-- The curvature `g(R(u, v)v, u)` of a connection compatible with the metric is multiplied by
`(a d - b c)²` when the pair is replaced by `(a u + b v, c u + d v)`. -/
private theorem IsMetricCompatible.apply_curvatureTensor_smul_add_smul
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (x : M) (a b c d : ℝ) (u v : TangentSpace I x) :
    g x (cov.curvatureTensor x (a • u + b • v) (c • u + d • v) (c • u + d • v)) (a • u + b • v) =
      (a * d - b * c) ^ 2 * g x (cov.curvatureTensor x u v v) u := by
  have h1 := hcov.apply_curvatureTensor_self_eq_zero hk x u v u
  have h2 := hcov.apply_curvatureTensor_self_eq_zero hk x u v v
  have h3 : g x (cov.curvatureTensor x u v u) v = -g x (cov.curvatureTensor x u v v) u := by
    rw [hcov.apply_curvatureTensor_eq_neg hk, g.apply_comm]
  have hR : cov.curvatureTensor x (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) • cov.curvatureTensor x u v := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cov.curvatureTensor_self, cov.curvatureTensor_antisymm x v u]
    module
  rw [hR]
  simp only [map_add, map_smul, LinearMap.smul_apply, add_apply, smul_apply, smul_eq_mul, h1, h2,
    h3]
  ring

/-- The sectional curvature of a connection compatible with the metric does not change when the pair
is replaced by another basis of the plane. -/
theorem IsMetricCompatible.sectionalCurvature_smul_add_smul (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (x : M) {a b c d : ℝ} (h : a * d - b * c ≠ 0) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x (a • u + b • v) (c • u + d • v) =
      g.sectionalCurvature cov x u v := by
  rw [sectionalCurvature_def, sectionalCurvature_def,
    LinearMap.BilinForm.gramDet_pair_smul_add_smul, hcov.apply_curvatureTensor_smul_add_smul hk,
    mul_div_mul_left _ _ (pow_ne_zero 2 h)]

/-- **The sectional curvature depends only on the plane.** If two pairs of vectors have the same
span, then they have the same sectional curvature, for a connection compatible with the metric. -/
theorem IsMetricCompatible.sectionalCurvature_eq_of_span_eq (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) {x : M} {u v u' v' : TangentSpace I x}
    (h : Submodule.span ℝ {u', v'} = Submodule.span ℝ {u, v}) :
    g.sectionalCurvature cov x u' v' = g.sectionalCurvature cov x u v := by
  have h0 : (g x).toBilinForm.gramDet ![u', v'] = 0 ↔ (g x).toBilinForm.gramDet ![u, v] = 0 :=
    LinearMap.BilinForm.gramDet_eq_zero_iff_of_span_eq (S := ℝ) <| by
      rwa [Matrix.range_cons_cons_empty, Matrix.range_cons_cons_empty]
  by_cases hG : (g x).toBilinForm.gramDet ![u, v] = 0
  · rw [g.sectionalCurvature_of_gramDet_eq_zero cov hG,
      g.sectionalCurvature_of_gramDet_eq_zero cov (h0.2 hG)]
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1
    (h ▸ Submodule.subset_span (by simp) : u' ∈ Submodule.span ℝ {u, v})
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1
    (h ▸ Submodule.subset_span (by simp) : v' ∈ Submodule.span ℝ {u, v})
  refine hcov.sectionalCurvature_smul_add_smul hk x (fun hdet ↦ hG (h0.1 ?_)) u v
  rw [LinearMap.BilinForm.gramDet_pair_smul_add_smul, hdet, zero_pow two_ne_zero, zero_mul]

/-- The sectional curvature is symmetric in the two vectors. -/
theorem IsMetricCompatible.sectionalCurvature_comm (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k)
    (x : M) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x u v = g.sectionalCurvature cov x v u :=
  hcov.sectionalCurvature_eq_of_span_eq hk (by rw [Set.pair_comm])

end Plane

/-! ### Constant curvature at a point -/

/-- A connection has **sectional curvature `κ` at `x`** with respect to a nondegenerate metric when
every plane of `T_x M` on which the metric is nondegenerate has sectional curvature `κ`. -/
def HasSectionalCurvatureAt (x : M) (κ : ℝ) : Prop :=
  ∀ u v : TangentSpace I x, (g x).toBilinForm.gramDet ![u, v] ≠ 0 →
    g.sectionalCurvature cov x u v = κ

theorem hasSectionalCurvatureAt_def (x : M) (κ : ℝ) :
    g.HasSectionalCurvatureAt cov x κ ↔ ∀ u v : TangentSpace I x,
      (g x).toBilinForm.gramDet ![u, v] ≠ 0 → g.sectionalCurvature cov x u v = κ := Iff.rfl

/-- In dimension at most one there are no nondegenerate planes, so every real number is a sectional
curvature at every point. -/
theorem hasSectionalCurvatureAt_of_finrank_le_one (x : M) (κ : ℝ) (hd : finrank ℝ E ≤ 1) :
    g.HasSectionalCurvatureAt cov x κ := fun u v huv ↦ by
  have hli := (LinearMap.BilinForm.gramDet_pair_ne_zero_iff.1 huv).1.fintype_card_le_finrank
  have hd' : finrank ℝ (TangentSpace I x) ≤ 1 := (finrank_tangentSpace x).trans_le hd
  rw [Fintype.card_fin] at hli
  omega

/-- A connection has **constant sectional curvature `κ`** with respect to a nondegenerate metric
when it has sectional curvature `κ` at every point. -/
def HasConstantSectionalCurvature (κ : ℝ) : Prop :=
  ∀ x : M, g.HasSectionalCurvatureAt cov x κ

theorem hasConstantSectionalCurvature_def (κ : ℝ) :
    g.HasConstantSectionalCurvature cov κ ↔ ∀ x : M, g.HasSectionalCurvatureAt cov x κ := Iff.rfl

/-- For a fixed connection, the metric `f g` has sectional curvature `κ` at `x` exactly when `g` has
sectional curvature `f(x) κ` there. -/
@[simp]
theorem hasSectionalCurvatureAt_rescale_iff (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf0 : ∀ x, f x ≠ 0) (x : M) (κ : ℝ) :
    (g.rescale f hf hf0).HasSectionalCurvatureAt cov x κ ↔
      g.HasSectionalCurvatureAt cov x (f x * κ) := by
  simp only [hasSectionalCurvatureAt_def, toBilinForm_rescale,
    LinearMap.BilinForm.gramDet_smul_left, mul_ne_zero_iff_left (pow_ne_zero _ (hf0 x)),
    sectionalCurvature_rescale, div_eq_iff (hf0 x), mul_comm κ]

/-- For a fixed connection and a nonzero constant `c`, the metric `c g` has constant sectional
curvature `κ` exactly when `g` has constant sectional curvature `c κ`. -/
@[simp]
theorem hasConstantSectionalCurvature_rescale_const_iff {c : ℝ} (hc : c ≠ 0) (κ : ℝ) :
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).HasConstantSectionalCurvature cov κ ↔
      g.HasConstantSectionalCurvature cov (c * κ) := by
  simp only [hasConstantSectionalCurvature_def, hasSectionalCurvatureAt_rescale_iff]

variable {g cov}

/-- At a point of sectional curvature `κ`, a pair that spans a nondegenerate plane has sectional
curvature `κ`. -/
theorem HasSectionalCurvatureAt.sectionalCurvature_eq {x : M} {κ : ℝ}
    (h : g.HasSectionalCurvatureAt cov x κ) (u v : TangentSpace I x)
    (huv : (g x).toBilinForm.gramDet ![u, v] ≠ 0) : g.sectionalCurvature cov x u v = κ :=
  h u v huv

/-- A connection with constant sectional curvature `κ` has sectional curvature `κ` at each point. -/
theorem HasConstantSectionalCurvature.hasSectionalCurvatureAt {κ : ℝ}
    (h : g.HasConstantSectionalCurvature cov κ) (x : M) : g.HasSectionalCurvatureAt cov x κ :=
  h x

/-- In dimension at least two, the common sectional curvature of the nondegenerate planes at a point
is unique. -/
theorem HasSectionalCurvatureAt.eq_of_one_lt_finrank {x : M} {κ κ' : ℝ}
    (h : g.HasSectionalCurvatureAt cov x κ) (h' : g.HasSectionalCurvatureAt cov x κ')
    (hd : 1 < finrank ℝ E) : κ = κ' := by
  have hd' : 1 < finrank ℝ (TangentSpace I x) := hd.trans_eq (finrank_tangentSpace x).symm
  have : Nontrivial (TangentSpace I x) := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace I x)
  obtain ⟨v, huv⟩ := exists_linearIndependent_pair_of_one_lt_finrank hd' hu
  obtain ⟨a, b, hab⟩ := LinearMap.BilinForm.exists_gramDet_pair_ne_zero (g.nondegenerate x).1 huv
  exact (h a b hab).symm.trans (h' a b hab)

/-- With respect to the inner product of a Riemannian bundle, a connection has sectional curvature
`κ` at a point exactly when it has in the sense of `CovariantDerivative.HasSectionalCurvatureAt`:
every plane is nondegenerate. -/
theorem hasSectionalCurvatureAt_iff_of_apply_eq_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov) {x : M}
    (hg : ∀ v w : TangentSpace I x, g x v w = inner ℝ v w) (κ : ℝ) :
    g.HasSectionalCurvatureAt cov x κ ↔ cov.HasSectionalCurvatureAt hcov x κ := by
  rw [hasSectionalCurvatureAt_def, cov.hasSectionalCurvatureAt_iff]
  refine forall₂_congr fun u v ↦ ?_
  have hG : (g x).toBilinForm.gramDet ![u, v] = (Matrix.gram ℝ ![u, v]).det := by
    rw [gramDet_toBilinForm_pair, Matrix.real_det_gram_fin_two, hg, hg, hg]
  rw [hG, Matrix.det_gram_ne_zero_iff_linearIndependent,
    g.sectionalCurvature_eq_of_apply_eq_inner cov hcov hg]

/-- With respect to the inner product of a Riemannian bundle, a connection has constant sectional
curvature `κ` exactly when it has in the sense of
`CovariantDerivative.HasConstantSectionalCurvature`. -/
theorem hasConstantSectionalCurvature_iff_of_apply_eq_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (hg : ∀ (x : M) (v w : TangentSpace I x), g x v w = inner ℝ v w) (κ : ℝ) :
    g.HasConstantSectionalCurvature cov κ ↔ cov.HasConstantSectionalCurvature hcov κ := by
  rw [hasConstantSectionalCurvature_def, cov.hasConstantSectionalCurvature_iff]
  exact forall_congr' fun x ↦ hasSectionalCurvatureAt_iff_of_apply_eq_inner hcov (hg x) κ

/-- If `R(u, v)w = κ (g(v, w) u - g(u, w) v)` at a point, then the sectional curvature there is
`κ`. -/
theorem hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_apply_sub {x : M} {κ : ℝ}
    (h : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)) :
    g.HasSectionalCurvatureAt cov x κ := fun u v huv ↦ by
  rw [sectionalCurvature_def, div_eq_iff huv, h, gramDet_toBilinForm_pair]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  rw [g.apply_comm x v u]
  ring

/-- If `R(u, v)w = κ (g(v, w) u - g(u, w) v)` at every point, then the connection has constant
sectional curvature `κ`. -/
theorem hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_apply_sub {κ : ℝ}
    (h : ∀ (x : M) (u v w : TangentSpace I x),
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)) :
    g.HasConstantSectionalCurvature cov κ := fun x ↦
  hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_apply_sub (h x)

/-- **Constant curvature determines the curvature tensor.** If all planes at `x` on which the metric
is nondegenerate have sectional curvature `κ`, then `R(u, v)w = κ (g(v, w) u - g(u, w) v)` there,
for a torsion-free connection compatible with the metric. -/
theorem HasSectionalCurvatureAt.curvatureTensor_eq_smul_apply_sub {x : M} {κ : ℝ}
    (h : g.HasSectionalCurvatureAt cov x κ) (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k)
    (ht : cov.torsion = 0) (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v) := by
  set G := (g x).toBilinForm with hG
  have hGs : G.IsSymm := g.symm x
  have hκG : LinearMap.BilinForm.IsSymm ((κ / 2) • G) := ⟨fun a b ↦ by
    simp only [LinearMap.smul_apply, hGs.eq a b]⟩
  -- The lowered curvature tensor `(u, v, w, z) ↦ g(R(u, v)w, z)`.
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ := (cov.curvatureTensor x).compr₂ (LinearMap.compRight ℝ G)
  have hT (a b c d : TangentSpace I x) : T a b c d = g x (cov.curvatureTensor x a b c) d := by
    simp only [T, LinearMap.compr₂_apply, LinearMap.compRight_apply,
      LinearMap.comp_apply, hG, ContinuousLinearMap.toBilinForm_apply]
  have key : T = LinearMap.BilinForm.kulkarniNomizu ((κ / 2) • G) G := by
    refine LinearMap.eq_of_apply_self_eq_of_gramDet_pair_ne_zero (by norm_num)
      (g.nondegenerate x).1 (fun a b c d ↦ ?_) (fun a b c d ↦ ?_) (fun a b c d ↦ ?_)
      (LinearMap.BilinForm.kulkarniNomizu_antisymm_first _ _)
      (LinearMap.BilinForm.kulkarniNomizu_antisymm_last _ _)
      (LinearMap.BilinForm.IsSymm.kulkarniNomizu_cyclic_eq_zero hκG hGs) fun a b hd ↦ ?_
    · rw [hT, hT, cov.curvatureTensor_antisymm x a b, LinearMap.neg_apply, map_neg, neg_apply]
    · rw [hT, hT, hcov.apply_curvatureTensor_eq_neg hk, g.apply_comm]
    · simpa only [hT, map_add, add_apply, map_zero, zero_apply] using
        congrArg (fun q ↦ g x q d) (cov.curvatureTensor_cyclic_eq_zero ht x a b c)
    · have h1 := g.sectionalCurvature_mul_gramDet cov hd
      rw [h a b hd, hGs.gramDet_pair] at h1
      rw [hT, ← h1, LinearMap.BilinForm.kulkarniNomizu_apply]
      simp only [LinearMap.smul_apply, smul_eq_mul, hGs.eq b a]
      ring
  refine sub_eq_zero.1 ((g.nondegenerate x).1 _ fun z ↦ ?_)
  have hz := congrArg (fun S ↦ S u v w z) key
  simp only [hT, LinearMap.BilinForm.kulkarniNomizu_apply, LinearMap.smul_apply, smul_eq_mul, hG,
    ContinuousLinearMap.toBilinForm_apply] at hz
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, hz]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  ring

/-- **Constant curvature.** For a torsion-free connection compatible with a nondegenerate metric,
all nondegenerate planes at `x` have sectional curvature `κ` exactly when `R(u, v)w = κ (g(v, w) u -
g(u, w) v)` at `x`. -/
theorem IsMetricCompatible.hasSectionalCurvatureAt_iff_curvatureTensor_eq_smul_apply_sub
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0) {x : M} {κ : ℝ} :
    g.HasSectionalCurvatureAt cov x κ ↔ ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v) :=
  ⟨fun h ↦ h.curvatureTensor_eq_smul_apply_sub hcov hk ht,
    hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_apply_sub⟩

/-- A torsion-free connection compatible with a nondegenerate metric has constant sectional
curvature `κ` exactly when `R(u, v)w = κ (g(v, w) u - g(u, w) v)` at every point. -/
theorem IsMetricCompatible.hasConstantSectionalCurvature_iff_curvatureTensor_eq_smul_apply_sub
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0) {κ : ℝ} :
    g.HasConstantSectionalCurvature cov κ ↔ ∀ (x : M) (u v w : TangentSpace I x),
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v) :=
  ⟨fun h x ↦ (h x).curvatureTensor_eq_smul_apply_sub hcov hk ht,
    hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_apply_sub⟩

/-- For a torsion-free connection compatible with a nondegenerate metric, all nondegenerate planes
at `x` have sectional curvature `0` exactly when the curvature tensor vanishes at `x`. -/
theorem IsMetricCompatible.hasSectionalCurvatureAt_zero_iff
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0) {x : M} :
    g.HasSectionalCurvatureAt cov x 0 ↔ cov.curvatureTensor x = 0 := by
  rw [hcov.hasSectionalCurvatureAt_iff_curvatureTensor_eq_smul_apply_sub hk ht]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u v w
    simp [h]
  · simp [h]

/-- A torsion-free connection compatible with a nondegenerate metric has constant sectional
curvature `0` exactly when it is flat. -/
theorem IsMetricCompatible.hasConstantSectionalCurvature_zero_iff
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0) :
    g.HasConstantSectionalCurvature cov 0 ↔ ∀ x, cov.curvatureTensor x = 0 :=
  (g.hasConstantSectionalCurvature_def cov 0).trans <|
    forall_congr' fun _ ↦ hcov.hasSectionalCurvatureAt_zero_iff hk ht

/-- At a point of constant sectional curvature `κ`, the Ricci tensor is `(d - 1) κ g`, for a
torsion-free connection compatible with the metric. -/
theorem HasSectionalCurvatureAt.ricciTensor_eq {x : M} {κ : ℝ}
    (h : g.HasSectionalCurvatureAt cov x κ) (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k)
    (ht : cov.torsion = 0) :
    cov.ricciTensor x = ((finrank ℝ E - 1 : ℝ) * κ) • (g x).toBilinForm :=
  g.ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub
    (h.curvatureTensor_eq_smul_apply_sub hcov hk ht)

/-- At a point of constant sectional curvature `κ`, the scalar curvature is `d (d - 1) κ`. The
connection need not be torsion-free or compatible with the metric: in a `g`-orthogonal basis `e` the
scalar curvature is the sum of `K(e_j, e_i)` over all ordered pairs `j ≠ i`. -/
theorem HasSectionalCurvatureAt.scalarCurvature_eq {x : M} {κ : ℝ}
    (h : g.HasSectionalCurvatureAt cov x κ) :
    g.scalarCurvature cov x = finrank ℝ E * (finrank ℝ E - 1) * κ := by
  classical
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 (g.symm x))
  have hne (i) : g x (b i) (b i) ≠ 0 :=
    hb.not_isOrtho_basis_self_of_separatingLeft (g.nondegenerate x).1 i
  have htr (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
      LinearMap.trace ℝ (TangentSpace I x) A = ∑ j, g x (A (b j)) (b j) / g x (b j) (b j) := by
    rw [← (g x).toBilinForm.traceOf_eq_trace (g.nondegenerate x)
      (C := (g x).toBilinForm ∘ₗ A) fun _ _ ↦ by rw [LinearMap.comp_apply],
      LinearMap.BilinForm.traceOf_eq_sum_inv_smul _ _ _ b hb]
    simp [inv_mul_eq_div]
  have hterm (i j) : g x (cov.curvatureTensor x (b j) (b i) (b i)) (b j) / g x (b j) (b j) /
      g x (b i) (b i) = κ - if j = i then κ else 0 := by
    split_ifs with hij
    · simp [hij, cov.curvatureTensor_self]
    · have h0 : g x (b j) (b i) = 0 := LinearMap.isOrthoᵢ_def.1 hb j i hij
      have hG : (g x).toBilinForm.gramDet ![b j, b i] = g x (b j) (b j) * g x (b i) (b i) := by
        rw [gramDet_toBilinForm_pair, h0, zero_pow two_ne_zero, sub_zero]
      rw [div_div, ← hG, ← sectionalCurvature_def, sub_zero]
      exact h _ _ (hG ▸ mul_ne_zero (hne j) (hne i))
  rw [g.scalarCurvature_eq_sum_div cov x b hb]
  simp only [CovariantDerivative.ricciTensor_apply, htr, LinearMap.flip_apply, Finset.sum_div,
    hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, finrank_tangentSpace,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

end Basic

/-! ### Naturality under local isometries -/

namespace IsLocalIsometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- A local isometry of nondegenerate metrics preserves the Gram determinants of pairs. -/
theorem gramDet_toBilinForm_pair_mfderiv (hf : g.IsLocalIsometry g' f) (x : M)
    (u v : TangentSpace I x) :
    (g' (f x)).toBilinForm.gramDet ![mfderiv I J f x u, mfderiv I J f x v] =
      (g x).toBilinForm.gramDet ![u, v] := by
  simp only [gramDet_toBilinForm_pair, hf.apply_mfderiv]

variable {cov} [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  [T2Space N] {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov' ∞]

/-- **Naturality of the sectional curvature under local isometries** of nondegenerate metrics:
`K'(df_x u, df_x v) = K(u, v)`. -/
theorem sectionalCurvature_mfderiv (hf : g.IsLocalIsometry g' f) (h : g.IsLeviCivitaConnection cov)
    (h' : g'.IsLeviCivitaConnection cov') (x : M) (u v : TangentSpace I x) :
    g'.sectionalCurvature cov' (f x) (mfderiv I J f x u) (mfderiv I J f x v) =
      g.sectionalCurvature cov x u v := by
  rw [sectionalCurvature_def, sectionalCurvature_def, hf.gramDet_toBilinForm_pair_mfderiv,
    ← hf.mfderiv_curvatureTensor h h', hf.apply_mfderiv]

/-- A local isometry of nondegenerate metrics preserves and reflects constancy of the sectional
curvature at a point. -/
theorem hasSectionalCurvatureAt_map_iff (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov') (x : M) (κ : ℝ) :
    g'.HasSectionalCurvatureAt cov' (f x) κ ↔ g.HasSectionalCurvatureAt cov x κ := by
  simp only [hasSectionalCurvatureAt_def, (hf.isInvertible_mfderiv x).surjective.forall,
    hf.gramDet_toBilinForm_pair_mfderiv, hf.sectionalCurvature_mfderiv h h']

/-- Under a surjective local isometry of nondegenerate metrics, such as an isometry or a covering,
the two metrics have the same constant sectional curvatures. -/
theorem hasConstantSectionalCurvature_iff (hf : g.IsLocalIsometry g' f)
    (hsurj : Function.Surjective f) (h : g.IsLeviCivitaConnection cov)
    (h' : g'.IsLeviCivitaConnection cov') (κ : ℝ) :
    g'.HasConstantSectionalCurvature cov' κ ↔ g.HasConstantSectionalCurvature cov κ := by
  simp only [hasConstantSectionalCurvature_def, hsurj.forall,
    hf.hasSectionalCurvatureAt_map_iff h h']

end IsLocalIsometry

end TauCeti.Manifold.ContMDiffNondegenerateMetric
