/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Scalar curvature of a smooth connection

The scalar curvature of a connection on a Riemannian tangent bundle is the metric trace of its
Ricci tensor. The definition is basis-free; in an orthonormal basis it is the sum of the diagonal
Ricci curvatures. In the chart-local frame of a tangent trivialization it is the classical
contraction `gⁱʲ Rᵢⱼ` of the Ricci coefficients against the inverse Gram matrix. Applying it to
the Levi-Civita connection gives the scalar curvature of a Riemannian manifold; for a smooth
metric `g`, `Bundle.ContMDiffRiemannianMetric.scalarCurvature` records it as a function of `g`, so
that several metrics on one manifold can be compared. For a metric `f g` rescaled by a positive
function, `Bundle.ContMDiffRiemannianMetric.scalarCurvature_rescale_eq_sum` computes its scalar
curvature in an orthonormal basis for `g`.

As for `CovariantDerivative.ricciTensor`, the connection need not preserve the metric or be torsion
free. The pointwise formulas do not need the metric to vary smoothly; for a smooth metric, the
chart formula shows that scalar curvature is a smooth function. Compactness and absence of
boundary are not required.

For the convention
`R(w,u)v = κ (⟨u,v⟩ w - ⟨w,v⟩ u)`, the scalar curvature is `n (n - 1) κ` in
real dimension `n`. Consequently, in dimension at least two, a function `κ` for which the curvature
has this form near a point is differentiable there
(`CovariantDerivative.mdifferentiableAt_of_eventually_curvatureTensor_eq_smul_inner_sub`).
Likewise, a function `a` with `Ric = a g` near a point is smooth there, in every dimension
(`CovariantDerivative.contMDiffAt_of_eventually_ricciTensor_eq_smul_inner`).

The definition and convention follow J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed.,
Springer GTM 176 (2018), Chapter 7.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E)
  (V := TangentSpace I)

/-- The scalar curvature of a smooth connection on the tangent bundle, defined as the metric
trace of its Ricci tensor. -/
def scalarCurvature (x : M) : ℝ :=
  LinearMap.BilinMap.metricTrace (cov.ricciTensor x)

/-- Scalar curvature is the metric trace of Ricci curvature. -/
theorem scalarCurvature_apply (x : M) :
    cov.scalarCurvature x = LinearMap.BilinMap.metricTrace (cov.ricciTensor x) :=
  (rfl)

/-- In an orthonormal basis, scalar curvature is the sum of the diagonal Ricci curvatures. -/
theorem scalarCurvature_eq_sum {i : Type*} [Fintype i] (x : M)
    (b : OrthonormalBasis i ℝ (TangentSpace I x)) :
    cov.scalarCurvature x = ∑ j, cov.ricciTensor x (b j) (b j) := by
  rw [scalarCurvature_apply]
  exact LinearMap.BilinMap.metricTrace_eq_sum _ b

open Riemannian.Tensor in
/-- In the chart-local frame `eᵢ` at `a`, scalar curvature is the contraction `gⁱʲ Ric(eᵢ, eⱼ)`
of the Ricci coefficients against the inverse Gram matrix of the frame. This holds at every point
of the chart source; the frame need not be orthonormal. -/
theorem scalarCurvature_eq_sum_chartInvGramMatrix (a : M) {x : M}
    (hx : x ∈ (chartAt H a).source) :
    cov.scalarCurvature x = ∑ i, ∑ j, chartInvGramMatrix (I := I) a x i j *
      cov.ricciTensor x (chartLocalFrame (I := I) a i x) (chartLocalFrame (I := I) a j x) := by
  rw [scalarCurvature_apply, metricTrace_eq_sum_chartInvGramMatrix a hx]
  simp only [smul_eq_mul]

open Riemannian.Tensor in
/-- The scalar curvature of a smooth connection on the tangent bundle is `C^n` when the metric is
`C^n`. Neither metric compatibility nor vanishing torsion is required, so this applies in
particular to the Levi-Civita connection of a smooth metric. -/
theorem contMDiff_scalarCurvature {n : ℕ∞}
    [IsContMDiffRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    ContMDiff I 𝓘(ℝ) n cov.scalarCurvature := by
  have : IsManifold I ((n : ℕ∞ω) + 1) M := .of_le (n := ∞) (by exact_mod_cast le_top)
  intro a
  have hGinv (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ) n (fun x ↦ chartInvGramMatrix (I := I) a x i j)
        (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartInvGramMatrix_entry (I := I) (n := n) a i j
  have hsum : ContMDiffOn I 𝓘(ℝ) n
      (fun x ↦ ∑ i, ∑ j, chartInvGramMatrix (I := I) a x i j *
        cov.ricciTensor x (chartLocalFrame (I := I) a i x) (chartLocalFrame (I := I) a j x))
      (chartAt H a).source :=
    contMDiffOn_finsetSum fun i _ ↦ contMDiffOn_finsetSum fun j _ ↦
      (hGinv i j).mul
        ((cov.contMDiffOn_ricciTensor_chartLocalFrame a i j).of_le (by exact_mod_cast le_top))
  exact (hsum.congr fun x hx ↦ cov.scalarCurvature_eq_sum_chartInvGramMatrix a hx).contMDiffAt
    ((chartAt H a).open_source.mem_nhds (mem_chart_source H a))

/-- The scalar curvature of a smooth connection on the tangent bundle is continuous when the
metric is continuous. -/
theorem continuous_scalarCurvature
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] :
    Continuous cov.scalarCurvature := by
  let : IsContMDiffRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  exact (cov.contMDiff_scalarCurvature (n := 0)).continuous

/-- On a compact manifold with a continuous metric, the scalar curvature of a smooth connection on
the tangent bundle is bounded: `|scalarCurvature| ≤ K` for some `K`. -/
theorem exists_forall_abs_scalarCurvature_le [CompactSpace M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] :
    ∃ K : ℝ, ∀ x, |cov.scalarCurvature x| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    cov.continuous_scalarCurvature.continuousOn
  exact ⟨K, fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hK x (Set.mem_univ x))⟩

/-- On a compact manifold with a smooth metric, the scalar curvature of a smooth connection on the
tangent bundle is bounded below: `-K ≤ scalarCurvature` for some `K ≥ 0`. -/
theorem exists_nonneg_forall_neg_le_scalarCurvature [CompactSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, -K ≤ cov.scalarCurvature x := by
  have : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))
  obtain ⟨C, hC⟩ := cov.exists_forall_abs_scalarCurvature_le
  exact ⟨max C 0, le_max_right C 0, fun x ↦
    neg_le_of_abs_le ((hC x).trans (le_max_left C 0))⟩

/-- In an orthonormal basis, scalar curvature is the double contraction of the curvature
tensor. The inner sum contracts the curvature output against its first argument; the outer sum
contracts the two Ricci arguments. -/
theorem scalarCurvature_eq_sum_inner_curvatureTensor {i : Type*} [Fintype i] (x : M)
    (b : OrthonormalBasis i ℝ (TangentSpace I x)) :
    cov.scalarCurvature x =
      ∑ j, ∑ k, inner ℝ (b k) (curvature x (b k) (b j) (b j)) := by
  rw [scalarCurvature_eq_sum cov x b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact ricciTensor_eq_sum_inner cov x b (b j) (b j)

/-- Vanishing Ricci curvature implies vanishing scalar curvature. -/
theorem scalarCurvature_eq_zero_of_ricciTensor_eq_zero (x : M)
    (h : cov.ricciTensor x = 0) : cov.scalarCurvature x = 0 := by
  rw [scalarCurvature_apply, h, map_zero]

/-- On a manifold modelled on the zero space the scalar curvature vanishes: the Ricci tensor is a
bilinear form on the zero space. -/
theorem scalarCurvature_eq_zero_of_subsingleton [Subsingleton E] (x : M) :
    cov.scalarCurvature x = 0 :=
  have : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
  scalarCurvature_eq_zero_of_ricciTensor_eq_zero cov x (Subsingleton.elim _ _)

/-- A point with zero curvature tensor has zero scalar curvature. -/
theorem scalarCurvature_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : curvature x = 0) : cov.scalarCurvature x = 0 :=
  scalarCurvature_eq_zero_of_ricciTensor_eq_zero cov x
    (ricciTensor_eq_zero_of_curvatureTensor_eq_zero cov x h)

/-- On a base of tangent dimension at most `1`, the scalar curvature of every smooth connection
vanishes. -/
theorem scalarCurvature_eq_zero_of_finrank_le_one (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) ≤ 1) : cov.scalarCurvature x = 0 :=
  cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero x
    (cov.curvatureTensor_eq_zero_of_finrank_le_one x hdim)

/-- If Ricci curvature is a scalar multiple of the metric, scalar curvature is that scalar times
the real dimension. -/
theorem scalarCurvature_eq_of_ricciTensor_eq_smul_inner (x : M) (c : ℝ)
    (h : cov.ricciTensor x = c • innerₗ (TangentSpace I x)) :
    cov.scalarCurvature x = (Module.finrank ℝ (TangentSpace I x) : ℝ) * c := by
  rw [scalarCurvature_apply, h, map_smul, LinearMap.BilinMap.metricTrace_inner]
  simp only [smul_eq_mul]
  ring

/-- **`Ric = a g` forces `a` to be smooth.** If the Ricci tensor is `a g` near `x`, then `a` is
smooth at `x`, in every dimension: it is the scalar curvature divided by the dimension `n` when
`n ≠ 0`, and any function on a zero-dimensional, hence discrete, manifold is smooth. -/
theorem contMDiffAt_of_eventually_ricciTensor_eq_smul_inner
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] {a : M → ℝ} {x : M}
    (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • innerₗ (TangentSpace I y)) :
    ContMDiffAt I 𝓘(ℝ) ∞ a x := by
  by_cases hpos : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hpos
    have : Subsingleton H := I.injective.subsingleton
    have : DiscreteTopology M := ChartedSpace.discreteTopology H M
    exact contMDiff_of_discreteTopology.contMDiffAt
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hpos
  refine ((cov.contMDiff_scalarCurvature (n := ⊤)).div_const
    (Module.finrank ℝ E : ℝ)).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ha] with y hy
  rw [cov.scalarCurvature_eq_of_ricciTensor_eq_smul_inner y (a y) hy,
    TauCeti.finrank_tangentSpace, mul_div_cancel_left₀ _ hn]

/-- Contracting curvature of the form `R(w,u)v = B(u,v)w - B(w,v)u` gives scalar curvature
`(dim - 1) trace(B)`. -/
theorem scalarCurvature_eq_of_curvatureTensor_eq_smul_sub (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (h : ∀ w u v, curvature x w u v = B u v • w - B w v • u) :
    cov.scalarCurvature x =
      (Module.finrank ℝ (TangentSpace I x) - 1 : ℝ) * LinearMap.BilinMap.metricTrace B := by
  rw [scalarCurvature_apply, ricciTensor_eq_of_curvatureTensor_eq_smul_sub cov x B h,
    map_smul]
  simp only [smul_eq_mul]

/-- The scalar curvature of the constant-curvature model
`R(w,u)v = κ (⟨u,v⟩ w - ⟨w,v⟩ u)` is `n (n - 1) κ`. -/
theorem scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub (x : M) (k : ℝ)
    (h : ∀ w u v, curvature x w u v =
      k • (inner ℝ u v • w - inner ℝ w v • u)) :
    cov.scalarCurvature x = (Module.finrank ℝ (TangentSpace I x) : ℝ) *
      (Module.finrank ℝ (TangentSpace I x) - 1) * k := by
  rw [scalarCurvature_apply, cov.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub x k h,
    map_smul, LinearMap.BilinMap.metricTrace_inner]
  simp only [smul_eq_mul]
  ring

/-- In dimension at least two, a function `κ` for which the curvature tensor has the pointwise
constant-curvature form `R(w, u)v = κ(y) (⟨u, v⟩ w - ⟨w, v⟩ u)` at every point `y` near `x` is
differentiable at `x`: near `x` it is the smooth scalar curvature divided by `n (n - 1)`. -/
theorem mdifferentiableAt_of_eventually_curvatureTensor_eq_smul_inner_sub
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : M → ℝ} {x : M}
    (hκ : ∀ᶠ y in 𝓝 x, ∀ (w u v : TangentSpace I y),
      curvature y w u v = κ y • (inner ℝ u v • w - inner ℝ w v • u)) :
    MDifferentiableAt I 𝓘(ℝ) κ x := by
  have hn : ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E - 1)) ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    nlinarith
  refine ((((cov.contMDiff_scalarCurvature (n := ⊤)).div_const ((Module.finrank ℝ E : ℝ) *
    (Module.finrank ℝ E - 1))).mdifferentiable (by simp)) x).congr_of_eventuallyEq ?_
  filter_upwards [hκ] with y hy
  rw [cov.scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub y (κ y) hy, eq_div_iff hn]
  exact mul_comm _ _

end CovariantDerivative

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- The scalar curvature of a smooth Riemannian metric `g`: the scalar curvature of the
Levi-Civita connection of `g`, with `g` as the fibre inner product. -/
def scalarCurvature (x : M) : ℝ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x

/-- The scalar curvature of `g` is that of its Levi-Civita connection, with `g` installed as the
fibre inner product. -/
theorem scalarCurvature_def (x : M) :
    g.scalarCurvature x =
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x :=
  (rfl)

/-- If the installed fibre metric is `g`, the scalar curvature of `g` is that of the Levi-Civita
connection. This transports scalar curvature along an equality of fibre metrics, such as
`toRiemannianMetric_ofLE`, which cannot be rewritten inside the instance-dependent arguments. -/
theorem scalarCurvature_eq_scalarCurvature_leviCivitaConnection
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : RiemannianBundle.g = g.toRiemannianMetric) (x : M) :
    g.scalarCurvature x = (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x := by
  obtain ⟨_⟩ := inst
  subst hg
  rfl

/-- Scalar curvature is the sum of the diagonal Ricci curvatures in any orthonormal basis
for the metric. -/
theorem scalarCurvature_eq_sum_ricciTensor {ι : Type*} [Fintype ι] (x : M)
    (b : letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      OrthonormalBasis ι ℝ (TangentSpace I x)) :
    g.scalarCurvature x = ∑ i, g.ricciTensor x (b i) (b i) := by
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl,
    CovariantDerivative.scalarCurvature_eq_sum _ x b,
    g.ricciTensor_eq_ricciTensor_leviCivitaConnection rfl x]

/-- The scalar curvature of a rescaled metric `f g` at `x`, computed in an orthonormal basis `b` of
`T_x M` for `g`: it is `(f x)⁻¹ ∑ⱼ Ric^(f g)_x (b j) (b j)`, since dividing `b` by `√(f x)` gives a
basis orthonormal for `f g`. -/
theorem scalarCurvature_rescale_eq_sum {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) {x : M} {ι : Type*} [Fintype ι]
    (b : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (g.rescale f hf hf_pos).scalarCurvature x =
      (f x)⁻¹ * ∑ j, (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x) (b j) (b j) := by
  obtain ⟨b', hb'⟩ := g.exists_orthonormalBasis_rescale hf hf_pos b
  have hss : (Real.sqrt (f x))⁻¹ * (Real.sqrt (f x))⁻¹ = (f x)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hf_pos x).le]
  rw [scalarCurvature_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩
  rw [CovariantDerivative.scalarCurvature_eq_sum _ x b', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hb', map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, hss]

/-- The scalar curvature of a smooth Riemannian metric is a smooth function. -/
theorem contMDiff_scalarCurvature : ContMDiff I 𝓘(ℝ) ∞ g.scalarCurvature := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature

/-- The scalar curvature of a smooth Riemannian metric is continuous. -/
theorem continuous_scalarCurvature : Continuous g.scalarCurvature :=
  g.contMDiff_scalarCurvature.continuous

/-- On a manifold modelled on the zero space the scalar curvature of every metric vanishes. -/
theorem scalarCurvature_eq_zero_of_subsingleton [Subsingleton E] (x : M) :
    g.scalarCurvature x = 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact (CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_zero_of_subsingleton x

/-- A lower bound for the scalar curvature on a dense set holds everywhere, by continuity. -/
theorem le_scalarCurvature_of_dense {s : Set M} (hs : Dense s) {c : ℝ}
    (h : ∀ y ∈ s, c ≤ g.scalarCurvature y) (x : M) : c ≤ g.scalarCurvature x :=
  le_on_closure h continuous_const.continuousOn g.continuous_scalarCurvature.continuousOn (hs x)

/-- A value taken by the scalar curvature at every point near `x`, except possibly `x` itself, is
also taken at `x`, by continuity. -/
theorem scalarCurvature_eq_of_eventually_nhdsNE {x : M} [(𝓝[≠] x).NeBot] {c : ℝ}
    (h : ∀ᶠ y in 𝓝[≠] x, g.scalarCurvature y = c) : g.scalarCurvature x = c :=
  ((g.continuous_scalarCurvature.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_const).1 h).self_of_nhds

end Bundle.ContMDiffRiemannianMetric
