/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Otis Chodosh, Giada Franz
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SecondDerivativeTest
import TauCeti.Geometry.Manifold.ContMDiff.Defs

/-!
# The maximum principle for the Laplace–Beltrami operator

On a finite-dimensional Riemannian manifold, this file proves the pointwise sign tests for
the Laplace–Beltrami operator `Δ = div ∘ grad` and contact comparisons at interior points.
The pointwise Hessian second-derivative tests are in
`TauCeti.Geometry.Manifold.Riemannian.Hessian.SecondDerivativeTest`.

At an interior local maximum of a `C²` function, `Δ` is nonpositive; at an interior local
minimum, it is nonnegative. The pointwise sign tests and contact comparisons require only
interiority at the point in question.

On a compact boundaryless manifold, evaluating at a maximum of `u - v` gives the comparison
principle: if `h(x, ·)` is strictly increasing for every `x`, a subsolution
`h(x, u) ≤ Δ u` lies below a supersolution `Δ v ≤ h(x, v)`. In particular a semilinear equation
`Δ u = h(x, u)` with strictly increasing nonlinearity has at most one `C²` solution. This is the
uniqueness mechanism for the curvature equation of conformal metrics on closed surfaces.

Let `K` be compact and let `U ⊆ K` be an open set consisting of manifold-interior points.
If `Δ w > 0` on `U`, the maximum of `w` on `K` is attained on `K \ U`. If `Δ u ≥ 0` on `U`,
applying this to `u + ε • w` and sending `ε` to zero gives the weak maximum principle with a
bound on `K \ U`. The weak minimum principle follows by negation. On a boundaryless manifold
one can take `U = interior K`, and an open set with compact closure has the frontier forms.

The second-derivative test also applies to functions that are only lower semicontinuous,
through smooth barriers. Two `C²` functions `f ≤ g` touching at `x` satisfy `Δ f x ≤ Δ g x`.
Hence, if a lower semicontinuous `μ` has at each point where `μ < m` a `C²` upper barrier
`f ≥ μ`, touching `μ` there, with `Δ f < 0`, then `μ ≥ m` on a compact manifold: at a minimum of
`μ` the constant function touches `f` from below. The main example is the pointwise least value
`μ y` of a family of `C²` functions `q y` on a set `S`, for instance the least eigenvalue of a
field of symmetric bilinear forms, where `q y v = B y v v` and `S` is the unit sphere. Any member
`q · v` of the family attaining the least value at `y` is an upper barrier there, so the maximum
principle only needs `Δ (q · v)` at the minimizing `v`, the unit eigenvectors of the least
eigenvalue, and no differentiability of `μ`, which fails where eigenvalues cross. This is
Hamilton's maximum principle for symmetric tensors, in the form used by Taubes for the Hermitian
part of the curvature of large-parameter Seiberg–Witten solutions.

## Main results

* `TauCeti.Manifold.le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_le` and
  `TauCeti.Manifold.ge_of_laplaceBeltrami_nonpos_of_forall_mem_sdiff_ge` give bounds on `K`
  from bounds on `K \ U`.
* `TauCeti.Manifold.le_of_laplaceBeltrami_nonneg_of_forall_mem_frontier_le` and
  `TauCeti.Manifold.ge_of_laplaceBeltrami_nonpos_of_forall_mem_frontier_ge` give frontier bounds.

* `TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax`,
  `TauCeti.Manifold.laplaceBeltrami_nonneg_of_isLocalMin`: the sign of `Δ` at local extrema.
* `TauCeti.Manifold.hessian_self_le_of_eventuallyLE_of_eq`: a function touching another from
  above has larger diagonal Hessian at contact.
* `TauCeti.Manifold.laplaceBeltrami_add_mul_nonpos_of_isLocalMax`: `Δ f + k Δ g ≤ 0` at a local
  maximum of `f + k g`.
* `TauCeti.Manifold.exists_forall_ge_and_laplaceBeltrami_nonpos`,
  `TauCeti.Manifold.exists_forall_le_and_laplaceBeltrami_nonneg`: on a compact manifold a `C²`
  function attains its maximum at a point where `Δ` is nonpositive, and its minimum at a point
  where `Δ` is nonnegative.
* `TauCeti.Manifold.laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE`: touching `C²` functions
  `f ≤ g` satisfy `Δ f ≤ Δ g` at the contact point.
* `TauCeti.Manifold.le_of_forall_exists_laplaceBeltrami_neg`: the maximum principle for a
  lower semicontinuous function with smooth upper barriers of negative Laplacian.
* `TauCeti.Manifold.le_of_isLeast_of_laplaceBeltrami_neg`: the maximum principle for the least
  value of a family of `C²` functions, tested only at the minimizers.
* `TauCeti.Manifold.forall_le_apply_self_of_laplaceBeltrami_neg`: Hamilton's maximum principle
  `B ≥ -C g` for a field of bilinear forms, tested only at the minimizing unit vectors.
* `TauCeti.Manifold.le_of_le_laplaceBeltrami_of_laplaceBeltrami_le`: the comparison principle.
* `TauCeti.Manifold.le_max_div_zero_of_mul_sq_sub_mul_le_laplaceBeltrami`: the bound
  `u ≤ max (b / a) 0` for a subsolution of `a u² - b u ≤ Δu` with `a > 0`.
* `TauCeti.Manifold.exists_mem_sdiff_interior_isMaxOn_of_laplaceBeltrami_pos`: a function with
  positive Laplacian on the interior of a nonempty compact set `K` attains its maximum over `K`
  on `K \ interior K`.
* `TauCeti.Manifold.exists_mem_sdiff_interior_isMinOn_of_laplaceBeltrami_neg`: a function with
  negative Laplacian on the interior of a nonempty compact set `K` attains its minimum over `K`
  on `K \ interior K`.
* `TauCeti.Manifold.nonpos_of_forall_mem_sdiff_interior_nonpos_of_laplaceBeltrami_nonpos_imp_neg`:
  a function on a compact set `K` which is nonpositive on `K \ interior K`, and negative at every
  interior point where its Laplacian is nonpositive, is nonpositive on `K`.
* `TauCeti.Manifold.le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_interior_le`:
  the weak maximum principle for subharmonic functions, in the presence of a strict subsolution.
* `TauCeti.Manifold.ge_of_laplaceBeltrami_nonpos_of_forall_mem_sdiff_interior_ge`:
  the weak minimum principle for superharmonic functions, in the presence of a strict subsolution.

## References

* Otis Chodosh's formalization in `riccardobrasca/ColdingMinicozziTheory`,
  `ForTauCeti/Geometry/Manifold/Riemannian/Hessian/Contact.lean`, revision
  `d540eafdb38a37ee49e7298d601131ceaa207ced`, for the upper-contact comparisons.
* Giada Franz's formalization in `riccardobrasca/ColdingMinicozziTheory`,
  `ForTauCeti/Geometry/Manifold/Riemannian/MaximumPrinciple/Compact.lean`, revision
  `dce3b2954b2845d2a9609395ece4cf0910cd1694` (Apache 2.0), for the compact-set results.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Chapter 3, especially Theorem 3.1 (the classical weak maximum principle).
* J. L. Kazdan and F. W. Warner, *Curvature functions for compact 2-manifolds*, Ann. of Math. 99
  (1974), 14–47 (comparison of sub- and supersolutions on a compact manifold).
* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 4 (the maximum principle for symmetric tensors).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x : M}

/-- At an interior local maximum of a `C²` function on a Riemannian manifold, the
Laplace–Beltrami operator `Δ = div ∘ grad` is nonpositive. -/
theorem laplaceBeltrami_nonpos_of_isLocalMax (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hx : I.IsInteriorPoint x) (hmax : IsLocalMax f x) : laplaceBeltrami I f x ≤ 0 := by
  rw [laplaceBeltrami_eq_sum_hessian I f x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonpos fun i _ ↦
    hessian_self_nonpos_of_isLocalMax hf hx hmax _

/-- At a local maximum of `f + k g`, with `f` and `g` both `C²`, at an interior point of a
Riemannian
manifold, `Δ f + k Δ g ≤ 0`. -/
theorem laplaceBeltrami_add_mul_nonpos_of_isLocalMax {g : M → ℝ} {k : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hx : I.IsInteriorPoint x) (hmax : IsLocalMax (fun y ↦ f y + k * g y) x) :
    laplaceBeltrami I f x + k * laplaceBeltrami I g x ≤ 0 := by
  have hkg : ContMDiffAt I 𝓘(ℝ) 2 (k • g) x := by
    simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using contMDiffAt_const.mul hg
  -- The pointwise function `y ↦ f y + k * g y` is `f + k • g`.
  have hfg : (fun y ↦ f y + k * g y) = f + k • g := rfl
  have hΔ := laplaceBeltrami_nonpos_of_isLocalMax (hf.add hkg) hx (hfg ▸ hmax)
  rwa [laplaceBeltrami_add_of_contMDiffAt I hf hkg,
    laplaceBeltrami_smul_of_contMDiffAt I k hg] at hΔ

/-- At an interior local minimum of a `C²` function on a Riemannian manifold, the
Laplace–Beltrami operator `Δ = div ∘ grad` is nonnegative. -/
theorem laplaceBeltrami_nonneg_of_isLocalMin (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hx : I.IsInteriorPoint x) (hmin : IsLocalMin f x) : 0 ≤ laplaceBeltrami I f x := by
  rw [laplaceBeltrami_eq_sum_hessian I f x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonneg fun i _ ↦
    hessian_self_nonneg_of_isLocalMin hf hx hmin _

/-- If `g` touches `f` from above at an interior point, its diagonal Hessian there is larger. -/
theorem hessian_self_le_of_eventuallyLE_of_eq {g : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hx : I.IsInteriorPoint x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ g y)
    (heq : f x = g x) (v : TangentSpace I x) : hessian I f x v v ≤ hessian I g x v v := by
  have hmin : IsLocalMin (g - f) x := by
    filter_upwards [hle] with y hy
    simpa only [Pi.sub_apply, ← heq, sub_self] using sub_nonneg.mpr hy
  have hh : 0 ≤ hessian I (g - f) x v v :=
    hessian_self_nonneg_of_isLocalMin (hg.sub hf) hx hmin v
  rw [I.hessian_sub_of_mdifferentiableAt_mgradient (f := g) (g := f)
    (hg.eventually_mdifferentiableAt two_ne_zero) (hf.eventually_mdifferentiableAt two_ne_zero)
    (mdifferentiableAt_mgradient hg) (mdifferentiableAt_mgradient hf)] at hh
  exact sub_nonneg.mp hh

/-- On a compact boundaryless Riemannian manifold, a `C²` function attains its maximum at a point
where its Laplace–Beltrami operator `Δ = div ∘ grad` is nonpositive. -/
theorem exists_forall_ge_and_laplaceBeltrami_nonpos [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (hf : ContMDiff I 𝓘(ℝ) 2 f) : ∃ x₀, (∀ y, f y ≤ f x₀) ∧ laplaceBeltrami I f x₀ ≤ 0 := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.continuousOn
  exact ⟨x₀, fun y ↦ hx₀ (Set.mem_univ y),
    laplaceBeltrami_nonpos_of_isLocalMax hf.contMDiffAt BoundarylessManifold.isInteriorPoint
      (hx₀.isLocalMax Filter.univ_mem)⟩

/-- On a compact boundaryless Riemannian manifold, a `C²` function attains its minimum at a point
where its Laplace–Beltrami operator `Δ = div ∘ grad` is nonnegative. -/
theorem exists_forall_le_and_laplaceBeltrami_nonneg [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (hf : ContMDiff I 𝓘(ℝ) 2 f) : ∃ x₀, (∀ y, f x₀ ≤ f y) ∧ 0 ≤ laplaceBeltrami I f x₀ := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuous.continuousOn
  exact ⟨x₀, fun y ↦ hx₀ (Set.mem_univ y),
    laplaceBeltrami_nonneg_of_isLocalMin hf.contMDiffAt BoundarylessManifold.isInteriorPoint
      (hx₀.isLocalMin Filter.univ_mem)⟩

/-- **Touching functions are ordered by their Laplacians.** If `f ≤ g` near `x` and `f x = g x`,
with `f` and `g` both `C²` at the interior point `x` of a Riemannian manifold, then `Δ f x ≤ Δ g x`.
Neither function needs to be `C²` away from `x`; for instance `g` may be a smooth upper barrier
for a function `μ` that is not differentiable, touching it at `x`, and `f` a test function touching
`μ` from below. -/
theorem laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE {g : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hx : I.IsInteriorPoint x)
    (hle : f ≤ᶠ[𝓝 x] g)
    (heq : f x = g x) : laplaceBeltrami I f x ≤ laplaceBeltrami I g x := by
  -- `f - g` has a local maximum, of value `0`, at `x`.
  have hΔ := laplaceBeltrami_add_mul_nonpos_of_isLocalMax (k := -1) hf hg hx (by
    filter_upwards [hle] with y hy
    rw [heq]
    linarith)
  linarith

section BoundarylessModel

variable [I.Boundaryless]

/-- **The maximum principle for functions with smooth upper barriers.** On a compact boundaryless
Riemannian manifold, let `μ` be a lower semicontinuous function, not necessarily continuous or
differentiable. Suppose
that at every point `y` where `μ y < m` there is a function `f`, `C²` at `y`, with `μ ≤ f` near
`y`, `f y = μ y` and `Δ f y < 0`. Then `m ≤ μ` everywhere.

This applies to the pointwise least value `μ` of a family of smooth functions, such as the least
eigenvalue of a field of symmetric bilinear forms, which is not differentiable where eigenvalues
cross; a member of the family attaining the least value at `y` is an upper barrier
(`TauCeti.Manifold.le_of_isLeast_of_laplaceBeltrami_neg`). -/
theorem le_of_forall_exists_laplaceBeltrami_neg [CompactSpace M] {μ : M → ℝ} {m : ℝ}
    (hμ : LowerSemicontinuous μ)
    (h : ∀ y, μ y < m → ∃ f : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 f y ∧ μ ≤ᶠ[𝓝 y] f ∧ f y = μ y ∧
      laplaceBeltrami I f y < 0)
    (y : M) : m ≤ μ y := by
  obtain ⟨x₀, -, hx₀⟩ :=
    (hμ.lowerSemicontinuousOn _).exists_isMinOn ⟨y, Set.mem_univ y⟩ isCompact_univ
  refine le_trans ?_ (hx₀ (Set.mem_univ y))
  by_contra! hlt
  obtain ⟨f, hf, hle, heq, hΔ⟩ := h x₀ hlt
  -- The constant `μ x₀` touches the barrier `f` from below at the minimum `x₀` of `μ`.
  have hconst : (fun _ ↦ μ x₀) ≤ᶠ[𝓝 x₀] f := by
    filter_upwards [hle] with z hz
    exact (hx₀ (Set.mem_univ z)).trans hz
  have hΔ₀ := laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE contMDiffAt_const hf
    BoundarylessManifold.isInteriorPoint hconst heq.symm
  rw [laplaceBeltrami_const] at hΔ₀
  linarith

/-- **The maximum principle for a least value.** On a compact boundaryless Riemannian manifold,
let `μ y` be the least value of the function `q y` on a set `S`, for every `y`, and let `μ` be
lower semicontinuous. Suppose that at every point `y` with `μ y < m`, and for every `v ∈ S`
attaining the least value there, the function `z ↦ q z v` is `C²` at `y` with
`Δ (q · v) y < 0`. Then `m ≤ μ` everywhere.

For a field of symmetric bilinear forms `B` on a fixed inner product space, with `q y v = B y v v`
and `S` the unit sphere, `μ` is the least eigenvalue of `B` and the hypothesis concerns its unit
eigenvectors: no differentiability of `μ` across eigenvalue crossings is used. -/
theorem le_of_isLeast_of_laplaceBeltrami_neg [CompactSpace M] {ι : Type*} {q : M → ι → ℝ}
    {S : Set ι} {μ : M → ℝ} {m : ℝ} (hμ : ∀ y, IsLeast (q y '' S) (μ y))
    (hμc : LowerSemicontinuous μ)
    (hq : ∀ y, ∀ v ∈ S, q y v = μ y → μ y < m → ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ q z v) y)
    (hΔ : ∀ y, ∀ v ∈ S, q y v = μ y → μ y < m → laplaceBeltrami I (fun z ↦ q z v) y < 0)
    (y : M) : m ≤ μ y := by
  refine le_of_forall_exists_laplaceBeltrami_neg (I := I) hμc (fun x hx ↦ ?_) y
  obtain ⟨v, hv, hvx⟩ := (hμ x).1
  exact ⟨fun z ↦ q z v, hq x v hv hvx hx,
    Eventually.of_forall fun z ↦ (hμ z).2 (Set.mem_image_of_mem _ hv), hvx, hΔ x v hv hvx hx⟩

/-- **Hamilton's maximum principle for a field of bilinear forms.** On a compact boundaryless
Riemannian manifold `M`, let `B` be a field of bilinear forms on a fixed finite-dimensional normed
space `V` such that `(y, w) ↦ B y w w` is continuous and each `z ↦ B z w w` is `C²`. Suppose that
for every point `y` and every unit vector `v` minimizing `B y w w` over the unit vectors `w`, with
`B y v v < -C`, the function `z ↦ B z v v` has negative Laplace–Beltrami operator at `y`. Then
`-C ‖v‖² ≤ B y v v` for every `y` and `v`.

For symmetric bilinear forms on an inner product space this is the lower bound `B ≥ -C g` on the
least eigenvalue, from a hypothesis at its unit eigenvectors only
(`TauCeti.Manifold.le_of_isLeast_of_laplaceBeltrami_neg`). The regularity hypotheses `hc` and
`hB` hold for every `C²` field of continuous bilinear forms. -/
theorem forall_le_apply_self_of_laplaceBeltrami_neg [CompactSpace M] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {B : M → LinearMap.BilinForm ℝ V} (hc : Continuous fun p : M × V ↦ B p.1 p.2 p.2)
    (hB : ∀ w, ContMDiff I 𝓘(ℝ) 2 fun z ↦ B z w w) {C : ℝ}
    (hΔ : ∀ y, ∀ v : V, ‖v‖ = 1 → (∀ w : V, ‖w‖ = 1 → B y v v ≤ B y w w) → B y v v < -C →
      laplaceBeltrami I (fun z ↦ B z v v) y < 0)
    (y : M) : ∀ v : V, -C * ‖v‖ ^ 2 ≤ B y v v := by
  intro v
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [Subsingleton.elim v 0]
  set S := Metric.sphere (0 : V) 1
  set q : M → V → ℝ := fun y w ↦ B y w w with hq_def
  have hS : IsCompact S := isCompact_sphere 0 1
  -- The least value `μ y` of `q y` on the unit sphere.
  set μ : M → ℝ := fun y ↦ sInf (q y '' S)
  have hμ : ∀ y, IsLeast (q y '' S) (μ y) := fun y ↦
    (hS.image (hc.comp (Continuous.prodMk_right y))).isLeast_sInf
      ((NormedSpace.sphere_nonempty.2 zero_le_one).image _)
  -- A unit vector attaining `μ y` minimizes `q y` on the unit sphere.
  have hmin : ∀ y v, q y v = μ y → ∀ w : V, ‖w‖ = 1 → q y v ≤ q y w :=
    fun y v hv w hw ↦
      hv.le.trans ((hμ y).2 (Set.mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hw)))
  have hlow : -C ≤ μ y :=
    le_of_isLeast_of_laplaceBeltrami_neg (I := I) hμ (hS.continuous_sInf hc).lowerSemicontinuous
      (fun _ w _ _ _ ↦ (hB w).contMDiffAt)
      (fun x w hw hwx hlt ↦ hΔ x w (mem_sphere_zero_iff_norm.1 hw) (hmin x w hwx)
        (hwx.trans_lt hlt)) y
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- Scale `v` to the unit vector `u = v / ‖v‖`, at which `q y u ≥ μ y ≥ -C`.
  set u := ‖v‖⁻¹ • v
  have hu : u ∈ S := mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hv)
  have hvu : v = ‖v‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.2 hv) v).symm
  have hqu : μ y ≤ q y u := (hμ y).2 (Set.mem_image_of_mem _ hu)
  have hscale : B y v v = ‖v‖ ^ 2 * q y u := by
    conv_lhs => rw [hvu]
    simp only [hq_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hscale]
  nlinarith [sq_nonneg ‖v‖]

/-- **The comparison principle** for semilinear equations `Δ u = h(x, u)` on a compact
boundaryless Riemannian manifold, with `h(x, ·)` strictly increasing for every `x`: a `C²`
subsolution `h(x, u) ≤ Δ u` lies below a `C²` supersolution `Δ v ≤ h(x, v)`. -/
theorem le_of_le_laplaceBeltrami_of_laplaceBeltrami_le [CompactSpace M] {h : M → ℝ → ℝ}
    (hh : ∀ x, StrictMono (h x)) {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ) 2 v) (hsub : ∀ x, h x (u x) ≤ laplaceBeltrami I u x)
    (hsuper : ∀ x, laplaceBeltrami I v x ≤ h x (v x)) : u ≤ v := by
  intro y
  have : Nonempty M := ⟨y⟩
  -- At a maximum `x₀` of `u - v`, the Laplacian of `u - v` is nonpositive.
  obtain ⟨x₀, hx₀, hmax⟩ := exists_forall_ge_and_laplaceBeltrami_nonpos (f := u - v) (hu.sub hv)
  rw [laplaceBeltrami_sub I hu hv] at hmax
  -- Hence `h x₀ (u x₀) ≤ h x₀ (v x₀)`, so `u x₀ ≤ v x₀` by strict monotonicity.
  have hle : u x₀ ≤ v x₀ :=
    (hh x₀).le_iff_le.1 (by linarith [hsub x₀, hsuper x₀])
  have hy : u y - v y ≤ u x₀ - v x₀ := hx₀ y
  linarith

/-- **The maximum principle bound for a quadratic subsolution.** On a compact boundaryless
Riemannian manifold, a `C²` function `u` with `a u² - b u ≤ Δu` and `a > 0` satisfies
`u ≤ max (b / a) 0`. For instance a subsolution of `-Δu / 2 + (r / 4) (u - 1) u ≤ k u` with
`r > 0` and `k ≥ 0` is at most `1 + 4 k / r`. -/
theorem le_max_div_zero_of_mul_sq_sub_mul_le_laplaceBeltrami [CompactSpace M] {u : M → ℝ}
    {a b : ℝ} (ha : 0 < a) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (h : ∀ x, a * u x ^ 2 - b * u x ≤ laplaceBeltrami I u x) (x : M) :
    u x ≤ max (b / a) 0 := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨x₀, hx₀, hΔ⟩ := exists_forall_ge_and_laplaceBeltrami_nonpos hu
  refine (hx₀ x).trans ?_
  rcases le_or_gt (u x₀) 0 with hu₀ | hu₀
  · exact hu₀.trans (le_max_right _ _)
  -- At the maximum `Δu ≤ 0`, so `(a u) u ≤ b u`, and `u > 0` there.
  have hle : u x₀ * a * u x₀ ≤ b * u x₀ := by linarith [h x₀]
  exact le_max_of_le_left ((le_div_iff₀ ha).2 (le_of_mul_le_mul_right hle hu₀))

end BoundarylessModel

variable {K U : Set M}

/-- The maximum of a continuous function on a nonempty compact set `K` lies outside an open
subset `U ⊆ K` of manifold-interior points where the function is `C²` with positive Laplacian. -/
theorem exists_mem_sdiff_isMaxOn_of_laplaceBeltrami_pos (hK : IsCompact K)
    (hne : K.Nonempty) (hU : IsOpen U) (hUK : U ⊆ K) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {w : M → ℝ} (hcont : ContinuousOn w K) (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hpos : ∀ x ∈ U, 0 < laplaceBeltrami I w x) : ∃ x ∈ K \ U, IsMaxOn w K x := by
  obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨x, ⟨hxK, fun hx ↦ ?_⟩, hmax⟩
  exact (hpos x hx).not_ge (laplaceBeltrami_nonpos_of_isLocalMax (hw x hx)
    (hUint x hx) (hmax.isLocalMax (mem_of_superset (hU.mem_nhds hx) hUK)))

/-- The minimum of a continuous function on a nonempty compact set `K` lies outside an open
subset `U ⊆ K` of manifold-interior points where the function is `C²` with negative Laplacian. -/
theorem exists_mem_sdiff_isMinOn_of_laplaceBeltrami_neg (hK : IsCompact K)
    (hne : K.Nonempty) (hU : IsOpen U) (hUK : U ⊆ K) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {w : M → ℝ} (hcont : ContinuousOn w K) (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hneg : ∀ x ∈ U, laplaceBeltrami I w x < 0) : ∃ x ∈ K \ U, IsMinOn w K x := by
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn hne hcont
  refine ⟨x, ⟨hxK, fun hx ↦ ?_⟩, hmin⟩
  exact (hneg x hx).not_ge (laplaceBeltrami_nonneg_of_isLocalMin (hw x hx)
    (hUint x hx) (hmin.isLocalMin (mem_of_superset (hU.mem_nhds hx) hUK)))

/-- If `w ≤ 0` on `K \ U` and `w < 0` at points of `U` where its Laplacian is nonpositive,
then `w ≤ 0` on `K`, provided `U ⊆ K` is open and consists of manifold-interior points. -/
theorem nonpos_of_forall_mem_sdiff_nonpos_of_laplaceBeltrami_nonpos_imp_neg
    (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {w : M → ℝ} (hcont : ContinuousOn w K) (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hint : ∀ x ∈ U, laplaceBeltrami I w x ≤ 0 → w x < 0)
    (hbdry : ∀ x ∈ K \ U, w x ≤ 0) {z : M} (hz : z ∈ K) : w z ≤ 0 := by
  obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩ hcont
  refine (hmax hz).trans ?_
  by_cases hx : x ∈ U
  · exact (hint x hx (laplaceBeltrami_nonpos_of_isLocalMax (hw x hx) (hUint x hx)
      (hmax.isLocalMax (mem_of_superset (hU.mem_nhds hx) hUK)))).le
  · exact hbdry x ⟨hxK, hx⟩

section BoundarylessExtrema

variable [I.Boundaryless]

/-- On a boundaryless manifold, a function with positive Laplacian in the interior of a
nonempty compact set attains its maximum outside the interior. -/
theorem exists_mem_sdiff_interior_isMaxOn_of_laplaceBeltrami_pos (hK : IsCompact K)
    (hne : K.Nonempty) {w : M → ℝ} (hcont : ContinuousOn w K)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hpos : ∀ x ∈ interior K, 0 < laplaceBeltrami I w x) :
    ∃ x ∈ K \ interior K, IsMaxOn w K x :=
  exists_mem_sdiff_isMaxOn_of_laplaceBeltrami_pos hK hne isOpen_interior interior_subset
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hcont hw hpos

/-- On a boundaryless manifold, a function with negative Laplacian in the interior of a
nonempty compact set attains its minimum outside the interior. -/
theorem exists_mem_sdiff_interior_isMinOn_of_laplaceBeltrami_neg (hK : IsCompact K)
    (hne : K.Nonempty) {w : M → ℝ} (hcont : ContinuousOn w K)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hneg : ∀ x ∈ interior K, laplaceBeltrami I w x < 0) :
    ∃ x ∈ K \ interior K, IsMinOn w K x :=
  exists_mem_sdiff_isMinOn_of_laplaceBeltrami_neg hK hne isOpen_interior interior_subset
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hcont hw hneg

/-- On a boundaryless manifold the strict interior condition and a nonpositive boundary bound
imply a nonpositive bound on the compact set. -/
theorem nonpos_of_forall_mem_sdiff_interior_nonpos_of_laplaceBeltrami_nonpos_imp_neg
    (hK : IsCompact K) {w : M → ℝ} (hcont : ContinuousOn w K)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hint : ∀ x ∈ interior K, laplaceBeltrami I w x ≤ 0 → w x < 0)
    (hbdry : ∀ x ∈ K \ interior K, w x ≤ 0) {z : M} (hz : z ∈ K) : w z ≤ 0 :=
  nonpos_of_forall_mem_sdiff_nonpos_of_laplaceBeltrami_nonpos_imp_neg hK isOpen_interior
    interior_subset (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hcont hw hint hbdry hz

end BoundarylessExtrema

/-- The weak maximum principle on a compact set `K` with an open subset `U` of manifold-interior
points. The boundary bound is imposed on `K \ U`, and the positive-Laplacian barrier is required
only on `U`. -/
theorem le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_le (hK : IsCompact K)
    {U : Set M} (hU : IsOpen U) (hUK : U ⊆ K) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {u w : M → ℝ} (hcu : ContinuousOn u K) (hcw : ContinuousOn w K)
    (hu : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 u x) (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hΔu : ∀ x ∈ U, 0 ≤ laplaceBeltrami I u x) (hΔw : ∀ x ∈ U, 0 < laplaceBeltrami I w x)
    {c : ℝ} (hc : ∀ x ∈ K \ U, u x ≤ c) {x : M} (hx : x ∈ K) : u x ≤ c := by
  refine (hK.bddAbove_image hcw).le_of_forall_pos_exists_add_mul_le fun ε hε ↦ ?_
  have hεw (y : M) (hy : y ∈ U) : ContMDiffAt I 𝓘(ℝ) 2 (ε • w) y :=
    (contMDiffAt_const (c := ε)).mul (hw y hy)
  have hpos (y : M) (hy : y ∈ U) : 0 < laplaceBeltrami I (u + ε • w) y := by
    rw [laplaceBeltrami_add_of_contMDiffAt I (hu y hy) (hεw y hy),
      laplaceBeltrami_smul_of_contMDiffAt I ε (hw y hy)]
    exact add_pos_of_nonneg_of_pos (hΔu y hy) (mul_pos hε (hΔw y hy))
  obtain ⟨z, hz, hmax⟩ := exists_mem_sdiff_isMaxOn_of_laplaceBeltrami_pos hK ⟨x, hx⟩
    hU hUK hUint (hcu.add (hcw.const_smul ε)) (fun y hy ↦ (hu y hy).add (hεw y hy)) hpos
  exact ⟨z, hz.1, isMaxOn_iff.1 hmax x hx, hc z hz⟩

/-- The weak minimum principle with boundary bound on `K \ U`, for an open subset `U` of
manifold-interior points in the compact set `K`. -/
theorem ge_of_laplaceBeltrami_nonpos_of_forall_mem_sdiff_ge (hK : IsCompact K)
    {U : Set M} (hU : IsOpen U) (hUK : U ⊆ K) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {u w : M → ℝ} (hcu : ContinuousOn u K) (hcw : ContinuousOn w K)
    (hu : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 u x) (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hΔu : ∀ x ∈ U, laplaceBeltrami I u x ≤ 0) (hΔw : ∀ x ∈ U, 0 < laplaceBeltrami I w x)
    {c : ℝ} (hc : ∀ x ∈ K \ U, c ≤ u x) {x : M} (hx : x ∈ K) : c ≤ u x := by
  apply neg_le_neg_iff.mp
  refine le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_le hK hU hUK hUint hcu.neg hcw
    (fun y hy ↦ (hu y hy).neg) hw ?_ hΔw (fun y hy ↦ neg_le_neg (hc y hy)) hx
  intro y hy
  rw [← neg_one_smul ℝ u, laplaceBeltrami_smul_of_contMDiffAt I (-1) (hu y hy)]
  simpa only [neg_one_mul, neg_nonneg] using hΔu y hy

/-- The weak maximum principle on an open set with compact closure, with boundary values on its
frontier. -/
theorem le_of_laplaceBeltrami_nonneg_of_forall_mem_frontier_le {U : Set M}
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {u w : M → ℝ} (hcu : ContinuousOn u (closure U)) (hcw : ContinuousOn w (closure U))
    (hu : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 u x) (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hΔu : ∀ x ∈ U, 0 ≤ laplaceBeltrami I u x) (hΔw : ∀ x ∈ U, 0 < laplaceBeltrami I w x)
    {c : ℝ} (hc : ∀ x ∈ frontier U, u x ≤ c) {x : M} (hx : x ∈ closure U) : u x ≤ c :=
  le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_le hUc hU subset_closure hUint
    hcu hcw hu hw hΔu hΔw (fun y hy ↦ hc y (hU.frontier_eq ▸ hy)) hx

/-- The weak minimum principle on an open set with compact closure, with boundary values on its
frontier. -/
theorem ge_of_laplaceBeltrami_nonpos_of_forall_mem_frontier_ge {U : Set M}
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {u w : M → ℝ} (hcu : ContinuousOn u (closure U)) (hcw : ContinuousOn w (closure U))
    (hu : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 u x) (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hΔu : ∀ x ∈ U, laplaceBeltrami I u x ≤ 0) (hΔw : ∀ x ∈ U, 0 < laplaceBeltrami I w x)
    {c : ℝ} (hc : ∀ x ∈ frontier U, c ≤ u x) {x : M} (hx : x ∈ closure U) : c ≤ u x :=
  ge_of_laplaceBeltrami_nonpos_of_forall_mem_sdiff_ge hUc hU subset_closure hUint
    hcu hcw hu hw hΔu hΔw (fun y hy ↦ hc y (hU.frontier_eq ▸ hy)) hx

variable [BoundarylessManifold I M]

/-- **Weak maximum principle.** Let `K` be compact and let `u` and `w` be continuous on
`K` and `C²` on its interior. If `Δ u ≥ 0` and `Δ w > 0` on the interior of `K`, then every
upper bound of `u` on `K \ interior K` is an upper bound of `u` on `K`. -/
theorem le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_interior_le (hK : IsCompact K)
    {u w : M → ℝ} (hcu : ContinuousOn u K) (hcw : ContinuousOn w K)
    (hu : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hΔu : ∀ x ∈ interior K, 0 ≤ laplaceBeltrami I u x)
    (hΔw : ∀ x ∈ interior K, 0 < laplaceBeltrami I w x) {c : ℝ}
    (hc : ∀ x ∈ K \ interior K, u x ≤ c) {x : M} (hx : x ∈ K) : u x ≤ c := by
  exact le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_le hK isOpen_interior interior_subset
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hcu hcw hu hw hΔu hΔw hc hx

/-- **Weak minimum principle.** Let `K` be compact and let `u` and `w` be continuous on
`K` and `C²` on its interior. If `Δ u ≤ 0` and `Δ w > 0` on the interior of `K`, then every
lower bound of `u` on `K \ interior K` is a lower bound of `u` on `K`. -/
theorem ge_of_laplaceBeltrami_nonpos_of_forall_mem_sdiff_interior_ge (hK : IsCompact K)
    {u w : M → ℝ} (hcu : ContinuousOn u K) (hcw : ContinuousOn w K)
    (hu : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hw : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hΔu : ∀ x ∈ interior K, laplaceBeltrami I u x ≤ 0)
    (hΔw : ∀ x ∈ interior K, 0 < laplaceBeltrami I w x) {c : ℝ}
    (hc : ∀ x ∈ K \ interior K, c ≤ u x) {x : M} (hx : x ∈ K) : c ≤ u x := by
  exact ge_of_laplaceBeltrami_nonpos_of_forall_mem_sdiff_ge hK isOpen_interior interior_subset
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hcu hcw hu hw hΔu hΔw hc hx

end TauCeti.Manifold
