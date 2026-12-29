/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Chart
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization

/-!
# The linearized Floer operator on a cylindrical end in a manifold

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, such as a closed
symplectic manifold, and let `u` solve the Floer equation

`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0`

for the cylindrical datum `K = H_t dt` on the slices `s` eventually along a filter `l`, such as
`atTop` for a positive end or `atBot` for a negative end of a Floer cylinder or pair of pants. Let
`D_u` be the covariant linearization of the Floer operator at `u` for a torsion-free connection
(`TauCeti.SmoothTwoForm.floerLinearization`). This file gives the asymptotic theory of `D_u` on
the end when the end lies in a Darboux chart: the manifold counterparts of the convergence of the
linearized operator to the stationary cylinder operator and of the end estimate of
`TauCeti.Geometry.Symplectic.Floer.EndLinearization`.

The chart is a smooth partial diffeomorphism `φ` from `M` onto an open subset of a
finite-dimensional normed space `V` with a constant symplectic form `ω₀`, pulling `ω₀` back to `ω`
on its source, as a Darboux chart
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm`) does. The end of `u`
lies in a set `B ⊆ φ.source`, near whose points the Hamiltonian is read as `H t = H' t ∘ φ` and
the almost complex structures as `dφ ∘ J_t = J'_t ∘ dφ`, for a `C²` Hamiltonian `H'` and a `C¹`
family `J'` of almost complex structures on `V`. A vector field `ξ` along `u` is read in the chart
as `Ξ = dφ ξ`. On the end, `dφ (D_u ξ) = D'_(φ ∘ u) Ξ`, where `D'` is the linearization of the
coordinate Floer operator on `(V, ω₀)` for `K' = H'_t dt` and `J'`
(`TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_floerLinearization_eq_of_cylindrical`).

* **Convergence to the end operator**
  (`IsNondegenerate.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le`, in the
  namespace `TauCeti.SmoothTwoForm`): if along `l` the coordinate loops `φ ∘ u(s, ·)` converge
  uniformly to a loop `x` and `∂_s (φ ∘ u)` tends uniformly to zero, then for every `ε > 0`,
  eventually along `l`,

  `‖dφ (D_u ξ) - D_x Ξ‖ ≤ ε (‖∂_t Ξ‖ + ‖Ξ‖)`,

  where `D_x = ∂_s + J'_t(x) (∂_t - dX_{H'_t}(x))` is the stationary cylinder operator of `x`
  (`TauCeti.Floer.stationaryCylinderOperator`). Both estimates use that the slice defect
  `∂_t (φ ∘ u) - X_{H'_t}(φ ∘ u)` then tends uniformly to zero
  (`IsNondegenerate.tendstoUniformlyOn_sliceDefect_comp_of_floerOperator_eq_zero`).
* **The end estimate** (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq`, and
  `exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq` without weight):
  if moreover `x` is a nondegenerate orbit of `H'` along which `J'` is `ω₀`-compatible, there are
  `C ≥ 0` and a set `U ∈ l` of slices such that every vector field `ξ` along `u` whose reading `Ξ`
  is `C²`, of period one in `t` and vanishes on two slices `s = a`, `s = b` with `[a, b] ⊆ U`
  satisfies

  `∫ (‖∂_s Ξ‖² + ‖∂_t Ξ‖² + ‖Ξ‖²) ≤ C ∫ ‖dφ (D_u ξ)‖²`

  over `[a, b] × [0, 1]`, and the same with `dφ (D_u ξ) - δ Ξ` for every weight `δ` for which
  `dX_{H'_t}(x) - δ J'_t(x)` has a nondegenerate return map. The left-hand side is the `W^{1,2}`
  energy of `ξ` in the metric of the chart, and `‖dφ (D_u ξ)‖` the norm of `D_u ξ` in it.

These are the estimates on the ends behind the semi-Fredholm property of `D_u` along Floer
cylinders and pairs of pants in a closed manifold, whose ends converge to nondegenerate orbits: by
`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Manifold`, near a nondegenerate orbit in a
Darboux chart the coordinate loops of such an end converge to the orbit in `C¹`, which supplies the
convergence hypotheses here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the linearized operator `∂s + J ∂t + S(s, t)` with
  `S(s, t) → S^±(t)` along a Floer trajectory.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 3.1 (the linearized operator).
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti.Manifold
open scoped Manifold Topology NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V}
  {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {H : ℝ → M → ℝ}
  {J' : ℝ → V → AlmostComplexStructure V} {H' : ℝ → V → ℝ} {B : Set M} {u : ℝ × ℝ → M}
  {l : Filter ℝ}

/-- **The slice defect of a Floer solution on a manifold end, read in a chart.** Let `φ` be a
smooth partial diffeomorphism from `M` onto an open subset of `V` pulling `ω₀` back to `ω` on its
source, and let `u` solve the Floer equation for the cylindrical datum `K = H_t dt` on the slices
`s` eventually along a filter `l`, being differentiable there with values in a set `B ⊆ φ.source`
near whose points `H_t` is read in the chart as `H'_t`, differentiable at the image point, and at
whose points `J_t` is read as `J'_t`, continuous in time and space. If along `l` the coordinate
loops `φ ∘ u(s, ·)` converge uniformly on a compact set `T` of times to a loop `x` continuous on
`T`, while `∂_s (φ ∘ u)` tends uniformly to zero on `T`, then so does the slice defect
`∂_t (φ ∘ u) - X_{H'_t}(φ ∘ u)` of the coordinate map. -/
theorem tendstoUniformlyOn_sliceDefect_comp_of_floerOperator_eq_zero (hω : ω.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hBφ : B ⊆ φ.source)
    (hJJ' : ∀ t, ∀ y ∈ B, ∀ v, mvfderiv I φ y (J t y v) = J' t (φ y) (mvfderiv I φ y v))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hJ' : Continuous fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH' : ∀ t, ∀ y ∈ B, DifferentiableAt ℝ (H' t) (φ y)) {T : Set ℝ}
    (hu : ∀ᶠ s in l, ∀ t ∈ T, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, t))
    (huB : ∀ᶠ s in l, ∀ t ∈ T, u (s, t) ∈ B)
    (hF : ∀ᶠ s in l, ∀ t ∈ T,
      ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) = 0)
    (hT : IsCompact T) {x : ℝ → V} (hx : ContinuousOn x T)
    (hux : TendstoUniformlyOn (fun s t ↦ φ (u (s, t))) x l T)
    (hs : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (φ ∘ u) (s, t) stdComplexLineReal) 0 l T) :
    TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω₀.hamiltonianVectorField (H' t)) (φ ∘ u) (s, t)) 0 l T :=
  ω₀.tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero hJ' hT hx hux
    (by
      filter_upwards [hu, huB, hF] with s hsu hsB hsF t ht
      exact hω.floerOperator_comp_eq_zero_of_cylindrical
        (Jt' := fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap) φ hform (hsu t ht)
        (hBφ (hsB t ht)) (hJJ' t _ (hsB t ht)) (hHH' t _ (hsB t ht)) (hH' t _ (hsB t ht))
        (hsF t ht)) hs

/-- **The linearized operator on a manifold end converges to the stationary cylinder operator.**
Let `φ` be a smooth partial diffeomorphism from `M` onto an open subset of `V` pulling `ω₀` back to
`ω` on its source, and let `u` solve the Floer equation for the cylindrical datum `K = H_t dt`
on the slices `s` eventually along a filter `l`, such as `atTop` for a positive end or `atBot` for a
negative end, being `C²` there with values in a set `B ⊆ φ.source` near whose points `H_t` and
`J_t` are read in the chart as a `C²` Hamiltonian `H'_t` and a `C¹` family `J'_t`. Suppose that
along `l` the coordinate loops `φ ∘ u(s, ·)` converge uniformly on a compact set `T` of times to
a loop `x` continuous on `T`, while `∂_s (φ ∘ u)` tends uniformly to zero on `T`. Then for every
`ε > 0`, eventually along `l`, at every `t ∈ T` and for every vector field `ξ` along `u` whose
reading `Ξ = dφ ξ` near `(s, t)` is `C²` at `(s, t)`,

`‖dφ (D_u ξ) - D_x Ξ‖ ≤ ε (‖∂_t Ξ‖ + ‖Ξ‖)`

at `(s, t)`, for the stationary cylinder operator `D_x = ∂_s + J'_t(x) (∂_t - dX_{H'_t}(x))`. -/
theorem eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le
    (hω : ω.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.IsTorsionFree) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hBφ : B ⊆ φ.source)
    (hJJ' : ∀ t, ∀ y ∈ B, ∀ᶠ y' in 𝓝 y, ∀ v,
      mvfderiv I φ y' (J t y' v) = J' t (φ y') (mvfderiv I φ y' v))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hJ : ∀ t, ∀ y ∈ B, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J t x)) y)
    (hJ' : ContDiff ℝ 1 fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH' : ContDiff ℝ 2 (uncurry H')) {T : Set ℝ}
    (hu : ∀ᶠ s in l, ∀ t ∈ T, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u (s, t))
    (huB : ∀ᶠ s in l, ∀ t ∈ T, u (s, t) ∈ B)
    (hF : ∀ᶠ s in l, ∀ t ∈ T,
      ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) = 0)
    (hT : IsCompact T) {x : ℝ → V} (hx : ContinuousOn x T)
    (hux : TendstoUniformlyOn (fun s t ↦ φ (u (s, t))) x l T)
    (hs : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (φ ∘ u) (s, t) stdComplexLineReal) 0 l T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ T, ∀ (ξ : ∀ w, TangentSpace I (u w)) (Ξ : ℝ × ℝ → V),
      ContDiffAt ℝ 2 Ξ (s, t) → (∀ᶠ w in 𝓝 (s, t), mvfderiv I φ (u w) (ξ w) = Ξ w) →
      ‖mvfderiv I φ (u (s, t))
            (ω.floerLinearization cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ (s, t)) -
          Floer.stationaryCylinderOperator (fun t ↦ J' t (x t))
            (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) Ξ (s, t)‖ ≤
        ε * (‖fderiv ℝ Ξ (s, t) stdComplexLineImag‖ + ‖Ξ (s, t)‖) := by
  have hslice : ∀ t, ContDiff ℝ 2 (H' t) := fun t ↦ hH'.comp (contDiff_const.prodMk contDiff_id)
  -- The slice defect of the coordinate map tends to zero, since it solves the Floer equation.
  have hδ := hω.tendstoUniformlyOn_sliceDefect_comp_of_floerOperator_eq_zero φ hform hBφ
    (fun t y hy ↦ (hJJ' t y hy).self_of_nhds) hHH' hJ'.continuous
    (fun t _ _ ↦ (hslice t).differentiable (by norm_num) _)
    (hu.mono fun _ h t ht ↦ (h t ht).mdifferentiableAt (by simp)) huB hF hT hx hux hs
  filter_upwards [ω₀.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le hJ' hH' hT
    hx hux hδ hε, hu, huB, hF] with s hs hsu hsB hsF t ht ξ Ξ hΞ hξ
  rw [hω.mvfderiv_floerLinearization_eq_of_cylindrical
    (Jt' := fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap) cov htor φ hform (hsu t ht)
    (hBφ (hsB t ht)) hΞ hξ (hJJ' t _ (hsB t ht)) (hHH' t _ (hsB t ht)) (hJ t _ (hsB t ht))
    ((hJ'.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero _)
    (hslice t).contDiffAt (hsF t ht)]
  exact hs t ht Ξ

/-- **The weighted end estimate on a manifold.** Under the hypotheses of
`IsNondegenerate.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le` on the
times `T = [0, 1]`, let the coordinate loops `φ ∘ u(s, ·)` converge uniformly along `l` to a
continuous loop `x` along which `J'` is `ω₀`-compatible, while `∂_s (φ ∘ u)` tends uniformly to
zero, and let `δ` be a weight for which `S_δ = dX_{H'_t}(x(t)) - δ J'_t(x(t))` has a nondegenerate
return map. Then there are a constant `C ≥ 0` and a set `U ∈ l` of slices such that every vector
field `ξ` along `u` whose reading `Ξ = dφ ξ` near `[a, b] × [0, 1]` is `C²`, of period one in `t`
and vanishes on the slices `s = a` and `s = b` with `[a, b] ⊆ U`, satisfies

`∫ (‖∂s Ξ‖² + ‖∂t Ξ‖² + ‖Ξ‖²) ≤ C ∫ ‖dφ (D_u ξ) - δ Ξ‖²`

over `[a, b] × [0, 1]`. -/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq
    (hω : ω.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.IsTorsionFree) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hBφ : B ⊆ φ.source)
    (hJJ' : ∀ t, ∀ y ∈ B, ∀ᶠ y' in 𝓝 y, ∀ v,
      mvfderiv I φ y' (J t y' v) = J' t (φ y') (mvfderiv I φ y' v))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hJ : ∀ t, ∀ y ∈ B, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J t x)) y)
    (hJ' : ContDiff ℝ 1 fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH' : ContDiff ℝ 2 (uncurry H'))
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u (s, t))
    (huB : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ B)
    (hF : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) = 0)
    {x : ℝ → V} (hxc : Continuous x) (hJx : ∀ t, ω₀.Compatible (J' t (x t))) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t) -
        δ • (J' t (x t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (hux : TendstoUniformlyOn (fun s t ↦ φ (u (s, t))) x l (Icc 0 1))
    (hs : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (φ ∘ u) (s, t) stdComplexLineReal) 0 l
      (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ∀ w, TangentSpace I (u w)⦄ ⦃Ξ : ℝ × ℝ → V⦄,
      ContDiff ℝ 2 Ξ → (∀ s t, Ξ (s, t + 1) = Ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U → (∀ t, Ξ (a, t) = 0) → (∀ t, Ξ (b, t) = 0) →
      (∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ Ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ Ξ z stdComplexLineImag‖ ^ 2 + ‖Ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖mvfderiv I φ (u z)
            (ω.floerLinearization cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z) -
              δ • Ξ z‖ ^ 2 := by
  have hslice : ∀ t, ContDiff ℝ 2 (H' t) := fun t ↦ hH'.comp (contDiff_const.prodMk contDiff_id)
  -- The coordinate map is `C¹` on the end and its slice defect tends to zero.
  have hφu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (φ ∘ u) (s, t) := by
    filter_upwards [hu, huB] with s hsu hsB t ht
    have hsrc := hBφ (hsB t ht)
    exact (contMDiffAt_iff_contDiffAt.1 ((((φ.contMDiffOn _ hsrc).contMDiffAt
      (φ.open_source.mem_nhds hsrc)).of_le (by simp)).comp (s, t) (hsu t ht))).of_le one_le_two
  have hδ := hω.tendstoUniformlyOn_sliceDefect_comp_of_floerOperator_eq_zero φ hform hBφ
    (fun t y hy ↦ (hJJ' t y hy).self_of_nhds) hHH' hJ'.continuous
    (fun t _ _ ↦ (hslice t).differentiable (by norm_num) _)
    (hu.mono fun _ h t ht ↦ (h t ht).mdifferentiableAt (by simp)) huB hF isCompact_Icc
    hxc.continuousOn hux hs
  obtain ⟨C, hC, U, hU, hest⟩ :=
    ω₀.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq hH'
      hxc hJ' hJx hdet hφu hux hδ
  refine ⟨C, hC, U ∩ {s | (∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u (s, t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ B) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) = 0},
    inter_mem hU ((hu.and huB).and hF |>.mono fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩),
    fun ξ Ξ hΞ hper a b hab hUab ha hb hξ ↦ ?_⟩
  -- On the rectangle the manifold operator is read as the coordinate operator.
  have hcongr : ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1,
      ‖mvfderiv I φ (u z)
          (ω.floerLinearization cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z) -
            δ • Ξ z‖ ^ 2 =
        ‖ω₀.floerLinearization (fun w y ↦ (J' w.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) Ξ z - δ • Ξ z‖ ^ 2 := by
    rintro ⟨s, t⟩ hz
    obtain ⟨hsu, hsB, hsF⟩ := (hUab hz.1).2
    rw [hω.mvfderiv_floerLinearization_eq_of_cylindrical
      (Jt' := fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap) cov htor φ hform (hsu t hz.2)
      (hBφ (hsB t hz.2)) hΞ.contDiffAt (hξ _ hz) (hJJ' t _ (hsB t hz.2)) (hHH' t _ (hsB t hz.2))
      (hJ t _ (hsB t hz.2)) ((hJ'.comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero _) (hslice t).contDiffAt (hsF t hz.2)]
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hcongr]
  exact hest hΞ hper hab (fun s hs ↦ (hUab hs).1) ha hb

/-- **The end estimate on a manifold.** Under the hypotheses of
`IsNondegenerate.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le` on the
times `T = [0, 1]`, let the coordinate loops `φ ∘ u(s, ·)` converge uniformly along `l` to an
orbit `x` of `H'`, with `x(0)` a nondegenerate fixed point of the time-one map of a globally
Lipschitz suspension, along which `J'` is `ω₀`-compatible, while `∂_s (φ ∘ u)` tends uniformly to
zero. Then there are a constant `C ≥ 0` and a set `U ∈ l` of slices such that every vector field
`ξ` along `u` whose reading `Ξ = dφ ξ` near `[a, b] × [0, 1]` is `C²`, of period one in `t` and
vanishes on the slices `s = a` and `s = b` with `[a, b] ⊆ U`, satisfies

`∫ (‖∂s Ξ‖² + ‖∂t Ξ‖² + ‖Ξ‖²) ≤ C ∫ ‖dφ (D_u ξ)‖²`

over `[a, b] × [0, 1]`. This is the case `δ = 0` of the weighted end estimate
`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq`. -/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq
    (hω : ω.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.IsTorsionFree) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hBφ : B ⊆ φ.source)
    (hJJ' : ∀ t, ∀ y ∈ B, ∀ᶠ y' in 𝓝 y, ∀ v,
      mvfderiv I φ y' (J t y' v) = J' t (φ y') (mvfderiv I φ y' v))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hJ : ∀ t, ∀ y ∈ B, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J t x)) y)
    (hJ' : ContDiff ℝ 1 fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH' : ContDiff ℝ 2 (uncurry H')) {K : ℝ≥0}
    (hX : LipschitzWith K (ω₀.timeDependentHamiltonianSuspension H'))
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u (s, t))
    (huB : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ B)
    (hF : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) = 0)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hX 0 1) (x 0))
    (hJx : ∀ t, ω₀.Compatible (J' t (x t)))
    (hux : TendstoUniformlyOn (fun s t ↦ φ (u (s, t))) x l (Icc 0 1))
    (hs : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (φ ∘ u) (s, t) stdComplexLineReal) 0 l
      (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ∀ w, TangentSpace I (u w)⦄ ⦃Ξ : ℝ × ℝ → V⦄,
      ContDiff ℝ 2 Ξ → (∀ s t, Ξ (s, t + 1) = Ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U → (∀ t, Ξ (a, t) = 0) → (∀ t, Ξ (b, t) = 0) →
      (∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ Ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ Ξ z stdComplexLineImag‖ ^ 2 + ‖Ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
            ‖mvfderiv I φ (u z) (ω.floerLinearization cov (fun w ↦ J w.2) (fun _ _ ↦ 0)
              (fun w ↦ H w.2) u ξ z)‖ ^ 2 := by
  simpa only [zero_smul, sub_zero] using
    hω.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq cov
      htor φ hform hBφ hJJ' hHH' hJ hJ' hH' hu huB hF
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hJx (δ := 0)
      (ω₀.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt hX hH' hx
        hnd _)
      hux hs

end TauCeti.SmoothTwoForm.IsNondegenerate
