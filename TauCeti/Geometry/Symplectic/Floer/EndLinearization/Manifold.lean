/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Chart
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# The linearized Floer operator on a cylindrical end in a manifold

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, such as a closed
symplectic manifold, and let `u` solve the Floer equation

`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0`

on the half-cylinder `s > a`, for the cylindrical datum `K = H_t dt`, as on an end of a Floer
cylinder or pair of pants. Let `D_u` be the covariant linearization of the Floer operator at `u`
for a torsion-free connection (`TauCeti.SmoothTwoForm.floerLinearization`). This file gives the
asymptotic theory of `D_u` on the end when the end lies in a Darboux chart: the manifold
counterparts of the convergence of the linearized operator to the stationary cylinder operator
and of the end estimate of `TauCeti.Geometry.Symplectic.Floer.EndLinearization`.

The chart is a smooth partial diffeomorphism `φ` from `M` onto an open subset of a
finite-dimensional normed space `V` with a constant symplectic form `ω₀`, pulling `ω₀` back to `ω`
on its source, as a Darboux chart
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm`) does. The end of `u`
lies in a set `B ⊆ φ.source`, near whose points the Hamiltonian is read as `H t = H' t ∘ φ` and
the almost complex structures as `dφ ∘ J_t = J'_t ∘ dφ`, for a `C²` Hamiltonian `H'` and a `C¹`
family `J'` of almost complex structures on `V`. A vector field `ξ` along `u` is read in the chart
as `Ξ = dφ ξ`.

* **The operator in the chart** (`IsNondegenerate.mvfderiv_floerLinearization_eq_of_cylindrical`,
  in the namespace `TauCeti.SmoothTwoForm`): on the end, `dφ (D_u ξ) = D'_(φ ∘ u) Ξ`, where `D'`
  is the linearization of the coordinate Floer operator on `(V, ω₀)` for `K' = H'_t dt` and `J'`.
  This is `IsNondegenerate.floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq`, in
  the same namespace, with the regularity of the cylindrical data discharged once along the end.
* **Convergence to the end operator**
  (`IsNondegenerate.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le`): if the
  coordinate loops `φ ∘ u(s, ·)` converge uniformly to a loop `x` and `∂_s (φ ∘ u)` tends uniformly
  to zero, then for every `ε > 0`, eventually along the end,

  `‖dφ (D_u ξ) - D_x Ξ‖ ≤ ε (‖∂_t Ξ‖ + ‖Ξ‖)`,

  where `D_x = ∂_s + J'_t(x) (∂_t - dX_{H'_t}(x))` is the stationary cylinder operator of `x`
  (`TauCeti.Floer.stationaryCylinderOperator`).
* **The end estimate** (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq`, and
  `exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq` without weight):
  if moreover `x` is a nondegenerate orbit of `H'` along which `J'` is `ω₀`-compatible, there are
  `C ≥ 0` and a neighbourhood `U` of the end such that every vector field `ξ` along `u` whose
  reading `Ξ` is `C²`, of period one in `t` and vanishes on two slices `s = a'`, `s = b'` with
  `[a', b'] ⊆ U` satisfies

  `∫ (‖∂_s Ξ‖² + ‖∂_t Ξ‖² + ‖Ξ‖²) ≤ C ∫ ‖dφ (D_u ξ)‖²`

  over `[a', b'] × [0, 1]`, and the same with `dφ (D_u ξ) - δ Ξ` for every weight `δ` for which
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
  {a : ℝ}

/-- **The linearized operator on a cylindrical end, read in a Darboux chart.** Let `φ` be a smooth
partial diffeomorphism from `M` onto an open subset of `V` pulling `ω₀` back to `ω` on its source,
and `B ⊆ φ.source` a set near whose points the Hamiltonian `H_t` and the endomorphisms `J_t` are
read in the chart as a `C²` Hamiltonian `H'_t` and a `C¹` family `J'_t` of almost complex
structures. Let `u` be `C²` at `z`, with `u z ∈ B`, and solve the Floer equation at `z` for the
cylindrical datum `K = H_t dt`. Then for every torsion-free connection and every vector field `ξ`
along `u` whose reading `Ξ = dφ ξ` near `z` is `C²` at `z`, the differential of `φ` carries the
covariant linearization `D_u ξ` to the linearization of the coordinate Floer operator for
`K' = H'_t dt` and `J'` at `φ ∘ u`:

`dφ (D_u ξ) = D'_(φ ∘ u) Ξ`. -/
theorem mvfderiv_floerLinearization_eq_of_cylindrical (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hBφ : B ⊆ φ.source)
    (hJJ' : ∀ t, ∀ y ∈ B, ∀ᶠ y' in 𝓝 y, ∀ v,
      mvfderiv I φ y' (J t y' v) = J' t (φ y') (mvfderiv I φ y' v))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hJ : ∀ t, ∀ y ∈ B, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J t x)) y)
    (hJ' : ContDiff ℝ 1 fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH' : ContDiff ℝ 2 (uncurry H')) {z : ℝ × ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z)
    (huB : u z ∈ B)
    (hF : ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0)
    {ξ : ∀ w, TangentSpace I (u w)} {Ξ : ℝ × ℝ → V} (hΞ : ContDiffAt ℝ 2 Ξ z)
    (hξ : ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w) :
    mvfderiv I φ (u z)
        (ω.floerLinearization cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z) =
      ω₀.floerLinearization (fun w y ↦ (J' w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) Ξ z := by
  have hslice : ContDiff ℝ 1 fun y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap :=
    hJ'.comp (contDiff_const.prodMk contDiff_id)
  have hH'z : ContDiff ℝ 2 (H' z.2) := hH'.comp (contDiff_const.prodMk contDiff_id)
  -- Near `u z`, `H_t` is the `C²` function `H'_t ∘ φ`, so its Hamiltonian vector field is
  -- differentiable there.
  have hφ : ContMDiffAt I 𝓘(ℝ, V) 2 φ (u z) :=
    ((φ.contMDiffOn (u z) (hBφ huB)).contMDiffAt (φ.open_source.mem_nhds (hBφ huB))).of_le
      (by simp)
  have hHz : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) (1 + 1) (uncurry fun (_ : ℝ) ↦ H z.2) (0, u z) := by
    rw [one_add_one_eq_two]
    exact ((hH'z.contMDiff.contMDiffAt.comp _ hφ).congr_of_eventuallyEq
      (hHH' z.2 _ huB)).comp (0, u z) contMDiffAt_snd
  exact hω.floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq cov htor φ hform hu
    (hBφ huB) hΞ hξ (hJJ' z.2 _ huB) (Eventually.of_forall fun _ ↦ rfl) (hHH' z.2 _ huB)
    (hJ z.2 _ huB)
    ((hω.contMDiff_hamiltonianVectorField (n := 1) (by simp) contMDiff_const).mdifferentiableAt
      one_ne_zero)
    (((hω.contMDiffAt_hamiltonianVectorField_uncurry (n := 1) (by simp) hHz).comp (u z)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero)
    (hslice.differentiable one_ne_zero _) contDiffAt_const hH'z.contDiffAt hF

/-- On the end, the coordinate map `φ ∘ u` solves the coordinate Floer equation for
`K' = H'_t dt` and `J'`. -/
private theorem floerOperator_comp_eq_zero_of_cylindrical (hω : ω.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hBφ : B ⊆ φ.source)
    (hJJ' : ∀ t, ∀ y ∈ B, ∀ᶠ y' in 𝓝 y, ∀ v,
      mvfderiv I φ y' (J t y' v) = J' t (φ y') (mvfderiv I φ y' v))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 2 (uncurry H')) {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) (huB : u z ∈ B)
    (hF : ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0) :
    ω₀.floerOperator (fun w y ↦ (J' w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H' w.2) (φ ∘ u) z = 0 := by
  have hsrc := hBφ huB
  have hφ : MDifferentiableAt I 𝓘(ℝ, V) φ (u z) :=
    ((φ.contMDiffOn (u z) hsrc).contMDiffAt (φ.open_source.mem_nhds hsrc)).mdifferentiableAt
      (by simp)
  have hH'z : ContDiff ℝ 2 (H' z.2) := hH'.comp (contDiff_const.prodMk contDiff_id)
  rw [hω.floerOperator_comp (J := fun w ↦ J w.2)
    (J' := fun w y ↦ (J' w.2 y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    (Kt := fun w ↦ H w.2) (Ks' := fun _ _ ↦ 0) (Kt' := fun w ↦ H' w.2) hu hφ
    (φ.bijective_mvfderiv (by simp) hsrc).surjective
    (hform _ hsrc) (Eventually.of_forall fun _ ↦ rfl) (hHH' z.2 _ huB)
    (differentiableAt_const _) (hH'z.differentiable (by norm_num) _)
    (hJJ' z.2 _ huB).self_of_nhds, hF, map_zero]

/-- **The linearized operator on a manifold end converges to the stationary cylinder operator.**
Let `φ` be a smooth partial diffeomorphism from `M` onto an open subset of `V` pulling `ω₀` back to
`ω` on its source, and let `u` be a `C²` solution of the Floer equation on the half-cylinder
`s > a` for the cylindrical datum `K = H_t dt`, with values in a set `B ⊆ φ.source` near whose
points `H_t` and `J_t` are read in the chart as a `C²` Hamiltonian `H'_t` and a `C¹` family `J'_t`.
Suppose that the coordinate loops `φ ∘ u(s, ·)` converge uniformly on a compact set `T` of times to
a loop `x` continuous on `T`, while `∂_s (φ ∘ u)` tends uniformly to zero on `T`. Then for every
`ε > 0`, eventually as `s → ∞`, at every `t ∈ T` and for every vector field `ξ` along `u` whose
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
    (hH' : ContDiff ℝ 2 (uncurry H')) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioi a ×ˢ univ))
    (huB : ∀ w : ℝ × ℝ, a < w.1 → u w ∈ B)
    (hF : ∀ w : ℝ × ℝ, a < w.1 →
      ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u w = 0)
    {T : Set ℝ} (hT : IsCompact T) {x : ℝ → V} (hx : ContinuousOn x T)
    (hux : TendstoUniformlyOn (fun s t ↦ φ (u (s, t))) x atTop T)
    (hs : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (φ ∘ u) (s, t) stdComplexLineReal) 0 atTop T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ∈ T, ∀ (ξ : ∀ w, TangentSpace I (u w)) (Ξ : ℝ × ℝ → V),
      ContDiffAt ℝ 2 Ξ (s, t) → (∀ᶠ w in 𝓝 (s, t), mvfderiv I φ (u w) (ξ w) = Ξ w) →
      ‖mvfderiv I φ (u (s, t))
            (ω.floerLinearization cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ (s, t)) -
          Floer.stationaryCylinderOperator (fun t ↦ J' t (x t))
            (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) Ξ (s, t)‖ ≤
        ε * (‖fderiv ℝ Ξ (s, t) stdComplexLineImag‖ + ‖Ξ (s, t)‖) := by
  have hopen : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  -- The slice defect of the coordinate map tends to zero, since it solves the Floer equation.
  have hδ := ω₀.tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero hJ'.continuous hT hx hux
    ((eventually_gt_atTop a).mono fun s hs t _ ↦
      floerOperator_comp_eq_zero_of_cylindrical hω φ hform hBφ hJJ' hHH' hH'
        (((hu (s, t) ⟨mem_Ioi.2 hs, mem_univ t⟩).contMDiffAt
          (hopen.mem_nhds ⟨mem_Ioi.2 hs, mem_univ t⟩)).mdifferentiableAt
          (by simp)) (huB _ hs) (hF _ hs)) hs
  filter_upwards [ω₀.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le hJ' hH' hT
    hx hux hδ hε, eventually_gt_atTop a] with s hs has t ht ξ Ξ hΞ hξ
  rw [hω.mvfderiv_floerLinearization_eq_of_cylindrical cov htor φ hform hBφ hJJ' hHH' hJ hJ' hH'
    ((hu (s, t) ⟨mem_Ioi.2 has, mem_univ t⟩).contMDiffAt
      (hopen.mem_nhds ⟨mem_Ioi.2 has, mem_univ t⟩)) (huB _ has)
    (hF _ has) hΞ hξ]
  exact hs t ht Ξ

/-- **The weighted end estimate on a manifold.** Under the hypotheses of
`IsNondegenerate.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le`, let the
coordinate loops `φ ∘ u(s, ·)` converge uniformly to a continuous loop `x` along which `J'` is
`ω₀`-compatible, while `∂_s (φ ∘ u)` tends uniformly to zero, and let `δ` be a weight for which
`S_δ = dX_{H'_t}(x(t)) - δ J'_t(x(t))` has a nondegenerate return map. Then there are a constant
`C ≥ 0` and a set `U` of slices, a neighbourhood of the end, such that every vector field `ξ`
along `u` whose reading `Ξ = dφ ξ` on the end is `C²`, of period one in `t` and vanishes on the
slices `s = a'` and `s = b'` with `[a', b'] ⊆ U`, satisfies

`∫ (‖∂s Ξ‖² + ‖∂t Ξ‖² + ‖Ξ‖²) ≤ C ∫ ‖dφ (D_u ξ) - δ Ξ‖²`

over `[a', b'] × [0, 1]`. -/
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
    (hH' : ContDiff ℝ 2 (uncurry H')) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioi a ×ˢ univ))
    (huB : ∀ w : ℝ × ℝ, a < w.1 → u w ∈ B)
    (hF : ∀ w : ℝ × ℝ, a < w.1 →
      ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u w = 0)
    {x : ℝ → V} (hxc : Continuous x) (hJx : ∀ t, ω₀.Compatible (J' t (x t))) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t) -
        δ • (J' t (x t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (hux : TendstoUniformlyOn (fun s t ↦ φ (u (s, t))) x atTop (Icc 0 1))
    (hs : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (φ ∘ u) (s, t) stdComplexLineReal) 0 atTop
      (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ atTop, ∀ ⦃ξ : ∀ w, TangentSpace I (u w)⦄ ⦃Ξ : ℝ × ℝ → V⦄,
      ContDiff ℝ 2 Ξ → (∀ s t, Ξ (s, t + 1) = Ξ (s, t)) →
      (∀ w : ℝ × ℝ, a < w.1 → mvfderiv I φ (u w) (ξ w) = Ξ w) →
      ∀ ⦃a' b' : ℝ⦄, a' ≤ b' → Icc a' b' ⊆ U → (∀ t, Ξ (a', t) = 0) → (∀ t, Ξ (b', t) = 0) →
        ∫ z in Icc a' b' ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ Ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ Ξ z stdComplexLineImag‖ ^ 2 + ‖Ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a' b' ×ˢ Icc (0 : ℝ) 1, ‖mvfderiv I φ (u z)
            (ω.floerLinearization cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z) -
              δ • Ξ z‖ ^ 2 := by
  have hopen : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have huz : ∀ w : ℝ × ℝ, a < w.1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u w := fun w hw ↦
    (hu w ⟨mem_Ioi.2 hw, mem_univ _⟩).contMDiffAt (hopen.mem_nhds ⟨mem_Ioi.2 hw, mem_univ _⟩)
  -- The coordinate map is `C¹` on the end and its slice defect tends to zero.
  have hφu : ContDiffOn ℝ 2 (φ ∘ u) (Ioi a ×ˢ univ) :=
    φ.contDiffOn_comp_of_contMDiffOn (WithTop.coe_le_coe.2 le_top) hu fun w hw ↦
      hBφ (huB w hw.1)
  have hφu' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (φ ∘ u) (s, t) :=
    (eventually_gt_atTop a).mono fun s hs t _ ↦
      ((hφu (s, t) ⟨mem_Ioi.2 hs, mem_univ t⟩).contDiffAt
        (hopen.mem_nhds ⟨mem_Ioi.2 hs, mem_univ t⟩)).of_le
        (by norm_num)
  have hδ := ω₀.tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero hJ'.continuous
    isCompact_Icc hxc.continuousOn hux
    ((eventually_gt_atTop a).mono fun s hs t _ ↦
      floerOperator_comp_eq_zero_of_cylindrical hω φ hform hBφ hJJ' hHH' hH'
        ((huz _ hs).mdifferentiableAt (by simp)) (huB _ hs) (hF _ hs)) hs
  obtain ⟨C, hC, U, hU, hest⟩ :=
    ω₀.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq hH'
      hxc hJ' hJx hdet hφu' hux hδ
  refine ⟨C, hC, U ∩ Ioi a, inter_mem hU (Ioi_mem_atTop a),
    fun ξ Ξ hΞ hper hξ a' b' hab hUab ha hb ↦ ?_⟩
  -- On the rectangle the manifold operator is read as the coordinate operator.
  have hcongr : ∀ z ∈ Icc a' b' ×ˢ Icc (0 : ℝ) 1,
      ‖mvfderiv I φ (u z)
          (ω.floerLinearization cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z) -
            δ • Ξ z‖ ^ 2 =
        ‖ω₀.floerLinearization (fun w y ↦ (J' w.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) Ξ z - δ • Ξ z‖ ^ 2 := by
    intro z hz
    have hza : a < z.1 := (hUab hz.1).2
    rw [hω.mvfderiv_floerLinearization_eq_of_cylindrical cov htor φ hform hBφ hJJ' hHH' hJ hJ'
      hH' (huz z hza) (huB z hza) (hF z hza) hΞ.contDiffAt
      (Filter.mem_of_superset ((isOpen_Ioi.preimage continuous_fst).mem_nhds hza)
        fun w hw ↦ hξ w hw)]
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hcongr]
  exact hest hΞ hper hab (fun s hs ↦ (hUab hs).1) ha hb

/-- **The end estimate on a manifold.** Under the hypotheses of
`IsNondegenerate.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le`, let the
coordinate loops `φ ∘ u(s, ·)` converge uniformly to an orbit `x` of `H'`, with `x(0)` a
nondegenerate fixed point of the time-one map of a globally Lipschitz suspension, along which `J'`
is `ω₀`-compatible, while `∂_s (φ ∘ u)` tends uniformly to zero. Then there are a constant `C ≥ 0`
and a set `U` of slices, a neighbourhood of the end, such that every vector field `ξ` along `u`
whose reading `Ξ = dφ ξ` on the end is `C²`, of period one in `t` and vanishes on the slices
`s = a'` and `s = b'` with `[a', b'] ⊆ U`, satisfies

`∫ (‖∂s Ξ‖² + ‖∂t Ξ‖² + ‖Ξ‖²) ≤ C ∫ ‖dφ (D_u ξ)‖²`

over `[a', b'] × [0, 1]`. This is the case `δ = 0` of the weighted end estimate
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
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioi a ×ˢ univ))
    (huB : ∀ w : ℝ × ℝ, a < w.1 → u w ∈ B)
    (hF : ∀ w : ℝ × ℝ, a < w.1 →
      ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u w = 0)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hX 0 1) (x 0))
    (hJx : ∀ t, ω₀.Compatible (J' t (x t)))
    (hux : TendstoUniformlyOn (fun s t ↦ φ (u (s, t))) x atTop (Icc 0 1))
    (hs : TendstoUniformlyOn (fun s t ↦ fderiv ℝ (φ ∘ u) (s, t) stdComplexLineReal) 0 atTop
      (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ atTop, ∀ ⦃ξ : ∀ w, TangentSpace I (u w)⦄ ⦃Ξ : ℝ × ℝ → V⦄,
      ContDiff ℝ 2 Ξ → (∀ s t, Ξ (s, t + 1) = Ξ (s, t)) →
      (∀ w : ℝ × ℝ, a < w.1 → mvfderiv I φ (u w) (ξ w) = Ξ w) →
      ∀ ⦃a' b' : ℝ⦄, a' ≤ b' → Icc a' b' ⊆ U → (∀ t, Ξ (a', t) = 0) → (∀ t, Ξ (b', t) = 0) →
        ∫ z in Icc a' b' ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ Ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ Ξ z stdComplexLineImag‖ ^ 2 + ‖Ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a' b' ×ˢ Icc (0 : ℝ) 1,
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
