/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.UniformlyLocal.TubeChart
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TubeChange
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Nonlinear changes of tube in the mixed semiclassical Sobolev norms

Let `E` be a finite-dimensional real inner product space and `V` a subspace of `E`, the normal
directions of a tube around the zero section `Vᗮ`. Fields near the zero section are measured at
the scale `h` by the mixed semiclassical Sobolev norms `‖f‖_{j,h,V}`
(`Submodule.mixedSemiclassicalSobolevNorm`), which weight each normal derivative by `h`. In the
rescaled normal coordinate, read through the normal dilation `N_h = Submodule.normalDilation V h`,
a change of tube chart `Φ` becomes `Φ'_h = N_h⁻¹ ∘ Φ ∘ N_h`, and the mixed norms of `f` and `f ∘ Φ`
are comparable with a constant independent of `h` as soon as `Φ'_h` is a change of variables with
derivative and Jacobian bounds independent of `h`
(`Submodule.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le`).

A fibrewise linear chart commutes with the normal dilations, so it is its own rescaled chart. This
file treats a general, nonlinear change of tube: a `C^(j+1)` map `Φ`, injective on an open set `Ω`,
that maps the zero section into itself and whose derivative is invertible along it. For an open
set `U` with compact closure whose base points `P_{Vᗮ} x` lie in `Ω`, there are `h₀ > 0`
and constants `L`, `c > 0` such that for every `0 < h ≤ h₀` the rescaled chart `Φ'_h` is a change of
variables of order `j` on `U` with derivatives of orders `1` through `j` bounded by `L` and
Jacobian determinant at least `c`
(`Submodule.exists_pos_forall_isChangeOfVariables_normalDilation_inv_comp_comp`). Consequently the
mixed norms at scale `h ≤ h₀` of fields with `f ∘ Φ` supported in `N_h '' U` satisfy
`‖f ∘ Φ‖_{j,h,V} ≤ C ‖f‖_{j,h,V}` with `C` independent of `h`
(`Submodule.exists_pos_forall_mixedSemiclassicalSobolevNorm_comp_le_of_mapsTo_orthogonal`). For
`U` the part of the tube `‖P_V x‖ < R` over a bounded open set of base points, these are the fields
supported in the thin tube `‖P_V x‖ < R h`. When `j ≥ 1` and `U` is convex, the first derivative
bound makes the rescaled charts Lipschitz on `U` uniformly in `h`, and the uniformly local mixed
norms (`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm`) are stable in the same way, up to
the change of cutoff of
`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset`
(`exists_pos_forall_uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_mapsTo_orthogonal`).

The Jacobian determinant of `Φ'_h` at `x` is that of `Φ` at `N_h x`, a point within `h ‖P_V x‖` of
the zero section. In the splitting `E = Vᗮ × V`, `(z, w) ↦ z + w`, the rescaled chart `Φ'_h` is the
normal dilation map `(z, w) ↦ (g₁(z, h w), h⁻¹ g₂(z, h w))` of `Φ` read in the splitting
(`TauCeti.normalDilationMap`), whose derivatives are bounded uniformly in small `h` because `Φ`
preserves the zero section
(`TauCeti.exists_eventually_forall_norm_iteratedFDeriv_normalDilationMap_le`).

## Main results

* `Submodule.exists_pos_forall_isChangeOfVariables_normalDilation_inv_comp_comp`: the rescaled
  charts of a nonlinear change of tube are changes of variables with constants uniform in small `h`.
* `Submodule.exists_pos_forall_mixedSemiclassicalSobolevNorm_comp_le_of_mapsTo_orthogonal`: the
  mixed semiclassical norms of fields supported near the zero section are stable under a nonlinear
  change of tube, uniformly in small `h`.
* `exists_pos_forall_uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_mapsTo_orthogonal`, in
  `Submodule`: the same for the uniformly local mixed norms, on a convex chart domain.

## References

* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set Topology TopologicalSpace
open scoped NNReal

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (V : Submodule ℝ E)

/-! ### The splitting `E = Vᗮ × V` -/

/-- The splitting `Vᗮ × V ≃ E`, `(z, w) ↦ z + w`, of `E` into the zero section and the normal
directions. -/
private def splitEquiv : (Vᗮ × V) ≃L[ℝ] E :=
  (Vᗮ.prodEquivOfIsCompl V V.isCompl_orthogonal.symm).toContinuousLinearEquiv

private theorem splitEquiv_apply (p : Vᗮ × V) : V.splitEquiv p = (p.1 : E) + p.2 :=
  (rfl)

/-- A point of `E` lies on the zero section exactly when its normal component vanishes. -/
private theorem splitEquiv_symm_snd_eq_zero_iff (x : E) :
    (V.splitEquiv.symm x).2 = 0 ↔ x ∈ Vᗮ :=
  prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ V.isCompl_orthogonal.symm

/-- The base component of a point is its orthogonal projection onto the zero section. -/
private theorem coe_splitEquiv_symm_fst (x : E) :
    ((V.splitEquiv.symm x).1 : E) = Vᗮ.starProjection x := by
  conv_rhs => rw [← V.splitEquiv.apply_symm_apply x, splitEquiv_apply]
  rw [map_add, (Vᗮ.starProjection_eq_self_iff).2 (V.splitEquiv.symm x).1.property,
    (Vᗮ.starProjection_apply_eq_zero_iff).2 (V.le_orthogonal_orthogonal
      (V.splitEquiv.symm x).2.property),
    add_zero]

/-- Read in the splitting, the normal dilation by `t` is `(z, w) ↦ (z, t w)`. -/
private theorem normalDilation_splitEquiv (t : ℝ) (p : Vᗮ × V) :
    V.normalDilation t (V.splitEquiv p) = V.splitEquiv (p.1, t • p.2) := by
  rw [splitEquiv_apply, splitEquiv_apply, coe_smul]
  exact V.normalDilation_add_of_mem_orthogonal p.1.property p.2.property t

/-- Read in the splitting, the chart `Φ` conjugated by the normal dilations is the normal dilation
map of `Φ` read in the splitting. -/
private theorem normalDilation_inv_comp_comp_eq (Φ : E → E) (t : ℝ) :
    V.normalDilation t⁻¹ ∘ Φ ∘ V.normalDilation t =
      V.splitEquiv ∘ TauCeti.normalDilationMap (V.splitEquiv.symm ∘ Φ ∘ V.splitEquiv) t ∘
        V.splitEquiv.symm := by
  funext x
  obtain ⟨p, rfl⟩ := V.splitEquiv.surjective x
  have hq := V.splitEquiv.apply_symm_apply (Φ (V.splitEquiv (p.1, t • p.2)))
  simp only [comp_apply, normalDilation_splitEquiv, ContinuousLinearEquiv.symm_apply_apply,
    TauCeti.normalDilationMap_apply]
  rw [← hq, normalDilation_splitEquiv, ContinuousLinearEquiv.symm_apply_apply]

/-- Read in the splitting, a chart that maps the zero section into itself where it meets `Ω` has
vanishing normal component along the zero section. -/
private theorem splitEquiv_symm_comp_comp_snd_eq_zero {Ω : Set E} {Φ : E → E}
    (hΦV : ∀ x ∈ Ω, x ∈ Vᗮ → Φ x ∈ Vᗮ) (z : Vᗮ) (hz : (z, (0 : V)) ∈ V.splitEquiv ⁻¹' Ω) :
    ((V.splitEquiv.symm ∘ Φ ∘ V.splitEquiv) (z, 0)).2 = 0 := by
  have hz' : V.splitEquiv (z, 0) = z := by rw [splitEquiv_apply, ZeroMemClass.coe_zero, add_zero]
  rw [mem_preimage, hz'] at hz
  rw [comp_apply, comp_apply, hz', splitEquiv_symm_snd_eq_zero_iff]
  exact hΦV _ hz z.property

/-! ### The rescaled charts -/

/-- **Uniform derivative bounds for the rescaled charts.** If `Φ` is `C^(j+1)` on an open set `Ω`
and maps the zero section into itself where it meets `Ω`, then for every compact set `K` whose base
points lie in `Ω` the derivatives of orders at most `j` of `N_h⁻¹ ∘ Φ ∘ N_h` are bounded on `K`
uniformly in small `h ≠ 0`. -/
private theorem exists_pos_forall_norm_iteratedFDeriv_normalDilation_inv_comp_comp_le {Ω : Set E}
    (hΩ : IsOpen Ω) {Φ : E → E} {j : ℕ} (hΦ : ContDiffOn ℝ (j + 1) Φ Ω)
    (hΦV : ∀ x ∈ Ω, x ∈ Vᗮ → Φ x ∈ Vᗮ) {K : Set E} (hK : IsCompact K)
    (hKΩ : ∀ x ∈ K, Vᗮ.starProjection x ∈ Ω) :
    ∃ ε > 0, ∃ L, ∀ h, h ≠ 0 → |h| < ε → ∀ i ≤ j, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (V.normalDilation h⁻¹ ∘ Φ ∘ V.normalDilation h) x‖ ≤ L := by
  set σ := V.splitEquiv
  set g := σ.symm ∘ Φ ∘ σ
  have hg : ContDiffOn ℝ (j + 1) g (σ ⁻¹' Ω) :=
    σ.symm.contDiff.comp_contDiffOn (hΦ.comp σ.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hKg : ∀ p ∈ σ.symm '' K, (p.1, (0 : V)) ∈ σ ⁻¹' Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, splitEquiv_apply, ZeroMemClass.coe_zero, add_zero, coe_splitEquiv_symm_fst]
    exact hKΩ x hx
  have hM : ∀ i ∈ Finset.range (j + 1), ∃ M, ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ p ∈ σ.symm '' K,
      ‖iteratedFDeriv ℝ i (TauCeti.normalDilationMap g a) p‖ ≤ M := fun i hi ↦
    TauCeti.exists_eventually_forall_norm_iteratedFDeriv_normalDilationMap_le
      (hΩ.preimage σ.continuous) hg (V.splitEquiv_symm_comp_comp_snd_eq_zero hΦV)
      (by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
      (hK.image σ.symm.continuous) hKg
  choose! M hM using hM
  obtain ⟨ε, hε, hεM⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((eventually_all_finset _).2 hM))
  set A := ‖(σ : (Vᗮ × V) →L[ℝ] E)‖
  set B := ‖(σ.symm : E →L[ℝ] (Vᗮ × V))‖
  refine ⟨ε, hε, A * ∑ i ∈ Finset.range (j + 1), B ^ i * |M i|, fun h hh hhε i hij x hx ↦ ?_⟩
  have hi : i ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hij)
  have hall : ∀ i ∈ Finset.range (j + 1), ∀ p ∈ σ.symm '' K,
      ‖iteratedFDeriv ℝ i (TauCeti.normalDilationMap g h) p‖ ≤ M i :=
    hεM (show dist h 0 < ε by rwa [Real.dist_0_eq_abs]) (mem_compl_singleton_iff.2 hh)
  have hbound := hall i hi _ (mem_image_of_mem _ hx)
  rw [normalDilation_inv_comp_comp_eq, σ.iteratedFDeriv_comp_left]
  calc _ ≤ A * ‖iteratedFDeriv ℝ i (TauCeti.normalDilationMap g h ∘ σ.symm) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ A * (B ^ i * |M i|) := by
        gcongr
        exact (σ.symm.norm_iteratedFDeriv_comp_right_le _ x i).trans
          (by gcongr; exact hbound.trans (le_abs_self _))
    _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun i ↦ B ^ i * |M i|) (fun _ _ ↦ by positivity) hi

/-- **The rescaled points stay in a region where the Jacobian is bounded below.** If `Φ` is `C¹`
on an open set `Ω` with invertible derivative at the base points `P_{Vᗮ} x`, `x ∈ K`, of a compact
set `K`, which lie in `Ω`, then for small `h` the points `N_h x`, `x ∈ K`, lie in `Ω` and the
Jacobian determinant of `Φ` there is bounded below by a positive constant. -/
private theorem exists_pos_forall_normalDilation_mem_and_le_abs_det {Ω : Set E} (hΩ : IsOpen Ω)
    {Φ : E → E} (hΦ : ContDiffOn ℝ 1 Φ Ω) {K : Set E} (hK : IsCompact K)
    (hKΩ : ∀ x ∈ K, Vᗮ.starProjection x ∈ Ω)
    (hdet : ∀ x ∈ K, (fderiv ℝ Φ (Vᗮ.starProjection x)).det ≠ 0) :
    ∃ ε > 0, ∃ c > 0, ∀ h, |h| < ε → ∀ x ∈ K,
      V.normalDilation h x ∈ Ω ∧ c ≤ |(fderiv ℝ Φ (V.normalDilation h x)).det| := by
  have hcont : ContinuousOn (fun y ↦ |(fderiv ℝ Φ y).det|) Ω :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hΦ.continuousOn_fderiv_of_isOpen hΩ le_rfl)).abs
  -- The Jacobian is bounded below by `c₀` on the compact set of base points, hence by `c₀ / 2` on
  -- an open neighbourhood `W` of it, which contains a thickening.
  have hK' : IsCompact (Vᗮ.starProjection '' K) := hK.image Vᗮ.starProjection.continuous
  have hK'Ω : Vᗮ.starProjection '' K ⊆ Ω := image_subset_iff.2 hKΩ
  obtain ⟨c₀, hc₀, hc₀K⟩ := hK'.exists_forall_le' (hcont.mono hK'Ω)
    (a := 0) (by rintro _ ⟨x, hx, rfl⟩; exact abs_pos.2 (hdet x hx))
  have hW := hcont.isOpen_inter_preimage hΩ (isOpen_Ioi (a := c₀ / 2))
  obtain ⟨δ, hδ, hδW⟩ := hK'.exists_thickening_subset_open hW fun y hy ↦
    ⟨hK'Ω hy, by simp only [mem_preimage, mem_Ioi]; linarith [hc₀K y hy]⟩
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn V.starProjection.continuous.continuousOn
  refine ⟨δ / (|R| + 1), by positivity, c₀ / 2, by positivity, fun h hh x hx ↦ ?_⟩
  -- `N_h x` lies within `|h| ‖P_V x‖ < δ` of the base point `P_{Vᗮ} x`.
  have hdist : dist (V.normalDilation h x) (Vᗮ.starProjection x) < δ := by
    rw [normalDilation_apply, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |h| * ‖V.starProjection x‖ ≤ |h| * (|R| + 1) := by
          gcongr; linarith [hR x hx, le_abs_self R]
      _ < δ := (lt_div_iff₀ (by positivity)).1 hh
  have hmem := hδW (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hx, hdist⟩)
  exact ⟨hmem.1, le_of_lt hmem.2⟩

/-- **The rescaled charts of a nonlinear change of tube are uniformly controlled.** Let `Φ` be
`C^(j+1)` and injective on an open set `Ω`, mapping the zero section `Vᗮ` into itself where it meets
`Ω`. Let `U` be an open set with compact closure whose base points `P_{Vᗮ} x` lie in `Ω` and at
which the derivative of `Φ` is invertible. Then there are `h₀ > 0` and constants `L` and `c` such
that for every `0 < h ≤ h₀` the chart read in the rescaled normal coordinate,
`N_h⁻¹ ∘ Φ ∘ N_h` with `N_h = normalDilation V h`, is a change of variables of order `j` on `U`,
with derivatives of orders `1` through `j` bounded by `L` and Jacobian determinant at least
`c > 0`. -/
theorem exists_pos_forall_isChangeOfVariables_normalDilation_inv_comp_comp {Ω : Set E}
    (hΩ : IsOpen Ω) {Φ : E → E} {j : ℕ} (hΦ : ContDiffOn ℝ (j + 1) Φ Ω)
    (hΦV : ∀ x ∈ Ω, x ∈ Vᗮ → Φ x ∈ Vᗮ) (hinj : InjOn Φ Ω) {U : Opens E}
    (hU : IsCompact (closure (U : Set E)))
    (hUΩ : ∀ x ∈ closure (U : Set E), Vᗮ.starProjection x ∈ Ω)
    (hdet : ∀ x ∈ closure (U : Set E), (fderiv ℝ Φ (Vᗮ.starProjection x)).det ≠ 0) :
    ∃ h₀ > 0, ∃ L c, ∀ h, 0 < h → h ≤ h₀ →
      TauCeti.Wkp.IsChangeOfVariables j U ⊤ (V.normalDilation h⁻¹ ∘ Φ ∘ V.normalDilation h) L
        c := by
  have hΦ1 : ContDiffOn ℝ 1 Φ Ω := hΦ.of_le le_add_self
  obtain ⟨ε₁, hε₁, L, hL⟩ :=
    V.exists_pos_forall_norm_iteratedFDeriv_normalDilation_inv_comp_comp_le hΩ hΦ hΦV hU hUΩ
  obtain ⟨ε₂, hε₂, c, hc, hgood⟩ :=
    V.exists_pos_forall_normalDilation_mem_and_le_abs_det hΩ hΦ1 hU hUΩ hdet
  refine ⟨min ε₁ ε₂ / 2, by positivity, L, c, fun h hh hh₀ ↦ ?_⟩
  have hε : |h| < ε₁ ∧ |h| < ε₂ := by
    rw [abs_of_pos hh]
    exact ⟨by linarith [min_le_left ε₁ ε₂], by linarith [min_le_right ε₁ ε₂]⟩
  have hgoodU (x) (hx : x ∈ (U : Set E)) := hgood h hε.2 x (subset_closure hx)
  have hmaps : MapsTo (V.normalDilation h) U Ω := fun x hx ↦ (hgoodU x hx).1
  have hdiff : ∀ x ∈ (U : Set E), DifferentiableAt ℝ Φ (V.normalDilation h x) := fun x hx ↦
    (hΦ1.differentiableOn one_ne_zero _ (hmaps hx)).differentiableAt (hΩ.mem_nhds (hmaps hx))
  refine
    { contDiffOn := (V.normalDilation h⁻¹).contDiff.comp_contDiffOn
        ((hΦ.of_le le_self_add).comp (V.normalDilation h).contDiff.contDiffOn hmaps)
      differentiableOn := fun x hx ↦
        ((V.normalDilation h⁻¹).differentiableAt.comp x
          ((hdiff x hx).comp x (V.normalDilation h).differentiableAt)).differentiableWithinAt
      injOn := fun x hx y hy hxy ↦ ?_
      mapsTo := fun _ _ ↦ trivial
      norm_iteratedFDeriv_le := fun i _ hij x hx ↦
        hL h hh.ne' hε.1 i hij x (subset_closure hx)
      pos := hc
      le_abs_det := fun x hx ↦ ?_ }
  · have hxy' := congrArg (V.normalDilation h) hxy
    simp only [comp_apply, V.normalDilation_normalDilation_inv hh.ne'] at hxy'
    have := hinj (hmaps hx) (hmaps hy) hxy'
    rw [← V.normalDilation_inv_normalDilation hh.ne' x, this,
      V.normalDilation_inv_normalDilation hh.ne']
  · have hcomp : V.normalDilation h⁻¹ ∘ Φ ∘ V.normalDilation h =
        (V.normalDilationEquiv hh.ne').symm ∘ Φ ∘ V.normalDilationEquiv hh.ne' := by
      rw [normalDilationEquiv_symm, coeFn_normalDilationEquiv, coeFn_normalDilationEquiv]
    rw [hcomp, ContinuousLinearEquiv.det_fderiv_symm_comp_comp, normalDilationEquiv_apply]
    exact (hgoodU x hx).2

/-! ### The mixed semiclassical norms -/

variable [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Nonlinear change of tube chart in the mixed norm.** Let `Φ` be `C^(j+1)` and injective on an
open set `Ω`, mapping the zero section `Vᗮ` into itself where it meets `Ω`, and let `U` be an open
set with compact closure whose base points `P_{Vᗮ} x` lie in `Ω` and at which the derivative of `Φ`
is invertible. Then there are `h₀ > 0` and `C` such that for every `0 < h ≤ h₀` and every `f` of
class `Cʲ` whose mixed derivatives through total order `j` are square integrable, with `f ∘ Φ`
supported in `N_h '' U`, the mixed derivatives of `f ∘ Φ` through total order `j` are square
integrable and `‖f ∘ Φ‖_{j,h,V} ≤ C ‖f‖_{j,h,V}`. -/
theorem exists_pos_forall_mixedSemiclassicalSobolevNorm_comp_le_of_mapsTo_orthogonal {Ω : Set E}
    (hΩ : IsOpen Ω) {Φ : E → E} {j : ℕ} (hΦ : ContDiffOn ℝ (j + 1) Φ Ω)
    (hΦV : ∀ x ∈ Ω, x ∈ Vᗮ → Φ x ∈ Vᗮ) (hinj : InjOn Φ Ω) {U : Opens E}
    (hU : IsCompact (closure (U : Set E)))
    (hUΩ : ∀ x ∈ closure (U : Set E), Vᗮ.starProjection x ∈ Ω)
    (hdet : ∀ x ∈ closure (U : Set E), (fderiv ℝ Φ (Vᗮ.starProjection x)).det ≠ 0) :
    ∃ h₀ > 0, ∃ C : ℝ, ∀ h, 0 < h → h ≤ h₀ → ∀ f : E → F, ContDiff ℝ j f →
      (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) →
      tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U →
      (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a (f ∘ Φ)) 2) ∧
        V.mixedSemiclassicalSobolevNorm j h (f ∘ Φ) ≤
          C * V.mixedSemiclassicalSobolevNorm j h f := by
  obtain ⟨h₀, hh₀, L, c, hcov⟩ :=
    V.exists_pos_forall_isChangeOfVariables_normalDilation_inv_comp_comp hΩ hΦ hΦV hinj hU hUΩ
      hdet
  refine ⟨h₀, hh₀, (j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j,
    fun h hh hhh₀ f hf hfm hsupp ↦ ?_⟩
  exact V.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le hf hfm hh
    (hcov h hh hhh₀) (fun _ _ ↦ (V.normalDilation_normalDilation_inv hh.ne' _).symm) hsupp

/-- **Nonlinear change of tube chart in the uniformly local mixed norm.** Let `Φ` be `C^(j+1)`,
`j ≥ 1`, and injective on an open set `Ω`, mapping the zero section `Vᗮ` into itself where it meets
`Ω`, and let `U` be a convex open set with compact closure whose base points `P_{Vᗮ} x` lie in `Ω`
and at which the derivative of `Φ` is invertible. Then there are `h₀ > 0` and constants `K` and `C`
such that for every `0 < h ≤ h₀` the following holds. Let `η` be a cutoff of class `Cʲ` supported in
the closed ball of radius `R` with derivatives through order `j` bounded by `B`, and `χ` a compactly
supported cutoff of class `Cʲ` equal to `1` on the closed ball of radius `2 K R`. For `f` of class
`Cʲ` whose `χ`-localizations are bounded above, with `f ∘ Φ` supported in `N_h '' U`, the
`η`-localizations of `f ∘ Φ` are bounded above and
`‖f ∘ Φ‖_{j,h,V,η} ≤ (j + 1)² 8ʲ B C ‖f‖_{j,h,V,χ}`. -/
theorem exists_pos_forall_uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_mapsTo_orthogonal
    {Ω : Set E} (hΩ : IsOpen Ω) {Φ : E → E} {j : ℕ} (hj : 1 ≤ j)
    (hΦ : ContDiffOn ℝ (j + 1) Φ Ω) (hΦV : ∀ x ∈ Ω, x ∈ Vᗮ → Φ x ∈ Vᗮ) (hinj : InjOn Φ Ω)
    {U : Opens E} (hUc : Convex ℝ (U : Set E)) (hU : IsCompact (closure (U : Set E)))
    (hUΩ : ∀ x ∈ closure (U : Set E), Vᗮ.starProjection x ∈ Ω)
    (hdet : ∀ x ∈ closure (U : Set E), (fderiv ℝ Φ (Vᗮ.starProjection x)).det ≠ 0) :
    ∃ h₀ > 0, ∃ (K : ℝ≥0) (C : ℝ), ∀ h, 0 < h → h ≤ h₀ → ∀ {η χ : E → ℝ} {R B : ℝ} (f : E → F),
      ContDiff ℝ j η → support η ⊆ closedBall 0 R →
      (∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B) →
      ContDiff ℝ j χ → HasCompactSupport χ → EqOn χ 1 (closedBall 0 (2 * K * R)) →
      ContDiff ℝ j f → tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U →
      BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y) →
      BddAbove (range fun x ↦
          V.mixedSemiclassicalSobolevNorm j h fun y ↦
            η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) ∧
        V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (f ∘ Φ) ≤
          (j + 1) ^ 2 * 8 ^ j * B * C * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f := by
  obtain ⟨h₀, hh₀, L, c, hcov⟩ :=
    V.exists_pos_forall_isChangeOfVariables_normalDilation_inv_comp_comp hΩ hΦ hΦV hinj hU hUΩ
      hdet
  refine ⟨h₀, hh₀, L.toNNReal, (j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j,
    fun h hh hhh₀ η χ R B f hη hηR hηB hχ hχc hχ1 hf hsupp hb ↦ ?_⟩
  have hcovh := hcov h hh hhh₀
  -- On the convex set `U`, the bound `L` on the first derivative is a Lipschitz constant.
  have hK : LipschitzOnWith L.toNNReal (V.normalDilation h⁻¹ ∘ Φ ∘ V.normalDilation h) U :=
    hUc.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hcovh.differentiableOn x hx).differentiableAt (U.isOpen.mem_nhds hx))
      fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal', ← norm_iteratedFDeriv_one]
        exact (hcovh.norm_iteratedFDeriv_le 1 le_rfl hj x hx).trans (le_max_left _ _)
  exact V.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset hη hηR hηB hχ hχc
    hχ1 hf hh hcovh hK (fun _ _ ↦ (V.normalDilation_normalDilation_inv hh.ne' _).symm) hsupp hb

end Submodule
