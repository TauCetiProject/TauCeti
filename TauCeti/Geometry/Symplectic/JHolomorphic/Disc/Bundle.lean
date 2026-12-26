/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Fibrewise
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import all TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Fibrewise
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Equiv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.Basic
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.VectorBundle.Coordinates.Apply
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.LocalBound
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Pseudoholomorphic discs in the fibres of a complex vector bundle

Let `E → B` be a complex vector bundle of finite rank over a finite-dimensional manifold without
boundary, with a continuous fibre norm, and let `J` be a differentiable family of almost complex
structures on its fibres: for `b : B` and `x ∈ E_b`, `J b x` is a real endomorphism of `E_b`, equal
to multiplication by `i` at `x = 0` and with square `-1` for `x` near `0`. The model is the
restriction `TX|_C` of the tangent bundle of an almost complex manifold to a pseudoholomorphic curve
`C`, with the almost complex structure of `X` read on `T_zX` in exponential coordinates at `z ∈ C`.

For `ξ ∈ E_b` the disc `pseudoholomorphicDisc (J b) t ξ : ℂ → E_b` (`TauCeti.pseudoholomorphicDisc`)
is defined on the fibre itself, without choosing a frame. This file shows that these discs form one
family over `B` which is jointly `C¹`. Let `B`, the bundle and `J` be of class `C^(n+2)`. Over a
compact set `K` of base points there are one bound `c` for the first jets and one bound `t₀` for the
rescaling factors such that, for `0 < t ≤ t₀` and `b` near `K`, the following holds
(`TauCeti.exists_pos_forall_contMDiffAt_pseudoholomorphicDisc`). For `‖ξ‖ ≤ c` the disc is `C¹` on
the disc of radius `t / 2` and solves the Cauchy–Riemann equation there, with centre `0` and first
jet `ξ`. If `n ≠ 0`, then for `‖ξ‖ < c` and `|z| < t / 2` the point `u_{b, ξ}(z)` is jointly `C¹` in
`(b, ξ)` and `z`, and for fixed `z` it is `C^n` in `(b, ξ)`.

## Proof

In the trivialization `A_b : F ≃ E_b` of the bundle at a point `b₀` the structures become a
`C^(n+2)` family on the fixed space `F`, for which the regularity in the parameters is known. The
trivialization is complex linear but in general not isometric. By naturality of the discs under
complex-linear isomorphisms of bounded distortion, `A_b` carries the discs of the structures on `F`
to those of `J b`, for `b` near `b₀` and `t` and `ξ` small. The discs in the fibres are thus read in
every trivialization as families on `F`, and no compatibility between different trivializations has
to be arranged. Finitely many trivializations cover `K`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Bundle Complex Metric Set Function Filter
open scoped NNReal Topology Manifold ContDiff

namespace TauCeti

universe u v

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ EB H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type v} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace ℂ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]

/-! ### Reading a fibrewise structure in a trivialization -/

section Coordinates

variable (I) in
/-- A fibrewise structure `J` read in the preferred chart and trivialization at `b₀`. -/
private def coordStructure (J : ∀ b, E b → E b →L[ℝ] E b) (b₀ : B) (p : EB) (x : F) :
    F →L[ℝ] F :=
  ContinuousLinearMap.inCoordinates F E F E b₀ ((extChartAt I b₀).symm p) b₀
    ((extChartAt I b₀).symm p)
    (J ((extChartAt I b₀).symm p) ((trivializationAt F E b₀).symm ((extChartAt I b₀).symm p) x))

/-- The inverse `A_b : F ≃ E_b` of the trivialization carries the structure read in coordinates to
the original one. -/
private theorem apply_continuousLinearEquivAt_symm (J : ∀ b, E b → E b →L[ℝ] E b) {b₀ b : B}
    (hb : b ∈ (trivializationAt F E b₀).baseSet) (hbc : b ∈ (chartAt H b₀).source) (x v : F) :
    J b (((trivializationAt F E b₀).continuousLinearEquivAt ℂ b hb).symm x)
        (((trivializationAt F E b₀).continuousLinearEquivAt ℂ b hb).symm v) =
      ((trivializationAt F E b₀).continuousLinearEquivAt ℂ b hb).symm
        (coordStructure I J b₀ (extChartAt I b₀ b) x v) := by
  have hbs : (extChartAt I b₀).symm (extChartAt I b₀ b) = b :=
    (extChartAt I b₀).left_inv (by rwa [extChartAt_source])
  rw [coordStructure, hbs, Trivialization.continuousLinearEquivAt_symm_apply,
    ContinuousLinearMap.symm_inCoordinates_apply hb hb]

omit [VectorBundle ℝ F E] in
/-- The trivialization at `b₀` sends the zero coordinate over the point with chart coordinate
`extChartAt I b₀ b₀` to the zero vector at `b₀`. -/
private theorem mk_symm_extChartAt_symm_zero (b₀ : B) :
    (⟨(extChartAt I b₀).symm (extChartAt I b₀ b₀),
      (trivializationAt F E b₀).symm ((extChartAt I b₀).symm (extChartAt I b₀ b₀)) 0⟩ :
        TotalSpace F E) = ⟨b₀, 0⟩ := by
  rw [extChartAt_to_inv b₀]
  exact (trivializationAt F E b₀).mk_symm_zero ℂ (mem_baseSet_trivializationAt F E b₀)

variable [I.Boundaryless]

/-- If the structure is of class `C^m` near the zero vector at `b₀`, it is so in coordinates. -/
private theorem contDiffAt_coordStructure {m : ℕ∞ω} [IsManifold I m B]
    [ContMDiffVectorBundle m F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {b₀ : B}
    (hJ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) m
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b₀, 0⟩) :
    ContDiffAt ℝ m (uncurry (coordStructure (F := F) I J b₀)) (extChartAt I b₀ b₀, 0) := by
  rw [contMDiffAt_hom_bundle] at hJ
  -- In coordinates, the structure is its expression in the trivialization at `b₀` of the
  -- endomorphism bundle, evaluated at the point of the total space with chart coordinate `q.1`
  -- and fibre coordinate `q.2`.
  have h : uncurry (coordStructure (F := F) I J b₀) =
      (fun v : TotalSpace F E ↦
        ContinuousLinearMap.inCoordinates F E F E b₀ v.proj b₀ v.proj (J v.proj v.snd)) ∘
      fun q : EB × F ↦ (⟨(extChartAt I b₀).symm q.1,
        (trivializationAt F E b₀).symm ((extChartAt I b₀).symm q.1) q.2⟩ : TotalSpace F E) :=
    funext fun _ ↦ rfl
  rw [h]
  exact (hJ.2.comp_of_eq ((trivializationAt F E b₀).contMDiffAt_mk_extChartAt_symm_symm
    (extChartAt_target_mem_nhds b₀) (by
      simpa only [extChartAt_to_inv] using mem_baseSet_trivializationAt F E b₀))
    (mk_symm_extChartAt_symm_zero b₀)).contDiffAt

/-- In coordinates, a structure which is multiplication by `i` at the zero vectors near `b₀` and
squares to `-1` near the zero vector at `b₀` is standard at `0` and squares to `-1` near `0`. -/
private theorem eventually_coordStructure [IsManifold I 0 B] {J : ∀ b, E b → E b →L[ℝ] E b} {b₀ : B}
    (hJ0 : ∀ᶠ b in 𝓝 b₀, ∀ v, J b 0 v = Complex.I • v)
    (hJJ : ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b₀, 0⟩, ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) :
    (∀ᶠ p in 𝓝 (extChartAt I b₀ b₀), ∀ v : F, coordStructure I J b₀ p 0 v = Complex.I • v) ∧
      ∀ᶠ q in 𝓝 (extChartAt I b₀ b₀, (0 : F)), ∀ v,
        coordStructure I J b₀ q.1 q.2 (coordStructure I J b₀ q.1 q.2 v) = -v := by
  have hb₀ : (extChartAt I b₀).symm (extChartAt I b₀ b₀) = b₀ := extChartAt_to_inv b₀
  have hbase : ∀ᶠ p in 𝓝 (extChartAt I b₀ b₀), p ∈ (extChartAt I b₀).target ∧
      (extChartAt I b₀).symm p ∈ (trivializationAt F E b₀).baseSet :=
    Filter.Eventually.and (extChartAt_target_mem_nhds b₀) <|
      (continuousAt_extChartAt_symm b₀).eventually ((trivializationAt F E b₀).open_baseSet.mem_nhds
        (by simpa only [hb₀] using mem_baseSet_trivializationAt F E b₀))
  -- At a point `b` of the chart, `A (J_p x v) = J_b (A x) (A v)` for the trivialization `A`.
  have hA (p : EB) (hp : p ∈ (extChartAt I b₀).target ∧
      (extChartAt I b₀).symm p ∈ (trivializationAt F E b₀).baseSet) (x v : F) :
      ((trivializationAt F E b₀).continuousLinearEquivAt ℂ _ hp.2).symm
          (coordStructure I J b₀ p x v) =
        J ((extChartAt I b₀).symm p)
          (((trivializationAt F E b₀).continuousLinearEquivAt ℂ _ hp.2).symm x)
          (((trivializationAt F E b₀).continuousLinearEquivAt ℂ _ hp.2).symm v) := by
    have h := apply_continuousLinearEquivAt_symm (I := I) J hp.2
      (by simpa only [extChartAt_source] using (extChartAt I b₀).map_target hp.1) x v
    rwa [(extChartAt I b₀).right_inv hp.1, eq_comm] at h
  have hJ0' : ∀ᶠ p in 𝓝 (extChartAt I b₀ b₀), ∀ v,
      J ((extChartAt I b₀).symm p) 0 v = Complex.I • v :=
    (continuousAt_extChartAt_symm b₀).eventually (by rwa [hb₀])
  refine ⟨(hbase.and hJ0').mono fun p ⟨hp, hp0⟩ v ↦
    ((trivializationAt F E b₀).continuousLinearEquivAt ℂ _ hp.2).symm.injective ?_, ?_⟩
  · rw [hA p hp, map_zero, hp0, map_smul]
  · have hcont := ((trivializationAt F E b₀).contMDiffAt_mk_extChartAt_symm_symm (IB := I) (n := 0)
      (q := (extChartAt I b₀ b₀, (0 : F))) (extChartAt_target_mem_nhds b₀)
      (by simpa only [hb₀] using mem_baseSet_trivializationAt F E b₀)).continuousAt
    have hv : ∀ᶠ q : EB × F in 𝓝 (extChartAt I b₀ b₀, 0), ∀ w,
        J ((extChartAt I b₀).symm q.1) ((trivializationAt F E b₀).symm
          ((extChartAt I b₀).symm q.1) q.2) (J ((extChartAt I b₀).symm q.1)
            ((trivializationAt F E b₀).symm ((extChartAt I b₀).symm q.1) q.2) w) = -w := by
      refine hcont.eventually (p := fun v : TotalSpace F E ↦
        ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) ?_
      dsimp only
      rwa [mk_symm_extChartAt_symm_zero (I := I) (F := F) (E := E) b₀]
    filter_upwards [hv, (continuous_fst.tendsto (extChartAt I b₀ b₀, (0 : F))).eventually hbase]
      with q hq hp v
    refine ((trivializationAt F E b₀).continuousLinearEquivAt ℂ _ hp.2).symm.injective ?_
    rw [hA q.1 hp, hA q.1 hp, map_neg]
    simpa only [Trivialization.continuousLinearEquivAt_symm_apply] using
      hq (((trivializationAt F E b₀).continuousLinearEquivAt ℂ _ hp.2).symm v)

end Coordinates

/-! ### Local families of discs -/

section Local

variable [FiniteDimensional ℂ F] [∀ b, FiniteDimensional ℂ (E b)]

/-- The properties of the discs of the structure `J b` in the fibre at `b`, for first jets of norm
at most `c`, and, if `n ≠ 0`, their regularity in all variables at first jets of norm less than `c`:
jointly `C¹` in the base point, the first jet and the point, and `C^n` for a fixed point. -/
private structure IsDiscPoint (I : ModelWithCorners ℝ EB H) (J : ∀ b, E b → E b →L[ℝ] E b) (n : ℕ)
    (c t : ℝ) (b : B) : Prop where
  disc : ∀ ξ : E b, ‖ξ‖ ≤ c → ContDiffOn ℝ 1 (pseudoholomorphicDisc (J b) t ξ) (ball 0 (t / 2)) ∧
    fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) 0 1 = ξ ∧
    (∀ z ∈ ball (0 : ℂ) (t / 2), fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) z 1 +
      J b (pseudoholomorphicDisc (J b) t ξ z)
        (fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) z Complex.I) = 0) ∧
    ∀ a : ℂ, ‖a‖ = 1 → ∀ z,
      pseudoholomorphicDisc (J b) t (a • ξ) z = pseudoholomorphicDisc (J b) t ξ (a * z)
  contMDiffAt : n ≠ 0 → ∀ ξ : E b, ‖ξ‖ < c → ∀ z ∈ ball (0 : ℂ) (t / 2),
    ContMDiffAt ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) 1
      (fun q : TotalSpace F E × ℂ ↦
        (⟨q.1.proj, pseudoholomorphicDisc (J q.1.proj) t q.1.snd q.2⟩ : TotalSpace F E))
          (⟨b, ξ⟩, z) ∧
    ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
      (fun v : TotalSpace F E ↦
        (⟨v.proj, pseudoholomorphicDisc (J v.proj) t v.snd z⟩ : TotalSpace F E)) ⟨b, ξ⟩

omit [VectorBundle ℝ F E] [VectorBundle ℂ F E] [FiniteDimensional ℂ F] in
/-- The properties `IsDiscPoint` persist for a smaller bound of the first jets. -/
private theorem IsDiscPoint.mono {J : ∀ b, E b → E b →L[ℝ] E b} {n : ℕ} {c c' t : ℝ} {b : B}
    (h : IsDiscPoint (F := F) I J n c t b) (hc : c' ≤ c) : IsDiscPoint (F := F) I J n c' t b :=
  ⟨fun ξ hξ ↦ h.disc ξ (hξ.trans hc), fun hn ξ hξ ↦ h.contMDiffAt hn ξ (hξ.trans_le hc)⟩

/-- The properties of a disc are carried over by a complex-linear isomorphism. -/
private theorem disc_props_map {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (A : V ≃L[ℂ] W) {J : V → V →L[ℝ] V}
    {J' : W → W →L[ℝ] W} (hJ : ∀ x v, J' (A x) (A v) = A (J x v)) {u : ℂ → V} {ξ : V} {ε : ℝ}
    (hu : ContDiffOn ℝ 1 u (ball 0 ε)) (hu1 : fderiv ℝ u 0 1 = ξ)
    (hCR : ∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0) :
    ContDiffOn ℝ 1 (fun z ↦ A (u z)) (ball 0 ε) ∧ fderiv ℝ (fun z ↦ A (u z)) 0 1 = A ξ ∧
      ∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ (fun z ↦ A (u z)) z 1 +
        J' (A (u z)) (fderiv ℝ (fun z ↦ A (u z)) z Complex.I) = 0 := by
  have hd (z w : ℂ) : fderiv ℝ (fun z ↦ A (u z)) z w = A (fderiv ℝ u z w) := by
    simp [ContinuousLinearEquiv.comp_fderiv_restrictScalars]
  refine ⟨?_, by rw [hd, hu1], fun z hz ↦ ?_⟩
  · simpa [Function.comp_def] using (A.restrictScalars' ℝ).contDiff.comp_contDiffOn hu
  · rw [hd, hd, hJ, ← map_add, hCR z hz, map_zero]

variable [I.Boundaryless] [FiniteDimensional ℝ EB] [ContinuousFiberNorm F E]

omit [FiniteDimensional ℝ EB] in
/-- The discs in the fibres near `b₀` are the images under the trivialization at `b₀` of the discs
of the structures read in coordinates, which are small after rescaling by `t`. -/
private theorem exists_forall_pseudoholomorphicDisc_eq_continuousLinearEquivAt_symm {n : ℕ}
    [IsManifold I (n + 2) B]
    [ContMDiffVectorBundle (n + 2) F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {b₀ : B}
    (hJ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) (n + 2)
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b₀, 0⟩)
    (hJ0 : ∀ᶠ b in 𝓝 b₀, ∀ v, J b 0 v = Complex.I • v)
    (hJJ : ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b₀, 0⟩, ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) {η : ℝ}
    (hη : 0 < η) :
    ∃ c > 0, ∃ t₀ > (0 : ℝ), ∃ r : ℝ,
      (∀ t ∈ Ioc 0 t₀, ∀ p ∈ ball (extChartAt I b₀ b₀) r,
        RescaledSmall (coordStructure (F := F) I J b₀ p) η t ∧ ∀ x ∈ closedBall (0 : F) 4,
          ContDiffAt ℝ (n + 2) (uncurry (coordStructure (F := F) I J b₀)) (p, t • x)) ∧
      ∀ᶠ b in 𝓝 b₀, b ∈ (chartAt H b₀).source ∧ extChartAt I b₀ b ∈ ball (extChartAt I b₀ b₀) r ∧
        ∃ hb : b ∈ (trivializationAt F E b₀).baseSet,
          (∀ ξ : E b, ‖(trivializationAt F E b₀).continuousLinearEquivAt ℂ b hb ξ‖ ≤ c⁻¹ * ‖ξ‖) ∧
          ∀ t ∈ Ioc 0 t₀, ∀ ξ : E b, ‖ξ‖ ≤ c → ∀ z, pseudoholomorphicDisc (J b) t ξ z =
            ((trivializationAt F E b₀).continuousLinearEquivAt ℂ b hb).symm
              (pseudoholomorphicDisc (coordStructure I J b₀ (extChartAt I b₀ b)) t
                ((trivializationAt F E b₀).continuousLinearEquivAt ℂ b hb ξ) z) := by
  have := FiniteDimensional.completeSpace ℂ F
  have : IsManifold I 0 B := .of_le (n := (n + 2 : ℕ∞ω)) bot_le
  have : ContMDiffVectorBundle 0 F E I := .of_le (n := (n + 2 : ℕ∞ω)) bot_le
  obtain ⟨M, hM, hMb⟩ := (trivializationAt F E b₀).exists_eventually_norm_continuousLinearEquivAt_le
    ℂ (mem_baseSet_trivializationAt F E b₀)
  obtain ⟨η₁, hη₁, hmap⟩ := exists_pos_forall_pseudoholomorphicDisc_map.{u, v} F M
  obtain ⟨h0, h2⟩ := eventually_coordStructure (I := I) hJ0 hJJ
  -- The structures read in coordinates are `η'`-small, where `η' ≤ η` and `M² η' ≤ η₁`.
  set η' := min η (η₁ / M ^ 2)
  have hη' : 0 < η' := lt_min hη (by positivity)
  have hη'₁ : M ^ 2 * η' ≤ η₁ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  obtain ⟨r, hr, t₁, ht₁, hsmall⟩ :=
    exists_pos_forall_rescaledSmall (contDiffAt_coordStructure hJ) h0 h2 hη'
  have hle {t : ℝ} (ht : t ∈ Ioc 0 (t₁ / M)) : t ∈ Ioc 0 t₁ :=
    ⟨ht.1, ht.2.trans (div_le_self ht₁.le hM)⟩
  refine ⟨M⁻¹, by positivity, t₁ / M, by positivity, r, fun t ht p hp ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hsmall t (hle ht) p (ball_subset_closedBall hp)
    exact ⟨h₁.mono (min_le_left _ _), h₂⟩
  filter_upwards [hMb, (chartAt H b₀).open_source.mem_nhds (mem_chart_source H b₀),
    (continuousAt_extChartAt (I := I) b₀).eventually (ball_mem_nhds _ hr)] with b hb hbc hbr
  obtain ⟨hb, hA', hA⟩ := hb
  -- `A = e⁻¹ : F ≃ E_b` is the inverse of the fibre equivalence `e` of the trivialization.
  set e := (trivializationAt F E b₀).continuousLinearEquivAt ℂ b hb
  have hsymm (ξ : E b) : ‖e ξ‖ ≤ M * ‖ξ‖ := (e : E b →L[ℂ] F).le_of_opNorm_le hA' ξ
  refine ⟨hbc, hbr, hb, by simpa only [inv_inv] using hsymm, fun t ht ξ hξ z ↦ ?_⟩
  have hξ' : ‖e ξ‖ ≤ 1 := (hsymm ξ).trans <| by
    rw [← mul_inv_cancel₀ (by positivity : M ≠ 0)]
    gcongr
  have hJb := apply_continuousLinearEquivAt_symm (I := I) J hb hbc
  have hbt := fun t ht ↦ (hsmall t ht _ (ball_subset_closedBall hbr)).1
  -- The structure on the fibre at `b` is `η₁`-small after rescaling by `t ≤ t₁ / M`.
  have hsE : RescaledSmall (J b) η₁ t :=
    ((hbt t₁ ⟨ht₁, le_rfl⟩).map_of_le_div hA hA' hJb ht.1 ht.2).mono hη'₁
  have := hmap e.symm hA hA' _ (J b) t
    ((hbt t (hle ht)).mono ((min_le_right _ _).trans (div_le_self hη₁.le (one_le_pow₀ hM)))) hsE
    (fun x _ ↦ hJb (t • x)) _ hξ'
    (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hξ.trans (inv_le_one_of_one_le₀ hM)) z
  rwa [ContinuousLinearEquiv.symm_apply_apply] at this

/-- Near every point `b₀` the discs in the fibres have the properties `IsDiscPoint`, with one bound
for the first jets and all small rescaling factors. -/
private theorem exists_pos_eventually_isDiscPoint {n : ℕ} [IsManifold I (n + 2) B]
    [ContMDiffVectorBundle (n + 2) F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {b₀ : B}
    (hJ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) (n + 2)
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b₀, 0⟩)
    (hJ0 : ∀ᶠ b in 𝓝 b₀, ∀ v, J b 0 v = Complex.I • v)
    (hJJ : ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b₀, 0⟩, ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) :
    ∃ c > 0, ∃ t₀ > (0 : ℝ), ∀ᶠ b in 𝓝 b₀, ∀ t ∈ Ioc 0 t₀, IsDiscPoint (F := F) I J n c t b := by
  obtain ⟨η₁, hη₁, hprops⟩ := exists_pos_forall_pseudoholomorphicDisc_props F
  obtain ⟨η₂, hη₂, hsmooth⟩ := exists_pos_forall_contDiffOn_pseudoholomorphicDisc F
  obtain ⟨c, hc, t₀, ht₀, r, hcoord, hev⟩ :=
    exists_forall_pseudoholomorphicDisc_eq_continuousLinearEquivAt_symm hJ hJ0 hJJ
      (lt_min hη₁ hη₂)
  refine ⟨c, hc, t₀, ht₀, hev.eventually_nhds.mono fun b hbn t ht ↦ ?_⟩
  obtain ⟨hbc, hbr, hb, hsymm, heq⟩ := hbn.self_of_nhds
  refine ⟨fun ξ hξ ↦ ?_, fun hn ξ hξ z hz ↦ ?_⟩
  · have hξ' : ‖(trivializationAt F E b₀).continuousLinearEquivAt ℂ b hb ξ‖ ≤ 1 :=
      (hsymm ξ).trans <| by rwa [inv_mul_le_one₀ hc]
    obtain ⟨hu, hu1, hCR, hrot⟩ :=
      hprops ht.1 ((hcoord t ht _ hbr).1.mono (min_le_left _ _)) _ hξ'
    have h := disc_props_map _ (apply_continuousLinearEquivAt_symm (I := I) J hb hbc) hu hu1 hCR
    rw [ContinuousLinearEquiv.symm_apply_apply, ← funext (heq t ht ξ hξ)] at h
    refine ⟨h.1, h.2.1, fun z hz ↦ by rw [heq t ht ξ hξ z]; exact h.2.2 z hz, fun a ha z ↦ ?_⟩
    rw [heq t ht _ (by rwa [norm_smul, ha, one_mul]), heq t ht ξ hξ, map_smul, hrot a ha]
  · have h1 : (1 : ℕ∞ω) ≤ n + 2 := one_le_two.trans le_add_self
    have : IsManifold I 1 B := .of_le h1
    have : ContMDiffVectorBundle 1 F E I := .of_le h1
    have : IsManifold I n B := .of_le (n := (n + 2 : ℕ∞ω)) le_self_add
    have : ContMDiffVectorBundle n F E I := .of_le (n := (n + 2 : ℕ∞ω)) le_self_add
    obtain ⟨hjoint, hfix⟩ := hsmooth ht.1 isOpen_ball hn
      (fun p hp ↦ (hcoord t ht p hp).1.mono (min_le_right _ _)) fun p hp ↦ (hcoord t ht p hp).2
    have hmem := mk_mem_prod hbr (show (trivializationAt F E b₀ ⟨b, ξ⟩).2 ∈ ball (0 : F) 1 by
      simpa only [Trivialization.continuousLinearEquivAt_apply] using
        mem_ball_zero_iff.2 ((hsymm ξ).trans_lt (by rwa [inv_mul_lt_one₀ hc])))
    -- Near `(b, ξ)`, the discs are read in the trivialization at `b₀`.
    have hv : ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b, ξ⟩, ∀ z, pseudoholomorphicDisc (J v.proj) t v.snd z =
        (trivializationAt F E b₀).symm v.proj (pseudoholomorphicDisc
          (coordStructure I J b₀ (extChartAt I b₀ v.proj)) t (trivializationAt F E b₀ v).2 z) := by
      filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.eventually hbn,
        (ContinuousFiberNorm.continuous_norm (F := F) (E := E)).continuousAt.eventually
          (Iio_mem_nhds hξ)] with v ⟨_, _, _, _, hveq⟩ hvn z
      simpa only [Trivialization.continuousLinearEquivAt_apply,
        Trivialization.continuousLinearEquivAt_symm_apply] using hveq t ht v.snd hvn.le z
    have hco₁ := (trivializationAt F E b₀).contMDiffAt_extChartAt_proj_prodMk_snd (IB := I)
      (n := 1) (v := ⟨b, ξ⟩) hb hbc
    have hco := (trivializationAt F E b₀).contMDiffAt_extChartAt_proj_prodMk_snd (IB := I)
      (n := n) (v := ⟨b, ξ⟩) hb hbc
    refine ⟨(trivializationAt F E b₀).contMDiffAt_of_eventuallyEq_mk_symm
      ((contMDiffAt_proj E).comp _ contMDiffAt_fst) hb
      (((hjoint.contDiffAt (((isOpen_ball.prod isOpen_ball).prod isOpen_ball).mem_nhds
        (mk_mem_prod hmem hz))).contMDiffAt.comp ((⟨b, ξ⟩ : TotalSpace F E), z)
          ((hco₁.comp ((⟨b, ξ⟩ : TotalSpace F E), z) contMDiffAt_fst).prodMk_space
            contMDiffAt_snd)))
      ((continuousAt_fst.eventually hv).mono fun q hq ↦ by rw [hq q.2]; rfl),
      (trivializationAt F E b₀).contMDiffAt_of_eventuallyEq_mk_symm (contMDiffAt_proj E) hb
      ((((hfix z hz).contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)).contMDiffAt.comp
        (⟨b, ξ⟩ : TotalSpace F E) hco))
      (hv.mono fun v hv ↦ by rw [hv z]; rfl)⟩

end Local

/-! ### Discs over a compact set -/

section Compact

variable [FiniteDimensional ℂ F] [∀ b, FiniteDimensional ℂ (E b)] [I.Boundaryless]
  [FiniteDimensional ℝ EB] [ContinuousFiberNorm F E]

/-- Near a compact set `K` the discs in the fibres have the properties `IsDiscPoint`, with one bound
for the first jets and all small rescaling factors. -/
private theorem exists_pos_forall_isDiscPoint {n : ℕ} [IsManifold I (n + 2) B]
    [ContMDiffVectorBundle (n + 2) F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {K : Set B}
    (hK : IsCompact K)
    (hJ : ∀ b ∈ K, ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) (n + 2)
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b, 0⟩)
    (hJ0 : ∀ᶠ b in 𝓝ˢ K, ∀ v, J b 0 v = Complex.I • v)
    (hJJ : ∀ b ∈ K, ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b, 0⟩,
      ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) :
    ∃ c > 0, ∃ t₀ > (0 : ℝ), ∀ᶠ b in 𝓝ˢ K, ∀ t ∈ Ioc 0 t₀, IsDiscPoint (F := F) I J n c t b := by
  refine hK.induction_on (p := fun S ↦ ∃ c > 0, ∃ t₀ > (0 : ℝ), ∀ᶠ b in 𝓝ˢ S, ∀ t ∈ Ioc 0 t₀,
    IsDiscPoint (F := F) I J n c t b) ⟨1, one_pos, 1, one_pos, by simp⟩ ?_ ?_ fun b hb ↦ ?_
  · rintro S S' hS ⟨c, hc, t₀, ht₀, h⟩
    exact ⟨c, hc, t₀, ht₀, h.filter_mono (nhdsSet_mono hS)⟩
  · rintro S S' ⟨c, hc, t₀, ht₀, h⟩ ⟨c', hc', t₀', ht₀', h'⟩
    refine ⟨min c c', lt_min hc hc', min t₀ t₀', lt_min ht₀ ht₀', ?_⟩
    rw [nhdsSet_union, eventually_sup]
    exact ⟨h.mono fun b hb t ht ↦
        (hb t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).mono (min_le_left _ _),
      h'.mono fun b hb t ht ↦
        (hb t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).mono (min_le_right _ _)⟩
  · obtain ⟨c, hc, t₀, ht₀, h⟩ := exists_pos_eventually_isDiscPoint (hJ b hb)
      (hJ0.filter_mono (nhds_le_nhdsSet hb)) (hJJ b hb)
    obtain ⟨U, hU, hUo, hbU⟩ := eventually_nhds_iff.1 h
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hbU), c, hc, t₀, ht₀,
      by rw [hUo.nhdsSet_eq]; exact hU⟩

/-- **Pseudoholomorphic discs in the fibres of a complex vector bundle over a compact set.** Let
`B` be a finite-dimensional manifold without boundary of class `C^(n+2)`, let `E → B` be a complex
vector bundle of class `C^(n+2)` with finite-dimensional model fibre `F` and continuous fibre norm,
and let `J b x`, for `x ∈ E_b`, be real endomorphisms of its fibres. Let `K` be a compact subset of
`B` such that `J b 0 = i` for `b` near `K` and, near the zero vectors over `K`, `J` is of class
`C^(n+2)` and `J b x` has square `-1`. Then there are `c > 0` and `t₀ > 0` such that for all `b`
near `K` and `0 < t ≤ t₀`, the discs `u_{b, ξ} = pseudoholomorphicDisc (J b) t ξ` have the following
properties.

* For `‖ξ‖ ≤ c` the disc `u_{b, ξ}` is `C¹` on the disc of radius `t / 2`, with `∂ₛu_{b, ξ}(0) = ξ`,
  and solves `∂ₛu + J b (u) ∂ₜu = 0` there; its centre is `0`
  (`TauCeti.pseudoholomorphicDisc_apply_zero`). Rotating the first jet rotates the parameter,
  `u_{b, a ξ}(z) = u_{b, ξ}(a z)` for `|a| = 1`.
* If `n ≠ 0`, then `((b, ξ), z) ↦ (b, u_{b, ξ}(z))` is a `C¹` map into the total space, and for
  fixed `z` the map `(b, ξ) ↦ (b, u_{b, ξ}(z))` of the total space is `C^n`, where `‖ξ‖ < c` and
  `|z| < t / 2`. -/
theorem exists_pos_forall_contMDiffAt_pseudoholomorphicDisc {n : ℕ} [IsManifold I (n + 2) B]
    [ContMDiffVectorBundle (n + 2) F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {K : Set B}
    (hK : IsCompact K)
    (hJ : ∀ b ∈ K, ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) (n + 2)
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b, 0⟩)
    (hJ0 : ∀ᶠ b in 𝓝ˢ K, ∀ v, J b 0 v = Complex.I • v)
    (hJJ : ∀ b ∈ K, ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b, 0⟩,
      ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) :
    ∃ c > 0, ∃ t₀ > (0 : ℝ), ∀ᶠ b in 𝓝ˢ K, ∀ t ∈ Ioc 0 t₀,
      (∀ ξ : E b, ‖ξ‖ ≤ c → ContDiffOn ℝ 1 (pseudoholomorphicDisc (J b) t ξ) (ball 0 (t / 2)) ∧
        fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) 0 1 = ξ ∧
        (∀ z ∈ ball (0 : ℂ) (t / 2), fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) z 1 +
          J b (pseudoholomorphicDisc (J b) t ξ z)
            (fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) z Complex.I) = 0) ∧
        ∀ a : ℂ, ‖a‖ = 1 → ∀ z,
          pseudoholomorphicDisc (J b) t (a • ξ) z = pseudoholomorphicDisc (J b) t ξ (a * z)) ∧
      (n ≠ 0 → ∀ ξ : E b, ‖ξ‖ < c → ∀ z ∈ ball (0 : ℂ) (t / 2),
        ContMDiffAt ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) 1
          (fun q : TotalSpace F E × ℂ ↦
            (⟨q.1.proj, pseudoholomorphicDisc (J q.1.proj) t q.1.snd q.2⟩ : TotalSpace F E))
          (⟨b, ξ⟩, z) ∧
        ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
          (fun v : TotalSpace F E ↦
            (⟨v.proj, pseudoholomorphicDisc (J v.proj) t v.snd z⟩ : TotalSpace F E)) ⟨b, ξ⟩) := by
  obtain ⟨c, hc, t₀, ht₀, h⟩ := exists_pos_forall_isDiscPoint hK hJ hJ0 hJJ
  exact ⟨c, hc, t₀, ht₀, h.mono fun b hb t ht ↦ ⟨(hb t ht).disc, (hb t ht).contMDiffAt⟩⟩

end Compact

end TauCeti
