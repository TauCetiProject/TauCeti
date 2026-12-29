/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Frame.Chart
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ParametrizedChart
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.LinearFamily
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Compact
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# The coefficients of the Floer equation in exponential charts along a cylindrical end

Let `(M, σ)` be a manifold with a nondegenerate two-form and a Riemannian metric. On a cylindrical
end, with a coordinate `ψ = (s, t)`, the Floer data are those of a cylinder, `J = j_t` and
`K = h_t dt`, and a frame along a map `u` is `Θ_t(u)` for a family of frames `Θ_t(x) : W → T_x M`.
The exponential chart `Φ w y = exp_{u w} (Θ_{t(w)}(u w) y)` is then pulled back from the family
`Ψ (t, x) y = exp_x (Θ_t(x) y)` over `ℝ × M` along `w ↦ (t(w), u(w))`, and the coefficients of the
Floer equation in it, `A` (the structure `J` in the chart) and `r G` (the Floer operator in the
chart, rescaled by a number `r`), are bounded with their derivatives in `y` by a constant which
depends only on a compact set containing the points `(t, u)` and on a bound for the rescaled
derivatives `r ∂t` and `r du`
(`SmoothTwoForm.IsNondegenerate.exists_forall_norm_iteratedFDeriv_riemannianExpChart_cylinder_le`).

When `u` converges with its first derivatives along the end, the points `(t, u(s, t))` and the
derivatives of `u` eventually lie in such a compact set and under such a bound
(`TauCeti.Floer.exists_isCompact_eventually_mem_and_norm_mfderiv_le`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Section 3.5, on the uniform quadratic estimates for the operator in exponential charts.
* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775-813.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Coefficients in frames over a cylinder -/

section Cylinder

/-- The perturbation `h(t) dt` of a cylinder, over the parameters `(t, x)` in `ℝ × M`. -/
private def endForm (h : ℝ → M → ℝ) (p : ℝ × M) (x : M) :
    TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ :=
  h p.1 x • ContinuousLinearMap.fst ℝ ℝ E

private theorem contMDiff_endForm [IsManifold I 1 M] {h : ℝ → M → ℝ} {n : ℕ∞}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) n (uncurry h)) :
    ContMDiff ((𝓘(ℝ, ℝ).prod I).tangent.prod I) 𝓘(ℝ) n
      (fun p : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) × M ↦
        endForm (I := I) h p.1.proj p.2 p.1.snd) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I).tangent 𝓘(ℝ, ℝ).tangent n
      fun p : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) ↦
        (⟨p.proj.1, p.snd.1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_fst.comp contMDiff_equivTangentBundleProd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I).tangent 𝓘(ℝ, ℝ) n
      fun p : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) ↦ p.snd.1 :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp h1
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod I).tangent 𝓘(ℝ, ℝ) n
      fun p : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) ↦ p.proj.1 :=
    contMDiff_fst.comp (contMDiff_proj (TangentSpace (𝓘(ℝ, ℝ).prod I)))
  exact (hh.comp ((h3.comp contMDiff_fst).prodMk contMDiff_snd)).mul (h2.comp contMDiff_fst)

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M]
  [FiniteDimensional ℝ W] [I.Boundaryless] {σ : SmoothTwoForm I M} {m : ℕ}

namespace SmoothTwoForm

/-- **Uniform coefficients in frames read off a cylinder.** Let `Θ t x : W → T_x M` be frames which
are `C^{m+1}` at the points `(t, x)` of a compact set `𝒦` of `ℝ × M`, and whose exponential charts
`y ↦ exp_x (Θ t x y)` are defined with invertible derivatives on the closed ball of radius `R`.
Let `j_t` be a `C^m` family of endomorphisms of `TM` and `h_t` a `C^{m+1}` family of functions on
`M`.

There is a constant `C` with the following property. Let `u` be a map with a frame `F` along it, and
`ψ` a coordinate differentiable at `z` with derivative `L`, such that near `z` the frame is
`F = Θ_{ψ₂}(u)`, at `z` the data are `J = j_{ψ₂}` and `K = h_{ψ₂} dψ₂`, the point `(ψ₂ z, u z)` lies
in `𝒦`, and the derivatives of `ψ₂` and `u` in the two coordinate directions, rescaled by a number
`r`, are bounded by `1` and by `B`. Then for `‖y‖ ≤ R` the structure `J` and the Floer operator
rescaled by `r`, read in the exponential chart `Φ z y = exp_{u z} (F z y)`, are `C^m` at `y` and
have derivatives at `y` of order at most `m` bounded by `C`. -/
theorem IsNondegenerate.exists_forall_norm_iteratedFDeriv_riemannianExpChart_cylinder_le
    (hσ : σ.IsNondegenerate) {R B : ℝ}
    {Θ : ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {𝒦 : Set (ℝ × M)} (h𝒦 : IsCompact 𝒦)
    (hΘ : ∀ p ∈ 𝒦, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) p)
    (hR : ∀ p ∈ 𝒦, ∀ y ∈ Metric.closedBall (0 : W) R, Θ p.1 p.2 y ∈ expDomain I M p.2 ∧
      (mfderiv 𝓘(ℝ, W) I (fun y ↦ riemannianExp I M p.2 (Θ p.1 p.2 y)) y).IsInvertible)
    {j : ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hj : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (j p.1 p.2)))
    {h : ℝ → M → ℝ} (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry h)) :
    ∃ C, ∀ (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (Ks Kt : ℝ × ℝ → M → ℝ)
      (u : ℝ × ℝ → M) (F : ∀ z, W →L[ℝ] TangentSpace I (u z)) (ψ : ℝ × ℝ → ℝ × ℝ)
      (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (z : ℝ × ℝ) (r : ℝ) (y : W),
      HasFDerivAt ψ L z → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      (∀ᶠ w in 𝓝 z, ∀ v, F w v = Θ (ψ w).2 (u w) v) → J z = j (ψ z).2 →
      (∀ x, Ks z x = h (ψ z).2 x * (L stdComplexLineReal).2) →
      (∀ x, Kt z x = h (ψ z).2 x * (L stdComplexLineImag).2) → ((ψ z).2, u z) ∈ 𝒦 →
      (∀ v ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
        |r * (L v).2| ≤ 1 ∧ ‖r • mfderiv 𝓘(ℝ, ℝ × ℝ) I u z v‖ ≤ B) →
      y ∈ Metric.closedBall 0 R → let Φ := riemannianExpChart I u F
      ContDiffAt ℝ m (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
          J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y ∧
        ContDiffAt ℝ m (fun y ↦ r • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
          (σ.floerOperator J Ks Kt (fun w ↦ Φ w y) z)) y ∧
      ∀ k : ℕ, k ≤ m →
        ‖iteratedFDeriv ℝ k (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
          J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y‖ ≤ C ∧
        ‖iteratedFDeriv ℝ k (fun y ↦ r • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
          (σ.floerOperator J Ks Kt (fun w ↦ Φ w y) z)) y‖ ≤ C := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let Ψ : ℝ × M → W → M := riemannianExpChart I Prod.snd fun p ↦ Θ p.1 p.2
  have hΨ (p : ℝ × M) : Ψ p = fun y ↦ riemannianExp I M p.2 (Θ p.1 p.2 y) :=
    funext (riemannianExpChart_def p)
  obtain ⟨C, hC⟩ := hσ.exists_forall_norm_iteratedFDeriv_chart_le (IN := 𝓘(ℝ, ℝ).prod I) (m := m)
    (Ψ := Ψ) (j := fun p ↦ j p.1) (κ := endForm h)
    ((isCompact_setOf_abs_le_norm_le_tangentBundle_real_prod h𝒦 1 B).prod
      (isCompact_closedBall (0 : W) R))
    (fun q hq ↦ contMDiffAt_riemannianExpChart (n := (m + 1 : ℕ))
      (contMDiffAt_uncurry_of_forall_apply (mod_cast hΘ _ hq.1.1) _) (hR _ hq.1.1 _ hq.2).1)
    (fun q hq ↦ by rw [hΨ]; exact (hR _ hq.1.1 _ hq.2).2)
    (fun _ _ ↦ hj.contMDiffAt.comp _
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
    fun _ _ ↦ (contMDiff_endForm (n := (m + 1 : ℕ)) (mod_cast hh)).contMDiffAt
  refine ⟨C, fun J Ks Kt u F ψ L z r y hψ hu hF hJ hKs hKt hz hv hy ↦ ?_⟩
  intro Φ
  have hc := (hψ.snd.hasMFDerivAt).prodMk hu.hasMFDerivAt
  have hd (v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) (fun w ↦ ((ψ w).2, u w)) z v =
      ((L v).2, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z v) := congr($(hc.mfderiv) v)
  refine hC J Ks Kt Φ z (fun w ↦ ((ψ w).2, u w)) r y hc.mdifferentiableAt ?_ hJ (fun x ↦ ?_)
    (fun x ↦ ?_) fun v hve ↦ ⟨⟨hz, ?_⟩, hy⟩
  · filter_upwards [hF] with w hw
    funext y
    rw [hΨ]
    exact (riemannianExpChart_def w y).trans (congrArg _ (hw y))
  · rw [hd]; exact hKs x
  · rw [hd]; exact hKt x
  · dsimp only
    rw [hd]
    exact hv v hve

end SmoothTwoForm

end Cylinder

/-! ### Compactness along a converging end -/

namespace Floer

variable [IsManifold I ∞ M] [FiniteDimensional ℝ W] [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **A map converging along a cylindrical end stays in a compact set.** Let `w` be a map of the
half-cylinder `(s, t)`, `t ∈ [0, 1]`, which converges as `s → ∞`, uniformly near every angle `t`,
with its first derivatives, to a curve `x t`, and let `Θ` be a family of frames which is `C^{m+1}`
at the points `(t, x t)`. Then there are a compact set `𝒞` of `ℝ × M` at the points of which `Θ` is
`C^{m+1}` and a bound `B` such that, for large `s` and all `t ∈ [0, 1]`, the point `(t, w(s, t))`
lies in `𝒞` and the derivatives of `w` in the two coordinate directions are bounded by `B`. -/
theorem exists_isCompact_eventually_mem_and_norm_mfderiv_le {m : ℕ}
    {Θ : ℝ → ∀ x : M, W →L[ℝ] TangentSpace I x} {x : ℝ → M} {w : ℝ × ℝ → M}
    (hΘ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) (t, x t))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ, ∃ η : TangentSpace I (x t), Tendsto
      (fun ζ ↦ (⟨w ζ, mfderiv 𝓘(ℝ, ℝ × ℝ) I w ζ v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, η⟩)) :
    ∃ 𝒞 : Set (ℝ × M), IsCompact 𝒞 ∧ (∀ p ∈ 𝒞, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) p) ∧
      ∃ B, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, (t, w (s, t)) ∈ 𝒞 ∧
        ∀ v ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
          ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s, t) v‖ ≤ B := by
  have : IsManifold I (m + 1) M := .of_le (n := ∞) (mod_cast le_top)
  have : IsManifold I (m + 1 + 1) M := .of_le (n := ∞) (mod_cast le_top)
  refine isCompact_Icc.induction_on (p := fun A ↦ ∃ 𝒞 : Set (ℝ × M), IsCompact 𝒞 ∧
    (∀ p ∈ 𝒞, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (m + 1)
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) p) ∧
      ∃ B, ∀ᶠ s in atTop, ∀ t ∈ A, (t, w (s, t)) ∈ 𝒞 ∧
        ∀ v ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
          ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s, t) v‖ ≤ B) ?_ ?_ ?_ ?_
  · exact ⟨∅, isCompact_empty, by simp, 0, by simp⟩
  · rintro A A' hA ⟨𝒞, h𝒞, hr, B, hB⟩
    exact ⟨𝒞, h𝒞, hr, B, hB.mono fun s hs t ht ↦ hs t (hA ht)⟩
  · rintro A A' ⟨𝒞, h𝒞, hr, B, hB⟩ ⟨𝒞', h𝒞', hr', B', hB'⟩
    refine ⟨𝒞 ∪ 𝒞', h𝒞.union h𝒞', fun p hp ↦ hp.elim (hr p) (hr' p), max B B', ?_⟩
    filter_upwards [hB, hB'] with s hs hs' t ht
    rcases ht with ht | ht
    · exact ⟨Or.inl (hs t ht).1, fun v hv ↦ ((hs t ht).2 v hv).trans (le_max_left _ _)⟩
    · exact ⟨Or.inr (hs' t ht).1, fun v hv ↦ ((hs' t ht).2 v hv).trans (le_max_right _ _)⟩
  · intro t ht
    obtain ⟨𝒞, h𝒞t, hsub, h𝒞⟩ := LocallyCompactSpace.local_compact_nhds _ _
      (eventually_contMDiffAt_of_forall_apply (IB := I) (f := Prod.snd)
        (φ := fun q : ℝ × M ↦ Θ q.1 q.2) (by simp) (hΘ t ht))
    choose η hη using hw t ht
    have hpos : Tendsto (fun ζ : ℝ × ℝ ↦ (ζ.2, w ζ)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (t, x t)) :=
      ((tendsto_snd.mono_right nhdsWithin_le_nhds)).prodMk_nhds
        (((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp (hη 0))
    have hn (v : ℝ × ℝ) : ∀ᶠ ζ in atTop ×ˢ 𝓝[Icc 0 1] t,
        ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I w ζ v‖ < ‖η v‖ + 1 :=
      (((TauCeti.continuous_norm_bundle E (TangentSpace I : M → Type _)).tendsto _).comp
        (hη v)).eventually_lt_const (lt_add_one _)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 ((hpos.eventually h𝒞t).and
      ((hn stdComplexLineReal).and (hn stdComplexLineImag)))
    refine ⟨{t | Q t}, hQ, 𝒞, h𝒞, hsub,
      max (‖η stdComplexLineReal‖ + 1) (‖η stdComplexLineImag‖ + 1), hP.mono fun s hs t' ht' ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hPQ hs ht'
    refine ⟨h1, ?_⟩
    rintro v (rfl | rfl)
    · exact h2.le.trans (le_max_left _ _)
    · exact h3.le.trans (le_max_right _ _)

end Floer

end TauCeti
