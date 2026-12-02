/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Integral.Rectangle

/-!
# Continuation cylinders in an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a finite-dimensional manifold `M`, such as the
symplectic form of a Liouville domain, of its completion or of a cotangent bundle. The action of an
arbitrary loop `γ` for a time-dependent Hamiltonian `H` is

`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`,

with no cap and no reference loop, so it is defined on every component of the free loop space.

A homotopy from `H₀` to `H₁` is a `C¹` family `G_z`, `z = (s, t)`, constant in `s` outside a
compact interval `[a, b]`: `G(s, ·) = H₀` for `s ≤ a` and `G(s, ·) = H₁` for `s ≥ b`. Its curvature
`∂_s G` vanishes outside `[a, b] × ℝ`
(`TauCeti.Floer.fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc`), so along any `C¹` map it
is integrable over the strip `ℝ × [0, 1]`, with the same integral as over `[a, b] × [0, 1]`. A
continuation cylinder for `G` is a map `u : ℝ × ℝ → M`, `1`-periodic in `t`, solving
`∂_s u + J_z (∂_t u - X_{G_z}(u)) = 0` for almost complex structures tamed by `ω`. If its loops
converge in `C¹` to a loop `x₀` as `s → -∞` and `x₁` as `s → ∞`, the energy identity of
continuation cylinders over the whole cylinder reads

`E(u) = A_{H₀}(x₀) - A_{H₁}(x₁) - ∫∫_{[a, b] × [0, 1]} (∂_s G)(s, t, u(s, t))`,

and since the energy is nonnegative, `A_{H₁}(x₁) ≤ A_{H₀}(x₀) - ∫∫ ∂_s G`. This is the action
estimate behind the action filtration of continuation maps: the action at the output end exceeds
the action at the input end by at most `δ`, for any of the following bounds `δ` of `-∫∫ ∂_s G`:

* `δ = 0` for a homotopy monotone in `s`;
* `δ = ∫_a^b c` if `-∂_s G(s, t, u(s, t)) ≤ c(s)`, for instance `c(s) = max (-∂_s G)(s, ·, ·)` on a
  compact manifold;
* `δ = ∫₀¹ k` for `G(s, t) = K(β(s), t)`, with `β` monotone from `0` to `1` and
  `-∂_ϑ K(ϑ, t, x) ≤ k(t)`;
* `δ = ∫₀¹ h + ε` for such a path with `∂_ϑ K ≥ K(1, ·) - K(0, ·) - ε` and `K(0, ·) - K(1, ·) ≤ h`,
  which holds with `ε = 0` for the linear path.

These are the exact-form counterparts of the estimates for the capped and contractible actions in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy`. They hold on every component of the
free loop space, as the action filtration of symplectic homology of a Liouville domain requires.
The underlying identities for arbitrary `s`-dependent families, over rectangles and over the whole
cylinder from the limits of the actions, are in `TauCeti.Geometry.Symplectic.Floer.CylinderAction`
and `TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact`.

## Main results

* `TauCeti.Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod`,
  `TauCeti.Floer.integrableOn_univ_prod_fderiv`: the curvature of a homotopy constant outside
  `[a, b]` is integrable over the strip, with its integral over `[a, b] × [0, 1]`.
* `IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq`:
  the energy identity of a continuation cylinder between asymptotic loops.
* `IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq`:
  the action estimate between the asymptotic loops.
* `IsNondegenerate.neg_pathIntegral_sub_integral_le_of_monotone_of_mextDeriv_eq`,
  `IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_of_mextDeriv_eq`,
  `IsNondegenerate.neg_pathIntegral_sub_integral_le_add_of_reparam_of_mextDeriv_eq`,
  `IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_add_of_reparam_of_mextDeriv_eq`:
  the action shift of monotone homotopies, of arbitrary homotopies, of reparametrized paths and of
  paths close to the linear one.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 3.22 and Corollaries 3.24
  and 3.25, stated with the two ends exchanged.
-/

public section

open Set MeasureTheory Function Filter
open scoped Manifold Topology Interval

namespace TauCeti

namespace Floer

variable {X : Type*} {G : ℝ × ℝ → X → ℝ} {H₀ H₁ : ℝ → X → ℝ} {a b : ℝ}

/-- **The curvature of a homotopy constant outside `[a, b]`.** If `G(s, ·) = H₀` for `s ≤ a` and
`G(s, ·) = H₁` for `s ≥ b`, then the `s`-derivative `∂_s G(z, x)` vanishes at every `z = (s, t)`
with `s ∉ [a, b]`. -/
theorem fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t) (x : X)
    {z : ℝ × ℝ} (hz : z.1 ∉ Icc a b) :
    fderiv ℝ (fun w ↦ G w x) z stdComplexLineReal = 0 := by
  rcases not_and_or.mp hz with hz | hz
  · -- Near `z` the homotopy is `H₀`, which does not depend on `s`.
    have h : (fun w ↦ G w x) =ᶠ[𝓝 z] fun w ↦ H₀ w.2 x := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (not_le.mp hz)]
        with w hw
      simpa using congrFun (hG₀ w.1 (show w.1 < a from hw).le w.2) x
    rw [h.fderiv_eq, fderiv_cylindrical_apply_stdComplexLineReal]
  · -- Near `z` the homotopy is `H₁`, which does not depend on `s`.
    have h : (fun w ↦ G w x) =ᶠ[𝓝 z] fun w ↦ H₁ w.2 x := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (not_le.mp hz)]
        with w hw
      simpa using congrFun (hG₁ w.1 (show b < w.1 from hw).le w.2) x
    rw [h.fderiv_eq, fderiv_cylindrical_apply_stdComplexLineReal]

/-- **The integrated curvature of a homotopy constant outside `[a, b]`.** If `G(s, ·) = H₀` for
`s ≤ a` and `G(s, ·) = H₁` for `s ≥ b`, the integral of `∂_s G` along a map `u` over the strip
`ℝ × [0, 1]` is its integral over the rectangle `[a, b] × [0, 1]`. -/
theorem setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t) (u : ℝ × ℝ → X) :
    ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal =
      ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc)
    (prod_mono (subset_univ _) le_rfl) fun _ hz ↦
      fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc hG₀ hG₁ _ fun h ↦ hz.2 ⟨h, hz.1.2⟩

/-- **The curvature of a homotopy constant outside `[a, b]` is integrable.** If `G` is a `C¹`
family of Hamiltonians with `G(s, ·) = H₀` for `s ≤ a` and `G(s, ·) = H₁` for `s ≥ b`, then `∂_s G`
along a `C¹` map `u` is integrable over the strip `ℝ × [0, 1]`. -/
theorem integrableOn_univ_prod_fderiv {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
    {G : ℝ × ℝ → M → ℝ} {H₀ H₁ : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t) :
    IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1) :=
  ((continuous_fderiv_of_contMDiff hu hG).clm_apply continuous_const).integrableOn_Icc_prod_Icc
    |>.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc) fun _ hz ↦
      fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc hG₀ hG₁ _ fun h ↦ hz.2 ⟨h, hz.1.2⟩

end Floer

namespace SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {G : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] in
/-- Along a map whose loops converge in `C¹` to `x`, the actions of the loops for a homotopy that
is eventually equal to `H` converge to the action of `x` for `H`. -/
private theorem tendsto_neg_pathIntegral_sub_integral_of_eventually_eq {l : Filter ℝ}
    [l.IsCountablyGenerated] (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    {H : ℝ → M → ℝ} {c : ℝ} (hc : ∀ t, G (c, t) = H t) (hGH : ∀ᶠ s in l, ∀ t, G (s, t) = H t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {x : ℝ → M}
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, G (s, t) (u (s, t))) l
      (𝓝 (-pathIntegral α.val x 0 1 - ∫ t in 0..1, H t (x t))) := by
  have hH : Continuous (uncurry H) := by
    have h : uncurry H = fun p : ℝ × M ↦ uncurry G ((c, p.1), p.2) :=
      funext fun ⟨t, y⟩ ↦ by simp [hc]
    rw [h]
    exact hG.continuous.comp (by fun_prop)
  have hloop (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t) :=
    hu.comp (contDiff_const.prodMk contDiff_id).contMDiff
  exact (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH
    (.of_forall hloop) hlim).congr' (hGH.mono fun s hs ↦ by simp only [hs])

/-- **The energy identity of a continuation cylinder for an exact form.** Let `ω = dα` be a
nondegenerate exact two-form on a finite-dimensional manifold and `G_z`, `z = (s, t)`, a `C¹`
homotopy from `H₀` to `H₁`, constant outside `[a, b]`: `G(s, ·) = H₀` for `s ≤ a` and
`G(s, ·) = H₁` for `s ≥ b`. Let `u` be a `C²` map, `1`-periodic in its second coordinate, solving
the Floer equation `∂_s u + J_z (∂_t u - X_{G_z}(u)) = 0` on `ℝ × [0, 1]` for almost complex
structures `J z` tamed by `ω`, whose loops `u(s, ·)` converge in `C¹` to loops `x₀` as `s → -∞` and
`x₁` as `s → ∞`, in the sense of `TauCeti.tendsto_neg_pathIntegral_sub_integral`. Then, for the
action `A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`,

`E(u) = A_{H₀}(x₀) - A_{H₁}(x₁) - ∫∫_{[a, b] × [0, 1]} (∂_s G)(s, t, u(s, t))`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G u z) =
      ENNReal.ofReal ((-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H₀ t (x₀ t)) -
        (-pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H₁ t (x₁ t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal) := by
  rw [← Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hG₀ hG₁ u]
  exact hω.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq hα hG hu hper J
    hJ hfloer (Floer.integrableOn_univ_prod_fderiv hG (hu.of_le one_le_two) hG₀ hG₁)
    (tendsto_neg_pathIntegral_sub_integral_of_eventually_eq hG (hG₀ a le_rfl)
      ((eventually_le_atBot a).mono hG₀) (hu.of_le one_le_two) hlim₀)
    (tendsto_neg_pathIntegral_sub_integral_of_eventually_eq hG (hG₁ b le_rfl)
      ((eventually_ge_atTop b).mono hG₁) (hu.of_le one_le_two) hlim₁)

/-- **The action estimate along a continuation cylinder for an exact form.** Under the hypotheses
of
`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq`,
the action `A_{H₁}(x₁)` of the asymptotic loop at `s = ∞` is at most the action `A_{H₀}(x₀)` of the
asymptotic loop at `s = -∞` minus the integral of `∂_s G` along `u`. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H₁ t (x₁ t) ≤
      (-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H₀ t (x₀ t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  rw [← Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hG₀ hG₁ u]
  exact hω.le_sub_of_tendsto_of_mextDeriv_eq hα hG hu hper J hJ hfloer
    (Floer.integrableOn_univ_prod_fderiv hG (hu.of_le one_le_two) hG₀ hG₁)
    (tendsto_neg_pathIntegral_sub_integral_of_eventually_eq hG (hG₀ a le_rfl)
      ((eventually_le_atBot a).mono hG₀) (hu.of_le one_le_two) hlim₀)
    (tendsto_neg_pathIntegral_sub_integral_of_eventually_eq hG (hG₁ b le_rfl)
      ((eventually_ge_atTop b).mono hG₁) (hu.of_le one_le_two) hlim₁)

/-- **Monotone homotopies do not increase the action.** Under the hypotheses of
`IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq`,
if every `s ↦ G_{(s, t)}(x)` is monotone, then `A_{H₁}(x₁) ≤ A_{H₀}(x₀)`. So continuation maps
along monotone homotopies preserve the action filtration. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_of_monotone_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hmono : ∀ t x, Monotone fun s ↦ G (s, t) x) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H₁ t (x₁ t) ≤
      -pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H₀ t (x₀ t) := by
  have h := hω.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq hα hG hG₀ hG₁ hu hper
    J hJ hfloer hlim₀ hlim₁
  have hc := Floer.neg_setIntegral_fderiv_le_setIntegral (a := a) (b := b) hG (hu.of_le one_le_two)
    integrableOn_zero fun z _ ↦ neg_nonpos.mpr (hmono z.2 (u z)).deriv_nonneg
  simp only [integral_zero] at hc
  linarith

/-- **The action shift of an arbitrary homotopy.** Under the hypotheses of
`IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq`,
if `-∂_s G(s, t, u(s, t)) ≤ c(s)` on `[a, b] × [0, 1]` for a function `c` integrable on `[a, b]`,
then `A_{H₁}(x₁) ≤ A_{H₀}(x₀) + ∫_a^b c`. On a compact manifold one may take
`c(s) = max_{t, x} (-∂_s G)(s, t, x)`. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {c : ℝ → ℝ} (hc : IntegrableOn c (Icc a b))
    (hGc : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun s ↦ G (s, z.2) (u z)) z.1 ≤ c z.1) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H₁ t (x₁ t) ≤
      (-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H₀ t (x₀ t)) + ∫ s in Icc a b, c s := by
  have h := hω.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq hα hG hG₀ hG₁ hu hper
    J hJ hfloer hlim₀ hlim₁
  linarith [Floer.neg_setIntegral_fderiv_le_setIntegral hG (hu.of_le one_le_two) hc hGc]

/-- A reparametrization `β` with `β = 0` on `(-∞, a]` and `β = 1` on `[b, ∞)` forces `a ≤ b`, and
the homotopy `K(β(s), t)` is then `K(0, ·)` for `s ≤ a` and `K(1, ·)` for `s ≥ b`. -/
private theorem le_and_reparam_eq {X : Type*} {K : ℝ × ℝ → X} {β : ℝ → ℝ} {a b : ℝ}
    (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1) :
    a ≤ b ∧ (∀ s ≤ a, ∀ t, K (β s, t) = K (0, t)) ∧ ∀ s ≥ b, ∀ t, K (β s, t) = K (1, t) := by
  refine ⟨le_of_not_gt fun hba ↦ ?_, fun s hs t ↦ by rw [hβ₀ s hs],
    fun s hs t ↦ by rw [hβ₁ s hs]⟩
  have h := (hβ₀ b hba.le).symm.trans (hβ₁ b le_rfl)
  norm_num at h

/-- **The action shift of a reparametrized path.** Let `K_w`, `w = (ϑ, t)`, be a `C¹` family of
Hamiltonians and `β` a monotone `C¹` reparametrization with `β = 0` on `(-∞, a]` and `β = 1` on
`[b, ∞)`, so that `G(s, t) = K(β(s), t)` is a homotopy from `K(0, ·)` to `K(1, ·)`. Under the
hypotheses of
`IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq`
for `G`, if `-∂_ϑ K(β(s), t, u(s, t)) ≤ k(t)` on `[a, b] × [0, 1]` for a function `k` integrable
on `[0, 1]`, then `A_{K(1, ·)}(x₁) ≤ A_{K(0, ·)}(x₀) + ∫₀¹ k`, whatever the profile `β`. On a
compact manifold one may take `k(t) = max_{ϑ, x} (-∂_ϑ K)(ϑ, t, x)`. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_add_of_reparam_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {a b : ℝ} (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {k : ℝ → ℝ} (hk : IntegrableOn k (Icc 0 1))
    (hKk : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1) ≤ k z.2) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, K (1, t) (x₁ t) ≤
      (-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, K (0, t) (x₀ t)) + ∫ t in Icc 0 1, k t := by
  obtain ⟨hab, hG₀, hG₁⟩ := le_and_reparam_eq (K := K) hβ₀ hβ₁
  have h := hω.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq hα
    (Floer.contMDiff_uncurry_reparam hβ hK) hG₀ hG₁ hu hper J hJ hfloer hlim₀ hlim₁
  have hc := Floer.neg_setIntegral_fderiv_reparam_le hK hβ hβm (hu.of_le one_le_two) hab hk hKk
  rw [hβ₀ a le_rfl, hβ₁ b le_rfl, sub_zero, one_mul] at hc
  linarith

/-- **The action shift of a path close to the linear one.** Under the hypotheses of
`IsNondegenerate.neg_pathIntegral_sub_integral_le_add_of_reparam_of_mextDeriv_eq`,
suppose that `∂_ϑ K ≥ K(1, ·) - K(0, ·) - ε` at `(β(s), t, u(s, t))` and that
`K(0, t, u(s, t)) - K(1, t, u(s, t)) ≤ h(t)`, on `[a, b] × [0, 1]`, for a function `h` integrable
on `[0, 1]`. Then `A_{K(1, ·)}(x₁) ≤ A_{K(0, ·)}(x₀) + ∫₀¹ h + ε`. A path `ε`-close in `C¹` to the
linear path from `K(0, ·)` to `K(1, ·)` satisfies the first hypothesis, and the linear path itself
with `ε = 0`. -/
theorem
    IsNondegenerate.neg_pathIntegral_sub_integral_le_add_integral_add_of_reparam_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {a b : ℝ} (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {ε : ℝ} (hε : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      K (1, z.2) (u z) - K (0, z.2) (u z) - ε ≤ deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1))
    {h : ℝ → ℝ} (hhi : IntegrableOn h (Icc 0 1))
    (hh : ∀ z ∈ Icc a b ×ˢ Icc 0 1, K (0, z.2) (u z) - K (1, z.2) (u z) ≤ h z.2) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, K (1, t) (x₁ t) ≤
      (-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, K (0, t) (x₀ t)) + (∫ t in Icc 0 1, h t) + ε := by
  obtain ⟨hab, hG₀, hG₁⟩ := le_and_reparam_eq (K := K) hβ₀ hβ₁
  have h' := hω.neg_pathIntegral_sub_integral_le_sub_integral_of_mextDeriv_eq hα
    (Floer.contMDiff_uncurry_reparam hβ hK) hG₀ hG₁ hu hper J hJ hfloer hlim₀ hlim₁
  linarith [Floer.neg_setIntegral_fderiv_reparam_le_integral_add hK hβ hβm (hβ₀ a le_rfl)
    (hβ₁ b le_rfl) (hu.of_le one_le_two) hab hε hhi hh]

end SmoothTwoForm

end TauCeti
