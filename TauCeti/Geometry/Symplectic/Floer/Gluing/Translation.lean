/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.NeckConstraint
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Compactness
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Glued Floer cylinders are different up to translation

Let `(V, ω)` be a finite-dimensional symplectic vector space, let `u` and `v` be connecting
trajectories of the Floer equation from `x₀` to `x` and from `x` to `x₁`, and let
`g_R = w_R + ξ_R` be glued cylinders, where `w_R = TauCeti.Floer.preglue x u v R` and the
corrections `ξ_R ∈ W^{1,q}` tend to zero as `R → ∞`. Two trajectories define the same point of the
moduli space of connecting trajectories when they differ by a translation in `s`. This file
describes the family `g_R` up to translation.

* **Limits of translates.** If `R_k → ∞` and the translates `g_{R_k}(s + c_k, t)` converge pointwise
  along an ultrafilter, the limit is a translate of `u` or of `v`, or the stationary cylinder over
  one of `x₀`, `x` and `x₁`
  (`TauCeti.SymplecticForm.eq_comp_add_or_eq_of_tendsto_preglue_add_continuousValue`). In
  particular it is never a trajectory from `x₀` to `x₁`, if the three orbits are different.
* **Injectivity.** If the `ξ_R` satisfy the neck constraints
  `TauCeti.CylinderSobolev.neckConstraint`, then for large `R` and `R'` the cylinder `g_{R'}` is a
  translate of `g_R` only if `R = R'`
  (`TauCeti.SymplecticForm.exists_forall_eq_of_preglue_add_continuousValue_comp_add_eq`).

For the injectivity, let `g_{R'}(s + a, t) = g_R(s, t)` with `R` and `R'` large. By the first
statement `a` is close to `R - R'` and to `R' - R`. The neck constraints say that `g_R` crosses one
hyperplane transverse to `u` near `s = -R`, and one transverse to `v` near `s = R`. Since each
crossing is locally unique, `a = R - R'` and `a = R' - R`.

## References

* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  spaces of trajectories, their compactification and the gluing theorem.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer

section Limits

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x x₁ : ℝ → V} {u v : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Limits of translates of pre-glued maps.** Let `u` and `v` be connecting trajectories from `x₀`
to `x` and from `x` to `x₁`, and let the gluing parameters `R_k` tend to infinity. If the translates
`w_{R_k}(s + c_k, t)` of the pre-glued maps converge pointwise to `f` along an ultrafilter, then one
of the following holds: `c_k + R_k` converges to some `e` and `f` is the translate `u(s + e, t)`;
`c_k - R_k` converges to some `e` and `f` is the translate `v(s + e, t)`; or `f` is the stationary
cylinder over one of the loops `x₀`, `x` and `x₁`. -/
private theorem eq_comp_add_or_eq_of_tendsto_preglue (hu : ω.IsConnectingTrajectory H J K x₀ x u)
    (hv : ω.IsConnectingTrajectory H J K x x₁ v) {ι : Type*} {l : Ultrafilter ι} {R c : ι → ℝ}
    (hR : Tendsto R l atTop) {f : ℝ × ℝ → V}
    (hf : ∀ z, Tendsto (fun k ↦ preglue x u v (R k) (z + (c k, 0))) l (𝓝 (f z))) :
    (∃ e, Tendsto (fun k ↦ c k + R k) l (𝓝 e) ∧ ∀ z, f z = u (z + (e, 0))) ∨
      (∃ e, Tendsto (fun k ↦ c k - R k) l (𝓝 e) ∧ ∀ z, f z = v (z + (e, 0))) ∨
        (∀ z, f z = x₀ z.2) ∨ (∀ z, f z = x z.2) ∨ ∀ z, f z = x₁ z.2 := by
  have hA (z : ℝ × ℝ) (k : ι) : z + (c k, 0) + (R k, 0) = z + (c k + R k, 0) := by
    ext <;> simp [add_assoc]
  have hB (z : ℝ × ℝ) (k : ι) : z + (c k, 0) - (R k, 0) = z + (c k - R k, 0) := by
    ext <;> simp [add_sub_assoc]
  rcases l.tendsto_atBot_or_nhds_or_atTop c with hc | ⟨e, he⟩ | hc
  · -- Where `c_k → -∞` the pre-glued maps are translates of `u`.
    rcases hu.eq_comp_add_or_eq_of_tendsto (a := fun k ↦ c k + R k) (f := f) fun z ↦
      (hf z).congr' (by
        filter_upwards [hc.eventually_le_atBot (-1 - z.1)] with k hk
        rw [preglue_of_le_neg_one (by simp only [Prod.fst_add]; linarith), hA]) with h | h | h
    exacts [.inl h, .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h)))]
  · -- In between, `u` and `v` are both near `x`.
    refine .inr (.inr (.inr (.inl fun z ↦ tendsto_nhds_unique (hf z)
      (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
        (g := fun k ↦ ‖u (z.1 + c k + R k, z.2) - x z.2‖ + ‖v (z.1 + c k + -R k, z.2) - x z.2‖)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)))))
    · have h := norm_preglue_sub_le (x := x) (u := u) (v := v) (R := R k) (z := z + (c k, 0))
      rwa [show z + (c k, 0) + (R k, 0) = (z.1 + c k + R k, z.2) by ext <;> simp,
        show z + (c k, 0) - (R k, 0) = (z.1 + c k + -R k, z.2) by ext <;> simp [sub_eq_add_neg],
        Prod.snd_add, add_zero] at h
    have h₁ := tendsto_iff_norm_sub_tendsto_zero.1 ((hu.tendstoUniformly_atTop.tendsto_at z.2).comp
      ((he.const_add z.1).add_atTop hR))
    have h₂ := tendsto_iff_norm_sub_tendsto_zero.1 ((hv.tendstoUniformly_atBot.tendsto_at z.2).comp
      ((he.const_add z.1).add_atBot (tendsto_neg_atTop_atBot.comp hR)))
    simpa using h₁.add h₂
  · -- Where `c_k → ∞` they are translates of `v`.
    rcases hv.eq_comp_add_or_eq_of_tendsto (a := fun k ↦ c k - R k) (f := f) fun z ↦
      (hf z).congr' (by
        filter_upwards [hc.eventually_ge_atTop (1 - z.1)] with k hk
        rw [preglue_of_one_le (by simp only [Prod.fst_add]; linarith), hB]) with h | h | h
    exacts [.inr (.inl h), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr h)))]

/-- **Limits of translated glued cylinders.** Let `u` and `v` be connecting trajectories from `x₀`
to `x` and from `x` to `x₁`, let `ξ_R ∈ W^{1,q}` tend to zero as `R → ∞`, and let `R_k → ∞`. If the
translates of the glued cylinders `w_{R_k} + ξ_{R_k}` by `c_k` converge pointwise to `f` along an
ultrafilter, then `f` is a translate of `u` or of `v`, by the limit of `c_k + R_k` or of
`c_k - R_k`, or the stationary cylinder over one of the loops `x₀`, `x` and `x₁`. -/
theorem eq_comp_add_or_eq_of_tendsto_preglue_add_continuousValue
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    {ξ : ℝ → CylinderSobolev.W1p V q} (hξ : Tendsto ξ atTop (𝓝 0)) {ι : Type*} {l : Ultrafilter ι}
    {R c : ι → ℝ} (hR : Tendsto R l atTop) {f : ℝ × ℝ → V}
    (hf : ∀ z, Tendsto (fun k ↦ preglue x u v (R k) (z + (c k, 0)) +
      continuousValue q (ξ (R k)) (z + (c k, 0))) l (𝓝 (f z))) :
    (∃ e, Tendsto (fun k ↦ c k + R k) l (𝓝 e) ∧ ∀ z, f z = u (z + (e, 0))) ∨
      (∃ e, Tendsto (fun k ↦ c k - R k) l (𝓝 e) ∧ ∀ z, f z = v (z + (e, 0))) ∨
        (∀ z, f z = x₀ z.2) ∨ (∀ z, f z = x z.2) ∨ ∀ z, f z = x₁ z.2 := by
  refine eq_comp_add_or_eq_of_tendsto_preglue hu hv hR fun z ↦ ?_
  have h0 : Tendsto (fun k ↦ continuousValue q (ξ (R k)) (z + (c k, 0))) l (𝓝 0) := by
    have h := ((continuousValue (V := V) q).continuous.tendsto 0).comp (hξ.comp hR)
    rw [map_zero] at h
    exact squeeze_zero_norm (fun k ↦ (continuousValue q (ξ (R k))).norm_coe_le_norm _)
      (by simpa using h.norm)
  simpa using (hf z).sub h0

/-- **Glued cylinders that are translates of each other have nearly the same neck.** Let `u` and `v`
be connecting trajectories from `x₀` to `x` and from `x` to `x₁`, with `x₀ ≠ x ≠ x₁`, and let
`ξ_R ∈ W^{1,q}` tend to zero as `R → ∞`. If `R_n → ∞`, `R'_n → ∞` and the translate of
`w_{R'_n} + ξ_{R'_n}` by `a_n` is `w_{R_n} + ξ_{R_n}`, then `a_n - R_n + R'_n` and
`a_n + R_n - R'_n` tend to zero. -/
private theorem tendsto_shift_of_preglue_comp_add_eq (hu : ω.IsConnectingTrajectory H J K x₀ x u)
    (hv : ω.IsConnectingTrajectory H J K x x₁ v) (h₀ : x₀ ≠ x) (h₁ : x ≠ x₁)
    {ξ : ℝ → CylinderSobolev.W1p V q} (hξ : Tendsto ξ atTop (𝓝 0)) {R R' a : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hR' : Tendsto R' atTop atTop)
    (ha : ∀ n z, preglue x u v (R' n) (z + (a n, 0)) + continuousValue q (ξ (R' n)) (z + (a n, 0)) =
      preglue x u v (R n) z + continuousValue q (ξ (R n)) z) :
    Tendsto (fun n ↦ a n - R n + R' n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ a n + R n - R' n) atTop (𝓝 0) := by
  -- The translates of the cylinders at `R' n` by `a n - R n` and `a n + R n` converge to `u`, `v`.
  have hu' (z : ℝ × ℝ) : Tendsto (fun n ↦ preglue x u v (R' n) (z + (a n - R n, 0)) +
      continuousValue q (ξ (R' n)) (z + (a n - R n, 0))) atTop (𝓝 (u z)) := by
    refine ((tendstoLocallyUniformly_preglue_add_continuousValue_sub (x := x) (u := u) (v := v)
      hξ).tendsto_at z |>.comp hR).congr fun n ↦ ?_
    rw [show z + (a n - R n, 0) = z - (R n, 0) + (a n, 0) by ext <;> simp; ring, ha]
    rfl
  have hv' (z : ℝ × ℝ) : Tendsto (fun n ↦ preglue x u v (R' n) (z + (a n + R n, 0)) +
      continuousValue q (ξ (R' n)) (z + (a n + R n, 0))) atTop (𝓝 (v z)) := by
    refine ((tendstoLocallyUniformly_preglue_add_continuousValue_add (x := x) (u := u) (v := v)
      hξ).tendsto_at z |>.comp hR).congr fun n ↦ ?_
    rw [show z + (a n + R n, 0) = z + (R n, 0) + (a n, 0) by ext <;> simp; ring, ha]
    rfl
  refine ⟨(tendsto_iff_ultrafilter _ _ _).2 fun l hl ↦ ?_,
    (tendsto_iff_ultrafilter _ _ _).2 fun l hl ↦ ?_⟩
  · rcases eq_comp_add_or_eq_of_tendsto_preglue_add_continuousValue hu hv hξ (hR'.mono_left hl)
      fun z ↦ (hu' z).mono_left hl with ⟨e, he, h⟩ | ⟨e, -, h⟩ | h | h | h
    · rwa [hu.eq_zero_of_comp_add_eq h₀ h] at he
    · exact absurd (hu.ends_unique (funext h ▸ hv.comp_add_right e)).1 h₀
    all_goals
      obtain ⟨s, t, hst⟩ := hu.exists_apply_ne_apply_zero h₀
      exact absurd ((h (s, t)).trans (h (0, t)).symm) hst
  · rcases eq_comp_add_or_eq_of_tendsto_preglue_add_continuousValue hu hv hξ (hR'.mono_left hl)
      fun z ↦ (hv' z).mono_left hl with ⟨e, -, h⟩ | ⟨e, he, h⟩ | h | h | h
    · exact absurd (hv.ends_unique (funext h ▸ hu.comp_add_right e)).1.symm h₀
    · rwa [hv.eq_zero_of_comp_add_eq h₁ h] at he
    all_goals
      obtain ⟨s, t, hst⟩ := hv.exists_apply_ne_apply_zero h₁
      exact absurd ((h (s, t)).trans (h (0, t)).symm) hst

end Limits

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x x₁ : ℝ → V} {u v : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Glued cylinders with different gluing parameters are not translates of each other.** Let `u`
and `v` be connecting trajectories from `x₀` to `x` and from `x` to `x₁` between orbits, with
`x₀ ≠ x ≠ x₁`. Let `ξ_R ∈ W^{1,q}` tend to zero as `R → ∞` and satisfy the neck constraints for
functionals `lu`, `lv` with `lu (∂_s u zu) ≠ 0` and `lv (∂_s v zv) ≠ 0`, and suppose that the glued
cylinders `w_R + ξ_R` are connecting trajectories, for large `R`. Then for all large `R` and `R'`,
the cylinder `w_{R'} + ξ_{R'}` is a translate of `w_R + ξ_R` only if `R = R'`. -/
theorem exists_forall_eq_of_preglue_add_continuousValue_comp_add_eq
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    (h₀ : x₀ ≠ x) (h₁ : x ≠ x₁) {zu zv : ℝ × ℝ} {lu lv : V →L[ℝ] ℝ}
    (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0) (hlv : lv (fderiv ℝ v zv (1, 0)) ≠ 0)
    {ξ : ℝ → CylinderSobolev.W1p V q} (hξ : Tendsto ξ atTop (𝓝 0))
    (hneck : ∀ᶠ R in atTop, neckConstraint q zu zv lu lv R (ξ R) = 0)
    (hG : ∀ᶠ R in atTop, ω.IsConnectingTrajectory H J K x₀ x₁
      fun z ↦ preglue x u v R z + continuousValue q (ξ R) z) :
    ∃ R₀, ∀ R > R₀, ∀ R' > R₀, ∀ a : ℝ,
      (∀ z, preglue x u v R' (z + (a, 0)) + continuousValue q (ξ R') (z + (a, 0)) =
        preglue x u v R z + continuousValue q (ξ R) z) → R = R' := by
  set g : ℝ → ℝ × ℝ → V := fun R z ↦ preglue x u v R z + continuousValue q (ξ R) z
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hG.and (hneck.and
    ((eventually_ge_atTop (zu.1 + 1)).and (eventually_ge_atTop (1 - zv.1)))))
  by_contra! hcon
  choose R hR R' hR' a ha hne using fun n : ℕ ↦ hcon (max R₁ n)
  have htop {S : ℕ → ℝ} (hS : ∀ n, S n > max R₁ n) : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right _ _).trans (hS n).le) tendsto_natCast_atTop_atTop
  have hge {S : ℕ → ℝ} (hS : ∀ n, S n > max R₁ n) (n : ℕ) : R₁ ≤ S n :=
    (le_max_left _ _).trans (hS n).le
  have hgu := tendstoLocallyUniformly_preglue_add_continuousValue_sub (x := x) (u := u) (v := v) hξ
  have hgv := tendstoLocallyUniformly_preglue_add_continuousValue_add (x := x) (u := u) (v := v) hξ
  replace ha (n : ℕ) (z : ℝ × ℝ) : g (R' n) (z + (a n, 0)) = g (R n) z := ha n z
  obtain ⟨hα, hβ⟩ := tendsto_shift_of_preglue_comp_add_eq hu hv h₀ h₁ hξ (htop hR) (htop hR') ha
  -- The neck constraints put both cylinders on the same level, so these quantities vanish.
  have hlevel {S : ℝ} (hS : R₁ ≤ S) : lu (g S (zu - (S, 0))) = lu (u zu) ∧
      lv (g S (zv + (S, 0))) = lv (v zv) := by
    obtain ⟨-, h, hzu, hzv⟩ := hR₁ S hS
    exact (neckConstraint_eq_zero_iff (by linarith) (by linarith) _).1 h
  have hwu (n : ℕ) : ω.IsConnectingTrajectory H J K x₀ x₁ fun z ↦ g (R' n) (z + (-R' n, 0)) :=
    (hR₁ _ (hge hR' n)).1.comp_add_right _
  have hwv (n : ℕ) : ω.IsConnectingTrajectory H J K x₀ x₁ fun z ↦ g (R' n) (z + (R' n, 0)) :=
    (hR₁ _ (hge hR' n)).1.comp_add_right _
  have hα0 : ∀ᶠ n in atTop, a n - R n + R' n = 0 := by
    refine (IsConnectingTrajectory.tendstoLocallyUniformly_fderiv hwu hH hHper hJ hJper hK hJt hx₀
      hx₁ (hu.contDiff_nat 1) fun z ↦ ?_).eventually_eq_zero_of_apply_add_smul_eq
      ((hu.contDiff_nat 1).continuous_fderiv one_ne_zero).continuousAt hlu hα
      (.of_forall fun n ↦ ?_)
    · refine ((hgu.tendsto_at z).comp (htop hR')).congr fun n ↦ ?_
      exact congrArg (g (R' n)) (by ext <;> simp [sub_eq_add_neg])
    · have h₁ : zu + (a n - R n + R' n) • ((1 : ℝ), (0 : ℝ)) + (-R' n, 0) =
          zu + (a n - R n, 0) := by
        ext <;> simp; ring
      have h₂ : zu + (-R' n, 0) = zu - (R' n, 0) := by ext <;> simp [sub_eq_add_neg]
      have h₃ : zu + (a n - R n, 0) = zu - (R n, 0) + (a n, 0) := by ext <;> simp; ring
      simp only [h₁, h₂, h₃, ha, (hlevel (hge hR n)).1, (hlevel (hge hR' n)).1]
  have hβ0 : ∀ᶠ n in atTop, a n + R n - R' n = 0 := by
    have hd := IsConnectingTrajectory.tendstoLocallyUniformly_fderiv hwv hH hHper hJ hJper hK hJt
      hx₀ hx₁ (hv.contDiff_nat 1) fun z ↦ (hgv.tendsto_at z).comp (htop hR')
    refine hd.eventually_eq_zero_of_apply_add_smul_eq
      ((hv.contDiff_nat 1).continuous_fderiv one_ne_zero).continuousAt hlv hβ
      (.of_forall fun n ↦ ?_)
    have h₁ : zv + (a n + R n - R' n) • ((1 : ℝ), (0 : ℝ)) + (R' n, 0) =
        zv + (R n, 0) + (a n, 0) := by
      ext <;> simp; ring
    simp only [h₁, ha, (hlevel (hge hR n)).2, (hlevel (hge hR' n)).2]
  obtain ⟨n, hn, hn'⟩ := (hα0.and hβ0).exists
  exact hne n (by linarith)

end TauCeti.SymplecticForm
