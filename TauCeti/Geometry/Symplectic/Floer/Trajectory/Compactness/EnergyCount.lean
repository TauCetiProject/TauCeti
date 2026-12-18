/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Level
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Symplectic.Floer.Breaking.Manifold
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.EnergyCount
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Stationary

/-!
# No energy is lost between the levels of Floer cylinders in a weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold, and let `H` be a Hamiltonian of period one in time. The action
`A_H` of contractible loops (`TauCeti.contractibleLoopAction`) increases along a Floer cylinder
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, and the energy over `[a, b] × [0, 1]` is the increase
`A_H(u(b, ·)) - A_H(u(a, ·))`
(`setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).

A breaking sequence of Floer cylinders `u_k` converges to a broken trajectory, a chain of levels
joined at periodic orbits. The levels are selected at regular action values `b`, values that are
not the action of a periodic orbit with a cap: the translates of `u_k` by shifts `σ_k` at which the
loop has action `b` converge to a nonstationary Floer cylinder
(`exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). Two consecutive levels meet at a periodic orbit when no
energy is lost along the neck between them, and the extreme levels reach the end orbits of the
cylinders when no energy is lost beyond them
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`). This file supplies these
energy counts, from the action: for two levels whose regular values enclose at most one critical
value, and for a level whose regular value is separated from the common start or end action of the
cylinders by no other critical value. All results are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **The end actions of a Floer cylinder are critical values.** For a smooth Floer cylinder `g` of
  finite energy, the actions `A_H(g(s, ·))` converge as `s → ±∞` to actions of one-periodic orbits
  with caps (`exists_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact`,
  `exists_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact`). The action is monotone
  (`TauCeti.SmoothTwoForm.IsNondegenerate.monotone_contractibleLoopAction`), and the translates
  `g(· + s_k, ·)` converge along a subsequence
  (`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`). Their limit has zero
  energy, since the energy of `g` escapes beyond `s_k`
  (`TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_eq_zero_of_tendsto_mfderiv_comp_add`), so it
  is stationary (`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_zero_iff`)
  and lies over a periodic orbit, to whose action the actions of the loops `g(s_k, ·)` converge.
* **The energy of a neck is the gap of the actions of its levels.** If the translates of `u_k` at
  shifts `σ_k` and `σ'_k`, with `σ'_k - σ_k → ∞`, converge to levels `g` and `g'`, the energy of
  `u_k` over `(σ_k + R, σ'_k - R) × [0, 1]` is `A_H(u_k(σ'_k - R, ·)) - A_H(u_k(σ_k + R, ·))`. As
  `k → ∞` it tends to `A_H(g'(-R, ·)) - A_H(g(R, ·))`, and as `R → ∞` to the difference of the
  action of `g'` at `s = -∞` and of `g` at `s = ∞`. When this difference is not positive, no energy
  is lost along the neck
  (`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_tendsto_contractibleLoopAction`).
  This is the statement for the ends of Floer half-cylinders
  (`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_contMDiffOn`), applied to the
  translates `u_k(· + σ_k - k, ·)`, whose levels sit at the heights `k → ∞` and `k + σ'_k - σ_k`.
* **Consecutive levels meet.** Let the loops of `u_k` at `σ_k` and `σ'_k` have the actions `b` and
  `b'`, and suppose that at most one critical value lies in `[b, b']`. The end action of `g` and
  the start action of `g'` are critical values, and both lie in `[b, b']`: above `b'` the loops of
  `u_k` beyond `σ_k` would pass the level `b'` before `σ'_k`. So they agree
  (`exists_tendsto_contractibleLoopAction_atTop_and_tendsto_atBot_of_isWeaklyExact`), no
  energy is lost along the neck
  (`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact`), and
  the end of `g` is the start of `g'`
  (`exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_isWeaklyExact`).
* **No energy is lost beyond a level whose end action is that of the cylinders.** Suppose that
  the actions of all `u_k` tend to `a₀` as `s → -∞`. The energy of `u_k` below `σ_k - R` is
  `A_H(u_k(σ_k - R, ·)) - a₀`, by
  `setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction`, which tends to
  `A_H(g(-R, ·)) - a₀` as `k → ∞`, and to the difference of the start action of `g` and `a₀` as
  `R → ∞`. When this difference is not positive, no energy is lost below the
  shifts, by
  `forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_tendsto_contractibleLoopAction`,
  and likewise above them for the end action, by
  `forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_tendsto_contractibleLoopAction`.
  The latter is the statement for the ends of Floer half-cylinders
  (`forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_add_lt_of_contMDiffOn`), applied to
  the translates `u_k(· + σ_k - k, ·)`, whose level sits at the heights `k → ∞`.
* **The extreme levels reach the end orbits.** Let the loops of `u_k` at `σ_k` have the action `b`,
  and suppose that no critical value other than `a₀` lies in `[a₀, b]`. The start action of `g` is
  a critical value in `[a₀, b]`, since the actions of the `u_k` are at least `a₀`. So it is `a₀`
  (`tendsto_contractibleLoopAction_atBot_of_isWeaklyExact`), and no energy is lost below the shifts
  (`forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_isWeaklyExact`). If the loops
  of all `u_k` converge to `x₀` as `s → -∞`, so do those of `g`
  (`tendstoUniformlyOn_atBot_of_isWeaklyExact`). Symmetrically, the highest level ends at the
  common end action and end loop of the cylinders
  (`tendsto_contractibleLoopAction_atTop_of_isWeaklyExact`,
  `forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_isWeaklyExact`,
  `tendstoUniformlyOn_atTop_of_isWeaklyExact`).

The assembly of the levels at all regular values between the end actions into a broken trajectory
is not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the convergence of Floer trajectories to broken
  trajectories and the energy of the necks.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-! ### The actions at the ends of a Floer cylinder -/

omit [I.Boundaryless] [T2Space M] in
/-- A limit `h` of the translates `g(· + s_k, ·)` of a Floer cylinder `g` of finite energy, with
`|s_k| → ∞` and convergence in `C¹` in every extended chart, is stationary: the energy of `g`
escapes beyond `s_k`, so `h` has zero energy. -/
private theorem forall_apply_eq_of_tendsto_comp_add (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 g)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (cocompact ℝ)) {h : ℝ × ℝ → M}
    (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 h) (hhper : ∀ a t, h (a, t + 1) = h (a, t))
    (hpt : ∀ z, Tendsto (fun k ↦ g (z + (s k, 0))) atTop (𝓝 (h z)))
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ g (z + (s k, 0))))
      (fderiv ℝ (extChartAt I α ∘ h)) atTop (h ⁻¹' (extChartAt I α).source))
    (hhfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (h z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) h z).toLinearMap) (a t : ℝ) :
    h (a, t) = h (0, t) := by
  have hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g z) ≠ ⊤ :=
    (hgint.congr_set_ae
      (Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc).symm).lintegral_lt_top.ne
  -- The derivatives of the translates converge in the tangent bundle.
  have hdu : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ∀ w : ℝ × ℝ, Tendsto (fun k ↦
      (⟨g (z + (s k, 0)), mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun y ↦ g (y + (s k, 0))) z w⟩ :
        TangentBundle I M)) atTop (𝓝 ⟨h z, mfderiv 𝓘(ℝ, ℝ × ℝ) I h z w⟩) := fun z _ w ↦
    tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp
      (Q := fun k y ↦ g (y + (s k, 0))) hh.continuous.continuousAt (mem_extChartAt_source (h z))
      (.of_forall fun k ↦ (hg.continuous.comp
        (by fun_prop : Continuous fun y : ℝ × ℝ ↦ y + (s k, 0))).continuousAt)
      (hpt z) w (((ContinuousLinearMap.apply ℝ _ w).continuous.tendsto _).comp
        ((hd (h z)).tendsto_at (mem_extChartAt_source (h z))))
  have hzero := lintegral_floerEnergyDensity_eq_zero_of_tendsto_mfderiv_comp_add hω hH isOpen_univ
    hg.contMDiffOn (subset_univ _) hfin hs
    (fun _ _ ↦ .of_forall fun _ ↦ prod_mono (subset_univ _) le_rfl) hdu
  -- A Floer cylinder of zero energy is stationary on the strip, and by periodicity everywhere.
  have hst := (hω.lintegral_floerEnergyDensity_eq_zero_iff hH hh (J := fun z ↦ J z.2 (h z))
    (fun _ _ ↦ hJt _ _) fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hhfl z)).1
    hzero
  rw [← Periodic.apply_fract (f := fun τ ↦ h (a, τ)) (hhper a) t,
    ← Periodic.apply_fract (f := fun τ ↦ h (0, τ)) (hhper 0) t]
  exact hst a _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- Along a subsequence of any sequence of heights `s_k` with `|s_k| → ∞`, the actions of the
loops `g(s_k, ·)` of a smooth Floer cylinder `g` of finite energy, one loop of which has a cap,
converge to the action of a one-periodic orbit with a cap. The translates `g(· + s_k, ·)` converge,
along a subsequence, to a stationary Floer cylinder, which lies over that orbit. -/
private theorem exists_subseq_tendsto_contractibleLoopAction [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ g (s, t)) {s : ℕ → ℝ} (hs : Tendsto s atTop (cocompact ℝ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      Tendsto (fun n ↦ contractibleLoopAction ω.val H fun t ↦ g (s (φ n), t)) atTop (𝓝 L) := by
  have hg₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g := hg.of_le (by simp)
  obtain ⟨φ, h, hφ, hh, hhper, hconv, hpt, hd, hhfl, -, -⟩ :=
    exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt
      hJ₀ he he_inj (u := fun _ ↦ g) (fun _ ↦ hg) (fun _ ↦ hgper) (fun _ ↦ hgfl) (fun _ ↦ hgint)
      (fun _ ↦ le_rfl) s
  -- The limit of the translates lies over a periodic orbit.
  have horb := mem_periodicSolutions_of_forall_apply_eq (hh.mdifferentiable two_ne_zero) hhper hhfl
    (forall_apply_eq_of_tendsto_comp_add hω (hH.of_le (by norm_num)) hJt (hg.of_le (by simp))
      hgint (hs.comp hφ.tendsto_atTop) (hh.of_le one_le_two) hhper hpt hd hhfl)
  -- The actions of the loops of the translates at `s = 0` converge to the action of the orbit.
  have hloop (n : ℕ) : (fun t ↦ g ((0, t) + (s (φ n), 0))) = fun t ↦ g (s (φ n), t) :=
    funext fun t ↦ by simp
  have hcapv (n : ℕ) : ∃ w, IsCap I w fun t ↦ g ((0, t) + (s (φ n), 0)) :=
    hloop n ▸ exists_isCap_of_exists_isCap hg₂ (fun z ↦ hgper z.1 z.2) hcap _
  obtain ⟨⟨w, hw⟩, hA⟩ := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    hωe hH.continuous he.continuous he_inj (u := fun n z ↦ g (z + (s (φ n), 0)))
    (fun _ ↦ hg₂.comp (contDiff_id.add contDiff_const).contMDiff)
    (fun n a t ↦ by simpa using hgper (a + s (φ n)) t) hcapv hh hhper hconv hd
  exact ⟨φ, hφ, _, ⟨_, ⟨horb, w, hw⟩, rfl⟩, by simpa only [hloop] using hA⟩

/-- **The action at the positive end of a Floer cylinder is a critical value.** Let `ω` be a
nondegenerate weakly exact two-form on a closed manifold `M`, `H` a `C³` Hamiltonian of period one
in time, and `J_t` almost complex structures as in the compactness theorem
(`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`, in this namespace),
with `e : M → F` an injective `C¹` map into a normed space. Let `g` be a smooth Floer cylinder of
period one in `t`, with integrable energy density over the strip `ℝ × [0, 1)`, one loop of which
has a cap. Then as `s → ∞` the actions of the loops `g(s, ·)` converge to the action of a
one-periodic orbit of `X_H` with a cap. -/
theorem exists_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ g (s, t)) :
    ∃ L ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 L) := by
  obtain ⟨φ, hφ, L, hL, hA⟩ := exists_subseq_tendsto_contractibleLoopAction hω hωe hH hHper hJ
    hJper hJt hJ₀ he he_inj hg hgper hgfl hgint hcap (s := fun n ↦ (n : ℝ))
    (tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact)
  have hmono := hω.monotone_contractibleLoopAction hωe (hH.of_le (by norm_num)) hJt
    (hg.of_le (by simp)) hgper hgfl hcap
  -- The action is monotone, so its limit along the subsequence is its limit.
  exact ⟨L, hL, (tendsto_iff_tendsto_subseq_of_monotone hmono
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)).2 hA⟩

/-- **The action at the negative end of a Floer cylinder is a critical value.** Under the
hypotheses of `exists_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact`, as `s → -∞` the
actions of the loops `g(s, ·)` converge to the action of a one-periodic orbit of `X_H` with a
cap. -/
theorem exists_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ g (s, t)) :
    ∃ L ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atBot (𝓝 L) := by
  have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, L, hL, hA⟩ := exists_subseq_tendsto_contractibleLoopAction hω hωe hH hHper hJ
    hJper hJt hJ₀ he he_inj hg hgper hgfl hgint hcap (hneg.mono_right atBot_le_cocompact)
  have hmono := hω.monotone_contractibleLoopAction hωe (hH.of_le (by norm_num)) hJt
    (hg.of_le (by simp)) hgper hgfl hcap
  -- The action is monotone, so antitone on `ℝᵒᵈ`, whose `atTop` is the `atBot` of `ℝ`; its
  -- limit along the subsequence is its limit.
  exact ⟨L, hL, (tendsto_iff_tendsto_subseq_of_antitone (ι₂ := ℝᵒᵈ) hmono.dual_left
    (hneg.comp hφ.tendsto_atTop)).2 hA⟩

/-! ### No energy is lost along a neck -/

section Neck

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The translate `u(· + c, ·)` of a `C²` Floer cylinder `u` of period one in `t`, one loop of
which has a cap, is a Floer half-cylinder beyond `0` in the form taken by the statements for
half-cylinders: smooth on `(0, ∞) × ℝ`, of period one in `t`, solving the Floer equation, and with
a capped loop at a positive height. -/
private theorem contMDiffOn_and_isComplexLinearMap_and_isCap_comp_add
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) (c : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (fun z ↦ u (z + (c, 0))) (Ioi 0 ×ˢ univ) ∧
      (∀ s t, u ((s, t + 1) + (c, 0)) = u ((s, t) + (c, 0))) ∧
      (∀ z : ℝ × ℝ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u (z + (c, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (c, 0))) z).toLinearMap) ∧
      ∃ s₀ > (0 : ℝ), ∃ w, IsCap I w fun t ↦ u ((s₀, t) + (c, 0)) := by
  refine ⟨(hu.comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn,
    fun s t ↦ by simp only [Prod.mk_add_mk, add_zero, hper], fun z ↦ ?_,
    1, one_pos, by simpa only [Prod.mk_add_mk, add_zero] using
      exists_isCap_of_exists_isCap hu (fun z ↦ hper z.1 z.2) hcap _⟩
  have h := hfl (z + (c, 0))
  rw [Prod.snd_add, add_zero] at h
  exact isComplexLinearMap_perturbedMFDeriv_comp_add_right ω rfl (by simp) h

/-- Two translations along `s` of a map on the cylinder compose to one. -/
private theorem comp_add_add_eq {X : Type*} (u : ℝ × ℝ → X) {c d c' : ℝ} (h : c + d = c') :
    (fun z ↦ u (z + (c, 0) + (d, 0))) = fun z ↦ u (z + (c', 0)) :=
  funext fun z ↦ by
    rw [add_assoc, show ((c, 0) + (d, 0) : ℝ × ℝ) = (c', 0) by rw [Prod.mk_add_mk, h, add_zero]]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Translation along `s` preserves the energy over a product `A × [0, 1]`: the energy of the
translate `u(· + c, ·)` over `B × [0, 1]`, for `B` the translate of `A` by `-c`, is the energy of
`u` over `A × [0, 1]`. -/
private theorem setLIntegral_prod_Icc_floerEnergyDensity_comp_add (u : ℝ × ℝ → M) (c : ℝ)
    {A B : Set ℝ} (hAB : (· + c) ⁻¹' A = B) :
    ∫⁻ z in B ×ˢ Icc 0 1, ENNReal.ofReal
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (c, 0))) z) =
      ∫⁻ z in A ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  have htr := lintegral_floerEnergyDensity_comp_add_right ω (fun _ _ ↦ 0) (fun w ↦ H w.2) u
    (c, 0) (A ×ˢ Icc 0 1)
  have hpre : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' (A ×ˢ Icc 0 1) = B ×ˢ Icc 0 1 := by
    ext ⟨s, t⟩
    simp [← hAB]
  simpa only [Prod.snd_add, add_zero, hpre] using htr

variable {F : Type*} [UniformSpace F] [T2Space F] {e : M → F}

/-- **No energy is lost along a neck whose action gap closes.** Let `ω` be a nondegenerate weakly
exact two-form on a closed manifold `M`, `H` a `C¹` Hamiltonian and `J_t` almost complex structures
tamed by `ω`. Let `u_k` be `C²` Floer cylinders of period one in `t`, one loop of each having a
cap, and let `σ_k`, `σ'_k` be shifts with `σ'_k - σ_k → ∞`. Suppose that the translates
`u_k(· + σ_k, ·)` and `u_k(· + σ'_k, ·)` converge to `C²` maps `g` and `g'`, of period one in `t`,
in the form given by the compactness theorem
(`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`, in this namespace): locally
uniformly after an injective continuous map `e` into a Hausdorff uniform space, with their
derivatives converging locally uniformly in every extended chart. If the actions of the loops of
`g` tend to `a` as `s → ∞`, those of `g'` tend to `a'` as `s → -∞`, and `a' ≤ a`, then no energy
is lost along the neck: for every `δ > 0` there is `R` such that the energy of `u_k` over
`(σ_k + R, σ'_k - R) × [0, 1]` is less than `δ` for all large `k`. -/
theorem forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_tendsto_contractibleLoopAction
    [CompactSpace M] (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {σ σ' : ℕ → ℝ}
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop) {g g' : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hg' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g') (hg'per : ∀ s t, g' (s, t + 1) = g' (s, t))
    (hconv' : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ' k, 0))) (e ∘ g') atTop)
    (hd' : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ' k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g')) atTop (g' ⁻¹' (extChartAt I α).source))
    {a a' : ℝ} (ha : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 a))
    (ha' : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g' (s, t)) atBot (𝓝 a'))
    (ha'a : a' ≤ a) :
    ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + R) (σ' k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  -- The translates `u_k(· + (σ_k - k, 0))` meet the levels at the heights `k → ∞` and
  -- `k + σ'_k - σ_k`, so the statement for half-cylinders applies to them.
  have hσk (k : ℕ) := comp_add_add_eq (u k) (d := σ k - k) (c' := σ k)
    (add_sub_cancel (k : ℝ) _)
  have hσ'k (k : ℕ) := comp_add_add_eq (u k) (d := σ k - k) (c := k + (σ' k - σ k))
    (c' := σ' k) (by ring)
  choose hu' hper' hfl' hcap' using fun k ↦
    contMDiffOn_and_isComplexLinearMap_and_isCap_comp_add (hu k) (hper k) (hfl k) (hcap k)
      (σ k - k)
  intro δ hδ
  obtain ⟨R, hR⟩ := hω.forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_contMDiffOn
    hωe hH hJt he he_inj (u := fun k z ↦ u k (z + (σ k - k, 0))) (a := 0) (b := 0)
    hu' hper' (fun k z _ ↦ hfl' k z) hcap' tendsto_natCast_atTop_atTop
    (σ' := fun k ↦ k + (σ' k - σ k)) (by simpa using hσ)
    hg hgper (by simpa only [hσk] using hconv) (by simpa only [hσk] using hd)
    hg' hg'per (by simpa only [hσ'k] using hconv') (by simpa only [hσ'k] using hd')
    ha ha' ha'a δ hδ
  -- Translation preserves the energy.
  refine ⟨R, hR.mono fun k hk ↦ ?_⟩
  rwa [← setLIntegral_prod_Icc_floerEnergyDensity_comp_add (u k) (σ k - k)
    (B := Ioo (k + R) (k + (σ' k - σ k) - R))
    (by rw [preimage_add_const_Ioo]; congr 1 <;> ring)]

/-- **No energy is lost below a level whose start action is the start action of the cylinders.**
Let `ω` be a nondegenerate weakly exact two-form on a closed manifold `M`, `H` a `C¹` Hamiltonian
and `J_t` almost complex structures tamed by `ω`. Let `u_k` be `C²` Floer cylinders of period one
in `t`, one loop of each having a cap, whose actions all tend to `a₀` as `s → -∞`, and let `σ_k` be
shifts. Suppose that the translates `u_k(· + σ_k, ·)` converge to a `C²` map `g`, of period one in
`t`, in the form given by the compactness theorem
(`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`, in this namespace). If the
actions of the loops of `g` tend to `a` as `s → -∞` and `a ≤ a₀`, then no energy is lost below the
shifts: for every `δ > 0` there is `R` such that the energy of `u_k` over
`(-∞, σ_k - R) × [0, 1]` is less than `δ` for all large `k`. -/
theorem
    forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_tendsto_contractibleLoopAction
    [CompactSpace M] (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₀ : ℝ}
    (hu₀ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atBot (𝓝 a₀))
    {σ : ℕ → ℝ} {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    {a : ℝ} (ha : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atBot (𝓝 a))
    (ha₀ : a ≤ a₀) :
    ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Iio (σ k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  -- The energy below `σ_k - R` is `A_H(u_k(σ_k - R, ·)) - a₀`, which tends to
  -- `A_H(g(-R, ·)) - a₀` as `k → ∞`, and then to `a - a₀ ≤ 0` as `R → ∞`.
  intro δ hδ
  -- A margin `R` at which the level is within `δ` of the limit of its action.
  obtain ⟨R, hR⟩ := ((ha.comp tendsto_neg_atTop_atBot).eventually
    (gt_mem_nhds (show a < a₀ + δ by linarith))).exists
  refine ⟨R, ?_⟩
  have h₁ := (exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
    hH.continuous he he_inj hu hper hcap hg hgper hconv hd (-R)).2
  filter_upwards [h₁.eventually (gt_mem_nhds hR)] with k hk
  calc _ ≤ ∫⁻ z in Iic (σ k + -R) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) :=
        lintegral_mono_set (prod_mono (by rw [← sub_eq_add_neg]; exact Iio_subset_Iic_self) le_rfl)
    _ = ENNReal.ofReal ((contractibleLoopAction ω.val H fun t ↦ u k (σ k + -R, t)) - a₀) :=
        hω.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction hωe hH (hu k)
          (fun z ↦ hper k z.1 z.2) (fun z ↦ J z.2 (u k z)) (fun _ _ ↦ hJt _ _)
          (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl k z)) (hcap k)
          (hu₀ k)
    _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith)

/-- **No energy is lost above a level whose end action is the end action of the cylinders.**
Under the hypotheses of
`forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_tendsto_contractibleLoopAction`,
with the actions of all `u_k` tending to `a₁` as `s → ∞` instead, if the actions of the loops of `g`
tend to `a` as `s → ∞` and `a₁ ≤ a`, then no energy is lost above the shifts: for every `δ > 0`
there is `R` such that the energy of `u_k` over `(σ_k + R, ∞) × [0, 1]` is less than `δ` for all
large `k`. -/
theorem
    forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_tendsto_contractibleLoopAction
    [CompactSpace M] (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₁ : ℝ}
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁))
    {σ : ℕ → ℝ} {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    {a : ℝ} (ha : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 a))
    (ha₁ : a₁ ≤ a) :
    ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi (σ k + R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  -- The translates `u_k(· + (σ_k - k, 0))` meet the level at the heights `k → ∞`, so the
  -- statement for half-cylinders applies to them.
  have hσk (k : ℕ) := comp_add_add_eq (u k) (d := σ k - k) (c' := σ k)
    (add_sub_cancel (k : ℝ) _)
  choose hu' hper' hfl' hcap' using fun k ↦
    contMDiffOn_and_isComplexLinearMap_and_isCap_comp_add (hu k) (hper k) (hfl k) (hcap k)
      (σ k - k)
  intro δ hδ
  obtain ⟨R, hR⟩ :=
    hω.forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_add_lt_of_contMDiffOn hωe hH hJt
      he he_inj (u := fun k z ↦ u k (z + (σ k - k, 0))) (a := 0) (b := 0)
      hu' hper' (fun k z _ ↦ hfl' k z) hcap'
      (fun k ↦ by simpa only [Prod.mk_add_mk, add_zero, comp_def, id] using
        (hu₁ k).comp (tendsto_atTop_add_const_right _ (σ k - k) tendsto_id))
      tendsto_natCast_atTop_atTop hg hgper (by simpa only [hσk] using hconv)
      (by simpa only [hσk] using hd) ha ha₁ δ hδ
  -- Translation preserves the energy.
  refine ⟨R, hR.mono fun k hk ↦ ?_⟩
  rwa [← setLIntegral_prod_Icc_floerEnergyDensity_comp_add (u k) (σ k - k) (B := Ioi (k + R))
    (by rw [preimage_add_const_Ioi]; congr 1; ring)]

end Neck

/-! ### Consecutive levels at regular action values -/

/-- The end action of a level `g` of Floer cylinders `u_k`, the limit of the translates
`u_k(· + σ_k, ·)` at shifts `σ_k` at which the loops of `u_k` have the action `b`, is the action of
a one-periodic orbit with a cap, and is at least `b`. -/
private theorem exists_tendsto_contractibleLoopAction_atTop_ge_of_level
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    {σ : ℕ → ℝ} {b : ℝ} (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1)) :
    ∃ a ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 a) ∧ b ≤ a := by
  have hlev := exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
    hH.continuous he.continuous he_inj hu hper hcap hg hgper hconv hd
  -- The level has the action `b` at `s = 0`, and is smooth.
  have hg0 : contractibleLoopAction ω.val H (fun t ↦ g (0, t)) = b :=
    tendsto_nhds_unique (hlev 0).2 (by simp [hb])
  obtain ⟨a, ha, hga⟩ := exists_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact hω hωe
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJper hJt hJ₀ he he_inj
    (contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical hω (n := ⊤) hH hJ
      (hg.of_le one_le_two) hgfl) hgper hgfl hgint ⟨0, (hlev 0).1⟩
  -- The action of `g` increases from `b` to `a` on `[0, ∞)`.
  exact ⟨a, ha, hga, hg0 ▸ (hω.monotone_contractibleLoopAction hωe (hH.of_le (by norm_num)) hJt hg
    hgper hgfl ⟨0, (hlev 0).1⟩).ge_of_tendsto hga 0⟩

/-- The start action of a level `g` of Floer cylinders `u_k`, the limit of the translates
`u_k(· + σ_k, ·)` at shifts `σ_k` at which the loops of `u_k` have the action `b`, is the action of
a one-periodic orbit with a cap, and is at most `b`. -/
private theorem exists_tendsto_contractibleLoopAction_atBot_le_of_level
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    {σ : ℕ → ℝ} {b : ℝ} (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1)) :
    ∃ a ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atBot (𝓝 a) ∧ a ≤ b := by
  have hlev := exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
    hH.continuous he.continuous he_inj hu hper hcap hg hgper hconv hd
  -- The level has the action `b` at `s = 0`, and is smooth.
  have hg0 : contractibleLoopAction ω.val H (fun t ↦ g (0, t)) = b :=
    tendsto_nhds_unique (hlev 0).2 (by simp [hb])
  obtain ⟨a, ha, hga⟩ := exists_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact hω hωe
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJper hJt hJ₀ he he_inj
    (contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical hω (n := ⊤) hH hJ
      (hg.of_le one_le_two) hgfl) hgper hgfl hgint ⟨0, (hlev 0).1⟩
  -- The action of `g` increases from `a` to `b` on `(-∞, 0]`.
  exact ⟨a, ha, hga, hg0 ▸ (hω.monotone_contractibleLoopAction hωe (hH.of_le (by norm_num)) hJt hg
    hgper hgfl ⟨0, (hlev 0).1⟩).le_of_tendsto hga 0⟩

/-- **Consecutive levels at regular action values share their facing critical value.** Under the
hypotheses of `forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact`, the
actions of the loops of the lower level `g` and of the upper level `g'` converge, as `s → ∞` along
`g` and as `s → -∞` along `g'`, to the same action `a` of a one-periodic orbit with a cap: both
limits are critical values in `[b, b']`, which contains at most one. -/
theorem exists_tendsto_contractibleLoopAction_atTop_and_tendsto_atBot_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {σ σ' : ℕ → ℝ}
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop) {b b' : ℝ}
    (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hb' : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ' k, t)) = b')
    (hspec : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b b').Subsingleton)
    {g g' : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1))
    (hg' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g') (hg'per : ∀ s t, g' (s, t + 1) = g' (s, t))
    (hconv' : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ' k, 0))) (e ∘ g') atTop)
    (hd' : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ' k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g')) atTop (g' ⁻¹' (extChartAt I α).source))
    (hg'fl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g' z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g' z).toLinearMap)
    (hg'int : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g')
      (univ ×ˢ Ico 0 1)) :
    ∃ a ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 a) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g' (s, t)) atBot (𝓝 a) := by
  have hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hH.of_le (by norm_num)
  have hlev := exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
    hH.continuous he.continuous he_inj hu hper hcap hg hgper hconv hd
  have hlev' := exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
    hH.continuous he.continuous he_inj hu hper hcap hg' hg'per hconv' hd'
  have hmono (k : ℕ) := hω.monotone_contractibleLoopAction hωe hH₁ hJt (hu k) (hper k) (hfl k)
    (hcap k)
  -- The end action `b ≤ a` of `g` and the start action `a' ≤ b'` of `g'` are actions of capped
  -- orbits.
  obtain ⟨a, ha, hga, hba⟩ := exists_tendsto_contractibleLoopAction_atTop_ge_of_level hω hωe hH
    hHper hJ hJper hJt hJ₀ he he_inj hu hper hcap hb hg hgper hconv hd hgfl hgint
  obtain ⟨a', ha', hga', ha'b'⟩ := exists_tendsto_contractibleLoopAction_atBot_le_of_level hω hωe
    hH hHper hJ hJper hJt hJ₀ he he_inj hu hper hcap hb' hg' hg'per hconv' hd' hg'fl hg'int
  -- Both lie in `[b, b']`: across the neck the action of `u_k` increases from `b` to `b'`.
  have hab' : a ≤ b' := by
    by_contra! h
    obtain ⟨R, hR⟩ := (hga.eventually (lt_mem_nhds h)).exists
    obtain ⟨k, hk, hkσ⟩ := (((hlev R).2.eventually (lt_mem_nhds hR)).and
      (hσ.eventually_ge_atTop R)).exists
    exact (hb' k ▸ hk).not_ge (hmono k (by linarith))
  have hba' : b ≤ a' := by
    by_contra! h
    obtain ⟨R, hR⟩ := ((hga'.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds h)).exists
    obtain ⟨k, hk, hkσ⟩ := (((hlev' (-R)).2.eventually (gt_mem_nhds hR)).and
      (hσ.eventually_ge_atTop R)).exists
    exact (hb k ▸ hk).not_ge (hmono k (by linarith))
  exact ⟨a, ha, hga, (hspec ⟨ha, hba, hab'⟩ ⟨ha', hba', ha'b'⟩) ▸ hga'⟩

/-- **No energy is lost between consecutive levels at regular action values.** Let `ω` be a
nondegenerate weakly exact two-form on a closed manifold `M`, `H` a smooth Hamiltonian of period
one in time, and `J_t` almost complex structures of period one in `t`, tamed by `ω` and smooth in
the charts of `M`, with every frozen structure `J_t` a smooth almost complex structure, and let
`e : M → F` be an injective `C¹` map into a normed space.

Let `u_k` be `C²` Floer cylinders of period one in `t`, one loop of each having a cap, and
`σ_k`, `σ'_k` shifts with `σ'_k - σ_k → ∞` at which the loops of `u_k` have the actions `b` and
`b'`. Let the translates `u_k(· + σ_k, ·)` and `u_k(· + σ'_k, ·)` converge to `C²` Floer
cylinders `g` and `g'` of finite energy, in the form of the compactness theorem
(`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`, in this namespace), as for the
levels selected at regular action values
(`exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact`). If at most one action
of a one-periodic orbit with a cap lies in `[b, b']`, then no energy is lost along the neck: for
every `δ > 0` there is `R` such that the energy of `u_k` over `(σ_k + R, σ'_k - R) × [0, 1]` is
less than `δ` for all large `k`. -/
theorem forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {σ σ' : ℕ → ℝ}
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop) {b b' : ℝ}
    (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hb' : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ' k, t)) = b')
    (hspec : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b b').Subsingleton)
    {g g' : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1))
    (hg' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g') (hg'per : ∀ s t, g' (s, t + 1) = g' (s, t))
    (hconv' : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ' k, 0))) (e ∘ g') atTop)
    (hd' : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ' k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g')) atTop (g' ⁻¹' (extChartAt I α).source))
    (hg'fl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g' z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g' z).toLinearMap)
    (hg'int : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g')
      (univ ×ˢ Ico 0 1)) :
    ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + R) (σ' k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  obtain ⟨a, -, hga, hga'⟩ :=
    exists_tendsto_contractibleLoopAction_atTop_and_tendsto_atBot_of_isWeaklyExact hω hωe hH
      hHper hJ hJper hJt hJ₀ he he_inj hu hper hfl hcap hσ hb hb' hspec hg hgper hconv hd hgfl
      hgint hg' hg'per hconv' hd' hg'fl hg'int
  exact forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_tendsto_contractibleLoopAction
    hω hωe (hH.of_le (by norm_num)) hJt he.continuous he_inj hu hper hfl hcap hσ hg hgper hconv hd
    hg' hg'per hconv' hd' hga hga' le_rfl

/-- **Consecutive levels of a breaking sequence meet.** Under the hypotheses of
`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact`, suppose moreover that
the `u_k` are `C³`, that all one-periodic orbits of `H` are isolated at `t = 0`, as nondegenerate
orbits are, that `F` is finite-dimensional, and that `e` is an immersion for which
`c ‖d e v‖² ≤ ω(v, J_t v)`. Then the end of the lower level `g` is the start of the upper level
`g'`: for some loop `z` of `F`, the loops `e ∘ g(s, ·)` converge uniformly to `z` as `s → ∞`, and
the loops `e ∘ g'(s, ·)` converge uniformly to `z` as `s → -∞`. -/
theorem exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : M → F} (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {σ σ' : ℕ → ℝ}
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop) {b b' : ℝ}
    (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hb' : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ' k, t)) = b')
    (hspec : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b b').Subsingleton)
    {g g' : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1))
    (hg' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g') (hg'per : ∀ s t, g' (s, t + 1) = g' (s, t))
    (hconv' : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ' k, 0))) (e ∘ g') atTop)
    (hd' : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ' k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g')) atTop (g' ⁻¹' (extChartAt I α).source))
    (hg'fl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g' z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g' z).toLinearMap)
    (hg'int : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g')
      (univ ×ˢ Ico 0 1)) :
    ∃ z : ℝ → F, TendstoUniformlyOn (fun s t ↦ e (g (s, t))) z atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) z atBot (Icc 0 1) := by
  -- The neck-matching theorem of `Breaking.lean`, with no energy lost along the neck by
  -- `forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact`.
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  refine exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop
    hω (hH.of_le (by norm_num)) hHper (fun α ↦ (hreg α).1) (fun α ↦ (hreg α).2) he he_inj hde hc
    hJc hiso (fun k ↦ (hu k).contMDiffOn) (fun k s _ t ↦ hper k s t)
    (fun k z _ ↦ hfl k z) hσ
    (forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact hω hωe hH hHper hJ
      hJper hJt hJ₀ he he_inj (fun k ↦ (hu k).of_le (by norm_num)) hper hfl hcap hσ hb hb' hspec hg
      hgper hconv hd hgfl hgint hg' hg'per hconv' hd' hg'fl hg'int)
    (.of_forall fun s t _ ↦ ?_) (.of_forall fun s t _ ↦ ?_)
  · simpa using (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (mem_univ (s, t))
  · simpa using (tendstoLocallyUniformlyOn_univ.2 hconv').tendsto_at (mem_univ (s, t))


/-! ### The extreme levels at regular action values -/

/-- **The lowest level at a regular action value starts at the start action of the cylinders.**
Under the hypotheses of
`forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_isWeaklyExact`, the actions of the
loops `g(s, ·)` of the level tend to `a₀` as `s → -∞`: the start action of `g` is a critical value
in `[a₀, b]`, and `a₀` is the only one there. -/
theorem tendsto_contractibleLoopAction_atBot_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₀ : ℝ}
    (hu₀ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atBot (𝓝 a₀))
    {σ : ℕ → ℝ} {b : ℝ} (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hspec : contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc a₀ b ⊆ {a₀})
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1)) :
    Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atBot (𝓝 a₀) := by
  have hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hH.of_le (by norm_num)
  set A : (ℝ → M) → ℝ := contractibleLoopAction ω.val H
  have hlev := exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
    hH.continuous he.continuous he_inj hu hper hcap hg hgper hconv hd
  have hmono (k : ℕ) := hω.monotone_contractibleLoopAction hωe hH₁ hJt (hu k) (hper k) (hfl k)
    (hcap k)
  -- The start action `a ≤ b` of `g` is the action of a capped orbit.
  obtain ⟨a, ha, hga, hab⟩ := exists_tendsto_contractibleLoopAction_atBot_le_of_level hω hωe hH
    hHper hJ hJper hJt hJ₀ he he_inj hu hper hcap hb hg hgper hconv hd hgfl hgint
  -- It is at least `a₀`: the actions of the `u_k`, whose limits are those of `g`, are.
  have hge (k : ℕ) (s : ℝ) : a₀ ≤ A (fun t ↦ u k (s, t)) := (hmono k).le_of_tendsto (hu₀ k) s
  have ha₀a : a₀ ≤ a := ge_of_tendsto' hga fun s ↦ ge_of_tendsto' (hlev s).2 fun k ↦ hge k _
  exact mem_singleton_iff.1 (hspec ⟨ha, ha₀a, hab⟩) ▸ hga

/-- **No energy is lost below the lowest level at a regular action value.** Let `ω`, `H`, `J_t`,
`e`, `u_k`, the shifts `σ_k`, the action `b` of the loops of `u_k` at `σ_k` and the level `g` be as
in `forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact`. Suppose that the
actions of all `u_k` tend to `a₀` as `s → -∞`, and that no action of a one-periodic orbit with a cap
other than `a₀` lies in `[a₀, b]`. Then no energy is lost below the shifts: for every `δ > 0` there
is `R` such that the energy of `u_k` over `(-∞, σ_k - R) × [0, 1]` is less than `δ` for all large
`k`. -/
theorem forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₀ : ℝ}
    (hu₀ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atBot (𝓝 a₀))
    {σ : ℕ → ℝ} {b : ℝ} (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hspec : contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc a₀ b ⊆ {a₀})
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1)) :
    ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Iio (σ k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  exact
    forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_tendsto_contractibleLoopAction
      hω hωe (hH.of_le (by norm_num)) hJt he.continuous he_inj hu hper hfl hcap hu₀ hg hgper hconv
      hd (tendsto_contractibleLoopAction_atBot_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt hJ₀ he
        he_inj hu hper hfl hcap hu₀ hb hspec hg hgper hconv hd hgfl hgint) le_rfl

/-- **The highest level at a regular action value ends at the end action of the cylinders.** Under
the hypotheses of `forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_isWeaklyExact`,
the actions of the loops `g(s, ·)` of the level tend to `a₁` as `s → ∞`: the end action of `g` is a
critical value in `[b, a₁]`, and `a₁` is the only one there. -/
theorem tendsto_contractibleLoopAction_atTop_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₁ : ℝ}
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁))
    {σ : ℕ → ℝ} {b : ℝ} (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hspec : contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b a₁ ⊆ {a₁})
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1)) :
    Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 a₁) := by
  have hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hH.of_le (by norm_num)
  set A : (ℝ → M) → ℝ := contractibleLoopAction ω.val H
  have hlev := exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
    hH.continuous he.continuous he_inj hu hper hcap hg hgper hconv hd
  have hmono (k : ℕ) := hω.monotone_contractibleLoopAction hωe hH₁ hJt (hu k) (hper k) (hfl k)
    (hcap k)
  -- The end action `b ≤ a` of `g` is the action of a capped orbit.
  obtain ⟨a, ha, hga, hba⟩ := exists_tendsto_contractibleLoopAction_atTop_ge_of_level hω hωe hH
    hHper hJ hJper hJt hJ₀ he he_inj hu hper hcap hb hg hgper hconv hd hgfl hgint
  -- It is at most `a₁`: the actions of the `u_k`, whose limits are those of `g`, are.
  have hle (k : ℕ) (s : ℝ) : A (fun t ↦ u k (s, t)) ≤ a₁ := (hmono k).ge_of_tendsto (hu₁ k) s
  have haa₁ : a ≤ a₁ := le_of_tendsto' hga fun s ↦ le_of_tendsto' (hlev s).2 fun k ↦ hle k _
  exact mem_singleton_iff.1 (hspec ⟨ha, hba, haa₁⟩) ▸ hga

/-- **No energy is lost above the highest level at a regular action value.** Let `ω`, `H`, `J_t`,
`e`, `u_k`, the shifts `σ_k`, the action `b` of the loops of `u_k` at `σ_k` and the level `g` be as
in `forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact`. Suppose that the
actions of all `u_k` tend to `a₁` as `s → ∞`, and that no action of a one-periodic orbit with a cap
other than `a₁` lies in `[b, a₁]`. Then no energy is lost above the shifts: for every `δ > 0` there
is `R` such that the energy of `u_k` over `(σ_k + R, ∞) × [0, 1]` is less than `δ` for all large
`k`. -/
theorem forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₁ : ℝ}
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁))
    {σ : ℕ → ℝ} {b : ℝ} (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hspec : contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b a₁ ⊆ {a₁})
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1)) :
    ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi (σ k + R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  exact
    forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_tendsto_contractibleLoopAction
      hω hωe (hH.of_le (by norm_num)) hJt he.continuous he_inj hu hper hfl hcap hu₁ hg hgper hconv
      hd (tendsto_contractibleLoopAction_atTop_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt hJ₀ he
        he_inj hu hper hfl hcap hu₁ hb hspec hg hgper hconv hd hgfl hgint) le_rfl

/-- **The lowest level starts at the start loop of the cylinders.** Under the hypotheses of
`forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_isWeaklyExact`, suppose moreover
that the `u_k` are `C³`, that all one-periodic orbits of `H` are isolated at `t = 0`, as
nondegenerate orbits are, that `F` is finite-dimensional, and that `e` is an immersion for which
`c ‖d e v‖² ≤ ω(v, J_t v)`. If the loops `e ∘ u_k(s, ·)` all converge uniformly to `e ∘ x₀` as
`s → -∞`, then so do the loops `e ∘ g(s, ·)` of the level. -/
theorem tendstoUniformlyOn_atBot_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : M → F} (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₀ : ℝ}
    (hu₀ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atBot (𝓝 a₀))
    {x₀ : ℝ → M}
    (hx₀ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1))
    {σ : ℕ → ℝ} {b : ℝ} (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hspec : contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc a₀ b ⊆ {a₀})
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1) := by
  -- The extreme-level theorem of `Breaking.lean`, with no energy lost below the shifts by
  -- `forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_isWeaklyExact`.
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  refine tendstoUniformlyOn_atBot_of_floer_of_forall_tendstoUniformlyOn_atBot hω
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hreg α).1) (fun α ↦ (hreg α).2) he he_inj hde hc hJc
    hiso (fun k ↦ (hu k).contMDiffOn) (fun k s _ t ↦ hper k s t) (fun k z _ ↦ hfl k z)
    (forall_exists_eventually_lintegral_floerEnergyDensity_Iio_lt_of_isWeaklyExact hω hωe hH hHper
      hJ hJper hJt hJ₀ he he_inj (fun k ↦ (hu k).of_le (by norm_num)) hper hfl hcap hu₀ hb hspec
      hg hgper hconv hd hgfl hgint) hx₀ (.of_forall fun s t _ ↦ ?_)
  simpa using (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (mem_univ (s, t))

/-- **The highest level ends at the end loop of the cylinders.** Under the hypotheses of
`forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_isWeaklyExact`, suppose moreover
that the `u_k` are `C³`, that all one-periodic orbits of `H` are isolated at `t = 0`, as
nondegenerate orbits are, that `F` is finite-dimensional, and that `e` is an immersion for which
`c ‖d e v‖² ≤ ω(v, J_t v)`. If the loops `e ∘ u_k(s, ·)` all converge uniformly to `e ∘ x₁` as
`s → ∞`, then so do the loops `e ∘ g(s, ·)` of the level. -/
theorem tendstoUniformlyOn_atTop_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : M → F} (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₁ : ℝ}
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁))
    {x₁ : ℝ → M}
    (hx₁ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1))
    {σ : ℕ → ℝ} {b : ℝ} (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hspec : contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b a₁ ⊆ {a₁})
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1) := by
  -- The extreme-level theorem of `Breaking.lean`, with no energy lost above the shifts by
  -- `forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_isWeaklyExact`.
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hreg α).1) (fun α ↦ (hreg α).2) he he_inj hde hc hJc
    hiso (fun k ↦ (hu k).contMDiffOn) (fun k s _ t ↦ hper k s t) (fun k z _ ↦ hfl k z)
    (forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_isWeaklyExact hω hωe hH hHper
      hJ hJper hJt hJ₀ he he_inj (fun k ↦ (hu k).of_le (by norm_num)) hper hfl hcap hu₁ hb hspec
      hg hgper hconv hd hgfl hgint) hx₁ (.of_forall fun s t _ ↦ ?_)
  simpa using (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (mem_univ (s, t))

end TauCeti.SmoothTwoForm.IsNondegenerate
