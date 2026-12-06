/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Level
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Symplectic.Floer.Breaking.Manifold
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Stationary

/-!
# No energy is lost between consecutive levels of Floer cylinders in a weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold, and let `H` be a Hamiltonian of period one in time. The action
`A_H` of contractible loops (`TauCeti.contractibleLoopAction`) decreases along a Floer cylinder
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, and the energy over `[a, b] × [0, 1]` is the drop
`A_H(u(a, ·)) - A_H(u(b, ·))`
(`setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).

A breaking sequence of Floer cylinders `u_k` converges to a broken trajectory, a chain of levels
joined at periodic orbits. The levels are selected at regular action values `b`, values that are
not the action of a periodic orbit with a cap: the translates of `u_k` by shifts `σ_k` at which the
loop has action `b` converge to a nonstationary Floer cylinder
(`exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). Two consecutive levels meet at a periodic orbit when no
energy is lost along the neck between them
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`). This file supplies that
energy count, from the action, for two levels whose regular values enclose at most one critical
value. All results are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **The end actions of a Floer cylinder are critical values.** For a smooth Floer cylinder `g` of
  finite energy, the actions `A_H(g(s, ·))` converge as `s → ±∞` to actions of one-periodic orbits
  with caps (`exists_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact`,
  `exists_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact`). The action is antitone
  (`TauCeti.SmoothTwoForm.IsNondegenerate.antitone_contractibleLoopAction`), and the translates
  `g(· + s_k, ·)` converge along a subsequence
  (`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`). Their limit has zero
  energy, since the energy of `g` escapes beyond `s_k`
  (`TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_eq_zero_of_tendsto_mfderiv_comp_add`), so it
  is stationary (`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_zero_iff`)
  and lies over a periodic orbit, to whose action the actions of the loops `g(s_k, ·)` converge.
* **The energy of a neck is the gap of the actions of its levels.** If the translates of `u_k` at
  shifts `σ_k` and `σ'_k`, with `σ'_k - σ_k → ∞`, converge to levels `g` and `g'`, the energy of
  `u_k` over `(σ_k + R, σ'_k - R) × [0, 1]` is `A_H(u_k(σ_k + R, ·)) - A_H(u_k(σ'_k - R, ·))`. As
  `k → ∞` it tends to `A_H(g(R, ·)) - A_H(g'(-R, ·))`, and as `R → ∞` to the difference of the
  action of `g` at `s = ∞` and of `g'` at `s = -∞`. When this difference is not positive, no energy
  is lost along the neck
  (`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_tendsto_contractibleLoopAction`).
* **Consecutive levels meet.** Let the loops of `u_k` at `σ_k` and `σ'_k` have the actions `b` and
  `b'`, and suppose that at most one critical value lies in `[b', b]`. The end action of `g` and
  the start action of `g'` are critical values, and both lie in `[b', b]`: below `b'` the loops of
  `u_k` beyond `σ_k` would pass the level `b'` before `σ'_k`. So they agree and no energy is lost
  along the neck (`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact`), and
  the end of `g` is the start of `g'`
  (`exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_isWeaklyExact`).

The extreme levels, at which the cylinders reach their end orbits, and the assembly of the levels at
all regular values between the end actions into a broken trajectory are not treated here.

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

/-- The Floer equation in the form of complex linearity of the perturbed derivative, read as the
coordinate equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`. -/
private theorem floer_eq_zero {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal + J z.2 (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0 := by
  simpa using (ω.isComplexLinearMap_perturbedMFDeriv_iff _ _ u z _).1 h

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- A `C¹` Floer cylinder for `C^(n+1)` Hamiltonians and structures `C^n` in the charts is `C^n`,
by elliptic regularity. -/
private theorem contMDiff_of_floer (hω : ω.IsNondegenerate) {n : ℕ∞}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ n (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 g)
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n g := by
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical hH hJ α
  rw [← contMDiffOn_univ]
  exact ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ (fun α ↦ (hreg α).1)
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) (fun α ↦ (hreg α).2)
    hg.contMDiffOn fun y _ ↦ hgfl y

variable [T2Space M]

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
    (fun _ _ ↦ hJt _ _) fun z _ ↦ floer_eq_zero (hhfl z)).1 hzero
  have hfr (b : ℝ) : h (b, Int.fract t) = h (b, t) := by
    simpa [Int.self_sub_floor] using
      (show Periodic (fun τ ↦ h (b, τ)) 1 from hhper b).sub_int_mul_eq (x := t) ⌊t⌋
  rw [← hfr a, ← hfr 0]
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
  have hanti := hω.antitone_contractibleLoopAction hωe (hH.of_le (by norm_num)) hJt
    (hg.of_le (by simp)) hgper hgfl hcap
  have hφ' : Tendsto (fun n ↦ ((φ n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  -- The antitone action stays above the limit along the subsequence, so it converges to it.
  have hle (a : ℝ) : L ≤ contractibleLoopAction ω.val H fun t ↦ g (a, t) :=
    le_of_tendsto hA ((hφ'.eventually_ge_atTop a).mono fun _ hn ↦ hanti hn)
  have h := tendsto_atTop_ciInf hanti ⟨L, forall_mem_range.2 hle⟩
  exact ⟨L, hL, tendsto_nhds_unique (h.comp hφ') hA ▸ h⟩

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
  have hanti := hω.antitone_contractibleLoopAction hωe (hH.of_le (by norm_num)) hJt
    (hg.of_le (by simp)) hgper hgfl hcap
  have hφ' : Tendsto (fun n ↦ -((φ n : ℕ) : ℝ)) atTop atBot := hneg.comp hφ.tendsto_atTop
  -- The antitone action stays below the limit along the subsequence, so it converges to it.
  have hle (a : ℝ) : (contractibleLoopAction ω.val H fun t ↦ g (a, t)) ≤ L :=
    ge_of_tendsto hA ((hφ'.eventually_le_atBot a).mono fun _ hn ↦ hanti hn)
  have h := tendsto_atBot_ciSup hanti ⟨L, forall_mem_range.2 hle⟩
  exact ⟨L, hL, tendsto_nhds_unique (h.comp hφ') hA ▸ h⟩

/-! ### No energy is lost along a neck -/

section Neck

variable {F : Type*} [UniformSpace F] [T2Space F] {e : M → F}

/-- If the translates `u_k(· + σ_k, ·)` of Floer cylinders converge to `g` in the form given by the
compactness theorem, then at every height `r` the loop `g(r, ·)` has a cap and the actions of the
loops `u_k(σ_k + r, ·)` converge to its action. -/
private theorem exists_isCap_and_tendsto_contractibleLoopAction_add [CompactSpace M]
    (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t)) (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    {σ : ℕ → ℝ} {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) (r : ℝ) :
    (∃ w, IsCap I w fun t ↦ g (r, t)) ∧
      Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (σ k + r, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H fun t ↦ g (r, t))) := by
  -- Translate everything by `(r, 0)` and read the loops at `s = 0`.
  have htr : ContDiff ℝ ⊤ (· + ((r, 0) : ℝ × ℝ)) := contDiff_id.add contDiff_const
  have hd' (α : M) : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (r, 0) + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ fun z ↦ g (z + (r, 0)))) atTop
      ((fun z ↦ g (z + (r, 0))) ⁻¹' (extChartAt I α).source) := by
    convert (hd α).comp (t := (fun z ↦ g (z + (r, 0))) ⁻¹' (extChartAt I α).source)
      (· + ((r, 0) : ℝ × ℝ)) (fun _ hz ↦ hz) (continuous_id.add continuous_const).continuousOn
      using 1
    · exact funext fun k ↦ funext fun z ↦ fderiv_comp_add_right
        (f := extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))) ((r, 0) : ℝ × ℝ)
    · exact funext fun z ↦ fderiv_comp_add_right (f := extChartAt I α ∘ g) ((r, 0) : ℝ × ℝ)
  have hloop (k : ℕ) : (fun t ↦ u k ((0, t) + (r, 0) + (σ k, 0))) = fun t ↦ u k (σ k + r, t) :=
    funext fun t ↦ by simp [add_comm]
  have hgloop : (fun t ↦ g ((0, t) + (r, 0))) = fun t ↦ g (r, t) := funext fun t ↦ by simp
  have hcap' (k : ℕ) : ∃ w, IsCap I w fun t ↦ u k ((0, t) + (r, 0) + (σ k, 0)) :=
    hloop k ▸ exists_isCap_of_exists_isCap (hu k) (fun z ↦ hper k z.1 z.2) (hcap k) _
  obtain ⟨hgcap, hA⟩ := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    (ω := ω) hωe hH he he_inj (u := fun k z ↦ u k (z + (r, 0) + (σ k, 0)))
    (g := fun z ↦ g (z + (r, 0)))
    (fun k ↦ (hu k).comp ((htr.add contDiff_const).contMDiff.of_le le_top))
    (fun k s t ↦ by simpa using hper k (s + r + σ k) t) hcap' (hg.comp (htr.contMDiff.of_le le_top))
    (fun s t ↦ by simpa using hgper (s + r) t) (hconv.comp _ (continuous_id.add continuous_const))
    hd'
  rw [hgloop] at hgcap hA
  simp only [hloop] at hA
  exact ⟨hgcap, hA⟩

/-- **No energy is lost along a neck whose action gap closes.** Let `ω` be a nondegenerate weakly
exact two-form on a closed manifold `M`, `H` a `C¹` Hamiltonian and `J_t` almost complex structures
tamed by `ω`. Let `u_k` be `C²` Floer cylinders of period one in `t`, one loop of each having a
cap, and let `σ_k`, `σ'_k` be shifts with `σ'_k - σ_k → ∞`. Suppose that the translates
`u_k(· + σ_k, ·)` and `u_k(· + σ'_k, ·)` converge to `C²` maps `g` and `g'`, of period one in `t`,
in the form given by the compactness theorem
(`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`, in this namespace): locally
uniformly after an injective continuous map `e` into a Hausdorff uniform space, with their
derivatives converging locally uniformly in every extended chart. If the actions of the loops of
`g` tend to `a` as `s → ∞`, those of `g'` tend to `a'` as `s → -∞`, and `a ≤ a'`, then no energy
is lost along the neck: for every `δ > 0` there is `R` such that the energy of `u_k` over
`(σ_k + R, σ'_k - R) × [0, 1]` is less than `δ` for all large `k`.

Indeed that energy is the drop `A_H(u_k(σ_k + R, ·)) - A_H(u_k(σ'_k - R, ·))` of the action, which
tends to `A_H(g(R, ·)) - A_H(g'(-R, ·))` as `k → ∞`, and then to `a - a' ≤ 0` as `R → ∞`. -/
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
    (haa' : a ≤ a') :
    ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + R) (σ' k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  intro δ hδ
  -- A margin `R` at which the levels are within `δ / 2` of the limits of their actions.
  obtain ⟨R, hR, hR'⟩ := ((ha.eventually (gt_mem_nhds (show a < a + δ / 2 by linarith))).and
    ((ha'.comp tendsto_neg_atTop_atBot).eventually
      (lt_mem_nhds (show a' - δ / 2 < a' by linarith)))).exists
  refine ⟨R, ?_⟩
  have h₁ := (exists_isCap_and_tendsto_contractibleLoopAction_add hωe hH.continuous he he_inj hu
    hper hcap hg hgper hconv hd R).2
  have h₂ := (exists_isCap_and_tendsto_contractibleLoopAction_add hωe hH.continuous he he_inj hu
    hper hcap hg' hg'per hconv' hd' (-R)).2
  have hlt : (contractibleLoopAction ω.val H fun t ↦ g (R, t)) -
      (contractibleLoopAction ω.val H fun t ↦ g' (-R, t)) < δ := by
    simp only [comp_apply] at hR'
    linarith
  filter_upwards [(h₁.sub h₂).eventually (gt_mem_nhds hlt), hσ.eventually_ge_atTop (2 * R)]
    with k hk hkσ
  -- Over the window the energy is the drop of the action.
  have hwin : Ioo (σ k + R) (σ' k - R) ×ˢ Icc (0 : ℝ) 1 ⊆ Icc (σ k + R) (σ' k + -R) ×ˢ Icc 0 1 :=
    prod_mono (Ioo_subset_Icc_self.trans (by rw [← sub_eq_add_neg])) le_rfl
  calc _ ≤ ∫⁻ z in Icc (σ k + R) (σ' k + -R) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) :=
        lintegral_mono_set hwin
    _ = ENNReal.ofReal ((contractibleLoopAction ω.val H fun t ↦ u k (σ k + R, t)) -
          contractibleLoopAction ω.val H fun t ↦ u k (σ' k + -R, t)) :=
        hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH (hu k)
          (fun z ↦ hper k z.1 z.2) (by linarith)
          (exists_isCap_of_exists_isCap (hu k) (fun z ↦ hper k z.1 z.2) (hcap k) _).choose_spec
          (fun z ↦ J z.2 (u k z)) (fun _ _ ↦ hJt _ _) fun z _ ↦ floer_eq_zero (hfl k z)
    _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).2 hk

end Neck

/-! ### Consecutive levels at regular action values -/

/-- **No energy is lost between consecutive levels at regular action values.** Let `ω` be a
nondegenerate weakly exact two-form on a closed manifold `M`, `H` a smooth Hamiltonian of period
one in time, and `J_t` almost complex structures of period one in `t`, tamed by `ω` and smooth in
the charts of `M`, with every frozen structure `J_t` a smooth almost complex structure, and let
`e : M → F` be an injective `C¹` map into a normed space.

Let `u_k` be smooth Floer cylinders of period one in `t`, one loop of each having a cap, and
`σ_k`, `σ'_k` shifts with `σ'_k - σ_k → ∞` at which the loops of `u_k` have the actions `b` and
`b'`. Let the translates `u_k(· + σ_k, ·)` and `u_k(· + σ'_k, ·)` converge to `C²` Floer
cylinders `g` and `g'` of finite energy, in the form of the compactness theorem
(`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`, in this namespace), as for the
levels selected at regular action values
(`exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact`). If at most one action
of a one-periodic orbit with a cap lies in `[b', b]`, then no energy is lost along the neck: for
every `δ > 0` there is `R` such that the energy of `u_k` over `(σ_k + R, σ'_k - R) × [0, 1]` is
less than `δ` for all large `k`.

The actions of the loops of `g` converge, as `s → ∞`, to the action `a` of a capped orbit
(`exists_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact`), and `a ≤ b` since the action
decreases from `A_H(g(0, ·)) = b`. If `a` were below `b'`, the loops of `u_k` at `σ_k + R` would
have action below `b'` for a fixed `R` and all large `k`, which is impossible once
`σ'_k ≥ σ_k + R`. Likewise the action `a'` at the start of `g'` is the action of a capped orbit in
`[b', b]`, so `a = a'`, and
`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_tendsto_contractibleLoopAction`
applies. -/
theorem forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {σ σ' : ℕ → ℝ}
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop) {b b' : ℝ}
    (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hb' : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ' k, t)) = b')
    (hspec : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b' b).Subsingleton)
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
  have hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hH.of_le (by norm_num)
  have hu₂ (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k) := (hu k).of_le (by simp)
  set A : (ℝ → M) → ℝ := contractibleLoopAction ω.val H
  have hlev := exists_isCap_and_tendsto_contractibleLoopAction_add hωe hH.continuous
    he.continuous he_inj hu₂ hper hcap hg hgper hconv hd
  have hlev' := exists_isCap_and_tendsto_contractibleLoopAction_add hωe hH.continuous
    he.continuous he_inj hu₂ hper hcap hg' hg'per hconv' hd'
  have hanti (k : ℕ) := hω.antitone_contractibleLoopAction hωe hH₁ hJt (hu₂ k) (hper k) (hfl k)
    (hcap k)
  -- The levels are smooth and have the actions `b` and `b'` at `s = 0`.
  have hgs := contMDiff_of_floer hω (n := ⊤) hH hJ (hg.of_le one_le_two) hgfl
  have hg's := contMDiff_of_floer hω (n := ⊤) hH hJ (hg'.of_le one_le_two) hg'fl
  have hg0 : A (fun t ↦ g (0, t)) = b := tendsto_nhds_unique (hlev 0).2 (by simp [A, hb])
  have hg'0 : A (fun t ↦ g' (0, t)) = b' := tendsto_nhds_unique (hlev' 0).2 (by simp [A, hb'])
  -- The end action of `g` and the start action of `g'` are actions of capped orbits.
  have hH₃ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H) := hH.of_le (by norm_num)
  have hJ₂ (α : M) := (hJ α).of_le (m := 2) (by norm_num)
  obtain ⟨a, ha, hga⟩ := exists_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact hω hωe hH₃
    hHper hJ₂ hJper hJt hJ₀ he he_inj hgs hgper hgfl hgint ⟨0, (hlev 0).1⟩
  obtain ⟨a', ha', hga'⟩ := exists_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact hω hωe hH₃
    hHper hJ₂ hJper hJt hJ₀ he he_inj hg's hg'per hg'fl hg'int ⟨0, (hlev' 0).1⟩
  -- Both lie in `[b', b]`: across the neck the action of `u_k` decreases from `b` to `b'`.
  have hab : a ≤ b := hg0 ▸
    (hω.antitone_contractibleLoopAction hωe hH₁ hJt hg hgper hgfl ⟨0, (hlev 0).1⟩).le_of_tendsto
      hga 0
  have hb'a' : b' ≤ a' := hg'0 ▸ ge_of_tendsto hga' ((eventually_le_atBot 0).mono fun _ hs ↦
    hω.antitone_contractibleLoopAction hωe hH₁ hJt hg' hg'per hg'fl ⟨0, (hlev' 0).1⟩ hs)
  have hb'a : b' ≤ a := by
    by_contra! h
    obtain ⟨R, hR⟩ := (hga.eventually (gt_mem_nhds h)).exists
    obtain ⟨k, hk, hkσ⟩ := (((hlev R).2.eventually (gt_mem_nhds hR)).and
      (hσ.eventually_ge_atTop R)).exists
    exact (hb' k ▸ hk).not_ge (hanti k (by linarith))
  have ha'b : a' ≤ b := by
    by_contra! h
    obtain ⟨R, hR⟩ := ((hga'.comp tendsto_neg_atTop_atBot).eventually (lt_mem_nhds h)).exists
    obtain ⟨k, hk, hkσ⟩ := (((hlev' (-R)).2.eventually (lt_mem_nhds hR)).and
      (hσ.eventually_ge_atTop R)).exists
    exact (hb k ▸ hk).not_ge (hanti k (by linarith))
  exact forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_tendsto_contractibleLoopAction
    hω hωe hH₁ hJt he.continuous he_inj hu₂ hper hfl hcap hσ hg hgper hconv hd hg' hg'per hconv'
    hd' hga hga' (hspec ⟨ha, hb'a, hab⟩ ⟨ha', hb'a', ha'b⟩).le

/-- **Consecutive levels of a breaking sequence meet.** Under the hypotheses of
`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact`, suppose moreover that
all one-periodic orbits of `H` are isolated at `t = 0`, as nondegenerate orbits are, that `F` is
finite-dimensional, and that `e` is an immersion for which `c ‖d e v‖² ≤ ω(v, J_t v)`. Then the end
of the lower level `g` is the start of the upper level `g'`: for some loop `z` of `F`, the loops
`e ∘ g(s, ·)` converge uniformly to `z` as `s → ∞`, and the loops `e ∘ g'(s, ·)` converge uniformly
to `z` as `s → -∞`. This is
`exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop`, whose
hypothesis that no energy is lost along the neck is supplied by
`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact`. -/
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
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {σ σ' : ℕ → ℝ}
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop) {b b' : ℝ}
    (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hb' : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ' k, t)) = b')
    (hspec : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b' b).Subsingleton)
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
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  refine exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop
    hω (hH.of_le (by norm_num)) hHper (fun α ↦ (hreg α).1) (fun α ↦ (hreg α).2) he he_inj hde hc
    hJc hiso (fun k ↦ ((hu k).of_le (by simp)).contMDiffOn) (fun k s _ t ↦ hper k s t)
    (fun k z _ ↦ hfl k z) hσ
    (forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_isWeaklyExact hω hωe hH hHper hJ
      hJper hJt hJ₀ he he_inj hu hper hfl hcap hσ hb hb' hspec hg hgper hconv hd hgfl hgint hg'
      hg'per hconv' hd' hg'fl hg'int)
    (.of_forall fun s t _ ↦ ?_) (.of_forall fun s t _ ↦ ?_)
  · simpa using (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (mem_univ (s, t))
  · simpa using (tendstoLocallyUniformlyOn_univ.2 hconv').tendsto_at (mem_univ (s, t))

end TauCeti.SmoothTwoForm.IsNondegenerate
