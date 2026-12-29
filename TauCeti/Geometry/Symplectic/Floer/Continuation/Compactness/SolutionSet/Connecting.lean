/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Topology.UniformSpace.Ascoli
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Continuation cylinders between two orbits, their energy and their action

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `(J, K_s, K_t)` be Floer data
on the cylinder. For two loops `x₋` and `x₊` and a set `B`, this file introduces the set
`TauCeti.SymplecticForm.connectingCylinderSet` of the smooth finite-energy solutions of the Floer
equation, of period one in `t` and with values in `B`, whose loops converge uniformly to `x₋` as
`s → -∞` and to `x₊` as `s → ∞`. For data `(J_t, 0, H_t)` that do not depend on `s` these are the
connecting trajectories of `(H, J)`
(`TauCeti.SymplecticForm.mem_connectingCylinderSet_comp_snd_iff`). Every such cylinder has bounded
image (`TauCeti.SymplecticForm.isBounded_range_of_mem_connectingCylinderSet`). A loop `x` that is an
orbit of every `H_{(s, ·)}` gives the stationary cylinder `(s, t) ↦ x(t)` from `x` to `x` for the
data `(J, 0, H_{(s, t)})` (`TauCeti.SymplecticForm.comp_snd_mem_connectingCylinderSet`).

Let now `K_s = 0` and `K_t = H_{(s, t)}`, a homotopy that is `H₋` for `s ≤ -R` and `H₊` for `s ≥ R`,
let `B` be compact with `J` tamed by `ω` on `B`, and let `x₋` and `x₊` be orbits of `H₋` and `H₊`.
Let `b` be an integrable function on `ℝ × [0, 1]` with `-∂_s H_{(s, t)}(x) ≤ b(s, t)` for `x ∈ B`.
The energy identity of continuation cylinders gives two estimates.

* **Action shift.** If there is a cylinder from `x₋` to `x₊`, then `A(x₋) ≤ A(x₊) + ∫ b`
  (`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet`). The
  least such `b` is `max_{x ∈ B} (-∂_s H_{(s, t)}(x))`, and `b = 0` is allowed when `H` increases
  with `s`.
* **Energy bound.** Every cylinder from `x₋` to `x₊` has energy at most `A(x₊) - A(x₋) + ∫ b`
  (`TauCeti.SymplecticForm.connectingCylinderSet_subset_floerCylinderSet`). Such a `b` always
  exists, so there is one bound for the energy of all of them
  (`TauCeti.SymplecticForm.exists_connectingCylinderSet_subset_floerCylinderSet`), and the
  compactness theorems for cylinders of bounded energy apply.

The action `A` (`TauCeti.SymplecticForm.hamiltonianAction`) increases along Floer trajectories.

The last results are about translates of such cylinders, as they occur when cylinders break.

* **Translates.** The translate by `a` solves the Floer equation of `H₋` for `s ≤ a - R` and that of
  `H₊` for `s ≥ a + R`
  (`TauCeti.SymplecticForm.`
  `isComplexLinearMap_perturbedFDeriv_comp_sub_of_mem_connectingCylinderSet`),
  and the actions of its loops tend to `A(x₋)` and `A(x₊)`
  (`TauCeti.SymplecticForm.tendsto_hamiltonianAction_comp_sub_of_mem_connectingCylinderSet`).
* **Pointwise convergence is `C¹` convergence.** The cylinders from `x₋` to `x₊` have one bound for
  their derivatives
  (`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_mem_connectingCylinderSet`), so
  translates of them that converge pointwise converge locally uniformly
  (`TauCeti.SymplecticForm.tendstoLocallyUniformly_comp_sub_of_mem_connectingCylinderSet`). The
  derivatives converge too, for the cylinders themselves
  (`TauCeti.SymplecticForm.tendstoLocallyUniformly_fderiv_of_mem_connectingCylinderSet`) and for
  their translates by amounts tending to `∞`
  (`TauCeti.SymplecticForm.tendstoLocallyUniformly_fderiv_comp_sub_of_mem_connectingCylinderSet`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the action estimate for
  continuation maps.
-/

public section

open Bornology Filter Function MeasureTheory Set
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The set of the **Floer cylinders from `x₋` to `x₊`** with values in `B`: the smooth maps
`u : ℝ × ℝ → V` of period one in `t` that solve the Floer equation of `K = K_s ds + K_t dt` and
`J`, have finite energy, and whose loops `u(s, ·)` converge uniformly to `x₋` as `s → -∞` and to
`x₊` as `s → ∞`. -/
def connectingCylinderSet (ω : SymplecticForm V) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (B : Set V) (xm xp : ℝ → V) : Set (ℝ × ℝ → V) :=
  {u | (∃ E, u ∈ ω.floerCylinderSet J Ks Kt B E) ∧
    TendstoUniformly (fun s t ↦ u (s, t)) xm atBot ∧
    TendstoUniformly (fun s t ↦ u (s, t)) xp atTop}

variable {ω : SymplecticForm V} {B : Set V} {xm xp : ℝ → V} {u : ℝ × ℝ → V}

/-- Membership in the set of Floer cylinders from `x₋` to `x₊`. -/
theorem mem_connectingCylinderSet {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} :
    u ∈ ω.connectingCylinderSet J Ks Kt B xm xp ↔
      (∃ E, u ∈ ω.floerCylinderSet J Ks Kt B E) ∧
        TendstoUniformly (fun s t ↦ u (s, t)) xm atBot ∧
        TendstoUniformly (fun s t ↦ u (s, t)) xp atTop :=
  .rfl

/-- **Floer cylinders between periodic loops are bounded.** A Floer cylinder whose loops converge
uniformly to loops `x₋` and `x₊` at its ends has bounded image. -/
theorem isBounded_range_of_mem_connectingCylinderSet {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} (hu : u ∈ ω.connectingCylinderSet J Ks Kt B xm xp) :
    IsBounded (range u) := by
  obtain ⟨⟨E, hu⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn
    (contDiff_of_mem_floerCylinderSet (n := 0) hu).continuous (periodic_of_mem_floerCylinderSet hu)
    hm.tendstoUniformlyOn hp.tendstoUniformlyOn
  exact isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_range.2 hC⟩

/-- For data `(J_t, 0, H_t)` that do not depend on `s`, the Floer cylinders from `x₋` to `x₊` are
the connecting trajectories of `(H, J)`. -/
theorem mem_connectingCylinderSet_comp_snd_iff {J : ℝ → V → AlmostComplexStructure V}
    {H : ℝ → V → ℝ} :
    u ∈ ω.connectingCylinderSet (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) B xm xp ↔
      ω.IsConnectingTrajectory H J B xm xp u := by
  constructor
  · rintro ⟨⟨E, hu⟩, hm, hp⟩
    obtain ⟨hs, hper, hB, hF, hE⟩ := mem_floerCylinderSet.1 hu
    exact ⟨hs, hper, hB, hF, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE, hm, hp⟩
  · intro h
    exact ⟨⟨_, mem_floerCylinderSet.2 ⟨h.contDiff, fun s t ↦ h.periodic s t, h.mem,
      h.isComplexLinearMap, (ENNReal.ofReal_toReal h.lintegral_floerEnergyDensity_ne_top).ge⟩⟩,
      h.tendstoUniformly_atBot, h.tendstoUniformly_atTop⟩

/-- **The stationary cylinder over a common orbit.** If `x` is a one-periodic orbit in `B` of every
Hamiltonian `H_{(s, ·)}` of a smooth family, the map `(s, t) ↦ x(t)` is a Floer cylinder from `x`
to `x` for the data `(J, 0, H_{(s, t)})`, whatever `J` is. -/
theorem comp_snd_mem_connectingCylinderSet {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {H : ℝ × ℝ → V → ℝ} {x : ℝ → V}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hper : Periodic x 1)
    (hx : ∀ s t, HasDerivAt x (ω.hamiltonianVectorField (H (s, t)) (x t)) t) (hxB : ∀ t, x t ∈ B) :
    (fun z ↦ x z.2) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x x := by
  -- At `z = (s, t)` the data are those of the `s`-independent Hamiltonian `H_{(s, ·)}`.
  have hzero (z : ℝ × ℝ) : ω.perturbedFDeriv (fun _ _ ↦ 0) H (fun w ↦ x w.2) z = 0 := by
    refine (ω.perturbedFDeriv_congr (Kt' := fun w ↦ H (z.1, w.2)) _ rfl rfl).trans
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [perturbedFDeriv_comp_snd_apply (H := fun t ↦ H (z.1, t)) (hx z.1 z.2).differentiableAt,
      (hx z.1 z.2).deriv, sub_self, smul_zero, zero_apply]
  have hxs : ContDiff ℝ (⊤ : ℕ∞) x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤)
    (H := fun t ↦ H (0, t))
    (hH.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)) (hx 0)
  refine mem_connectingCylinderSet.2 ⟨⟨0, mem_floerCylinderSet.2 ⟨hxs.comp contDiff_snd,
    fun _ t ↦ hper t, fun z ↦ hxB z.2, fun z ↦ ?_, ?_⟩⟩, ?_, ?_⟩
  · rw [hzero, isComplexLinearMap_stdComplexLine_iff]
    simp
  · simp [floerEnergyDensity_def, hzero]
  all_goals exact TendstoUniformly.const_left

end Defs

section Homotopy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ u : ℝ × ℝ → V}

/-- Along a continuation cylinder with values in `B`, the derivative `∂_s H` is integrable over
`ℝ × [0, 1]`, and `-∫ ∂_s H(u) ≤ ∫ b` if `-∂_s H ≤ b` on `B`. -/
private theorem integrableOn_fderiv_and_neg_integral_le_of_mem_floerCylinderSet
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) {b : ℝ × ℝ → ℝ}
    (hb : IntegrableOn b ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hHb : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      -fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal ≤ b z) {E : ℝ}
    (hu : u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E) :
    IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal)
        ((univ : Set ℝ) ×ˢ Icc 0 1) ∧
      -∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal ≤
        ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z := by
  have hint := integrableOn_univ_prod_fderiv (a := -R) (b := R)
    (contMDiff_prod_modelWithCornersSelf_iff.2 (hH.of_le (by simp)).contMDiff)
    (contDiff_of_mem_floerCylinderSet (n := 1) hu).contMDiff
    (fun s hs t ↦ hcyl.hamiltonianT_eq_of_le_neg (s, t) hs)
    (fun s hs t ↦ hcyl.hamiltonianT_eq_of_le (s, t) hs)
  refine ⟨hint, ?_⟩
  rw [← integral_neg]
  exact setIntegral_mono_on hint.neg hb (MeasurableSet.univ.prod measurableSet_Icc)
    fun z hz ↦ hHb z hz _ (mem_of_mem_floerCylinderSet hu z)

/-- **The Floer equations of a translated continuation cylinder.** The translate by `a` of a
continuation cylinder solves the Floer equation of the negative end for `s ≤ a - R` and that of the
positive end for `s ≥ a + R`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_sub_of_mem_connectingCylinderSet
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀) {xm xp : ℝ → V}
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) (a : ℝ) :
    (∀ z : ℝ × ℝ, z.1 ≤ a - R → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jm z.2 (u (z - (a, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (fun z ↦ u (z - (a, 0))) z :
        ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∀ z : ℝ × ℝ, a + R ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jp z.2 (u (z - (a, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (fun z ↦ u (z - (a, 0))) z :
        ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨⟨E, hu⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  have hF := isComplexLinearMap_of_mem_floerCylinderSet hu
  have hadd (z : ℝ × ℝ) : z - (a, 0) = z + (-a, 0) := by simp [sub_eq_add_neg]
  simp only [hadd]
  exact ⟨fun z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_add_right _ z
      ((hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le_neg _
        (by simp only [Prod.fst_add]; linarith)).2 (hF _)),
    fun z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_add_right _ z
      ((hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le _
        (by simp only [Prod.fst_add]; linarith)).2 (hF _))⟩

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) {xm xp : ℝ → V}
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hcyl hH hJ hHper hB hJt hxm hxp

/-- The two ends of a cylinder: the actions of its loops for the homotopy tend to the actions of the
orbits `x₋` and `x₊`. -/
private theorem tendsto_hamiltonianAction_of_mem_connectingCylinderSet
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atBot
        (𝓝 (ω.hamiltonianAction Hm xm)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atTop
        (𝓝 (ω.hamiltonianAction Hp xp)) := by
  obtain ⟨⟨E, hu⟩, hm, hp⟩ := hu
  constructor
  · refine (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
      (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_neg hJ hH).2 hu hxm hm).congr'
        ((eventually_le_atBot (-R)).mono fun s hs ↦ ?_)
    exact congrArg (ω.hamiltonianAction · _)
      (funext fun t ↦ (hcyl.hamiltonianT_eq_of_le_neg (s, t) hs).symm)
  · refine (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
      (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_pos hJ hH).2 hu hxp hp).congr'
        ((eventually_ge_atTop R).mono fun s hs ↦ ?_)
    exact congrArg (ω.hamiltonianAction · _)
      (funext fun t ↦ (hcyl.hamiltonianT_eq_of_le (s, t) hs).symm)

/-- **The action shift of a continuation cylinder.** Let `H_{(s, t)}` be a smooth homotopy of period
one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, and let `J` be smooth, cylindrical
near the ends and tamed by `ω` on the compact set `B`. Let `b` be integrable on `ℝ × [0, 1]` with
`-∂_s H_{(s, t)}(x) ≤ b(s, t)` for `x ∈ B`. If there is a Floer cylinder in `B` from the orbit `x₋`
of `H₋` to the orbit `x₊` of `H₊`, then `A(x₋) ≤ A(x₊) + ∫ b`. -/
theorem hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet {b : ℝ × ℝ → ℝ}
    (hb : IntegrableOn b ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hHb : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      -fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal ≤ b z)
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    ω.hamiltonianAction Hm xm ≤
      ω.hamiltonianAction Hp xp + ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z := by
  obtain ⟨hAm, hAp⟩ := tendsto_hamiltonianAction_of_mem_connectingCylinderSet hcyl hH hJ hHper hB
    hJt hxm hxp hu
  obtain ⟨⟨E, hu⟩, -, -⟩ := hu
  have hf := (integrableOn_fderiv_and_neg_integral_le_of_mem_floerCylinderSet hcyl hH hb hHb hu).2
  set f := fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal
  -- On `[-s, s] × [0, 1]` with `s > R`, which carries the whole integral of `∂_s H`, this is the
  -- action estimate over a rectangle.
  refine (le_of_tendsto_of_tendsto (hAm.comp tendsto_neg_atTop_atBot)
    (hAp.sub_const (∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, f z)) ?_).trans (by linarith)
  filter_upwards [eventually_gt_atTop R, eventually_ge_atTop 0] with s hs hs₀
  have hrect : ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, f z = ∫ z in Icc (-s) s ×ˢ Icc 0 1, f z :=
    setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod
      (fun σ hσ t ↦ hcyl.hamiltonianT_eq_of_le_neg (σ, t) (hσ.trans (neg_le_neg hs.le)))
      (fun σ hσ t ↦ hcyl.hamiltonianT_eq_of_le (σ, t) (hs.le.trans hσ)) u
  rw [hrect]
  exact ω.hamiltonianAction_le_hamiltonianAction_sub_integral (J := fun z ↦ J z (u z))
    (fun z _ ↦ hJt z _ (mem_of_mem_floerCylinderSet hu z)) (hH.of_le (by simp)) isOpen_univ
    (contDiff_of_mem_floerCylinderSet (n := 2) hu).contDiffOn (by linarith) (subset_univ _)
    (fun s _ ↦ by simpa using periodic_of_mem_floerCylinderSet hu s 0)
    fun z _ ↦ by simpa using floer_eq_zero_of_mem_floerCylinderSet hu z

/-- **The energy bound of continuation cylinders.** Under the hypotheses of
`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet` on the
homotopy `H_{(s, t)}`, on `J` and on `b`, every Floer cylinder in `B` from the orbit `x₋` of `H₋` to
the orbit `x₊` of `H₊` has energy at most `A(x₊) - A(x₋) + ∫ b`. -/
theorem connectingCylinderSet_subset_floerCylinderSet {b : ℝ × ℝ → ℝ}
    (hb : IntegrableOn b ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hHb : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      -fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal ≤ b z) :
    ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp ⊆
      ω.floerCylinderSet J (fun _ _ ↦ 0) H B
        (ω.hamiltonianAction Hp xp - ω.hamiltonianAction Hm xm +
          ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z) := by
  intro u hu
  obtain ⟨hAm, hAp⟩ := tendsto_hamiltonianAction_of_mem_connectingCylinderSet hcyl hH hJ hHper hB
    hJt hxm hxp hu
  obtain ⟨⟨E, hu⟩, -, -⟩ := hu
  obtain ⟨hint, hle⟩ :=
    integrableOn_fderiv_and_neg_integral_le_of_mem_floerCylinderSet hcyl hH hb hHb hu
  obtain ⟨hs, hper, hBu, hF, -⟩ := mem_floerCylinderSet.1 hu
  refine mem_floerCylinderSet.2 ⟨hs, hper, hBu, hF, ?_⟩
  rw [ω.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral
    (J := fun z ↦ J z (u z)) (fun z _ ↦ hJt z _ (hBu z)) (hH.of_le (by simp)) isOpen_univ
    (contDiff_of_mem_floerCylinderSet (n := 2) hu).contDiffOn (subset_univ _)
    (fun s ↦ by simpa using hper s 0)
    (fun z _ ↦ by simpa using floer_eq_zero_of_mem_floerCylinderSet hu z) hint hAm hAp]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The continuation cylinders between two orbits have bounded energy.** Let `H_{(s, t)}` be a
smooth homotopy of period one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, and let
`J` be smooth, cylindrical near the ends and tamed by `ω` on the compact set `B`. Then there is one
bound for the energy of all Floer cylinders in `B` from the orbit `x₋` of `H₋` to the orbit `x₊` of
`H₊`. -/
theorem exists_connectingCylinderSet_subset_floerCylinderSet :
    ∃ E, ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp ⊆
      ω.floerCylinderSet J (fun _ _ ↦ 0) H B E := by
  -- `∂_s H` vanishes outside `[-R, R]` and is bounded on the compact set `[-R, R] × [0, 1] × B`.
  have hcont : Continuous fun p : (ℝ × ℝ) × V ↦
      fderiv ℝ (fun w ↦ H w p.2) p.1 stdComplexLineReal :=
    (Continuous.fderiv_one (f := fun (p : (ℝ × ℝ) × V) (w : ℝ × ℝ) ↦ H w p.2)
      ((hH.of_le (by simp)).comp (contDiff_snd.prodMk contDiff_fst.snd))
      continuous_fst).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod hB).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨_, connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB hJt hxm hxp
    (b := (Icc (-R) R ×ˢ Icc (0 : ℝ) 1).indicator fun _ ↦ C) ?_ fun z hz x hx ↦ ?_⟩
  · exact ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))).integrableOn
  · by_cases h : z ∈ Icc (-R) R ×ˢ Icc (0 : ℝ) 1
    · rw [indicator_of_mem h]
      exact (neg_le_abs _).trans (hC (z, x) ⟨h, hx⟩)
    · rw [indicator_of_notMem h, fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc
        (fun s hs t ↦ hcyl.hamiltonianT_eq_of_le_neg (s, t) hs)
        (fun s hs t ↦ hcyl.hamiltonianT_eq_of_le (s, t) hs) x fun h' ↦ h ⟨h', hz.2⟩, neg_zero]

/-- **The actions at the ends of a translated continuation cylinder.** The actions of the loops of
the translate by `a` of a continuation cylinder from `x₋` to `x₊`, for the Hamiltonians `H₋` and
`H₊` of the ends, tend to those of `x₋` and `x₊`. -/
theorem tendsto_hamiltonianAction_comp_sub_of_mem_connectingCylinderSet
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) (a : ℝ) :
    Tendsto (fun s ↦ ω.hamiltonianAction Hm fun t ↦ u ((s, t) - (a, 0))) atBot
        (𝓝 (ω.hamiltonianAction Hm xm)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction Hp fun t ↦ u ((s, t) - (a, 0))) atTop
        (𝓝 (ω.hamiltonianAction Hp xp)) := by
  obtain ⟨⟨E, hu⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hu
  constructor
  · simpa [comp_def, sub_eq_add_neg] using (tendsto_hamiltonianAction_of_mem_floerCylinderSet
      hcyl contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_neg hJ hH).2 hu
      hxm hm).comp (tendsto_atBot_add_const_right atBot (-a) tendsto_id)
  · simpa [comp_def, sub_eq_add_neg] using (tendsto_hamiltonianAction_of_mem_floerCylinderSet
      hcyl contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_pos hJ hH).2 hu
      hxp hp).comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)

/-- **The continuation cylinders between two orbits have bounded derivatives**, with one bound for
all cylinders in the compact set `B` from the orbit `x₋` of `H₋` to the orbit `x₊` of `H₊`. -/
theorem exists_forall_norm_fderiv_le_of_mem_connectingCylinderSet :
    ∃ M, ∀ u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp, ∀ z, ‖fderiv ℝ u z‖ ≤ M := by
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB hJt hxm
    hxp
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl contDiff_const
    (hH.of_le (by simp)) (hJ.of_le (by simp)) (fun _ _ ↦ rfl) hHper hB hJt E
  exact ⟨M, fun u hu ↦ hM u (hE hu)⟩

/-- **Translates of continuation cylinders that converge pointwise converge locally uniformly.** Let
`w k` be continuation cylinders in the compact set `B` from the orbit `x₋` of `H₋` to the orbit `x₊`
of `H₊`. If their translates by some `a k` converge pointwise, they do so locally uniformly. -/
theorem tendstoLocallyUniformly_comp_sub_of_mem_connectingCylinderSet
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {a : ι → ℝ × ℝ} {f : ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    (hlim : ∀ z, Tendsto (fun k ↦ w k (z - a k)) l (𝓝 (f z))) :
    TendstoLocallyUniformly (fun k z ↦ w k (z - a k)) f l := by
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_connectingCylinderSet hcyl hH hJ hHper hB
    hJt hxm hxp
  have hd (k : ι) : Differentiable ℝ fun z ↦ w k (z - a k) := by
    obtain ⟨⟨E, hE⟩, -, -⟩ := mem_connectingCylinderSet.1 (hw k)
    exact ((contDiff_of_mem_floerCylinderSet (n := 1) hE).differentiable one_ne_zero).comp
      (by fun_prop)
  have hequi := equicontinuousOn_of_forall_isCompact_norm_fderiv_le isOpen_univ
    (fun k ↦ (hd k).differentiableOn)
    fun _ _ _ ↦ ⟨M, fun k z _ ↦ by simpa only [fderiv_comp_sub] using hM _ (hw k) (z - a k)⟩
  exact tendstoLocallyUniformly_iff_forall_isCompact.2 fun C hC ↦
    (hequi.mono (subset_univ C)).tendstoUniformlyOn_of_tendsto hC fun z _ ↦ hlim z

/-- **Continuation cylinders that converge pointwise converge in `C¹`.** Let `w k` be continuation
cylinders in the compact set `B` from the orbit `x₋` of `H₋` to the orbit `x₊` of `H₊`. If `w k`
tends to `v` pointwise, then the derivatives converge to that of `v`, locally uniformly. -/
theorem tendstoLocallyUniformly_fderiv_of_mem_connectingCylinderSet
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {v : ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    (hwv : ∀ z, Tendsto (fun k ↦ w k z) l (𝓝 (v z))) :
    TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l := by
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_connectingCylinderSet hcyl hH hJ hHper hB
    hJt hxm hxp
  choose E hE using fun k ↦ (mem_connectingCylinderSet.1 (hw k)).1
  exact tendstoLocallyUniformly_fderiv_of_eventually_floer contDiff_const (hH.of_le (by simp))
    (hJ.of_le (by simp)) (fun k ↦ contDiff_of_mem_floerCylinderSet (hE k))
    (fun _ _ ↦ ⟨M, fun k z _ ↦ hM _ (hw k) z⟩) (fun _ ↦ ⟨univ, univ_mem, .of_forall fun k z _ ↦
      isComplexLinearMap_of_mem_floerCylinderSet (hE k) z⟩) hwv

/-- **Translates of continuation cylinders that converge pointwise converge in `C¹`.** Let `w k` be
continuation cylinders in the compact set `B` from the orbit `x₋` of `H₋` to the orbit `x₊` of
`H₊`, and let `a k → ∞`. If the translates `w k (· - (a k, 0))` tend to `u` pointwise, then their
derivatives converge to that of `u`, locally uniformly. -/
theorem tendstoLocallyUniformly_fderiv_comp_sub_of_mem_connectingCylinderSet
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {a : ι → ℝ}
    (hw : ∀ k, w k ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    (ha : Tendsto a l atTop) (hwu : ∀ z, Tendsto (fun k ↦ w k (z - (a k, 0))) l (𝓝 (u z))) :
    TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (a k, 0))) (fderiv ℝ u) l := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_connectingCylinderSet hcyl hH hJ hHper hB
    hJt hxm hxp
  choose E hE using fun k ↦ (mem_connectingCylinderSet.1 (hw k)).1
  have hd (k : ι) (z : ℝ × ℝ) : fderiv ℝ (fun z ↦ w k (z - (a k, 0))) z =
      fderiv ℝ (w k) (z - (a k, 0)) := fderiv_comp_sub _
  simp only [← hd]
  refine tendstoLocallyUniformly_fderiv_of_eventually_floer (J := fun z ↦ Jm z.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ Hm z.2) (ω := ω) contDiff_const
    ((hHm.of_le (by simp)).comp (by fun_prop : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2)))
    ((hJm.of_le (by simp)).comp (by fun_prop : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2)))
    (fun k ↦ (contDiff_of_mem_floerCylinderSet (hE k)).comp (by fun_prop))
    (fun _ _ ↦ ⟨M, fun k z _ ↦ (hd k z).symm ▸ hM _ (hw k) _⟩) (fun z₀ ↦ ?_) hwu
  -- On compact sets the translated cylinders eventually solve the equation of the negative end.
  exact ⟨{z | z.1 < z₀.1 + 1}, (isOpen_lt continuous_fst continuous_const).mem_nhds (by simp),
    (ha.eventually_ge_atTop (z₀.1 + 1 + R)).mono fun k hk z hz ↦
      (isComplexLinearMap_perturbedFDeriv_comp_sub_of_mem_connectingCylinderSet hcyl (hw k)
        (a k)).1 z (by linarith [mem_ofPred_eq ▸ hz])⟩

end Homotopy

end TauCeti.SymplecticForm
