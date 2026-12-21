/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Defs
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck.Tree
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Clamp
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Floer cylinders breaking off along the neck of plumbed four-punctured spheres, and their orbits

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, with the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the two pairs of pants:
this is the broken-product end of the one-parameter family of four-punctured spheres behind the
associativity of the pair-of-pants product. Between the two pieces lies the neck: in the positive
end chart `φ'_q` of the end `q` of `S` (`TauCeti.Floer.positiveEndChart`), the band
`2 ≤ s ≤ L - 2`, on which the plumbed perturbation is the cylindrical datum `H_q(t) dt` of
`H_q = Hb q` (`TauCeti.Floer.plumbedPerturbation_of_re_endCoord_le`).

This file shows that solutions on `Σ_L` break off a Floer cylinder of `H_q` along the neck. Let `ω`
be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed symplectic
manifold, and let `uₖ` be smooth solutions on `Σ_{Lₖ}` of the Floer equation of the plumbed
perturbation, for structures equal to `J_t` along the necks, with Floer energy at most `E₀`. Read
the neck at heights `ρₖ → ∞` with `Lₖ - ρₖ → ∞`: `vₖ(z) = uₖ(φ'_q(z + (ρₖ, 0)))`. Then a
subsequence converges, locally uniformly after applying `e`, off the translates `Z + (0, n)` of a
finite set `Z` with `#Z * δ ≤ E₀`, to a `C¹` Floer cylinder of `H_q(t) dt` and `J_t` of energy at
most `E₀`, which runs from a `1`-periodic orbit `x₋` of `H_q` at `s → -∞` to one `x₊` at `s → ∞`
when these orbits are nondegenerate. This is, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_plumbedPerturbation_neck`.

**The proof.** The theorem for Floer solutions on long necks
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical`) asks for
maps which are smooth on the whole cylinder, but `vₖ` is not: going down the end, `φ'_q` reaches
the other punctures of `S`, and going up, it reaches the extra puncture `ψ_{Lₖ}(1)` deep in the end
`q`. So `uₖ` is first composed with two radial clamps about the center `c_q` of the end, the first
pulling the part `s_q ≤ 1` of the plane onto the circle `s_q = 1`, the second pushing the disc
`s_q ≥ Lₖ - 1`, which contains `ψ_{Lₖ}(1)`, onto the circle `s_q = Lₖ - 1`
(`TauCeti.radialClamp`), which together form the neck clamp `TauCeti.Floer.plumbedNeckClamp`. The
clamped map is smooth off `c_q`, which `φ'_q` never reaches, and it is `uₖ` near every point of the
open neck `2 < s_q < Lₖ - 2` (`TauCeti.Floer.plumbedNeckClamp_eventuallyEq`). There it solves the
Floer equation of the receiving pair of pants, so the readings of the ends of Floer pairs of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback`) apply to it, and its energy over the
neck is that of `uₖ`.

**Matching the levels.** The levels of the broken limit along the neck are joined at orbits to each
other and to the limits on the two pieces, which are pairs of pants with an orbit at each end
(`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`). For
`C³` solutions, read the neck at heights `aₖ` and `bₖ` with `2 ≤ aₖ`, `bₖ ≤ Lₖ - 2` and
`bₖ - aₖ → ∞`, and let `g` and `g'` be the levels there, the limits of `uₖ(φ'_q(s + aₖ, t))` and
`uₖ(φ'_q(s + bₖ, t))`. If no energy is lost between the two heights, then `g` ends at a loop `x`
exactly when `g'` starts at `x`
(`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck`). The limit `v`
on the receiving pair of pants is the level at the height `2`, and the limit `v'` on the inserted
pair of pants, read through the plumbing maps, is the level at the heights `Lₖ - 2`, because
`φ_q(y + (L, 0)) = ψ_L(φ_∞(y))` (`TauCeti.Floer.endChart_add_eq_realChart_plumbingMap`). So:

* `v` ends along its end `q` where the first level along the neck starts
  (`tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck`);
* the last level along the neck ends where `v'` starts along its output end, in the coordinates
  `φ_∞(s, t)` with `s → -∞`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_endChart_inf_plumbedPerturbation_neck`);
* if no energy is lost along the whole neck, the orbit of `v` at `q` is the orbit of `v'` at `∞`:
`tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_endChart_inf_plumbedPerturbation_neck`.

All four are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, and are instances of the
matching conditions for Floer cylinders
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`), applied to the clamped
readings, which agree with the readings `uₖ ∘ φ'_q` on the open neck. Convergence is uniform in
`t ∈ [0, 1]` after applying `e`, and the convergence of the solutions to the levels is only assumed
pointwise at heights far enough out, as for the limits of Gromov–Floer compactness off their
bubbling points.

**The chain of levels.** As `Lₖ → ∞`, the whole neck breaks into a chain of Floer cylinders of
`H_q(t) dt` (`exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`). Along a
subsequence there are heights in the neck, drifting apart and away from both of its ends, at which
the energy concentrates, while no energy concentrates on the neck away from them. The readings at
the heights converge, off finitely many bubbling points, to levels joined at `1`-periodic orbits,
and the chain runs from the orbit along `q` of the limit on the receiving pair of pants to the
orbit along `∞` of the limit on the inserted pair of pants, read through the plumbing maps; without
levels these two orbits agree. This is the chain of levels on long necks
(`exists_pos_forall_exists_strictMono_levels_of_floer_Ioo`), applied to the clamped readings on
the bands `3 < s < Lₖ - 3`.

**Bubble trees on the levels.** When moreover every structure `J_t` is a smooth almost complex
structure, the same chain comes with a mass and a bubble tree at every bubbling point of every
level, for the structure `J_t` frozen there, along one subsequence
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_plumbedPerturbation_neck`). On the
bands `3 < s < Lₖ - 3` the readings `uₖ ∘ φ'_q` themselves are Floer bands of `H_q(t) dt`, since
they agree there with the clamped readings, so the chain of levels with bubble trees on long necks
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioo`) applies to them
directly, and its masses and trees are those of the readings. The accounting of the energy between
the levels is not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Ha Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-! ### The neck of one solution -/

omit [TopologicalSpace M] [CompactSpace M] in
/-- On the open neck `2 < s_q < L - 2`, the plumbed perturbation is that of the receiving pair of
pants. -/
private theorem plumbedPerturbation_eq_of_endRadius_lt (hq : q ≠ inf) (hab : Hb q = Ha inf)
    {L : ℝ} {w : ℂ} (hw : q.endRadius (L - 2) < ‖w - q.endCenter‖) (x : M) :
    plumbedPerturbation Ha Hb q L w x = pairOfPantsPerturbation Hb w x := by
  refine plumbedPerturbation_of_re_endCoord_le hq hab ?_ x
  rw [re_endCoord_le_iff hq (sub_ne_zero.1 (norm_pos_iff.1 ((q.endRadius_pos _).trans hw))),
    ← endRadius_of_ne_inf hq]
  exact hw.le

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The clamped neck solves the Floer equation of the end.** Let `u` be a `Cⁿ` solution on
`Σ_L`, `n ≠ 0`, of the Floer equation of the plumbed perturbation, for structures `J` equal to
`J_t` on the neck `2 ≤ s ≤ L - 2` of the end `q`. Then on the open neck `2 < s + ρ < L - 2` the
clamped reading `z ↦ u(C(φ'_q(z + (ρ, 0))))`, `C` the neck clamp, solves the Floer equation of
`H_q(t) dt` and `J_t`. -/
private theorem isComplexLinearMap_perturbedMFDeriv_comp_neckClamp (hq : q ≠ inf)
    (hab : Hb q = Ha inf) (hHper : Periodic (Hb q) 1)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (Hb q t))
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {L ρ : ℝ} (hL : 2 < L)
    {n : ℕ∞} (hn : n ≠ 0)
    {u : ℝ × ℝ → M} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hJ : ∀ s t, 2 ≤ s → s ≤ L - 2 → J (positiveEndChart q (s, t)) = Jn t) {z : ℝ × ℝ}
    (h₁ : 2 < z.1 + ρ) (h₂ : z.1 + ρ < L - 2) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jn z.2 ((u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
        (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))) z).toLinearMap := by
  have hzρ : z + (ρ, 0) = (z.1 + ρ, z.2) := Prod.ext rfl (add_zero z.2)
  set p := positiveEndChart q (z + (ρ, 0))
  -- The point `p` lies in the open neck.
  have hp : p ∈ plumbedOpenNeck q L := (positiveEndChart_mem_plumbedOpenNeck_iff hq).2 ⟨h₁, h₂⟩
  obtain ⟨hp₁, hp₂⟩ := mem_plumbedOpenNeck.1 hp
  have hpc : equivRealProdCLM.symm p ≠ q.endCenter :=
    sub_ne_zero.1 (norm_pos_iff.1 ((q.endRadius_pos _).trans hp₁))
  -- At `p`, `u` solves the Floer equation of the receiving pair of pants for `J_t`.
  have hpP : p ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap L 1} :=
    mem_plumbedSphere_of_le_norm_sub_endCenter (.inr (ne_zero_and_ne_one_of_norm_sub_endCenter_lt
      hq hpc (hp₂.trans ((endRadius_lt_half hq two_pos).trans (by norm_num)))))
      ((endRadius_of_ne_inf hq (L - 1)).symm.trans_le
        (((q.endRadius_lt_endRadius_iff).2 (by linarith)).trans hp₁).le)
  have hJp : J p = Jn z.2 := by
    have hp : p = positiveEndChart q (z.1 + ρ, z.2) := congrArg _ hzρ
    rw [hp]
    exact hJ _ _ (by linarith) (by linarith)
  have h := hfl p hpP
  rw [hJp, ω.perturbedMFDeriv_congr_perturbation u
    (Ks' := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
    (funext fun x ↦ congrArg (· 1) (plumbedPerturbation_eq_of_endRadius_lt hq hab hp₁ x))
    (funext fun x ↦ congrArg (· Complex.I) (plumbedPerturbation_eq_of_endRadius_lt hq hab hp₁ x))]
    at h
  -- Near `p` the clamped map is `u`, so it solves the same equation there, and the end reading
  -- turns it into the cylindrical equation of `H_q(t) dt`.
  have h' := ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
    ((plumbedNeckClamp_eventuallyEq hp).fun_comp u) h
  have := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (fun v x hv ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hv x) hHper hHd ρ
    (by linarith)
    ((contMDiffAt_comp_plumbedNeckClamp hq hL hu hpc).mdifferentiableAt (by exact_mod_cast hn)) h'
  rwa [positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)] at this

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M] in
/-- Near every point of the open neck `2 < s + ρ < L - 2`, the clamped reading
`z ↦ u(C(φ'_q(z + (ρ, 0))))` is the reading `z ↦ u(φ'_q(z + (ρ, 0)))`. -/
private theorem comp_neckClamp_positiveEndChart_add_eventuallyEq (hq : q ≠ inf) {L ρ : ℝ}
    (u : ℝ × ℝ → M) {z : ℝ × ℝ} (h₁ : 2 < z.1 + ρ) (h₂ : z.1 + ρ < L - 2) :
    (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))) =ᶠ[𝓝 z]
      fun z ↦ u (positiveEndChart q (z + (ρ, 0))) :=
  ((plumbedNeckClamp_eventuallyEq ((positiveEndChart_mem_plumbedOpenNeck_iff hq).2
    ⟨h₁, h₂⟩)).fun_comp u).comp_tendsto
      (((contDiff_positiveEndChart q 0).continuous.comp
        (continuous_id.add continuous_const)).tendsto z)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The clamped reading of the neck.** Let `u` be a `Cⁿ` solution on `Σ_L`, `n ≠ 0`, `L > 2`, of
the Floer equation of the plumbed perturbation, for structures `J` equal to `J_t` on the neck
`2 ≤ s ≤ L - 2` of the end `q`. Then the clamped reading `w(z) = u(C(φ'_q(z + (ρ, 0))))`, `C` the
neck clamp, is `Cⁿ` on the whole cylinder and of period one in `t`, and near every point of the open
neck `2 < s + ρ < L - 2` it is the reading `z ↦ u(φ'_q(z + (ρ, 0)))` and solves the Floer equation
of `H_q(t) dt` and `J_t`. -/
private theorem contMDiff_and_floer_comp_neckClamp (hq : q ≠ inf) (hab : Hb q = Ha inf)
    (hHper : Periodic (Hb q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (Hb q t))
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {L ρ : ℝ} (hL : 2 < L)
    {n : ℕ∞} (hn : n ≠ 0) {u : ℝ × ℝ → M}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hJ : ∀ s t, 2 ≤ s → s ≤ L - 2 → J (positiveEndChart q (s, t)) = Jn t) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n
        (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))) ∧
      (∀ s t, (u ∘ plumbedNeckClamp q L) (positiveEndChart q ((s, t + 1) + (ρ, 0))) =
        (u ∘ plumbedNeckClamp q L) (positiveEndChart q ((s, t) + (ρ, 0)))) ∧
      ∀ z : ℝ × ℝ, 2 < z.1 + ρ → z.1 + ρ < L - 2 →
        ((fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))) =ᶠ[𝓝 z]
          fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) ∧
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (Jn z.2 ((u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0))))
            z).toLinearMap := by
  have hφ : ContDiff ℝ n fun z : ℝ × ℝ ↦ positiveEndChart q (z + (ρ, 0)) :=
    (contDiff_positiveEndChart q n).comp (contDiff_id.add contDiff_const)
  -- The clamped reading is smooth on the whole cylinder, since `φ'_q` never reaches `c_q`.
  refine ⟨fun z ↦ ContMDiffAt.comp (f := fun z ↦ positiveEndChart q (z + (ρ, 0))) z
      (contMDiffAt_comp_plumbedNeckClamp hq hL hu (by
        rw [positiveEndChart_apply]
        exact equivRealProdCLM_symm_endChart_ne_endCenter q _))
      (hφ.contMDiff z), fun s t ↦ ?_, fun z h₁ h₂ ↦ ⟨?_,
      isComplexLinearMap_perturbedMFDeriv_comp_neckClamp hq hab hHper hHd hL hn hu hfl hJ h₁ h₂⟩⟩
  · rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, comp_apply, comp_apply,
      positiveEndChart_add_one]
  · exact comp_neckClamp_positiveEndChart_add_eventuallyEq hq u h₁ h₂

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The energy of the clamped neck.** Let `u` be a smooth map of `Σ_L` with Floer energy at most
`E₀` for the plumbed perturbation. Then the energy of the clamped reading
`z ↦ u(C(φ'_q(z + (ρ, 0))))` for `H_q(t) dt` over the open neck `(2 - ρ, L - 2 - ρ) × (0, 1)` is
at most `E₀`. -/
private theorem setLIntegral_floerEnergyDensity_comp_neckClamp_le (hq : q ≠ inf)
    (hab : Hb q = Ha inf) (hHper : Periodic (Hb q) 1)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (Hb q t)) {L ρ E₀ : ℝ} (hL : 2 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E₀) :
    ∫⁻ z in Ioo (2 - ρ) (L - 2 - ρ) ×ˢ Ioo 0 1, ENNReal.ofReal (ω.floerEnergyDensity
      (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
      (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))) z) ≤
        ENNReal.ofReal E₀ := by
  -- The energy of the reading is that of the clamped map over the image of the neck.
  have heq := setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq (ω := ω) q
    (fun v x hv ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hv x) hHper hHd
    (u := u ∘ plumbedNeckClamp q L) (fun y hy ↦ ((contMDiffAt_comp_plumbedNeckClamp hq hL hu
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hy) q)).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt) ρ (s := Ioo (2 - ρ) (L - 2 - ρ) ×ˢ Ioo 0 1)
    (measurableSet_Ioo.prod measurableSet_Ioo) (t₀ := 0)
    (fun z hz ↦ ⟨mem_Ioi.2 (max_lt (by simp only [Prod.fst_add]; linarith [hz.1.1])
      (by simp only [Prod.fst_add]; linarith [hz.1.1])), by simpa using hz.2⟩)
  rw [positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)] at heq
  -- The image lies in the open neck, where the clamped map is `u` and the two perturbations
  -- agree.
  refine heq.trans_le ((lintegral_mono_set ?_).trans ((le_of_eq
    (setLIntegral_congr_fun (isOpen_plumbedOpenNeck q L).measurableSet fun y hy ↦ ?_)).trans
      ((setLIntegral_le_lintegral _ _).trans hE)))
  · rintro _ ⟨z, hz, rfl⟩
    exact (positiveEndChart_mem_plumbedOpenNeck_iff hq).2
      ⟨by simp only [Prod.fst_add]; linarith [hz.1.1],
        by simp only [Prod.fst_add]; linarith [hz.1.2]⟩
  · have hy₁ := (mem_plumbedOpenNeck.1 hy).1
    rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      ((plumbedNeckClamp_eventuallyEq hy).fun_comp u), comp_id,
      ω.floerEnergyDensity_congr_perturbation u
        (Ks := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (Kt := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
        (Ks' := fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        (funext fun x ↦ congrArg (· 1) (plumbedPerturbation_eq_of_endRadius_lt hq hab hy₁ x).symm)
        (funext fun x ↦
          congrArg (· Complex.I) (plumbedPerturbation_eq_of_endRadius_lt hq hab hy₁ x).symm)]

omit [I.Boundaryless] [CompactSpace M] in
/-- **The clamped neck of a solution on the plumbed sphere is a Floer band.** Let `u` be a smooth
solution on `Σ_L`, `L > 2`, of the Floer equation of the plumbed perturbation, for structures `J`
equal to `J_t` on the neck `2 ≤ s ≤ L - 2` of the end `q`, tamed by `ω` there, with Floer energy at
most `E₀ ≥ 0`. Read the clamped map `u ∘ C`, `C` the neck clamp, through `φ'_q` at the height `ρ`:
`w(z) = u(C(φ'_q(z + (ρ, 0))))`. Then `w` is smooth on the whole cylinder and of period one in `t`,
it agrees with `z ↦ u(φ'_q(z + (ρ, 0)))` on the open neck `2 < s + ρ < L - 2`, and on the band
`3 - ρ ≤ s ≤ L - 3 - ρ` it solves the Floer equation of `H_q(t) dt` and `J_t`, with integrable
energy density over `[3 - ρ, L - 3 - ρ] × [0, 1)` and energy at most `E₀` there. -/
private theorem floer_and_integrableOn_and_setIntegral_le_comp_neckClamp
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHper : Periodic (Hb q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (Hb q)))
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jn t x)) {L ρ E₀ : ℝ} (hL : 2 < L)
    {u : ℝ × ℝ → M} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hJ : ∀ s t, 2 ≤ s → s ≤ L - 2 → J (positiveEndChart q (s, t)) = Jn t) (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E₀) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
        (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))) ∧
      (∀ s t, (u ∘ plumbedNeckClamp q L) (positiveEndChart q ((s, t + 1) + (ρ, 0))) =
        (u ∘ plumbedNeckClamp q L) (positiveEndChart q ((s, t) + (ρ, 0)))) ∧
      (∀ z : ℝ × ℝ, 2 < z.1 + ρ → z.1 + ρ < L - 2 →
        (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0))) =
          u (positiveEndChart q (z + (ρ, 0)))) ∧
      (∀ z : ℝ × ℝ, z.1 ∈ Icc (3 - ρ) (L - 3 - ρ) →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (Jn z.2 ((u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
        (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))))
        (Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico 0 1) ∧
      ∫ z in Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ Hb q w.2)
        (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))) z ≤
          E₀ := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (Hb q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  obtain ⟨hws, hwper, hw⟩ := contMDiff_and_floer_comp_neckClamp (ω := ω) (ρ := ρ) hq hab hHper
    hHd hL ENat.top_ne_zero hu hfl hJ
  have hwfl (z : ℝ × ℝ) (h₁ : 2 < z.1 + ρ) (h₂ : z.1 + ρ < L - 2) := (hw z h₁ h₂).2
  set w : ℝ × ℝ → M := fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (ρ, 0)))
  -- Over the open neck `Ω` the energy bound is one for the Bochner integral, since the Hamiltonian
  -- vector fields of `0` and of `H_q(t)` are continuous.
  set Ω : Set (ℝ × ℝ) := Ioo (2 - ρ) (L - 2 - ρ) ×ˢ Ioo 0 1
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry K)) :
      ContinuousOn (fun p : (ℝ × ℝ) × M ↦
        (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) (Ω ×ˢ univ) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hK).continuous.continuousOn
  have hf0 (z : ℝ × ℝ) (hz : z ∈ Ω) :
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) w z :=
    floerEnergyDensity_nonneg hω (hJt _ _) (hwfl z (by linarith [hz.1.1]) (by linarith [hz.1.2]))
  obtain ⟨hint, hle⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ subset_rfl
    (hws.contMDiffOn.of_le (by simp)) (hX contMDiff_const)
    (hX (hHs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))) hf0 hE0
    (setLIntegral_floerEnergyDensity_comp_neckClamp_le hq hab hHper hHd hL hu hE)
  -- The band `[3 - ρ, L - 3 - ρ] × [0, 1)` lies in `Ω` up to a null set.
  have hsub : Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume] Ω := by
    have h : Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume]
        Ioo (2 - ρ) (L - 2 - ρ) ×ˢ Ico (0 : ℝ) 1 :=
      Eventually.of_forall fun y (hy : y ∈ Icc (3 - ρ) (L - 3 - ρ) ×ˢ Ico (0 : ℝ) 1) ↦
        ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2⟩
    exact h.trans (Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ico.symm).subset
  have hnn := (ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all volume hf0)
  exact ⟨hws, hwper, fun z h₁ h₂ ↦ (hw z h₁ h₂).1.eq_of_nhds, fun z hz ↦ hwfl z (by linarith [hz.1])
    (by linarith [hz.2]), hint.mono_set_ae hsub, (setIntegral_mono_set hint hnn hsub).trans hle⟩

omit [TopologicalSpace M] [CompactSpace M] [NormedSpace ℝ F] in
/-- Along heights `σₙ` in the neck, with `σₙ → ∞` and `Lₙ - σₙ → ∞`, the translates of the clamped
readings `uₙ ∘ C ∘ φ'_q` and of the readings `uₙ ∘ φ'_q` have the same locally uniform limits: near
every point they eventually agree. -/
private theorem tendstoLocallyUniformlyOn_positiveEndChart_of_comp_neckClamp (hq : q ≠ inf)
    {L σ : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} {G : Set (ℝ × ℝ)}
    (hσ : Tendsto σ atTop atTop) (hLσ : Tendsto (fun n ↦ L n - σ n) atTop atTop)
    (h : TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦
      (u n ∘ plumbedNeckClamp q (L n)) (positiveEndChart q (z + (σ n, 0)))) (e ∘ v) atTop G) :
    TendstoLocallyUniformlyOn (fun n z ↦ e (u n (positiveEndChart q (z + (σ n, 0))))) (e ∘ v)
      atTop G := by
  -- Near every point the translated clamped readings and readings eventually have the same germ.
  have hev (x : ℝ × ℝ) := eventually_eventuallyEq_comp_add_of_forall_mem_Ioo
    (u := fun n ↦ u n ∘ positiveEndChart q)
    (u' := fun n ↦ u n ∘ plumbedNeckClamp q (L n) ∘ positiveEndChart q) (a := 2)
    (b := fun n ↦ L n - 2)
    (fun n z hz ↦ by simpa only [Prod.mk_zero_zero, add_zero, comp_apply] using
      (comp_neckClamp_positiveEndChart_add_eventuallyEq hq (u n) (ρ := 0) (z := z)
        (by rw [add_zero]; exact hz.1) (by rw [add_zero]; exact hz.2)).eq_of_nhds)
    hσ (tendsto_atTop_add_const_right _ (-2) hLσ |>.congr fun n ↦ by ring) x
  exact h.congr_eventually fun x _ ↦ ((hev x).mono fun p hp ↦
    congrArg e hp.eq_of_nhds).filter_mono (prod_mono le_rfl nhdsWithin_le_nhds)

/-! ### Breaking along the neck -/

/-- **Floer solutions on plumbed four-punctured spheres break off a Floer cylinder along the
neck.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold. Plumb the output end of a pair of pants with Hamiltonians `Ha` into the input
end `q ≠ ∞` of a pair of pants with Hamiltonians `Hb`, with `Hb q = Ha ∞`, along necks of lengths
`Lₖ > 2`. Let `H_q = Hb q` be `C⁴` and of period one in time, with all its `1`-periodic orbits
nondegenerate, and let `J_t(x)` be almost complex structures on the tangent spaces of `M`, of period
one in `t` and `C³` in the charts of `M`. Let `e : M → F` be a `C¹` injective map with injective
differential into a finite-dimensional normed space, such as a Whitney embedding, with the
structures `J_t` uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`. There
is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps of the plumbed spheres
`Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}`, read in real coordinates, which solve there the Floer equation of
the plumbed perturbation for structures `Jₖ` equal to `J_t` on the necks, at the points `φ'_q(s, t)`
of the positive end chart of `q` with `2 ≤ s ≤ Lₖ - 2`, and whose Floer energy is at most `E₀ ≥ 0`.
Let `ρₖ → ∞` be heights with `Lₖ - ρₖ → ∞`. Then there are a subsequence `φ`, a finite set `Z` in
the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀` and a map `v` of period one in `t` such that, writing `G`
for the complement of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `G` and solves there the Floer equation of `H_q(t) dt` and `J_t`;
* along `φ` the readings `z ↦ uₖ(φ'_q(z + (ρₖ, 0)))` of the necks converge to `v` on `G`, locally
  uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with energy at most `E₀`;
* there are `1`-periodic orbits `x₋` and `x₊` of `H_q` such that the loops `t ↦ v(s, t)` converge
  to `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_plumbedPerturbation_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q))) (hHper : Periodic (Hb q) 1)
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJn : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jn)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic Jn 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jn t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃L ρ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) → Tendsto ρ atTop atTop → Tendsto (fun k ↦ L k - ρ k) atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 → J k (positiveEndChart q (s, t)) = Jn t) → 0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (ρ (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jn y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hb q z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hb q z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hb q z.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, hneck⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical hω hH
      hHper hJn hJper he he_inj hde hc hJc hnd
  refine ⟨δ, hδ, fun L ρ u J E₀ hL hρ hLρ hu hfl hJ hE0 hE ↦ ?_⟩
  -- Each clamped neck is a Floer band of `H_q(t) dt` and `J_t` with energy at most `E₀`.
  have hk (k : ℕ) := floer_and_integrableOn_and_setIntegral_le_comp_neckClamp hω hq hab hHper
    (hH.of_le (by norm_num)) (fun t x ↦ hω.tames_of_mul_norm_sq_le (hde x) hc (hJc t x))
    (ρ := ρ k) (hL k) (hu k) (hfl k) (hJ k) hE0 (hE k)
  have hσ : Tendsto (fun k ↦ 3 - ρ k) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ 3 (tendsto_neg_atTop_atBot.comp hρ)
  have hτ : Tendsto (fun k ↦ L k - 3 - ρ k) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-3) hLρ).congr fun k ↦ by ring
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, hxm, hxp⟩ :=
    hneck hσ hτ (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.2.1)
      (fun k ↦ (hk k).2.2.2.2.1) (fun k ↦ (hk k).2.2.2.2.2)
  refine ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, ?_, hvfl, hvint, hvE, hxm, hxp⟩
  -- Near every point, the clamped necks eventually agree with the necks.
  exact tendstoLocallyUniformlyOn_positiveEndChart_of_comp_neckClamp hq
    (hρ.comp hφ.tendsto_atTop) (hLρ.comp hφ.tendsto_atTop) hconv

/-! ### Matching the levels along the neck

The levels of the broken limit along the neck are joined at orbits to each other and to the limits
on the two pieces. A level along the neck is read at heights `aₖ` of the positive end chart `φ'_q`,
as the limit of `uₖ(φ'_q(s + aₖ, t))`. Between two heights `2 ≤ aₖ` and `bₖ ≤ Lₖ - 2` the clamped
readings solve the Floer equation of `H_q(t) dt` and agree with the readings, so the matching
conditions for Floer cylinders of
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking` apply to them. The limit on the
receiving pair of pants is the level at the constant height `2`, and the limit on the inserted pair
of pants, read through the plumbing maps, is the level at the heights `Lₖ - 2`, since
`φ_q(y + (L, 0)) = ψ_L(φ_∞(y))` (`TauCeti.Floer.endChart_add_eq_realChart_plumbingMap`). -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M] in
/-- On the open neck `2 < s < L - 2`, the clamped reading `u ∘ C ∘ φ'_q` is the reading
`u ∘ φ'_q`. -/
private theorem comp_neckClamp_positiveEndChart_eq (hq : q ≠ inf) {L : ℝ} (u : ℝ × ℝ → M)
    {z : ℝ × ℝ} (h₁ : 2 < z.1) (h₂ : z.1 < L - 2) :
    (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (0, 0))) = u (positiveEndChart q z) := by
  simpa only [Prod.mk_zero_zero, add_zero] using (comp_neckClamp_positiveEndChart_add_eventuallyEq
    hq u (ρ := 0) (by rwa [add_zero]) (by rwa [add_zero])).eq_of_nhds

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- On the open neck `2 < s < L - 2`, the clamped reading `u ∘ C ∘ φ'_q` and the reading
`u ∘ φ'_q` have the same energy density. -/
private theorem floerEnergyDensity_comp_neckClamp_eq (hq : q ≠ inf) {L : ℝ} (u : ℝ × ℝ → M)
    (Ks Kt : ℝ × ℝ → M → ℝ) {z : ℝ × ℝ} (h₁ : 2 < z.1) (h₂ : z.1 < L - 2) :
    ω.floerEnergyDensity Ks Kt
        (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (0, 0)))) z =
      ω.floerEnergyDensity Ks Kt (u ∘ positiveEndChart q) z := by
  refine ω.floerEnergyDensity_congr_of_eventuallyEq Ks Kt ?_
  simpa only [Prod.mk_zero_zero, add_zero, comp_def] using
    comp_neckClamp_positiveEndChart_add_eventuallyEq hq u (ρ := 0) (by rwa [add_zero])
      (by rwa [add_zero])

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- Over windows `(s, r) × [0, 1]` inside the open neck `2 < s < L - 2`, the clamped reading
`u ∘ C ∘ φ'_q` and the reading `u ∘ φ'_q` have the same energy. -/
private theorem setLIntegral_floerEnergyDensity_comp_neckClamp_eq (hq : q ≠ inf) {L : ℝ}
    (u : ℝ × ℝ → M) (Ks Kt : ℝ × ℝ → M → ℝ) {s r : ℝ} (hs : 2 ≤ s) (hr : r ≤ L - 2) :
    ∫⁻ z in Ioo s r ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt
        (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (0, 0)))) z) =
      ∫⁻ z in Ioo s r ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u ∘ positiveEndChart q) z) :=
  setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Icc) fun _ hz ↦
    congrArg ENNReal.ofReal (floerEnergyDensity_comp_neckClamp_eq hq u Ks Kt
      (hs.trans_lt hz.1.1) (hz.1.2.trans_le hr))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **No energy is lost along the clamped necks.** Let `2 ≤ aₖ` and `bₖ ≤ Lₖ - 2`. If no energy is
lost between the heights `aₖ` and `bₖ` for the readings `uₖ ∘ φ'_q`, there is `ρ` with the energy
over `(aₖ + ρ, bₖ - ρ) × [0, 1]` eventually less than `ε`, then the same holds for the clamped
readings `uₖ ∘ C ∘ φ'_q`, `C` the neck clamp: both readings agree near every point of the open neck
`2 < s < Lₖ - 2`. -/
private theorem exists_eventually_setLIntegral_comp_neckClamp_lt (hq : q ≠ inf)
    {L a b : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} (ha : ∀ k, 2 ≤ a k) (hb : ∀ k, b k ≤ L k - 2)
    (Ks Kt : ℝ × ℝ → M → ℝ) {ε : ENNReal}
    (hE : ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + ρ) (b k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u k ∘ positiveEndChart q) z) < ε) :
    ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + ρ) (b k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity Ks Kt
        (fun z ↦ (u k ∘ plumbedNeckClamp q (L k)) (positiveEndChart q (z + (0, 0)))) z) < ε := by
  obtain ⟨ρ, hρ⟩ := hE
  exact ⟨max ρ 0, hρ.mono fun k hk ↦ (setLIntegral_floerEnergyDensity_comp_neckClamp_eq hq (u k)
    Ks Kt (by linarith [le_max_right ρ 0, ha k]) (by linarith [le_max_right ρ 0, hb k])).trans_lt
    ((lintegral_mono_set (prod_mono (Ioo_subset_Ioo (by linarith [le_max_left ρ 0])
      (by linarith [le_max_left ρ 0])) subset_rfl)).trans_lt hk)⟩

/-- Read through the plumbing map `ψ_L`, the end chart `φ_∞` at the height `s - c` is the positive
end chart `φ'_q` at the height `s + (L - c)`, since `φ_q(y + (L, 0)) = ψ_L(φ_∞(y))`. -/
private theorem positiveEndChart_add_sub_eq_realChart_plumbingMap (hq : q ≠ inf) (L c s t : ℝ) :
    positiveEndChart q (s + (L - c), t) =
      realChart (q.plumbingMap L) (endChart inf (s + -c, t)) := by
  rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq),
    ← endChart_add_eq_realChart_plumbingMap]
  exact congrArg (endChart q)
    (Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add, add_zero]))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M] [NormedSpace ℝ F] in
/-- **The end of the inserted pair of pants is a level of the neck.** Read through the plumbing
maps `ψ_{Lₖ}`, the limits `v'` of solutions on the inserted pair of pants along its output end are
limits of the readings `uₖ ∘ φ'_q` of the neck at the heights `Lₖ - 2`, since
`φ_q(y + (L, 0)) = ψ_L(φ_∞(y))`. -/
private theorem eventually_forall_tendsto_positiveEndChart_add_sub_two (hq : q ≠ inf)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {v' : ℝ × ℝ → M}
    (hv' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k)) (endChart inf (s, t))))) atTop
        (𝓝 (e (v' (endChart inf (s, t)))))) :
    ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + (L k - 2), t)))) atTop
        (𝓝 (e (v' (endChart inf (s + -2, t))))) := by
  refine ((tendsto_atBot_add_const_right atBot (-2) tendsto_id).eventually hv').mono
    fun s hs t ht ↦ ?_
  simpa only [positiveEndChart_add_sub_eq_realChart_plumbingMap hq, id] using hs t ht

/-- **Consecutive levels along the neck of plumbed four-punctured spheres meet at orbits.** Let `ω`
be a nondegenerate two-form on a compact boundaryless manifold `M`. Plumb the output end of a pair
of pants with Hamiltonians `Ha` into the input end `q ≠ ∞` of a pair of pants with Hamiltonians
`Hb`, with `Hb q = Ha ∞`, along necks of lengths `Lₖ > 2`. Let `H_q = Hb q` be `C³` and of period
one in time, with all its `1`-periodic orbits nondegenerate, and let `J_t(x)` be almost complex
structures on the tangent spaces of `M`, `C²` in the charts of `M`. Let `e : M → F` be a `C¹`
injective map with injective differential into a finite-dimensional normed space, with the
structures `J_t` uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`. Let
`uₖ` be `C³` maps of the plumbed spheres `Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}` which solve there the
Floer equation of the plumbed perturbation for structures `Jₖ` equal to `J_t` on the necks, at the
points `φ'_q(s, t)` with `2 ≤ s ≤ Lₖ - 2`.

Let `2 ≤ aₖ` and `bₖ ≤ Lₖ - 2` be heights with `bₖ - aₖ → ∞`, and suppose that no energy is lost
between them: for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_q` for `H_q(t) dt`
over `(aₖ + ρ, bₖ - ρ) × [0, 1]` is eventually less than `δ`. Let the levels `g` and `g'` at the
heights `aₖ` and `bₖ` be limits `e(uₖ(φ'_q(s + aₖ, t))) → e(g(s, t))` for all large `s` and
`e(uₖ(φ'_q(s + bₖ, t))) → e(g'(s, t))` for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. Then the
loops of `g` converge uniformly to `e ∘ x` as `s → ∞` exactly when those of `g'` do as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q))) (hHper : Periodic (Hb q) 1)
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJn : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jn)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jn t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0))
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} (hL : ∀ k, 2 < L k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hJ : ∀ k s t, 2 ≤ s → s ≤ L k - 2 → J k (positiveEndChart q (s, t)) = Jn t)
    {a b : ℕ → ℝ} (ha : ∀ k, 2 ≤ a k) (hb : ∀ k, b k ≤ L k - 2)
    (hba : Tendsto (fun k ↦ b k - a k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + ρ) (b k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + a k, t)))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- The data of the cylinders of `H_q(t) dt` and `J_t`.
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (Hb q t) :=
    (hH.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH hJn α
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hiso (x) (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) :=
    hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq (hH.of_le (by norm_num)) hx
      (hnd x hx)
  -- The clamped readings `wₖ = uₖ ∘ C ∘ φ'_q` are Floer cylinders between the heights `aₖ`, `bₖ`,
  -- and agree with the readings `uₖ ∘ φ'_q` near every point of the open neck.
  have hr (k : ℕ) := contMDiff_and_floer_comp_neckClamp (ω := ω) (ρ := 0) hq hab hHper hHd (hL k)
    (by norm_num) (hu k) (hfl k) (hJ k)
  set w : ℕ → ℝ × ℝ → M :=
    fun k z ↦ (u k ∘ plumbedNeckClamp q (L k)) (positiveEndChart q (z + (0, 0)))
  have hw (k : ℕ) {s t : ℝ} (h₁ : 2 < s) (h₂ : s < L k - 2) :
      e (u k (positiveEndChart q (s, t))) = e (w k (s, t)) :=
    congrArg e (comp_neckClamp_positiveEndChart_eq hq (u k) (z := (s, t)) h₁ h₂).symm
  have hin (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ Ioo (a k) (b k) ×ˢ (univ : Set ℝ)) :
      2 < z.1 + 0 ∧ z.1 + 0 < L k - 2 := by
    rw [add_zero]
    exact ⟨(ha k).trans_lt hz.1.1, hz.1.2.trans_le (hb k)⟩
  -- The levels are limits of the clamped readings as well.
  have hgw : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (w k (s + a k, t))) atTop (𝓝 (e (g (s, t)))) :=
    (hg.and (eventually_gt_atTop 0)).mono fun s hs t ht ↦ (hs.1 t ht).congr'
      ((hba.eventually_gt_atTop s).mono fun k hk ↦ hw k (by linarith [ha k, hs.2])
        (by linarith [hb k]))
  have hg'w : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (w k (s + b k, t))) atTop (𝓝 (e (g' (s, t)))) :=
    (hg'.and (eventually_lt_atBot 0)).mono fun s hs t ht ↦ (hs.1 t ht).congr'
      ((hba.eventually_gt_atTop (-s)).mono fun k hk ↦ hw k (by linarith [ha k])
        (by linarith [hb k, hs.2]))
  -- The data of the matching theorems, shared by both directions.
  have hH₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (Hb q)) := hH.of_le (by norm_num)
  have hws (k : ℕ) := (hr k).1.contMDiffOn (s := Ioo (a k) (b k) ×ˢ univ)
  have hwper (k : ℕ) (s : ℝ) (_ : s ∈ Ioo (a k) (b k)) := (hr k).2.1 s
  have hwfl (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ioo (a k) (b k) ×ˢ univ) :=
    ((hr k).2.2 z (hin k hz).1 (hin k hz).2).2
  have hwE (δ : ℝ) (hδ : δ > 0) :=
    exists_eventually_setLIntegral_comp_neckClamp_lt hq ha hb _ _ (hE δ hδ)
  exact ⟨tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hHper (fun α ↦ (hcyl α).1)
      (fun α ↦ (hcyl α).2) he he_inj hde hc hJc hiso hws hwper hwfl hba hwE hgw hg'w,
    tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hHper (fun α ↦ (hcyl α).1)
      (fun α ↦ (hcyl α).2) he he_inj hde hc hJc hiso hws hwper hwfl hba hwE hgw hg'w⟩

/-- **The limit on the receiving pair of pants meets the first level along the neck.** Under the
hypotheses on the data of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck`, let `v` be a limit
of the solutions on the receiving pair of pants along its end `q`:
`e(uₖ(φ'_q(s, t))) → e(v(φ'_q(s, t)))` for all large `s` and `t ∈ [0, 1]`. Let `bₖ ≤ Lₖ - 2` be
heights with `bₖ → ∞`, at which `e(uₖ(φ'_q(s + bₖ, t))) → e(g'(s, t))` for all `s` close enough to
`-∞`, and suppose that no energy is lost on the necks `(ρ, bₖ - ρ) × [0, 1]` of the end. Then the
loops `t ↦ v(φ'_q(s, t))` converge uniformly to `e ∘ x` as `s → ∞` exactly when the loops of the
level `g'` do as `s → -∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q))) (hHper : Periodic (Hb q) 1)
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJn : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jn)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jn t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0))
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} (hL : ∀ k, 2 < L k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hJ : ∀ k s t, 2 ≤ s → s ≤ L k - 2 → J k (positiveEndChart q (s, t)) = Jn t)
    {b : ℕ → ℝ} (hb : ∀ k, b k ≤ L k - 2) (hb' : Tendsto b atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (b k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g' : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
        (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- The limit `v` along the end is the level at the constant height `2`.
  rw [← map_add_atTop_eq (2 : ℝ), tendstoUniformlyOn_map_iff]
  exact tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck hω hq hab
    hH hHper hJn he he_inj hde hc hJc hnd hL hu hfl hJ (a := fun _ ↦ 2) (fun _ ↦ le_rfl) hb
    (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2) hb')
    (fun δ hδ ↦ (hE δ hδ).imp fun ρ hρ ↦ hρ.mono fun k hk ↦ (lintegral_mono_set
      (prod_mono (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk)
    (g := fun z ↦ v (positiveEndChart q (z.1 + 2, z.2)))
    ((tendsto_atTop_add_const_right atTop 2 tendsto_id).eventually hv) hg'

/-- **The last level along the neck meets the limit on the inserted pair of pants.** Under the
hypotheses on the data of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck`, let `v'` be a
limit of the solutions read through the plumbing maps on the inserted pair of pants along its output
end: `e(uₖ(ψ_{Lₖ}(φ_∞(s, t)))) → e(v'(φ_∞(s, t)))` for all `s` close enough to `-∞` and
`t ∈ [0, 1]`. Let `aₖ ≥ 2` be heights with `Lₖ - aₖ → ∞`, at which
`e(uₖ(φ'_q(s + aₖ, t))) → e(g(s, t))` for all large `s`, and suppose that no energy is lost on the
necks `(aₖ + ρ, Lₖ - ρ) × [0, 1]` of the end. Then the loops of the level `g` converge uniformly to
`e ∘ x` as `s → ∞` exactly when the loops `t ↦ v'(φ_∞(s, t))` do as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_endChart_inf_plumbedPerturbation_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q))) (hHper : Periodic (Hb q) 1)
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJn : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jn)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jn t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0))
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} (hL : ∀ k, 2 < L k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hJ : ∀ k s t, 2 ≤ s → s ≤ L k - 2 → J k (positiveEndChart q (s, t)) = Jn t)
    {a : ℕ → ℝ} (ha : ∀ k, 2 ≤ a k) (hLa : Tendsto (fun k ↦ L k - a k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + ρ) (L k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {g v' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + a k, t)))) atTop (𝓝 (e (g (s, t)))))
    (hv' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k)) (endChart inf (s, t))))) atTop
        (𝓝 (e (v' (endChart inf (s, t))))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (v' (endChart inf (s, t)))) (fun t ↦ e (x t)) atBot
        (Icc 0 1) := by
  -- The limit `v'` along the output end of the inserted piece is the level at the heights
  -- `Lₖ - 2`.
  rw [← map_add_atBot_eq (-2 : ℝ), tendstoUniformlyOn_map_iff]
  exact tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck hω hq hab
    hH hHper hJn he he_inj hde hc hJc hnd hL hu hfl hJ (b := fun k ↦ L k - 2) ha (fun _ ↦ le_rfl)
    ((tendsto_atTop_add_const_right atTop (-2) hLa).congr fun k ↦ by ring)
    (fun δ hδ ↦ (hE δ hδ).imp fun ρ hρ ↦ hρ.mono fun k hk ↦ (lintegral_mono_set
      (prod_mono (Ioo_subset_Ioo le_rfl (by linarith)) subset_rfl)).trans_lt hk) hg
    (g' := fun z ↦ v' (endChart inf (z.1 + -2, z.2)))
    (eventually_forall_tendsto_positiveEndChart_add_sub_two hq hv')

/-- **Without breaking along the neck, the limits on the two pieces share their orbit.** Under the
hypotheses on the data of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck`, let `Lₖ → ∞`,
let `v` be a limit of the solutions on the receiving pair of pants along its end `q`, and `v'` a
limit of the solutions read through the plumbing maps on the inserted pair of pants along its
output end, as in
`tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck` and
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_endChart_inf_plumbedPerturbation_neck`. If no
energy is lost along the whole neck, over `(ρ, Lₖ - ρ) × [0, 1]` for large `ρ`, then the loops
`t ↦ v(φ'_q(s, t))` converge uniformly to `e ∘ x` as `s → ∞` exactly when the loops
`t ↦ v'(φ_∞(s, t))` do as `s → -∞`. -/
theorem
    tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_endChart_inf_plumbedPerturbation_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q))) (hHper : Periodic (Hb q) 1)
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJn : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jn)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jn t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0))
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} (hL : ∀ k, 2 < L k)
    (hL' : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hJ : ∀ k s t, 2 ≤ s → s ≤ L k - 2 → J k (positiveEndChart q (s, t)) = Jn t)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (L k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v v' : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hv' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k)) (endChart inf (s, t))))) atTop
        (𝓝 (e (v' (endChart inf (s, t))))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
        (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (v' (endChart inf (s, t)))) (fun t ↦ e (x t)) atBot
        (Icc 0 1) := by
  -- The two limits are the levels at the heights `2` and `Lₖ - 2`.
  rw [← map_add_atTop_eq (2 : ℝ), ← map_add_atBot_eq (-2 : ℝ), tendstoUniformlyOn_map_iff,
    tendstoUniformlyOn_map_iff]
  exact tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_plumbedPerturbation_neck hω hq hab
    hH hHper hJn he he_inj hde hc hJc hnd hL hu hfl hJ (a := fun _ ↦ 2) (b := fun k ↦ L k - 2)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    ((tendsto_atTop_add_const_right atTop (-4) hL').congr fun k ↦ by ring)
    (fun δ hδ ↦ (hE δ hδ).imp fun ρ hρ ↦ hρ.mono fun k hk ↦ (lintegral_mono_set
      (prod_mono (Ioo_subset_Ioo (by linarith) (by linarith)) subset_rfl)).trans_lt hk)
    (g := fun z ↦ v (positiveEndChart q (z.1 + 2, z.2)))
    ((tendsto_atTop_add_const_right atTop 2 tendsto_id).eventually hv)
    (g' := fun z ↦ v' (endChart inf (z.1 + -2, z.2)))
    (eventually_forall_tendsto_positiveEndChart_add_sub_two hq hv')

/-! ### The chain of levels along the neck

As `Lₖ → ∞`, the whole neck breaks into a chain of Floer cylinders, the levels of the broken
limit between the two pieces. The clamped readings `uₖ ∘ C ∘ φ'_q` solve the Floer equation of
`H_q(t) dt` on the bands `3 < s < Lₖ - 3`, so the chain of levels on long necks
(`exists_pos_forall_exists_strictMono_levels_of_floer_Ioo`) applies to them, and on the open neck
they agree with the readings `uₖ ∘ φ'_q`. -/

omit [TopologicalSpace M] [CompactSpace M] [NormedSpace ℝ F] in
/-- A limit `v` of solutions on the receiving pair of pants along its end `q`, read at `t = 0`, is
also the limit of the clamped readings `uₙ ∘ C ∘ φ'_q` at the bottom of the necks, once `Lₙ → ∞`. -/
private theorem eventually_tendsto_comp_neckClamp_of_positiveEndChart (hq : q ≠ inf)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} (hL : Tendsto L atTop atTop)
    (hv : ∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (positiveEndChart q (s, 0)))) atTop
      (𝓝 (e (v (positiveEndChart q (s, 0)))))) :
    ∀ᶠ s in atTop, Tendsto (fun n ↦ e ((u n ∘ plumbedNeckClamp q (L n))
      (positiveEndChart q ((s, 0) + (0, 0))))) atTop (𝓝 (e (v (positiveEndChart q (s, 0))))) := by
  refine (hv.and (eventually_gt_atTop 2)).mono fun s hs ↦ hs.1.congr' ?_
  filter_upwards [hL.eventually_gt_atTop (s + 2)] with n hn
  exact congrArg e (comp_neckClamp_positiveEndChart_eq hq _ hs.2 (by linarith)).symm

omit [TopologicalSpace M] [CompactSpace M] [NormedSpace ℝ F] in
/-- A limit `v'` of solutions read through the plumbing maps `ψ_{Lₙ}` on the inserted pair of pants
along its output end, read at `t = 0`, is also the limit of the clamped readings
`uₙ ∘ C ∘ φ'_q` at the heights `Lₙ - 3` near the top of the necks, shifted by `-3`, once `Lₙ → ∞`:
`φ_q(y + (L, 0)) = ψ_L(φ_∞(y))`. -/
private theorem eventually_tendsto_comp_neckClamp_of_plumbingMap (hq : q ≠ inf)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {v' : ℝ × ℝ → M} (hL : Tendsto L atTop atTop)
    (hv' : ∀ᶠ s in atBot, Tendsto (fun n ↦ e (u n
      (realChart (q.plumbingMap (L n)) (endChart inf (s, 0))))) atTop
        (𝓝 (e (v' (endChart inf (s, 0)))))) :
    ∀ᶠ s in atBot, Tendsto (fun n ↦ e ((u n ∘ plumbedNeckClamp q (L n))
      (positiveEndChart q ((s + (L n - 3), 0) + (0, 0))))) atTop
        (𝓝 (e (v' (endChart inf (s + -3, 0))))) := by
  refine (((tendsto_atBot_add_const_right atBot (-3) tendsto_id).eventually hv').and
    (eventually_lt_atBot 1)).mono fun s hs ↦ hs.1.congr' ?_
  filter_upwards [hL.eventually_gt_atTop (5 - s)] with n hn
  rw [comp_neckClamp_positiveEndChart_eq hq _ (z := (s + (L n - 3), 0))
    (show (2 : ℝ) < s + (L n - 3) by linarith) (show s + (L n - 3) < L n - 2 by linarith),
    positiveEndChart_add_sub_eq_realChart_plumbingMap hq, id]

/-- **Floer solutions on plumbed four-punctured spheres break into a chain of levels along the
neck.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold. Plumb the output end of a pair of pants with Hamiltonians `Ha` into the input
end `q ≠ ∞` of a pair of pants with Hamiltonians `Hb`, with `Hb q = Ha ∞`, along necks of lengths
`Lₖ > 2` with `Lₖ → ∞`. Let `H_q = Hb q` be `C⁴` and of period one in time, with all its
`1`-periodic orbits nondegenerate, and let `J_t(x)` be almost complex structures on the tangent
spaces of `M`, of period one in `t`, tamed by `ω` and `C³` in the charts of `M`. Let `e : M → F` be
a `C¹` injective map with injective differential into a finite-dimensional normed space, such as a
Whitney embedding. There are `δ > 0`, `ℓ > 0` and `κ > 0` with the following property. Let `uₖ` be
smooth maps of the plumbed spheres `Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}`, read in real coordinates,
which solve there the Floer equation of the plumbed perturbation for structures `Jₖ` equal to `J_t`
on the necks, at the points `φ'_q(s, t)` of the positive end chart of `q` with `2 ≤ s ≤ Lₖ - 2`,
and whose Floer energy is at most `E₀ ≥ 0`. Then along a subsequence `φ` there are heights
`σ i n`, `i < m`, in the neck, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and move away from both ends of the
  neck, `σ i n → ∞` and `L_(φ n) - σ i n → ∞`, with `3 < σ i n` and `σ i n + ℓ < L_(φ n) - 3`;
* at every height the energy concentrates: the window `(σ i n, σ i n + ℓ)` of the reading
  `u_(φ n) ∘ φ'_q` carries energy at least `δ` for `H_q(t) dt`;
* away from the heights and from both ends of the neck no energy concentrates: for some `D`, every
  window `(s, s + ℓ)` of `u_(φ n) ∘ φ'_q` with `3 + D ≤ s`, `s + D ≤ L_(φ n) - 3` and `s` more than
  `D` from every height carries energy less than `δ`;

and there are orbits `γ 0, …, γ m`, finite sets `Z i` of the strip `ℝ × [0, 1)` with
`#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, when `m > 0`, every `γ j` is a
`1`-periodic orbit of `H_q`, and, writing `G i` for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves there the Floer equation of `H_q(t) dt` and `J_t`;
* the readings `z ↦ u_(φ n)(φ'_q(z + (σ i n, 0)))` of the neck at the heights converge to `v i` on
  `G i`, locally uniformly after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`.

The chain runs from the limit on the receiving pair of pants to the limit on the inserted one.
Along every further subsequence `χ`, let `v` be a limit of the solutions on the receiving pair of
pants along its end `q`, `e(u_(φ (χ n))(φ'_q(s, 0))) → e(v(φ'_q(s, 0)))` for all large `s`, whose
loops at `t = 0` converge to a `1`-periodic orbit `x` of `H_q` as `s → ∞`, and let `v'` be a limit
of the solutions read through the plumbing maps on the inserted pair of pants along its output end,
`e(u_(φ (χ n))(ψ_{L_(φ (χ n))}(φ_∞(s, 0)))) → e(v'(φ_∞(s, 0)))` for all `s` close enough to `-∞`,
whose loops at `t = 0` converge to a `1`-periodic orbit `x'` as `s → -∞`, both measured through
`e`. Then, with levels, the chain starts at `x` and ends at `x'`; without levels, `x = x'`. A level
may be stationary, the energy concentrating at its height having gone into bubbles at the points of
`Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q))) (hHper : Periodic (Hb q) 1)
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJn : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jn)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic Jn 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jn t x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 → J k (positiveEndChart q (s, t)) = Jn t) → 0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ L (φ n) - σ i n) atTop atTop) ∧
        (∀ i n, 3 < σ i n ∧ σ i n + ℓ < L (φ n) - 3) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 3 + D ≤ s → s + D ≤ L (φ n) - 3 → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
              (u (φ n) ∘ positiveEndChart q) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          (0 < m → ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (σ i n, 0))))) (e ∘ v i) atTop
              {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jn y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v v' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n))
              (realChart (q.plumbingMap (L (φ (χ n)))) (endChart inf (s, 0))))) atTop
                (𝓝 (e (v' (endChart inf (s, 0)))))) →
            ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1 →
            x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1 →
            Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (v' (endChart inf (s, 0)))) atBot (𝓝 (e (x' 0))) →
            (0 < m → γ 0 = x ∧ γ (Fin.last m) = x') ∧ (m = 0 → x = x') := by
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlev⟩ :=
    exists_pos_forall_exists_strictMono_levels_of_floer_Ioo hω hH hHper hJn hJper he he_inj hde
      hJt hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun L u J E₀ hL hL' hu hfl hJ hE0 hE ↦ ?_⟩
  -- The clamped readings `wₖ = uₖ ∘ C ∘ φ'_q` are Floer bands of `H_q(t) dt` and `J_t` on
  -- `3 ≤ s ≤ Lₖ - 3`, with energy at most `E₀` there.
  have hk (k : ℕ) := floer_and_integrableOn_and_setIntegral_le_comp_neckClamp hω hq hab hHper
    (hH.of_le (by norm_num)) hJt (ρ := 0) (hL k) (hu k) (hfl k) (hJ k) hE0 (hE k)
  simp only [sub_zero] at hk
  set w : ℕ → ℝ × ℝ → M :=
    fun k z ↦ (u k ∘ plumbedNeckClamp q (L k)) (positiveEndChart q (z + (0, 0)))
  obtain ⟨φ, hφ, m, σ, hσ, htop, hbot, hσL, hheavy, ⟨D, hlight⟩, γ, Z, v, hγ, hv, hmatch⟩ :=
    hlev (a := 3) (b := fun k ↦ L k - 3) (u := w) (E₀ := E₀)
      (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-3) hL')
      (fun k ↦ (hk k).1.contMDiffOn) (fun k s _ t ↦ (hk k).2.1 s t)
      (fun k z hz ↦ (hk k).2.2.2.1 z ⟨hz.1.1.le, hz.1.2.le⟩)
      (fun k ↦ (hk k).2.2.2.2.1.mono_set (prod_mono Ioo_subset_Icc_self subset_rfl))
      (fun k ↦ (setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc .rfl)).trans_le
        (hk k).2.2.2.2.2)
  have hbot' (i : Fin m) : Tendsto (fun n ↦ L (φ n) - σ i n) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 3 (hbot i)).congr fun n ↦ by ring
  refine ⟨φ, hφ, m, σ, hσ, htop, hbot', hσL, fun i n ↦ (hheavy i n).trans_eq
    (setLIntegral_floerEnergyDensity_comp_neckClamp_eq hq _ _ _ (by linarith [(hσL i n).1])
      (by linarith [(hσL i n).2])),
    ⟨max D ℓ, fun n s hs hs' hs'' ↦ ?_⟩, γ, Z, v, hγ, fun i ↦ ?_, ?_⟩
  · -- A light window for `D` is one for `max D ℓ`, and lies in the open neck, where the clamped
    -- readings have the energy density of the readings `uₖ ∘ φ'_q`.
    rw [← setLIntegral_floerEnergyDensity_comp_neckClamp_eq hq _ _ _
      (by linarith [le_max_right D ℓ]) (by linarith [le_max_right D ℓ])]
    exact hlight n s (by linarith [le_max_left D ℓ]) (by linarith [le_max_left D ℓ])
      fun i ↦ (le_max_left D ℓ).trans_lt (hs'' i)
  · obtain ⟨hZ, hcard, hvC1, hvper, hconv, hrest⟩ := hv i
    simp only [w, Prod.mk_zero_zero, add_zero] at hconv
    exact ⟨hZ, hcard, hvC1, hvper,
      tendstoLocallyUniformlyOn_positiveEndChart_of_comp_neckClamp hq (htop i) (hbot' i) hconv,
      hrest⟩
  · -- The extreme orbits of the chain: the limit on the receiving pair of pants is read from the
    -- bottom of the bands, and the limit on the inserted one, through the plumbing maps, from
    -- their top.
    intro χ hχ v₀ v₀' hv₀ hv₀' x x' hx hx' hv₀x hv₀'x
    have hLχ : Tendsto (fun n ↦ L (φ (χ n))) atTop atTop :=
      (hL'.comp hφ.tendsto_atTop).comp hχ.tendsto_atTop
    exact hmatch hχ (g := fun z ↦ v₀ (positiveEndChart q z))
      (g' := fun z ↦ v₀' (endChart inf (z.1 + -3, z.2)))
      (eventually_tendsto_comp_neckClamp_of_positiveEndChart hq hLχ hv₀)
      (eventually_tendsto_comp_neckClamp_of_plumbingMap hq hLχ hv₀') hx hx' hv₀x
      (hv₀'x.comp (tendsto_atBot_add_const_right atBot (-3) tendsto_id))

omit [I.Boundaryless] [CompactSpace M] in
/-- **The readings of the neck are Floer bands.** Let `u` be a smooth solution on `Σ_L`, `L > 2`,
of the Floer equation of the plumbed perturbation, for structures `J` equal to `J_t` on the neck
`2 ≤ s ≤ L - 2` of the end `q`, with Floer energy at most `E₀ ≥ 0`. Then on the band
`(3, L - 3) × ℝ` the reading `u ∘ φ'_q` is smooth, of period one in `t`, and solves the Floer
equation of `H_q(t) dt` and `J_t`, and its energy density is integrable over
`(3, L - 3) × [0, 1)`, with energy at most `E₀` there. -/
private theorem contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart_neck
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf) (hHper : Periodic (Hb q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (Hb q)))
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jn t x)) {L E₀ : ℝ} (hL : 2 < L)
    {u : ℝ × ℝ → M} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hJ : ∀ s t, 2 ≤ s → s ≤ L - 2 → J (positiveEndChart q (s, t)) = Jn t) (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E₀) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ positiveEndChart q) (Ioo 3 (L - 3) ×ˢ univ) ∧
      (∀ s ∈ Ioo 3 (L - 3), Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      (∀ z ∈ Ioo 3 (L - 3) ×ˢ univ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jn z.2 ((u ∘ positiveEndChart q) z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (u ∘ positiveEndChart q)
            z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (u ∘ positiveEndChart q))
        (Ioo 3 (L - 3) ×ˢ Ico 0 1) ∧
      ∫ z in Ioo 3 (L - 3) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (u ∘ positiveEndChart q) z ≤ E₀ := by
  -- The clamped reading has these properties on `[3, L - 3]`, and agrees with the reading near
  -- every point of the open neck.
  obtain ⟨hws, -, -, hwfl, hint, hle⟩ := floer_and_integrableOn_and_setIntegral_le_comp_neckClamp
    hω hq hab hHper hHs hJt (ρ := 0) hL hu hfl hJ hE0 hE
  simp only [sub_zero] at hwfl hint hle
  have hev (z : ℝ × ℝ) (hz : z.1 ∈ Ioo 3 (L - 3)) :
      (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (0, 0)))) =ᶠ[𝓝 z]
        u ∘ positiveEndChart q := by
    simpa only [Prod.mk_zero_zero, add_zero, comp_def] using
      comp_neckClamp_positiveEndChart_add_eventuallyEq hq u (ρ := 0) (z := z)
        (by rw [add_zero]; linarith [hz.1]) (by rw [add_zero]; linarith [hz.2])
  have heq : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
      (fun z ↦ (u ∘ plumbedNeckClamp q L) (positiveEndChart q (z + (0, 0)))))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (u ∘ positiveEndChart q))
      (Ioo 3 (L - 3) ×ˢ Ico 0 1) := fun z hz ↦
    floerEnergyDensity_comp_neckClamp_eq hq u _ _ (by linarith [hz.1.1]) (by linarith [hz.1.2])
  have hmeas : MeasurableSet (Ioo (3 : ℝ) (L - 3) ×ˢ Ico (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ico
  have hsub : Ioo (3 : ℝ) (L - 3) ×ˢ Ico (0 : ℝ) 1 ⊆ Icc 3 (L - 3) ×ˢ Ico 0 1 :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  exact ⟨fun z hz ↦ ((hws z).congr_of_eventuallyEq (hev z hz.1).symm).contMDiffWithinAt,
    fun s _ t ↦ congrArg u (positiveEndChart_add_one q s t),
    fun z hz ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hev z hz.1).symm
      (hwfl z ⟨hz.1.1.le, hz.1.2.le⟩),
    (hint.mono_set hsub).congr_fun heq hmeas,
    ((setIntegral_congr_fun hmeas heq).symm.trans
      (setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc .rfl))).trans_le hle⟩

/-- **Floer solutions on plumbed four-punctured spheres break into a chain of levels along the
neck, with a bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`, with moreover every
structure `J_t` a smooth almost complex structure, there are `δ > 0`, `ℓ > 0` and `κ > 0` with the
following property. Let `uₖ` be smooth maps of the plumbed spheres
`Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}`, `Lₖ > 2` and `Lₖ → ∞`, read in real coordinates, which solve
there the Floer equation of the plumbed perturbation for structures `Jₖ` equal to `J_t` on the
necks, at the points `φ'_q(s, t)` of the positive end chart of `q` with `2 ≤ s ≤ Lₖ - 2`, and whose
Floer energy is at most `E₀ ≥ 0`. Then along a subsequence `φ` there are heights `σ i n`, `i < m`,
in the neck, with the properties of that theorem: they drift apart and move away from both ends of
the neck, the energy of `u_(φ n) ∘ φ'_q` concentrates at each of them and nowhere else on the neck
away from its ends. There are orbits `γ 0, …, γ m`, finite sets `Z i` of the strip `ℝ × [0, 1)`
with `#(Z i) * κ ≤ E₀`, levels `v i` of period one in `t` and masses `μ i` such that, when `m > 0`,
every `γ j` is a `1`-periodic orbit of `H_q`, and, writing `G i` for the complement of the
translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i`, the readings `z ↦ u_(φ n)(φ'_q(z + (σ i n, 0)))` of the neck at the
  heights converge to it on `G i`, locally uniformly after applying `e`, and it solves the Floer
  equation of `H_q(t) dt` and `J_t` there, with energy density integrable over the strip;
* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of the readings
  over `B_ε(z)` converge to `μ i z` plus the energy of `v i` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along the readings, for the
  smooth structure `J_t` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain runs from the limit on the receiving pair of pants to the limit on the inserted one,
  in the sense of the matching clause of
  `exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`: with levels it starts at
  the orbit `x` along `q` of a limit on the receiving pair of pants and ends at the orbit `x'` along
  `∞` of a limit on the inserted one, read through the plumbing maps; without levels, `x = x'`.

A level may be stationary, the energy concentrating at its height having gone into the bubble trees
at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_plumbedPerturbation_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q))) (hHper : Periodic (Hb q) 1)
    {Jn : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJn : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jn)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic Jn 1)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jn t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jn t x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 → J k (positiveEndChart q (s, t)) = Jn t) → 0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ L (φ n) - σ i n) atTop atTop) ∧
        (∀ i n, 3 < σ i n ∧ σ i n + ℓ < L (φ n) - 3) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 3 + D ≤ s → s + D ≤ L (φ n) - 3 → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
              (u (φ n) ∘ positiveEndChart q) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          (0 < m → ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (σ i n, 0))))) (e ∘ v i) atTop
              {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jn y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
                  (fun w ↦ u (φ n) (positiveEndChart q (w + (σ i n, 0)))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z},
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (v i) y) +
                ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, Jn z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ Hb q w.2) J₀ e η
                (fun n w ↦ u (φ n) (positiveEndChart q (w + (σ i n, 0)))) (fun _ ↦ 0)
                (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v v' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n))
              (realChart (q.plumbingMap (L (φ (χ n)))) (endChart inf (s, 0))))) atTop
                (𝓝 (e (v' (endChart inf (s, 0)))))) →
            ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1 →
            x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1 →
            Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (v' (endChart inf (s, 0)))) atBot (𝓝 (e (x' 0))) →
            (0 < m → γ 0 = x ∧ γ (Fin.last m) = x') ∧ (m = 0 → x = x') := by
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlev⟩ :=
    exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioo hω hH hHper hJn
      hJper hJ₀ he he_inj hde hJt hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun L u J E₀ hL hL' hu hfl hJ hE0 hE ↦ ?_⟩
  -- The readings `uₖ ∘ φ'_q` are Floer bands of `H_q(t) dt` and `J_t` on `3 < s < Lₖ - 3`, with
  -- energy at most `E₀` there.
  have hk (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart_neck hω hq hab
    hHper (hH.of_le (by norm_num)) hJt (hL k) (hu k) (hfl k) (hJ k) hE0 (hE k)
  obtain ⟨φ, hφ, m, σ, hσ, htop, hbot, hσL, hheavy, hlight, γ, Z, v, μ, hγ, hv, hmatch⟩ :=
    hlev (a := 3) (b := fun k ↦ L k - 3) (u := fun k ↦ u k ∘ positiveEndChart q) (E₀ := E₀)
      (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-3) hL')
      (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2.1)
      fun k ↦ (hk k).2.2.2.2
  refine ⟨φ, hφ, m, σ, hσ, htop, fun i ↦ (tendsto_atTop_add_const_right atTop 3 (hbot i)).congr
    fun n ↦ by ring, hσL, hheavy, hlight, γ, Z, v, μ, hγ, hv, ?_⟩
  -- The extreme orbits of the chain: the limit on the receiving pair of pants is read from the
  -- bottom of the bands, and the limit on the inserted one, through the plumbing maps, from their
  -- top, since `φ'_q(s + (L - 3), t) = ψ_L(φ_∞(s - 3, t))`.
  intro χ hχ v₀ v₀' hv₀ hv₀' x x' hx hx' hv₀x hv₀'x
  have hshift : Tendsto (fun s : ℝ ↦ s + -3) atBot atBot :=
    tendsto_atBot_add_const_right atBot (-3) tendsto_id
  refine hmatch hχ (g := fun z ↦ v₀ (positiveEndChart q z))
    (g' := fun z ↦ v₀' (endChart inf (z.1 + -3, z.2))) hv₀ ?_ hx hx' hv₀x (hv₀'x.comp hshift)
  filter_upwards [hshift.eventually hv₀'] with s hs
  simpa only [comp_apply, positiveEndChart_add_sub_eq_realChart_plumbingMap hq] using hs

end TauCeti.SmoothTwoForm.IsNondegenerate
