/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
public import TauCeti.Geometry.Symplectic.Floer.Compactness.EndWindow
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of Floer pairs of pants in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic
manifold, and let `K` be the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation` of
period-one `C³` Hamiltonians `H_q` with `|H_q| ≤ B_q` on the three ends of `S = ℂ ∖ {0, 1}`. This
file proves the interior part of Gromov–Floer compactness for solutions `u : S → M` of
`(du - X_K)^{0,1} = 0`, on every compact window of the domain and along every end, with no
condition on where the solutions take their values. The theorems of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold` assume instead that the images
stay in a compact subset of one symplectic chart.

The general compactness theorem in a closed manifold,
`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset` in the
namespace `TauCeti.SmoothTwoForm` (`TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`), applies
once its hypotheses are checked for the pair of pants.

* **The data in the charts of `M`.** The Hamiltonian vector fields of the perturbation, read in the
  chart at any point of `M`, are `C²` on `S` times the chart target
  (`IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation` in the
  namespace `TauCeti.SmoothTwoForm`), since the family `z ↦ K_z(v)` is `C³` jointly in `z ∈ S`
  and the target point (`TauCeti.Floer.contMDiffAt_uncurry_pairOfPantsPerturbation`). The
  almost complex structures read in the charts are assumed `C²`.
* **The energy bound.** The energy of a solution over any part of `S` is at most its topological
  energy `∫_S u^*ω + ∑ q, ±∫₀¹ H_q(t, x_q(t)) dt` plus `B₀ + B₁ + B_∞`
  (`IsNondegenerate.setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le` in the namespace
  `TauCeti.SmoothTwoForm`). The energy density of a solution with converging end loops and
  integrable area density is integrable
  (`IsNondegenerate.integrableOn_floerEnergyDensity_pairOfPantsPerturbation`, same namespace), so
  finite energy is a conclusion here, not a hypothesis.
* **Along the ends.** A translated end `vₖ(z) = uₖ(φ'_q(z + (Rₖ, 0)))` solves the cylindrical Floer
  equation of the positive end `q`, with energy at most that of `uₖ`
  (`contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart_add` in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), so the same theorem applies to the
  translated ends on a fixed window, with a threshold that does not depend on the heights `Rₖ`.
  When `Rₖ → ∞`, the limits are where the Floer cylinders breaking off at the end `q` are found.

As in `TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`, sizes in `M` are measured through an
injective differentiable map `e : M → F` into a normed space, such as the Whitney embedding of a
closed manifold, with the structures uniformly tame with respect to `e` and the pushforwards
through `e` of the Hamiltonian vector fields bounded.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPantsPerturbation`: on
  a compact window `D ⊆ S`, a sequence of Floer pairs of pants of topological energy at most `A`
  has a subsequence converging off a finite set `Z` of bubbling points, with
  `#Z * δ ≤ A + B₀ + B₁ + B_∞` for a threshold `δ > 0` depending only on the data and `D`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_comp_positiveEndChart`: the
  same for the translated ends of Floer pairs of pants of energy at most `E`, on a compact window
  of the positive end chart, with `#Z * δ ≤ E`. The threshold depends only on the data of the end,
  so the perturbations and structures may change along the sequence away from that end. It is
  derived from
  `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_positiveEndHamiltonian`,
  the same statement for solutions of the cylindrical equation of the end on the window itself,
  which also applies to translated ends of solutions that solve the equation of the end only along
  the translated windows.
  For end structures `J_q(t)` and an end Hamiltonian `H_q` of period one in `t`, its uniformity
  hypotheses hold by compactness of `M`, and
  `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_endHamiltonian_of_periodic`
  is the statement without them.
* `exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le`: on a compact
  part of `S`, the bounds on the pushforwards of the Hamiltonian vector fields of the perturbation
  that the first theorem takes hold for every `C¹` map `e` and `C¹` Hamiltonians `H_q`, since each
  component of the perturbation is `C¹` jointly on `S × M`.

In the namespace `TauCeti.SmoothTwoForm`, the conclusions of the end theorem are read back on the
domain through `g(y) = φ'_q(y + (m, 0))`:
`eventually_ofReal_le_withDensity_image_positiveEndChart_add` moves the concentration of energy at
the bubbling points to their images under `g`, and
`exists_mem_nhds_forall_floerEnergyDensity_le_image_positiveEndChart_add` moves the bounds on the
energy densities to bounds near every other point of the image of the window, through the Jacobian
of `g`.
In the namespace `TauCeti.Floer`, every point at least `T + 2` out along an end lies in the image
of an end window under some such `g` (`exists_mem_image_positiveEndChart_add`), and locally uniform
convergence of the readings `fₙ ∘ g` on a window off a finite set gives locally uniform convergence
of the `fₙ` on its image under `g` (`exists_tendstoLocallyUniformlyOn_image_positiveEndChart_add`).

The regularity of the limits, the bubbles at the points of `Z` and the assembly of the limits at the
ends into a broken configuration are not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Solutions of the Floer equation of an end in a closed manifold converge off finitely many
bubbling points.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be a
Hamiltonian which is `C³` on `ℝ × M`, and let `J_q(t, x)` be structures on the tangent spaces of
`M`, tamed by `ω` and `C²` read in the chart at every point of `M`. Let `e : M → F` be injective and
differentiable, with the structures `J_q` uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_q v)` with `c > 0`, and the pushforwards through `e` of the Hamiltonian
vector fields of the end Hamiltonians `H'_q(t)` at most `L`. Fix a compact window `D ⊆ ℝ × ℝ` of
the positive end chart. There is a threshold `δ > 0` with the following property. Let `vₖ` be `C³`
solutions on an open `Ω ⊆ D` of the cylindrical Floer equation `(dv - X_{H'_q} dt)^{0,1} = 0` of
the positive end `q`, for the structures `J_q(±t, v)`, with integrable energy density and energy
at most `E` over `Ω`. Then there are a subsequence `φ` and a finite set `Z ⊆ Ω` with `#Z * δ ≤ E`
such that, along `φ`, every disc about a point of `Z` eventually carries energy at least `δ`, the
energy densities are uniformly bounded on every compact subset of `Ω \ Z`, and the `vₖ` converge on
`Ω \ Z` to a continuous map `v`, locally uniformly after applying `e` and pointwise in `M`. The
threshold depends only on the data of the end and on `D`, so it serves every sequence of
translated ends `vₖ(z) = uₖ(φ'_q(z + (Rₖ, 0)))` of solutions of Floer equations that agree with the
equation of the end along the translated windows, whatever the solutions are elsewhere. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_positiveEndHamiltonian
    (hω : ω.IsNondegenerate) {q : Puncture}
    (hHq : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    (hL : ∀ t x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) x)‖ ≤ L)
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃v : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (v k) Ω) →
      (∀ k, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (q.endSign * z.2) (v k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) (v k)
          z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (v k)) Ω) →
      (∀ k, ∫ z in Ω, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (v k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) (v (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) (v (φ n)) y ≤ A') ∧
        ∃ v₀ : ℝ × ℝ → M, ContinuousOn v₀ (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ v (φ n)) (e ∘ v₀) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ v (φ n) z) atTop (𝓝 (v₀ z)) := by
  -- In the chart at every point, the structure `J_q(±t)` is `C²`, and the Hamiltonian vector
  -- fields of the components `0` and `H'_q(t)` of the end datum are `C²`.
  have hJ' (α : M) : ContDiffOn ℝ 2
      (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq (q.endSign * z.2))
      (univ ×ˢ (extChartAt I α).target) :=
    ((hJq α).comp ((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).prodMk
      contDiff_snd).contDiffOn (s := univ ×ˢ (extChartAt I α).target)
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩).congr fun p _ ↦
        almostComplexInChartAt_comp _ p
  exact hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ positiveEndHamiltonian H q w.2)
    (J := fun z ↦ Jq (q.endSign * z.2)) he he_inj isOpen_univ hD (subset_univ D) hJ'
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) fun _ _ _ ↦ contMDiffAt_const)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_positiveEndHamiltonian (n := 2) hHq univ)
    (fun _ _ x ↦ hJt _ x) hc (fun _ _ x v ↦ hJc _ x v)
    (fun _ _ x ↦ (norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x).trans
      ((norm_nonneg _).trans (hL 0 x)))
    fun w _ x ↦ hL w.2 x

/-- **Solutions of the Floer equation of an end in a closed manifold converge off finitely many
bubbling points, for periodic end data.** The case of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_positiveEndHamiltonian` in
which the end structures `J_q(t)` are smooth almost complex structures on `M`, tamed by `ω`, of
period one in `t` and jointly `C²` on `ℝ × M`, the Hamiltonian `H_q` has period one, and `e` is
`C¹`. By compactness of `M` and periodicity in `t`, the structures are then `C²` read in the
charts, uniformly tame with respect to `e`, and the pushforwards through `e` of the Hamiltonian
vector fields of the end Hamiltonians `H'_q(t)` are bounded, so the threshold `δ > 0` depends only
on the data of the end and on the compact window `D`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_endHamiltonian_of_periodic
    (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHq : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJ : ∀ t, ω.Tames (Jq t)) (hJp : Periodic Jq 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {D : Set (ℝ × ℝ)} (hD : IsCompact D) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃v : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (v k) Ω) →
      (∀ k, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((Jq (q.endSign * z.2)).almostComplexStructureAt (v k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) (v k)
          z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (v k)) Ω) →
      (∀ k, ∫ z in Ω, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (v k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) (v (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) (v (φ n)) y ≤ A') ∧
        ∃ v₀ : ℝ × ℝ → M, ContinuousOn v₀ (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ v (φ n)) (e ∘ v₀) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ v (φ n) z) atTop (𝓝 (v₀ z)) := by
  have hJq (α : M) : ContDiffOn ℝ 2
      (almostComplexInChartAt I α fun t ↦ (Jq t).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (fun _ _ _ ↦ hJs.contMDiffAt) α
  have hJt (t : ℝ) (x : M) := hω.tames_iff.1 (hJ t) x
  -- Uniform tameness on the circle `{0} × [0, 1]`, which periodicity spreads to every `t`.
  obtain ⟨c, hc, hc'⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le
    (J := fun z : ℝ × ℝ ↦ (Jq z.2).almostComplexStructureAt) (K := univ)
    ((isCompact_singleton (x := (0 : ℝ))).prod isCompact_Icc) isCompact_univ
    (fun α _ ↦ (((hJq α).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (s := ({0} ×ˢ Icc 0 1) ×ˢ (extChartAt I α).target) fun _ hp ↦ ⟨mem_univ _, hp.2⟩).congr
        fun p _ ↦ almostComplexInChartAt_comp _ p).continuousOn)
    (fun z _ x _ ↦ hJt z.2 x) he
  have hJc (t : ℝ) (x : M) (v : TangentSpace I x) : c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v ((Jq t).almostComplexStructureAt x v) := by
    obtain ⟨t', ht', heq⟩ := hJp.exists_mem_Ico₀ one_pos t
    rw [heq]
    exact hc' (0, t') ⟨rfl, Ico_subset_Icc_self ht'⟩ x (mem_univ x) v
  obtain ⟨L, hL⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le
    (contMDiff_uncurry_positiveEndHamiltonian (hHq.of_le (by norm_num)))
    (periodic_positiveEndHamiltonian hH) he
  exact hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_positiveEndHamiltonian
    hHq hJq hJt (he.mdifferentiable one_ne_zero) he_inj hc hJc hL hD

omit [I.Boundaryless] in
/-- **The Hamiltonian vector fields of the perturbation are bounded on compact parts of `S`.** Let
`M` be compact and let `H_q` be period-one `C¹` Hamiltonians. On a compact part `D` of
`S = ℂ ∖ {0, 1}`, the pushforwards through a `C¹` map `e : M → F` of the Hamiltonian vector fields
of a component `K(v)` of the pair-of-pants perturbation are bounded, uniformly in the target point.
These are the bounds that
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPantsPerturbation` takes
on its window. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDS : D ⊆ thricePuncturedSphereReal) (v : ℂ) :
    ∃ L, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y v) x)‖ ≤ L :=
  hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD he
    fun _ hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs (hDS hz) x v

end TauCeti.SmoothTwoForm.IsNondegenerate

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- **Floer pairs of pants in a closed manifold converge off finitely many bubbling points.** Let
`ω` be a nondegenerate two-form on a closed manifold `M`, let `K` be the pair-of-pants perturbation
of period-one `C³` Hamiltonians `H_q` with `|H_q| ≤ B_q`, and let `J(z, x)` be structures on the
tangent spaces of `M`, tamed by `ω` over `S = ℂ ∖ {0, 1}` (read in real coordinates), which are `C²`
read in the chart at every point of `M`. Let `e : M → F` be injective and differentiable, let
`D ⊆ S` be compact, and over `D` let the structures be uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and let the pushforwards through `e` of the Hamiltonian
vector fields of the two components of `K` be at most `L`. There is a threshold `δ > 0` with the
following property. Let `uₖ` be `C³` solutions of `(du - X_K)^{0,1} = 0` on `S` for `J(z, u)`,
whose end loops `t ↦ uₖ(φ_q(±R + i t))` converge pointwise to loops `xₖ(q)` as `R → ∞`, with
integrable area density and topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ(q)(t)) dt ≤ A`,
and let `Ω ⊆ D` be open; finiteness of their energy is not assumed. Then there are a
subsequence `φ` and a finite set `Z ⊆ Ω` with `#Z * δ ≤ A + B₀ + B₁ + B_∞` such that, along `φ`,
every disc about a point of `Z` eventually carries energy at least `δ`, the energy densities are
uniformly bounded on every compact subset of `Ω \ Z`, and the solutions converge on `Ω \ Z` to a
continuous map `v`, locally uniformly after applying `e` and pointwise in `M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPantsPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- Each component `z ↦ K_z(w)` of the perturbation is `C³` jointly in `z ∈ S` and the target
  -- point, so its Hamiltonian vector field is `C²` in every chart.
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    he he_inj isOpen_thricePuncturedSphereReal hD hDS hJ
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs 1)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs Complex.I)
    (fun z hz ↦ hJt z (hDS hz)) hc hJc hLs hLt
  refine ⟨δ, hδ, fun Ω u x A hΩ hΩD hu hfl hx hA htop ↦ ?_⟩
  have hΩS : Ω ⊆ thricePuncturedSphereReal := hΩD.trans hDS
  -- The energy densities are integrable, since the solutions have converging end loops and
  -- integrable area densities.
  have hE (k : ℕ) := hω.integrableOn_floerEnergyDensity_pairOfPantsPerturbation hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB ((hu k).of_le (by norm_num)) (hx k) (hA k)
    (J := fun z ↦ J z (u k z)) (fun z hz ↦ hJt z hz _) (hfl k)
  -- The energy over `Ω` is at most the topological energy plus `B₀ + B₁ + B_∞`.
  refine hconv hΩ hΩD (fun k ↦ (hu k).mono hΩS) (fun k z hz ↦ hfl k z (hΩS hz))
    (fun k ↦ (hE k).mono_set hΩS) fun k ↦ ?_
  linarith [htop k, hω.setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB ((hu k).of_le (by norm_num)) (hx k) (hA k)
    (J := fun z ↦ J z (u k z)) (fun z hz ↦ hJt z hz _) (hfl k) hΩS]

/-- **The translated ends of Floer pairs of pants in a closed manifold converge off finitely many
bubbling points.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be a
period-one Hamiltonian which is `C³` on `ℝ × M`, and let `J_q(t, x)` be structures on the tangent
spaces of `M`, tamed by `ω` and `C²` read in the chart at every point of `M`. Let `e : M → F` be
injective and differentiable, with the structures `J_q` uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_q v)` with `c > 0`, and the pushforwards through `e` of the Hamiltonian
vector fields of the end Hamiltonians `H'_q(t)` at most `L`. Fix a compact window
`D ⊆ (max T₀ 0, ∞) × (t₀, t₀ + 1)` of the positive end chart. There is a threshold `δ > 0` with
the following property. Let `Kₖ` be perturbations on `ℂ` equal to `H_q(t) dt` beyond
`T₀` on the end `q`, and `Jₖ(z, x)` structures on the tangent spaces of `M`, `z` read in real
coordinates, with `Jₖ(φ_q(±s, t), x) = J_q(t, x)` on the end `q` beyond `T₀`. Let `uₖ` be `C³`
solutions of `(du - X_{Kₖ})^{0,1} = 0` for `Jₖ(z, u)` with energy at most `E ≥ 0` on open sets
`Uₖ` containing the part `s > max T₀ 0` of the positive end chart, such as Floer pairs of pants on
`S = Uₖ`, let `Rₖ ≥ 0` be heights, and let `Ω ⊆ D` be open. Then there are a subsequence `φ` and a
finite set `Z ⊆ Ω` with `#Z * δ ≤ E` such that, along `φ`, for the translated ends
`vₖ(z) = uₖ(φ'_q(z + (Rₖ, 0)))`, every disc about a point of `Z` eventually carries energy at least
`δ` for the cylindrical datum `H'_q dt`, the energy densities are uniformly bounded on every
compact subset of `Ω \ Z`, and the translated ends converge on `Ω \ Z` to a continuous map `v`,
locally uniformly after applying `e` and pointwise in `M`. The threshold depends only on the end
data, so the perturbations and structures may vary along the sequence away from the end `q`, as
they do along a family. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_comp_positiveEndChart
    (hω : ω.IsNondegenerate) {T₀ : ℝ} {q : Puncture} (hH : Periodic (H q) 1)
    (hHq : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    (hL : ∀ t x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) x)‖ ≤ L)
    {D : Set (ℝ × ℝ)} {t₀ : ℝ} (hD : IsCompact D)
    (hDT : D ⊆ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1)) :
    ∃ δ > 0, ∀ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃Ω : Set (ℝ × ℝ)⦄ ⦃U : ℕ → Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E : ℝ⦄,
      (∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x) →
      IsOpen Ω → Ω ⊆ D → (∀ k, 0 ≤ R k) → (∀ k, IsOpen (U k)) →
      (∀ k (ζ : ℝ × ℝ), max T₀ 0 < ζ.1 → positiveEndChart q ζ ∈ U k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (U k)) →
      (∀ k, ∀ z ∈ U k,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z in U k, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn
            (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (R (φ n), 0))))) (e ∘ v) atTop
            (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z,
            Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_positiveEndHamiltonian hω hHq
      hJq hJt he he_inj hc hJc hL hD
  refine ⟨δ, hδ, fun K J Ω U u R E hKH hJ hΩ hΩD hR hU hUq hu hfl hE0 hE ↦ ?_⟩
  -- The translated ends solve the Floer equation of the end, with energy at most `E`.
  have h (k : ℕ) :=
    contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart_add hω (hKH k) hH
      hHq (hJ k) (C := univ) (fun t x _ ↦ hJt t x) hΩ hΩD hDT (hR k) (hU k) (hUq k) (hu k)
      (hfl k) hE0 (hE k) fun _ _ ↦ mem_univ _
  exact hconv hΩ hΩD (fun k ↦ (h k).1) (fun k ↦ (h k).2.1) (fun k ↦ (h k).2.2.1)
    fun k ↦ (h k).2.2.2

end TauCeti.SmoothTwoForm.IsNondegenerate

namespace TauCeti.Floer

/-- A point at least `T + 2` out along the end `q` lies in the image of an end window under
`y ↦ φ'_q(y + (m, 0))` for some `m ∈ ℕ`. -/
theorem exists_mem_image_positiveEndChart_add {q : Puncture} {z : ℝ × ℝ}
    (hz : equivRealProdCLM.symm z ≠ q.endCenter) {T : ℝ}
    (hT : T + 2 ≤ (positiveEndCoord q z).1) :
    ∃ (m : ℕ) (b : Bool),
      z ∈ (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' endWindow T b := by
  set s := (positiveEndCoord q z).1
  set t := (positiveEndCoord q z).2
  have hzc : positiveEndChart q (s, t) = z := positiveEndChart_positiveEndCoord q hz
  -- Translate `(s, t)` into an end window, using that `φ'_q` has period one in `t`.
  obtain ⟨m, k, b, hy⟩ := exists_sub_mem_endWindow (by linarith : T + 1 < s) t
  have hper : Periodic (fun t ↦ positiveEndChart q (s, t)) 1 := positiveEndChart_add_one q s
  exact ⟨m, b, (s - m, t - k), hy, by simpa [hzc] using hper.sub_int_mul_eq k (x := t)⟩

/-- **Convergence on a window of an end, read on the domain.** Let `g(y) = φ'_q(y + (m, 0))` be the
translated positive end chart of the end `q`, and let `Ω` be an open window whose translate by
`(m, 0)` lies in a band of angular width one beyond `0`. If the readings `fₙ ∘ g` converge locally
uniformly on `Ω \ Z`, then the `fₙ` converge locally uniformly on `g(Ω) \ g(Z)`. -/
theorem exists_tendstoLocallyUniformlyOn_image_positiveEndChart_add {α : Type*}
    [UniformSpace α] {q : Puncture} {m : ℕ} {T t₀ : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hΩT : ∀ z ∈ Ω, z + ((m : ℝ), 0) ∈ Ioi (max T 0) ×ˢ Ioo t₀ (t₀ + 1)) {Z : Finset (ℝ × ℝ)}
    (hZ : ↑Z ⊆ Ω) {f : ℕ → ℝ × ℝ → α} {v : ℝ × ℝ → α}
    (hv : TendstoLocallyUniformlyOn (fun n z ↦ f n (positiveEndChart q (z + ((m : ℝ), 0)))) v
      atTop (Ω \ ↑Z)) :
    ∃ v' : ℝ × ℝ → α, TendstoLocallyUniformlyOn f v' atTop
      ((fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' Ω \
        (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' ↑Z) := by
  have hinj : InjOn (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) Ω :=
    (injOn_positiveEndChart_add q m t₀).mono fun z hz ↦
      mem_prod.2 ⟨mem_univ _, by simpa using Ioo_subset_Ico_self (hΩT z hz).2⟩
  rw [← hinj.image_sdiff_subset hZ]
  exact ⟨_, hv.image_of_isOpenMap (hΩ.sdiff Z.finite_toSet.isClosed)
    ((isOpenMap_positiveEndChart q).comp (Homeomorph.addRight _).isOpenMap)
    (hinj.mono sdiff_subset)⟩

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}

/-- **Energy concentration on a window of an end, read on the domain.** Let `Kₖ` be perturbations
equal to `H_q(t) dt` beyond `T₀` on the end `q`, let `g(y) = φ'_q(y + (m, 0))` be the translated
positive end chart of the end `q`, and let `Ω` be an open window whose translate by `(m, 0)` lies
beyond `max T 0`, for `T ≥ T₀`, in a band of angular width one. Let `uₖ` be differentiable on open
sets `Uₖ` containing the part `s > max T 0` of the positive end chart, such as `S`. If the energy
`δ` of the end readings `uₖ ∘ g` concentrates in every disc about a point of `Z ⊆ Ω`, then every
neighbourhood of a point of `g(Z)` eventually carries energy at least `δ` for the energy measure
of `uₖ` on `Uₖ`. -/
theorem eventually_ofReal_le_withDensity_image_positiveEndChart_add
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {U : ℕ → Set (ℝ × ℝ)} (hU : ∀ k, IsOpen (U k)) {m : ℕ} {T t₀ : ℝ} (hT : T₀ ≤ T)
    (hUq : ∀ k (ζ : ℝ × ℝ), max T 0 < ζ.1 → positiveEndChart q ζ ∈ U k)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) (U k))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hΩT : ∀ z ∈ Ω, z + ((m : ℝ), 0) ∈ Ioi (max T 0) ×ˢ Ioo t₀ (t₀ + 1)) {δ : ℝ} {φ : ℕ → ℕ}
    {Z : Finset (ℝ × ℝ)}
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
      (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ u (φ n) (positiveEndChart q (z + ((m : ℝ), 0)))) y) :
    ∀ z ∈ (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' ↑Z, ∀ N ∈ 𝓝 z,
      ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ (volume.restrict (U (φ n))).withDensity
        (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y)) N := by
  set g : ℝ × ℝ → ℝ × ℝ := fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))
  have hg : Continuous g :=
    (contDiff_positiveEndChart q 0).continuous.comp (continuous_id.add continuous_const)
  have hgo : IsOpenMap g := (isOpenMap_positiveEndChart q).comp (Homeomorph.addRight _).isOpenMap
  rintro _ ⟨z, hz, rfl⟩ N hN
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds hN)
  filter_upwards [hconc z hz ε hε] with n hn
  -- The image of the disc is open, so measurable, and lies in `U ∩ N`.
  have hs : MeasurableSet (ball z ε ∩ Ω) := measurableSet_ball.inter hΩ.measurableSet
  have hgsS : g '' (ball z ε ∩ Ω) ⊆ U (φ n) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hUq _ _ (hΩT y hy.2).1
  refine TauCeti.MeasureTheory.le_withDensity_of_le_setLIntegral
    (hgo _ (isOpen_ball.inter hΩ)).measurableSet hgsS
    (image_subset_iff.2 (inter_subset_left.trans hεN)) ?_
  rw [← SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen q
    (T₀ := T) (fun w x hw ↦ hKH (φ n) w x (hT.trans hw)) hH hHd (hU _)
    (hu _) (le_max_left T 0) (hUq _) m hs fun y hy ↦ hΩT y hy.2]
  exact (ENNReal.ofReal_le_ofReal hn).trans
    TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal

/-- **Bounds on the energy densities on a window of an end, read on the domain.** Let `Kₖ` be
perturbations equal to `H_q(t) dt` beyond `T₀` on the end `q`, let `g(y) = φ'_q(y + (m, 0))` be the
translated positive end chart of the end `q`, and let `Ω` be an open window whose translate by
`(m, 0)` lies beyond `max T 0`, for `T ≥ T₀`, in a band of angular width one. Let `uₖ` be
differentiable on open sets `Uₖ` containing the part `s > max T 0` of the positive end chart, such
as `S`. If along `φ` the energy densities of the end readings `uₖ ∘ g` are uniformly bounded on
every compact subset of `Ω \ Z`, then the energy densities of the `uₖ` are uniformly bounded near
every point of `g(Ω) \ g(Z)`, since the energy density of `uₖ ∘ g` is that of `uₖ` times the
Jacobian of `g`. -/
theorem exists_mem_nhds_forall_floerEnergyDensity_le_image_positiveEndChart_add
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {U : ℕ → Set (ℝ × ℝ)} (hU : ∀ k, IsOpen (U k)) {m : ℕ} {T t₀ : ℝ} (hT : T₀ ≤ T)
    (hUq : ∀ k (ζ : ℝ × ℝ), max T 0 < ζ.1 → positiveEndChart q ζ ∈ U k)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) (U k))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hΩT : ∀ z ∈ Ω, z + ((m : ℝ), 0) ∈ Ioi (max T 0) ×ˢ Ioo t₀ (t₀ + 1)) {φ : ℕ → ℕ}
    {Z : Finset (ℝ × ℝ)}
    (hbd : ∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
      (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ u (φ n) (positiveEndChart q (z + ((m : ℝ), 0)))) y ≤ A) :
    ∀ y ∈ (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' Ω \
        (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' ↑Z, ∃ N ∈ 𝓝 y, ∃ A,
      ∀ᶠ n in atTop, ∀ x ∈ N, ω.floerEnergyDensity
        (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) x ≤ A := by
  rintro _ ⟨⟨ζ, hζ, rfl⟩, hζZ⟩
  -- The Jacobian of the translated end chart is a continuous positive weight.
  have hdet : Continuous fun y : ℝ × ℝ ↦ (fderiv ℝ (positiveEndChart q) (y + ((m : ℝ), 0))).det :=
    ContinuousLinearMap.continuous_det.comp
      (((contDiff_positiveEndChart q 1).continuous_fderiv one_ne_zero).comp
        (continuous_id.add continuous_const))
  refine forall_mem_image_exists_mem_nhds_eventually_forall_le_of_isCompact_mul
    (hΩ.sdiff Z.finite_toSet.isClosed)
    ((isOpenMap_positiveEndChart q).comp (Homeomorph.addRight ((m : ℝ), (0 : ℝ))).isOpenMap)
    hdet.continuousOn (fun y _ ↦ det_fderiv_positiveEndChart_pos q _) (fun C hC hCΩ ↦ ?_) _
    ⟨ζ, ⟨hζ, fun h ↦ hζZ ⟨ζ, h, rfl⟩⟩, rfl⟩
  obtain ⟨A, hA⟩ := hbd C hC hCΩ
  refine ⟨A, .of_forall fun n y hy ↦ ?_⟩
  have hyΩ := hΩT y (hCΩ hy).1
  have hyU : positiveEndChart q (y + ((m : ℝ), 0)) ∈ U (φ n) := hUq _ _ hyΩ.1
  -- The energy density of the end reading is the Jacobian times that of `u`.
  have h := SmoothTwoForm.floerEnergyDensity_comp_positiveEndChart (ω := ω) (T₀ := T)
    (fun w x hw ↦ hKH (φ n) w x (hT.trans hw)) hH hHd (u := u (φ n))
    ((le_max_left _ _).trans hyΩ.1.le) ((hu _ _ hyU).mdifferentiableAt ((hU _).mem_nhds hyU))
  rw [← ω.floerEnergyDensity_cylindrical_comp_add_right] at h
  exact h ▸ hA n y hy

end TauCeti.SmoothTwoForm
