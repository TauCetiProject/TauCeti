/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Bubble.Tree
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.LimitOrbit
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.Separation.Basic

/-!
# Solutions of the associativity family converge to a broken configuration

The associativity of the pair-of-pants product compares the two compositions `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
input ends at the moving punctures `c τ i = associativityCenter f τ i`, of scales
`a τ i = associativityScale f τ i`, for the plumbing factor `f = e^{-2πL} / 4`, and output end at
`∞`. Let `uₖ` be smooth solutions of the family in a closed manifold `M`, for a fixed neck length
`L > 4`, parameters `τₖ` in a compact window `C` and structures `J_{τₖ}` which are cylindrical on
the ends with end structures independent of the parameter, of bounded topological energy, whose
loops along each input end `i` all converge to the same one-periodic orbit `x_i` of `H_i` and along
the output end to the same one-periodic orbit `x_∞` of `Hout`. This file assembles the multi-level
breaking limit of such solutions (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_strictMono_levels_and_tendsto_associativityPerturbation`). Along one
subsequence:

* the parameters converge to some `τ₀ ∈ C`, and the solutions converge, off a finite set `Z` of
  bubbling points of the plane minus the punctures of `τ₀`, to a `C³` solution `v` of the Floer
  equation of `K_{τ₀}` and `J_{τ₀}` on the whole plane minus the punctures, whose loops converge
  along each end to an orbit; the limit found off `Z`
  (`exists_pos_forall_mem_periodicSolutions_tendstoUniformly_atTop_subseq_associativityPerturbation`
  in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.LimitOrbit`) extends
  across `Z` by the removal of singularities
  (`exists_contMDiffOn_limit_of_finite_energy_of_finite`);
* along each of the four ends the solutions break into a chain of Floer cylinders of the end data,
  from an orbit `γ 0` to the common end orbit of the solutions, sphere bubbles being allowed at the
  bubbling points of the levels
  (`exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation`);
* each chain starts at the end orbit of `v`: the loops of `v` along the end converge to `γ 0`.

The input end `i` is read through its end lift `z ↦ c τ i + a τ i φ₀(z)`, and the output end
through `(s, t) ↦ φ_∞(-s, -t)`, in which `s → ∞` along the end; there the end data are the reversed
Hamiltonian `-Hout(-t)` and the structures `J_∞(-t)`, and the orbit `x_∞` is read as
`t ↦ x_∞(-t)`.

The chain theorem says that its first orbit is the end orbit of every limit of the solutions along
the end. On the output end, `v` is such a limit, since the solutions converge to `v` pointwise off
`Z` and the punctures of `τ₀`, and the end leaves the finite set `Z`. On an input end the end lift
moves with the parameter: the points `c τₖ i + a τₖ i φ₀(s)` converge to `c τ₀ i + a τ₀ i φ₀(s)`,
which for large `s` lies off `Z` and the punctures of `τ₀`, so the locally uniform convergence
there and the continuity of `v` give the limit at these points.

Nondegeneracy is assumed for the orbits of every `H_i` and of `Hout`, which the whole-end
convergence of the limit uses, and for those of `-Hout(-t)`, which the chain along the output end
uses. The end structures are not assumed separately: their regularity, tameness and periodicity
follow from those of the family along one circle of each end.

**Bubble trees.** The chains of levels survive every further subsequence and start at the end
orbit of every limit off the bubbling points. So they can be extracted first, and the limit on the
domain taken afterwards from any compactness theorem for the family. Taking it from Gromov–Floer
compactness with a bubble tree at every bubbling point
(`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_associativityPerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Bubble.Tree`) gives the
broken limit together with the masses of the bubbling points and a bubble tree of spheres at each
of them, for the structure frozen at the limit parameter and the bubbling point, all along one
subsequence
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_associativityPerturbation`).
This needs the structures `J_τ` tamed, and uniformly tame, at all pairs of `W` off the punctures
rather than only at the parameters of `C`, since the rescalings at a bubbling point read the data
at parameters near the limit, and every frozen structure smooth.

The levels carry bubble trees too. Their chains are extracted with the masses of the bubbling points
of every level and a bubble tree at each of them
(`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_associativityPerturbation`,
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Levels`), for the end
structures frozen at the bubbling point, `J_i(t)` on the input end `i` and `J_∞(-t)` on the output
end. These are smooth almost complex structures, being frozen structures of the family far out on
the ends. So the same subsequence carries the limit on the domain with its trees and the chains of
levels with theirs: one broken configuration with a bubble tree at every bubbling point, of the
limit and of every level.

The energy carried by the necks between the limit and its levels and inside the trees, and the
long-neck ends `L → ∞` of the family, are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_exists_strictMono_levels_and_tendsto_associativityPerturbation`: solutions of
  the associativity family converge to a broken configuration.
* `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_associativityPerturbation`: they
  converge to a broken configuration with a bubble tree at every bubbling point of the limit and of
  every level.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 4.6 and the proof of Theorem 5.3.1, on bubble trees.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ}
  {Hout G G' : ℝ → M → ℝ} {L : ℝ} {e : M → F}

/-- Far out on the output end of the associativity family, beyond the height `0`, the points
`φ_∞(-s, t)` lie off the punctures of every parameter `τ`: this is
`equivRealProdCLM_symm_positiveEndChart_inf_ne_associativityCenter` read in the chart
`(s, t) ↦ φ_∞(-s, t)` of the output end. -/
private theorem endChart_inf_mem_associativity (hL : 0 ≤ L) (τ s t : ℝ) (hs : 0 < s) :
    endChart .inf (-s, t) ∈
      movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) := fun j ↦ by
  simpa only [positiveEndChart_inf, neg_neg] using
    equivRealProdCLM_symm_positiveEndChart_inf_ne_associativityCenter (ζ := (s, -t)) hL τ hs.le j

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- The end structures `J_i(t)` and `J_∞(t)` of a family `J_τ` of structures over a window `C` of
parameters of the associativity family, equal beyond `T₀` to `J_i(t)` on the end lift
`z ↦ c τ i + a τ i φ₀(z)` of every input end `i` and to `J_∞(t)` on the output end read through
`(s, t) ↦ φ_∞(-s, t)`, are those of `J_{τ₁}`, for any `τ₁ ∈ C`, along one circle of each end. So
the end structures are `C³` in the charts of `M` when the family is `C³` jointly in `(τ, z)` near
the parameters and the points off the punctures, they are tamed by `ω` when the family is off the
punctures, and they have period one. -/
private theorem contDiffOn_and_tames_and_periodic_associativity (hω : ω.IsNondegenerate)
    (hL : 0 ≤ L) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ}
    (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∀ x, (hω.symplecticFormAt x).Tames (J τ z x))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    {τ₁ : ℝ} (hτ₁ : τ₁ ∈ C) :
    (∀ i α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jin i))
      (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ i t x, (hω.symplecticFormAt x).Tames (Jin i t x)) ∧ (∀ i, Periodic (Jin i) 1) ∧
      (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jout) (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) ∧ Periodic Jout 1 := by
  set S := {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₁ i}
  have hJ₁ (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α (J τ₁))
      (S ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_of_uncurry (p := τ₁) (hJ α) fun w hw ↦
      ⟨hCW τ₁ hτ₁ _ hw.1, hw.2⟩
  -- Structures read along a periodic `C³` circle `g` in `S` are `C³`, tame and periodic.
  have hcirc {g : ℝ → ℝ × ℝ} (hg : ContDiff ℝ 3 g) (hgS : ∀ t, g t ∈ S)
      (hg₁ : ∀ t, g (t + 1) = g t) {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
      (hJg : ∀ t x, J τ₁ (g t) x = Jq t x) :
      (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target)) ∧
        (∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) ∧ Periodic Jq 1 :=
    ⟨fun α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (J := fun (_ : ℝ) ↦ Jq) (p := 0)
        (contDiffOn_almostComplexInChartAt_of_contDiff_comp hJ₁ hg hgS hJg α)
        fun w hw ↦ ⟨mem_univ _, hw.2⟩,
      fun t x ↦ hJg t x ▸ hJt τ₁ hτ₁ _ (hgS t) x,
      fun t ↦ funext fun x ↦ by rw [← hJg, ← hJg, hg₁]⟩
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) hL τ₁
  -- The circle at the height `max T₀ 1` of the input end `i`.
  have hin (i : Fin 3) := hcirc (g := fun t ↦ realChart (fun z ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₁ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ₁ i * zero.cylindricalEndLift z)
      (max T₀ 1, t))
    ((TauCeti.Complex.contDiff_realChart (by fun_prop)).comp
      (contDiff_const.prodMk contDiff_id))
    (fun t ↦ equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
      (lt_max_of_lt_right one_pos))
    (fun t ↦ by rw [← realChart_add_mul_endChart_zero, ← realChart_add_mul_endChart_zero,
      endChart_add_one])
    fun t x ↦ hJe τ₁ hτ₁ i _ t x (le_max_left T₀ 1)
  -- The circle at the height `max T₀ 1` of the output end.
  have hout := hcirc (g := fun t ↦ endChart .inf (-max T₀ 1, t))
    ((contDiff_endChart inf 3).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ endChart_inf_mem_associativity hL τ₁ _ t (lt_max_of_lt_right one_pos))
    (fun t ↦ endChart_add_one _ _ t) fun t x ↦ hJe' τ₁ hτ₁ _ t x (le_max_left T₀ 1)
  exact ⟨fun i ↦ (hin i).1, fun i ↦ (hin i).2.1, fun i ↦ (hin i).2.2, hout⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The end structures `J_i(t)` and `J_∞(t)` of a family `J_τ` of structures over a window `C` of
parameters of the associativity family, equal beyond `T₀` to `J_i(t)` on the end lift
`z ↦ c τ i + a τ i φ₀(z)` of every input end `i` and to `J_∞(t)` on the output end read through
`(s, t) ↦ φ_∞(-s, t)`, are smooth almost complex structures when the frozen structures
`J_τ(z, ·)`, `τ ∈ C`, `z` off the punctures of `τ`, are: each is the structure of `J_{τ₁}`, for any
`τ₁ ∈ C`, at a point far out on its end. -/
private theorem exists_smoothAlmostComplexStructure_eq_associativity (hL : 0 ≤ L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {C : Set ℝ}
    (hJ₀ : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J τ z x v = J₀ x v)
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    {τ₁ : ℝ} (hτ₁ : τ₁ ∈ C) :
    (∀ i t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jin i t x v = J₀ x v) ∧
      ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jout t x v = J₀ x v := by
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) hL τ₁
  refine ⟨fun i t ↦ ?_, fun t ↦ ?_⟩
  · -- The point at the height `max T₀ 1` of the input end `i` lies off the punctures.
    obtain ⟨J₀, hJ₀'⟩ := hJ₀ τ₁ hτ₁ _ (equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne
      hsep (ha i) (ζ := (max T₀ 1, t)) (lt_max_of_lt_right one_pos))
    exact ⟨J₀, fun x v ↦ by rw [← hJe τ₁ hτ₁ i _ t x (le_max_left T₀ 1)]; exact hJ₀' x v⟩
  · -- So does the point at the height `max T₀ 1` of the output end.
    obtain ⟨J₀, hJ₀'⟩ :=
      hJ₀ τ₁ hτ₁ _ (endChart_inf_mem_associativity hL τ₁ _ t (lt_max_of_lt_right one_pos))
    exact ⟨J₀, fun x v ↦ by rw [← hJe' τ₁ hτ₁ _ t x (le_max_left T₀ 1)]; exact hJ₀' x v⟩

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The energy of a member of the associativity family with converging end loops.** Let `u` be a
`C¹` solution of the Floer equation of `K_τ`, `L > 4`, off the punctures of `τ`, for structures
tamed by `ω`, with `|H_i| ≤ B_i`, `|Hout| ≤ Bout`, `|G| ≤ BG` and `|G'| ≤ BG'`, whose loops
converge pointwise along each input end `i` to a loop `x_i` and along the output end to a loop
`x_∞`, whose symplectic area density is integrable, and whose topological energy
`∫ u^*ω + ∑ i, ∫₀¹ H_i(t, x_i(t)) dt - ∫₀¹ Hout(t, x_∞(t)) dt` is at most `A`. Then its Floer energy
is at most `A + ∑ i, B i + Bout + 2 (BG + BG')`, which is nonnegative, and its ends converge at
`t = 0`, after applying a continuous `e`, in the form of the chain theorem
`exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation`: to `x_i(0)` along
the end lift of the input end `i`, and to `x_∞(0)` along `s ↦ φ_∞(-s, 0)`. -/
private theorem zero_le_and_lintegral_le_and_tendsto_associativity (hω : ω.IsNondegenerate)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) {τ : ℝ}
    {B : Fin 3 → ℝ} {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hfl : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap)
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {A : ℝ} (htop : (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) ≤ A)
    (he : Continuous e) :
    0 ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
      ∫⁻ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
            Complex.I) u z) ≤ ENNReal.ofReal (A + (∑ i, B i + Bout + 2 * (BG + BG'))) ∧
      (∀ i, Tendsto (fun s ↦ e (u (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
            (s, 0)))) atTop (𝓝 (e (x i 0)))) ∧
      Tendsto (fun s ↦ e (u (endChart .inf (-(s, 0))))) atTop (𝓝 (e (xout 0))) := by
  have hS : MeasurableSet {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} :=
    (isOpen_forall_ne equivRealProdCLM.symm.continuous).measurableSet
  have h0 (z : ℝ × ℝ) (hz : z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :=
    floerEnergyDensity_nonneg hω (hJt z hz _) (hfl z hz)
  -- The energy density is integrable, and the energy identity bounds the energy.
  have hint := hω.integrableOn_floerEnergyDensity_associativityPerturbation hH hHs hHout hHouts hG
    hGs hG' hG's hL τ hB hBout hBG hBG' hu h0 harea
  have hle := (abs_le.1 (hω.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le hH
    hHs hHout hHouts hG hGs hG' hG's hL τ hB hBout hBG hBG' hu hx hxout hint harea)).2
  rw [sub_sub, sub_le_iff_le_add] at hle
  have hE := (hle.trans (add_le_add le_rfl htop)).trans_eq (add_comm _ _)
  refine ⟨(setIntegral_nonneg hS h0).trans hE, ?_, fun i ↦ ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hS h0)]
    exact ENNReal.ofReal_le_ofReal hE
  · simpa only [TauCeti.Complex.realChart_mk, Function.comp_def] using
      (he.tendsto _).comp (hx i 0)
  · simpa only [Prod.neg_mk, neg_zero, endChart_mk, Function.comp_def] using
      (he.tendsto _).comp (hxout 0)

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The energy bound and end loops of a sequence of members of the associativity family.** Let
`uₖ` be solutions as in `zero_le_and_lintegral_le_and_tendsto_associativity` at parameters `τₖ`,
whose loops converge along each input end `i` to the same loop `x_i` and along the output end to
the same one-periodic orbit `x_∞` of `Hout`. Then `A + ∑ i, B i + Bout + 2 (BG + BG')` is
nonnegative and bounds the Floer energy of every `uₖ`, the orbit `t ↦ x_∞(-t)` is one of the
reversed Hamiltonian `-Hout(-t)`, and the ends of every `uₖ` converge at `t = 0`, after applying a
continuous `e`, to `x_i(0)` along the end lift of the input end `i` and to `x_∞(-0)` along
`s ↦ φ_∞(-s, 0)`. These are the hypotheses on the sequence of the chain theorems
`exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation` and
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_associativityPerturbation`. -/
private theorem zero_le_and_forall_lintegral_le_and_tendsto_associativity
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) {τ : ℕ → ℝ}
    {B : Fin 3 → ℝ} {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) {z : ℝ × ℝ | ∀ i,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i})
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
      ∀ x, (hω.symplecticFormAt x).Tames (J (τ k) z x))
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hxouto : xout ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1)
    (hx : ∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i})
    {A : ℝ} (htop : ∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) ≤ A)
    (he : Continuous e) :
    0 ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z) ≤ ENNReal.ofReal (A + (∑ i, B i + Bout + 2 * (BG + BG')))) ∧
      (fun t ↦ xout (-t)) ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 ∧
      (∀ i k, Tendsto (fun s ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
            (s, 0)))) atTop (𝓝 (e (x i 0)))) ∧
      ∀ k, Tendsto (fun s ↦ e (u k (endChart .inf (-(s, 0))))) atTop (𝓝 (e (xout (-0)))) := by
  have hen (k : ℕ) := zero_le_and_lintegral_le_and_tendsto_associativity hω hH hHs hHout hHouts hG
    hGs hG' hG's hL hB hBout hBG hBG' (hu k) (hJt k) (hfl k) (hx k) (hxout k) (harea k) (htop k) he
  exact ⟨(hen 0).1, fun k ↦ (hen k).2.1,
    (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω fun t y ↦ -Hout (-t) y).2
      (by simpa only [neg_neg] using hxouto),
    fun i k ↦ (hen k).2.2.1 i, fun k ↦ by simpa only [neg_zero] using (hen k).2.2.2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- `tendstoUniformly_and_tendsto_movingEndChart_of_forall_eq_associativity` with the input end `i`
read through its end lift `realChart (z ↦ c τ i + a τ i φ₀(z))`, the form in which the chain
theorems of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Levels` state
the chain along it: the chain along the input end `i` starts at the end orbit of the limit. -/
private theorem tendstoUniformly_and_tendsto_realChart_of_forall_eq_associativity (hL : 0 ≤ L)
    (he : Continuous e) {τ : ℕ → ℝ} {τ₀ : ℝ} (hτ : Tendsto τ atTop (𝓝 τ₀))
    {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    (hZ : ↑Z ⊆ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀))
    (hv : ContinuousOn v
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) \ ↑Z))
    (i : Fin 3)
    (hend : ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      TendstoUniformly (fun s t ↦ e (v (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
            (s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
            (s, t))) atTop (𝓝 (y t)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ n) i * zero.cylindricalEndLift z)
            (s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
      ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
      Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ₀ = x) :
    TendstoUniformly (fun s t ↦ e (v (realChart (fun z ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
          (s, t)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
            (s, t))) atTop (𝓝 (γ₀ t)) := by
  simpa only [movingEndChart_some] using
    tendstoUniformly_and_tendsto_movingEndChart_of_forall_eq_associativity hL he hτ hZ hv hconv i
      (by simpa only [movingEndChart_some] using hend)
      fun g hg ↦ hbase (by simpa only [movingEndChart_some] using hg)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- **At most `A / δ` bubbling points.** Let `v` solve the Floer equation of `K_τ` off the punctures
of `τ` and a finite set `Z`, for structures tamed by `ω`, and let the points of `Z` carry masses
`m z ≥ δ` whose sum with the energy of `v` there is at most `A`. Then `#Z * δ ≤ A`, since the energy
of `v` is nonnegative. -/
private theorem card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le_associativity
    (hω : ω.IsNondegenerate) {τ : ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hvfl : ∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
            Complex.I) v y).toLinearMap)
    {m : ℝ × ℝ → ℝ} {δ A : ℝ} (hδm : ∀ z ∈ Z, δ ≤ m z)
    (hmE : (∫ y in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z, ω.floerEnergyDensity
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
        Complex.I) v y) + ∑ z ∈ Z, m z ≤ A) :
    Z.card * δ ≤ A := by
  have h0 := setIntegral_nonneg (μ := volume)
    ((isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff
      Z.finite_toSet.isClosed).measurableSet fun y hy ↦
        floerEnergyDensity_nonneg hω (hJt y hy.1 _) (hvfl y hy)
  have hsum := Finset.card_nsmul_le_sum Z m δ hδm
  rw [nsmul_eq_mul] at hsum
  linarith

section BrokenLimit

variable (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry G')) {B : Fin 3 → ℝ}
    {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG : ∀ t x, |G t x| ≤ BG) (hBG' : ∀ t x, |G' t x| ≤ BG') (hL : 4 < L) {C : Set ℝ}
    (hC : IsCompact C) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∀ x, (hω.symplecticFormAt x).Tames (J τ z x))
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ i, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (y 0))
    (hndout : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hout t)) 0 1) (y 0))
    (hndout' : ∀ y ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -Hout (-t) x)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -Hout (-t) x)) 0 1) (y 0))

include hω hH hHs hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ hJt hJc hJe hJe'
  he he_inj hde hnd hndout hndout'

omit hB hBout hBG hBG' hC hW hJc hndout' in
/-- **The limit of the associativity family extends over its bubbling points and converges along
each end.** Let `J_τ` be structures over a window `C` as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_associativityPerturbation`, let `τ₀ ∈ C`,
and let `J_{τ₀}` be uniformly tame with respect to `e` over compact sets off the punctures of `τ₀`.
Let `v` be a `C¹` solution of the Floer equation of `K_{τ₀}` and `J_{τ₀}` off the punctures and a
finite set `Z`, of integrable energy density, and the limit there of maps `u n`, with masses `m z`
at the points of `Z`, the limits of energies `g z ε` near `z`. Then the `u n` converge off `Z` to a
`C³` solution `v'` off the punctures, of integrable energy density, with the same masses and the
same energy bound, whose loops along the ends converge to one-periodic orbits of `H_i` and `Hout`.
-/
private theorem exists_contMDiffOn_limit_and_tendsto_associativity {τ₀ : ℝ} (hτ₀ : τ₀ ∈ C)
    {S : Set (ℝ × ℝ)}
    (hS : S = movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀))
    {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKs : Ks = fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
    (hKt : Kt = fun z x ↦
      associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x Complex.I)
    (hJc₀ : ∀ Q ⊆ S, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J τ₀ z x v))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {u : ℕ → ℝ × ℝ → M} {g : ℝ × ℝ → ℝ → ℕ → ℝ}
    {m : ℝ × ℝ → ℝ} {E₀ : ℝ}
    (hZ : ↑Z ⊆ S) (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (S \ ↑Z))
    (hvfl : ∀ y ∈ S \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J τ₀ y (v y)) (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (S \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop (S \ ↑Z))
    (hpt : ∀ z ∈ S \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (g z ε) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y)))
    (hmE : (∫ y in S \ ↑Z, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀) :
    ∃ v' : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v' S ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v') atTop (S \ ↑Z) ∧
      (∀ z ∈ S \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v' z))) ∧
      (∀ y ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J τ₀ y (v' y)) (ω.perturbedMFDeriv Ks Kt v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt v') S ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (g z ε) atTop
        (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt v' y))) ∧
      (∫ y in S, ω.floerEnergyDensity Ks Kt v' y) + ∑ z ∈ Z, m z ≤ E₀ ∧
      (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
        TendstoUniformly (fun s t ↦ e (v' (realChart (fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
              zero.cylindricalEndLift z) (s, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun s ↦ v' (realChart (fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
              zero.cylindricalEndLift z) (s, t))) atTop (𝓝 (y t))) ∧
      ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
        TendstoUniformly (fun s t ↦ e (v' (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun s ↦ v' (endChart .inf (-s, t))) atTop (𝓝 (y t)) := by
  subst hS hKs hKt
  have := T2Space.of_injective_continuous he_inj he.continuous
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry (p := τ₀)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_associativityPerturbation (n := 3) hH hHs hHout
      hHouts hG hGs hG' hG's hL w α) (S := movingEndsDomain
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) ×ˢ (extChartAt I α).target)
    fun _ h ↦ h
  have hJ₀ (α : M) := contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) (p := τ₀) (S :=
    movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) ×ˢ
      (extChartAt I α).target) fun q hq ↦ ⟨hCW τ₀ hτ₀ _ hq.1, hq.2⟩
  obtain ⟨v', -, hv', hconv', hpt', hv'fl, hint', hm', hmE'⟩ :=
    hω.exists_contMDiffOn_limit_of_finite_energy_of_finite (ℓ := 3) le_rfl
      (isOpen_forall_ne equivRealProdCLM.symm.continuous) hJ₀ (hX 1) (hX Complex.I)
      (hJt τ₀ hτ₀) hZ hv hvfl hint hconv hpt hm hmE
  exact ⟨v', hv', hconv', hpt', hv'fl, hint', hm', hmE',
    exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_associativityPerturbation hω hH
      hHs hHout hHouts hnd hndout (by linarith) τ₀ (Z := Z)
      (fun α ↦ (hJ₀ α).mono (prod_mono sdiff_subset subset_rfl)) (hJe τ₀ hτ₀) (hJe' τ₀ hτ₀)
      (fun Q hQ ↦ hJc₀ Q (hQ.trans sdiff_subset)) he he_inj hde
      ((hv'.mono sdiff_subset).of_le (by norm_num)) (fun y hy ↦ hv'fl y hy.1)
      (hint'.mono_set sdiff_subset)⟩

omit hC hW hJc hndout in
/-- **The chains of levels along the ends, attached to every limit.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_and_tendsto_associativityPerturbation`, without the
compactness of `C`, the openness of `W`, the uniform tameness of the structures and the
nondegeneracy of the orbits of `Hout`, there are constants `δ_i, ℓ_i, κ_i > 0` for the input end `i`
and `δ', ℓ', κ' > 0` for the output end, and every sequence of solutions as there has a subsequence
`φ` along which the solutions break into chains of levels along the four ends. These chains survive
every further subsequence `ψ`, and each of them starts at the end orbit of every limit `v` of
`u ∘ φ ∘ ψ` off the punctures of the limit parameter and a finite set `Z`, provided the loops of `v`
along that end converge to a one-periodic orbit. So the levels can be extracted before the limit on
the domain, whatever compactness theorem then gives that limit. -/
private theorem exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_associativity :
    ∃ δ ℓ κ : Fin 3 → ℝ, (∀ i, 0 < δ i ∧ 0 < ℓ i ∧ 0 < κ i) ∧
      ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Fin 3 → ℝ → M⦄ ⦃xout : ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ i,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ i, x i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) →
      xout ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1 →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ ⦃τ₀ : ℝ⦄,
        Tendsto (fun n ↦ τ (φ (ψ n))) atTop (𝓝 τ₀) → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄,
        ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} →
        ContinuousOn v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) →
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ (ψ n))) (e ∘ v) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) →
        (∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          Tendsto (fun n ↦ u (φ (ψ n)) z) atTop (𝓝 (v z))) →
        (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
          TendstoUniformly (fun s t ↦ e (v (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                zero.cylindricalEndLift z) (s, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                zero.cylindricalEndLift z) (s, t))) atTop (𝓝 (y t))) →
        (∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (endChart .inf (-s, t))) atTop (𝓝 (y t))) →
        (∀ i, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
          (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
          (∀ i' n, ENNReal.ofReal (δ i) ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ i) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) z)) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
            ∫⁻ z in Ioo s (s + ℓ i) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))) i +
                    associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))) i *
                      zero.cylindricalEndLift w) z)) z) < ENNReal.ofReal (δ i)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x i ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
            (∀ i', (Zq i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i').card * κ i ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i') ∧ (∀ s t, w i' (s, t + 1) = w i' (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))) i +
                    associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))) i *
                      zero.cylindricalEndLift w) (z + (σ i' n, 0))))
                (e ∘ w i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i'} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin i y.2 (w i' y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (w i') y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (w i'))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                (w i') y ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              TendstoUniformly (fun s t ↦ e (w i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i' (s, t))) (e ∘ γ i'.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (realChart (fun z ↦
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                  zero.cylindricalEndLift z) (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                  zero.cylindricalEndLift z) (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ xout (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ' ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart .inf (-(z + (σ i n, 0)))))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (w i) y ≤
                  A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart .inf (-(s, t))))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart .inf (-(s, t)))) atTop (𝓝 (γ 0 t)) := by
  -- With no parameter there is no solution; else the end structures are those of some `J_{τ₁}`.
  rcases C.eq_empty_or_nonempty with rfl | ⟨τ₁, hτ₁⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨one_pos, one_pos, one_pos⟩, 1, one_pos, 1,
      one_pos, 1, one_pos, fun τ _ _ _ _ hτC ↦ absurd (hτC 0) (notMem_empty _)⟩
  obtain ⟨hJin, hJint, hJinp, hJout, hJoutt, hJoutp⟩ :=
    contDiffOn_and_tames_and_periodic_associativity hω (by linarith) hCW hJ hJt hJe hJe' hτ₁
  -- The chains of levels along the four ends.
  obtain ⟨δ, ℓ, κ, hpos, δ', hδ', ℓ', hℓ', κ', hκ', hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation (G := G)
      (G' := G') hH hHs hJin hJint hJinp hHout hHouts hJout hJoutt hJoutp he he_inj hde hnd
      hndout'
  refine ⟨δ, ℓ, κ, hpos, δ', hδ', ℓ', hℓ', κ', hκ',
    fun τ u x xout A hτC hu hfl hxo hxouto hx hxout harea htop ↦ ?_⟩
  -- Each solution's energy bound and end loops, and the output orbit run backwards, for the
  -- chains.
  obtain ⟨hE0, hE, hxouto', hxe, hxoute⟩ :=
    zero_le_and_forall_lintegral_le_and_tendsto_associativity hω hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL hB hBout hBG hBG'
      (fun k ↦ (hu k).of_le (by norm_cast)) (fun k ↦ hJt _ (hτC k)) hfl hxouto hx hxout harea
      htop he.continuous
  obtain ⟨φ, hφ, hin, hout⟩ := hlev (L := fun _ ↦ L) (τ := τ) (u := u) (J := fun k ↦ J (τ k))
    (fun _ ↦ by linarith) (fun i k ↦ hJe (τ k) (hτC k) i) (fun k ↦ hJe' (τ k) (hτC k)) hu hfl
    hE0 hE hxo hxouto' hxe hxoute
  -- Each chain starts at the end orbit of the limit `v`.
  refine ⟨φ, hφ, fun ψ hψ τ₀ hτψ Z v hZ hv hconv hpt hendin hendout ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · obtain ⟨mi, σ, hσ, hσtop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hin i hψ
    exact ⟨mi, σ, hσ, hσtop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_realChart_of_forall_eq_associativity (by linarith)
        he.continuous hτψ hZ hv hconv i (hendin i) fun g hg ↦ hbase strictMono_id hg⟩
  · obtain ⟨mo, σ, hσ, hσtop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hout hψ
    exact ⟨mo, σ, hσ, hσtop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_inf_of_forall_eq he.continuous hpt
        (endChart_inf_mem_associativity (by linarith) τ₀) hendout
        fun g hg y hy hgy ↦ hbase strictMono_id hg hy hgy⟩

/-- **Solutions of the associativity family converge to a broken configuration.** Let `ω` be a
nondegenerate two-form on a closed smooth manifold `M`, let the Hamiltonians `H_i` and `Hout` be
`C⁴`, of period one and bounded by `B_i` and `Bout`, with every one-periodic orbit of every `H_i`,
of `Hout` and of the reversed Hamiltonian `-Hout(-t)` nondegenerate, let the neck Hamiltonians `G`
and `G'` be `C⁴`, of period one and bounded by `BG` and `BG'`, and let
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` be the associativity family for a
neck length `L > 4`. Let `J_τ(z, x)` be structures on the tangent spaces of `M` for parameters `τ`
in a compact window `C`, `C³` in the charts of `M` jointly in `(τ, z)` on an open set `W` containing
the pairs of a parameter of `C` and a point off its punctures, tamed by `ω` off the punctures,
uniformly with respect to `e` over compact sets of such pairs, and equal beyond `T₀` to structures
independent of `τ`: to `J_i(t)` on the end lift `z ↦ c τ i + a τ i φ₀(z)` of every input end `i`,
and to `J_∞(t)` on the output end read through `(s, t) ↦ φ_∞(-s, t)`. Let `e : M → F` be an
injective `C¹` map with injective differential into a finite-dimensional normed space. Then there
are a threshold `δ₀ > 0`, constants `δ_i, ℓ_i, κ_i > 0` for the input end `i` and `δ', ℓ', κ' > 0`
for the output end with the following property.

Let `uₖ` be smooth solutions of the Floer equation of `K_{τₖ}` for `J_{τₖ}` off the punctures of
`τₖ ∈ C`, whose loops converge pointwise along each input end `i` to a one-periodic orbit `x_i` of
`H_i` and along the output end to a one-periodic orbit `x_∞` of `Hout`, whose symplectic area
densities are integrable off the punctures, and whose topological energy
`∫ uₖ^*ω + ∑ i, ∫₀¹ H_i(t, x_i(t)) dt - ∫₀¹ Hout(t, x_∞(t)) dt` is at most `A`. Write
`E₀ = A + ∑ i, B_i + Bout + 2 (BG + BG')`. Then along a subsequence `φ`:

* the parameters converge to some `τ₀ ∈ C`, and the solutions converge, locally uniformly after
  applying `e` and pointwise in `M`, off a finite set `Z` of points of the plane minus the punctures
  of `τ₀`, to a `C³` solution `v` of the Floer equation of `K_{τ₀}` and `J_{τ₀}` off those
  punctures, defined across `Z` too, of integrable energy density, with `#Z * δ₀ ≤ E₀`, every disc
  about a point of `Z` eventually carrying energy at least `δ₀`;
* along every input end `i`, read through the end lifts at the parameters `τ_(φ n)`, there are
  heights `σ j n`, `j < m`, above `max T₀ 2 + 1`, escaping along the end and drifting apart, at
  which the energy for the datum `H_i(t) dt` concentrates, with the window conditions of
  `exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation` for the
  constants `δ_i` and `ℓ_i`, and levels `w j`, `C³` Floer cylinders of `H_i(t) dt` and `J_i(t)` on
  the whole plane of energy at most `E₀`, to which the ends translated by the heights converge off
  finite sets `Zq j` with `#(Zq j) * κ_i ≤ E₀`, running between orbits `γ 0, …, γ m = x_i` of `H_i`;
  the chain starts at the end orbit of the limit: the loops `t ↦ v(c τ₀ i + a τ₀ i φ₀(s + i t))`
  converge to `γ 0` as `s → ∞`, pointwise in `M` and uniformly after applying `e`;
* along the output end, read through `ζ ↦ φ_∞(-ζ)`, the same holds for the datum `-Hout(-t) dt`
  and the structures `J_∞(-t)`, with the window conditions of
  `exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation` for the
  constants `δ'` and `ℓ'`, between orbits `γ 0, …, γ m` of `-Hout(-t)` with `γ m = x_∞(-t)`, and
  the loops `t ↦ v(φ_∞(-s, -t))` of the limit converge to `γ 0`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_associativityPerturbation :
    ∃ δ₀ > 0, ∃ δ ℓ κ : Fin 3 → ℝ, (∀ i, 0 < δ i ∧ 0 < ℓ i ∧ 0 < κ i) ∧
      ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Fin 3 → ℝ → M⦄ ⦃xout : ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ i,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ i, x i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) →
      xout ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1 →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M),
        ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        Z.card * δ₀ ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ₀ ≤ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
          ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
                Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v)
          {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        (∀ i, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
          (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
          (∀ i' n, ENNReal.ofReal (δ i) ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ i) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ n) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
                  associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                    zero.cylindricalEndLift w) z)) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
            ∫⁻ z in Ioo s (s + ℓ i) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                (fun z ↦ u (φ n) (realChart (fun w ↦
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
                    associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                      zero.cylindricalEndLift w) z)) z) < ENNReal.ofReal (δ i)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x i ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
            (∀ i', (Zq i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i').card * κ i ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i') ∧ (∀ s t, w i' (s, t + 1) = w i' (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (realChart (fun w ↦
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
                    associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                      zero.cylindricalEndLift w) (z + (σ i' n, 0))))
                (e ∘ w i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i'} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin i y.2 (w i' y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (w i') y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (w i'))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                (w i') y ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              TendstoUniformly (fun s t ↦ e (w i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i' (s, t))) (e ∘ γ i'.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (realChart (fun z ↦
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                  zero.cylindricalEndLift z) (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                  zero.cylindricalEndLift z) (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ n) (endChart .inf (-ζ))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                (fun ζ ↦ u (φ n) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ xout (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ' ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart .inf (-(z + (σ i n, 0)))))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (w i) y ≤
                  A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart .inf (-(s, t))))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart .inf (-(s, t)))) atTop (𝓝 (γ 0 t)) := by
  -- The limit off the bubbling points, with the end orbits of the limit.
  obtain ⟨δ₀, hδ₀, hlim⟩ :=
    exists_pos_forall_mem_periodicSolutions_tendstoUniformly_atTop_subseq_associativityPerturbation
      hω hH hHs hHout hHouts hG (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hB hBout
      hBG hBG' hL hC hW hCW hJ hJt hJc hJe hJe' he he_inj hde hnd hndout
  -- The chains of levels along the four ends.
  obtain ⟨δ, ℓ, κ, hpos, δ', hδ', ℓ', hℓ', κ', hκ', hlev⟩ :=
    exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_associativity hω hH hHs hHout
      hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hCW hJ hJt hJe hJe' he he_inj hde hnd hndout'
  refine ⟨δ₀, hδ₀, δ, ℓ, κ, hpos, δ', hδ', ℓ', hℓ', κ', hκ',
    fun τ u x xout A hτC hu hfl hxo hxouto hx hxout harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, hends⟩ := hlev hτC hu hfl hxo hxouto hx hxout harea htop
  -- Along `φ`, a further subsequence `ψ` converges off the bubbling points, with its end orbits.
  obtain ⟨ψ, hψ, τ₀, hτ₀, hτψ, Z, v, m, hZ, hconc, hv, hconv, hpt, -, hvfl, hint_v, hδm, hm, hmE,
      -, -⟩ :=
    hlim (τ := fun k ↦ τ (φ k)) (u := fun k ↦ u (φ k)) (x := fun _ ↦ x) (xout := fun _ ↦ xout)
      (fun _ ↦ hτC _) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hx _) (fun _ ↦ hxout _)
      (fun _ ↦ harea _) fun _ ↦ htop _
  -- The limit extends across the bubbling points to a solution `v'` off the punctures of `τ₀`,
  -- which breaks off an orbit along each whole end.
  obtain ⟨v', hv', hconv', hpt', hv'fl, hint_v', -, -, hendin, hendout⟩ :=
    exists_contMDiffOn_limit_and_tendsto_associativity hω hH hHs hHout hHouts hG hGs hG' hG's hL hCW
      hJ hJt hJe hJe' he he_inj hde hnd hndout hτ₀ rfl rfl rfl
      (fun Q hQS hQ ↦ (hJc ({τ₀} ×ˢ Q) (isCompact_singleton.prod hQ)
        (by rintro ⟨τ', z⟩ ⟨rfl, hz⟩; exact ⟨hτ₀, hQS hz⟩)).imp
          fun _ h ↦ ⟨h.1, fun z hz ↦ h.2 (τ₀, z) ⟨rfl, hz⟩⟩) hZ hv hvfl hint_v hconv hpt hm hmE
  -- Each chain starts at the end orbit of `v'`.
  exact ⟨φ ∘ ψ, hφ.comp hψ, τ₀, hτ₀, hτψ, Z, v', hZ,
    card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le_associativity hω (hJt τ₀ hτ₀) hvfl
      hδm hmE, hconc, hv', hconv', hpt', hv'fl, hint_v',
    hends hψ hτψ hZ (hv'.mono sdiff_subset).continuousOn hconv' hpt' hendin hendout⟩

end BrokenLimit

section BubbleTree

variable (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i))) (hHout : Periodic Hout 1)
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout)) (hG : Periodic G 1)
  (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry G)) (hG' : Periodic G' 1)
  (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry G')) {B : Fin 3 → ℝ}
  {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
  (hBG : ∀ t x, |G t x| ≤ BG) (hBG' : ∀ t x, |G' t x| ≤ BG') (hL : 4 < L) {C : Set ℝ}
  (hC : IsCompact C) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
  (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
  (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
    (W ×ˢ (extChartAt I α).target))
  (hJt : ∀ q ∈ W, (∀ i, equivRealProdCLM.symm q.2 ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
    ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
  (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q → Q ⊆ W →
    (∀ q ∈ Q, ∀ i, equivRealProdCLM.symm q.2 ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
    ∃ κ > 0, ∀ q ∈ Q, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
  (hJ₀ : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J τ z x v = J₀ x v)
  {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
    J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
        x = Jin i t x)
  (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
  (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
  (hde : ∀ p, Injective (mvfderiv I e p))
  (hnd : ∀ i, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (y 0))
  (hndout : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hout t)) 0 1) (y 0))
  (hndout' : ∀ y ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -Hout (-t) x)) 1,
    IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ ω.hamiltonianVectorField (fun x ↦ -Hout (-t) x)) 0 1) (y 0))

include hω hH hHs hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hCW hJ hJt hJ₀ hJe hJe' he
  he_inj hde hnd hndout' in
/-- **The chains of levels along the ends with their bubble trees, attached to every limit.**
Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_associativityPerturbation`, without
the compactness of `C`, the openness of `W`, the uniform tameness of the structures and the
nondegeneracy of the orbits of `Hout`, the conclusion of
`exists_pos_forall_exists_strictMono_forall_levels_of_tendsto_associativity` holds with masses `μ j`
at the bubbling points of every level and a bubble tree at each of them, as in
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_associativityPerturbation`:
the chains with their trees are extracted first, survive every further subsequence, and each starts
at the end orbit of every limit `v` off the punctures of the limit parameter and a finite set. -/
private theorem exists_forall_levels_and_isBubbleTree_of_tendsto_associativity :
    ∃ δ ℓ κ : Fin 3 → ℝ, (∀ i, 0 < δ i ∧ 0 < ℓ i ∧ 0 < κ i) ∧ ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Fin 3 → ℝ → M⦄ ⦃xout : ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k)))) →
      (∀ k, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k)),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ i, x i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) →
      xout ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1 →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k)))) →
      (∀ k, (∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k)),
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ ⦃τ₀ : ℝ⦄,
        Tendsto (fun n ↦ τ (φ (ψ n))) atTop (𝓝 τ₀) → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄,
        ↑Z ⊆ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) →
        ContinuousOn v
          (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) \ ↑Z) →
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ (ψ n))) (e ∘ v) atTop
          (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) \ ↑Z) →
        (∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) \ ↑Z,
          Tendsto (fun n ↦ u (φ (ψ n)) z) atTop (𝓝 (v z))) →
        (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
          TendstoUniformly (fun s t ↦ e (v (movingEndChart
            (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀) (some i) (s, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (movingEndChart
            (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀) (some i) (s, t))) atTop
            (𝓝 (y t))) →
        (∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (endChart .inf (-s, t))) atTop (𝓝 (y t))) →
        (∀ i, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
          (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
          (∀ i' n, ENNReal.ofReal (δ i) ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ i) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ (ψ n)) (movingEndChart
                (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))))
                (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n)))) (some i) z)) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
            ∫⁻ z in Ioo s (s + ℓ i) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                (fun z ↦ u (φ (ψ n)) (movingEndChart
                  (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))))
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n)))) (some i) z))
                z) < ENNReal.ofReal (δ i)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = x i ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
            (∀ i', (Zq i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i').card * κ i ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i') ∧ (∀ s t, w i' (s, t + 1) = w i' (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (movingEndChart
                  (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))))
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n)))) (some i)
                  (z + (σ i' n, 0))))
                (e ∘ w i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i'} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin i y.2 (w i' y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (w i') y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (w i'))
                (univ ×ˢ Ico 0 1) ∧ (∀ z ∈ Zq i', κ i ≤ μ i' z) ∧
              (∀ z ∈ Zq i', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                    (fun w ↦ u (φ (ψ n)) (movingEndChart
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))))
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n)))) (some i)
                      (w + (σ i' n, 0)))) y) atTop
                (𝓝 (μ i' z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ H i w.2) (w i') y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                (w i') y) + ∑ z ∈ Zq i', μ i' z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              (∀ z ∈ Zq i', ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jin i z.2 x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H i w.2) J₀ e η
                  (fun n w ↦ u (φ (ψ n)) (movingEndChart
                    (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n))))
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ (ψ n)))) (some i)
                    (w + (σ i' n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1) z (μ i' z)) ∧
              TendstoUniformly (fun s t ↦ e (w i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i' (s, t))) (e ∘ γ i'.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (movingEndChart
              (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀) (some i) (s, t)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (movingEndChart
              (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀) (some i) (s, t))) atTop
              (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = (fun t ↦ xout (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ' ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart .inf (-(z + (σ i n, 0)))))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧ (∀ z ∈ Zq i, κ' ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                    (fun w ↦ u (φ (ψ n)) (endChart .inf (-(w + (σ i n, 0))))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w x ↦ -Hout (-w.2) x) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (w i) y) +
                  ∑ z ∈ Zq i, μ i z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jout (-z.2) x v = J₀ x v) ∧
                ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w x ↦ -Hout (-w.2) x) J₀ e η
                  (fun n w ↦ u (φ (ψ n)) (endChart .inf (-(w + (σ i n, 0))))) (fun _ ↦ 0)
                  (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart .inf (-(s, t))))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart .inf (-(s, t)))) atTop (𝓝 (γ 0 t)) := by
  simp only [movingEndChart_some]
  -- With no parameter there is no solution; else the end structures are those of some `J_{τ₁}`.
  rcases C.eq_empty_or_nonempty with rfl | ⟨τ₁, hτ₁⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨one_pos, one_pos, one_pos⟩, 1, one_pos, 1,
      one_pos, 1, one_pos, fun τ _ _ _ _ hτC ↦ absurd (hτC 0) (notMem_empty _)⟩
  have hJtC (τ : ℝ) (hτ : τ ∈ C) z hz := hJt (τ, z) (hCW τ hτ z hz) hz
  obtain ⟨hJin, hJint, hJinp, hJout, hJoutt, hJoutp⟩ :=
    contDiffOn_and_tames_and_periodic_associativity hω (by linarith) hCW hJ hJtC hJe hJe' hτ₁
  obtain ⟨hJin₀, hJout₀⟩ := exists_smoothAlmostComplexStructure_eq_associativity (by linarith) hJ₀
    hJe hJe' hτ₁
  -- The chains of levels along the four ends, with their masses and trees.
  obtain ⟨δ, ℓ, κ, hpos, δ', hδ', ℓ', hℓ', κ', hκ', hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_associativityPerturbation
      (G := G) (G' := G') hH hHs hJin hJint hJinp hJin₀ hHout hHouts hJout hJoutt hJoutp hJout₀ he
      he_inj hde hnd hndout'
  refine ⟨δ, ℓ, κ, hpos, δ', hδ', ℓ', hℓ', κ', hκ',
    fun τ u x xout A hτC hu hfl hxo hxouto hx hxout harea htop ↦ ?_⟩
  -- Each solution's energy bound and end loops, and the output orbit run backwards, for the
  -- chains.
  obtain ⟨hE0, hE, hxouto', hxe, hxoute⟩ :=
    zero_le_and_forall_lintegral_le_and_tendsto_associativity hω hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL hB hBout hBG hBG'
      (fun k ↦ (hu k).of_le (by norm_cast)) (fun k ↦ hJtC _ (hτC k)) hfl hxouto hx hxout harea
      htop he.continuous
  obtain ⟨φ, hφ, hin, hout⟩ := hlev (L := fun _ ↦ L) (τ := τ) (u := u) (J := fun k ↦ J (τ k))
    (fun _ ↦ by linarith) (fun i k ↦ hJe (τ k) (hτC k) i) (fun k ↦ hJe' (τ k) (hτC k)) hu hfl
    hE0 hE hxo hxouto' hxe hxoute
  -- Each chain starts at the end orbit of the limit `v`.
  refine ⟨φ, hφ, fun ψ hψ τ₀ hτψ Z v hZ hv hconv hpt hendin hendout ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · obtain ⟨mi, σ, hσ, hσtop, hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw, hbase⟩ := hin i hψ
    exact ⟨mi, σ, hσ, hσtop, hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_realChart_of_forall_eq_associativity (by linarith)
        he.continuous hτψ hZ hv hconv i (hendin i) fun g hg ↦ hbase strictMono_id hg⟩
  · obtain ⟨mo, σ, hσ, hσtop, hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw, hbase⟩ := hout hψ
    exact ⟨mo, σ, hσ, hσtop, hb, hheavy, hlight, γ, Zq, w, μ, hγm, hγ, hw,
      tendstoUniformly_and_tendsto_endChart_inf_of_forall_eq he.continuous hpt
        (endChart_inf_mem_associativity (by linarith) τ₀) hendout
        fun g hg y hy hgy ↦ hbase strictMono_id hg hy hgy⟩

include hω hH hHs hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ hJt hJc hJ₀ hJe
  hJe' he he_inj hde hnd hndout hndout' in
/-- **Solutions of the associativity family converge to a broken configuration with bubble
trees.** Let `ω`, `H_i`, `Hout`, `G`, `G'`, `L`, `K_τ`, `J_τ`, `C`, `W`, `T₀`, `J_i`, `J_∞` and
`e` be as in
`exists_pos_forall_exists_strictMono_levels_and_tendsto_associativityPerturbation`, except that the
structures `J_τ(z, ·)` are tamed by `ω` at every pair `(τ, z)` of `W` with `z` off the punctures of
`τ`, and uniformly tame with respect to `e` over the compact subsets of `W` of such pairs, and let
moreover every frozen structure `J_τ(z, ·)`, `τ ∈ C`, `z` off the punctures of `τ`, be a smooth
almost complex structure. Then the conclusions of that theorem hold along one subsequence `φ`,
except that the energy near each bubbling point is recorded by its mass rather than by a lower
bound on small discs, and moreover every bubbling point carries a bubble tree:

* every `z ∈ Z` carries a mass `m z ≥ δ₀`: for small `ε > 0` the energies of `u_(φ n)` over `B_ε(z)`
  converge to `m z` plus the energy of `v` over the disc, and the energy of `v` and the masses
  together are at most `A + ∑ i, B_i + Bout + 2 (BG + BG')`;
* every `z ∈ Z` carries a bubble tree of mass `m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) along
  `u ∘ φ`, for the energies of the data at the parameters `τ_(φ n)` and the smooth structure
  `J_{τ₀}(z, ·)` frozen at the limit parameter and at `z`, with a mass gap `η > 0`.

* along every end, every bubbling point `z = (s, t)` of every level `w j` of its chain carries a
  mass `μ j z`, at least the constant `κ_i` of the input end `i` or `κ'` of the output end, the
  limit of the energies of the translated end readings over small discs about `z` minus that of
  `w j`; the energy of `w j` and the masses of its bubbling points together are at most
  `A + ∑ i, B_i + Bout + 2 (BG + BG')`, and `z` carries a bubble tree of mass `μ j z` along the
  translated end readings, for the smooth structure frozen at `z`, `J_i(t)` on the input end `i`
  and `J_∞(-t)` on the output end, with a mass gap `η > 0`.

The domain of `K_τ` is written `TauCeti.Floer.movingEndsDomain (c τ)`, the plane minus the
punctures, and the end lift of the input end `i` is written
`TauCeti.Floer.movingEndChart (c τ) (a τ) (some i)`. The rescalings at a bubbling point read the
data at parameters near `τ₀`, possibly outside `C`, which is why taming is assumed on `W`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_associativityPerturbation :
    ∃ δ₀ > 0, ∃ δ ℓ κ : Fin 3 → ℝ, (∀ i, 0 < δ i ∧ 0 < ℓ i ∧ 0 < κ i) ∧
      ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Fin 3 → ℝ → M⦄ ⦃xout : ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k)))) →
      (∀ k, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k)),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ i, x i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) →
      xout ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1 →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k)))) →
      (∀ k, (∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k)),
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) ∧
        Z.card * δ₀ ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v
          (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) \ ↑Z) ∧
        (∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀),
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y)) (ω.perturbedMFDeriv
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
                Complex.I) v y).toLinearMap) ∧ IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v)
          (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀)) ∧
        (∀ z ∈ Z, δ₀ ≤ m z) ∧ (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε ∩
            movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n))),
            ω.floerEnergyDensity (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
              Complex.I) v y))) ∧
        (∫ y in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀),
          ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
              Complex.I) v y) + ∑ z ∈ Z, m z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J τ₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun n z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z
            (m z)) ∧ (∀ i, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
          (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
          (∀ i' n, ENNReal.ofReal (δ i) ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ i) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ n) (movingEndChart
                (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)))
                (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n))) (some i) z)) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
            ∫⁻ z in Ioo s (s + ℓ i) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                (fun z ↦ u (φ n) (movingEndChart
                  (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)))
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n))) (some i) z)) z) <
              ENNReal.ofReal (δ i)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ), γ (Fin.last m) = x i ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
            (∀ i', (Zq i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i').card * κ i ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i') ∧ (∀ s t, w i' (s, t + 1) = w i' (s, t)) ∧
              TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (movingEndChart
                  (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)))
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n))) (some i)
                  (z + (σ i' n, 0)))) (e ∘ w i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i'} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin i y.2 (w i' y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (w i') y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (w i'))
                (univ ×ˢ Ico 0 1) ∧ (∀ z ∈ Zq i', κ i ≤ μ i' z) ∧
              (∀ z ∈ Zq i', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                    (fun w ↦ u (φ n) (movingEndChart
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)))
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n))) (some i)
                      (w + (σ i' n, 0)))) y) atTop
                (𝓝 (μ i' z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ H i w.2) (w i') y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                (w i') y) + ∑ z ∈ Zq i', μ i' z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              (∀ z ∈ Zq i', ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jin i z.2 x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                  (fun _ w ↦ H i w.2) J₀ e η (fun n w ↦ u (φ n) (movingEndChart
                    (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)))
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n))) (some i)
                    (w + (σ i' n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1) z (μ i' z)) ∧
              TendstoUniformly (fun s t ↦ e (w i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i' (s, t))) (e ∘ γ i'.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (movingEndChart
              (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀) (some i) (s, t)))) (e ∘ γ 0)
              atTop ∧ ∀ t, Tendsto (fun s ↦ v (movingEndChart
              (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀) (some i) (s, t))) atTop
              (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ n) (endChart .inf (-ζ))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                (fun ζ ↦ u (φ n) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ), γ (Fin.last m) = (fun t ↦ xout (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ' ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧ TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart .inf (-(z + (σ i n, 0)))))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧ (∀ z ∈ Zq i, κ' ≤ μ i z) ∧
              (∀ z ∈ Zq i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                    (fun w ↦ u (φ n) (endChart .inf (-(w + (σ i n, 0))))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w x ↦ -Hout (-w.2) x) (w i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (w i) y) +
                  ∑ z ∈ Zq i, μ i z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
              (∀ z ∈ Zq i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, Jout (-z.2) x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                  (fun _ w x ↦ -Hout (-w.2) x) J₀ e η (fun n w ↦ u (φ n) (endChart .inf
                    (-(w + (σ i n, 0))))) (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart .inf (-(s, t))))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart .inf (-(s, t)))) atTop (𝓝 (γ 0 t)) := by
  have hJtC (τ : ℝ) (hτ : τ ∈ C) z hz := hJt (τ, z) (hCW τ hτ z hz) hz
  -- The limit off the bubbling points, with the masses of the bubbling points and a bubble tree
  -- at each of them.
  obtain ⟨δ₀, hδ₀, hlim⟩ :=
    hω.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_associativityPerturbation hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hB hBout hBG hBG' hL hC hW hCW
      (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJc hJ₀ hJe hJe' he he_inj
  -- The chains of levels along the four ends, with the masses and bubble trees of their levels.
  obtain ⟨δ, ℓ, κ, hpos, δ', hδ', ℓ', hℓ', κ', hκ', hlev⟩ :=
    exists_forall_levels_and_isBubbleTree_of_tendsto_associativity hω hH hHs hHout hHouts hG hGs
      hG' hG's hB hBout hBG hBG' hL hCW hJ hJt hJ₀ hJe hJe' he he_inj hde hnd hndout'
  refine ⟨δ₀, hδ₀, δ, ℓ, κ, hpos, δ', hδ', ℓ', hℓ', κ', hκ',
    fun τ u x xout A hτC hu hfl hxo hxouto hx hxout harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, hends⟩ := hlev hτC hu hfl hxo hxouto hx hxout harea htop
  -- Along `φ`, a further subsequence `ψ` converges off the bubbling points, which carry bubble
  -- trees.
  obtain ⟨ψ, hψ, τ₀, hτ₀, hτψ, Z, v, m, hZ, -, hv, hconv, hpt, -, hvfl, hint_v, hδm, hm, hmE,
      htree⟩ := hlim (τ := fun k ↦ τ (φ k)) (u := fun k ↦ u (φ k)) (x := fun _ ↦ x)
    (xout := fun _ ↦ xout) (fun _ ↦ hτC _) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hx _)
    (fun _ ↦ hxout _) (fun _ ↦ harea _) fun _ ↦ htop _
  -- The limit extends across the bubbling points to a solution `v'` off the punctures of `τ₀`,
  -- which breaks off an orbit along each whole end.
  obtain ⟨v', hv', hconv', hpt', hv'fl, hint_v', hm', hmE', hendin, hendout⟩ :=
    exists_contMDiffOn_limit_and_tendsto_associativity hω hH hHs hHout hHouts hG hGs hG' hG's hL hCW
      hJ hJtC hJe hJe' he he_inj hde hnd hndout hτ₀ rfl rfl rfl
      (fun Q hQS hQ ↦ (hJc ({τ₀} ×ˢ Q) (isCompact_singleton.prod hQ)
        (by rintro ⟨τ', z⟩ ⟨rfl, hz⟩; exact hCW _ hτ₀ z (hQS hz))
        (by rintro ⟨τ', z⟩ ⟨rfl, hz⟩; exact hQS hz)).imp
          fun _ h ↦ ⟨h.1, fun z hz ↦ h.2 (τ₀, z) ⟨rfl, hz⟩⟩) hZ hv hvfl hint_v hconv hpt hm hmE
  -- Each chain starts at the end orbit of `v'`.
  exact ⟨φ ∘ ψ, hφ.comp hψ, τ₀, hτ₀, hτψ, Z, v', m, hZ,
    card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le_associativity hω (hJtC τ₀ hτ₀) hvfl
      hδm hmE, hv', hconv', hpt', hv'fl, hint_v', hδm, hm', hmE', htree,
    hends hψ hτψ hZ (hv'.mono sdiff_subset).continuousOn hconv' hpt'
      (by simpa only [movingEndChart_some] using hendin) hendout⟩

end BubbleTree

end TauCeti.SmoothTwoForm.IsNondegenerate
