/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Complex.Wirtinger.WholeSpace
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.PartitionOfUnity.CechSplitting
import TauCeti.Topology.VectorBundle.ScalarCocycle

/-!
# The Cousin problems on a finite-dimensional complex vector space

Let `U i` be an open cover, indexed by an arbitrary type, of a finite-dimensional complex normed
space `V`.

* *The additive problem.* If `c i j` is holomorphic on `U i ∩ U j`, with values in a complex Banach
  space, and `c i j + c j k = c i k` on triple overlaps, then `c i j = b i - b j` with `b i`
  holomorphic on `U i` (`TauCeti.exists_differentiableOn_sub_eq_of_cocycle_of_iUnion_eq_univ`).
* *The multiplicative problem.* If `g i j` is holomorphic and nowhere zero on `U i ∩ U j` and
  `g i j * g j k = g i k` on triple overlaps, then `f i = g i j * f j` with `f i` holomorphic and
  nowhere zero on `U i` (`TauCeti.exists_differentiableOn_eq_mul_of_cocycle_of_iUnion_eq_univ`).

In the language of sheaf cohomology, the first Čech cohomology of the sheaves of holomorphic
functions and of nowhere zero holomorphic functions vanishes for every open cover of `V`. The
second statement says that every holomorphic line bundle on `V` is trivial.

For the additive problem, a smooth partition of unity splits the cocycle into smooth functions
`g i`; the forms `\bar∂ (g i)` agree on overlaps, and `\bar∂ u` is their common value for one smooth
`u`, by the vanishing of Dolbeault cohomology in degree `(0,1)`
(`TauCeti.exists_contDiff_conjWirtingerDeriv_eq`). For the multiplicative problem, the cocycle
first splits continuously, `V` being contractible. Continuous logarithms of the splitting on small
balls have holomorphic differences, and the additive problem corrects them.

`TauCeti.exists_differentiableOn_sub_eq_of_cocycle` is the additive problem on an arbitrary open
subset of `ℂ`; in several variables it is not solvable on every open subset.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §5.5.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1.
-/

public section

open Metric Set
open scoped ContDiff Manifold

namespace TauCeti

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {U : ι → Set V}

/-- **The additive Cousin problem on a finite-dimensional complex vector space.** Let `U i` be an
open cover of `V`, indexed by an arbitrary type, and let `c i j` be holomorphic on `U i ∩ U j`, with
`c i j + c j k = c i k` on `U i ∩ U j ∩ U k`. Then there are functions `b i`, holomorphic on `U i`,
with `b i - b j = c i j` on `U i ∩ U j`. -/
theorem exists_differentiableOn_sub_eq_of_cocycle_of_iUnion_eq_univ {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) {c : ι → ι → V → W}
    (hc : ∀ i j, DifferentiableOn ℂ (c i j) (U i ∩ U j))
    (hcocycle : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c i j z + c j k z = c i k z) :
    ∃ b : ι → V → W, (∀ i, DifferentiableOn ℂ (b i) (U i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, b i z - b j z = c i j z := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  choose a ha using fun z ↦ mem_iUnion.1 (hcov.symm ▸ mem_univ z)
  -- Split the cocycle smoothly: `c i j = g j - g i` with `g i` smooth on `U i`.
  obtain ⟨g, hg, hgc, -⟩ := exists_contMDiffOn_eq_smul_sub_of_cocycle (I := 𝓘(ℝ, V)) (n := ⊤)
    (ψ := fun _ _ _ ↦ (1 : ℝ)) hU hcov
    (fun i j ↦ (((hc i j).contDiffOn_of_finiteDimensional
      ((hU i).inter (hU j))).restrict_scalars ℝ).contMDiffOn)
    fun i j k z hz ↦ by rw [one_smul]; exact hcocycle i j k z hz
  have hgs (i : ι) : ContDiffOn ℝ ∞ (g i) (U i) := (hg i).contDiffOn
  have hgd (i : ι) {z : V} (hz : z ∈ U i) : DifferentiableAt ℝ (g i) z :=
    ((hgs i).contDiffAt ((hU i).mem_nhds hz)).differentiableAt (by simp)
  -- The forms `\bar∂ (g i)` agree on overlaps, so they glue to a smooth form `θ`.
  have hagree (i j : ι) {z : V} (hi : z ∈ U i) (hj : z ∈ U j) :
      conjWirtingerDeriv (g i) z = conjWirtingerDeriv (g j) z := by
    have hN := ((hU i).inter (hU j)).mem_nhds ⟨hi, hj⟩
    have h : g j - g i =ᶠ[nhds z] c i j := by
      filter_upwards [hN] with w hw
      simp [hgc i j w hw]
    have h' := ((hc i j).differentiableAt hN).conjWirtingerDeriv_eq_zero
    rw [← h.conjWirtingerDeriv_eq, conjWirtingerDeriv_sub (hgd j hj) (hgd i hi)] at h'
    exact (sub_eq_zero.1 h').symm
  let θ : V → V →L⋆[ℂ] W := fun z ↦ conjWirtingerDeriv (g (a z)) z
  have hθ (z : V) : θ =ᶠ[nhds z] conjWirtingerDeriv (g (a z)) := by
    filter_upwards [(hU (a z)).mem_nhds (ha z)] with w hw using hagree _ _ (ha w) hw
  have hθv (z v : V) :
      (fun y ↦ θ y v) =ᶠ[nhds z] fun y ↦ conjWirtingerDeriv (g (a z)) y v :=
    (hθ z).mono fun w hw ↦ congrArg (· v) hw
  have hgat (z : V) : ContDiffAt ℝ ∞ (g (a z)) z :=
    (hgs (a z)).contDiffAt ((hU (a z)).mem_nhds (ha z))
  -- `θ` is smooth and `\bar∂`-closed, so `θ = \bar∂ u`.
  obtain ⟨u, hu, huθ⟩ := exists_contDiff_conjWirtingerDeriv_eq (c := θ)
    (fun v ↦ contDiff_iff_contDiffAt.2 fun z ↦
      ((hgat z).conjWirtingerDeriv_apply (by simp) v).congr_of_eventuallyEq (hθv z v))
    fun z v w ↦ by
      rw [(hθv z w).conjWirtingerDeriv_eq, (hθv z v).conjWirtingerDeriv_eq]
      exact conjWirtingerDeriv_conjWirtingerDeriv_comm ((hgat z).of_le (by simp)) w v
  have hud (z : V) : DifferentiableAt ℝ u z := hu.differentiable (by simp) z
  refine ⟨fun i ↦ u - g i, fun i z hz ↦ ?_, fun i j z hz ↦ by simp [hgc i j z hz]⟩
  refine ((differentiableAt_iff_conjWirtingerDeriv_eq_zero
    ((hud z).sub (hgd i hz))).2 ?_).differentiableWithinAt
  rw [conjWirtingerDeriv_sub (hud z) (hgd i hz), huθ z, sub_eq_zero]
  exact hagree _ _ (ha z) hz

/-- **The multiplicative Cousin problem on a finite-dimensional complex vector space.** Let `U i` be
an open cover of `V`, indexed by an arbitrary type, and let `g i j` be holomorphic and nowhere zero
on `U i ∩ U j`, with `g i j * g j k = g i k` on `U i ∩ U j ∩ U k`. Then there are functions `f i`,
holomorphic and nowhere zero on `U i`, with `f i = g i j * f j` on `U i ∩ U j`. -/
theorem exists_differentiableOn_eq_mul_of_cocycle_of_iUnion_eq_univ (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) {g : ι → ι → V → ℂ}
    (hg : ∀ i j, DifferentiableOn ℂ (g i j) (U i ∩ U j))
    (hg₀ : ∀ i j, ∀ z ∈ U i ∩ U j, g i j z ≠ 0)
    (hcocycle : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, g i j z * g j k z = g i k z) :
    ∃ f : ι → V → ℂ, (∀ i, DifferentiableOn ℂ (f i) (U i)) ∧ (∀ i, ∀ z ∈ U i, f i z ≠ 0) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, f i z = g i j z * f j z := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContractibleSpace V := RealTopologicalVectorSpace.contractibleSpace
  choose a ha using fun z ↦ mem_iUnion.1 (hcov.symm ▸ mem_univ z)
  -- A continuous splitting `c`, and logarithms `l p` of it on balls `B p` around each point `p`.
  obtain ⟨c, hc, hc₀, hcg⟩ := exists_continuousOn_eq_mul_of_cocycle hU hcov
    (fun i j ↦ (hg i j).continuousOn) hg₀ hcocycle
  choose r hr hrU using fun p ↦ isOpen_iff.1 (hU (a p)) p (ha p)
  have hlog (p : V) : ∃ l : V → ℂ, ContinuousOn l (ball p (r p)) ∧
      EqOn (Complex.exp ∘ l) (c (a p)) (ball p (r p)) :=
    Complex.exists_continuousOn_eqOn_exp_comp
      ((convex_ball p (r p)).isSimplyConnected (nonempty_ball.2 (hr p))) isOpen_ball
      ((hc (a p)).mono (hrU p)) (by rintro ⟨z, hz, h⟩; exact hc₀ (a p) z (hrU p hz) h)
  choose l hl hlc using hlog
  -- The differences of the logarithms are holomorphic, being logarithms of the cocycle `g`.
  have hdiff (p q : V) : DifferentiableOn ℂ (l p - l q) (ball p (r p) ∩ ball q (r q)) := by
    refine fun z hz ↦ (differentiableAt_of_continuousOn_exp_comp (g := g (a p) (a q))
      (isOpen_ball.inter isOpen_ball) (((hl p).mono inter_subset_left).sub
      ((hl q).mono inter_subset_right)) (fun w hw ↦ ?_)
      ((hg (a p) (a q)).mono (inter_subset_inter (hrU p) (hrU q))) hz).differentiableWithinAt
    have hp := hlc p hw.1
    have hq := hlc q hw.2
    have hw' : w ∈ U (a p) ∩ U (a q) := ⟨hrU p hw.1, hrU q hw.2⟩
    simp only [Function.comp_apply] at hp hq
    rw [Function.comp_apply, Pi.sub_apply, Complex.exp_sub, hp, hq, hcg (a p) (a q) w hw',
      mul_div_cancel_right₀ _ (hc₀ (a q) w hw'.2)]
  obtain ⟨b, hb, hbl⟩ := exists_differentiableOn_sub_eq_of_cocycle_of_iUnion_eq_univ
    (fun p ↦ isOpen_ball) (iUnion_eq_univ_iff.2 fun p ↦ ⟨p, mem_ball_self (hr p)⟩) hdiff
    fun _ _ _ _ _ ↦ by simp
  -- Correct `c` by the function which is `l p - b p` on `B p`.
  refine ⟨fun i z ↦ c i z * Complex.exp (b z z - l z z), fun i z hz ↦ ?_,
    fun i z hz ↦ mul_ne_zero (hc₀ i z hz) (Complex.exp_ne_zero _),
    fun i j z hz ↦ by simp only [hcg i j z hz, mul_assoc]⟩
  have hbz := (hb z).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (hr z)))
  have hgz := (hg i (a z)).differentiableAt
    (((hU i).inter (hU (a z))).mem_nhds ⟨hz, ha z⟩)
  refine ((hgz.mul hbz.cexp).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(hU i).mem_nhds hz, isOpen_ball.mem_nhds (mem_ball_self (hr z))] with w hi hw
  have h := hbl w z w ⟨mem_ball_self (hr w), hw⟩
  have h' : b w w - l w w = b z w - l z w := by
    rw [Pi.sub_apply] at h
    linear_combination h
  have hlw : Complex.exp (l z w) = c (a z) w := hlc z hw
  rw [h', Complex.exp_sub, hlw, hcg i (a z) w ⟨hi, hrU z hw⟩, Pi.mul_apply]
  have := hc₀ (a z) w (hrU z hw)
  field_simp

end TauCeti
