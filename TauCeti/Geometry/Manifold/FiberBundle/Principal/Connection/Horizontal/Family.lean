/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Velocity

/-!
# Parallel transport along smooth families of paths

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, whose structure group is
modelled on a complete space. Parallel transport along a `C²` path `γ` of the base is the
horizontal lift `TauCeti.PrincipalBundle.horizontalLift A γ s p₀`. For `1 ≤ n` it is
`C^n` in the time when `γ` is `C^(n + 1)`, so it is smooth in the time when `γ` is smooth
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiff_horizontalLift`). This file proves that along
a family of paths `Γ c` jointly `C^(n + 1)` in the time and a parameter `c` in an open subset of a
Banach space `F`, with starting points `S c` over `Γ c s` depending `C^n` on `c`, the transports
`horizontalLift A (Γ c) s (S c) t` are jointly `C^n` in `(c, t)`
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffOn_horizontalLift_param`). The statement is
local in the base: the paths stay in the base set of one trivialization, which is how it is used to
build smooth local sections by transport along short paths. At an interior point of a Banach
manifold, each point `y₀` above it lies on a local section, smooth at the base point, whose
values are transports of `y₀` along smooth paths from its base point that rest at their
endpoints (`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiffAt_section_eq_horizontalLift`).
The paths can be chosen independently of the bundle and the connection, as the chart segments
`TauCeti.chartSegment`
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_horizontalLift_chartSegment`), so that
transports of two connections along the same paths are smooth together.

The proof follows the existence proof of horizontal lifts. Over the base set of the preferred
trivialization at a point `b₀`, write `σ (c, t)` for the point over `Γ c t` with coordinate `1`.
A curve `t ↦ σ (c, t) · g t` is horizontal exactly when `g` solves the group equation
`g' = dR_g (a (c, t))` with coefficient `a (c, t) = -A (∂ₜ σ (c, t))`
(`mfderiv_op_smul_rightEvolution_mem_horizontalDistribution`, in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`).
This coefficient is jointly `C^n` in `(c, t)`
(`TauCeti.SmoothForm.contDiffOn_apply_mfderiv_param`). Applying smooth dependence of right
evolution (`TauCeti.contMDiff_rightEvolution_param`) directly on the open parameter manifold
gives joint `C^n` regularity of the solutions of the group equation.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.contMDiffOn_horizontalLift_param`: parallel transport
  is jointly `C^n` for `C^(n + 1)` families of paths and `C^n` starting points, `1 ≤ n`.
* `TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_horizontalLift_chartSegment`: on a
  Banach manifold, parallel transport along chart segments from an interior point
  (`TauCeti.chartSegment`) is smooth at that point for every connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiffAt_section_eq_horizontalLift`: every
  point over an interior point of a Banach manifold lies on a local section, smooth at the base
  point, whose values are transports along smooth paths resting at their endpoints.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3 (horizontal lifts through the equation in a local section).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Appendix D (smooth dependence of solutions of ordinary differential equations on
  parameters).
-/

public section

noncomputable section

open Bundle Function Manifold Metric MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Parallel transport depends smoothly on the path.** Let `Γ c` be a family of paths of the
base, indexed by the points `c` of an open subset `W` of a Banach space `F`. Assume the family is
jointly `C^(n + 1)` in `(c, t)`, `1 ≤ n`, and stays in the base set of the preferred trivialization
at a point `b₀`. Let `S c` be `C^n` starting points over `Γ c s`. Then the
parallel transport `horizontalLift A (Γ c) s (S c) t` of `S c` along `Γ c` from time `s` to time
`t` is jointly `C^n` in `(c, t)`. -/
theorem contMDiffOn_horizontalLift_param (hA : IsConnectionForm A) {n : ℕ∞} (hn : 1 ≤ n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Γ : F → ℝ → B} {W : Set F} (hW : IsOpen W) {b₀ : B}
    (hΓ : ContMDiffOn 𝓘(ℝ, F × ℝ) IB (n + 1) (fun z : F × ℝ ↦ Γ z.1 z.2) (W ×ˢ univ))
    (hΓe : ∀ c ∈ W, ∀ t, Γ c t ∈ (trivializationAt G P b₀).baseSet) {s : ℝ}
    {S : F → ManifoldTotalSpace G P} (hS : ContMDiffOn 𝓘(ℝ, F) (IB.prod IG) n S W)
    (hSΓ : ∀ c ∈ W, proj G P (S c) = Γ c s) :
    ContMDiffOn 𝓘(ℝ, F × ℝ) (IB.prod IG) n
      (fun z : F × ℝ ↦ horizontalLift A (Γ z.1) s (S z.1) z.2) (W ×ˢ univ) := by
  have hle : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have hnle : (n : ℕ∞ω) ≤ ∞ := le_self_add.trans hle
  have : ContMDiffMul IG ((n : ℕ∞ω) + 1) G := ContMDiffMul.of_le hle
  let V : TopologicalSpace.Opens (F × ℝ) := ⟨W ×ˢ univ, hW.prod isOpen_univ⟩
  -- The lift `σ (c, t)` of `Γ c t` through the preferred section at `b₀`, and its coefficient.
  set σ : F × ℝ → ManifoldTotalSpace G P := fun z ↦ preferredSection G P b₀ (Γ z.1 z.2)
  have hσ : ContMDiffOn 𝓘(ℝ, F × ℝ) (IB.prod IG) (n + 1) σ (W ×ˢ univ) :=
    ((contMDiffOn_preferredSection b₀).of_le hle).comp hΓ fun z hz ↦ hΓe z.1 hz.1 z.2
  let a (c : F) (t : ℝ) := -A.val (σ (c, t))
    ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (fun u ↦ σ (c, u)) t 1]
  have hα : ContDiffOn ℝ n (uncurry a) (W ×ˢ univ) :=
    (A.contDiffOn_apply_mfderiv_param V.isOpen hσ).neg
  -- The starting points in fibre coordinates: `S c = σ (c, s) · k c`.
  set k : F → G := fun c ↦ ManifoldTotalSpace.fiberCoord G P b₀ (S c)
  have hk : ContMDiffOn 𝓘(ℝ, F) IG n k W := by
    have : ContMDiffFiberBundle n G P IB IG := ContMDiffFiberBundle.of_le hnle
    refine (ManifoldTotalSpace.contMDiffOn_trivialization_snd_comp (trivializationAt G P b₀) hS
      (fun c hc ↦ by simpa only [← hSΓ c hc] using hΓe c hc s)).congr fun c _ ↦ ?_
    rw [← ManifoldTotalSpace.fiberCoord_homeomorph, Homeomorph.apply_symm_apply]
  -- Evolve the coefficient on the open parameter manifold itself.
  let U : TopologicalSpace.Opens F := ⟨W, hW⟩
  have ha : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ)) 𝓘(ℝ, EG) n (uncurry fun c : U ↦ a c) :=
    hα.contMDiffOn.comp_contMDiff ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk_space
      contMDiff_snd) fun z ↦ ⟨z.1.property, mem_univ _⟩
  have hE : ContMDiffOn 𝓘(ℝ, F × ℝ) IG n
      (fun z ↦ rightEvolution IG G (a z.1) s z.2) (W ×ˢ univ) := by
    have hf : ContMDiff 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F) ∞ (fun z : V ↦ (⟨z.val.1, z.property.1⟩ : U)) :=
      (ContMDiff.subtypeVal_comp_iff U _).1 (contDiff_fst.contMDiff.comp contMDiff_subtypeVal)
    intro z hz
    refine (contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩) |>.1 ?_).contMDiffWithinAt
    exact ((contMDiff_rightEvolution_param (I := IG) (G := G) hn ha).comp ((hf.of_le hnle).prodMk
      (contMDiff_const.prodMk (contDiff_snd.contMDiff.comp contMDiff_subtypeVal)))) _
  refine ((contMDiff_op_smul.of_le hnle).comp_contMDiffOn
    ((hσ.of_le le_self_add).prodMk
      (hE.mul (hk.comp contDiff_fst.contMDiff.contMDiffOn fun z hz ↦ hz.1)))).congr ?_
  rintro ⟨c, t⟩ ⟨hc, -⟩
  have hi := contDiff_prodMk_right (𝕜 := ℝ) (n := (n : ℕ∞ω) + 1) (F := ℝ) c
  have hσc := hσ.comp_contMDiff hi.contMDiff fun u ↦ ⟨hc, mem_univ u⟩
  have hn₁ : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hSk : S c = op (k c) • σ (c, s) := by
    simp only [σ, k, ← hSΓ c hc, op_fiberCoord_smul_preferredSection
      ((hSΓ c hc).symm ▸ hΓe c hc s : proj G P (S c) ∈ (trivializationAt G P b₀).baseSet)]
  rw [hSk]
  exact congrFun (hA.horizontalLift_op_smul_eq_op_rightEvolution_smul (a := a c)
    (hσc.mdifferentiable (by simp))
    (fun u ↦ proj_preferredSection (hΓe c hc u))
    ((hα.comp_contDiff (hi.of_le le_self_add) fun u ↦ ⟨hc, mem_univ u⟩).of_le hn₁)
    (fun _ ↦ rfl) s (k c)) t

end IsConnectionForm

/-- **Parallel transport along chart segments is smooth.** Let `A` be a connection form over
a Banach manifold and `y₀` a point over an interior point `b₀`. The transport of `y₀` from time
`0` to time `1` along the chart segment from `b₀` to `b` (`TauCeti.chartSegment`) is smooth in `b`
at `b₀`. The chart segments depend only on the base, not on the bundle or the connection, so
transports for connections on different bundles along the same paths are smooth together. -/
theorem IsConnectionForm.contMDiffAt_horizontalLift_chartSegment [CompleteSpace EB]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    {b₀ : B} {y₀ : ManifoldTotalSpace G P} (hb₀ : IB.IsInteriorPoint b₀) (hy₀ : proj G P y₀ = b₀) :
    ContMDiffAt IB (IB.prod IG) ∞ (fun b ↦ horizontalLift A (chartSegment IB b₀ b) 0 y₀ 1) b₀ := by
  set φ := extChartAt IB b₀
  set c₀ := φ b₀
  -- A ball around `c₀` whose points are charts of points of the base set of `P` at `b₀`.
  have ht : φ.target ∈ 𝓝 c₀ := mem_interior_iff_mem_nhds.mp (IB.isInteriorPoint_iff.mp hb₀)
  have hV : φ.symm ⁻¹' (trivializationAt G P b₀).baseSet ∈ 𝓝 c₀ := by
    apply (continuousAt_extChartAt_symm b₀).preimage_mem_nhds
    rw [extChartAt_to_inv]
    exact (trivializationAt G P b₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P b₀)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hV)
  -- The chart segments from `c₀` to `c`, run with a smooth transition, stay in the ball.
  have hseg (c : EB) (hc : c ∈ ball c₀ r) (t : ℝ) :
      c₀ + Real.smoothTransition t • (c - c₀) ∈ ball c₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans_lt
      (by rwa [mem_ball, dist_eq_norm] at hc)
  set Γ : EB → ℝ → B := fun c t ↦ φ.symm (c₀ + Real.smoothTransition t • (c - c₀))
  have hΓ : ContMDiffOn 𝓘(ℝ, EB × ℝ) IB ∞ (fun z : EB × ℝ ↦ Γ z.1 z.2) (ball c₀ r ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm b₀).comp
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_snd).smul
        (contDiff_fst.sub contDiff_const))).contMDiff.contMDiffOn
      fun z hz ↦ (hrV (hseg z.1 hz.1 z.2)).1
  have hΓ₀ (c : EB) {t : ℝ} (ht : t ≤ 0) : Γ c t = b₀ := by
    simp [Γ, Real.smoothTransition.zero_of_nonpos ht, φ, c₀]
  have hF := hA.contMDiffOn_horizontalLift_param (n := ⊤) le_top isOpen_ball
    (hΓ.of_le (by exact_mod_cast le_top))
    (fun c hc t ↦ (hrV (hseg c hc t)).2) (s := 0) contMDiffOn_const
    (fun c _ ↦ hy₀.trans (hΓ₀ c le_rfl).symm)
  have hmem : (c₀, (1 : ℝ)) ∈ ball c₀ r ×ˢ (univ : Set ℝ) := ⟨mem_ball_self hr, mem_univ _⟩
  -- The chart segment from `b₀` to `b` is the path `Γ` at the chart point of `b`.
  have hΓb (b : B) : chartSegment IB b₀ b = Γ (φ b) := funext (chartSegment_apply (I := IB) b₀ b)
  simp only [hΓb]
  exact ((hF _ hmem).contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp
    (I' := 𝓘(ℝ, EB × ℝ)) b₀ (contMDiffAt_extChartAt.prodMk_space contMDiffAt_const)

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Smooth local sections by parallel transport.** Over a Banach manifold, every
point `y₀` of the total space over an interior point `b₀` admits a local section `σ` through `y₀`,
smooth at `b₀`, whose value at each `b` near `b₀` is the parallel transport of `y₀` along a smooth
path from `b₀` to `b` which rests at `b₀` up to time `0` and at `b` from time `1` on. -/
theorem exists_contMDiffAt_section_eq_horizontalLift [CompleteSpace EB]
    (hA : IsConnectionForm A) (y₀ : ManifoldTotalSpace G P)
    (hb₀ : IB.IsInteriorPoint (proj G P y₀)) :
    ∃ σ : B → ManifoldTotalSpace G P, σ (proj G P y₀) = y₀ ∧
      ContMDiffAt IB (IB.prod IG) ∞ σ (proj G P y₀) ∧
      ∀ᶠ b in 𝓝 (proj G P y₀), ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧
        (∀ t ≤ 0, γ t = proj G P y₀) ∧ (∀ t, 1 ≤ t → γ t = b) ∧
        σ b = horizontalLift A γ 0 y₀ 1 :=
  ⟨_, by rw [show chartSegment IB (proj G P y₀) (proj G P y₀) = fun _ ↦ proj G P y₀ from
      funext (chartSegment_self _), hA.horizontalLift_const],
    hA.contMDiffAt_horizontalLift_chartSegment hb₀ rfl,
    (eventually_contMDiff_chartSegment (n := ⊤) univ_mem).mono
      fun _ h ↦ ⟨_, h.1, h.2.1, h.2.2.1, rfl⟩⟩

end IsConnectionForm

end PrincipalBundle

end TauCeti
