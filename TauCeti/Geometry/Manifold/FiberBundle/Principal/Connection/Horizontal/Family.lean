/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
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
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffOn_horizontalLift_param`). The paths are
arbitrary: they need not stay in the base set of one trivialization. Transport along short paths
then gives smooth local sections. At an interior point of a Banach
manifold, each point `y₀` above it lies on a local section, smooth at the base point, whose
values are transports of `y₀` along smooth paths from its base point that rest at their
endpoints (`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiffAt_section_eq_horizontalLift`).
The paths can be chosen independently of the bundle and the connection, as the chart segments
`TauCeti.chartSegment`
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_horizontalLift_chartSegment`), so that
transports of two connections along the same paths are smooth together.

The proof first treats paths which stay in the base set of one trivialization, following the
existence proof of horizontal lifts. Over the base set of any atlas
trivialization `e`, write `σ (c, t)` for the point over `Γ c t` with coordinate `1`.
A curve `t ↦ σ (c, t) · g t` is horizontal exactly when `g` solves the group equation
`g' = dR_g (a (c, t))` with coefficient `a (c, t) = -A (∂ₜ σ (c, t))`
(`mfderiv_op_smul_rightEvolution_mem_horizontalDistribution`, in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`).
This coefficient is jointly `C^n` in `(c, t)`
(`TauCeti.SmoothForm.contDiffOn_apply_mfderiv_param`). Applying smooth dependence of right
evolution (`TauCeti.contMDiff_rightEvolution_param`) directly on the open parameter manifold
gives joint `C^n` regularity of the solutions of the group equation.
For arbitrary paths, a change of time which is the identity near a time `t₁` and takes values close
to `t₁` puts the paths with parameter near a given `c₀` into one trivialization, without changing
transport between times near `t₁`. So the times `t` at which the transports are `C^n` in the
parameter near `c₀` form an open and closed set, which contains the initial time.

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
open TauCeti.ManifoldTotalSpace (homeomorph proj)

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

/-- Parallel transport depends smoothly on the path, for paths `Γ c` which stay in the base set of
one atlas trivialization `e`. The general case is `contMDiffOn_horizontalLift_param`. -/
private theorem contMDiffOn_horizontalLift_param_of_mem_baseSet (hA : IsConnectionForm A)
    {n : ℕ∞} (hn : 1 ≤ n) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Γ : F → ℝ → B} {W : Set F} (hW : IsOpen W)
    (e : Trivialization G (π G P)) [MemTrivializationAtlas e]
    (hΓ : ContMDiffOn 𝓘(ℝ, F × ℝ) IB (n + 1) (fun z : F × ℝ ↦ Γ z.1 z.2) (W ×ˢ univ))
    (hΓe : ∀ c ∈ W, ∀ t, Γ c t ∈ e.baseSet) {s : ℝ}
    {S : F → ManifoldTotalSpace G P} (hS : ContMDiffOn 𝓘(ℝ, F) (IB.prod IG) n S W)
    (hSΓ : ∀ c ∈ W, proj G P (S c) = Γ c s) :
    ContMDiffOn 𝓘(ℝ, F × ℝ) (IB.prod IG) n
      (fun z : F × ℝ ↦ horizontalLift A (Γ z.1) s (S z.1) z.2) (W ×ˢ univ) := by
  have hle : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have hnle : (n : ℕ∞ω) ≤ ∞ := le_self_add.trans hle
  have : ContMDiffMul IG ((n : ℕ∞ω) + 1) G := ContMDiffMul.of_le hle
  let V : TopologicalSpace.Opens (F × ℝ) := ⟨W ×ˢ univ, hW.prod isOpen_univ⟩
  -- Lift `Γ c t` with coordinate `1` in `e` and compute the coefficient of the group equation.
  let σ := fun z : F × ℝ ↦ homeomorph G P (e.toOpenPartialHomeomorph.symm (Γ z.1 z.2, 1))
  have hσ : ContMDiffOn 𝓘(ℝ, F × ℝ) (IB.prod IG) (n + 1) σ (W ×ˢ univ) :=
    ((ManifoldTotalSpace.contMDiffOn_trivialization_symm e).of_le hle).comp
      (hΓ.prodMk contMDiffOn_const) fun z hz ↦ e.mem_target.2 (hΓe z.1 hz.1 z.2)
  let a (c : F) (t : ℝ) := -A.val (σ (c, t))
    ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (fun u ↦ σ (c, u)) t 1]
  have hα : ContDiffOn ℝ n (uncurry a) (W ×ˢ univ) :=
    (A.contDiffOn_apply_mfderiv_param V.isOpen hσ).neg
  -- The starting points in fibre coordinates: `S c = σ (c, s) · k c`.
  let k := fun c ↦ (e ((homeomorph G P).symm (S c))).2
  have hSe (c : F) (hc : c ∈ W) : proj G P (S c) ∈ e.baseSet := (hSΓ c hc).symm ▸ hΓe c hc s
  have hk : ContMDiffOn 𝓘(ℝ, F) IG n k W := by
    have : ContMDiffFiberBundle n G P IB IG := ContMDiffFiberBundle.of_le hnle
    exact ManifoldTotalSpace.contMDiffOn_trivialization_snd_comp e hS hSe
  -- Evolve the coefficient on the open parameter manifold itself.
  let U : TopologicalSpace.Opens F := ⟨W, hW⟩
  have ha : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ)) 𝓘(ℝ, EG) n (uncurry fun c : U ↦ a c) :=
    hα.contMDiffOn.comp_contMDiff ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk_space
      contMDiff_snd) fun z ↦ ⟨z.1.property, mem_univ _⟩
  have hE : ContMDiffOn 𝓘(ℝ, F × ℝ) IG n
      (fun z ↦ rightEvolution IG G (a z.1) s z.2) (W ×ˢ univ) := by
    have hf : ContMDiff 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F) n (fun z : V ↦ (⟨z.val.1, z.property.1⟩ : U)) :=
      contDiff_fst.contMDiff.restrict_of_val_eq fun _ ↦ rfl
    intro z hz
    refine (contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩) |>.1 ?_).contMDiffWithinAt
    exact ((contMDiff_rightEvolution_param (I := IG) (G := G) hn ha).comp (hf.prodMk
      (contMDiff_const.prodMk (contDiff_snd.contMDiff.comp contMDiff_subtypeVal)))) _
  refine ((contMDiff_op_smul.of_le hnle).comp_contMDiffOn
    ((hσ.of_le le_self_add).prodMk
      (hE.mul (hk.comp contDiff_fst.contMDiff.contMDiffOn fun z hz ↦ hz.1)))).congr ?_
  rintro ⟨c, t⟩ ⟨hc, -⟩
  have hi := contDiff_prodMk_right (𝕜 := ℝ) (n := (n : ℕ∞ω) + 1) (F := ℝ) c
  have hσc := hσ.comp_contMDiff hi.contMDiff fun u ↦ ⟨hc, mem_univ u⟩
  have hn₁ : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hSk : S c = op (k c) • σ (c, s) := by
    simp only [σ, k, ← hSΓ c hc, ManifoldTotalSpace.smul_homeomorph,
      ← e.symm_apply_eq_smul (hSe c hc), e.symm_apply_mk_proj (e.mem_source.2 (hSe c hc)),
      Homeomorph.apply_symm_apply]
  rw [hSk]
  exact congrFun (hA.horizontalLift_op_smul_eq_op_rightEvolution_smul (a := a c)
    (hσc.mdifferentiable (by simp))
    (fun u ↦ by simp [σ, proj, e.proj_symm_apply' (hΓe c hc u)])
    ((hα.comp_contDiff (hi.of_le le_self_add) fun u ↦ ⟨hc, mem_univ u⟩).of_le hn₁)
    (fun _ ↦ rfl) s (k c)) t

section Family

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Γ : F → ℝ → B} {W : Set F} {s : ℝ}
  {S : F → ManifoldTotalSpace G P} {n : ℕ∞}

omit [IsManifold IB ∞ B] in
/-- The members of a jointly `C^(n + 1)` family of paths are `C²`, for `1 ≤ n`. -/
private theorem contMDiff_two_of_contMDiffOn_param (hn : 1 ≤ n)
    (hΓ : ContMDiffOn 𝓘(ℝ, F × ℝ) IB (n + 1) (fun z : F × ℝ ↦ Γ z.1 z.2) (W ×ˢ univ)) {c : F}
    (hc : c ∈ W) : ContMDiff 𝓘(ℝ, ℝ) IB 2 (Γ c) := by
  have hslice : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F × ℝ) (n + 1) fun u : ℝ ↦ (c, u) :=
    contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)
  have h2 : ((1 : ℕ∞) : ℕ∞ω) + 1 ≤ (n : ℕ∞ω) + 1 := by gcongr
  exact (hΓ.comp_contMDiff hslice fun u ↦ ⟨hc, mem_univ u⟩).of_le h2

/-- **Propagation of smoothness in the parameter.** Every time `t₁` has a neighbourhood such that,
if the transports to one of its times are `C^n` in the parameter near `c₀`, then the transports to
all its times are jointly `C^n` in the parameter near `c₀` and in the time. -/
private theorem exists_contMDiffOn_horizontalLift_ball (hA : IsConnectionForm A)
    [CompleteSpace F] (hn : 1 ≤ n) (hW : IsOpen W)
    (hΓ : ContMDiffOn 𝓘(ℝ, F × ℝ) IB (n + 1) (fun z : F × ℝ ↦ Γ z.1 z.2) (W ×ˢ univ))
    (hSΓ : ∀ c ∈ W, proj G P (S c) = Γ c s) {c₀ : F} (hc₀ : c₀ ∈ W) (t₁ : ℝ) :
    ∃ ε > 0, ∀ t' ∈ ball t₁ ε, ∀ W' : Set F, IsOpen W' → c₀ ∈ W' → W' ⊆ W →
      ContMDiffOn 𝓘(ℝ, F) (IB.prod IG) n (fun c ↦ horizontalLift A (Γ c) s (S c) t') W' →
      ∃ W'' : Set F, IsOpen W'' ∧ c₀ ∈ W'' ∧ W'' ⊆ W ∧
        ContMDiffOn 𝓘(ℝ, F × ℝ) (IB.prod IG) n
          (fun z : F × ℝ ↦ horizontalLift A (Γ z.1) s (S z.1) z.2) (W'' ×ˢ ball t₁ ε) := by
  have hmem : (c₀, t₁) ∈ W ×ˢ (univ : Set ℝ) := ⟨hc₀, mem_univ _⟩
  -- Paths with parameter near `c₀` are at times near `t₁` in the base set at `Γ c₀ t₁`.
  have hN : (fun z : F × ℝ ↦ Γ z.1 z.2) ⁻¹' (trivializationAt G P (Γ c₀ t₁)).baseSet ∈
      𝓝 (c₀, t₁) :=
    ((hΓ _ hmem).contMDiffAt ((hW.prod isOpen_univ).mem_nhds hmem)).continuousAt.preimage_mem_nhds
      ((trivializationAt G P (Γ c₀ t₁)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt G P (Γ c₀ t₁)))
  obtain ⟨⟨r, R⟩, ⟨hr, hR⟩, hrR⟩ :=
    ((nhds_basis_ball (x := c₀)).prod_nhds (nhds_basis_ball (x := t₁))).mem_iff.1 hN
  -- The change of time `κ` is the identity near `t₁` and takes its values in `ball t₁ R`.
  have hR2 : 0 < R / 2 := half_pos hR
  obtain ⟨κ, hκ, hκR, hκid', -⟩ := exists_contDiff_cutoff_self t₁ hR2 (half_lt_self hR)
  have hκid : ∀ t ∈ ball t₁ (R / 2), κ t = t := fun t ht ↦ hκid' t (ball_subset_closedBall ht)
  refine ⟨R / 2, hR2, fun t' ht' W' hW' hc₀' hW'W hS' ↦ ⟨W' ∩ ball c₀ r, hW'.inter isOpen_ball,
    ⟨hc₀', mem_ball_self hr⟩, fun c hc ↦ hW'W hc.1, ?_⟩⟩
  have hproj : ∀ c ∈ W, ∀ t, proj G P (horizontalLift A (Γ c) s (S c) t) = Γ c t := fun c hc ↦
    hA.proj_horizontalLift (contMDiff_two_of_contMDiffOn_param hn hΓ hc) (hSΓ c hc)
  have hκ₂ : ContMDiff 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F × ℝ) (n + 1) fun z : F × ℝ ↦ (z.1, κ z.2) :=
    contMDiff_iff_contDiff.2 (contDiff_fst.prodMk
      ((hκ.of_le (by exact_mod_cast le_top)).comp contDiff_snd))
  have hκΓ : ContMDiffOn 𝓘(ℝ, F × ℝ) IB (n + 1) (fun z : F × ℝ ↦ (Γ z.1 ∘ κ) z.2)
      ((W' ∩ ball c₀ r) ×ˢ univ) := by
    have h := hΓ.comp (hκ₂.contMDiffOn (s := (W' ∩ ball c₀ r) ×ˢ univ))
      fun z hz ↦ ⟨hW'W hz.1.1, mem_univ _⟩
    exact h
  have hL := hA.contMDiffOn_horizontalLift_param_of_mem_baseSet hn (Γ := fun c ↦ Γ c ∘ κ) (s := t')
    (S := fun c ↦ horizontalLift A (Γ c) s (S c) t') (hW'.inter isOpen_ball)
    (trivializationAt G P (Γ c₀ t₁)) hκΓ
    (fun c hc t ↦ hrR (⟨hc.2, hκR t⟩ : (c, κ t) ∈ ball c₀ r ×ˢ ball t₁ R))
    (hS'.mono inter_subset_left)
    (fun c hc ↦ by rw [comp_apply, hκid t' ht', hproj c (hW'W hc.1)])
  refine (hL.mono (prod_mono_right (subset_univ _))).congr ?_
  rintro ⟨c, t⟩ ⟨hc, ht⟩
  have hcW := hW'W hc.1
  have hΓc := contMDiff_two_of_contMDiffOn_param hn hΓ hcW
  dsimp only
  rw [hA.horizontalLift_comp hΓc (hκ.differentiable (by simp)), comp_apply, hκid t' ht',
    hκid t ht, hA.horizontalLift_horizontalLift (hSΓ c hcW)]

/-- **Parallel transport depends smoothly on the path.** Let `Γ c` be a family of paths of the
base, indexed by the points `c` of an open subset `W` of a Banach space `F` and jointly `C^(n + 1)`
in `(c, t)`, `1 ≤ n`, and let `S c` be `C^n` starting points over `Γ c s`. Then the parallel
transport `horizontalLift A (Γ c) s (S c) t` of `S c` along `Γ c` from time `s` to time `t` is
jointly `C^n` in `(c, t)`. -/
theorem contMDiffOn_horizontalLift_param (hA : IsConnectionForm A)
    [CompleteSpace F] (hn : 1 ≤ n) (hW : IsOpen W)
    (hΓ : ContMDiffOn 𝓘(ℝ, F × ℝ) IB (n + 1) (fun z : F × ℝ ↦ Γ z.1 z.2) (W ×ˢ univ))
    (hS : ContMDiffOn 𝓘(ℝ, F) (IB.prod IG) n S W) (hSΓ : ∀ c ∈ W, proj G P (S c) = Γ c s) :
    ContMDiffOn 𝓘(ℝ, F × ℝ) (IB.prod IG) n
      (fun z : F × ℝ ↦ horizontalLift A (Γ z.1) s (S z.1) z.2) (W ×ˢ univ) := by
  rintro ⟨c₀, t₀⟩ ⟨hc₀, -⟩
  -- The times to which transport is smooth in the parameter near `c₀`.
  set T : Set ℝ := {t | ∃ W' : Set F, IsOpen W' ∧ c₀ ∈ W' ∧ W' ⊆ W ∧
    ContMDiffOn 𝓘(ℝ, F) (IB.prod IG) n (fun c ↦ horizontalLift A (Γ c) s (S c) t) W'}
  have hstep (t₁ : ℝ) : ∃ ε > 0, ∀ t' ∈ ball t₁ ε, t' ∈ T → ball t₁ ε ⊆ T := by
    obtain ⟨ε, hε, h⟩ := hA.exists_contMDiffOn_horizontalLift_ball hn hW hΓ hSΓ hc₀ t₁
    refine ⟨ε, hε, fun t' ht' ⟨W', hW', hc₀', hW'W, hS'⟩ t ht ↦ ?_⟩
    obtain ⟨W'', hW'', hc₀'', hW''W, hL⟩ := h t' ht' W' hW' hc₀' hW'W hS'
    have hslice : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F × ℝ) n fun c : F ↦ (c, t) :=
      contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)
    have hLt := hL.comp (hslice.contMDiffOn (s := W'')) fun c hc ↦ ⟨hc, ht⟩
    exact ⟨W'', hW'', hc₀'', hW''W, hLt⟩
  have hTo : IsOpen T := Metric.isOpen_iff.2 fun t₁ ht₁ ↦ by
    obtain ⟨ε, hε, h⟩ := hstep t₁
    exact ⟨ε, hε, h t₁ (mem_ball_self hε) ht₁⟩
  have hTc : IsClosed T := isOpen_compl_iff.1 <| Metric.isOpen_iff.2 fun t₁ ht₁ ↦ by
    obtain ⟨ε, hε, h⟩ := hstep t₁
    exact ⟨ε, hε, fun t' ht' ht'T ↦ ht₁ (h t' ht' ht'T (mem_ball_self hε))⟩
  have hsT : s ∈ T := ⟨W, hW, hc₀, Subset.rfl, hS.congr fun c _ ↦
    horizontalLift_self A (Γ c) s (S c)⟩
  obtain ⟨W', hW', hc₀', hW'W, hS'⟩ : t₀ ∈ T := by
    rw [IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨s, hsT⟩]
    exact mem_univ t₀
  obtain ⟨ε, hε, h⟩ := hA.exists_contMDiffOn_horizontalLift_ball hn hW hΓ hSΓ hc₀ t₀
  obtain ⟨W'', hW'', hc₀'', -, hL⟩ := h t₀ (mem_ball_self hε) W' hW' hc₀' hW'W hS'
  have hmem : (c₀, t₀) ∈ W'' ×ˢ ball t₀ ε := ⟨hc₀'', mem_ball_self hε⟩
  exact ((hL _ hmem).contMDiffAt ((hW''.prod isOpen_ball).mem_nhds hmem)).contMDiffWithinAt

end Family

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
  -- A ball around `c₀` in the target of the chart.
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (IB.isInteriorPoint_iff.mp hb₀))
  -- The chart segments from `c₀` to `c`, run with a smooth transition, stay in the ball.
  have hseg (c : EB) (hc : c ∈ ball c₀ r) (t : ℝ) :
      c₀ + Real.smoothTransition t • (c - c₀) ∈ ball c₀ r :=
    (convex_ball c₀ r).add_smul_sub_mem (mem_ball_self hr) hc
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set Γ : EB → ℝ → B := fun c t ↦ φ.symm (c₀ + Real.smoothTransition t • (c - c₀))
  have hΓ : ContMDiffOn 𝓘(ℝ, EB × ℝ) IB ∞ (fun z : EB × ℝ ↦ Γ z.1 z.2) (ball c₀ r ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm b₀).comp
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_snd).smul
        (contDiff_fst.sub contDiff_const))).contMDiff.contMDiffOn
      fun z hz ↦ hrV (hseg z.1 hz.1 z.2)
  have hF := hA.contMDiffOn_horizontalLift_param (n := ⊤) le_top isOpen_ball
    (hΓ.of_le (by exact_mod_cast le_top)) (s := 0) contMDiffOn_const
    (fun c _ ↦ by simpa [Γ, φ, c₀] using hy₀)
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
