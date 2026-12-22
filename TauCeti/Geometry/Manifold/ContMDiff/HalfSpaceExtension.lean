/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-!
# Extending smooth functions on `B × [0, ∞)` across the boundary

Let `B` be a smooth Hausdorff σ-compact manifold without boundary. A vector-valued function which
is `C^n`, `n ≤ ∞`, on the part of `B × ℝ` of nonnegative height, or only near a closed subset `K`
of it, agrees on that part of `K` with a `C^n` function on `B × ℝ`
(`ContMDiffOn.exists_contMDiff_eqOn_prod_Ici`). In particular a function on a collar
`B × [0, 1)` extends to `B × ℝ` after restricting it to `B × [0, t]`, `t < 1`.

Near a point of height zero the function is extended in a chart of `B` by Seeley's extension
(`TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace`); the local extensions are patched
by a partition of unity.

## References

* R. T. Seeley, *Extension of `C^∞` functions defined in a half space*,
  Proc. Amer. Math. Soc. **15** (1964), 625–626.
-/

public section

open Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {n : ℕ∞} {f : B × ℝ → F} {U K : Set (B × ℝ)}

open TauCeti.HalfSpaceExtension in
/-- Near a point of height zero, a function which is `C^n` at nonnegative heights agrees there with
a `C^n` function on a neighbourhood. -/
private theorem ContMDiffOn.exists_eqOn_nhds_prod_Ici
    (hf : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) n f (U ∩ univ ×ˢ Ici 0)) (hU : IsOpen U)
    {b : B} (hb : (b, 0) ∈ U) :
    ∃ V ∈ 𝓝 (b, (0 : ℝ)), ∃ g : B × ℝ → F, ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) n g V ∧
      EqOn g f (V ∩ univ ×ˢ Ici 0) := by
  have : IsManifold I n B := .of_le (n := ∞) (by exact_mod_cast le_top)
  let φ := extChartAt I b
  let σ : ℝ × E → B × ℝ := fun q ↦ (φ.symm q.2, q.1)
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ × E) (I.prod 𝓘(ℝ)) n σ (univ ×ˢ φ.target) :=
    ((contMDiffOn_extChartAt_symm b).comp contDiff_snd.contMDiff.contMDiffOn
      fun _ ↦ And.right).prodMk contDiff_fst.contMDiff.contMDiffOn
  have hT : IsOpen (univ ×ˢ φ.target : Set (ℝ × E)) :=
    isOpen_univ.prod (isOpen_extChartAt_target b)
  have hs : univ ×ˢ φ.target ∩ σ ⁻¹' U ∈ 𝓝 ((0 : ℝ), φ b) :=
    (hσ.continuousOn.isOpen_inter_preimage hT hU).mem_nhds
      ⟨⟨mem_univ _, mem_extChartAt_target b⟩, by simpa [σ, φ] using hb⟩
  obtain ⟨g, r, hr, -, hg, hgf⟩ := exists_contDiff_eqOn_upperHalfSpace (f := f ∘ σ) (n := n)
    (contMDiffOn_iff_contDiffOn.1 (hf.comp (hσ.mono (inter_subset_left.trans inter_subset_left))
      fun _ hq ↦ ⟨hq.1.2, mem_univ _, mem_upperHalfSpace.1 hq.2⟩)) hs
  have hτ : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × E) n (fun z : B × ℝ ↦ (z.2, φ z.1))
      (φ.source ×ˢ univ) :=
    contMDiffOn_snd.prodMk_space
      (contMDiffOn_extChartAt.comp contMDiffOn_fst fun z hz ↦ by simpa [φ] using hz.1)
  refine ⟨φ.source ×ˢ univ ∩ (fun z ↦ (z.2, φ z.1)) ⁻¹' Metric.ball (0, φ b) r,
    (hτ.continuousOn.isOpen_inter_preimage ((isOpen_extChartAt_source b).prod isOpen_univ)
      Metric.isOpen_ball).mem_nhds ⟨⟨mem_extChartAt_source b, mem_univ _⟩, Metric.mem_ball_self hr⟩,
    fun z ↦ g (z.2, φ z.1), hg.contMDiff.comp_contMDiffOn (hτ.mono inter_subset_left), ?_⟩
  rintro ⟨x, t⟩ ⟨⟨⟨hx, -⟩, hxr⟩, -, ht⟩
  exact (hgf ⟨hxr, mem_upperHalfSpace.2 ht⟩).trans (by simp [σ, φ.left_inv hx])

/-- **Extending a smooth function across the boundary of `B × [0, ∞)`.** Let `B` be a smooth
Hausdorff σ-compact manifold without boundary, and let `f` be a function on `B × ℝ` whose
restriction to the points of nonnegative height in an open set `U` is `C^n`, `n ≤ ∞`. If `K ⊆ U` is
closed in `B × ℝ`, then `f` agrees at the points of `K` of nonnegative height with a function which
is `C^n` on the whole of `B × ℝ`. -/
theorem ContMDiffOn.exists_contMDiff_eqOn_prod_Ici [T2Space B] [SigmaCompactSpace B]
    (hf : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) n f (U ∩ univ ×ˢ Ici 0)) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ g : B × ℝ → F, ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) n g ∧ EqOn g f (K ∩ univ ×ˢ Ici 0) := by
  let t (z : B × ℝ) : Set F := {v | z ∈ K ∩ univ ×ˢ Ici 0 → v = f z}
  have ht (z : B × ℝ) : Convex ℝ (t z) := by
    by_cases hz : z ∈ K ∩ univ ×ˢ Ici 0
    · rw [show t z = {f z} from Set.ext fun v ↦ by
        simp only [t, hz, true_imp_iff, mem_ofPred_eq, mem_singleton_iff]]
      exact convex_singleton _
    · rw [show t z = univ from Set.ext fun v ↦ by
        simp only [t, hz, false_imp_iff, mem_ofPred_eq, mem_univ]]
      exact convex_univ
  suffices hloc : ∀ z, ∃ V ∈ 𝓝 z, ∃ g : B × ℝ → F,
      ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) n g V ∧ ∀ y ∈ V, g y ∈ t y by
    obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I.prod 𝓘(ℝ)) ht hloc
    exact ⟨g, g.contMDiff, fun z hz ↦ hg z hz⟩
  intro z
  by_cases hz : z ∈ K ∩ univ ×ˢ Ici 0
  · obtain ⟨b, s⟩ := z
    rcases (show (0 : ℝ) ≤ s from hz.2.2).eq_or_lt with rfl | hs
    · obtain ⟨V, hV, g, hg, hgf⟩ := hf.exists_eqOn_nhds_prod_Ici hU (hKU hz.1)
      exact ⟨V, hV, g, hg, fun y hy hyK ↦ hgf ⟨hy, hyK.2⟩⟩
    · exact ⟨U ∩ univ ×ˢ Ioi 0, (hU.inter (isOpen_univ.prod isOpen_Ioi)).mem_nhds
        ⟨hKU hz.1, mem_univ _, hs⟩, f, hf.mono (inter_subset_inter_right _
          (prod_mono_right Ioi_subset_Ici_self)), fun _ _ _ ↦ rfl⟩
  · exact ⟨_, (hK.inter (isClosed_univ.prod isClosed_Ici)).isOpen_compl.mem_nhds hz, 0,
      contMDiffOn_const, fun y hy hyK ↦ absurd hyK hy⟩
