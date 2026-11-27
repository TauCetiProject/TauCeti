/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.FrameDeriv
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.BasisChange
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FrameBound
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Closed
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# The smooth vectors are complete

Let `π` be a strongly continuous representation of a real Lie group `G` on a Banach space `V`:
every orbit map `g ↦ π g v` is continuous. For a basis `b` of the Lie algebra, the smooth
vectors with the topology of the word seminorms `P_k(v) = ∑_{|w| ≤ k} ‖dπ(b_w) v‖`
(`ContRepresentation.LieSmoothSpace I π b`) form a complete space
(`ContRepresentation.LieSmoothSpace.completeSpace_basis`). When `[NormedAlgebra ℝ 𝕜]` and
`[IsScalarTower ℝ 𝕜 V]`, the same holds for any finite family `X` of left-invariant derivations
spanning the Lie algebra (`ContRepresentation.LieSmoothSpace.completeSpace`). That space is
already Hausdorff and metrizable (`ContRepresentation.LieSmoothSpace.instMetrizableSpace`), and
locally convex over `ℝ` when `[NormedSpace ℝ 𝕜] [IsScalarTower ℝ 𝕜 V]`
(`ContRepresentation.LieSmoothSpace.instLocallyConvexSpace`); with those hypotheses it is a
Fréchet space.

Let `(uₙ)` be Cauchy for every `P_k`. Then for every word `w` the vectors `dπ(X_w) uₙ` converge
in `V`, say to `z_w`, and we put `v = z_[]`.

* *The limit `v` is smooth.* The orbit maps `φₙ = (g ↦ π g uₙ)` are smooth, and their iterated
  derivatives along the left-invariant vector fields of `X` are the orbit maps of the
  `dπ(X_w) uₙ`. The operators `π g` are uniformly bounded on compact sets (Banach–Steinhaus), so
  by the comparison of chart derivatives with frame derivatives
  (`IsLocalFrameOn.exists_norm_iteratedFDerivWithin_extChartAt_symm_le`) the coordinate
  derivatives of the `φₙ` are uniformly Cauchy on compact subsets of every chart target. By the
  completeness of the weak Whitney topology
  (`ContMDiffMap.exists_chartIteratedFDeriv_eq_of_tendstoLocallyUniformlyOn`) their limit is a
  smooth map, which is the orbit map of `v`.
* *The derived actions pass to the limit.* If smooth vectors `vₙ → v` and `dπ(Y) vₙ → z` in `V`,
  then `lieDerivative π Y v = z`: along the one-parameter subgroup `t ↦ exp(tY)` the derivatives
  `π(exp tY) dπ(Y) vₙ` converge locally uniformly to `π(exp tY) z`, so the limit
  `t ↦ π(exp tY) v` has derivative `z` at `0`. By induction on words, `dπ(X_w) v = z_w`, hence
  `uₙ → v` for every `P_k` (`ContRepresentation.lieDerivative_eq_of_tendsto`).

## Main results

* `ContRepresentation.LieSmoothSpace.exists_norm_iteratedFDerivWithin_orbit_le`: on a compact
  subset of a chart target, the coordinate derivatives of order `m` of the orbit map of a smooth
  vector `v` are bounded by a constant times `P_m(v)`.
* `ContRepresentation.LieSmoothSpace.completeSpace_basis`: for a strongly continuous
  representation on a Banach space and a basis `b` of the Lie algebra, `LieSmoothSpace I π b` is
  complete.
* `ContRepresentation.LieSmoothSpace.completeSpace`: the same for any finite family `X` spanning
  the Lie algebra, when `[NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V]`.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §§2.1–2.4.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ContRepresentation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V}
  {ι : Type*}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The left-invariant frame -/

/-- **Frame derivatives of orbit maps.** The iterated derivatives of the orbit map
`g ↦ π g v` of a smooth vector along the left-invariant vector fields of a family `X` of
left-invariant derivations are the orbit maps of the derived actions `dπ(X_w) v` of words. -/
theorem frameDerivWord_orbit [BoundarylessManifold I G]
    (X : ι → LeftInvariantDerivation I G) (w : List ι)
    (v : lieSmoothVectors I π) :
    frameDerivWord I (fun j ↦ mulInvariantVectorField
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (X j))) w (fun g ↦ π g (v : V)) =
      fun g ↦ π g (wordAction I π X w v : V) := by
  induction w with
  | nil =>
    rw [frameDerivWord_nil, wordAction_nil, one_apply_eq_self]
  | cons j w ih =>
    rw [frameDerivWord_cons, ih]
    funext g
    rw [frameDeriv_apply,
      ← ((mem_lieSmoothVectors I π).1 (wordAction I π X w v).property).apply_lieDerivative,
      wordAction_cons, mul_apply_eq_comp, coe_lieSmoothVectorsDerivative_apply]

/-! ### Completeness -/

namespace LieSmoothSpace

/-- **Chart derivatives of orbit maps are bounded by word seminorms.** For a basis `b` of the Lie
algebra, a chart `ψ = extChartAt I x`, an order `m` and a compact set `K` in the chart target,
there is `Q ≥ 0` with `‖D^m (g ↦ π g v) ∘ ψ⁻¹‖ ≤ Q * P_m(v)` on `K` for every smooth vector `v`.
So the orbit map is continuous from the word-seminorm topology to the topology of compact
convergence of all coordinate derivatives. -/
theorem exists_norm_iteratedFDerivWithin_orbit_le [I.Boundaryless] [CompleteSpace V]
    [Fintype ι] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) (x : G) (m : ℕ) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) :
    ∃ Q, 0 ≤ Q ∧ ∀ v : lieSmoothVectors I π, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ m ((fun g ↦ π g (v : V)) ∘ (extChartAt I x).symm)
        (extChartAt I x).target y‖ ≤ Q * wordSeminorm I π b m v := by
  -- The left-invariant vector fields of `b` are those of its image basis of `GroupLieAlgebra`.
  let b' := b.map (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint)
  obtain ⟨C, hC⟩ := IsLocalFrameOn.exists_norm_iteratedFDerivWithin_extChartAt_symm_le (F := V)
    (V := fun j ↦ mulInvariantVectorField (leftInvariantDerivationEquivGroupLieAlgebra
      (I := I) (G := G) BoundarylessManifold.isInteriorPoint (b j)))
    (isLocalFrameOn_mulInvariantVectorField b') isOpen_univ x m hK (by simpa using hKT)
  obtain ⟨B, hB0, hB⟩ := exists_norm_apply_le_of_isCompact hπ
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKT))
  refine ⟨max C 0 * B, mul_nonneg (le_max_right _ _) hB0, fun v y hy ↦ ?_⟩
  have hbound := hC (fun g ↦ π g (v : V))
    ((isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 v.property)).contMDiffOn
    (B * wordSeminorm I π b m v) (fun w hw z hz ↦ ?_) y hy
  · calc _ ≤ C * (B * wordSeminorm I π b m v) := hbound
      _ ≤ max C 0 * (B * wordSeminorm I π b m v) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hB0 (apply_nonneg _ _))
      _ = max C 0 * B * wordSeminorm I π b m v := by ring
  · rw [frameDerivWord_orbit]
    exact (hB _ ⟨z, hz, rfl⟩ _).trans
      (mul_le_mul_of_nonneg_left (norm_wordAction_le_wordSeminorm b hw v) hB0)

/-- For a sequence that is Cauchy for every word seminorm of a basis, the coordinate derivatives
of the orbit maps are uniformly Cauchy on compact subsets of every chart target. -/
private theorem uniformCauchySeqOn_iteratedFDerivWithin_orbit [I.Boundaryless] [CompleteSpace V]
    [Fintype ι] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) (u : ℕ → LieSmoothSpace I π b)
    (hu : ∀ k, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, seminormFamily I π b k (u m - u n) < ε)
    (x : G) (m : ℕ) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) :
    UniformCauchySeqOn (fun n y ↦ iteratedFDerivWithin ℝ m
      ((fun g ↦ π g ((u n).toSmooth : V)) ∘ (extChartAt I x).symm)
      (extChartAt I x).target y) atTop K := by
  obtain ⟨Q, hQ, hbd⟩ := exists_norm_iteratedFDerivWithin_orbit_le hπ b x m hK hKT
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hQδ⟩ := exists_pos_mul_lt hε Q
  obtain ⟨N, hN⟩ := hu m δ hδ
  refine ⟨N, fun n hn n' hn' y hy ↦ ?_⟩
  have hfs (v : lieSmoothVectors I π) : ContDiffWithinAt ℝ m
      ((fun g ↦ π g (v : V)) ∘ (extChartAt I x).symm) (extChartAt I x).target y :=
    ((((isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 v.property))
      |>.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
      |>.contDiffWithinAt (hKT hy)).of_le (by simp)
  have hd : ((fun g ↦ π g ((u n).toSmooth : V)) ∘ (extChartAt I x).symm) -
      ((fun g ↦ π g ((u n').toSmooth : V)) ∘ (extChartAt I x).symm) =
      (fun g ↦ π g ((u n - u n').toSmooth : V)) ∘ (extChartAt I x).symm := by
    funext z
    simp [toSmooth_sub]
  have hP := hN n hn n' hn'
  rw [seminormFamily_apply] at hP
  rw [dist_eq_norm, ← iteratedFDerivWithin_sub_apply (hfs _) (hfs _)
    (isOpen_extChartAt_target x).uniqueDiffOn (hKT hy), hd]
  calc _ ≤ Q * wordSeminorm I π b m (u n - u n').toSmooth := hbd _ y hy
    _ ≤ Q * δ := mul_le_mul_of_nonneg_left hP.le hQ
    _ < ε := hQδ

/-- The limit of a sequence that is Cauchy for every word seminorm of a basis is a smooth
vector. -/
private theorem isLieSmoothVector_of_cauchy [I.Boundaryless] [CompleteSpace V] [Fintype ι]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (b : Module.Basis ι ℝ (LeftInvariantDerivation I G))
    (u : ℕ → LieSmoothSpace I π b)
    (hu : ∀ k, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, seminormFamily I π b k (u m - u n) < ε)
    {v : V} (hv : Tendsto (fun n ↦ ((u n).toSmooth : V)) atTop (𝓝 v)) :
    IsLieSmoothVector I π v := by
  let f (n : ℕ) : C^∞⟮I, G; 𝓘(ℝ, V), V⟯ :=
    ⟨fun g ↦ π g ((u n).toSmooth : V),
      (isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 (u n).toSmooth.property)⟩
  let D (x : G) (m : ℕ) (n : ℕ) (y : E) : E [×m]→L[ℝ] V :=
    iteratedFDerivWithin ℝ m (f n ∘ (extChartAt I x).symm) (extChartAt I x).target y
  have hUC (x : G) (m : ℕ) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) :
      UniformCauchySeqOn (D x m) atTop K :=
    uniformCauchySeqOn_iteratedFDerivWithin_orbit hπ b u hu x m hK hKT
  let q (x : G) (y : E) : FormalMultilinearSeries ℝ E V := fun m ↦
    limUnder atTop fun n ↦ D x m n y
  have hq (x : G) (m : ℕ) (_ : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)) :
      TendstoLocallyUniformlyOn (fun n y ↦ D x m n y) (fun y ↦ q x y m) atTop
        (extChartAt I x).target := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_extChartAt_target x)]
    intro K hKT hK
    exact (hUC x m hK hKT).tendstoUniformlyOn_of_tendsto fun y hy ↦
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((hUC x m hK hKT).cauchySeq hy))
  obtain ⟨h, hh⟩ :=
    ContMDiffMap.exists_chartIteratedFDeriv_eq_of_tendstoLocallyUniformlyOn (r := ⊤) (f := f) hq
  have heq : (fun g ↦ π g v) = h := by
    funext g
    have hz : extChartAt I g g ∈ (extChartAt I g).target := mem_extChartAt_target g
    have h1 := (congrArg (fun L ↦ L Fin.elim0) (hh g 0 (by simp) ⟨_, hz⟩)).symm.trans
      (ContMDiffMap.chartIteratedFDeriv_zero_apply h g ⟨_, hz⟩ Fin.elim0)
    simp only [extChartAt_to_inv] at h1
    have h2 : Tendsto (fun n ↦ D g 0 n (extChartAt I g g) Fin.elim0) atTop
        (𝓝 (q g (extChartAt I g g) 0 Fin.elim0)) :=
      ((continuous_eval_const Fin.elim0).tendsto _).comp ((hq g 0 (by simp)).tendsto_at hz)
    simp only [D, iteratedFDerivWithin_zero_apply, Function.comp_apply, extChartAt_to_inv] at h2
    rw [← h1]
    exact tendsto_nhds_unique (((π g).continuous.tendsto v).comp hv) h2
  rw [isLieSmoothVector_iff, heq]
  exact h.contMDiff

/-- **The smooth vectors are complete, for a basis.** For a strongly continuous
representation of a real Lie group on a Banach space and a basis `b` of the Lie algebra, the
smooth vectors with the topology of the word seminorms of `b` are complete. -/
theorem completeSpace_basis [I.Boundaryless] [CompleteSpace V] [Fintype ι]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) :
    CompleteSpace (LieSmoothSpace I π b) := by
  rw [(withSeminorms I π b).completeSpace_iff]
  intro u hu
  have hcau (w : List ι) : CauchySeq fun n ↦ (wordAction I π b w (u n).toSmooth : V) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu w.length ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [seminormFamily_apply] at hmn
    rw [dist_eq_norm, ← Submodule.coe_sub, ← map_sub, ← toSmooth_sub]
    exact (norm_wordAction_le_wordSeminorm b le_rfl _).trans_lt hmn
  choose z hz using fun w ↦ cauchySeq_tendsto_of_complete (hcau w)
  have hv : Tendsto (fun n ↦ ((u n).toSmooth : V)) atTop (𝓝 (z [])) := by
    simpa only [wordAction_nil, one_apply_eq_self] using hz []
  have hvs := isLieSmoothVector_of_cauchy hπ b u hu hv
  have hw (w : List ι) :
      (wordAction I π b w ⟨z [], (mem_lieSmoothVectors I π).2 hvs⟩ : V) = z w := by
    induction w with
    | nil =>
      rw [wordAction_nil, one_apply_eq_self]
    | cons j w ih =>
      rw [wordAction_cons, mul_apply_eq_comp, coe_lieSmoothVectorsDerivative_apply]
      exact lieDerivative_eq_of_tendsto hπ (b j)
        (fun n ↦ (mem_lieSmoothVectors I π).1 (wordAction I π b w (u n).toSmooth).property)
        (ih ▸ hz w) (by
          simpa only [wordAction_cons, mul_apply_eq_comp, coe_lieSmoothVectorsDerivative_apply]
            using hz (j :: w))
  refine ⟨ofSmooth ⟨z [], (mem_lieSmoothVectors I π).2 hvs⟩, tendsto_nhds.2 fun k ↦ ?_⟩
  simp only [seminormFamily_apply, toSmooth_sub, wordSeminorm_apply]
  rw [show (0 : ℝ) = ∑ _ : BoundedWord ι k, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun bw _ ↦ ?_
  simp only [map_sub, Submodule.coe_sub, hw]
  exact tendsto_iff_norm_sub_tendsto_zero.1 (hz _)

/-- **The smooth vectors are complete.** For a strongly continuous representation of a real Lie
group on a Banach space and a family `X` of left-invariant derivations spanning the Lie algebra,
the smooth vectors with the topology of the word seminorms of `X` are complete. Since
`LieSmoothSpace I π X` is metrizable and, under these hypotheses, locally convex over `ℝ`, it is a
Fréchet space. -/
theorem completeSpace [I.Boundaryless] [CompleteSpace V] [Fintype ι] [NormedAlgebra ℝ 𝕜]
    [IsScalarTower ℝ 𝕜 V] (hπ : ∀ v, Continuous fun g ↦ π g v)
    {X : ι → LeftInvariantDerivation I G} (hX : Submodule.span ℝ (range X) = ⊤) :
    CompleteSpace (LieSmoothSpace I π X) := by
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  have := completeSpace_basis hπ b
  let e := changeFamilyCLE I π (X := X) (Y := ⇑b) (by rw [hX, b.span_eq])
  exact (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).2 this

end LieSmoothSpace

end ContRepresentation
