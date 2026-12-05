/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.Corners.TransverseCut
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import TauCeti.Topology.MetricSpace.CyclicDistanceCut
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic

/-!
# Generic cut-offs of the distance cut

Abouzaid's finite-dimensional approximation of the free loop space of a Riemannian manifold `M`
cuts the cyclic tuples of points by bounds on the consecutive distances,

`𝓛ⁿM = {q ∈ Mⁿ⁺¹ | d(qᵢ, qᵢ₋₁) ≤ δᵢ for every i}`

(`TauCeti.cyclicDistanceCut`). Near a tuple `q` of the cut, only the inequalities on the *active*
edges matter, those with `d(qᵢ, qᵢ₋₁) = δᵢ`; the others hold strictly nearby. The cut is a manifold
with corners when, at each of its tuples `q`, the active edge lengths have linearly independent
differentials, that is, when `q` is a regular point of the map `q ↦ (d(qᵢ, qᵢ₋₁))_{i ∈ S}` for the
set `S` of active edges (Abouzaid, Lemma 3.2.6). This transversality condition fails for some
cut-offs: for two vertices the two edges have the same length, and in the Euclidean plane the
cut-offs `(1, 1, 1, 1)` admit the tuple `(0, e, 0, e)`, at which the alternating sum of the four
edge lengths has zero differential.

This file proves that the condition holds for almost every choice of cut-offs, as long as the
active edges are shorter than a radius `ρ` at which every tangent ball is a normal domain
(`TauCeti.Manifold.ae_forall_isRegularPoint_dist_sub_one`). There the distance is smooth away
from the diagonal (`TauCeti.Manifold.contMDiffAt_toReal_edist`), so by Sard's theorem the values
of the edge lengths of `S` at their critical points form a null set of `ℝ^S`
(`TauCeti.isNullSet_image_of_not_isRegularPoint_of_contMDiffAt`). Its preimage under the
restriction `ℝⁿ⁺¹ → ℝ^S`, a surjective linear map, is null, and so is the finite union over `S`.
An edge of length zero is never active for cut-offs with nonzero entries.

Hence generic cut-offs exist in every box
(`TauCeti.Manifold.exists_forall_isRegularPoint_dist_sub_one`), and the cut-offs `δⁿ` of all the
stages of the approximation can be chosen generic, inside `(ε/2, ε)` for a given `ε ≤ ρ`, and
growing from each stage to the next, `δⁿᵢ ≤ δⁿ⁺¹ⱼ`
(`TauCeti.Manifold.exists_cutoffs_forall_isRegularPoint_dist_sub_one`). The growth is the
condition under which repeating the first vertex maps each cut into the next
(`TauCeti.cyclicDistanceCutFunctor`).

**The corner charts.** For positive regular cut-offs below `ρ`, the cut is a smooth manifold with
corners of dimension `(n + 1) dim M` (`TauCeti.Manifold.isManifold_cyclicDistanceCut`), for the
atlas `TauCeti.Manifold.cyclicDistanceCutChartedSpace`, and its inclusion into `Mⁿ⁺¹` is smooth
(`TauCeti.Manifold.contMDiff_subtypeVal_cyclicDistanceCut`). The cut is the domain
`{q | δᵢ² - d(qᵢ, qᵢ₋₁)² ≥ 0 for every i}` cut out by finitely many inequalities, and the charts are
the preferred charts `TauCeti.transverseCutChartAt` of that domain, read through the identification
of the two sets (`TauCeti.Manifold.cyclicDistanceCutChartedSpace_chartAt`). The squared distance is
used because it is smooth wherever the edges are shorter than `ρ`, including on the diagonal, where
the distance itself is not; the cut lies in that open set since `δᵢ < ρ`. At a tuple `q`, the active
constraints are the saturated edges, and the differential of `δᵢ² - d(qᵢ, qᵢ₋₁)²` there is `-2 δᵢ`
times that of the edge length. Since `δᵢ ≠ 0`, the regularity of the lengths of the saturated edges,
the surjectivity of their joint differential, makes the differentials of the active constraints
linearly independent, which is the transversality that the corner charts need. So the cut is a
manifold with corners for almost every choice of cut-offs
(`TauCeti.Manifold.ae_exists_isManifold_cyclicDistanceCut`), and at every stage for the cut-offs of
`TauCeti.Manifold.exists_cutoffs_forall_isRegularPoint_dist_sub_one`
(`TauCeti.Manifold.exists_cutoffs_isManifold_cyclicDistanceCut`). When `M` is compact, the cut is a
compact space by the `CompactSpace` instance on `TauCeti.cyclicDistanceCut`, from
`TauCeti.isCompact_cyclicDistanceCut` in `TauCeti.Topology.MetricSpace.CyclicDistanceCut`.

## Main results

* `TauCeti.Manifold.contMDiffAt_dist_apply_sub_one`: the length of an edge of a cyclic tuple is
  smooth where it is positive and less than `ρ`.
* `TauCeti.Manifold.ae_forall_isRegularPoint_dist_sub_one`: for almost every choice of cut-offs,
  every tuple is a regular point of the lengths of the edges it saturates, when these are shorter
  than `ρ`.
* `TauCeti.Manifold.exists_forall_isRegularPoint_dist_sub_one`: such cut-offs exist in every box.
* `TauCeti.Manifold.exists_cutoffs_forall_isRegularPoint_dist_sub_one`: generic cut-offs for all
  the stages, in `(ε/2, ε)` and growing from each stage to the next.
* `TauCeti.Manifold.cyclicDistanceCutChartedSpace`, `TauCeti.Manifold.isManifold_cyclicDistanceCut`:
  for positive regular cut-offs below `ρ`, the cut is a smooth manifold with corners.
* `TauCeti.Manifold.cyclicDistanceCutChartedSpace_chartAt`,
  `TauCeti.Manifold.cyclicDistanceCutChartedSpace_atlas`: its charts are the preferred charts of
  the squared cut.
* `TauCeti.Manifold.contMDiff_subtypeVal_cyclicDistanceCut`: its inclusion into `Mⁿ⁺¹` is smooth.
* `TauCeti.Manifold.ae_exists_isManifold_cyclicDistanceCut`,
  `TauCeti.Manifold.exists_cutoffs_isManifold_cyclicDistanceCut`: for almost every choice of
  cut-offs, and for monotone cut-offs of all the stages in `(ε/2, ε)`, the cuts are smooth
  manifolds with corners.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry
  and topology*, IRMA Lect. Math. Theor. Phys. 24 (2015), Lemma 3.2.6 and Exercise 3.2.7, due
  to Kragh (the cut is a manifold with corners for generic cut-offs, and not for the cut-offs
  `(1, 1, 1, 1)` in the plane).
-/

public section

open Bundle Function Metric MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {ρ : ℝ} {n : ℕ}

/-- The length `d(qᵢ, qᵢ₋₁)` of an edge of a cyclic tuple is smooth in the tuple wherever it is
positive and less than a radius `ρ` at which every tangent ball is a normal domain. -/
theorem contMDiffAt_dist_apply_sub_one (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ))
    {q : Fin (n + 1) → M} {i : Fin (n + 1)} (hpos : 0 < dist (q i) (q (i - 1)))
    (hlt : dist (q i) (q (i - 1)) < ρ) :
    ContMDiffAt (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ) ∞
      (fun q : Fin (n + 1) → M ↦ dist (q i) (q (i - 1))) q := by
  have hpair : ContMDiffAt (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (I.prod I) ∞
      (fun q : Fin (n + 1) → M ↦ (q i, q (i - 1))) q :=
    contMDiffAt_apply.prodMk contMDiffAt_apply
  have hd := contMDiffAt_toReal_edist isOpen_univ (fun x _ ↦ hρ x) (mem_univ (q i))
    (by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]) (dist_pos.1 hpos)
  exact (hd.comp q hpair).congr_of_eventuallyEq (.of_forall fun _ ↦ dist_edist _ _)

/-- For a fixed set `S` of edges, the cut-offs at which some tuple saturating the edges of `S`,
of positive lengths less than `ρ`, is a critical point of their lengths form a null set. -/
private theorem ae_forall_isRegularPoint_dist_sub_one_of_ne_zero [SecondCountableTopology M]
    (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ)) (S : Finset (Fin (n + 1))) :
    ∀ᵐ δ : Fin (n + 1) → ℝ, ∀ q : Fin (n + 1) → M,
      (∀ i ∈ S, dist (q i) (q (i - 1)) = δ i ∧ δ i < ρ) → (∀ i ∈ S, δ i ≠ 0) →
        IsRegularPoint (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ)
          (fun q : Fin (n + 1) → M ↦ fun i : S ↦ dist (q i) (q (i - 1))) q := by
  set f : (Fin (n + 1) → M) → S → ℝ := fun q i ↦ dist (q i) (q (i - 1))
  -- The critical values of the edge lengths of `S`, where these are smooth, are null by Sard.
  set C := f '' {q | (∀ i ∈ S, 0 < dist (q i) (q (i - 1)) ∧ dist (q i) (q (i - 1)) < ρ) ∧
    ¬ IsRegularPoint (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ) f q}
  have hC : volume C = 0 := by
    rw [← isNullSet_modelWithCornersSelf_iff volume]
    refine isNullSet_image_of_not_isRegularPoint_of_contMDiffAt (n := ∞)
      (by simp) (fun q hq ↦ ?_) fun q hq ↦ hq.2
    exact contMDiffAt_pi_module_iff.2 fun i ↦
      contMDiffAt_dist_apply_sub_one hρ (hq.1 i i.property).1 (hq.1 i i.property).2
  -- Their preimage under the restriction `ℝⁿ⁺¹ → ℝ^S`, a surjective linear map, is null.
  have hsurj : Surjective (LinearMap.funLeft ℝ ℝ ((↑) : S → Fin (n + 1))) :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  have hpre := ((LinearMap.funLeft ℝ ℝ ((↑) : S → Fin (n + 1))).quasiMeasurePreserving_of_surjective
    hsurj volume volume).preimage_null hC
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hpre] with δ hδ q hq h0
  by_contra hreg
  refine hδ ⟨q, ⟨fun i hi ↦ ?_, hreg⟩, funext fun i ↦ (hq i i.property).1⟩
  rw [(hq i hi).1]
  exact ⟨(dist_nonneg.trans_eq (hq i hi).1).lt_of_ne' (h0 i hi), (hq i hi).2⟩

/-- **Generic cut-offs of the distance cut.** Let `ρ` be a radius at which every tangent ball of
`M` is a normal domain. For almost every `δ ∈ ℝⁿ⁺¹`, every cyclic tuple `q` is a regular point of
the lengths `q ↦ (d(qᵢ, qᵢ₋₁))_{i ∈ S}` of any set `S` of edges it saturates, `d(qᵢ, qᵢ₋₁) = δᵢ`,
provided these are shorter than `ρ`. Applied to the set of active edges at a tuple of the cut
`TauCeti.cyclicDistanceCut δ`, this is the transversality of the inequalities cutting it out. -/
theorem ae_forall_isRegularPoint_dist_sub_one [SecondCountableTopology M]
    (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ)) :
    ∀ᵐ δ : Fin (n + 1) → ℝ, ∀ (S : Finset (Fin (n + 1))) (q : Fin (n + 1) → M),
      (∀ i ∈ S, dist (q i) (q (i - 1)) = δ i ∧ δ i < ρ) →
        IsRegularPoint (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ)
          (fun q : Fin (n + 1) → M ↦ fun i : S ↦ dist (q i) (q (i - 1))) q := by
  have hzero (i : Fin (n + 1)) : ∀ᵐ δ : Fin (n + 1) → ℝ, δ i ≠ 0 :=
    Measure.ae_eval_ne _ i 0
  filter_upwards [ae_all_iff.2 (ae_forall_isRegularPoint_dist_sub_one_of_ne_zero hρ),
    ae_all_iff.2 hzero] with δ hδS hδ0 S q hq
  exact hδS S q hq fun i _ ↦ hδ0 i

/-- Generic cut-offs exist in every box: if `aᵢ < bᵢ` for every `i`, some `δ` with
`aᵢ < δᵢ < bᵢ` makes every cyclic tuple a regular point of the lengths of any set of edges it
saturates, when these are shorter than `ρ`. -/
theorem exists_forall_isRegularPoint_dist_sub_one [SecondCountableTopology M]
    (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ)) {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i < b i) :
    ∃ δ : Fin (n + 1) → ℝ, (∀ i, δ i ∈ Ioo (a i) (b i)) ∧
      ∀ (S : Finset (Fin (n + 1))) (q : Fin (n + 1) → M),
        (∀ i ∈ S, dist (q i) (q (i - 1)) = δ i ∧ δ i < ρ) →
          IsRegularPoint (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ)
            (fun q : Fin (n + 1) → M ↦ fun i : S ↦ dist (q i) (q (i - 1))) q := by
  have hbox : volume (univ.pi fun i ↦ Ioo (a i) (b i)) ≠ 0 := by
    simp [Real.volume_pi_Ioo, Finset.prod_ne_zero_iff, hab]
  obtain ⟨δ, hδ, hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hbox
    (ae_restrict_of_ae (ae_forall_isRegularPoint_dist_sub_one hρ))
  exact ⟨δ, fun i ↦ hδ i (mem_univ i), hreg⟩

/-- **Generic cut-offs for all the stages of the approximation.** For `0 < ε ≤ ρ`, where every
tangent ball of radius `ρ` is a normal domain, there are cut-offs `δ r ∈ ℝʳ⁺¹` for every stage
`r`, with entries in `(ε/2, ε)` and growing from each stage to the next, `δ r i ≤ δ (r + 1) j`,
such that at every stage every cyclic tuple is a regular point of the lengths of any set of
edges it saturates. -/
theorem exists_cutoffs_forall_isRegularPoint_dist_sub_one [SecondCountableTopology M]
    (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ)) {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ∃ δ : ∀ r : ℕ, Fin (r + 1) → ℝ, (∀ r i, δ r i ∈ Ioo (ε / 2) ε) ∧
      (∀ r i j, δ r i ≤ δ (r + 1) j) ∧
      ∀ (r : ℕ) (S : Finset (Fin (r + 1))) (q : Fin (r + 1) → M),
        (∀ i ∈ S, dist (q i) (q (i - 1)) = δ r i) →
          IsRegularPoint (ModelWithCorners.pi fun _ : Fin (r + 1) ↦ I) 𝓘(ℝ, S → ℝ)
            (fun q : Fin (r + 1) → M ↦ fun i : S ↦ dist (q i) (q (i - 1))) q := by
  -- Stage `r` takes its cut-offs in `(ε - ε / 2 ^ (r + 1), ε - ε / 2 ^ (r + 2))`. These
  -- intervals are nonempty, lie in `[ε / 2, ε)`, and each ends where the next begins.
  have hab (r : ℕ) : ε - ε / 2 ^ (r + 1) < ε - ε / 2 ^ (r + 1 + 1) := by
    have : ε / 2 ^ (r + 1 + 1) < ε / 2 ^ (r + 1) :=
      div_lt_div_of_pos_left hε (by positivity) (pow_lt_pow_right₀ one_lt_two (by omega))
    linarith
  have hhalf (r : ℕ) : ε / 2 ≤ ε - ε / 2 ^ (r + 1) := by
    have : ε / 2 ^ (r + 1) ≤ ε / 2 :=
      div_le_div_of_nonneg_left hε.le two_pos (le_self_pow₀ one_le_two (by omega))
    linarith
  have hstage (r : ℕ) := exists_forall_isRegularPoint_dist_sub_one (n := r) hρ
    (a := fun _ ↦ ε - ε / 2 ^ (r + 1)) (b := fun _ ↦ ε - ε / 2 ^ (r + 1 + 1)) fun _ ↦ hab r
  choose δ hδ hreg using hstage
  have hlt (r : ℕ) (i : Fin (r + 1)) : δ r i < ε :=
    (hδ r i).2.trans (sub_lt_self ε (by positivity))
  refine ⟨δ, fun r i ↦ ⟨(hhalf r).trans_lt (hδ r i).1, hlt r i⟩,
    fun r i j ↦ ((hδ r i).2.trans (hδ (r + 1) j).1).le,
    fun r S q hq ↦ hreg r S q fun i hi ↦ ⟨hq i hi, (hlt r i).trans_le hερ⟩⟩

/-! ### The distance cut as a manifold with corners -/

section Corners

/-- At a tuple `q` whose saturated edges have regular lengths, the squared constraints
`δᵢ² - d(qᵢ, qᵢ₋₁)²` active at `q` have linearly independent differentials: the differential of
an active constraint is `-2 δᵢ` times the differential of the edge length. -/
theorem linearIndependent_mvfderiv_sq_sub_sq (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ))
    {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, 0 < δ i) (hδρ : ∀ i, δ i < ρ)
    (hreg : ∀ (S : Finset (Fin (n + 1))) (q : Fin (n + 1) → M),
      (∀ i ∈ S, dist (q i) (q (i - 1)) = δ i) →
        IsRegularPoint (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ)
          (fun q : Fin (n + 1) → M ↦ fun i : S ↦ dist (q i) (q (i - 1))) q)
    (q : Fin (n + 1) → M) :
    LinearIndependent ℝ fun i : {i // δ i ^ 2 - dist (q i) (q (i - 1)) ^ 2 = 0} ↦
      mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
        (fun q : Fin (n + 1) → M ↦ δ i ^ 2 - dist (q i) (q (i - 1)) ^ 2) q := by
  classical
  set K := {i // δ i ^ 2 - dist (q i) (q (i - 1)) ^ 2 = 0}
  -- The active constraints are the saturated edges.
  have hK (k : K) : dist (q k) (q (k - 1)) = δ k :=
    (pow_left_inj₀ dist_nonneg (hδ k).le two_ne_zero).1 (sub_eq_zero.1 k.property).symm
  set S : Finset (Fin (n + 1)) := {i | dist (q i) (q (i - 1)) = δ i}
  set g : (Fin (n + 1) → M) → S → ℝ := fun q i ↦ dist (q i) (q (i - 1))
  have hsurj := hreg S q fun i hi ↦ (Finset.mem_filter.1 hi).2
  have hg : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ) g q :=
    (contMDiffAt_pi_module_iff.2 fun i ↦ contMDiffAt_dist_apply_sub_one hρ
      (by rw [(Finset.mem_filter.1 i.property).2]; exact hδ i)
      (by rw [(Finset.mem_filter.1 i.property).2]; exact hδρ i)).mdifferentiableAt (by simp)
  let j : K → S := fun k ↦ ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hK k⟩⟩
  -- The differential of an active constraint, through the edge lengths of `S`.
  have hd (k : K) (v) : mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
      (fun q : Fin (n + 1) → M ↦ δ k ^ 2 - dist (q k) (q (k - 1)) ^ 2) q v =
        -(2 * δ k) * NormedSpace.fromTangentSpace (g q)
          (mfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ) g q v) (j k) := by
    have hφ : HasFDerivAt (fun y : S → ℝ ↦ δ k ^ 2 - y (j k) ^ 2)
        ((-(2 * δ k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) (j k)) (g q) := by
      have := ((hasFDerivAt_apply (𝕜 := ℝ) (j k) (g q)).pow 2).const_sub (δ k ^ 2)
      convert this using 1
      ext y
      simp [g, j, hK k]
    have hcomp : (fun q : Fin (n + 1) → M ↦ δ k ^ 2 - dist (q k) (q (k - 1)) ^ 2) =
        (fun y : S → ℝ ↦ δ k ^ 2 - y (j k) ^ 2) ∘ g := rfl
    rw [hcomp, mvfderiv_comp_apply q hφ.differentiableAt.mdifferentiableAt hg, mvfderiv_eq_fderiv,
      hφ.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply]
  -- So the active differentials are nonzero multiples of distinct components of the
  -- surjective differential of the edge lengths of `S`.
  have hj : Injective j := fun k k' h ↦ Subtype.ext (congrArg Subtype.val h :)
  have hw (k : K) : -(2 * δ k) ≠ 0 := neg_ne_zero.2 (by have := hδ k; positivity)
  let L : TangentSpace (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) q →L[ℝ] S → ℝ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g q)).toContinuousLinearMap.comp
      (mfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ) g q)
  have hL : Surjective L :=
    (NormedSpace.fromTangentSpace (g q)).surjective.comp (isRegularPoint_iff.1 hsurj)
  have hfam : (fun k : K ↦ mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
      (fun q : Fin (n + 1) → M ↦ δ k ^ 2 - dist (q k) (q (k - 1)) ^ 2) q) =
        (fun k ↦ Units.mk0 _ (hw k)) • fun k ↦ (ContinuousLinearMap.proj (j k)).comp L := by
    funext k
    ext v
    simp only [hd, Pi.smul_apply', Units.smul_def, Units.val_mk0, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.proj_apply, smul_eq_mul, L]
  rw [hfam]
  exact ((ContinuousLinearMap.linearIndependent_proj_comp_of_surjective hL).comp j hj).units_smul _

/-- The squared constraint `δᵢ² - d(qᵢ, qᵢ₋₁)²` is smooth where every edge is shorter than `ρ`,
including at tuples with edges of length zero. -/
theorem contMDiffOn_sq_sub_dist_sq (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ))
    (δ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ContMDiffOn (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ) ∞
      (fun q : Fin (n + 1) → M ↦ δ i ^ 2 - dist (q i) (q (i - 1)) ^ 2)
      {q | ∀ i, dist (q i) (q (i - 1)) < ρ} := by
  intro q hq
  have hpair : ContMDiffAt (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (I.prod I) ∞
      (fun q : Fin (n + 1) → M ↦ (q i, q (i - 1))) q :=
    contMDiffAt_apply.prodMk contMDiffAt_apply
  have hd := contMDiffAt_toReal_edist_sq isOpen_univ (fun x _ ↦ hρ x) (mem_univ (q i))
    (by rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]; exact hq i)
  refine (contMDiffAt_const.sub ((hd.comp q hpair).congr_of_eventuallyEq
    (.of_forall fun _ ↦ ?_))).contMDiffWithinAt
  simp [dist_edist]

section Atlas

variable (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ)) {δ : Fin (n + 1) → ℝ}
  (hδ : ∀ i, 0 < δ i) (hδρ : ∀ i, δ i < ρ)
  (hreg : ∀ (S : Finset (Fin (n + 1))) (q : Fin (n + 1) → M),
    (∀ i ∈ S, dist (q i) (q (i - 1)) = δ i) →
      IsRegularPoint (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ)
        (fun q : Fin (n + 1) → M ↦ fun i : S ↦ dist (q i) (q (i - 1))) q)

include hδ hδρ in
/-- The tuples of the squared cut have all their edges shorter than `ρ`. -/
theorem forall_dist_lt_of_sq_sub_sq_nonneg {q : Fin (n + 1) → M}
    (hq : ∀ i, 0 ≤ δ i ^ 2 - dist (q i) (q (i - 1)) ^ 2) (i : Fin (n + 1)) :
    dist (q i) (q (i - 1)) < ρ :=
  ((sq_le_sq₀ dist_nonneg (hδ i).le).1 (sub_nonneg.1 (hq i))).trans_lt (hδρ i)

/-- **The atlas of Abouzaid's distance cut.** Let `ρ` be a radius at which every tangent ball of
`M` is a normal domain, and let the cut-offs `δᵢ` lie in `(0, ρ)` and be regular: every cyclic
tuple is a regular point of the lengths of the edges it saturates. Then the distance cut
`𝓛ⁿM = {q ∈ Mⁿ⁺¹ | d(qᵢ, qᵢ₋₁) ≤ δᵢ}` (`TauCeti.cyclicDistanceCut`) is the set cut out of `Mⁿ⁺¹`
by the transverse inequalities `δᵢ² - d(qᵢ, qᵢ₋₁)² ≥ 0` (`TauCeti.cyclicDistanceCut_eq_setOf_sq`),
and this is its atlas of corner charts, modelled on the quadrant of dimension `(n + 1) dim M`: the
preferred charts `TauCeti.transverseCutChartAt` of that set, read through the identification
`Homeomorph.setCongr` of the two sets. -/
@[irreducible]
noncomputable def cyclicDistanceCutChartedSpace :
    ChartedSpace (EuclideanQuadrant ((n + 1) * finrank ℝ E)) (cyclicDistanceCut (X := M) δ) :=
  let e := Homeomorph.setCongr (cyclicDistanceCut_eq_setOf_sq (X := M) fun i ↦ (hδ i).le)
  let c := transverseCutChartAt (I := ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (m := ∞)
    (by simp) (by simp [Module.finrank_pi_fintype]) (isOpen_setOf_forall_dist_sub_one_lt ρ)
    (contMDiffOn_sq_sub_dist_sq hρ δ) (fun _ hq ↦ forall_dist_lt_of_sq_sub_sq_nonneg hδ hδρ hq)
    (fun q _ ↦ linearIndependent_mvfderiv_sq_sub_sq hρ hδ hδρ hreg q)
  { atlas := range fun q ↦ e.toOpenPartialHomeomorph ≫ₕ c (e q)
    chartAt q := e.toOpenPartialHomeomorph ≫ₕ c (e q)
    mem_chart_source q := by simpa using mem_transverseCutChartAt_source _ _ _ _ _ _ (e q)
    chart_mem_atlas := mem_range_self }

/-- The preferred chart of the distance cut at `q` is the preferred chart
`TauCeti.transverseCutChartAt` of the squared cut at `q`, read through `Homeomorph.setCongr`. -/
@[simp]
theorem cyclicDistanceCutChartedSpace_chartAt (q : cyclicDistanceCut (X := M) δ) :
    @chartAt _ _ _ _ (cyclicDistanceCutChartedSpace hρ hδ hδρ hreg) q =
      (Homeomorph.setCongr (cyclicDistanceCut_eq_setOf_sq (X := M) fun i ↦
          (hδ i).le)).toOpenPartialHomeomorph ≫ₕ
        transverseCutChartAt (I := ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (m := ∞)
          (by simp) (by simp [Module.finrank_pi_fintype]) (isOpen_setOf_forall_dist_sub_one_lt ρ)
          (contMDiffOn_sq_sub_dist_sq hρ δ)
          (fun _ hq ↦ forall_dist_lt_of_sq_sub_sq_nonneg hδ hδρ hq)
          (fun q _ ↦ linearIndependent_mvfderiv_sq_sub_sq hρ hδ hδρ hreg q)
          (Homeomorph.setCongr (cyclicDistanceCut_eq_setOf_sq (X := M) fun i ↦ (hδ i).le) q) := by
  unfold cyclicDistanceCutChartedSpace
  rfl

/-- The atlas of the distance cut consists exactly of its preferred charts. -/
@[simp]
theorem cyclicDistanceCutChartedSpace_atlas :
    @atlas _ _ _ _ (cyclicDistanceCutChartedSpace hρ hδ hδρ hreg) =
      range fun q : cyclicDistanceCut (X := M) δ ↦
        @chartAt _ _ _ _ (cyclicDistanceCutChartedSpace hρ hδ hδρ hreg) q := by
  ext e
  simp only [cyclicDistanceCutChartedSpace_chartAt]
  unfold cyclicDistanceCutChartedSpace
  rfl

/-- **Abouzaid's distance cut is a manifold with corners** (Abouzaid, Lemma 3.2.6). For regular
cut-offs in `(0, ρ)`, below a radius `ρ` at which every tangent ball of `M` is a normal domain, the
distance cut `𝓛ⁿM` is a smooth manifold with corners for its atlas
`TauCeti.Manifold.cyclicDistanceCutChartedSpace`. -/
theorem isManifold_cyclicDistanceCut :
    letI := cyclicDistanceCutChartedSpace hρ hδ hδρ hreg
    IsManifold (𝓡c ((n + 1) * finrank ℝ E)) ∞ (cyclicDistanceCut (X := M) δ) := by
  let := cyclicDistanceCutChartedSpace hρ hδ hδρ hreg
  set e := Homeomorph.setCongr (cyclicDistanceCut_eq_setOf_sq (X := M) fun i ↦ (hδ i).le)
  have hT := isManifold_transverseCut (I := ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (m := ∞)
    (n := (n + 1) * finrank ℝ E) (by simp) (by simp [Module.finrank_pi_fintype])
    (isOpen_setOf_forall_dist_sub_one_lt ρ) (contMDiffOn_sq_sub_dist_sq hρ δ)
    (fun _ hq ↦ forall_dist_lt_of_sq_sub_sq_nonneg hδ hδρ hq)
    (fun q _ ↦ linearIndependent_mvfderiv_sq_sub_sq hρ hδ hδρ hreg q)
  refine { compatible := ?_ }
  intro _ _ hx hy
  rw [cyclicDistanceCutChartedSpace_atlas] at hx hy
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  -- The identification `e` cancels in the change of charts, which is one of the squared cut.
  simp only [cyclicDistanceCutChartedSpace_chartAt]
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_trans]
  exact hT.compatible (by simp) (by simp)

/-- The inclusion of the distance cut into `Mⁿ⁺¹` is smooth for its atlas of corner charts. -/
theorem contMDiff_subtypeVal_cyclicDistanceCut :
    letI := cyclicDistanceCutChartedSpace hρ hδ hδρ hreg
    ContMDiff (𝓡c ((n + 1) * finrank ℝ E)) (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) ∞
      (Subtype.val : cyclicDistanceCut (X := M) δ → Fin (n + 1) → M) := by
  let := cyclicDistanceCutChartedSpace hρ hδ hδρ hreg
  let := transverseCutChartedSpace (I := ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (m := ∞)
    (n := (n + 1) * finrank ℝ E) (by simp) (by simp [Module.finrank_pi_fintype])
    (isOpen_setOf_forall_dist_sub_one_lt ρ) (contMDiffOn_sq_sub_dist_sq hρ δ)
    (fun _ hq ↦ forall_dist_lt_of_sq_sub_sq_nonneg hδ hδρ hq)
    (fun q _ ↦ linearIndependent_mvfderiv_sq_sub_sq hρ hδ hδρ hreg q)
  intro x
  rw [contMDiffAt_iff]
  simp only [extChartAt, cyclicDistanceCutChartedSpace_chartAt]
  refine ⟨continuous_subtypeVal.continuousAt, ?_⟩
  -- In charts, the inclusion of the distance cut is that of the squared cut, since the
  -- identification `e` of the two sets does not move points.
  set e := Homeomorph.setCongr (cyclicDistanceCut_eq_setOf_sq (X := M) fun i ↦ (hδ i).le)
  obtain ⟨-, hT⟩ := contMDiffAt_iff.1 (contMDiff_subtypeVal_transverseCut
    (I := ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (m := ∞) (n := (n + 1) * finrank ℝ E)
    _ _ _ _ _ _ (e x))
  simp only [extChartAt, transverseCutChartedSpace_chartAt] at hT
  have he (y) : (e y : Fin (n + 1) → M) = y := rfl
  have he' (y) : (e.symm y : Fin (n + 1) → M) = y := rfl
  convert hT using 1
  · ext z
    simp [he, he']
  · simp

end Atlas

/-- **Generic distance cuts are manifolds with corners.** For almost every choice of cut-offs
`δ ∈ (0, ρ)ⁿ⁺¹`, below a radius `ρ` at which every tangent ball of `M` is a normal domain, the
distance cut `𝓛ⁿM` carries an atlas of corner charts making it a smooth manifold with corners,
modelled on the quadrant of dimension `(n + 1) dim M`, whose inclusion into `Mⁿ⁺¹` is smooth. -/
theorem ae_exists_isManifold_cyclicDistanceCut [SecondCountableTopology M]
    (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ)) :
    ∀ᵐ δ : Fin (n + 1) → ℝ, (∀ i, 0 < δ i ∧ δ i < ρ) →
      ∃ _ : ChartedSpace (EuclideanQuadrant ((n + 1) * finrank ℝ E))
          (cyclicDistanceCut (X := M) δ),
        IsManifold (𝓡c ((n + 1) * finrank ℝ E)) ∞ (cyclicDistanceCut (X := M) δ) ∧
          ContMDiff (𝓡c ((n + 1) * finrank ℝ E)) (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) ∞
            (Subtype.val : cyclicDistanceCut (X := M) δ → Fin (n + 1) → M) := by
  filter_upwards [ae_forall_isRegularPoint_dist_sub_one hρ] with δ hreg hδ
  have hreg' : ∀ (S : Finset (Fin (n + 1))) (q : Fin (n + 1) → M),
      (∀ i ∈ S, dist (q i) (q (i - 1)) = δ i) →
        IsRegularPoint (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ, S → ℝ)
          (fun q : Fin (n + 1) → M ↦ fun i : S ↦ dist (q i) (q (i - 1))) q :=
    fun S q hq ↦ hreg S q fun i hi ↦ ⟨hq i hi, (hδ i).2⟩
  exact ⟨cyclicDistanceCutChartedSpace hρ (fun i ↦ (hδ i).1) (fun i ↦ (hδ i).2) hreg',
    isManifold_cyclicDistanceCut hρ _ _ hreg', contMDiff_subtypeVal_cyclicDistanceCut hρ _ _ hreg'⟩

/-- **The distance cuts of all the stages as manifolds with corners** (Abouzaid, Lemma 3.2.6 and
Definition 3.2.8). For `0 < ε ≤ ρ`, where every tangent ball of `M` of radius `ρ` is a normal
domain, there are cut-offs `δ r ∈ ℝʳ⁺¹` for every stage `r`, with entries in `(ε/2, ε)` and growing
from each stage to the next, `δ r i ≤ δ (r + 1) j`, such that every distance cut `𝓛ʳM` carries an
atlas of corner charts making it a smooth manifold with corners, modelled on the quadrant of
dimension `(r + 1) dim M`, whose inclusion into `Mʳ⁺¹` is smooth. When `M` is compact, so are the
cuts, by the `CompactSpace` instance on `TauCeti.cyclicDistanceCut`. -/
theorem exists_cutoffs_isManifold_cyclicDistanceCut [SecondCountableTopology M]
    (hρ : ∀ x : M, IsNormalDomain I M x (ball 0 ρ)) {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ∃ δ : ∀ r : ℕ, Fin (r + 1) → ℝ, (∀ r i, δ r i ∈ Ioo (ε / 2) ε) ∧
      (∀ r i j, δ r i ≤ δ (r + 1) j) ∧
      ∀ r : ℕ, ∃ _ : ChartedSpace (EuclideanQuadrant ((r + 1) * finrank ℝ E))
          (cyclicDistanceCut (X := M) (δ r)),
        IsManifold (𝓡c ((r + 1) * finrank ℝ E)) ∞ (cyclicDistanceCut (X := M) (δ r)) ∧
          ContMDiff (𝓡c ((r + 1) * finrank ℝ E)) (ModelWithCorners.pi fun _ : Fin (r + 1) ↦ I) ∞
            (Subtype.val : cyclicDistanceCut (X := M) (δ r) → Fin (r + 1) → M) := by
  obtain ⟨δ, hδ, hmono, hreg⟩ := exists_cutoffs_forall_isRegularPoint_dist_sub_one hρ hε hερ
  have hpos (r : ℕ) (i : Fin (r + 1)) : 0 < δ r i := (half_pos hε).trans (hδ r i).1
  have hlt (r : ℕ) (i : Fin (r + 1)) : δ r i < ρ := (hδ r i).2.trans_le hερ
  exact ⟨δ, hδ, hmono, fun r ↦ ⟨cyclicDistanceCutChartedSpace hρ (hpos r) (hlt r) (hreg r),
    isManifold_cyclicDistanceCut hρ (hpos r) (hlt r) (hreg r),
    contMDiff_subtypeVal_cyclicDistanceCut hρ (hpos r) (hlt r) (hreg r)⟩⟩

end Corners

end TauCeti.Manifold
