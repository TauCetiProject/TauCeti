/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.MeasureTheory.Measure.Haar.Disintegration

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
An edge of length zero is never active for cut-offs with nonzero entries. The corner charts of
the cut built from this condition are not constructed here.

Hence generic cut-offs exist in every box
(`TauCeti.Manifold.exists_forall_isRegularPoint_dist_sub_one`), and the cut-offs `δⁿ` of all the
stages of the approximation can be chosen generic, inside `(ε/2, ε)` for a given `ε ≤ ρ`, and
growing from each stage to the next, `δⁿᵢ ≤ δⁿ⁺¹ⱼ`
(`TauCeti.Manifold.exists_cutoffs_forall_isRegularPoint_dist_sub_one`). The growth is the
condition under which repeating the first vertex maps each cut into the next
(`TauCeti.cyclicDistanceCutFunctor`).

## Main results

* `TauCeti.Manifold.contMDiffAt_dist_apply_sub_one`: the length of an edge of a cyclic tuple is
  smooth where it is positive and less than `ρ`.
* `TauCeti.Manifold.ae_forall_isRegularPoint_dist_sub_one`: for almost every choice of cut-offs,
  every tuple is a regular point of the lengths of the edges it saturates, when these are shorter
  than `ρ`.
* `TauCeti.Manifold.exists_forall_isRegularPoint_dist_sub_one`: such cut-offs exist in every box.
* `TauCeti.Manifold.exists_cutoffs_forall_isRegularPoint_dist_sub_one`: generic cut-offs for all
  the stages, in `(ε/2, ε)` and growing from each stage to the next.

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
  have hzero (i : Fin (n + 1)) : ∀ᵐ δ : Fin (n + 1) → ℝ, δ i ≠ 0 := by
    have h := Measure.pi_eval_preimage_null (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) (i := i)
      (Real.volume_singleton (a := 0))
    rw [← volume_pi] at h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with δ hδ
    simpa using hδ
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

end TauCeti.Manifold
