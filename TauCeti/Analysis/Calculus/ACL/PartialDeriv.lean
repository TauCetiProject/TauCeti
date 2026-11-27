/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ACL.Algebra
public import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ACL.Fubini
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.UrysohnsLemma

/-!
# Partial derivatives of `ACL` maps

Let `Ω ⊆ ℝⁿ` be open and `F` a finite-dimensional real normed space. The partial derivatives of a
map `u : ℝⁿ → F` that is `ACL` on `Ω` (`TauCeti.IsACLOn`) exist almost everywhere on `Ω`
(`TauCeti.IsACLOn.ae_lineDifferentiableAt`). So the formal derivative `u'` (`TauCeti.formalDeriv`)
is, almost everywhere on `Ω`, the derivative of `u` along the coordinate lines
(`TauCeti.IsACLOn.ae_hasLineDerivAt`), and its value `0` where a partial derivative fails to exist
plays no role.

The proof covers `Ω` by countably many closed coordinate boxes with rational vertices. On such a
box `Q`, `u` agrees near `Q` with a map `g` continuous on all of `ℝⁿ`
(`ContinuousOn.exists_continuous_eqOn_of_isClosed`), so the points where `g` has an `i`-th partial
derivative form a Borel set (`measurableSet_lineDifferentiableAt`). By Fubini's theorem
(`MeasureTheory.volume_preserving_piFinSuccAbove`, `MeasureTheory.Measure.ae_ae_comm`) it is
enough that, over almost every point of the face of `Q` orthogonal to `eᵢ`, the line function of
`g` is differentiable at almost every point of `[aᵢ, bᵢ]`. That holds because the line function is
absolutely continuous on `[aᵢ, bᵢ]` (`TauCeti.ae_absolutelyContinuousOnInterval_lineFunction_iff`),
hence of bounded variation, hence differentiable almost everywhere, componentwise in a basis of
`F` (`BoundedVariationOn.ae_differentiableAt_of_mem_uIcc`).

As a consequence, the formal derivative of a sum of `ACL` maps, or of the composition of an `ACL`
map with a continuous linear map `L : F → F'`, is almost everywhere the sum of the formal
derivatives, or `L ∘ u'` (`TauCeti.IsACLOn.formalDeriv_add_ae_eq`,
`TauCeti.IsACLOn.formalDeriv_comp_ae_eq`). Pointwise these identities need the partial
derivatives to exist (`TauCeti.formalDeriv_add_of_lineDifferentiableAt`,
`TauCeti.formalDeriv_comp_of_lineDifferentiableAt`). Hence `ACL^p` on an open set is closed under
sums, differences, finite sums and composition with continuous linear maps
(`TauCeti.IsACLpOn.add`, `TauCeti.IsACLpOn.sub`, `TauCeti.IsACLpOn.sum`,
`ContinuousLinearMap.comp_isACLpOn`), so under linear combinations.

## References

* O. Martio, S. Rickman, J. Väisälä, *Definitions for quasiregular mappings*,
  Ann. Acad. Sci. Fenn. Ser. A I 448 (1969). The formal derivative and `ACL^p` maps
  (Definition 2.16) follow this paper.
-/

public section

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

noncomputable section

namespace TauCeti

variable {n : ℕ} {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-! ### Partial derivatives from line functions -/

/-- If the line function of `u` through `x` in the `i`-th direction is differentiable at `xᵢ`,
then `u` has an `i`-th partial derivative at `x`. -/
theorem lineDifferentiableAt_of_differentiableAt_lineFunction
    {u : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (h : DifferentiableAt ℝ (lineFunction u x i) (x i)) :
    LineDifferentiableAt ℝ u x (EuclideanSpace.single i 1) := by
  have heq : (fun t : ℝ ↦ u (x + t • EuclideanSpace.single i 1)) =
      fun t ↦ lineFunction u x i (x i + t) := by
    funext t
    simp [lineFunction_apply]
  have h' : HasDerivAt (lineFunction u x i) (deriv (lineFunction u x i) (x i)) (x i + 0) := by
    simpa using h.hasDerivAt
  change DifferentiableAt ℝ (fun t : ℝ ↦ u (x + t • EuclideanSpace.single i 1)) 0
  rw [heq]
  exact (h'.comp_const_add (x i) 0).differentiableAt

/-- Where all partial derivatives of `u` and `v` exist, the formal derivative of `u + v` is the
sum of their formal derivatives. -/
theorem formalDeriv_add_of_lineDifferentiableAt {u v : EuclideanSpace ℝ (Fin n) → F}
    {x : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, LineDifferentiableAt ℝ u x (EuclideanSpace.single i 1))
    (hv : ∀ i, LineDifferentiableAt ℝ v x (EuclideanSpace.single i 1)) :
    formalDeriv (u + v) x = formalDeriv u x + formalDeriv v x := by
  refine EuclideanSpace.ext_continuousLinearMap_single fun i ↦ ?_
  change _ = formalDeriv u x _ + formalDeriv v x _
  rw [formalDeriv_apply_single, formalDeriv_apply_single, formalDeriv_apply_single]
  have h : HasLineDerivAt ℝ (u + v)
      (lineDeriv ℝ u x (EuclideanSpace.single i 1) + lineDeriv ℝ v x (EuclideanSpace.single i 1))
      x (EuclideanSpace.single i 1) :=
    HasDerivAt.add (hu i).hasLineDerivAt (hv i).hasLineDerivAt
  exact h.lineDeriv

/-- Where all partial derivatives of `u` exist, the formal derivative of `L ∘ u`, for a
continuous linear map `L`, is `L ∘ u'`. -/
theorem formalDeriv_comp_of_lineDifferentiableAt (L : F →L[ℝ] F')
    {u : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, LineDifferentiableAt ℝ u x (EuclideanSpace.single i 1)) :
    formalDeriv (L ∘ u) x = L.comp (formalDeriv u x) := by
  refine EuclideanSpace.ext_continuousLinearMap_single fun i ↦ ?_
  rw [ContinuousLinearMap.comp_apply, formalDeriv_apply_single, formalDeriv_apply_single]
  have h : HasLineDerivAt ℝ (L ∘ u) (L (lineDeriv ℝ u x (EuclideanSpace.single i 1))) x
      (EuclideanSpace.single i 1) :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) L.hasFDerivAt (hu i).hasLineDerivAt
  exact h.lineDeriv

/-! ### Almost-everywhere existence of the partial derivatives -/

/-- **Partial derivatives on a box, continuous case.** Let `g : ℝⁿ → F` be continuous, with `F`
finite-dimensional. If its line function in the `i`-th direction is absolutely continuous on
`[aᵢ, bᵢ]` through almost every point of the box `Π_j [a_j, b_j]`, then the `i`-th partial
derivative of `g` exists at almost every point of the box. -/
theorem ae_lineDifferentiableAt_of_continuous [FiniteDimensional ℝ F]
    {g : EuclideanSpace ℝ (Fin n) → F} (hg : Continuous g) {a b : Fin n → ℝ} (i : Fin n)
    (hac : ∀ᵐ x ∂volume.restrict (coordinateBox a b),
      AbsolutelyContinuousOnInterval (lineFunction g x i) (a i) (b i)) :
    ∀ᵐ x ∂volume.restrict (coordinateBox a b),
      LineDifferentiableAt ℝ g x (EuclideanSpace.single i 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rcases lt_or_ge (a i) (b i) with hab | hab
  swap
  · -- A box with `bᵢ ≤ aᵢ` is a null set.
    have h0 : volume (coordinateBox a b) = 0 := by
      rw [volume_coordinateBox]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ENNReal.ofReal_eq_zero.2 (by linarith))
    simp [Measure.restrict_eq_zero.2 h0]
  have hface := (ae_absolutelyContinuousOnInterval_lineFunction_iff g hab (a i)).1 hac
  rw [ae_restrict_iff' measurableSet_Icc] at hface
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
  have he_symm (p : ℝ × (Fin m → ℝ)) :
      e.symm p = (WithLp.toLp 2 (i.insertNth p.1 p.2) : EuclideanSpace ℝ (Fin (m + 1))) := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hmeas : MeasurableSet {p : ℝ × (Fin m → ℝ) |
      e.symm (p.1, p.2) ∈ coordinateBox a b →
        LineDifferentiableAt ℝ g (e.symm (p.1, p.2)) (EuclideanSpace.single i 1)} := by
    have : MeasurableSet ((coordinateBox a b)ᶜ ∪
        {x | LineDifferentiableAt ℝ g x (EuclideanSpace.single i 1)}) :=
      (measurableSet_coordinateBox a b).compl.union (measurableSet_lineDifferentiableAt hg)
    convert this.preimage e.symm.measurable using 1
    ext p
    simp [imp_iff_not_or]
  rw [ae_restrict_iff' (measurableSet_coordinateBox a b), ← he.symm.map_eq,
    e.symm.measurableEmbedding.ae_map_iff, Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hmeas,
    Measure.ae_ae_comm hmeas]
  filter_upwards [hface] with y hy
  by_cases hyf : y ∈ Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k))
  · filter_upwards [(hy hyf).boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hQ
    rw [he_symm] at hQ ⊢
    rw [toLp_insertNth_mem_coordinateBox_iff] at hQ
    have hL : lineFunction g (WithLp.toLp 2 (i.insertNth t y)) i =
        lineFunction g (WithLp.toLp 2 (i.insertNth (a i) y)) i := by
      rw [EuclideanSpace.toLp_insertNth_eq_add_sub_smul_single i (a i) t y,
        lineFunction_add_smul_single]
    have hX : (WithLp.toLp 2 (i.insertNth t y) : EuclideanSpace ℝ (Fin (m + 1))) i = t := by
      simp
    refine lineDifferentiableAt_of_differentiableAt_lineFunction ?_
    rw [hL, hX]
    exact ht (by rw [uIcc_of_le hab.le]; exact hQ.1)
  · filter_upwards with t hQ
    rw [he_symm, toLp_insertNth_mem_coordinateBox_iff] at hQ
    exact absurd hQ.2 hyf

/-- **Partial derivatives of an `ACL` map on a box.** Let `u` be `ACL` on an open set `Ω`, with
values in a finite-dimensional space. On every closed coordinate box `Q ⊆ Ω`, the `i`-th partial
derivative of `u` exists almost everywhere. -/
theorem IsACLOn.ae_lineDifferentiableAt_coordinateBox [FiniteDimensional ℝ F]
    {u : EuclideanSpace ℝ (Fin n) → F} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hu : IsACLOn u Ω)
    (hΩ : IsOpen Ω) {a b : Fin n → ℝ} (hQ : coordinateBox a b ⊆ Ω) (i : Fin n) :
    ∀ᵐ x ∂volume.restrict (coordinateBox a b),
      LineDifferentiableAt ℝ u x (EuclideanSpace.single i 1) := by
  by_cases hab : ∀ j, a j < b j
  swap
  · -- A box with `bⱼ ≤ aⱼ` for some `j` is a null set.
    obtain ⟨j, hj⟩ := not_forall.1 hab
    have h0 : volume (coordinateBox a b) = 0 := by
      rw [volume_coordinateBox]
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (ENNReal.ofReal_eq_zero.2 (by linarith [not_lt.1 hj]))
    simp [Measure.restrict_eq_zero.2 h0]
  -- A continuous map `g` agreeing with `u` on a closed neighbourhood of the box.
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_coordinateBox a b).exists_cthickening_subset_open hΩ hQ
  obtain ⟨g, hg, hgu⟩ :=
    hu.continuousOn.exists_continuous_eqOn_of_isClosed hΩ isClosed_cthickening hδΩ
  have hloc (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ coordinateBox a b) : g =ᶠ[𝓝 x] u :=
    mem_of_superset (isOpen_thickening.mem_nhds (self_subset_thickening hδ _ hx))
      fun y hy ↦ hgu (thickening_subset_cthickening _ _ hy)
  have hac : ∀ᵐ x ∂volume.restrict (coordinateBox a b),
      AbsolutelyContinuousOnInterval (lineFunction g x i) (a i) (b i) := by
    filter_upwards [hu.ae_absolutelyContinuousOnInterval a b hab hQ i,
      ae_restrict_mem (measurableSet_coordinateBox a b)] with x hx hxQ
    refine hx.congr fun t ht ↦ ?_
    rw [uIcc_of_le (hab i).le] at ht
    rw [lineFunction_apply, lineFunction_apply]
    exact (hgu (self_subset_cthickening _ (add_sub_smul_single_mem_coordinateBox hxQ ht))).symm
  filter_upwards [ae_lineDifferentiableAt_of_continuous hg i hac,
    ae_restrict_mem (measurableSet_coordinateBox a b)] with x hx hxQ
  exact (hloc x hxQ).lineDifferentiableAt_iff.1 hx

/-- Every open set of `ℝⁿ` is covered by the closed coordinate boxes with rational vertices and
nonempty interior that it contains. -/
theorem subset_iUnion_coordinateBox_rat {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) :
    Ω ⊆ ⋃ s ∈ {s : (Fin n → ℚ) × (Fin n → ℚ) | (∀ j, (s.1 j : ℝ) < s.2 j) ∧
        coordinateBox (fun j ↦ (s.1 j : ℝ)) (fun j ↦ (s.2 j : ℝ)) ⊆ Ω},
      coordinateBox (fun j ↦ (s.1 j : ℝ)) (fun j ↦ (s.2 j : ℝ)) := by
  intro x hx
  let E := EuclideanSpace.equiv (Fin n) ℝ
  have hΩ' : IsOpen (E.symm ⁻¹' Ω) := hΩ.preimage E.symm.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ' (E x) (by simpa using hx)
  have ha (j : Fin n) : ∃ q : ℚ, x j - ε / 2 < q ∧ (q : ℝ) < x j :=
    exists_rat_btwn (by linarith)
  have hb (j : Fin n) : ∃ q : ℚ, x j < q ∧ (q : ℝ) < x j + ε / 2 :=
    exists_rat_btwn (by linarith)
  choose a ha₁ ha₂ using ha
  choose b hb₁ hb₂ using hb
  refine mem_biUnion (x := (a, b)) ⟨fun j ↦ (ha₂ j).trans (hb₁ j), fun y hy ↦ ?_⟩
    (mem_coordinateBox.2 fun j ↦ ⟨(ha₂ j).le, (hb₁ j).le⟩)
  have hyE : E y ∈ ball (E x) ε := by
    rw [mem_ball, dist_pi_lt_iff hε]
    intro j
    have := mem_coordinateBox.1 hy j
    simp only [mem_Icc] at this
    rw [Real.dist_eq, abs_lt]
    change -ε < y j - x j ∧ y j - x j < ε
    constructor <;> linarith [ha₁ j, hb₂ j, this.1, this.2]
  simpa using hball hyE

/-- **Partial derivatives of `ACL` maps exist almost everywhere.** If `u` is `ACL` on an open set
`Ω` and takes values in a finite-dimensional space, then for every `i` its `i`-th partial derivative
exists at almost every point of `Ω`. -/
theorem IsACLOn.ae_lineDifferentiableAt [FiniteDimensional ℝ F]
    {u : EuclideanSpace ℝ (Fin n) → F} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hu : IsACLOn u Ω)
    (hΩ : IsOpen Ω) (i : Fin n) :
    ∀ᵐ x ∂volume.restrict Ω, LineDifferentiableAt ℝ u x (EuclideanSpace.single i 1) :=
  ae_restrict_of_ae_restrict_of_subset (subset_iUnion_coordinateBox_rat hΩ)
    ((ae_restrict_biUnion_iff _ (Set.to_countable _) _).2 fun _ hs ↦
      hu.ae_lineDifferentiableAt_coordinateBox hΩ hs.2 i)

/-- **The formal derivative of an `ACL` map is its derivative along coordinate lines.** If `u` is
`ACL` on an open set `Ω` with values in a finite-dimensional space, then at almost every point `x`
of `Ω`, for every `i`, `u` has the `i`-th partial derivative `u'(x) eᵢ`. -/
theorem IsACLOn.ae_hasLineDerivAt [FiniteDimensional ℝ F]
    {u : EuclideanSpace ℝ (Fin n) → F} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hu : IsACLOn u Ω)
    (hΩ : IsOpen Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ i, HasLineDerivAt ℝ u (formalDeriv u x (EuclideanSpace.single i 1))
      x (EuclideanSpace.single i 1) := by
  rw [ae_all_iff]
  intro i
  filter_upwards [hu.ae_lineDifferentiableAt hΩ i] with x hx
  rw [formalDeriv_apply_single]
  exact hx.hasLineDerivAt

/-! ### Sums and linear images -/

variable {u v : EuclideanSpace ℝ (Fin n) → F} {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}

/-- The formal derivative of a sum of `ACL` maps into a finite-dimensional space is almost
everywhere the sum of their formal derivatives. -/
theorem IsACLOn.formalDeriv_add_ae_eq [FiniteDimensional ℝ F] (hu : IsACLOn u Ω)
    (hv : IsACLOn v Ω) (hΩ : IsOpen Ω) :
    formalDeriv (u + v) =ᵐ[volume.restrict Ω] formalDeriv u + formalDeriv v := by
  have hu' := (ae_all_iff.2 (hu.ae_lineDifferentiableAt hΩ))
  have hv' := (ae_all_iff.2 (hv.ae_lineDifferentiableAt hΩ))
  filter_upwards [hu', hv'] with x hx hy
  exact formalDeriv_add_of_lineDifferentiableAt hx hy

/-- The formal derivative of the composition of an `ACL` map into a finite-dimensional space with
a continuous linear map `L` is almost everywhere `L ∘ u'`. -/
theorem IsACLOn.formalDeriv_comp_ae_eq [FiniteDimensional ℝ F] (L : F →L[ℝ] F')
    (hu : IsACLOn u Ω) (hΩ : IsOpen Ω) :
    formalDeriv (L ∘ u) =ᵐ[volume.restrict Ω] fun x ↦ L.comp (formalDeriv u x) := by
  filter_upwards [ae_all_iff.2 (hu.ae_lineDifferentiableAt hΩ)] with x hx
  exact formalDeriv_comp_of_lineDifferentiableAt L hx

/-- The sum of two `ACL^p` maps on an open set, with values in a finite-dimensional space, is
`ACL^p`. -/
theorem IsACLpOn.add [FiniteDimensional ℝ F] (hu : IsACLpOn u p Ω) (hv : IsACLpOn v p Ω)
    (hΩ : IsOpen Ω) : IsACLpOn (u + v) p Ω where
  isACLOn := hu.isACLOn.add hv.isACLOn
  memLp_formalDeriv K hKΩ hK := by
    have h : formalDeriv (u + v) =ᵐ[volume.restrict K] formalDeriv u + formalDeriv v :=
      ae_restrict_of_ae_restrict_of_subset hKΩ (hu.isACLOn.formalDeriv_add_ae_eq hv.isACLOn hΩ)
    exact MemLp.ae_eq h.symm
      ((hu.memLp_formalDeriv K hKΩ hK).add (hv.memLp_formalDeriv K hKΩ hK))

/-- The difference of two `ACL^p` maps on an open set, with values in a finite-dimensional space,
is `ACL^p`. -/
theorem IsACLpOn.sub [FiniteDimensional ℝ F] (hu : IsACLpOn u p Ω) (hv : IsACLpOn v p Ω)
    (hΩ : IsOpen Ω) : IsACLpOn (u - v) p Ω := by
  simpa [sub_eq_add_neg] using hu.add hv.neg hΩ

/-- A finite sum of `ACL^p` maps on an open set, with values in a finite-dimensional space, is
`ACL^p`. -/
theorem IsACLpOn.sum [FiniteDimensional ℝ F] {ι : Type*} {s : Finset ι}
    {w : ι → EuclideanSpace ℝ (Fin n) → F} (hw : ∀ k ∈ s, IsACLpOn (w k) p Ω) (hΩ : IsOpen Ω) :
    IsACLpOn (∑ k ∈ s, w k) p Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isACLpOn_zero : IsACLpOn (0 : EuclideanSpace ℝ (Fin n) → F) p Ω)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (hw k (Finset.mem_insert_self k s)).add
      (ih fun k hks ↦ hw k (Finset.mem_insert_of_mem hks)) hΩ

/-- The composition of an `ACL^p` map on an open set, with values in a finite-dimensional space,
with a continuous linear map is `ACL^p`. -/
theorem _root_.ContinuousLinearMap.comp_isACLpOn [FiniteDimensional ℝ F] (L : F →L[ℝ] F')
    (hu : IsACLpOn u p Ω) (hΩ : IsOpen Ω) : IsACLpOn (L ∘ u) p Ω where
  isACLOn := L.comp_isACLOn hu.isACLOn
  memLp_formalDeriv K hKΩ hK := by
    have h : formalDeriv (L ∘ u) =ᵐ[volume.restrict K] fun x ↦ L.comp (formalDeriv u x) :=
      ae_restrict_of_ae_restrict_of_subset hKΩ (hu.isACLOn.formalDeriv_comp_ae_eq L hΩ)
    exact (MemLp.ae_eq h.symm
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) F F' L).comp_memLp'
        (hu.memLp_formalDeriv K hKΩ hK)))

end TauCeti
