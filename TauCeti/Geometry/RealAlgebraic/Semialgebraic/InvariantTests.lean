/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Arc
public import TauCeti.Topology.Algebra.Group.InvariantTests
import TauCeti.Topology.Algebra.Group.Quotient.Representatives

/-!
# Lifts of arcs of invariant tests

Let `ρ` be a closed embedding into a real matrix group with semialgebraic coordinate
range. Suppose `U ≤ F` and `P 0 = T.coordinates 1`. Let `P` be continuous from the right
at zero. Suppose its image on `[0, ε]`, with `0 < ε`, is semialgebraic and has
representatives in `F` from a fixed compact set. The preimage of this initial image
under `T.coordinates` lies in `F`. For small nonnegative times, the arc then lifts
to the identity component of a subgroup algebraic in the coordinates of `ρ`.
The entire component lies in `F`.

For a polynomial matrix path, suppose its initial segment lifts through the
evaluation matrices of a subgroup of the normalizer of `U`. Ratios on a final
half-line then lift through the same representation. The lifts need not vary
continuously.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362
  and §8, pp. 377–380.
-/

public section

open Matrix Set Filter Topology MvPolynomial TauCeti.Polynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section

variable {G 𝕜 : Type*} [Group G] [Field 𝕜] [LinearOrder 𝕜]
  {ρ : G →* GeneralLinearGroup ι 𝕜} {U : Subgroup G} {d k : ℕ} (T : InvariantTests ρ U d k)

/-- Suppose the range of the matrix coordinates of `ρ` is semialgebraic. In these
coordinates the preimage of a semialgebraic set of test values is semialgebraic. -/
theorem InvariantTests.isSemialgebraic_image_matrixCoordinates_preimage
    (hρ : IsSemialgebraic (range (matrixCoordinates ρ)))
    {S : Set (Fin k × Fin k → 𝕜)} (hs : IsSemialgebraic S) :
    IsSemialgebraic (matrixCoordinates ρ '' (T.coordinates ⁻¹' S)) := by
  choose p he using T.exists_coordinates_eq_eval
  have heq : T.coordinates = (fun x i ↦ eval x (p i)) ∘ matrixCoordinates ρ := by
    funext g ij
    exact he ij g
  rw [heq, Set.preimage_comp, Set.image_preimage_eq_range_inter]
  exact hρ.inter (hs.preimage_eval p)

end

namespace InvariantTests

section

variable {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* GeneralLinearGroup ι ℝ}
  {F U : Subgroup G} {k d n : ℕ} (T : InvariantTests ρ U d k)
  {P : ℝ → Fin k × Fin k → ℝ} {W : Set G}

/-- Let `ρ` be a closed embedding with semialgebraic coordinate range and let `U ≤ F`.
Suppose the arc starts at the test values of the identity and is right continuous at zero.
Suppose its image on `[0, ε]`, with `0 < ε`, is semialgebraic and has representatives in
`F` from a fixed compact set. The arc lifts on some `[0, δ]` with `0 < δ` into the identity
component of a subgroup algebraic in the coordinates of `ρ`. The entire component lies in `F`. -/
theorem exists_algebraic_lift_of_isSemialgebraic_image
    (hρ : IsClosedEmbedding ρ) (hr : IsSemialgebraic (range (matrixCoordinates ρ))) (hu : U ≤ F)
    (hw : IsCompact W) (hc : ContinuousWithinAt P (Ici 0) 0) (h0 : P 0 = T.coordinates 1)
    {ε : ℝ} (hε : 0 < ε) (hp : IsSemialgebraic (P '' Icc 0 ε))
    (h : ∀ t ∈ Icc 0 ε, ∃ g ∈ W, g ∈ F ∧ T.coordinates g = P t) :
    letI := hρ.isInducing.isTopologicalGroup ρ
    ∃ H : Subgroup G, IsAlgebraicSet (matrixCoordinates ρ) (H : Set G) ∧
      H.ambientConnectedComponentOfOne ≤ F ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ,
        ∃ g ∈ H.ambientConnectedComponentOfOne, T.coordinates g = P t := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have hs : T.coordinates ⁻¹' (P '' Icc 0 ε) ⊆ F := by
    rintro y ⟨t, ht, he⟩
    obtain ⟨g, -, hg, he'⟩ := h t ht
    rw [SetLike.mem_coe]
    simpa only [mul_inv_cancel_left] using
      F.mul_mem hg (hu ((T.coordinates_eq_iff _ _).mp (he'.trans he)))
  obtain ⟨H, ha, hf, hpieces⟩ :=
    F.exists_isAlgebraicSet_eventually_mem_ambientConnectedComponentOfOne hρ
  have he := hpieces _ (T.isSemialgebraic_image_matrixCoordinates_preimage hr hp) (image_mono hs)
  let V := {g | T.coordinates g ∈ P '' Icc 0 ε → g ∈ H.ambientConnectedComponentOfOne}
  have hv : V ∈ 𝓝 (1 : G) :=
    he.mono fun g hg hgp ↦ hg (mem_image_of_mem _ hgp)
  have hl := hw.eventually_exists_mem_of_cosets
    (T.continuous_coordinates (continuous_matrixCoordinates hρ.continuous)).continuousOn
    T.coordinates_eq_iff hv
  have ht : Tendsto P (𝓝[≥] 0) (𝓝 (T.coordinates 1)) := by
    rw [← h0]
    exact hc.tendsto
  have hm : ∀ᶠ t in 𝓝[≥] 0, ∃ g ∈ H.ambientConnectedComponentOfOne, T.coordinates g = P t := by
    filter_upwards [Icc_mem_nhdsGE hε, ht.eventually hl] with t ht hl
    obtain ⟨g, hg, -, hg'⟩ := h t ht
    obtain ⟨v, hv, hv'⟩ := hl ⟨g, hg, hg'⟩
    exact ⟨v, hv ⟨t, ht, hv'.symm⟩, hv'⟩
  obtain ⟨δ, hd, hδ⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hm
  exact ⟨H, ha, hf, δ, hd, fun _ ht ↦ hδ ht⟩

/-- Let `ρ` be a closed embedding with semialgebraic coordinate range and let `U ≤ F`.
Suppose a polynomial arc starts at the test values of the identity and its values on
`[0, ε]`, with `0 < ε`, have representatives in `F` from a fixed compact set. For small
nonnegative times, the arc lifts into the identity component of a subgroup algebraic
in the coordinates of `ρ`. The entire component lies in `F`. -/
theorem exists_algebraic_lift
    (hρ : IsClosedEmbedding ρ) (hr : IsSemialgebraic (range (matrixCoordinates ρ))) (hu : U ≤ F)
    (hw : IsCompact W) (hp : IsPolynomialPath n P) (h0 : P 0 = T.coordinates 1)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ t ∈ Icc 0 ε, ∃ g ∈ W, g ∈ F ∧ T.coordinates g = P t) :
    letI := hρ.isInducing.isTopologicalGroup ρ
    ∃ H : Subgroup G, IsAlgebraicSet (matrixCoordinates ρ) (H : Set G) ∧
      H.ambientConnectedComponentOfOne ≤ F ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ,
        ∃ g ∈ H.ambientConnectedComponentOfOne, T.coordinates g = P t :=
  T.exists_algebraic_lift_of_isSemialgebraic_image hρ hr hu hw hp.continuous.continuousWithinAt
    h0 hε (hp.isSemialgebraic_image_Icc _ _) h

end

variable {G : Type*} [Group G] {ρ : G →* GeneralLinearGroup ι ℝ} {U K : Subgroup G}
  {k d n : ℕ} (T : InvariantTests ρ U d k)

variable {Q : ℝ → Matrix (Fin k) (Fin k) ℝ} {δ : ℝ}

/-- Let `Q` be a polynomial matrix path and `K` a subgroup of the normalizer of `U`.
Suppose that on `[0, δ]`, with `0 < δ`, each `Q t` is the evaluation matrix of an element
of `K`. Then `Q a` is invertible for some time `a`. For every `t ≥ a`, the ratio
`(Q a)⁻¹ * Q t` is the evaluation matrix of an element of `K`. -/
theorem exists_lift_tail_ratios
    (hk : K ≤ Subgroup.normalizer (U : Set G))
    (hp : IsPolynomialPath n (fun t ↦ Function.uncurry (Q t)))
    (hd : 0 < δ) (hf : ∀ t ∈ Icc 0 δ, ∃ g ∈ K, T.evalMatrix g = Q t) :
    ∃ (a : ℝ) (B : GeneralLinearGroup (Fin k) ℝ) (f : ℝ → K),
      B.val = Q a ∧ ∀ t ≥ a, B.val * (T.rep hk (f t)).val = Q t := by
  have h (t : ℝ) (ht : t ∈ Icc 0 δ) : ∃ g ∈ (T.rep hk).range, g.val = Q t := by
    obtain ⟨g, hg, he⟩ := hf _ ht
    exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, (T.rep_val hk ⟨g, hg⟩).trans he⟩
  obtain ⟨a, B, hb, he⟩ := hp.exists_tail_ratios hd h
  have h' (t : ℝ) (ht : a ≤ t) : ∃ x : K, B.val * (T.rep hk x).val = Q t := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := he _ ht
    exact ⟨x, hx⟩
  choose! f hf' using h'
  exact ⟨a, B, f, hb, hf'⟩

end InvariantTests

end TauCeti
