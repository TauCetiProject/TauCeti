/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.Geometry.Manifold.Morse.Triad.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Geometry.Manifold.Boundary.Collar.Retraction
import TauCeti.Geometry.Manifold.Morse.Cell.Connectivity
import TauCeti.Geometry.Manifold.Morse.Interior
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import TauCeti.Topology.Order.Sublevel

/-!
# Fundamental group of the boundary of a low-index Morse triad

For an absolute compact Morse triad, reversing the function exchanges index `k` with its
complement in the dimension. When the original indices are at most two and the dimension is at
least five, the reversed indices are at least three. The relative Morse-band comparison then
identifies the path components and the based fundamental groups by the actual boundary inclusion.

The reversal is the dual handle decomposition of Gompf–Stipsicz, *4-Manifolds and Kirby
Calculus*, §4.2, pp. 104–108. Compare Hatcher, *Algebraic Topology*, Proposition 1.26(b), and
Kirby, *Celebratio Mathematica* 785, third lemma, for the inclusion on fundamental groups.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold Topology

namespace TauCeti.IsTriadFunction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {f : M → ℝ}

/-- On the interior the reversed function is Morse, and its critical indices are at least
three when the original interior indices are at most two and the dimension is at least five. -/
private theorem reverse_morseInterior [FiniteDimensional ℝ E]
    (hf : IsTriadFunction I ∅ (I.boundary M) f)
    (hm : IsMorseOn I f (I.interior M)) (hdim : 5 ≤ Module.finrank ℝ E)
    (hindex : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ 2) :
    IsMorse 𝓘(ℝ, E) ((fun x ↦ 1 - f x) ∘ (Subtype.val : I.interior M → M)) ∧
      ∀ x ∈ criticalPoints 𝓘(ℝ, E) ((fun x ↦ 1 - f x) ∘ (Subtype.val : I.interior M → M)),
        3 ≤ manifoldMorseIndex 𝓘(ℝ, E) ((fun x ↦ 1 - f x) ∘ Subtype.val) x := by
  let g : I.interior M → ℝ := f ∘ Subtype.val
  let φ : ℝ → ℝ := fun s ↦ 1 - s
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub contDiff_id
  have hφ' (s : ℝ) : deriv φ s < 0 := by
    have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).deriv
    change deriv φ s = 0 - 1 at h
    rw [h]
    norm_num
  have hg : IsMorse 𝓘(ℝ, E) g := by
    refine isMorse_iff.2 ⟨hf.contMDiff.comp I.contMDiff_subtypeVal_interior, fun x hx ↦ ?_⟩
    have hcrit := (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero).2 hx
    rw [show g = f ∘ Subtype.val from rfl, criticalPoints_comp_subtypeVal_interior] at hcrit
    exact (isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff f x).2
      ((isMorseOn_iff_criticalPoints_of_subset_interior Subset.rfl).1 hm |>.2
        x x.property hcrit)
  change IsMorse 𝓘(ℝ, E) (φ ∘ g) ∧
    ∀ x ∈ criticalPoints 𝓘(ℝ, E) (φ ∘ g), 3 ≤ manifoldMorseIndex 𝓘(ℝ, E) (φ ∘ g) x
  refine ⟨hg.scalar_comp (fun _ ↦ hφ.contDiffAt) (fun x ↦ (hφ' (g x)).ne), fun x hx ↦ ?_⟩
  have hx' := (mem_criticalPoints_scalar_comp_iff
    (hg.contMDiff.mdifferentiableAt (by simp)) (hφ' (g x)).ne).1 hx
  have hnd := hg.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx'
  have hsum := hnd.manifoldMorseIndex_scalar_comp_add_manifoldMorseIndex_eq_finrank
    (hφ.contDiffAt.of_le (by simp)) (hφ' (g x))
  have hlow : manifoldMorseIndex 𝓘(ℝ, E) g x ≤ 2 := by
    rw [show g = f ∘ Subtype.val from rfl, manifoldMorseIndex_comp_subtypeVal_interior]
    rw [show g = f ∘ Subtype.val from rfl, criticalPoints_comp_subtypeVal_interior] at hx'
    exact hindex x hx'
  omega

variable [CompactSpace M] [T2Space M] [IsManifold I ∞ M]

/-- The boundary inclusion of an absolute low-index Morse triad reaches every component and
is injective on path components. At each boundary point it induces a bijection on fundamental
groups. The supplied collar is a collar of the native boundary inclusion. -/
theorem boundaryComparison (hf : IsTriadFunction I ∅ (I.boundary M) f)
    (hm : IsMorseOn I f (I.interior M)) (hdim : 5 ≤ Module.finrank ℝ E)
    (hindex : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ 2)
    (hcollar : IsCollared (Subtype.val : I.boundary M → M)) :
    (∀ x : M, ∃ b : I.boundary M, Joined (b : M) x) ∧
      (∀ b c : I.boundary M, Joined (b : M) (c : M) → Joined b c) ∧
      (∀ b : I.boundary M,
        Bijective (FundamentalGroup.map (ContinuousMap.subtypeVal (I.boundary M)) b)) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨c, hc⟩ := isCollared_iff.1 hcollar
  let j : I.interior M → M := Subtype.val
  let F : M → ℝ := fun x ↦ 1 - f x
  have hj : IsOpenEmbedding j := (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal
  have hF : Continuous F := continuous_const.sub hf.contMDiff.continuous
  have hFb (x : M) : F x ≤ 1 := by
    change 1 - f x ≤ 1
    linarith [hf.nonneg x]
  have hB (x : M) (hx : x ∈ I.boundary M) : F x ≤ 0 := by
    change 1 - f x ≤ 0
    simp [hf.apply_eq_one_iff.mpr hx]
  have hJ (x : M) (hx : x ∉ range j) : F x ≤ 0 := by
    apply hB
    have hxc : x ∈ (range j)ᶜ := hx
    simpa only [j, I.compl_range_subtypeVal_interior] using hxc
  have hcompact (a b : ℝ) (_ : 0 < a) (_ : a ≤ b) : IsCompact (F ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage hF).isCompact
  have hBW : I.boundary M ⊆ range c := fun x hx ↦ hc.range_subset_range ⟨⟨x, hx⟩, rfl⟩
  have hcmap : hc.homotopyEquivRange.toFun = ContinuousMap.inclusion hBW := by
    apply ContinuousMap.ext
    intro b
    exact Subtype.ext (hc.coe_homotopyEquivRange_apply b)
  have hW : (ContinuousMap.inclusion hBW).IsWeakHomotopyEquivalence :=
    hcmap ▸ hc.homotopyEquivRange.isWeakHomotopyEquivalence
  have hpos (x : M) (hx : x ∉ I.boundary M) : 0 < F x :=
    sub_pos.mpr (lt_of_le_of_ne (hf.le_one x) (fun he ↦ hx (hf.apply_eq_one_iff.mp he)))
  have hsmall := exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos
    (hc.isOpenEmbedding.isOpen_range.mem_nhdsSet.2 hBW)
  have hbdd : BddAbove (range F) := ⟨1, by rintro _ ⟨x, rfl⟩; exact hFb x⟩
  obtain ⟨hrev, hrevIndex⟩ := hf.reverse_morseInterior hm hdim hindex
  refine ⟨hrev.exists_joined_of_isOpenEmbedding hj hF hbdd hJ hB hcompact hrevIndex hW hsmall
      (by decide), fun b c h ↦ ?_, fun b ↦ ?_⟩
  · exact (hrev.joined_subtypeVal_iff_of_isOpenEmbedding hj hF hbdd hJ hB hcompact hrevIndex
      hW hsmall (by decide)).1 h
  · rw [← FundamentalGroup.mapOfEq_rfl]
    exact (HomotopyGroup.bijective_map_iff_bijective_mapOfEq _ _).1
      (hrev.bijective_homotopyGroupMap_subtypeVal_of_isOpenEmbedding (N := Fin 1) hj hF hbdd
        hJ hB hcompact hrevIndex hW hsmall (by norm_num) b)

/-- The boundary of a connected compact absolute low-index Morse triad is path connected. -/
theorem pathConnectedSpace_boundary [ConnectedSpace M]
    (hf : IsTriadFunction I ∅ (I.boundary M) f)
    (hm : IsMorseOn I f (I.interior M)) (hdim : 5 ≤ Module.finrank ℝ E)
    (hindex : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ 2)
    (hcollar : IsCollared (Subtype.val : I.boundary M → M)) : PathConnectedSpace (I.boundary M) := by
  obtain ⟨hsurj, hinj, -⟩ := hf.boundaryComparison hm hdim hindex hcollar
  have := I.pathConnectedSpace M
  obtain ⟨b, -⟩ := hsurj (Classical.arbitrary M)
  exact ⟨⟨b⟩, fun b c ↦ hinj b c (PathConnectedSpace.joined _ _)⟩

/-- The group isomorphism induced by the actual boundary inclusion. -/
noncomputable def boundaryFundamentalGroupMulEquiv
    (hf : IsTriadFunction I ∅ (I.boundary M) f)
    (hm : IsMorseOn I f (I.interior M)) (hdim : 5 ≤ Module.finrank ℝ E)
    (hindex : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ 2)
    (hcollar : IsCollared (Subtype.val : I.boundary M → M)) (b : I.boundary M) :
    FundamentalGroup (I.boundary M) b ≃* FundamentalGroup M (b : M) :=
  MulEquiv.ofBijective (FundamentalGroup.map (ContinuousMap.subtypeVal (I.boundary M)) b)
    ((hf.boundaryComparison hm hdim hindex hcollar).2.2 b)

/-- Evaluating the boundary isomorphism applies the fundamental-group map of the inclusion. -/
@[simp]
theorem boundaryFundamentalGroupMulEquiv_apply
    (hf : IsTriadFunction I ∅ (I.boundary M) f)
    (hm : IsMorseOn I f (I.interior M)) (hdim : 5 ≤ Module.finrank ℝ E)
    (hindex : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ 2)
    (hcollar : IsCollared (Subtype.val : I.boundary M → M)) (b : I.boundary M)
    (γ : FundamentalGroup (I.boundary M) b) :
    hf.boundaryFundamentalGroupMulEquiv hm hdim hindex hcollar b γ =
      FundamentalGroup.map (ContinuousMap.subtypeVal (I.boundary M)) b γ := by
  unfold boundaryFundamentalGroupMulEquiv
  rfl

end TauCeti.IsTriadFunction
