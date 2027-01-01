/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Signed.Hypercube.Comparison
public import TauCeti.LowDimTopology.Plumbing.Signed.OneBadVertex
import Mathlib.Data.Finset.Grade
import TauCeti.Algebra.Homology.Contraction.Perturbation.TwoTerm

/-!
# The surgery hypercubes of a plumbing tree with at most one bad vertex

Let `H` be a hypercube of chain complexes over `R[[U]]` on the subsets of the vertices of a plumbing
graph, which contracts vertex by vertex onto the towers `R[[U]]` over the points of the lattice, and
whose transferred edge maps are the face maps of the lattice, multiplied by units. The link surgery
complexes of Manolescu and Ozsváth for connected sums of Hopf links have this shape. Besides the
edge maps there are the transferred arrows along the faces of the cube of dimension at least two,
and to identify the total complex of `H` with the completed oriented lattice complex one has to
dispose of these.

For a plumbing tree with at most one bad vertex, no information on them is needed: the total complex
of `H` is homotopy equivalent to the completed oriented lattice complex whatever they are. The
lattice complex contracts onto chains on cubes of dimension zero and one, by the reduction theorem
(`TauCeti.PlumbingGraph.exists_linearSpecialContraction_completedSignedLatticeDifferential`), and
the higher arrows lower the dimension of the cubes by at least two. So by the perturbation lemma
they do not change the homotopy type
(`TauCeti.LinearSpecialContraction.nonempty_linearHomotopyEquiv_add`).

There is no bound on the number of vertices, no condition on the coefficient ring, and no condition
on the framing of the exceptional vertex. Surgery hypercubes are not constructed here: they enter as
an arbitrary hypercube with the given edge maps.

## Main results

* `TauCeti.PlumbingCube.HasUnitFaceMaps.nonempty_linearHomotopyEquiv_of_contraction`: a hypercube on
  the lattice with unit face maps has the homotopy type of the weighted cube complex, as soon as
  that complex contracts onto cubes of dimension at most one.
* `PlumbingGraph.nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential_of_isTree`, in the
  namespace `TauCeti`: the comparison for plumbing trees with at most one bad vertex.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962) (the comparison over `𝔽₂[[U]]` for plumbing
  trees).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the link surgery hypercube).
* T. László and A. Némethi, *Reduction theorem for lattice cohomology*,
  [arXiv:1302.4716](https://arxiv.org/abs/1302.4716).
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} [LinearOrder V] [Fintype V] {R : Type*} [CommRing R] {w : PlumbingCube V → ℤ}

section Rescaled

variable {H : ChainHypercube (PowerSeries R) fun _ : Finset V ↦ (V → ℤ) → PowerSeries R}
  {a b : V → PlumbingCube V → (PowerSeries R)ˣ}

/-- The identification of the completed chains with the total module of a hypercube on the lattice,
rescaled by units. -/
private def rescaledVertexEquiv (g : PlumbingCube V → (PowerSeries R)ˣ) :
    (PlumbingCube V → PowerSeries R) ≃ₗ[PowerSeries R]
      ((S : Finset V) → (V → ℤ) → PowerSeries R) :=
  (completedChainVertexEquiv V R).trans (LinearEquiv.piCongrRight fun S ↦ (rescale g S).symm)

/-- If a rescaling matches the edge maps of a hypercube on the lattice without vertex differentials
with those of the lattice complex, it carries the total differential to the lattice differential up
to terms which lower the dimension of the cubes by at least two. -/
private theorem conj_total_sub_apply_eq_zero (hw : IsFaceMonotone w)
    (h₀ : ∀ S, H.arrow S S = 0) {g : PlumbingCube V → (PowerSeries R)ˣ}
    (hg : ∀ ⦃S T : Finset V⦄, S ⋖ T →
      (completedSignedWeightedHypercube R w hw).arrow S T ∘ₗ (rescale g S).toLinearMap =
        (rescale g T).toLinearMap ∘ₗ H.arrow S T)
    {q : ℕ} {f : PlumbingCube V → PowerSeries R} (hf : ∀ C, q + 2 ≤ #C.directions → f C = 0)
    {C : PlumbingCube V} (hC : q ≤ #C.directions) :
    ((rescaledVertexEquiv g).symm.conj H.total - completedSignedWeightedBoundary R w) f C = 0 := by
  obtain ⟨T, y, rfl⟩ : ∃ T y, C = ⟨y, Tᶜ⟩ := ⟨C.directionsᶜ, C.base, by simp⟩
  set L := completedSignedWeightedHypercube R w hw
  have h₁ : (rescaledVertexEquiv g).symm.conj H.total f ⟨y, Tᶜ⟩ =
      ∑ S, rescale g T (H.arrow S T
        ((rescale g S).symm (completedChainVertexEquiv V R f S))) y := by
    simp [rescaledVertexEquiv, LinearEquiv.conj_apply_apply, mul_sum]
  have h₂ : completedSignedWeightedBoundary R w f ⟨y, Tᶜ⟩ =
      ∑ S, L.arrow S T (completedChainVertexEquiv V R f S) y := by
    rw [← completedChainVertexEquiv_apply (completedSignedWeightedBoundary R w f),
      ← total_completedSignedWeightedHypercube_completedChainVertexEquiv hw,
      ChainHypercube.total_apply, Finset.sum_apply]
  rw [LinearMap.sub_apply, Pi.sub_apply, h₁, h₂, ← sum_sub_distrib]
  refine sum_eq_zero fun S _ ↦ ?_
  by_cases hST : S ⋖ T
  · have := LinearMap.congr_fun (hg hST) ((rescale g S).symm (completedChainVertexEquiv V R f S))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at this
    rw [← this, sub_self]
  rw [arrow_completedSignedWeightedHypercube_eq_zero_of_not_covBy hw hST, LinearMap.zero_apply,
    Pi.zero_apply, sub_zero]
  by_cases hsub : S ⊆ T
  · rcases eq_or_ne S T with rfl | hne
    · rw [h₀, LinearMap.zero_apply, map_zero, Pi.zero_apply]
    · -- The chain vanishes at the vertices at distance at least two below `T`.
      have hcard : #S + 2 ≤ #T := by
        have h₃ := card_lt_card (hsub.ssubset_of_ne hne)
        have h₄ : #S + 1 ≠ #T := fun h ↦ hST (covBy_iff_card_sdiff_eq_one.2 ⟨hsub, by
          rw [card_sdiff_of_subset hsub]
          lia⟩)
        lia
      have hfS : completedChainVertexEquiv V R f S = 0 := funext fun z ↦ by
        rw [completedChainVertexEquiv_apply, Pi.zero_apply]
        refine hf _ ?_
        have := card_le_univ T
        simp only [card_compl] at hC ⊢
        lia
      rw [hfS, map_zero, map_zero, map_zero, Pi.zero_apply]
  · rw [H.arrow_eq_zero hsub, LinearMap.zero_apply, map_zero, Pi.zero_apply]

/-- **Comparison of a hypercube on the lattice with a weighted cube complex which contracts onto
cubes of dimension at most one.** Let `H` be a hypercube on the functions from the lattice to
`R[[U]]`, without vertex differentials, whose edge maps are the face maps of a face-monotone weight
`w` multiplied by units. Suppose that the completed oriented boundary for `w` contracts by a
homotopy which raises the dimension of the cubes by at most one, and that the inclusion of the
retract takes values in the chains on cubes of dimension at most one. Then the total complex of `H`
is homotopy equivalent to the completed oriented boundary. There is no condition on the arrows of
`H` of length at least two. -/
theorem HasUnitFaceMaps.nonempty_linearHomotopyEquiv_of_contraction {N : Type*} [AddCommGroup N]
    [Module (PowerSeries R) N] {dN : Module.End (PowerSeries R) N} (hw : IsFaceMonotone w)
    (h : HasUnitFaceMaps w H a b) (h₀ : ∀ S, H.arrow S S = 0)
    (κ : LinearSpecialContraction (completedSignedWeightedBoundary R w) dN)
    (hκ : ∀ (q : ℕ) (f : PlumbingCube V → PowerSeries R), (∀ C, q ≤ #C.directions → f C = 0) →
      ∀ C, q + 1 ≤ #C.directions → κ.homotopy f C = 0)
    (hi : ∀ f C, 2 ≤ #C.directions → κ.incl f C = 0) :
    Nonempty (LinearHomotopyEquiv H.total (completedSignedWeightedBoundary R w)) := by
  obtain ⟨g, hg⟩ := h.exists_arrow_comp_rescale_eq hw h₀
    (hasUnitFaceMaps_completedSignedWeightedHypercube hw)
    fun S ↦ arrow_completedSignedWeightedHypercube_eq_zero_of_not_covBy hw fun h ↦ h.lt.ne rfl
  -- The chains on the cubes of dimension less than `q`.
  let F (q : ℕ) : Submodule (PowerSeries R) (PlumbingCube V → PowerSeries R) :=
    Submodule.pi {C | q ≤ #C.directions} fun _ ↦ ⊥
  have hF {q : ℕ} {f : PlumbingCube V → PowerSeries R} :
      f ∈ F q ↔ ∀ C, q ≤ #C.directions → f C = 0 := by simp [F, Submodule.mem_pi]
  let D' := (rescaledVertexEquiv g).symm.conj H.total
  have hsq : (completedSignedWeightedBoundary R w + (D' - completedSignedWeightedBoundary R w)) ∘ₗ
      (completedSignedWeightedBoundary R w + (D' - completedSignedWeightedBoundary R w)) =
        completedSignedWeightedBoundary R w ∘ₗ completedSignedWeightedBoundary R w := by
    rw [add_sub_cancel, completedSignedWeightedBoundary_comp_self hw, ← LinearEquiv.conj_comp,
      H.total_comp_total, map_zero]
  obtain ⟨E⟩ := κ.nonempty_linearHomotopyEquiv_add (F := F) (n := Fintype.card V + 1)
    (δ := D' - completedSignedWeightedBoundary R w)
    ((Submodule.eq_bot_iff _).2 fun f hf ↦ funext fun C ↦ hF.1 hf C (Nat.zero_le _))
    (eq_top_iff.2 fun f _ ↦ hF.2 fun C hC ↦ absurd (card_le_univ C.directions) (by lia))
    (fun q ↦ Submodule.map_le_iff_le_comap.2 fun f hf ↦ hF.2 (hκ q f (hF.1 hf)))
    (by rintro _ ⟨f, rfl⟩; exact hF.2 (hi f))
    (fun q ↦ Submodule.map_le_iff_le_comap.2 fun f hf ↦ hF.2 fun C hC ↦
      conj_total_sub_apply_eq_zero hw h₀ hg (hF.1 hf) hC) hsq
  rw [add_sub_cancel] at E
  refine ⟨LinearHomotopyEquiv.trans (.ofLinearEquiv (rescaledVertexEquiv g).symm ?_) E⟩
  exact LinearMap.ext fun _ ↦ by simp [D', LinearEquiv.conj_apply_apply]

end Rescaled

end PlumbingCube

namespace PlumbingGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {R : Type*} [CommRing R] {P : PlumbingGraph V}
  {v₀ : V} {C : Finset V → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module (PowerSeries R) (C S)]
  {H : ChainHypercube (PowerSeries R) C}
  {dN : Finset V → Module.End (PowerSeries R) ((V → ℤ) → PowerSeries R)}
  {c : ∀ S, LinearSpecialContraction (H.arrow S S) (dN S)}
  {a b : V → PlumbingCube V → (PowerSeries R)ˣ}

/-- **The comparison for plumbing trees with at most one bad vertex.** Let `P` be a plumbing tree in
which every vertex other than `v₀` has framing at most minus its degree. Let `H` be a hypercube of
chain complexes over `R[[U]]` on the subsets of the vertices, whose vertex complexes contract onto
the functions from the lattice to `R[[U]]` with zero differential. If along the edges the
transferred arrows are the face maps of the characteristic cube weight of `k`, multiplied by
arbitrary units of `R[[U]]`, then the total complex of `H` is homotopy equivalent to the completed
oriented lattice complex.

There is no condition on the transferred arrows of length at least two, on the number of vertices,
on the framing of `v₀` or on the coefficient ring. -/
theorem nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential_of_isTree
    (hT : P.toSimpleGraph.IsTree)
    (hP : ∀ v ≠ v₀, P.weight v + P.toSimpleGraph.degree v ≤ 0) (k : P.characteristicVectors)
    (hdN : ∀ S, dN S = 0)
    (h : PlumbingCube.HasUnitFaceMaps (PlumbingCube.characteristicWeight P k) (H.transfer c) a b) :
    Nonempty (LinearHomotopyEquiv H.total (P.completedSignedLatticeDifferential R k)) := by
  have hred := exists_linearSpecialContraction_completedSignedLatticeDifferential R hT hP k
  rw [completedSignedLatticeDifferential_eq_completedSignedWeightedBoundary] at hred ⊢
  obtain ⟨_, _, dK, κ, hκ, hi⟩ := hred
  obtain ⟨E⟩ := h.nonempty_linearHomotopyEquiv_of_contraction
    (P.isFaceMonotone_plumbingCube_characteristicWeight k)
    (fun S ↦ (H.arrow_transfer_self c S).trans (hdN S)) κ hκ hi
  exact ⟨(H.transferContraction c).toLinearContraction.toLinearHomotopyEquiv.symm.trans E⟩

end PlumbingGraph

end TauCeti
