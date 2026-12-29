/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Continuation
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.Fibration

/-!
# The index spectral sequence of every Brown model is the Serre spectral sequence from `E₂` on

Let `C ⊆ B` be a CW complex containing the path component of `b`, and `p : E → B` a map. For
Brown's model of `C` (`TauCeti.brownModel`), whose generators are the cells of `C`, the fibration
comparison identifies the index spectral sequence of the twisted complex with coefficients in the
chains `C_*(F'_b)` on the fibre of the Moore-path replacement `E' → B` with the Serre spectral
sequence on cubical chains of `E' → B`, on every page from the first one on
(`TauCeti.brownModelSerreSpectralSequenceIso`). This file shows that the index spectral sequence of
**every** Brown model `M` at `b` (`TauCeti.BrownModel`) is isomorphic to that Serre spectral
sequence from the second page `E₂` on, page `3` in Mathlib's numbering
(`TauCeti.BrownModel.exists_forall_isIso_hom_cubicalSerreSpectralSequence`), whatever its
generators in the universe of `B` and `R`, such as the critical points of a Morse function. When
`p` is a Serre fibration, the same holds for the Serre spectral sequence of `p` on singular chains
(`TauCeti.BrownModel.exists_forall_isIso_hom_serreSpectralSequence`).

The spaces `E` and `B`, the ring `R` and the generators of `M` live in one universe `u`: the Serre
spectral sequences are spectral sequences in `ModuleCat.{u} R`, while the index spectral sequence
of a model whose generators lie in a universe `v` is one in `ModuleCat.{v} R`, so the two can only
be compared when `v = u`.

The comparison runs through Brown's model of `C`. Any two Brown models at `b` are homologous
(`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy`), and over the chains on the Moore loops,
which have no elements of positive cohomological degree, the continuation cocycle of such a
homology induces an isomorphism of index spectral sequences from `E₂` on
(`TauCeti.RowFiniteHomologous.isIso_indexSpectralSequenceMap_hom`): its continuation cocycles do not
raise the index, and the homotopies joining their composites to the identities raise it by at most
one, so they do not change the induced maps from `E₂` on. On the first page the isomorphism fails
in general, since the first page of the index spectral sequence is a sum over the generators of
`M`, while that of the Serre spectral sequence is a sum over the cells of `C`.

This is the comparison of spectral sequences in the fibration theorem of Barraud, Damian,
Humilière and Oancea (BDHO Theorem 7.2.1) for every Brown model over a CW base. The isomorphism is
not claimed to be induced by the fibration comparison of `M` itself. Over a path-connected base with
no CW structure, such as a closed connected manifold, the corresponding statement for a Serre
fibration is `TauCeti.BrownModel.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence`. For
the DG Morse complex of a Morse function on a manifold in `Type` with base in `Type`, with no
condition on the indices of its critical points, apply these results to its Brown model
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`: the dot-notation term
`(hX.morseBrownModel h hf hc hdense hθ K Γ hε).exists_forall_isIso_hom_serreSpectralSequence`
applied to `τ hW hp`, and likewise for the cubical version. The hypothesis `hε` of
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`, that the path-loop augmentation of the evaluated
Latour cells is a quasi-isomorphism, holds over every commutative ring when `θ` is a weak homotopy
equivalence and the chains of the cell chain system `Γ` represent fundamental classes of the Latour
cells (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_isRepresenting`). Such a `Γ`
exists over every chain system `S` representing cell-oriented fundamental classes of the trajectory
spaces (`TauCeti.IsAdaptedPseudoGradient.RepresentsCellOrientedFundamentalClasses`), so the
Barraud–Cornea cocycle of `S` is the cocycle of a Brown model
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`).

## Main results

* `TauCeti.BrownModel.exists_forall_isIso_hom_cubicalSerreSpectralSequence`: the index spectral
  sequence of a Brown model with coefficients in `C_*(F'_b)` is isomorphic to the Serre spectral
  sequence on cubical chains of `E' → B` from `E₂` on.
* `TauCeti.BrownModel.exists_forall_isIso_hom_serreSpectralSequence`: for a Serre fibration `p`,
  it is isomorphic to the Serre spectral sequence of `p` on singular chains from `E₂` on.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

open MooreReplacement

namespace BrownModel

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}
  (M : BrownModel B b H R P ind)
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
include τ hC

/-- Composing the morphism induced by the continuation cocycle of a homology from a Brown model
`M` to Brown's model of a CW complex `C` with an isomorphism out of the index spectral sequence of
Brown's model gives a morphism out of the index spectral sequence of `M`, with coefficients in the
chains on the fibre `F'_b` of the Moore-path replacement of `p`, which is an isomorphism on every
page `r ≥ 3`. -/
private theorem exists_forall_isIso_hom_of_iso (p : C(E, B))
    {S : CohomologicalSpectralSequence (ModuleCat R) 2}
    (e : (brownModel H R τ hC).cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) ≅ S) :
    ∃ φ : M.cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ h ↦ M.cocycle_m_eq_zero_of_le h) ⟶ S,
      ∀ (r : ℤ) (hr : 3 ≤ r), IsIso (φ.hom r) := by
  have h𝒜 (n : ℤ) (hn : 0 < n) := cubicalChainGrading_eq_bot (MooreLoopSpace B b) R hn
  obtain ⟨η, -⟩ := M.exists_rowFiniteHomologous_homotopy (brownModel H R τ hC)
  refine ⟨η.ν.indexSpectralSequenceMap _ _ _ (fun _ _ ↦ η.ν.ν_eq_zero_of_lt_of_nonpos h𝒜) ≫ e.hom,
    fun r hr ↦ ?_⟩
  have := η.isIso_indexSpectralSequenceMap_hom
    (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
    (fun _ _ h ↦ M.cocycle_m_eq_zero_of_le h)
    (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) h𝒜 r hr
  rw [SpectralSequence.comp_hom]
  infer_instance

/-- **The index spectral sequence of every Brown model is the Serre spectral sequence from `E₂`
on.** Let `C ⊆ B` be a CW complex containing the path component of `b`, and `p : E → B` a map. For
every Brown model `M` at `b`, there is a morphism from the index spectral sequence of the twisted
complex of `M` with coefficients in the chains on the fibre `F'_b` of the Moore-path replacement
of `p` to the Serre spectral sequence on cubical chains of the end point map `E' → B`, which is an
isomorphism on every page `r ≥ 3`, that is from `E₂` on. -/
theorem exists_forall_isIso_hom_cubicalSerreSpectralSequence (p : C(E, B)) :
    ∃ φ : M.cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ h ↦ M.cocycle_m_eq_zero_of_le h) ⟶
      TopCat.cubicalSerreSpectralSequence C (TopCat.ofHom (endpoint p)) R,
      ∀ (r : ℤ) (hr : 3 ≤ r), IsIso (φ.hom r) :=
  M.exists_forall_isIso_hom_of_iso τ hC p (brownModelSerreSpectralSequenceIso τ hC p)

/-- **The index spectral sequence of every Brown model is the Serre spectral sequence of a Serre
fibration from `E₂` on.** Let `C ⊆ B` be a CW complex containing the path component of `b`, and
`p : E → B` a Serre fibration. For every Brown model `M` at `b`, there is a morphism from the index
spectral sequence of the twisted complex of `M` with coefficients in the chains on the fibre `F'_b`
of the Moore-path replacement of `p` to the Serre spectral sequence of `p` on singular chains,
which is an isomorphism on every page `r ≥ 3`, that is from `E₂` on. -/
theorem exists_forall_isIso_hom_serreSpectralSequence {p : C(E, B)}
    (hp : TopCat.serreFibrations (TopCat.ofHom p)) :
    ∃ φ : M.cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ h ↦ M.cocycle_m_eq_zero_of_le h) ⟶
      TopCat.serreSpectralSequence C (TopCat.ofHom p) R,
      ∀ (r : ℤ) (hr : 3 ≤ r), IsIso (φ.hom r) :=
  M.exists_forall_isIso_hom_of_iso τ hC p (brownModelFibrationSerreSpectralSequenceIso τ hC hp)

end BrownModel

end TauCeti
