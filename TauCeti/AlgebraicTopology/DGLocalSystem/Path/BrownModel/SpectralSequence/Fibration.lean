/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Coefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Transport
public import TauCeti.AlgebraicTopology.Singular.Fibration.MooreReplacement
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality

/-!
# Brown's theorem on spectral sequences for a fibration

Let `C ⊆ B` be a CW complex containing the path component of `b`, and `p : E → B` a map. For
Brown's model of `C` (`TauCeti.brownModel`), the fibration comparison identifies the index
spectral sequence of the twisted complex with coefficients in the chains `C_*(F'_b)` on the fibre
of the Moore-path replacement `E' → B` of `p` with the Serre spectral sequence on cubical chains
of `E' → B` (`TauCeti.brownModelSerreSpectralSequenceIso`). This file moves both ends of that
isomorphism to the fibration `p` itself.

* **The total space.** When `p` is a Serre fibration, the inclusion `E → E'` of `p` into its
  Moore-path replacement is a weak homotopy equivalence on every fibre, so it induces an
  isomorphism from the Serre spectral sequence of `p` to that of `E' → B`
  (`TauCeti.TopCat.isIso_serreSpectralSequenceMapOver_mooreReplacementIncl`). Together with the
  comparison of cubical and simplicial chains (`TauCeti.filteredSpaceCubicalSpectralSequenceIso`),
  the index spectral sequence with coefficients in `C_*(F'_b)` is the Serre spectral sequence of
  `p` on singular chains (`TauCeti.brownModelFibrationSerreSpectralSequenceIso`). A Hurewicz
  fibration is a Serre fibration, and for it the inclusion is even a fibre homotopy equivalence
  (`TauCeti.MooreReplacement.fiberHomotopyEquiv`).
* **The coefficients.** When `p` has a transitive Moore lifting function `Φ`, transport
  `C_*(F'_b) → C_*(F)_Φ` onto the chains on the fibre `F = p⁻¹(b)`, with the loops acting
  through `Φ`, is a quasi-isomorphism of DG local systems
  (`TauCeti.isQuasiIso_transportLocalSystemHom`). The generators of Brown's model are cells, of
  nonnegative index, so it induces an isomorphism of index spectral sequences from the first page
  on (`TauCeti.RowFiniteTwistingCocycle.isIso_indexSpectralSequenceCoefficientMap`). A Moore
  lifting function makes `p` a Hurewicz fibration
  (`TauCeti.MooreLiftingFunction.isHurewiczFibration`), hence a Serre fibration, so the index
  spectral sequence with coefficients in `C_*(F)_Φ` is the Serre spectral sequence of `p`
  (`TauCeti.brownModelLiftingSerreSpectralSequenceIso`).

This is the comparison of spectral sequences in the fibration theorem of Barraud, Damian,
Humilière and Oancea (BDHO Theorem 7.2.1), for Brown's model and a fibration with a transitive
lifting function. On the second page it computes the classical `E²` term of the Serre spectral
sequence of `p` as the homology of the classical complex of Brown's cocycle on the homology of the
fibre `F` itself, with the fundamental group acting through the transport of `Φ`
(`TauCeti.brownModelLiftingSerreSecondPageXIso`).

## Main definitions

* `TauCeti.brownModelFibrationSerreSpectralSequenceIso`: for a Serre fibration `p`, the index
  spectral sequence of Brown's model with coefficients in `C_*(F'_b)` is the Serre spectral
  sequence of `p`.
* `TauCeti.brownModelLiftingSerreSpectralSequenceIso`: for a transitive lifting function `Φ`, the
  same with coefficients in `C_*(F)_Φ`.
* `TauCeti.brownModelLiftingSerreSecondPageXIso`: the second page of the Serre spectral sequence of
  `p` is the homology of the classical complex of Brown's cocycle on the cohomology of `C_*(F)_Φ`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and §7.2 (Theorem 7.2.1).
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

open MooreReplacement

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type u} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)

/-! ### The total space of a Serre fibration -/

/-- **Brown's theorem on spectral sequences for a Serre fibration.** Let `C ⊆ B` be a CW
complex containing the path component of `b` and `p : E → B` a Serre fibration. For Brown's
model of `C`, the index spectral sequence of the twisted complex with coefficients in the chains
on the fibre `F'_b` of the Moore-path replacement of `p` is isomorphic to the Serre spectral
sequence of `p` on singular chains, on every page from the first one on. It is Brown's isomorphism
`TauCeti.brownModelSerreSpectralSequenceIso` onto the Serre spectral sequence on cubical chains of
the Moore-path replacement `E' → B`, followed by the comparison of cubical and simplicial chains
and the inverse of the isomorphism induced by the inclusion `E → E'`, which is a weak homotopy
equivalence on every fibre. -/
def brownModelFibrationSerreSpectralSequenceIso {p : C(E, B)}
    (hp : TopCat.serreFibrations (TopCat.ofHom p)) :
    (brownModel H R τ hC).cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h) ≅
      TopCat.serreSpectralSequence C (TopCat.ofHom p) (ModuleCat.of R R) :=
  haveI := TopCat.isIso_serreSpectralSequenceMapOver_mooreReplacementIncl (C := C)
      (ModuleCat.of R R) hp
  brownModelSerreSpectralSequenceIso τ hC p ≪≫
    filteredSpaceCubicalSpectralSequenceIso R _ ≪≫
    (asIso (TopCat.serreSpectralSequenceMapOver C (ModuleCat.of R R) (p := TopCat.ofHom p)
      (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (incl p))
      (TopCat.hom_ext (endpoint_comp_incl p)))).symm

/-- **The characteristic square of `TauCeti.brownModelFibrationSerreSpectralSequenceIso`.**
Followed by the morphism of Serre spectral sequences induced by the inclusion `E → E'` of `p` into
its Moore-path replacement, the isomorphism is the morphism of spectral sequences induced by the
fibration comparison of Brown's model, followed by the comparison of cubical and simplicial
chains. -/
@[reassoc (attr := simp)]
theorem brownModelFibrationSerreSpectralSequenceIso_hom_comp {p : C(E, B)}
    (hp : TopCat.serreFibrations (TopCat.ofHom p)) :
    (brownModelFibrationSerreSpectralSequenceIso (H := H) (R := R) τ hC hp).hom ≫
        TopCat.serreSpectralSequenceMapOver C (ModuleCat.of R R) (p := TopCat.ofHom p)
          (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (incl p))
          (TopCat.hom_ext (endpoint_comp_incl p)) =
      (brownModel H R τ hC).serreSpectralSequenceMap p
          (brownModel_comparison_mem_pathFromChainSkeleton τ hC)
          (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h) ≫
        (filteredSpaceCubicalSpectralSequenceIso R _).hom := by
  simp [brownModelFibrationSerreSpectralSequenceIso]

/-! ### The coefficients of a transitive lifting function -/

/-- **Brown's theorem on spectral sequences for a transitive lifting function.** Let `C ⊆ B` be a
CW complex containing the path component of `b`, and `Φ` a transitive Moore lifting function for
`p : E → B`. For Brown's model of `C`, the index spectral sequence of the twisted complex with
coefficients in the DG local system `C_*(F)_Φ` on the fibre `F = p⁻¹(b)` is isomorphic to the
Serre spectral sequence of `p` on singular chains, on every page from the first one on. It is the
inverse of the isomorphism of index spectral sequences induced by transport
`C_*(F'_b) → C_*(F)_Φ`, a quasi-isomorphism of coefficients, followed by
`TauCeti.brownModelFibrationSerreSpectralSequenceIso`. -/
def brownModelLiftingSerreSpectralSequenceIso {p : C(E, B)} {Φ : MooreLiftingFunction p}
    (hΦ : Φ.IsTransitive) :
    letI := hΦ.mulAction b
    letI := hΦ.continuousSMul b
    (brownModel H R τ hC).cocycle.indexSpectralSequence
        (liftingLocalSystem (R := R) hΦ b).isDGRightModule
        (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h) ≅
      TopCat.serreSpectralSequence C (TopCat.ofHom p) (ModuleCat.of R R) :=
  letI := hΦ.mulAction b
  letI := hΦ.continuousSMul b
  haveI := (brownModel H R τ hC).cocycle.isIso_indexSpectralSequenceCoefficientMap _ _
    (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h) (a := -1)
    (fun _ ↦ by lia) (isQuasiIso_transportLocalSystemHom (R := R) hΦ b)
  (asIso ((brownModel H R τ hC).cocycle.indexSpectralSequenceCoefficientMap _ _
      (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h)
      (transportLocalSystemHom hΦ b))).symm ≪≫
    brownModelFibrationSerreSpectralSequenceIso τ hC
      ((Φ.isHurewiczFibration.{u}).mem_serreFibrations (p := TopCat.ofHom p))

/-- **Transport and the spectral-sequence isomorphisms.** The isomorphism
`TauCeti.brownModelLiftingSerreSpectralSequenceIso` for a transitive lifting function `Φ` is
compatible with `TauCeti.brownModelFibrationSerreSpectralSequenceIso` along the morphism of index
spectral sequences induced by transport `C_*(F'_b) → C_*(F)_Φ`. -/
@[reassoc (attr := simp)]
theorem indexSpectralSequenceCoefficientMap_brownModelLiftingSerreSpectralSequenceIso_hom
    {p : C(E, B)} {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive) :
    letI := hΦ.mulAction b
    letI := hΦ.continuousSMul b
    (brownModel H R τ hC).cocycle.indexSpectralSequenceCoefficientMap _ _
          (fun _ _ ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le)
          (transportLocalSystemHom hΦ b) ≫
        (brownModelLiftingSerreSpectralSequenceIso τ hC hΦ).hom =
      (brownModelFibrationSerreSpectralSequenceIso τ hC
        ((Φ.isHurewiczFibration.{u}).mem_serreFibrations (p := TopCat.ofHom p))).hom := by
  simp [brownModelLiftingSerreSpectralSequenceIso]

/-- **The second page of the Serre spectral sequence of a fibration through Brown's model.** Let
`C ⊆ B` be a CW complex containing the path component of `b`, and `Φ` a transitive Moore lifting
function for `p : E → B`. The object at `(i, j)` of the page `3` of the Serre spectral sequence of
`p` (the classical `E₂` page, in Mathlib's numbering of pages) is the homology in degree `j + 1`
of the classical complex of Brown's cocycle on the cohomology `H^{i + 2j + 1}` of the chains
`C_*(F)_Φ` on the fibre `F = p⁻¹(b)`: in degree `q`, the finitely supported families indexed by
the `q`-cells with values in that cohomology, with the differential given by the truncations of
the entries of Brown's cocycle in the group ring of `π₁(B, b)`, acting on the homology of `F`
through the transport of `Φ`. -/
def brownModelLiftingSerreSecondPageXIso {p : C(E, B)} {Φ : MooreLiftingFunction p}
    (hΦ : Φ.IsTransitive) (i j : ℤ) :
    letI := hΦ.mulAction b
    letI := hΦ.continuousSMul b
    ((TopCat.serreSpectralSequence C (TopCat.ofHom p) (ModuleCat.of R R)).page 3).X (i, j) ≅
      (RowFiniteTwistingCocycle.indexCohomologyComplex
        (liftingLocalSystem (R := R) hΦ b).isDGRightModule
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h)
        (i + 2 * j + 1)).homology (j + 1) :=
  letI := hΦ.mulAction b
  letI := hΦ.continuousSMul b
  ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ (i, j)).mapIso
      (brownModelLiftingSerreSpectralSequenceIso (H := H) (R := R) τ hC hΦ).symm ≪≫
    RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology _ _ i j

/-- The second-page isomorphism for a transitive lifting function is the image on the object at
`(i, j)` of page `3` of the inverse of `TauCeti.brownModelLiftingSerreSpectralSequenceIso`,
followed by the second-page isomorphism
`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology` of the index
spectral sequence. -/
theorem brownModelLiftingSerreSecondPageXIso_eq {p : C(E, B)} {Φ : MooreLiftingFunction p}
    (hΦ : Φ.IsTransitive) (i j : ℤ) :
    letI := hΦ.mulAction b
    letI := hΦ.continuousSMul b
    brownModelLiftingSerreSecondPageXIso (H := H) (R := R) τ hC hΦ i j =
      ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ (i, j)).mapIso
          (brownModelLiftingSerreSpectralSequenceIso (H := H) (R := R) τ hC hΦ).symm ≪≫
        RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology _ _ i j :=
  (rfl)

end TauCeti
