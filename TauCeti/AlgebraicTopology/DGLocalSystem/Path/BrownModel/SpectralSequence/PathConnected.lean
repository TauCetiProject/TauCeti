/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Continuation
public import TauCeti.AlgebraicTopology.DGLocalSystem.BaseChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Map
public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic
import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Map
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Independence
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.Fibration
import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase.ApproximationIndependence

/-!
# The index spectral sequence of a Brown model over a path-connected base

Let `p : E → B` be a Serre fibration, `b` a point of `B` and `M` a Brown model at `b`
(`TauCeti.BrownModel`). When `B` has a CW subcomplex `C` containing the path component of `b`, the
index spectral sequence of the twisted complex of `M` with coefficients in the chains `C_*(F'_b)` on
the fibre of the Moore-path replacement of `p` is isomorphic, from the second page `E²` on, to the
Serre spectral sequence of `p` over `C`
(`TauCeti.BrownModel.exists_forall_isIso_hom_serreSpectralSequence`). This file proves the same over
every path-connected base, such as a closed connected manifold, with no CW structure on it. The
Serre spectral sequence of `p` is then the one of its base change to a CW approximation of `B`
(`TopCat.Hom.arbitraryBaseSerreSpectralSequence`)
(`TauCeti.BrownModel.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence`).

The comparison passes through the pointed CW approximation `φ : W → B` at `b`, a weak homotopy
equivalence from a CW complex, and the base change `p' : W ×_B E → W`:

* `M` is homologous to the push-forward `φ_* N` of Brown's model `N` of `W`
  (`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy`), which gives an isomorphism of index
  spectral sequences from `E²` on;
* the index spectral sequence of `φ_* N` for `p` is that of `N` for `p'`, on every page
  (`TauCeti.BrownModel.nonempty_indexSpectralSequence_iso_map`): it is that of `N` with
  coefficients in the pullback `φ^* C_*(F'_b)`
  (`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceRestrictScalarsIso`), which is
  quasi-isomorphic to the DG local system of `p'`
  (`TauCeti.isQuasiIso_fibrationLocalSystemSquareMap_of_isWeakHomotopyEquivalence`);
* the index spectral sequence of `N` for `p'` is the Serre spectral sequence of `p'`, on every page
  (`TauCeti.brownModelFibrationSerreSpectralSequenceIso`);
* the Serre spectral sequences of the base changes of `p` to two CW approximations of `B` agree
  from `E²` on
  (`TauCeti.TopCat.exists_serreSpectralObject_pullback_hom_isIso_spectralSequenceMap_hom`).

The classical second page `E²` is page `3` in Mathlib's numbering. The first pages differ in
general: the first page of the index spectral sequence is a sum over the generators of `M`, that of
the Serre spectral sequence a sum over the cells of a CW approximation. The isomorphism is not
claimed to be induced by the fibration comparison of `M`, nor to be natural in `p`.

## Main results

* `TauCeti.BrownModel.nonempty_indexSpectralSequence_iso_map`: change of base for the index
  spectral sequence of a Brown model with coefficients in the chains on the fibre.
* `TauCeti.BrownModel.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence`: over a
  path-connected base, the index spectral sequence of every Brown model, with coefficients in the
  chains on the fibre of a Serre fibration, is the Serre spectral sequence from `E²` on.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

open MooreReplacement

namespace BrownModel

universe u

section BaseChange

variable {W B E' E : Type u} [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace E] {w : W} {b : B} {H : Type*} {R : Type u} [CommRing R] {P : Type*}
  {ind : P → ℤ}

/-- **Change of base for the index spectral sequence of a Brown model.** Let `φ : W → B` be a map
with `φ w = b` whose Moore loop map is a weak homotopy equivalence, `M` a Brown model at `w` whose
generators have indices bounded below, and `p ∘ h = φ ∘ p'` a commutative square from `p' : E' → W`
to `p : E → B` inducing a quasi-isomorphism `C_*(F'_{p'}) → φ^* C_*(F'_p)` of DG local systems.
Then the index spectral sequence of `M` with coefficients in the chains on the fibre of the
Moore-path replacement of `p'` is isomorphic, on every page, to that of the push-forward `φ_* M`
with coefficients in the chains on the fibre of the Moore-path replacement of `p`. -/
theorem nonempty_indexSpectralSequence_iso_map (M : BrownModel W w H R P ind) {a : ℤ}
    (ha : ∀ x, a < ind x) (φ : C(W, B)) (hb : φ w = b)
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence)
    {p' : C(E', W)} {p : C(E, B)} (h : C(E', E)) (hsq : p.comp h = φ.comp p')
    (hF : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h φ hsq hb)) :
    Nonempty (M.cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R)
        (fun _ _ h ↦ M.cocycle_m_eq_zero_of_le h) ≅
      (M.map φ hb hφ).cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ h ↦ (M.map φ hb hφ).cocycle_m_eq_zero_of_le h)) := by
  have hM := cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R
  have hm (x y : P) (hxy : ind x ≤ ind y) := M.cocycle_m_eq_zero_of_le hxy
  -- The morphism `C_*(F'_{p'}) → φ^* C_*(F'_p)` of coefficients.
  let f : DGRightModuleHom
      (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R)
      (hM.restrictScalars (loopChainMap R φ hb)) :=
    fibrationLocalSystemSquareMap R h φ hsq hb ≫
      (DGRightModuleCat.restrictScalarsObjIso (loopChainMap R φ hb)
        (fibrationLocalSystem R p b)).hom
  have hf : f.IsQuasiIso := hF.comp (DGRightModuleCat.isQuasiIso_of_isIso _)
  have := M.cocycle.isIso_indexSpectralSequenceCoefficientMap _ _ hm ha hf
  -- The cocycle of `φ_* M` is the image of that of `M`.
  have key : ∀ m', m' = M.cocycle.map (loopChainMap R φ hb) → ∀ hm',
      Nonempty (M.cocycle.indexSpectralSequence
          (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R) hm ≅
        m'.indexSpectralSequence hM hm') := by
    rintro _ rfl _
    exact ⟨asIso (M.cocycle.indexSpectralSequenceCoefficientMap _ _ hm f) ≪≫
      M.cocycle.indexSpectralSequenceRestrictScalarsIso (loopChainMap R φ hb) hM hm⟩
  exact key _ (M.map_cocycle φ hb hφ) _

end BaseChange

section PathConnected

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [PathConnectedSpace B] {b : B}
  {H : Type*} {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}

/-- **The index spectral sequence of every Brown model over a path-connected base is the Serre
spectral sequence from `E²` on.** Let `p : E → B` be a Serre fibration over a path-connected space
`B`, for instance a closed connected manifold, and `M` a Brown model at `b`. There is a morphism
from the index spectral sequence of the twisted complex of `M` with coefficients in the chains on
the fibre `F'_b` of the Moore-path replacement of `p` to the Serre spectral sequence of `p`, which
is an isomorphism on every page `r ≥ 3`, that is from `E²` on. -/
theorem exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence (M : BrownModel B b H R P ind)
    {p : C(E, B)} (hp : TopCat.serreFibrations (TopCat.ofHom p)) :
    ∃ φ : M.cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ h ↦ M.cocycle_m_eq_zero_of_le h) ⟶
      (TopCat.ofHom p).arbitraryBaseSerreSpectralSequence R,
      ∀ (r : ℤ) (hr : 3 ≤ r), IsIso (φ.hom r) := by
  -- Pull `p` back to the pointed CW approximation `γ : W → B`.
  set X := TopCat.of B
  let γ := cwApproximationMap X b
  let := (cwApproximationCWComplex X b).toCWComplex
  have hγ := isWeakHomotopyEquivalence_cwApproximationMap X b
  have hb : γ (cwApproximationBasepoint X b) = b := cwApproximationMap_cwApproximationBasepoint X b
  let τ (n : ℕ) (j) := (nonempty_moorePathBetween_iff.2 (PathConnectedSpace.joined
    (cwApproximationBasepoint X b)
    (Topology.RelCWComplex.map (C := (Set.univ : Set (cwApproximation X b))) n j 0))).some
  let MW := brownModel H R τ (Set.subset_univ (pathComponent (cwApproximationBasepoint X b)))
  let N := MW.map γ.hom hb (hγ.mooreLoopSpaceMap hb)
  have hN (x y) (h : _ ≤ _) := N.cocycle_m_eq_zero_of_le (x := x) (y := y) h
  -- `M` is homologous to the push-forward of Brown's model of `W`.
  have h𝒜 (n : ℤ) (hn : 0 < n) := cubicalChainGrading_eq_bot (MooreLoopSpace B b) R hn
  obtain ⟨η, -⟩ := M.exists_rowFiniteHomologous_homotopy N
  -- Change of base along `γ`.
  have hsq := TopCat.comp_pullbackSnd_eq_comp_pullbackFst γ (TopCat.ofHom p)
  obtain ⟨ψ⟩ := MW.nonempty_indexSpectralSequence_iso_map (a := -1) (fun x ↦ by lia) γ.hom hb
    (hγ.mooreLoopSpaceMap hb) _ hsq
    (isQuasiIso_fibrationLocalSystemSquareMap_of_isWeakHomotopyEquivalence
      (TopCat.isWeakHomotopyEquivalence_pullbackSnd hp hγ) hγ hsq hb)
  -- The Serre spectral sequence does not depend on the CW approximation.
  obtain ⟨κ, -, hκ⟩ := TopCat.exists_serreSpectralObject_pullback_hom_isIso_spectralSequenceMap_hom
    R hp hγ (isWeakHomotopyEquivalence_sigmaCWApproximationMap X)
  let e := brownModelFibrationSerreSpectralSequenceIso (H := H) (R := R) τ (Set.subset_univ _)
    (TopCat.mem_serreFibrations_pullbackFst hp γ)
  refine ⟨η.ν.indexSpectralSequenceMap _ _ _ (fun _ _ ↦ η.ν.ν_eq_zero_of_lt_of_nonpos h𝒜) ≫
    ψ.inv ≫ e.hom ≫ Abelian.SpectralObject.spectralSequenceMap
      Abelian.SpectralObject.coreE₂Cohomological κ, fun r hr ↦ ?_⟩
  have := η.isIso_indexSpectralSequenceMap_hom
    (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
    (fun _ _ h ↦ M.cocycle_m_eq_zero_of_le h) hN h𝒜 r hr
  have := hκ r hr
  simp only [SpectralSequence.comp_hom]
  infer_instance

end PathConnected

end BrownModel

end TauCeti
