/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Map
public import TauCeti.AlgebraicTopology.DGLocalSystem.BaseChange

/-!
# Change of base for the index spectral sequence with coefficients in the chains on the fibre

Let `φ : W → B` be a map with `φ w = b`, `m` a one-sided row-finite twisting cocycle over the loop
chains `C_*(Ω_w W)` whose generators have indices bounded below, and `p ∘ h = φ ∘ p'` a commutative
square from `p' : E' → W` to `p : E → B` whose induced morphism `C_*(F'_{p'}) → φ^* C_*(F'_p)` of
DG local systems (`TauCeti.fibrationLocalSystemSquareMap`) is a quasi-isomorphism, for instance
because `h` and `φ` are weak homotopy equivalences
(`TauCeti.isQuasiIso_fibrationLocalSystemSquareMap_of_isWeakHomotopyEquivalence`).

The index spectral sequence of `m` with coefficients in the chains on the fibre of the Moore-path
replacement of `p'` is then isomorphic, on every page, to that of the image cocycle `C_*(Ωφ) ∘ m`
with coefficients in the chains on the fibre of the Moore-path replacement of `p`. It is the
index spectral sequence of `m` with coefficients in the pullback `φ^* C_*(F'_p)`, through the
morphism induced by the quasi-isomorphism of coefficients
(`TauCeti.RowFiniteTwistingCocycle.isIso_indexSpectralSequenceCoefficientMap`) and the
identification of coefficients in a restriction of scalars
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceRestrictScalarsIso`).

## Main definitions

* `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceSquareIso`: change of base for the index
  spectral sequence of a cocycle over loop chains with coefficients in the chains on the fibre.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

open MooreReplacement

universe u

namespace RowFiniteTwistingCocycle

variable {W B E' E : Type u} [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace E] {w : W} {b : B} {R : Type u} [CommRing R] {P : Type*} {ind : P → ℤ}
  (m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra W w R)
    (cubicalChainGrading (MooreLoopSpace W w) R) (cubicalChainDifferential (MooreLoopSpace W w) R)
    P ind)
  (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0) {a : ℤ} (ha : ∀ x, a < ind x) (φ : C(W, B))
  (hb : φ w = b) {p' : C(E', W)} {p : C(E, B)} (h : C(E', E)) (hsq : p.comp h = φ.comp p')
  (hF : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h φ hsq hb))

/-- **Change of base for the index spectral sequence with coefficients in the chains on the
fibre.** Let `φ : W → B` be a map with `φ w = b`, `m` a one-sided row-finite twisting cocycle over
the loop chains `C_*(Ω_w W)`, such as the cocycle of a Brown model, whose generators have indices
bounded below, and `p ∘ h = φ ∘ p'` a commutative square from `p' : E' → W` to `p : E → B` inducing
a quasi-isomorphism `C_*(F'_{p'}) → φ^* C_*(F'_p)` of DG local systems. Then the index spectral
sequence of `m` with coefficients in the chains on the fibre of the Moore-path replacement of `p'`
is isomorphic, on every page, to that of the image cocycle `C_*(Ωφ) ∘ m` with coefficients in the
chains on the fibre of the Moore-path replacement of `p`. -/
def indexSpectralSequenceSquareIso :
    m.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R) hm ≅
      (m.map (loopChainMap R φ hb)).indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (m.map_m_eq_zero_of_le _ hm) :=
  haveI := m.isIso_indexSpectralSequenceCoefficientMap _ _ hm ha
    (isQuasiIso_fibrationLocalSystemSquareMapRestrict R h φ hsq hb hF)
  asIso (m.indexSpectralSequenceCoefficientMap _ _ hm
      (fibrationLocalSystemSquareMapRestrict R h φ hsq hb)) ≪≫
    m.indexSpectralSequenceRestrictScalarsIso (loopChainMap R φ hb) _ hm

/-- The change of base isomorphism is the morphism induced by the morphism
`C_*(F'_{p'}) → φ^* C_*(F'_p)` of coefficients, followed by the identification of the index spectral
sequence with coefficients in a restriction of scalars. -/
@[simp]
theorem indexSpectralSequenceSquareIso_hom :
    (m.indexSpectralSequenceSquareIso hm ha φ hb h hsq hF).hom =
      m.indexSpectralSequenceCoefficientMap _ _ hm
          (fibrationLocalSystemSquareMapRestrict R h φ hsq hb) ≫
        (m.indexSpectralSequenceRestrictScalarsIso (loopChainMap R φ hb)
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm).hom :=
  (rfl)

end RowFiniteTwistingCocycle

end TauCeti
