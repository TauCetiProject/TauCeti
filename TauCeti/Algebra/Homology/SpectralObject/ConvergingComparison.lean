/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.ConvergingSpectralSequence
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Comparison

/-!
# The comparison theorem for spectral objects, through converging spectral sequences

A morphism `φ : X ⟶ Y` of spectral objects indexed by `EInt` with convergence bounds in degree
`n` induces a morphism of weakly converging spectral sequences in degrees `{n}`
(`CategoryTheory.Abelian.SpectralObject.weaklyConvergingSpectralSequenceMap`), whose abutment
component is the filtered morphism `(filteredAbutmentFunctor n).map φ`. Under convergence bounds
the abutment filtrations are finite
(`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isFinite_filteredAbutment`), so the
comparison theorem for finite filtrations
(`TauCeti.WeaklyConvergingSpectralSequence.Hom.isIso_h_of_isFinite`) applies: if the induced
morphism of spectral sequences is an isomorphism at every position of some page `r ≥ 2`, then
`φ` is an isomorphism of filtered abutments in degree `n`, on the abutment `H^n(⊥ ≤ ⊤)` and on
every step of its filtration. The convergence bounds of `X` and `Y` need not agree. Forgetting
the filtrations gives the comparison theorem on the abutment `H^n(⊥ ≤ ⊤)`.

## Main results

* `CategoryTheory.Abelian.SpectralObject.isIso_filteredAbutmentFunctor_map_of_isIso_page`: the
  comparison theorem for the filtered abutments.
* `CategoryTheory.Abelian.SpectralObject.isIso_hom_app_abutment_of_isIso_page`: the comparison
  theorem on the abutments.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 5.2.12 (Comparison Theorem).
-/

public section

open CategoryTheory ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] {X Y : SpectralObject C EInt}

/-- **The comparison theorem for spectral objects, on the filtered abutments.** Let `φ : X ⟶ Y` be
a morphism of spectral objects indexed by `EInt`, where `X` has convergence bounds `a, b` and `Y`
has convergence bounds `a', b'` in degree `n`. If the induced morphism of spectral sequences is an
isomorphism at every position of some page `r ≥ 2`, then `φ` induces an isomorphism of the
filtered abutments in degree `n`. -/
theorem isIso_filteredAbutmentFunctor_map_of_isIso_page (φ : X ⟶ Y) {n a b a' b' : ℤ}
    (hX : X.HasConvergenceBounds n a b) (hY : Y.HasConvergenceBounds n a' b') (r : ℤ)
    (hr : 2 ≤ r) (h : ∀ pq, IsIso (((spectralSequenceMap coreE₂Cohomological φ).hom r hr).f pq)) :
    IsIso ((filteredAbutmentFunctor n).map φ) :=
  (weaklyConvergingSpectralSequenceMap φ (I := {n})
    (fun _ hm ↦ (Set.mem_singleton_iff.1 hm).symm ▸ ⟨a, b, hX⟩)
    (fun _ hm ↦ (Set.mem_singleton_iff.1 hm).symm ▸ ⟨a', b', hY⟩)).isIso_h_of_isFinite r hr h
    (Set.mem_singleton n) hX.isFinite_filteredAbutment hY.isFinite_filteredAbutment

/-- **The comparison theorem.** Let `φ : X ⟶ Y` be a morphism of spectral objects indexed by
`EInt` such that `X` has convergence bounds `a, b` and `Y` has convergence bounds `a', b'` in
degree `n` (no inequality between the bounds is needed; endpoint vanishing gives such bounds by
`HasConvergenceBounds.of_isZero`). If the induced morphism of spectral sequences is an isomorphism
on every object of some page `r ≥ 2`, then `φ` is an isomorphism on the abutments `H^n(⊥ ≤ ⊤)`. -/
theorem isIso_hom_app_abutment_of_isIso_page (φ : X ⟶ Y) {a b a' b' n : ℤ}
    (hX : X.HasConvergenceBounds n a b) (hY : Y.HasConvergenceBounds n a' b')
    (r : ℤ) (hr : 2 ≤ r)
    (h : ∀ pq, IsIso (((spectralSequenceMap coreE₂Cohomological φ).hom r hr).f pq)) :
    IsIso ((φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  have := isIso_filteredAbutmentFunctor_map_of_isIso_page φ hX hY r hr h
  rw [← filteredAbutmentFunctor_map_hom, ← FilteredObject.forget_map]
  infer_instance

end CategoryTheory.Abelian.SpectralObject
