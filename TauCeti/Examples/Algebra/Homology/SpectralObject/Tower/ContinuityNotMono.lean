/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Tower.Continuity
public import TauCeti.Examples.Algebra.Homology.SpectralObject.Tower.NonExhaustive
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Stabilization

/-!
# Continuity at `⊤` with a colimit map that is onto but not injective

The continuity criterion for the infinite boundaries
(`SpectralObject.infiniteBoundaries_eq_terminalBoundaries_of_epi`) asks the canonical map
`colim_k H^{n-1}(q + 1 ≤ q + 1 + k) ⟶ H^{n-1}(q + 1 ≤ ⊤)` to be an epimorphism, not an
isomorphism. This file shows the weaker hypothesis is genuinely weaker.

Take `K = (ℤ →(id) ℤ)` in degrees `-1, 0` with the filtration `G_t = 0` for `t < 0` and
`G_t = K^0` for finite `t ≥ 0` (the spectral object
`TauCeti.Examples.NonExhaustive.spectralObject`), and the native position `(3, -2)`, so
`q = -2` and `n = 1`. Equivalently, `G_j = 0` in degree `n - 2` for all finite `j`, and
`G_j = ℤ` in degree `n - 1` exactly for `j ≥ q + 2`. Then:

* the diagram `k ↦ H^0(-1 ≤ -1 + k) = H^0(G_{k-1})` is constant from `k = 1` on, with value
  `H^0(K^0) = ℤ`, so its colimit is nonzero;
* the target `H^0(-1 ≤ ⊤) = H^0(K)` vanishes, `K` being contractible.

So the canonical map is an epimorphism but not a monomorphism, and the continuity criterion
applies at `(3, -2)`.

## Main declarations

* `TauCeti.Examples.ContinuityNotMono.isEventuallyConstantFrom_terminalTopDiagram`: the diagram
  is constant from `k = 1` on.
* `TauCeti.Examples.ContinuityNotMono.not_isZero_colimit`: its colimit is nonzero.
* `TauCeti.Examples.ContinuityNotMono.isZero_terminalTopCocone_pt`: `H^0(-1 ≤ ⊤) = 0`.
* `TauCeti.Examples.ContinuityNotMono.epi_colimitDesc`,
  `TauCeti.Examples.ContinuityNotMono.not_mono_colimitDesc`: the canonical map is onto and not
  injective.
* `TauCeti.Examples.ContinuityNotMono.infiniteBoundaries_eq_terminalBoundaries`: the continuity
  criterion gives `B_∞(3, -2) = Bᵗ(3, -2)`.
-/

public section

noncomputable section

namespace TauCeti.Examples.ContinuityNotMono

open CategoryTheory Limits ComposableArrows CategoryTheory.Abelian CochainComplex
  TauCeti.Examples.NonExhaustive

/-- The sequential diagram `k ↦ H^0(-1 ≤ -1 + k)` of the continuity criterion at `(3, -2)`. -/
abbrev diagram : ℕ ⥤ ModuleCat ℤ := spectralObject.terminalTopDiagram ((3 : ℤ), (-2 : ℤ))

/-- The cocone of the maps `H^0(-1 ≤ -1 + k) ⟶ H^0(-1 ≤ ⊤)`. -/
abbrev cocone : Cocone diagram := spectralObject.terminalTopCocone ((3 : ℤ), (-2 : ℤ))

/-- `H^m(a ≤ b) = 0` for `0 ≤ a ≤ b` finite: the filtration is constant there. -/
theorem isZero_H_of_nonneg (m : ℤ) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IsZero ((spectralObject.H m).obj (mk₁ (eIntHomOfLE hab))) :=
  isZero_spectralObject_H_of_eq filtration monotone_filtration (eIntHomOfLE hab)
    (by rw [filtrationEInt_coe, filtrationEInt_coe, filtration_of_nonneg ha,
      filtration_of_nonneg (ha.trans hab)]) m

/-- The maps `H^m(a ≤ b) ⟶ H^m(a ≤ c)` for `a ≤ b ≤ c` with `0 ≤ b` are isomorphisms. -/
theorem isIso_H_map (m : ℤ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (hb : 0 ≤ b)
    (φ : mk₁ (eIntHomOfLE hab) ⟶ mk₁ (eIntHomOfLE (hab.trans hbc))) :
    IsIso ((spectralObject.H m).map φ) := by
  have hφ : φ = twoδ₂Toδ₁ (eIntHomOfLE hab) (eIntHomOfLE hbc) (eIntHomOfLE (hab.trans hbc))
      (Subsingleton.elim _ _) :=
    hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  -- The third terms `H^{m-1}(b ≤ c)` and `H^m(b ≤ c)` of the triple `a ≤ b ≤ c` vanish.
  rw [hφ]
  exact spectralObject.isIso_H_map_twoδ₂Toδ₁ (m - 1) m (by lia) _ _ _ _
    (isZero_H_of_nonneg (m - 1) hb hbc) (isZero_H_of_nonneg m hb hbc)

/-- **The diagram is constant from `k = 1` on**: its transition maps are the maps
`H^0(-1 ≤ -1 + k) ⟶ H^0(-1 ≤ -1 + k')` with `-1 + k ≥ 0`. -/
theorem isEventuallyConstantFrom_terminalTopDiagram : diagram.IsEventuallyConstantFrom 1 := by
  intro k f
  have hk : (1 : ℤ) ≤ k := by exact_mod_cast leOfHom f
  -- Unfold the diagram to `H^0` of the arrows `-1 ≤ -1 + k`, normalising the indices, so that
  -- `isIso_H_map` applies with `a = -1`, `b = -1 + 1` and `c = -1 + k`.
  dsimp only [diagram, SpectralObject.terminalTopDiagram, EInt.truncatedTopArrows,
    Functor.comp_obj, Functor.comp_map, Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  exact isIso_H_map _ (by lia) (by lia) (by lia) _

/-- The term `H^0(-1 ≤ 0)` of the diagram at `k = 1` is nonzero: it is `H^0(K^0) = ℤ`. -/
theorem not_isZero_diagram_obj_one : ¬ IsZero (diagram.obj 1) := by
  rw [SpectralObject.terminalTopDiagram_obj, EInt.truncatedTopArrows_obj]
  -- Evaluate the pair projections and the integer arithmetic: the goal becomes `H^0(-1 ≤ 0)`.
  dsimp only [Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  exact not_isZero_H_neg_one_zero

/-- **The colimit of the diagram is nonzero**: the diagram is constant with value `ℤ` from
`k = 1` on, so its colimit is that value. -/
theorem not_isZero_colimit : ¬ IsZero (colimit diagram) := fun h ↦ by
  have : IsIso (colimit.ι diagram 1) :=
    isEventuallyConstantFrom_terminalTopDiagram.isIso_ι_of_isColimit (colimit.isColimit diagram)
  exact not_isZero_diagram_obj_one (h.of_iso (asIso (colimit.ι diagram 1)))

/-- **`H^0(-1 ≤ ⊤) = H^0(K) = 0`**, `K` being contractible. -/
theorem isZero_terminalTopCocone_pt : IsZero cocone.pt := by
  rw [SpectralObject.terminalTopCocone_pt]
  -- Evaluate the pair projections and the integer arithmetic: the goal becomes `H^0(-1 ≤ ⊤)`.
  dsimp only [EInt.topArrow, Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  exact isZero_H_neg_one_top 0

/-- **The canonical map from the colimit is an epimorphism**: its target vanishes. -/
instance epi_colimitDesc : Epi (colimit.desc diagram cocone) :=
  isZero_terminalTopCocone_pt.epi _

/-- **The canonical map from the colimit is not a monomorphism**: its target vanishes and its
source does not. -/
theorem not_mono_colimitDesc : ¬ Mono (colimit.desc diagram cocone) := fun _ ↦
  not_isZero_colimit (IsZero.of_mono (colimit.desc diagram cocone)
    isZero_terminalTopCocone_pt)

/-- **The continuity criterion applies at `(3, -2)`**: the infinite boundaries exist and equal
the terminal boundaries, although the canonical map is not an isomorphism. -/
theorem infiniteBoundaries_eq_terminalBoundaries :
    haveI := spectralObject.hasInfiniteBoundariesAt_of_epi ((3 : ℤ), (-2 : ℤ))
    E.infiniteBoundaries ((3 : ℤ), (-2 : ℤ)) =
      spectralObject.terminalBoundaries ((3 : ℤ), (-2 : ℤ)) :=
  haveI := spectralObject.hasInfiniteBoundariesAt_of_epi ((3 : ℤ), (-2 : ℤ))
  spectralObject.infiniteBoundaries_eq_terminalBoundaries_of_epi _

end TauCeti.Examples.ContinuityNotMono
