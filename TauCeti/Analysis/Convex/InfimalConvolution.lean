/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.Convex.EpigraphOperations

import TauCeti.Data.EReal.Operations
import TauCeti.Data.EReal.Quantale

/-!
# Infimal convolution of extended-real functions

The *infimal convolution* of `f g : E → EReal` is `infConv f g x = ⨅ y, f y + g (x - y)`. Its
real epigraph is, up to boundary points, the Minkowski sum of the epigraphs of `f` and `g`, and
conjugation turns it into addition: `(f □ g)⋆ = f⋆ + g⋆` for every pairing, when `f` and `g`
never take the value `⊥`. This is the operation
that the Legendre transform of Newton polygons turns into addition, so that the slopes of a
product of power series are those of its factors put together.

The infimum need not be attained, even for a finite continuous `g`: for `f = exp` and `g = 0` on
`ℝ`, `infConv f g 0 = 0` is the value at no `y`. Since `⊥ + ⊤ = ⊥` in `EReal`, a single value `⊥`
of `f` makes `infConv f g` identically `⊥`.

## Main definitions

* `TauCeti.infConv f g`: the infimal convolution `x ↦ ⨅ y, f y + g (x - y)`.

## Main results

* `TauCeti.infConv_add_le`, `TauCeti.le_infConv_iff`: the characterizing bounds.
* `TauCeti.infConv_comm`: infimal convolution is commutative.
* `TauCeti.convex_epigraph_infConv`: the infimal convolution of two convex functions, one of
  which never takes the value `⊥`, is convex.
* `TauCeti.fenchelConjugate_infConv`: for functions that never take the value `⊥`, the conjugate
  of the infimal convolution is the sum of the conjugates.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Definition 12.1 and
  Proposition 13.24(i).
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorems 5.4
  and 16.4.
-/

public section

namespace TauCeti

open Set

variable {E F : Type*} [AddCommGroup E] {f f' g g' : E → EReal} {x : E} {t : EReal}

/-- The infimal convolution `(f □ g) x = ⨅ y, f y + g (x - y)` of two extended-real functions. -/
noncomputable def infConv (f g : E → EReal) (x : E) : EReal :=
  ⨅ y, f y + g (x - y)

theorem infConv_def (f g : E → EReal) (x : E) : infConv f g x = ⨅ y, f y + g (x - y) := (rfl)

/-- The infimal convolution at `x` lies below `f y + g (x - y)` for every `y`. -/
theorem infConv_le_add_sub (f g : E → EReal) (x y : E) : infConv f g x ≤ f y + g (x - y) :=
  iInf_le _ y

/-- The infimal convolution at `y + z` lies below `f y + g z`. -/
theorem infConv_add_le (f g : E → EReal) (y z : E) : infConv f g (y + z) ≤ f y + g z := by
  simpa using infConv_le_add_sub f g (y + z) y

/-- A lower bound of the infimal convolution at `x` is a lower bound of every `f y + g (x - y)`. -/
theorem le_infConv_iff : t ≤ infConv f g x ↔ ∀ y, t ≤ f y + g (x - y) :=
  le_iInf_iff

/-- The infimal convolution at `x` is below `t` exactly when some `f y + g (x - y)` is. -/
theorem infConv_lt_iff : infConv f g x < t ↔ ∃ y, f y + g (x - y) < t :=
  iInf_lt_iff

/-- Infimal convolution is commutative. -/
theorem infConv_comm (f g : E → EReal) : infConv f g = infConv g f := by
  funext x
  refine le_antisymm (le_infConv_iff.2 fun y => ?_) (le_infConv_iff.2 fun y => ?_) <;>
  · rw [add_comm]
    simpa using infConv_le_add_sub _ _ x (x - y)

/-- Infimal convolution is monotone in both arguments. -/
@[gcongr]
theorem infConv_mono (hf : f ≤ f') (hg : g ≤ g') : infConv f g ≤ infConv f' g' :=
  fun _ => iInf_mono fun y => add_le_add (hf y) (hg _)

/-- If `f` takes the value `⊥` somewhere, its infimal convolution with any `g` is identically
`⊥`. -/
theorem infConv_eq_bot_of_eq_bot {y : E} (hy : f y = ⊥) (g : E → EReal) (x : E) :
    infConv f g x = ⊥ :=
  le_bot_iff.1 <| (infConv_le_add_sub f g x y).trans_eq (by rw [hy, EReal.bot_add])

/-- **Convexity of the infimal convolution.** The infimal convolution of two functions with convex
real epigraphs, the second of which never takes the value `⊥`, has convex real epigraph. -/
theorem convex_epigraph_infConv [Module ℝ E] (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hgb : ∀ x, g x ≠ ⊥) :
    Convex ℝ {p : E × ℝ | infConv f g p.1 ≤ p.2} := by
  -- `(y, x) ↦ f y + g (x - y)` is jointly convex; minimize over `y`.
  have hg' := convex_epigraph_comp_linearMap hg (LinearMap.snd ℝ E E - LinearMap.fst ℝ E E)
  simp only [LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.fst_apply] at hg'
  exact convex_epigraph_iInf_prod (h := fun q : E × E => f q.1 + g (q.2 - q.1))
    (convex_epigraph_add (f := fun q : E × E => f q.1) (g := fun q => g (q.2 - q.1))
      (convex_epigraph_comp_linearMap hf (LinearMap.fst ℝ E E)) hg' fun _ => hgb _)

/-- **The conjugate of an infimal convolution** is the sum of the conjugates, for any pairing and
any two functions that never take the value `⊥`; no convexity is needed. -/
theorem fenchelConjugate_infConv [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥) :
    fenchelConjugate B (infConv f g) = fenchelConjugate B f + fenchelConjugate B g := by
  funext u
  simp only [Pi.add_apply, fenchelConjugate_apply, infConv_def, EReal.sub_iInf,
    AddQuantale.iSup_add_distrib, AddQuantale.add_iSup_distrib]
  -- Substitute `x = y + z` and split each term.
  conv_lhs => rw [iSup_comm]
  conv_rhs => rw [iSup_comm]
  refine iSup_congr fun y => ((Equiv.addLeft y).iSup_congr fun z => ?_).symm
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, map_add, LinearMap.add_apply, EReal.coe_add]
  exact EReal.add_sub_add_comm (.inl (hfb y)) (.inr (hgb z))

end TauCeti
