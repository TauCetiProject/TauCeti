/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reach
import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Unit

/-!
# R-symbols are determined on generators

Let `X` and `Y` be R-symbols for the same F-symbols, and let `G` and `H` be sets of labels. If
`R^{vw}_c` is the same for `X` and `Y` for all `v ∈ G`, `w ∈ H` and all `c`, then `R^{ab}_c` is the
same for all `a` reachable from `G` and all `b` reachable from `H`
(`TauCeti.RSymbols.R_eq_of_mem_reach`). R-matrices with a unit label are normalized. So if every
label other than the unit is reachable from `G` and from `H`, then `X = Y`
(`TauCeti.RSymbols.ext_of_generators`).

The proof solves the forward hexagon at `a, b, c` for the R-matrices `R^{af}_d` with
`N_{bc}^f ≠ 0`, and the reverse hexagon at `a, b, c` for the R-matrices `R^{ec}_d` with
`N_{ab}^e ≠ 0` (`TauCeti.PreRSymbols.R_eq_of_hexagonForwardAt` and
`TauCeti.PreRSymbols.R_eq_of_hexagonReverseAt`).

## Main results

* `TauCeti.RSymbols.R_eq_of_mem_reach`: agreement on generators implies agreement on reachable
  labels.
* `TauCeti.RSymbols.ext_of_generators`: R-symbols which agree on generators are equal.
* `TauCeti.RSymbols.R_eq_of_generators`: the same for the R-matrices over two F-symbols that are
  known to be equal.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, eq. (207) and Fig. 20, for the hexagon equations of R-matrices.
-/

public section

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [CommSemiring K]
  {N : FusionRules ι} {P : FSymbols K N}

namespace RSymbols

variable {X Y : RSymbols P} {G H : Set ι}

/-- If `X` and `Y` have the same matrices `R^{aw}` for `w ∈ H`, then they have the same matrices
`R^{ab}` for `b` reachable from `H`. -/
theorem R_eq_of_mem_reach_right {a : ι} (h : ∀ w ∈ H, X.R a w = Y.R a w) {b : ι}
    (hb : b ∈ N.reach H) : X.R a b = Y.R a b := by
  induction hb using FusionRules.reach_induction with
  | of_mem w hw => exact h w hw
  | step d w f _ ih hw hf =>
    exact PreRSymbols.R_eq_of_hexagonForwardAt (X.hexagon_forward ..) (Y.hexagon_forward ..) ih
      (h w hw) hf

/-- If `X` and `Y` have the same matrices `R^{vb}` for `v ∈ G`, then they have the same matrices
`R^{ab}` for `a` reachable from `G`. -/
theorem R_eq_of_mem_reach_left {b : ι} (h : ∀ v ∈ G, X.R v b = Y.R v b) {a : ι}
    (ha : a ∈ N.reach G) : X.R a b = Y.R a b := by
  induction ha using FusionRules.reach_induction with
  | of_mem v hv => exact h v hv
  | step d v e _ ih hv he =>
    exact PreRSymbols.R_eq_of_hexagonReverseAt (X.hexagon_reverse ..) (Y.hexagon_reverse ..) ih
      (h v hv) he

/-- **Agreement on generators implies agreement on reachable labels.** If `X` and `Y` have the same
matrices `R^{vw}` for `v ∈ G` and `w ∈ H`, then they have the same matrices `R^{ab}` for `a`
reachable from `G` and `b` reachable from `H`. -/
theorem R_eq_of_mem_reach (h : ∀ v ∈ G, ∀ w ∈ H, X.R v w = Y.R v w) {a b : ι}
    (ha : a ∈ N.reach G) (hb : b ∈ N.reach H) : X.R a b = Y.R a b :=
  R_eq_of_mem_reach_left (fun v hv ↦ R_eq_of_mem_reach_right (h v hv) hb) ha

/-- **R-symbols are determined on generators.** Let `G` and `H` be sets of labels from each of which
every label other than the unit is reachable. If `X` and `Y` have the same matrices `R^{vw}` for
`v ∈ G` and `w ∈ H`, then `X = Y`. -/
theorem ext_of_generators (hG : ∀ a, a ≠ N.unit → a ∈ N.reach G)
    (hH : ∀ b, b ≠ N.unit → b ∈ N.reach H) (h : ∀ v ∈ G, ∀ w ∈ H, X.R v w = Y.R v w) : X = Y := by
  ext1
  funext a b
  by_cases ha : a = N.unit
  · rw [ha, X.R_unit_left_eq Y]
  by_cases hb : b = N.unit
  · rw [hb, X.R_unit_right_eq Y]
  exact R_eq_of_mem_reach h (hG a ha) (hH b hb)

/-- R-symbols of equal F-symbols that agree on generators have the same R-matrices. This is
`TauCeti.RSymbols.ext_of_generators` without transport along the equality. -/
theorem R_eq_of_generators {P' : FSymbols K N} {X : RSymbols P} {Y : RSymbols P'} (hP : P = P')
    (hG : ∀ a, a ≠ N.unit → a ∈ N.reach G) (hH : ∀ b, b ≠ N.unit → b ∈ N.reach H)
    (h : ∀ v ∈ G, ∀ w ∈ H, X.R v w = Y.R v w) : X.R = Y.R := by
  subst hP
  exact congrArg (fun Z : RSymbols P ↦ Z.R) (ext_of_generators hG hH h)

end RSymbols

end TauCeti
