/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Defs
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reach
import TauCeti.CategoryTheory.Monoidal.FSymbols.Hexagon
import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Unit
import TauCeti.LinearAlgebra.Matrix.Kronecker.BlockDiagonal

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
`N_{ab}^e ≠ 0`. This is possible because the F-matrices are invertible.

## Main results

* `TauCeti.PreRSymbols.R_eq_of_hexagonForwardAt` and `TauCeti.PreRSymbols.R_eq_of_hexagonReverseAt`:
  a hexagon determines the R-matrices at the fusion channels of two labels.
* `TauCeti.RSymbols.R_unit_right_eq` and `TauCeti.RSymbols.R_unit_left_eq`: the R-matrices with a
  unit label are the same for all R-symbols.
* `TauCeti.RSymbols.R_eq_of_mem_reach`: agreement on generators implies agreement on reachable
  labels.
* `TauCeti.RSymbols.ext_of_generators`: R-symbols which agree on generators are equal.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, eq. (207) and Fig. 20, for the hexagon equations of R-matrices.
-/

public section

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [CommSemiring K]
  {N : FusionRules ι} {P : FSymbols K N}

namespace PreRSymbols

variable {X Y : PreRSymbols P} {a b c : ι}

/-- **The forward hexagon determines the R-matrices at the channels of `b ⊗ c`.** If `X` and `Y`
satisfy the forward hexagon at `a, b, c` and have the same matrices `R^{ab}` and `R^{ac}`, then they
have the same matrices `R^{af}` for every `f` with `N_{bc}^f ≠ 0`. -/
theorem R_eq_of_hexagonForwardAt (hX : X.HexagonForwardAt a b c) (hY : Y.HexagonForwardAt a b c)
    (hb : X.R a b = Y.R a b) (hc : X.R a c = Y.R a c) {f : ι} (hf : N.N b c f ≠ 0) :
    X.R a f = Y.R a f := by
  funext d
  have h : P.F a b c d * X.braidTensorRight a b c d * P.F b c a d =
      P.F a b c d * Y.braidTensorRight a b c d * P.F b c a d := by
    rw [(X.hexagonForwardAt_iff_mul a b c).mp hX, (Y.hexagonForwardAt_iff_mul a b c).mp hY]
    simp only [braidWhiskerRight_eq, braidWhiskerLeft_eq, hb, hc]
  have h' := congr(P.Finv a b c d * $h * P.Finv b c a d)
  simp only [Matrix.mul_assoc, P.F_mul_Finv, Matrix.mul_one] at h'
  simp only [← Matrix.mul_assoc, P.Finv_mul_F, Matrix.one_mul] at h'
  rw [braidTensorRight_eq, braidTensorRight_eq, Matrix.blockDiagonal'_one_kronecker_inj] at h'
  exact h' f (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hf))

/-- **The reverse hexagon determines the R-matrices at the channels of `a ⊗ b`.** If `X` and `Y`
satisfy the reverse hexagon at `a, b, c` and have the same matrices `R^{ac}` and `R^{bc}`, then they
have the same matrices `R^{ec}` for every `e` with `N_{ab}^e ≠ 0`. -/
theorem R_eq_of_hexagonReverseAt (hX : X.HexagonReverseAt a b c) (hY : Y.HexagonReverseAt a b c)
    (ha : X.R a c = Y.R a c) (hb : X.R b c = Y.R b c) {e : ι} (he : N.N a b e ≠ 0) :
    X.R e c = Y.R e c := by
  funext d
  have h : P.Finv a b c d * X.braidTensorLeft a b c d * P.Finv c a b d =
      P.Finv a b c d * Y.braidTensorLeft a b c d * P.Finv c a b d := by
    rw [(X.hexagonReverseAt_iff_mul a b c).mp hX, (Y.hexagonReverseAt_iff_mul a b c).mp hY]
    simp only [braidWhiskerRight_eq, braidWhiskerLeft_eq, ha, hb]
  have h' := congr(P.F a b c d * $h * P.F c a b d)
  simp only [Matrix.mul_assoc, P.Finv_mul_F, Matrix.mul_one] at h'
  simp only [← Matrix.mul_assoc, P.F_mul_Finv, Matrix.one_mul] at h'
  rw [braidTensorLeft_eq, braidTensorLeft_eq, Matrix.blockDiagonal'_one_kronecker_inj] at h'
  exact h' e (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero he))

end PreRSymbols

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

variable (X Y) in
/-- The matrices `R^{au}`, for the unit label `u`, are the same for all R-symbols. -/
theorem R_unit_right_eq (a : ι) : X.R a N.unit = Y.R a N.unit := by
  ext d i j
  obtain rfl := N.eq_of_unit_right i
  rw [Subsingleton.elim i (N.unitRight a), Subsingleton.elim j (N.unitLeft a), X.R_unit_right,
    Y.R_unit_right]

variable (X Y) in
/-- The matrices `R^{ua}`, for the unit label `u`, are the same for all R-symbols. -/
theorem R_unit_left_eq (a : ι) : X.R N.unit a = Y.R N.unit a := by
  ext d i j
  obtain rfl := N.eq_of_unit_left i
  rw [Subsingleton.elim i (N.unitLeft a), Subsingleton.elim j (N.unitRight a), X.R_unit_left,
    Y.R_unit_left]

/-- **R-symbols are determined on generators.** Let `G` and `H` be sets of labels from each of which
every label other than the unit is reachable. If `X` and `Y` have the same matrices `R^{vw}` for
`v ∈ G` and `w ∈ H`, then `X = Y`. -/
theorem ext_of_generators (hG : ∀ a, a ≠ N.unit → a ∈ N.reach G)
    (hH : ∀ b, b ≠ N.unit → b ∈ N.reach H) (h : ∀ v ∈ G, ∀ w ∈ H, X.R v w = Y.R v w) : X = Y := by
  ext1
  funext a b
  by_cases ha : a = N.unit
  · rw [ha, R_unit_left_eq X Y]
  by_cases hb : b = N.unit
  · rw [hb, R_unit_right_eq X Y]
  exact R_eq_of_mem_reach h (hG a ha) (hH b hb)

end RSymbols

end TauCeti
