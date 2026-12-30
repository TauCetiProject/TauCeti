/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.Twisted.AbelianCocycle
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Cocycle
import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Unit

/-!
# R-symbols of an abelian 3-cocycle

Let `M` be a finite commutative monoid and `(ω, c)` an abelian `3`-cocycle on `M` with values in the
units of a commutative semiring `R` (`TauCeti.GradedObject.AbelianCocycle`, indexed by
`Additive M`). The F-symbols `F^{ghl}_{ghl} = ω(g, h, l)⁻¹` of the group fusion rules
(`TauCeti.FSymbols.ofTwistingCocycle`) have the R-symbols `R^{gh}_{gh} = c(g, h)⁻¹`
(`TauCeti.RSymbols.ofAbelianCocycle`), an instance of `TauCeti.RSymbols.ofMulOfCocycle`: the two
hexagon equations of R-symbols are the inverses of the two hexagon equations of the abelian cocycle.

For any F-symbols of the group fusion rules and an element `g` with a fusion channel `g ⊗ g → 1`,
that is `g * g = 1`, the hexagon equation at `g, g, g` says that `R^{gg}_1` is a square root of
`F^{ggg}_g` (`TauCeti.RSymbols.R_mul_self_eq_F`). So there are no R-symbols if `F^{ggg}_g` is not a
square.

## Main definitions

* `TauCeti.RSymbols.ofAbelianCocycle`: the R-symbols of an abelian `3`-cocycle.

## Main results

* `TauCeti.RSymbols.R_one_right` and `TauCeti.RSymbols.R_one_left`: for the group fusion rules,
  `R^{g1}_g = R^{1g}_g = 1` in all channels.
* `TauCeti.RSymbols.R_mul_self_eq_F`: `(R^{gg}_1)² = F^{ggg}_g` if `g * g = 1`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, eq. (207).
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4
-/

public section

namespace TauCeti.RSymbols

open GradedObject

universe u v

section AbelianCocycle

variable {M : Type u} [CommMonoid M] [Fintype M] [DecidableEq M] {R : Type v} [CommSemiring R]

/-- The **R-symbols of an abelian 3-cocycle** `(ω, c)` on a finite commutative monoid, for the
F-symbols of `ω`: the only entry of `R^{gh}_{gh}` is `c(g, h)⁻¹`. -/
def ofAbelianCocycle (σ : AbelianCocycle (Additive M) R) :
    RSymbols (FSymbols.ofTwistingCocycle σ.toTwistingCocycle) :=
  ofMulOfCocycle mul_comm (fun g h l ↦ (σ.ω (.ofMul g) (.ofMul h) (.ofMul l))⁻¹)
    (fun g h ↦ (σ.c (.ofMul g) (.ofMul h))⁻¹)
    (fun _ _ _ _ ↦ FSymbols.ofTwistingCocycle_F σ.toTwistingCocycle)
    (fun g h l ↦ by
      simpa only [mul_inv, ofMul_mul] using
        congrArg (·⁻¹) (σ.hexagon_forward (.ofMul g) (.ofMul h) (.ofMul l)))
    fun g h l ↦ by
      simpa only [mul_inv, inv_inv, ofMul_mul] using
        congrArg (·⁻¹) (σ.hexagon_reverse (.ofMul g) (.ofMul h) (.ofMul l))

variable (σ : AbelianCocycle (Additive M) R)

/-- The entry of the R-matrix `R^{gh}_l` of an abelian `3`-cocycle is `c(g, h)⁻¹`. -/
@[simp]
theorem ofAbelianCocycle_R {g h l : M} (i : Fin ((FusionRules.ofMul M).N g h l))
    (j : Fin ((FusionRules.ofMul M).N h g l)) :
    (ofAbelianCocycle σ).R g h l i j = ((σ.c (.ofMul g) (.ofMul h))⁻¹ : Rˣ) :=
  ofMulOfCocycle_R _ _ _ _ _ _ i j

/-- The entry of the inverse R-matrix of an abelian `3`-cocycle is `c(g, h)`. -/
@[simp]
theorem ofAbelianCocycle_Rinv {g h l : M} (j : Fin ((FusionRules.ofMul M).N h g l))
    (i : Fin ((FusionRules.ofMul M).N g h l)) :
    (ofAbelianCocycle σ).Rinv g h l j i = σ.c (.ofMul g) (.ofMul h) :=
  (ofMulOfCocycle_Rinv _ _ _ _ _ _ j i).trans (by rw [inv_inv])

end AbelianCocycle

variable {M : Type u} [MulOneClass M] [Fintype M] [DecidableEq M] {R : Type v} [CommSemiring R]
  {P : FSymbols R (FusionRules.ofMul M)}

/-- R-symbols of the group fusion rules are normalized at the label `1`: `R^{g1}_g = 1`. This is
`TauCeti.RSymbols.R_unit_right` with the unit label written as `1`, for any two channels. -/
@[simp]
theorem R_one_right (Q : RSymbols P) {g : M} (i : Fin ((FusionRules.ofMul M).N g 1 g))
    (j : Fin ((FusionRules.ofMul M).N 1 g g)) : Q.R g 1 g i j = 1 := by
  have h {u : M} (hu : u = (FusionRules.ofMul M).unit) (i j) : Q.R g u g i j = 1 := by
    subst hu
    rw [Subsingleton.elim i ((FusionRules.ofMul M).unitRight g),
      Subsingleton.elim j ((FusionRules.ofMul M).unitLeft g), Q.R_unit_right]
  exact h FusionRules.ofMul_unit.symm i j

/-- R-symbols of the group fusion rules are normalized at the label `1`: `R^{1g}_g = 1`. This is
`TauCeti.RSymbols.R_unit_left` with the unit label written as `1`, for any two channels. -/
@[simp]
theorem R_one_left (Q : RSymbols P) {g : M} (i : Fin ((FusionRules.ofMul M).N 1 g g))
    (j : Fin ((FusionRules.ofMul M).N g 1 g)) : Q.R 1 g g i j = 1 := by
  have h {u : M} (hu : u = (FusionRules.ofMul M).unit) (i j) : Q.R u g g i j = 1 := by
    subst hu
    rw [Subsingleton.elim i ((FusionRules.ofMul M).unitLeft g),
      Subsingleton.elim j ((FusionRules.ofMul M).unitRight g), Q.R_unit_left]
  exact h FusionRules.ofMul_unit.symm i j

/-- **The R-symbol of an involution is a square root of its F-symbol**: for any R-symbols of the
group fusion rules and a channel `g ⊗ g → 1`, which exists exactly when `g * g = 1`, the hexagon
equation at `g, g, g` is `(R^{gg}_1)² = F^{ggg}_g`. -/
theorem R_mul_self_eq_F (Q : RSymbols P) {g : M}
    (i j : Fin ((FusionRules.ofMul M).N g g 1)) (x : (FusionRules.ofMul M).Left g g g g)
    (y : (FusionRules.ofMul M).Right g g g g) :
    Q.R g g 1 i j * Q.R g g 1 i j = P.F g g g g x y := by
  have hg : g * g = 1 := FusionRules.mul_eq_of_ofMul i
  obtain ⟨z, hz⟩ : ∃ z, ∀ x y, P.F g g g g x y = z :=
    ⟨P.F g g g g x y, fun x' y' ↦ by rw [Subsingleton.elim x' x, Subsingleton.elim y' y]⟩
  obtain ⟨r, hr⟩ : ∃ r, ∀ i j, Q.R g g 1 i j = r :=
    ⟨Q.R g g 1 i j, fun i' j' ↦ by rw [Subsingleton.elim i' i, Subsingleton.elim j' j]⟩
  let l : Fin ((FusionRules.ofMul M).N g 1 g) := ⟨0, by simp⟩
  let m : Fin ((FusionRules.ofMul M).N 1 g g) := ⟨0, by simp⟩
  -- The hexagon equation at `g, g, g` reads `z * z = r * z * r`.
  have hex : z * z = r * z * r := by
    have h := (PreRSymbols.hexagonForwardAt_iff ..).mp (Q.hexagon_forward g g g) g 1 1 i m i l
    rw [Fintype.sum_eq_single 1 fun f hf ↦
      have := FusionRules.isEmpty_fin_ofMul_N (hg.trans_ne hf.symm); Fintype.sum_empty _] at h
    simpa only [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ l,
      Fintype.sum_subsingleton _ m, hz, hr, R_one_right, mul_one] using h
  have hinv : z * P.Finv g g g g y x = 1 := by
    rw [← hz x y, P.F_mul_Finv_apply_of_subsingleton]
  rw [hr, hz]
  calc r * r = r * z * r * P.Finv g g g g y x := by
        rw [mul_right_comm r z r, mul_assoc, hinv, mul_one]
    _ = z := by rw [← hex, mul_assoc, hinv, mul_one]

end TauCeti.RSymbols
