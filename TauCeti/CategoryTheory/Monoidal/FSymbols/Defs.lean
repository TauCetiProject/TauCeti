/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Pre

/-!
# F-symbols and R-symbols

A linear monoidal category whose objects are finite direct sums of simple objects `S_a`, each with
endomorphisms the base ring, can be described by finite data. Fix a finite index set `ι` of simple
objects with a unit index `u`, the multiplicities `N_{ab}^c` of `S_c` in `S_a ⊗ S_b`, and bases
`φ^{ab→c}_i`, `i : Fin N_{ab}^c`, of the fusion spaces `Hom(S_a ⊗ S_b, S_c)`. Then:

* the **F-symbols** `F^{abc}_d` are the matrices expressing the basis
  `(φ^{ab→e}_i ▷ S_c) ≫ φ^{ec→d}_j` of `Hom((S_a ⊗ S_b) ⊗ S_c, S_d)` in the basis
  `(α_ S_a S_b S_c).hom ≫ (S_a ◁ φ^{bc→f}_k) ≫ φ^{af→d}_l`, coming from
  `Hom(S_a ⊗ (S_b ⊗ S_c), S_d)`;
  the pentagon axiom of the associator becomes the *pentagon equation* between their entries, and
  the triangle axiom becomes the *triangle equation*;
* given a braiding, the **R-symbols** `R^{ab}_c` are the matrices expressing the basis
  `φ^{ab→c}_i` in the basis `(β_ S_a S_b).hom ≫ φ^{ba→c}_j`, and the two hexagon axioms become the
  two *hexagon equations*.

This file imposes the pentagon and hexagon equations on this data over a commutative semiring
`R`: no category appears. Commutativity of `R` is not used by the definitions; it is the setting
in which this data describes linear monoidal categories, since the endomorphisms of the tensor
unit of a monoidal category commute.

## Main definitions

* `TauCeti.FusionRules ι`: a unit index `unit : ι` and multiplicities `N : ι → ι → ι → ℕ`
  satisfying the unit laws `N_{ua}^b = N_{au}^b = [a = b]`
  (imported from `TauCeti.CategoryTheory.Monoidal.FSymbols.Pre`).
* `TauCeti.FusionRules.Left` and `TauCeti.FusionRules.Right`: the row and column index types
  `Σ e, Fin N_{ab}^e × Fin N_{ec}^d` and `Σ f, Fin N_{bc}^f × Fin N_{af}^d` of `F^{abc}_d`
  (imported from `TauCeti.CategoryTheory.Monoidal.FSymbols.Pre`).
* `TauCeti.PreFSymbols R N`: invertible F-matrices satisfying the triangle, before imposing
  the pentagon (imported from `TauCeti.CategoryTheory.Monoidal.FSymbols.Pre`).
* `TauCeti.FSymbols R N`: matrices `F^{abc}_d` with two-sided inverses `(F^{abc}_d)⁻¹`,
  satisfying the pentagon and triangle equations.
* `TauCeti.PreRSymbols P`: for F-symbols `P`, matrices `R^{ab}_c` with two-sided inverses, before
  imposing the hexagons, with the predicates `TauCeti.PreRSymbols.HexagonForwardAt` and
  `TauCeti.PreRSymbols.HexagonReverseAt` stating the two hexagons at three fixed outer indices.
* `TauCeti.RSymbols P`: pre-R-symbols satisfying the two hexagon equations.

## Main results

* `TauCeti.FSymbols.ext`, `TauCeti.PreRSymbols.ext` and `TauCeti.RSymbols.ext`: since a matrix has
  at most one two-sided inverse, F-symbols are determined by `F`, and R-symbols by `R`.
* `TauCeti.RSymbols.sigma_ext`: pairs of F-symbols and R-symbols are equal when their F-symbols and
  their R-matrices are.
* `TauCeti.RSymbols.cast_eq_of_R_eq`: over equal F-symbols, equal R-matrices give equal
  R-symbols after transporting along the F-symbol equality.
* `TauCeti.PreRSymbols.cast_eq_of_R_eq`: the same for pre-R-symbols.

## Conventions

The matrix `F^{abc}_d` has rows indexed by `Left a b c d` and columns by `Right a b c d`, and is
defined by
`(φ^{ab→e}_i ▷ S_c) ≫ φ^{ec→d}_j =`
`∑_{(f,k,l)} F^{abc}_d[(e,i,j),(f,k,l)] • ((α_ S_a S_b S_c).hom ≫ (S_a ◁ φ^{bc→f}_k) ≫ φ^{af→d}_l)`.
The matrix `R^{ab}_c` points in the same direction:
`φ^{ab→c}_i = ∑_j R^{ab}_c[i,j] • (β.hom ≫ φ^{ba→c}_j)`.
Only the triangle equation is imposed among the unit conditions; it normalizes the fusion bases
through the left and right unitors.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E: §E.1, eq. (177) and Fig. 17a (F-symbols and the pentagon), and §E.3, eq. (207) and
  Fig. 20 (R-symbols and the hexagons).
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), §4.9.
-/

public section

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **F-symbols** over a commutative semiring `R` for fusion rules `N`: matrices `F^{abc}_d`, with
rows `N.Left a b c d` and columns `N.Right a b c d`, and two-sided inverses `(F^{abc}_d)⁻¹`,
satisfying the pentagon and triangle equations.

The pentagon equation compares the two composites `α_{AB,C,D} ≫ α_{A,B,CD}` (left side) and
`(α_{A,B,C} ▷ D) ≫ α_{A,BC,D} ≫ (A ◁ α_{B,C,D})` (right side) on the left basis of
`Hom(((A ⊗ B) ⊗ C) ⊗ D, E)`, through the intermediate objects `p, q` (from `A ⊗ B`, then
`p ⊗ C`) and `r, s` (from `C ⊗ D`, then `B ⊗ r`). The inverse is part of the data because rows
and columns are indexed by different types; it is determined by `F` (`TauCeti.PreFSymbols.ext`). -/
structure FSymbols (R : Type v) [CommSemiring R] (N : FusionRules ι)
    extends PreFSymbols R N where
  /-- The pentagon equation (Kitaev, Fig. 17a) at every five outer indices. -/
  pentagon : ∀ A B C D E, toPreFSymbols.PentagonAt A B C D E

namespace FSymbols

variable {R : Type v} [CommSemiring R] {N : FusionRules ι}

/-- Forgetting pentagon coherence is injective. -/
theorem toPreFSymbols_injective :
    Function.Injective (toPreFSymbols : FSymbols R N → PreFSymbols R N) := by
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
  cases h
  rfl

/-- F-symbols are determined by their F-matrices. -/
@[ext]
theorem ext {P Q : FSymbols R N} (h : P.F = Q.F) : P = Q :=
  toPreFSymbols_injective (PreFSymbols.ext h)

end FSymbols

/-- **Pre-R-symbols** for F-symbols `P`: matrices `R^{ab}_c`, with rows `Fin N_{ab}^c` and columns
`Fin N_{ba}^c`, and two-sided inverses, before imposing the hexagon equations. The inverse is part
of the data because rows and columns are indexed by different types; it is determined by `R`
(`TauCeti.PreRSymbols.ext`). -/
structure PreRSymbols {K : Type v} [CommSemiring K] {N : FusionRules ι} (P : FSymbols K N) where
  /-- The R-matrix `R^{ab}_c`, in the same direction as the F-matrices. -/
  R : ∀ a b c : ι, Matrix (Fin (N.N a b c)) (Fin (N.N b a c)) K
  /-- The inverse of `R^{ab}_c`. -/
  Rinv : ∀ a b c : ι, Matrix (Fin (N.N b a c)) (Fin (N.N a b c)) K
  /-- `Rinv a b c` is a right inverse of `R a b c`. -/
  R_mul_Rinv : ∀ a b c, R a b c * Rinv a b c = 1
  /-- `Rinv a b c` is a left inverse of `R a b c`. -/
  Rinv_mul_R : ∀ a b c, Rinv a b c * R a b c = 1

namespace PreRSymbols

variable {K : Type v} [CommSemiring K] {N : FusionRules ι} {P : FSymbols K N}

/-- The forward hexagon equation (Kitaev, eq. (207)) at three fixed outer indices, for all totals
`d`, all `(e,i,j) : Left a b c d`, and all `n : Fin N_{ca}^g` and `o : Fin N_{bg}^d`. It is the
hexagon that braids `a` past `b ⊗ c`. -/
def HexagonForwardAt (X : PreRSymbols P) (a b c : ι) : Prop :=
  ∀ (d e g : ι) (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (n : Fin (N.N c a g)) (o : Fin (N.N b g d)),
    ∑ f : ι, ∑ k : Fin (N.N b c f), ∑ l : Fin (N.N a f d), ∑ m : Fin (N.N f a d),
        P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ * X.R a f d l m * P.F b c a d ⟨f, k, m⟩ ⟨g, n, o⟩ =
      ∑ p : Fin (N.N b a e), ∑ q : Fin (N.N a c g),
        X.R a b e i p * P.F b a c d ⟨e, p, j⟩ ⟨g, q, o⟩ * X.R a c g q n

/-- The reverse hexagon equation (Kitaev, Fig. 20) at three fixed outer indices, for all totals
`d`, all `(f,k,l) : Right a b c d`, and all `n : Fin N_{ca}^g` and `o : Fin N_{gb}^d`. It is the
hexagon that braids `a ⊗ b` past `c`. -/
def HexagonReverseAt (X : PreRSymbols P) (a b c : ι) : Prop :=
  ∀ (d f g : ι) (k : Fin (N.N b c f)) (l : Fin (N.N a f d))
    (n : Fin (N.N c a g)) (o : Fin (N.N g b d)),
    ∑ e : ι, ∑ i : Fin (N.N a b e), ∑ j : Fin (N.N e c d), ∑ m : Fin (N.N c e d),
        P.Finv a b c d ⟨f, k, l⟩ ⟨e, i, j⟩ * X.R e c d j m * P.Finv c a b d ⟨e, i, m⟩ ⟨g, n, o⟩ =
      ∑ p : Fin (N.N c b f), ∑ q : Fin (N.N a c g),
        X.R b c f k p * P.Finv a c b d ⟨f, p, l⟩ ⟨g, q, o⟩ * X.R a c g q n

/-- The entrywise equation characterizing the forward hexagon at fixed outer indices. -/
theorem hexagonForwardAt_iff (X : PreRSymbols P) (a b c : ι) :
    X.HexagonForwardAt a b c ↔
      ∀ (d e g : ι) (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
        (n : Fin (N.N c a g)) (o : Fin (N.N b g d)),
        ∑ f : ι, ∑ k : Fin (N.N b c f), ∑ l : Fin (N.N a f d), ∑ m : Fin (N.N f a d),
            P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ * X.R a f d l m * P.F b c a d ⟨f, k, m⟩ ⟨g, n, o⟩ =
          ∑ p : Fin (N.N b a e), ∑ q : Fin (N.N a c g),
            X.R a b e i p * P.F b a c d ⟨e, p, j⟩ ⟨g, q, o⟩ * X.R a c g q n := Iff.rfl

/-- The entrywise equation characterizing the reverse hexagon at fixed outer indices. -/
theorem hexagonReverseAt_iff (X : PreRSymbols P) (a b c : ι) :
    X.HexagonReverseAt a b c ↔
      ∀ (d f g : ι) (k : Fin (N.N b c f)) (l : Fin (N.N a f d))
        (n : Fin (N.N c a g)) (o : Fin (N.N g b d)),
        ∑ e : ι, ∑ i : Fin (N.N a b e), ∑ j : Fin (N.N e c d), ∑ m : Fin (N.N c e d),
            P.Finv a b c d ⟨f, k, l⟩ ⟨e, i, j⟩ * X.R e c d j m *
              P.Finv c a b d ⟨e, i, m⟩ ⟨g, n, o⟩ =
          ∑ p : Fin (N.N c b f), ∑ q : Fin (N.N a c g),
            X.R b c f k p * P.Finv a c b d ⟨f, p, l⟩ ⟨g, q, o⟩ * X.R a c g q n := Iff.rfl

/-- The inverse R-matrix is the only left inverse of the R-matrix. -/
theorem Rinv_eq_of_mul_eq_one (X : PreRSymbols P) {a b c : ι}
    {M : Matrix (Fin (N.N b a c)) (Fin (N.N a b c)) K} (h : M * X.R a b c = 1) :
    X.Rinv a b c = M := by
  rw [← Matrix.one_mul (X.Rinv a b c), ← h, Matrix.mul_assoc, X.R_mul_Rinv, Matrix.mul_one]

/-- Pre-R-symbols are determined by their R-matrices. -/
@[ext]
theorem ext {X Y : PreRSymbols P} (h : X.R = Y.R) : X = Y := by
  have hinv : Y.Rinv = X.Rinv := by
    funext a b c
    exact Y.Rinv_eq_of_mul_eq_one (by rw [← h, X.Rinv_mul_R])
  cases X
  cases Y
  cases h
  cases hinv
  rfl

/-- Over equal F-symbols, pre-R-symbols with equal R-matrices are equal after transport. -/
theorem cast_eq_of_R_eq (X : PreRSymbols P) {P' : FSymbols K N} {Y : PreRSymbols P'}
    (h : P = P') (hR : X.R = Y.R) : cast (congrArg PreRSymbols h) X = Y := by
  subst P'
  exact PreRSymbols.ext hR

end PreRSymbols

/-- **R-symbols** for F-symbols `P`: matrices `R^{ab}_c`, with rows `Fin N_{ab}^c` and columns
`Fin N_{ba}^c`, and two-sided inverses, satisfying the two hexagon equations relating them to the
F-matrices `F^{abc}_d` and their inverses. -/
structure RSymbols {K : Type v} [CommSemiring K] {N : FusionRules ι} (P : FSymbols K N)
    extends PreRSymbols P where
  /-- The forward hexagon equation (Kitaev, eq. (207)) at every three outer indices. -/
  hexagon_forward : ∀ a b c, toPreRSymbols.HexagonForwardAt a b c
  /-- The reverse hexagon equation (Kitaev, Fig. 20) at every three outer indices. -/
  hexagon_reverse : ∀ a b c, toPreRSymbols.HexagonReverseAt a b c

namespace RSymbols

variable {K : Type v} [CommSemiring K] {N : FusionRules ι} {P : FSymbols K N}

/-- Forgetting the hexagon equations is injective. -/
theorem toPreRSymbols_injective :
    Function.Injective (toPreRSymbols : RSymbols P → PreRSymbols P) := by
  rintro ⟨X, hX, hX'⟩ ⟨Y, hY, hY'⟩ h
  cases h
  rfl

/-- R-symbols are determined by their R-matrices. -/
@[ext]
theorem ext {Q Q' : RSymbols P} (h : Q.R = Q'.R) : Q = Q' :=
  toPreRSymbols_injective (PreRSymbols.ext h)

/-- Pairs of F-symbols and R-symbols for them are equal when their F-symbols and their R-matrices
are. -/
theorem sigma_ext {P' : FSymbols K N} {Q : RSymbols P} {Q' : RSymbols P'} (h : P = P')
    (hR : Q.R = Q'.R) : (⟨P, Q⟩ : Σ P : FSymbols K N, RSymbols P) = ⟨P', Q'⟩ := by
  subst h
  rw [show Q = Q' from RSymbols.ext hR]

/-- Over equal F-symbols, equality of the `R` matrices implies equality after transport. -/
theorem cast_eq_of_R_eq (Q : RSymbols P) {P' : FSymbols K N} {Q' : RSymbols P'}
    (h : P = P') (hR : Q.R = Q'.R) : cast (congrArg RSymbols h) Q = Q' := by
  subst P'
  exact RSymbols.ext hR

end RSymbols

end TauCeti
