/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.Coalgebra.MonoidAlgebra

/-!
# Coefficients of group-like elements of monoid algebras

Over an arbitrary commutative semiring `R`, the coefficients `(x_h)` of a group-like element `x`
of the monoid algebra `R[H]` are orthogonal idempotents summing to `1`: comparing coefficients in
`Δ x = x ⊗ x` gives `x_g x_h = 0` for `g ≠ h` and `x_h² = x_h`, and the counit gives `∑ x_h = 1`.
Over a base with connected spectrum this forces `x` to be a basis element, which is
`MonoidAlgebra.isGroupLikeElem_iff_eq_single`; over a general base, `x` is a basis element only
locally on `Spec R`. At a prime `p` exactly one coefficient `x_h` lies outside `p`, and
multiplying by it turns `x` into `single h x_h`.

Applied to the images of the basis elements under a bialgebra morphism `F : R[G] → R[H]` with
`G` finitely generated, this shows that `F` is induced by a monoid homomorphism `G →* H` after
multiplying by a single element `r ∉ p`, that is, over the basic open set `D(r)` of `Spec R`.
This is the algebraic input for the classification of homomorphisms between diagonalizable group
schemes over a connected base.

## Main declarations

* `MonoidAlgebra.coeff_mul_coeff_of_isGroupLikeElem`: the coefficients of a group-like element
  are orthogonal idempotents.
* `MonoidAlgebra.coeff_smul_eq_single_of_isGroupLikeElem`: `x_h • x = single h x_h`.
* `MonoidAlgebra.exists_coeff_notMem_of_isGroupLikeElem` and
  `MonoidAlgebra.eq_of_coeff_notMem_of_isGroupLikeElem`: some coefficient lies outside every
  proper ideal, and at most one lies outside a prime ideal.
* `TauCeti.MonoidAlgebra.exists_smul_bialgHom_single_eq`: a bialgebra morphism `R[G] → R[H]`,
  with `G` finitely generated, is induced by a monoid homomorphism after multiplying by some
  `r ∉ p`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. VIII, 1.5 and its
  proof: homomorphisms between diagonalizable groups are locally constant functions to
  `Hom(N, M)`.
-/

public section

universe u v w

namespace MonoidAlgebra

variable {R : Type u} [CommSemiring R] {H : Type v} {x : MonoidAlgebra R H}

/-- The coefficients of a group-like element of a monoid algebra are orthogonal idempotents:
`x_g x_h` is `x_g` if `g = h` and `0` otherwise. -/
@[to_additive (dont_translate := R)
/-- The coefficients of a group-like element of an additive monoid algebra are orthogonal
idempotents: `x_g x_h` is `x_g` if `g = h` and `0` otherwise. -/]
theorem coeff_mul_coeff_of_isGroupLikeElem [DecidableEq H] (hx : IsGroupLikeElem R x) (g h : H) :
    x.coeff g * x.coeff h = if g = h then x.coeff g else 0 := by
  have hcomul := congrArg
    (fun y : TensorProduct R (MonoidAlgebra R H) (MonoidAlgebra R H) =>
      (tensorEquiv R y).coeff (g, h)) hx.comul_eq_tmul_self
  rw [tensorEquiv_comul_apply] at hcomul
  simpa using hcomul.symm

/-- Multiplying a group-like element `x` by its coefficient `x_g` leaves only the basis element
indexed by `g`: `x_g • x = single g x_g`. -/
theorem coeff_smul_eq_single_of_isGroupLikeElem (hx : IsGroupLikeElem R x) (g : H) :
    x.coeff g • x = single g (x.coeff g) := by
  classical
  apply coeff_injective
  ext h
  rw [coeff_smul, _root_.smul_apply, smul_eq_mul, coeff_mul_coeff_of_isGroupLikeElem hx,
    coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- A group-like element has a coefficient outside every proper ideal, since its coefficients sum
to its counit `1`. -/
theorem exists_coeff_notMem_of_isGroupLikeElem (hx : IsGroupLikeElem R x) {p : Ideal R}
    (hp : p ≠ ⊤) : ∃ g, x.coeff g ∉ p := by
  by_contra! h
  apply hp
  rw [Ideal.eq_top_iff_one, ← hx.counit_eq_one, ← sum_coeff_single x, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun g _ ↦ by simpa using h g

/-- A group-like element has at most one coefficient outside a given prime ideal, since distinct
coefficients have product `0`. -/
theorem eq_of_coeff_notMem_of_isGroupLikeElem (hx : IsGroupLikeElem R x) {p : Ideal R}
    (hp : p.IsPrime) {g h : H} (hg : x.coeff g ∉ p) (hh : x.coeff h ∉ p) : g = h := by
  classical
  by_contra hgh
  have hzero := coeff_mul_coeff_of_isGroupLikeElem hx g h
  simp only [hgh, ite_false] at hzero
  exact (hp.mem_or_mem (hzero ▸ p.zero_mem)).elim hg hh

end MonoidAlgebra

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

variable {R : Type u} [CommSemiring R] {G : Type v} {H : Type w} [Monoid G] [Monoid H]

/-- **Bialgebra morphisms between monoid algebras are locally induced by homomorphisms.** Let
`F : R[G] → R[H]` be a morphism of bialgebras with `G` finitely generated, and `p` a prime ideal
of `R`. Then there are `r ∉ p` and a monoid homomorphism `φ : G →* H` with
`r • F (single g 1) = single (φ g) r` for every `g`; so after inverting `r`, `F` is the map
induced by `φ`. Here `φ g` is the unique index of a coefficient of `F (single g 1)` outside `p`.
-/
theorem exists_smul_bialgHom_single_eq [Monoid.FG G]
    (F : MonoidAlgebra R G →ₐc[R] MonoidAlgebra R H) {p : Ideal R} (hp : p.IsPrime) :
    ∃ r ∉ p, ∃ φ : G →* H, ∀ g, r • F (single g 1) = single (φ g) r := by
  classical
  have hF (g : G) : IsGroupLikeElem R (F (single g 1)) :=
    (isGroupLikeElem_single_one (R := R) (A := R) g).map F
  have hmul (a b : G) : single (a * b) (1 : R) = single a 1 * single b 1 := by
    rw [single_mul_single, mul_one]
  -- `ψ g` is the index of the coefficient of `F (single g 1)` outside `p`, and `c g` that
  -- coefficient, so that `c g • F (single g 1) = single (ψ g) (c g)`.
  choose ψ hψ using fun g ↦ exists_coeff_notMem_of_isGroupLikeElem (hF g) hp.ne_top
  set c : G → R := fun g ↦ (F (single g 1)).coeff (ψ g)
  have huniq {g : G} {h : H} (hh : (F (single g 1)).coeff h ∉ p) : ψ g = h :=
    eq_of_coeff_notMem_of_isGroupLikeElem (hF g) hp (hψ g) hh
  have hsmul (g : G) : c g • F (single g 1) = single (ψ g) (c g) :=
    coeff_smul_eq_single_of_isGroupLikeElem (hF g) (ψ g)
  let φ : G →* H :=
    { toFun := ψ
      map_one' := huniq (by simpa [← one_def] using (Ideal.ne_top_iff_one p).mp hp.ne_top)
      map_mul' a b := by
        -- `c a * c b` times the coefficient of `F (single (a * b) 1)` at `ψ a * ψ b` is
        -- `c a * c b`, which lies outside `p`.
        refine huniq fun hmem ↦ ?_
        have key : (c a * c b) • F (single (a * b) 1) = single (ψ a * ψ b) (c a * c b) := by
          rw [hmul, map_mul, ← smul_mul_smul_comm, hsmul, hsmul, single_mul_single]
        have hcoeff := congrArg (fun y ↦ y.coeff (ψ a * ψ b)) key
        simp only [coeff_smul, _root_.smul_apply, smul_eq_mul, coeff_single,
          Finsupp.single_eq_same] at hcoeff
        exact (hp.mem_or_mem (hcoeff ▸ p.mul_mem_left _ hmem)).elim (hψ a) (hψ b) }
  -- The element `r` is the product of the coefficients `c g` over a finite generating set.
  obtain ⟨S, hS, hSfin⟩ := Monoid.fg_iff.mp ‹Monoid.FG G›
  set r : R := ∏ g ∈ hSfin.toFinset, c g with hr_def
  have hr : r ∉ p := fun hmem ↦ by
    obtain ⟨g, -, hg⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hp)).mp hmem
    exact hψ g hg
  have hidem : IsIdempotentElem r :=
    Finset.prod_induction _ IsIdempotentElem (fun _ _ ha hb ↦ ha.mul hb) .one fun g _ ↦ by
      simpa [IsIdempotentElem] using coeff_mul_coeff_of_isGroupLikeElem (hF g) (ψ g) (ψ g)
  refine ⟨r, hr, φ, fun g ↦ ?_⟩
  induction hS ▸ Submonoid.mem_top g using Submonoid.closure_induction with
  | mem g hg =>
    rw [hr_def, ← Finset.mul_prod_erase _ _ (hSfin.mem_toFinset.mpr hg), mul_comm, mul_smul]
    simp [hsmul, φ]
  | one => simpa [← one_def] using smul_single r (1 : H) (1 : R)
  | mul a b _ _ ha hb =>
    rw [hmul, map_mul, ← hidem.eq, ← smul_mul_smul_comm, ha, hb]
    simp [hidem.eq]

end TauCeti.MonoidAlgebra
