/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Sign.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.IntegerModel
import TauCeti.Algebra.MvPolynomial.ULift
import TauCeti.Algebra.Order.Ring.ULift
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.ULift
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Projection

/-!
# Transfer of polynomial systems between real closed fields

A finite system of sign conditions on polynomials with coefficients in an ordered real closed
field `R` is solvable in `R` exactly when it is solvable, with the coefficients mapped along a
ring homomorphism, in an ordered field `R'` receiving `R`; real closed fields `R'` are the case of
the classical statement. A system with integer coefficients is solvable in one ordered real
closed field exactly when it is solvable in every other one. These are the polynomial forms of
model completeness and of completeness of the theory of real closed fields, for existential
statements. More generally, a system with coefficients in an ordered ring `K` that is solvable in
an ordered field containing `K` is solvable in every ordered real closed field containing `K`.

All of them follow from the uniform elimination of existential quantifiers,
`TauCeti.IsUniformlySemialgebraic.exists_sumElim`. The solvability of an integer system with
parameters is decided by one condition on the signs of integer polynomials in the parameters,
the same in every ordered real closed field. A strictly monotone ring homomorphism preserves signs,
so the condition has the same truth value in two fields if the parameters come from a common ordered
subring; every ring homomorphism out of a real closed field is strictly monotone. For systems with
integer coefficients the common subring is `ℤ`. A system with coefficients in `R` becomes an integer
system whose parameters are its coefficients (`MvPolynomial.exists_aeval_X_C_eq`). Fields of
different universes are compared through their universe lifts, which are again ordered real closed
fields (`ULift.isStrictOrderedRing`, `IsRealClosed.ulift`). A solution in an ordered field `R'` that
is not real closed is first carried to a real closure of `R'`
(`TauCeti.RealClosure.exists_realClosure`).

## Main results

* `TauCeti.isUniformlySemialgebraic_exists_sign_aeval_sumElim`: the solvability of an integer
  system with parameters is a uniformly semialgebraic property of the parameters.
* `TauCeti.exists_sign_aeval_sumElim_iff_of_forall`: a description of such solvability valid in
  every ordered real closed field of a larger universe is valid in a smaller one.
* `TauCeti.exists_sign_eval_map_of_strictMono`: a system with coefficients in an ordered ring `K`
  that is solvable in some ordered field containing `K` is solvable in every ordered real closed
  field containing `K`; `TauCeti.exists_sign_aeval_sumElim_of_strictMono` is the form for integer
  systems with parameters in `K`.
* `TauCeti.exists_sign_aeval_sumElim_comp_iff`: transfer of an integer system with parameters
  along a ring homomorphism from an ordered real closed field to an ordered field.
* `TauCeti.exists_sign_eval_map_iff`: **transfer of polynomial systems** along a ring
  homomorphism from an ordered real closed field to an ordered field.
* `TauCeti.exists_sign_aeval_iff_of_isRealClosed`: an integer system is solvable in one ordered
  real closed field if and only if it is solvable in any other.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  Proposition 4.1.1, pp. 83–84.
* S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, Theorems 2.80 and 2.81, p. 70.

The argument is adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
`POLY/Semialgebraic/UniformQE.lean`.
-/

public section

namespace TauCeti

open MvPolynomial SignType

universe u v w

/-- The solvability in the unknowns `κ` of a sign condition on integer polynomials in the
unknowns and the parameters `σ` is a uniformly semialgebraic property of the parameters. -/
theorem isUniformlySemialgebraic_exists_sign_aeval_sumElim {σ κ ι : Type*} [Finite κ]
    [Finite ι] (p : ι → MvPolynomial (κ ⊕ σ) ℤ) (Φ : (ι → SignType) → Prop) :
    IsUniformlySemialgebraic.{u} fun K _ _ _ _ (c : σ → K) =>
      ∃ y : κ → K, Φ fun i => sign (aeval (Sum.elim y c) (p i)) :=
  ((isUniformlySemialgebraic_sign p Φ).comp Sum.swap).exists_sumElim.congr
    fun K _ _ _ _ c => by simp only [Sum.elim_swap]

/-- A description of the solvability of an integer system with parameters, valid in every ordered
real closed field of the universe `max u v`, is valid in every ordered real closed field of the
universe `u`: compare a field with its universe lift. -/
theorem exists_sign_aeval_sumElim_iff_of_forall {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {τ κ ι : Type*} {m : ℕ}
    {p : ι → MvPolynomial (κ ⊕ τ) ℤ} {Φ : (ι → SignType) → Prop} {q : Fin m → MvPolynomial τ ℤ}
    {Ψ : (Fin m → SignType) → Prop}
    (h : ∀ (L : Type max u v) [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]
      (c : τ → L), (∃ y : κ → L, Φ fun i => sign (aeval (Sum.elim y c) (p i))) ↔
        Ψ fun j => sign (aeval c (q j)))
    (c : τ → K) :
    (∃ y : κ → K, Φ fun i => sign (aeval (Sum.elim y c) (p i))) ↔
      Ψ fun j => sign (aeval c (q j)) := by
  rw [← exists_sign_aeval_sumElim_ulift_iff.{u, v}, h (ULift.{v} K) (ULift.up ∘ c)]
  simp only [sign_aeval_uliftUp_comp]

section CommonSubring

variable {K : Type w} {R : Type u} {R' : Type v} [CommRing K] [LinearOrder K] [Field R]
  [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Field R'] [LinearOrder R']
  [IsStrictOrderedRing R']

/-- Let `K` be a linearly ordered commutative ring with strictly monotone ring homomorphisms `i` to
an ordered real closed field `R` and `j` to an ordered field `R'`. If a sign condition `Φ` on
finitely many integer polynomials in unknowns `κ` and in parameters `x` from `K` is solvable in
`R'`, then it is solvable in `R`. The unknowns `κ` may be infinite in number: the polynomials
involve only finitely many of them. -/
theorem exists_sign_aeval_sumElim_of_strictMono {σ κ ι : Type*} [Finite ι]
    {i : K →+* R} (hi : StrictMono i) {j : K →+* R'} (hj : StrictMono j)
    (p : ι → MvPolynomial (κ ⊕ σ) ℤ) (Φ : (ι → SignType) → Prop) (x : σ → K)
    (h : ∃ y : κ → R', Φ fun k => sign (aeval (Sum.elim y (j ∘ x)) (p k))) :
    ∃ y : κ → R, Φ fun k => sign (aeval (Sum.elim y (i ∘ x)) (p k)) := by
  classical
  have := Fintype.ofFinite ι
  -- The system involves only the finitely many unknowns in the finite set `F`.
  let F : Finset κ := Finset.univ.biUnion fun k ↦ (p k).vars.toLeft
  choose p' hp' using fun k ↦ (p k).exists_rename_eq_of_vars_subset_range
    (Sum.map ((↑) : F → κ) (id : σ → σ)) (Subtype.val_injective.sumMap Function.injective_id) (by
      rintro (l | s) hl
      · exact ⟨.inl ⟨l, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, Finset.mem_toLeft.2 hl⟩⟩, rfl⟩
      · exact ⟨.inr s, rfl⟩)
  simp only [← hp', aeval_rename, Sum.elim_comp_map, Function.comp_id] at h ⊢
  suffices h' : ∃ z : F → R, Φ fun k => sign (aeval (Sum.elim z (i ∘ x)) (p' k)) by
    obtain ⟨z, hz⟩ := h'
    obtain ⟨z, rfl⟩ := Subtype.val_injective.surjective_comp_right (γ := R) z
    exact ⟨z, hz⟩
  obtain ⟨y, hy⟩ := h
  -- Pass to a real closure `S` of `R'`. Solvability in `R` and in `S` is one and the same condition
  -- on the signs of integer polynomials at `x`, and `i` and `j` preserve these signs.
  obtain ⟨S, _, _, _, _, g, hg, -⟩ := RealClosure.exists_realClosure R'
  obtain ⟨m, q, Ψ, hq⟩ := isUniformlySemialgebraic_def.1
    (isUniformlySemialgebraic_exists_sign_aeval_sumElim.{max u v} p' Φ)
  have hS := (exists_sign_aeval_sumElim_iff_of_forall.{v, u} hq (g.comp j ∘ x)).1 ⟨g ∘ y ∘ (↑), by
    simpa only [RingHom.coe_comp, Function.comp_assoc, ← Sum.comp_elim, aeval_ringHom_comp,
      hg.sign_comp] using hy⟩
  refine (exists_sign_aeval_sumElim_iff_of_forall.{u, v} hq (i ∘ x)).2 ?_
  have hgj : StrictMono (g.comp j) := hg.comp hj
  simpa only [aeval_ringHom_comp, hi.sign_comp, hgj.sign_comp] using hS

/-- **Transfer over a common ordered subring.** Let `K` be a linearly ordered commutative ring, for
instance an ordered field, with strictly monotone ring homomorphisms `i` to an ordered real closed
field `R` and `j` to an ordered field `R'`. If a sign condition `Φ` on finitely many polynomials
with coefficients in `K` is solvable in `R'`, with the coefficients mapped by `j`, then it is
solvable in `R`, with the coefficients mapped by `i`. The unknowns `κ` may be infinite in number:
the polynomials involve only finitely many of them. -/
theorem exists_sign_eval_map_of_strictMono {κ ι : Type*} [Finite ι]
    {i : K →+* R} (hi : StrictMono i) {j : K →+* R'} (hj : StrictMono j)
    (p : ι → MvPolynomial κ K) (Φ : (ι → SignType) → Prop)
    (h : ∃ y : κ → R', Φ fun k => sign (eval y ((p k).map j))) :
    ∃ y : κ → R, Φ fun k => sign (eval y ((p k).map i)) := by
  -- The values of the images of `p k` are values of its integer model `p₀ k`.
  choose p₀ hp₀ using fun k ↦ (p k).exists_aeval_X_C_eq
  simp only [← hp₀, eval_map_aeval_X_C] at h ⊢
  exact exists_sign_aeval_sumElim_of_strictMono hi hj p₀ Φ id h

end CommonSubring

section Transfer

variable {R : Type u} {R' : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']

/-- **Transfer of integer systems with parameters.** For a ring homomorphism `f : R →+* R'` from
an ordered real closed field to an ordered field, possibly of different universes, a sign
condition `Φ` on finitely many integer polynomials in unknowns `κ` and in parameters `σ` is
solvable in `R'` at the parameters `f ∘ x` if and only if it is solvable in `R` at the parameters
`x`. -/
theorem exists_sign_aeval_sumElim_comp_iff {σ κ ι : Type*} [Finite ι] (f : R →+* R')
    (p : ι → MvPolynomial (κ ⊕ σ) ℤ) (Φ : (ι → SignType) → Prop) (x : σ → R) :
    (∃ y : κ → R', Φ fun i => sign (aeval (Sum.elim y (f ∘ x)) (p i))) ↔
      ∃ y : κ → R, Φ fun i => sign (aeval (Sum.elim y x) (p i)) := by
  constructor
  · simpa only [RingHom.coe_id, Function.id_comp] using exists_sign_aeval_sumElim_of_strictMono
      (i := RingHom.id R) strictMono_id f.strictMono_of_isRealClosed p Φ x
  · -- `f` preserves signs, since it is strictly monotone.
    rintro ⟨y, hy⟩
    refine ⟨f ∘ y, ?_⟩
    simpa only [← Sum.comp_elim, aeval_ringHom_comp, f.strictMono_of_isRealClosed.sign_comp]
      using hy

/-- **Transfer of polynomial systems** (Bochnak–Coste–Roy, Proposition 4.1.1; the case of
existential formulas of Basu–Pollack–Roy, Theorem 2.80). For a ring homomorphism `f : R →+* R'`
from an ordered real closed field to an ordered field, possibly of different universes, a sign
condition `Φ` on finitely many polynomials with coefficients in `R` is solvable in `R'`, with the
coefficients mapped by `f`, if and only if it is solvable in `R`. The unknowns `κ` may be
infinite in number: the polynomials involve only finitely many of them. -/
theorem exists_sign_eval_map_iff {κ ι : Type*} [Finite ι] (f : R →+* R')
    (p : ι → MvPolynomial κ R) (Φ : (ι → SignType) → Prop) :
    (∃ y : κ → R', Φ fun i => sign (eval y ((p i).map f))) ↔
      ∃ y : κ → R, Φ fun i => sign (eval y (p i)) := by
  constructor
  · simpa only [map_id] using exists_sign_eval_map_of_strictMono
      (i := RingHom.id R) strictMono_id f.strictMono_of_isRealClosed p Φ
  · -- `f` preserves signs, since it is strictly monotone.
    rintro ⟨y, hy⟩
    refine ⟨f ∘ y, ?_⟩
    simpa only [eval_map, ← eval₂_comp, f.strictMono_of_isRealClosed.sign_comp] using hy

end Transfer

/-- **Solvability of integer systems** (the case of existential formulas of Basu–Pollack–Roy,
Theorem 2.81). A sign condition `Φ` on finitely many integer polynomials is solvable in one ordered
real closed field if and only if it is solvable in any other, possibly of a different universe. -/
theorem exists_sign_aeval_iff_of_isRealClosed (R : Type u) (R' : Type v) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
    [IsRealClosed R'] {κ ι : Type*} [Finite ι]
    (p : ι → MvPolynomial κ ℤ) (Φ : (ι → SignType) → Prop) :
    (∃ y : κ → R, Φ fun i => sign (aeval y (p i))) ↔
      ∃ y : κ → R', Φ fun i => sign (aeval y (p i)) := by
  -- Both fields contain the ordered ring `ℤ`.
  have hR : StrictMono (Int.castRingHom R) := Int.cast_strictMono
  have hR' : StrictMono (Int.castRingHom R') := Int.cast_strictMono
  simp only [aeval_def, algebraMap_int_eq, ← eval_map]
  exact ⟨exists_sign_eval_map_of_strictMono hR' hR p Φ,
    exists_sign_eval_map_of_strictMono hR hR' p Φ⟩

end TauCeti
