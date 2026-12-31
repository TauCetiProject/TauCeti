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
statements.

Both follow from the uniform elimination of existential quantifiers,
`TauCeti.IsUniformlySemialgebraic.exists_sumElim`. The solvability of an integer system with
parameters is decided by one condition on the signs of integer polynomials in the parameters,
the same in every ordered real closed field. A ring homomorphism out of a real closed field
preserves signs, so it preserves and reflects such a condition
(`TauCeti.IsUniformlySemialgebraic.apply_comp_ringHom_iff`); without parameters the condition
is on the signs of integer constants
(`TauCeti.IsUniformlySemialgebraic.apply_iff_apply_of_isEmpty`). A system with coefficients in
`R` becomes an integer system whose parameters are its coefficients
(`MvPolynomial.exists_aeval_X_C_eq`). Fields of different universes are compared through their
universe lifts, which are again ordered real closed fields (`ULift.isStrictOrderedRing`,
`IsRealClosed.ulift`). A solution in an ordered field `R'` that is not real closed is first
carried to a real closure of `R'` (`TauCeti.RealClosure.exists_realClosure`).

## Main results

* `TauCeti.isUniformlySemialgebraic_exists_sign_aeval_sumElim`: the solvability of an integer
  system with parameters is a uniformly semialgebraic property of the parameters.
* `TauCeti.exists_sign_aeval_sumElim_iff_of_forall`: a description of such solvability valid in
  every ordered real closed field of a larger universe is valid in a smaller one.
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

universe u v

/-- The solvability in the unknowns `κ` of a sign condition on integer polynomials in the
unknowns and the parameters `σ` is a uniformly semialgebraic property of the parameters. -/
theorem isUniformlySemialgebraic_exists_sign_aeval_sumElim {σ κ ι : Type*} [Finite κ]
    [Finite ι] (p : ι → MvPolynomial (κ ⊕ σ) ℤ) (Φ : (ι → SignType) → Prop) :
    IsUniformlySemialgebraic.{u} fun K _ _ _ _ (c : σ → K) =>
      ∃ y : κ → K, Φ fun i => sign (aeval (Sum.elim y c) (p i)) :=
  ((isUniformlySemialgebraic_sign p Φ).comp Sum.swap).exists_sumElim.congr
    fun K _ _ _ _ c => by simp only [Sum.elim_swap]

/-- Transfer of an integer system with parameters along a ring homomorphism of ordered real
closed fields, possibly of different universes. -/
private theorem exists_sign_aeval_sumElim_comp_iff_of_isRealClosed {R : Type u} {R' : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Field R'] [LinearOrder R']
    [IsStrictOrderedRing R'] [IsRealClosed R'] {σ κ ι : Type*} [Finite κ] [Finite ι]
    (f : R →+* R') (p : ι → MvPolynomial (κ ⊕ σ) ℤ) (Φ : (ι → SignType) → Prop) (x : σ → R) :
    (∃ y : κ → R', Φ fun i => sign (aeval (Sum.elim y (f ∘ x)) (p i))) ↔
      ∃ y : κ → R, Φ fun i => sign (aeval (Sum.elim y x) (p i)) := by
  -- Compare the universe lifts of `R` and `R'`, which lie in the common universe `max u v`.
  have h := (isUniformlySemialgebraic_exists_sign_aeval_sumElim.{max u v} p Φ)
    |>.apply_comp_ringHom_iff (RingHom.ulift.{v, u} f) (ULift.up ∘ x)
  exact (exists_sign_aeval_sumElim_ulift_iff p Φ (f ∘ x)).symm.trans
    (h.trans (exists_sign_aeval_sumElim_ulift_iff p Φ x))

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

section Transfer

variable {R : Type u} {R' : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']

/-- **Transfer of integer systems with parameters.** For a ring homomorphism `f : R →+* R'` from
an ordered real closed field to an ordered field, possibly of different universes, a sign
condition `Φ` on finitely many integer polynomials in finitely many unknowns `κ` and in
parameters `σ` is solvable in `R'` at the parameters `f ∘ x` if and only if it is solvable in `R`
at the parameters `x`. -/
theorem exists_sign_aeval_sumElim_comp_iff {σ κ ι : Type*} [Finite κ] [Finite ι] (f : R →+* R')
    (p : ι → MvPolynomial (κ ⊕ σ) ℤ) (Φ : (ι → SignType) → Prop) (x : σ → R) :
    (∃ y : κ → R', Φ fun i => sign (aeval (Sum.elim y (f ∘ x)) (p i))) ↔
      ∃ y : κ → R, Φ fun i => sign (aeval (Sum.elim y x) (p i)) := by
  constructor
  · -- A solution in `R'` is one in a real closure `R''` of `R'`, and transfers back to `R`.
    rintro ⟨y, hy⟩
    obtain ⟨R'', _, _, _, _, g, hg, -⟩ := RealClosure.exists_realClosure R'
    refine (exists_sign_aeval_sumElim_comp_iff_of_isRealClosed (g.comp f) p Φ x).mp
      ⟨g ∘ y, ?_⟩
    simpa only [RingHom.coe_comp, Function.comp_assoc, ← Sum.comp_elim, aeval_ringHom_comp,
      hg.sign_comp] using hy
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
  classical
  have := Fintype.ofFinite ι
  -- The system involves only the finitely many unknowns in the finite set `F`.
  let F : Finset κ := Finset.univ.biUnion fun i ↦ (p i).vars
  choose q hq using fun i ↦ (p i).exists_rename_eq_of_vars_subset_range ((↑) : F → κ)
    Subtype.val_injective fun j hj ↦ ⟨⟨j, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩⟩, rfl⟩
  choose p₀ hp₀ using fun i ↦ (q i).exists_aeval_X_C_eq
  -- The values of `q i` and of its image under `f` are values of its integer model `p₀ i`.
  have hval (y : F → R) (i : ι) : eval y (q i) = aeval (Sum.elim y (RingHom.id R)) (p₀ i) := by
    rw [← eval_map_aeval_X_C, hp₀, map_id]
  have hval' (y : F → R') (i : ι) : eval y ((q i).map f) = aeval (Sum.elim y f) (p₀ i) := by
    rw [← eval_map_aeval_X_C, hp₀]
  simp only [← hq, map_rename, eval_rename]
  rw [← (Subtype.val_injective.surjective_comp_right (γ := R')).exists (p := fun y : F → R' ↦
      Φ fun i ↦ sign (eval y ((q i).map f))),
    ← (Subtype.val_injective.surjective_comp_right (γ := R)).exists (p := fun y : F → R ↦
      Φ fun i ↦ sign (eval y (q i)))]
  simp only [hval, hval']
  exact exists_sign_aeval_sumElim_comp_iff f p₀ Φ (RingHom.id R)

end Transfer

/-- **Solvability of integer systems** (the case of existential formulas of Basu–Pollack–Roy,
Theorem 2.81). A sign condition `Φ` on finitely many integer polynomials in finitely many unknowns
is solvable in one ordered real closed field if and only if it is solvable in any other, possibly
of a different universe. -/
theorem exists_sign_aeval_iff_of_isRealClosed (R : Type u) (R' : Type v) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
    [IsRealClosed R'] {κ ι : Type*} [Finite κ] [Finite ι]
    (p : ι → MvPolynomial κ ℤ) (Φ : (ι → SignType) → Prop) :
    (∃ y : κ → R, Φ fun i => sign (aeval y (p i))) ↔
      ∃ y : κ → R', Φ fun i => sign (aeval y (p i)) := by
  -- View the system as one with the empty type of parameters.
  let q : ι → MvPolynomial (κ ⊕ PEmpty.{1}) ℤ := fun i ↦ rename Sum.inl (p i)
  have h := (isUniformlySemialgebraic_exists_sign_aeval_sumElim.{max u v} q Φ)
    |>.apply_iff_apply_of_isEmpty (ULift.{v} R) (ULift.{u} R') (ULift.up ∘ isEmptyElim)
      (ULift.up ∘ isEmptyElim)
  rw [exists_sign_aeval_sumElim_ulift_iff, exists_sign_aeval_sumElim_ulift_iff] at h
  simpa only [q, aeval_rename, Sum.elim_comp_inl] using h

end TauCeti
