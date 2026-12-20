/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Basic
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.IntegerModel
import TauCeti.Algebra.Order.Ring.ULift
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.RingEquiv
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Projection

/-!
# Transfer of solvability between real closed fields

Let `f : R →+* R'` be a ring homomorphism from an ordered real closed field `R` to an ordered field
`R'`, for instance to a larger real closed field. A sign condition on finitely many polynomials over
`R` is solvable in `R'`, with the coefficients mapped by `f`, exactly when it is solvable in `R`. A
sign condition on finitely many *integer* polynomials is solvable in one ordered real closed field
exactly when it is solvable in any other, with no homomorphism between them. In both statements the
fields may lie in different universes, and the set of unknowns may be infinite.

The solvability of a sign condition on integer polynomials, some of whose variables are parameters,
is a uniformly semialgebraic property of the parameters, by the elimination of a block of variables
(`TauCeti.IsUniformlySemialgebraic.exists_sumElim`). Ring homomorphisms between ordered real closed
fields preserve and reflect such properties; if `R'` is not real closed, one passes to its real
closure. Polynomials over `R` are integer polynomials whose coefficients are parameters.

## Main results

* `RingHom.exists_sign_aeval_sumElim_comp_iff`: transfer for integer polynomials with parameters.
* `RingHom.exists_sign_eval_map_iff`: transfer for polynomials over `R`.
* `TauCeti.IsUniformlySemialgebraic.apply_iff_of_isEmpty`: a uniformly semialgebraic property of the
  point with no coordinates holds in all ordered real closed fields of the universe or in none.
* `TauCeti.exists_sign_aeval_iff_of_isRealClosed`: transfer for integer polynomials between any two
  ordered real closed fields.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Proposition 4.1.1,
  pp. 83–84.
* S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, Theorems 2.80 and 2.81, p. 70, of which these are the cases of existential
  formulas.

The statement with parameters is adapted from B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>, `POLY/Semialgebraic/UniformQE.lean`, where the proof goes
through first-order formulas.
-/

public section

open MvPolynomial SignType

universe u v

/-- The solvability of a sign condition on integer polynomials with parameters is invariant under
isomorphisms of ordered real closed fields, which may lie in different universes. -/
private theorem RingEquiv.exists_sign_aeval_sumElim_comp_iff {σ κ ι : Type*} {R : Type u}
    {S : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Field S]
    [LinearOrder S] [IsStrictOrderedRing S] (e : R ≃+* S) (p : ι → MvPolynomial (σ ⊕ κ) ℤ)
    (Φ : (ι → SignType) → Prop) (a : σ → R) :
    (∃ y : κ → S, Φ fun i ↦ sign (aeval (Sum.elim (e ∘ a) y) (p i))) ↔
      ∃ y : κ → R, Φ fun i ↦ sign (aeval (Sum.elim a y) (p i)) := by
  refine (((Equiv.refl κ).arrowCongr e.toEquiv).exists_congr fun y ↦ ?_).symm
  refine iff_of_eq <| congrArg Φ <| funext fun i ↦ ?_
  have h := (e : R →+* S).strictMono_of_isRealClosed.sign_comp (aeval (Sum.elim a y) (p i))
  rw [← aeval_ringHom_comp, Sum.comp_elim] at h
  convert h.symm using 5 <;> funext k <;> simp

/-- Transfer with parameters, between two real closed fields. -/
private theorem RingHom.exists_sign_aeval_sumElim_comp_iff_of_isRealClosed {σ κ ι : Type*}
    [_root_.Finite ι] {R : Type u} {S : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S]
    (f : R →+* S) (p : ι → MvPolynomial (σ ⊕ κ) ℤ) (Φ : (ι → SignType) → Prop) (a : σ → R) :
    (∃ y : κ → S, Φ fun i ↦ sign (aeval (Sum.elim (f ∘ a) y) (p i))) ↔
      ∃ y : κ → R, Φ fun i ↦ sign (aeval (Sum.elim a y) (p i)) := by
  -- Pass to copies of both fields in a common universe.
  let e : R ≃+* ULift.{v} R := ULift.ringEquiv.symm
  let e' : S ≃+* ULift.{u} S := ULift.ringEquiv.symm
  let g : ULift.{v} R →+* ULift.{u} S := (e' : S →+* ULift.{u} S).comp (f.comp e.symm)
  have hg : g ∘ (e ∘ a) = e' ∘ (f ∘ a) := by
    funext i
    simp only [g, Function.comp_apply, RingHom.coe_comp, RingHom.coe_coe,
      RingEquiv.symm_apply_apply]
  rw [← e'.exists_sign_aeval_sumElim_comp_iff, ← e.exists_sign_aeval_sumElim_comp_iff, ← hg]
  exact (TauCeti.isUniformlySemialgebraic_sign p Φ).exists_sumElim.apply_comp_ringHom_iff g (e ∘ a)

section Transfer

variable {R : Type u} {R' : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
  {κ ι : Type*} [Finite ι]

namespace RingHom

/-- **Transfer with parameters.** Let `f : R →+* R'` be a ring homomorphism from an ordered real
closed field to an ordered field, and let finitely many integer polynomials in the parameters `σ`
and the unknowns `κ` be given. A sign condition `Φ` on them is solvable in `R'` at the parameters
`f ∘ a` exactly when it is solvable in `R` at the parameters `a`. -/
theorem exists_sign_aeval_sumElim_comp_iff {σ : Type*} (f : R →+* R')
    (p : ι → MvPolynomial (σ ⊕ κ) ℤ) (Φ : (ι → SignType) → Prop) (a : σ → R) :
    (∃ y : κ → R', Φ fun i ↦ sign (aeval (Sum.elim (f ∘ a) y) (p i))) ↔
      ∃ y : κ → R, Φ fun i ↦ sign (aeval (Sum.elim a y) (p i)) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨f ∘ y, ?_⟩⟩
  · -- Map the solution to a real closure `S` of `R'`, and descend from `S` to `R`.
    obtain ⟨S, _, _, _, _, g, hg, -⟩ := TauCeti.RealClosure.exists_realClosure R'
    refine ((g.comp f).exists_sign_aeval_sumElim_comp_iff_of_isRealClosed p Φ a).1 ⟨g ∘ y, ?_⟩
    simpa only [RingHom.coe_comp, Function.comp_assoc, ← Sum.comp_elim, aeval_ringHom_comp,
      hg.sign_comp] using hy
  · simpa only [← Sum.comp_elim, aeval_ringHom_comp, f.strictMono_of_isRealClosed.sign_comp]
      using hy

/-- **Transfer of polynomial systems** (Bochnak–Coste–Roy, Proposition 4.1.1). Let `f : R →+* R'` be
a ring homomorphism from an ordered real closed field to an ordered field. A sign condition `Φ` on
finitely many polynomials over `R` is solvable in `R'`, with the coefficients mapped by `f`, exactly
when it is solvable in `R`. -/
theorem exists_sign_eval_map_iff (f : R →+* R') (p : ι → MvPolynomial κ R)
    (Φ : (ι → SignType) → Prop) :
    (∃ y : κ → R', Φ fun i ↦ sign (eval y ((p i).map f))) ↔
      ∃ y : κ → R, Φ fun i ↦ sign (eval y (p i)) := by
  choose q hq using fun i ↦ (p i).exists_aeval_X_C_eq
  -- The coefficients are the parameters, at their own values in `R` and at their images in `R'`.
  simpa only [aeval_rename, Sum.elim_swap, ← RingHom.coe_comp, RingHom.comp_id,
    ← eval_map_aeval_X_C, hq, map_id] using
    f.exists_sign_aeval_sumElim_comp_iff (fun i ↦ rename Sum.swap (q i)) Φ (RingHom.id R)

end RingHom

namespace TauCeti

/-- A uniformly semialgebraic property of points indexed by an empty type holds in one ordered real
closed field of the universe exactly when it holds in any other. -/
theorem IsUniformlySemialgebraic.apply_iff_of_isEmpty {σ : Type*} [IsEmpty σ]
    {S : RealClosedPred.{u} σ} (hS : IsUniformlySemialgebraic S) {K K' : Type u} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Field K'] [LinearOrder K']
    [IsStrictOrderedRing K'] [IsRealClosed K'] (x : σ → K) (x' : σ → K') : S K x ↔ S K' x' := by
  obtain ⟨m, p, Φ, h⟩ := isUniformlySemialgebraic_def.1 hS
  rw [h, h]
  refine iff_of_eq (congrArg Φ (funext fun i ↦ ?_))
  -- A polynomial without variables is an integer constant.
  rw [eq_C_of_isEmpty (p i), aeval_C, aeval_C, eq_intCast, eq_intCast, sign_intCast, sign_intCast]

variable (R R') [IsRealClosed R'] in
/-- **Transfer of integer systems** (the case of existential formulas of Basu–Pollack–Roy,
Theorem 2.81). A sign condition on finitely many integer polynomials is solvable in one ordered real
closed field exactly when it is solvable in any other. -/
theorem exists_sign_aeval_iff_of_isRealClosed (p : ι → MvPolynomial κ ℤ)
    (Φ : (ι → SignType) → Prop) :
    (∃ y : κ → R, Φ fun i ↦ sign (aeval y (p i))) ↔
      ∃ y : κ → R', Φ fun i ↦ sign (aeval y (p i)) := by
  -- Regard `p` as a family with an empty set of parameters.
  let q (i : ι) : MvPolynomial (Empty ⊕ κ) ℤ := rename Sum.inr (p i)
  suffices h : (∃ y : κ → R, Φ fun i ↦ sign (aeval (Sum.elim Empty.elim y) (q i))) ↔
      ∃ y : κ → R', Φ fun i ↦ sign (aeval (Sum.elim Empty.elim y) (q i)) by
    simpa only [q, aeval_rename, Sum.elim_comp_inr] using h
  -- Pass to copies of both fields in a common universe.
  rw [← (ULift.ringEquiv.symm : R ≃+* ULift.{v} R).exists_sign_aeval_sumElim_comp_iff,
    ← (ULift.ringEquiv.symm : R' ≃+* ULift.{u} R').exists_sign_aeval_sumElim_comp_iff]
  exact (isUniformlySemialgebraic_sign q Φ).exists_sumElim.apply_iff_of_isEmpty _ _

end TauCeti

end Transfer
