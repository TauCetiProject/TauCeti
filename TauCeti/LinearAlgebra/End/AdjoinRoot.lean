/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The module over `R[X]/(P)` of an endomorphism killed by `P`

An endomorphism `φ` of an `R`-module `M` makes `M` an `R[X]`-module `Module.AEval' φ`, on which
`X` acts by `φ`. If `P(φ) = 0`, this module is killed by `P`
(`Module.AEval'.isTorsionBy_of_aeval_eq_zero`), so it is a module over `AdjoinRoot P = R[X]/(P)`
(`Module.AEval'.adjoinRootModule`), compatibly with the action of `R`
(`Module.AEval'.isScalarTower_adjoinRoot`). The class of a polynomial `p` acts as `p`
(`Module.AEval'.mk_smul`), and in particular the root of `P` acts by `φ`
(`Module.AEval'.root_smul_of`).

For `P` irreducible over a field `R`, this makes `M` a vector space over the field `R[X]/(P)` on
which `φ` is multiplication by a scalar, which is how an endomorphism killed by an irreducible
polynomial is brought to a normal form.

## Main definitions

* `Module.AEval'.adjoinRootModule`: the action of `R[X]/(P)` on `Module.AEval' φ` when `P(φ) = 0`.

## Main results

* `Module.AEval'.isTorsionBy_of_aeval_eq_zero`: if `P(φ) = 0`, then `P` kills `Module.AEval' φ`.
* `Module.AEval'.mk_smul`: the class of `p` in `R[X]/(P)` acts on `Module.AEval' φ` as `p`.
* `Module.AEval'.root_smul_of`: the root of `P` in `R[X]/(P)` acts on `Module.AEval' φ` by `φ`.

## Provenance

* The construction is the one used in `Module.End.exists_conj_lmul_eq_of_aeval_eq_zero`, adapted
  from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/LocalGL/Green/CuspidalFunctions.lean` (`New.exists_conj_mulLeft_eq`).
-/

public section

open Polynomial

namespace Module.AEval'

/-- If `P(φ) = 0`, then `P` kills the `R[X]`-module `Module.AEval' φ`. -/
theorem isTorsionBy_of_aeval_eq_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {φ : Module.End R M} {P : R[X]} (h : aeval φ P = 0) :
    IsTorsionBy R[X] (AEval' φ) P :=
  Module.mem_annihilator.1 <| (AEval.annihilator_eq_ker_aeval φ).ge h

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {φ : Module.End R M}
  {P : R[X]}

/-- If `P(φ) = 0`, then `Module.AEval' φ` is a module over `AdjoinRoot P`, which is the quotient
`R[X] ⧸ Ideal.span {P}`. This is not an instance, because the hypothesis `P(φ) = 0` cannot be
inferred. -/
noncomputable abbrev adjoinRootModule (h : aeval φ P = 0) : Module (AdjoinRoot P) (AEval' φ) :=
  (isTorsionBy_of_aeval_eq_zero h).module

/-- The action of `R[X]/(P)` on `Module.AEval' φ` is compatible with that of `R`. -/
theorem isScalarTower_adjoinRoot (h : aeval φ P = 0) :
    letI := adjoinRootModule h
    IsScalarTower R (AdjoinRoot P) (AEval' φ) :=
  IsTorsionBySet.isScalarTower _

/-- The class of `p` in `R[X]/(P)` acts on `Module.AEval' φ` as `p`. -/
@[simp]
theorem mk_smul (h : aeval φ P = 0) (p : R[X]) (x : AEval' φ) :
    letI := adjoinRootModule h
    AdjoinRoot.mk P p • x = p • x :=
  -- `AdjoinRoot.mk P` is by definition the quotient map `Ideal.Quotient.mk (Ideal.span {P})`.
  (isTorsionBy_of_aeval_eq_zero h).mk_smul p x

/-- The root of `P` in `R[X]/(P)` acts on `Module.AEval' φ` by `φ`. -/
@[simp]
theorem root_smul_of (h : aeval φ P = 0) (m : M) :
    letI := adjoinRootModule h
    AdjoinRoot.root P • AEval'.of φ m = AEval'.of φ (φ m) := by
  rw [← AdjoinRoot.mk_X, mk_smul, AEval'.X_smul_of]

end Module.AEval'
