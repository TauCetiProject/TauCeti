/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
public import TauCeti.FieldTheory.RatFunc.Specialization

/-!
# Laurent polynomials on rational curves in the torus

Let `k` be a field. A family `c : K → (RatFunc k)ˣ` of nonzero rational functions is a rational
curve in the torus, and `TauCeti.LaurentRing.aeval c f` is the restriction of a Laurent polynomial
`f` to it. If every coordinate `c i` has a nonzero value `x i` at `ε`, the curve has the point `x`
of the torus at `ε`. Then the restriction of `f` has no pole at `ε`
(`TauCeti.LaurentRing.aeval_mem_regularSubring`), and its value there is `f(x)`
(`TauCeti.LaurentRing.eval_aeval_ratFunc`).

Some condition on `c` at `ε` is needed, since the value of a rational function at a pole is `0` by
convention: for the curve `c = t` in one variable and `f = X⁻¹`, the restriction `t⁻¹` has a pole at
`0`.
-/

public section

open TauCeti.RationalSpecialization

namespace TauCeti.LaurentRing

variable {k K : Type*} [Field k] {c : K → (RatFunc k)ˣ} {ε : k} {x : K → kˣ}

/-- If the coordinates of a rational curve in the torus have nonzero values at `ε`, the restriction
of a Laurent polynomial to the curve lifts to the functions regular at `ε`, and the value of the
lift is the value of the Laurent polynomial at the point of the curve. -/
private theorem exists_regularEval_eq_aeval (h : ∀ i, RatFunc.eval (RingHom.id k) ε (c i) = x i)
    (f : LaurentRing k K) :
    ∃ r : regularSubring ε, (r : RatFunc k) = aeval c f ∧ regularEval ε r = aeval x f := by
  have hne (i : K) : RatFunc.eval (RingHom.id k) ε (c i) ≠ 0 := h i ▸ (x i).ne_zero
  have hu (i : K) : IsUnit (⟨c i, mem_regularSubring_of_eval_ne_zero (hne i)⟩ : regularSubring ε) :=
    isUnit_iff_regularEval_ne_zero.2 (by simpa using hne i)
  let evalHom : regularSubring ε →ₐ[k] k :=
    { regularEval ε with commutes' := fun a ↦ by simp }
  have hcoe := aeval_unique ((IsScalarTower.toAlgHom k (regularSubring ε) (RatFunc k)).comp
    (aeval fun i ↦ (hu i).unit)) c fun i ↦ by simp [Algebra.algebraMap_ofSubring]
  have heval := aeval_unique (evalHom.comp (aeval fun i ↦ (hu i).unit)) x fun i ↦ by
    simpa [evalHom] using h i
  exact ⟨aeval (fun i ↦ (hu i).unit) f, DFunLike.congr_fun hcoe f, DFunLike.congr_fun heval f⟩

/-- If the coordinates of a rational curve in the torus have nonzero values at `ε`, the restriction
of a Laurent polynomial to the curve has no pole at `ε`. -/
theorem aeval_mem_regularSubring (h : ∀ i, RatFunc.eval (RingHom.id k) ε (c i) ≠ 0)
    (f : LaurentRing k K) : aeval c f ∈ regularSubring ε := by
  obtain ⟨r, hr, -⟩ := exists_regularEval_eq_aeval (x := fun i ↦ Units.mk0 _ (h i))
    (fun _ ↦ rfl) f
  exact hr ▸ r.property

/-- **Specialization on a rational curve.** If the coordinates of a rational curve in the torus have
the nonzero values `x i` at `ε`, the restriction of a Laurent polynomial `f` to the curve has the
value `f(x)` at `ε`. -/
theorem eval_aeval_ratFunc (h : ∀ i, RatFunc.eval (RingHom.id k) ε (c i) = x i)
    (f : LaurentRing k K) : RatFunc.eval (RingHom.id k) ε (aeval c f) = aeval x f := by
  obtain ⟨r, hr, hr'⟩ := exists_regularEval_eq_aeval h f
  rw [← hr, ← regularEval_apply, hr']

end TauCeti.LaurentRing
