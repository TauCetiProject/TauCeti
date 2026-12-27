/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import TauCeti.FieldTheory.RatFunc.Specialization

/-!
# Good reduction over `K(T)` at almost every parameter

An elliptic Weierstrass equation over the rational function field `K(T)` has coefficients regular
at `T = t` and a discriminant that does not vanish at `t`, for all but finitely many `t ∈ K`. It is
then the base change of an integral model over the ring of functions regular at `t`, and the
specialization of that model at `t` is an elliptic curve over `K`, whose j-invariant is the value
at `t` of the j-invariant over `K(T)`.

The analogue for the completions of the fraction field of a Dedekind domain is
`TauCeti.eventually_isElliptic_integralModel_adicCompletion`.

## Main results

* `WeierstrassCurve.eventually_isElliptic_integralModel_map_regularEval`: good reduction at all but
  finitely many `t ∈ K`.
* `WeierstrassCurve.j_integralModel_map_regularEval`: the j-invariant of the specialization at `t`
  is the value of the j-invariant at `t`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VII.5.1.
-/

public section

namespace WeierstrassCurve

open TauCeti.RationalSpecialization

/-- **Good reduction at almost every parameter.** An elliptic curve over `K(T)` has, for all but
finitely many `t ∈ K`, an integral model over the ring of functions regular at `T = t` whose
specialization at `t` is an elliptic curve over `K`. The model base changes to the given equation
itself. -/
theorem eventually_isElliptic_integralModel_map_regularEval {K : Type*} [Field K]
    (W : WeierstrassCurve (RatFunc K)) [W.IsElliptic] :
    ∀ᶠ t : K in Filter.cofinite, ∃ _ : IsIntegral (regularSubring t) W,
      ((integralModel (regularSubring t) W).map (regularEval t)).IsElliptic := by
  have hΔ : {t : K | W.Δ ∈ regularSubring t ∧ RatFunc.eval (RingHom.id K) t W.Δ = 0}.Finite :=
    Set.not_infinite.mp fun h ↦ W.isUnit_Δ.ne_zero <|
      RatFunc.eq_zero_of_infinite_eval_eq_zero _ h fun _ ht ↦ ht.2
  refine Filter.eventually_cofinite.mpr <| (((((W.a₁.finite_setOf_notMem_regularSubring.union
    W.a₂.finite_setOf_notMem_regularSubring).union W.a₃.finite_setOf_notMem_regularSubring).union
    W.a₄.finite_setOf_notMem_regularSubring).union W.a₆.finite_setOf_notMem_regularSubring).union
    hΔ).subset fun t ht ↦ ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
  by_contra! h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, h⟩ := h
  have : IsIntegral (regularSubring t) W :=
    isIntegral_of_exists_lift _ ⟨⟨_, h₁⟩, rfl⟩ ⟨⟨_, h₂⟩, rfl⟩ ⟨⟨_, h₃⟩, rfl⟩ ⟨⟨_, h₄⟩, rfl⟩
      ⟨⟨_, h₆⟩, rfl⟩
  have hΔ' : ((integralModel (regularSubring t) W).Δ : RatFunc K) = W.Δ := by
    simpa only [Algebra.algebraMap_ofSubring, Subring.subtype_apply] using
      integralModel_Δ_eq (regularSubring t) W
  refine ht ⟨this, ⟨?_⟩⟩
  rw [map_Δ, regularEval_apply, hΔ', isUnit_iff_ne_zero]
  exact h (hΔ' ▸ (integralModel (regularSubring t) W).Δ.property)

/-- **The j-invariant of a specialization.** If the integral model at `T = t` of an elliptic curve
`W` over `K(T)` specializes to an elliptic curve over `K`, the j-invariant of the specialization is
the value of `j(W)` at `t`. -/
theorem j_integralModel_map_regularEval {K : Type*} [Field K] (W : WeierstrassCurve (RatFunc K))
    [W.IsElliptic] {t : K} [IsIntegral (regularSubring t) W]
    [hW : ((integralModel (regularSubring t) W).map (regularEval t)).IsElliptic] :
    ((integralModel (regularSubring t) W).map (regularEval t)).j =
      RatFunc.eval (RingHom.id K) t W.j := by
  -- the integral model is itself elliptic: its discriminant is a unit of the local ring, since its
  -- value at `t` is the discriminant of the specialization
  have : (integralModel (regularSubring t) W).IsElliptic :=
    ⟨isUnit_iff_regularEval_ne_zero.mpr (by simpa only [map_Δ] using hW.isUnit.ne_zero)⟩
  rw [map_j, regularEval_apply]
  congr 1
  have h := map_j (integralModel (regularSubring t) W) (algebraMap (regularSubring t) (RatFunc K))
  simp only [Algebra.algebraMap_ofSubring, Subring.subtype_apply] at h
  rw [← h]
  congr 1
  exact baseChange_integralModel_eq (regularSubring t) W

end WeierstrassCurve
