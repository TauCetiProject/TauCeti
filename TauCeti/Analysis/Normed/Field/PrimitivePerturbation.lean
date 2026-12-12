/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Analysis.Normed.Field.AlgebraicRadius
public import TauCeti.Analysis.Normed.Field.IntermediateField

import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Analysis.Normed.Field.Ultra

/-!
# Temkin's primitive perturbation

Let `L` be a complete normed field, `K` a field with a `K`-algebra structure on `L`, and `M` an
algebraically closed ultrametric normed field containing `L` isometrically, for instance a
(completed) algebraic closure of `L` with its spectral norm. For `t ∈ L` write
`r_K(t) = TauCeti.algebraicRadius K t` for the distance in `M` from `t` to the elements algebraic
over `K`.

If `‖t' - t‖ < r_K(t)`, then `t` is transcendental over `K`, and sending `t` to `t'` preserves the
norm of every polynomial over `K` (`TauCeti.norm_aeval_eq_of_norm_sub_lt`), hence of every
rational function over `K`, a quotient of two polynomials. So it gives a
norm-preserving `K`-isomorphism `K(t) ≃ K(t')`, which extends to the closures of these fields in
`L`. The result is the *primitive perturbation*
`TauCeti.primitivePerturbation : closure K(t) ≃ₐ[K] closure K(t')`, the unique continuous
`K`-isomorphism sending `t` to `t'`. It moves every element by a small relative amount:
`‖φ(x) - x‖ ≤ ‖t' - t‖ / r_K(t) * ‖x‖`, so `‖φ(x) - x‖ < α ‖x‖` for nonzero `x` whenever
`‖t' - t‖ / r_K(t) < α`.

This is the one-generator case of Temkin's perturbation theorem, which compares topological
transcendence degrees of extensions of complete algebraically closed nonarchimedean fields. For
`t` algebraic over `K` the radius vanishes (`TauCeti.algebraicRadius_eq_zero_of_isAlgebraic`), so
no perturbation hypothesis can hold.

## Main declarations

* `TauCeti.primitivePerturbation`: the isomorphism `closure K(t) ≃ₐ[K] closure K(t')` sending `t`
  to `t'`.
* `TauCeti.norm_primitivePerturbation_apply`: it preserves norms.
* `TauCeti.norm_primitivePerturbation_apply_sub_lt`: `‖φ(x) - x‖ < α ‖x‖` for nonzero `x`.
* `TauCeti.primitivePerturbation_unique`: it is the only continuous `K`-isomorphism sending `t`
  to `t'`.
* `TauCeti.primitivePerturbation_symm`: its inverse is the primitive perturbation from `t'`
  to `t`.

## References

* M. Temkin, *Topological transcendence degree*, J. Algebra 568 (2021), Lemma 3.1.6 and
  §§3.1.1–3.1.3.
* M. Temkin, *Stable modification of relative curves*, J. Algebraic Geom. 19 (2010), Lemma 6.3.2.
-/

public section

noncomputable section

open Polynomial IntermediateField

namespace TauCeti

variable {K L M : Type*} [Field K] [NormedField L] [NormedField M] [IsUltrametricDist M]
  [IsAlgClosed M] [Algebra K L] [Algebra K M] [NormedAlgebra L M] [IsScalarTower K L M]
  {t t' : L}

omit [IsUltrametricDist M] [IsAlgClosed M] in
/-- The image in `M` of the value at `t` of a rational function `u` is the quotient of the values
of its numerator and denominator at the image of `t`. -/
private theorem algebraMap_algEquivOfTranscendental (ht : Transcendental K t) (u : RatFunc K) :
    algebraMap L M (RatFunc.algEquivOfTranscendental t ht u) =
      aeval (algebraMap L M t) u.num / aeval (algebraMap L M t) u.denom := by
  rw [RatFunc.algEquivOfTranscendental_apply, map_div₀, aeval_algebraMap_apply,
    aeval_algebraMap_apply]

section Estimates

variable (h : ‖t' - t‖ < algebraicRadius K (algebraMap L M t))
include h

omit [IsUltrametricDist M] [IsAlgClosed M] [Algebra K L] [IsScalarTower K L M] in
private theorem norm_algebraMap_sub_lt :
    ‖algebraMap L M t' - algebraMap L M t‖ < algebraicRadius K (algebraMap L M t) := by
  rwa [← map_sub, norm_algebraMap']

omit [IsUltrametricDist M] [IsAlgClosed M] [Algebra K L] [IsScalarTower K L M] in
private theorem algebraicRadius_pos : 0 < algebraicRadius K (algebraMap L M t) :=
  (norm_nonneg _).trans_lt h

omit [IsUltrametricDist M] [IsAlgClosed M] in
private theorem transcendental_left : Transcendental K t :=
  (transcendental_algebraMap_iff (algebraMap L M).injective).mp
    (transcendental_of_algebraicRadius_pos (algebraicRadius_pos h))

omit [IsAlgClosed M] in
private theorem transcendental_right : Transcendental K t' := by
  refine (transcendental_algebraMap_iff (algebraMap L M).injective).mp
    (transcendental_of_algebraicRadius_pos ?_)
  rw [algebraicRadius_eq_of_dist_lt (by rw [dist_eq_norm]; exact norm_algebraMap_sub_lt h)]
  exact algebraicRadius_pos h

/-- The perturbation `K(t) ≃ₐ[K] K(t')` sending `t` to `t'`, before passing to closures. -/
private def simplePerturbation : K⟮t⟯ ≃ₐ[K] K⟮t'⟯ :=
  (RatFunc.algEquivOfTranscendental t (transcendental_left h)).symm.trans
    (RatFunc.algEquivOfTranscendental t' (transcendental_right h))

omit [IsAlgClosed M] in
private theorem simplePerturbation_gen :
    simplePerturbation h (AdjoinSimple.gen K t) = AdjoinSimple.gen K t' :=
  Subtype.ext <| by simp [simplePerturbation, AdjoinSimple.coe_gen]

/-- The rational-function form of the perturbation estimates, computed in `M`. -/
private theorem norm_coe_simplePerturbation (x : K⟮t⟯) :
    ‖(simplePerturbation h x : L) - x‖ ≤
        ‖t' - t‖ / algebraicRadius K (algebraMap L M t) * ‖(x : L)‖ ∧
      ‖(simplePerturbation h x : L)‖ = ‖(x : L)‖ := by
  obtain ⟨u, rfl⟩ := (RatFunc.algEquivOfTranscendental t (transcendental_left h)).surjective x
  have hM := norm_algebraMap_sub_lt h
  have hden : aeval (algebraMap L M t) u.denom ≠ 0 := fun h0 ↦
    transcendental_of_algebraicRadius_pos (algebraicRadius_pos h) ⟨_, u.denom_ne_zero, h0⟩
  have key := IsUltrametricDist.norm_div_sub_div_le hden (norm_aeval_sub_aeval_le hM u.num)
    (norm_aeval_sub_aeval_le hM u.denom) (norm_aeval_eq_of_norm_sub_lt hM u.denom)
  have hn : ‖aeval (algebraMap L M t') u.num / aeval (algebraMap L M t') u.denom‖ =
      ‖aeval (algebraMap L M t) u.num / aeval (algebraMap L M t) u.denom‖ := by
    rw [norm_div, norm_div, norm_aeval_eq_of_norm_sub_lt hM u.num,
      norm_aeval_eq_of_norm_sub_lt hM u.denom]
  rw [← algebraMap_algEquivOfTranscendental (transcendental_right h),
    ← algebraMap_algEquivOfTranscendental (transcendental_left h)] at key hn
  simp only [← map_sub, norm_algebraMap'] at key hn
  simp only [simplePerturbation, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  exact ⟨key, hn⟩

private theorem norm_coe_simplePerturbation_apply (x : K⟮t⟯) :
    ‖(simplePerturbation h x : L)‖ = ‖(x : L)‖ :=
  (norm_coe_simplePerturbation h x).2

end Estimates

variable [CompleteSpace L]

/-- Temkin's *primitive perturbation*. Let `L` be a complete normed field, contained isometrically
in an algebraically closed ultrametric normed field `M`. If `t, t' ∈ L` satisfy
`‖t' - t‖ < r_K(t)`, where `r_K(t) = TauCeti.algebraicRadius K t` is computed in `M`, this is the
`K`-algebra isomorphism between the closures of `K(t)` and `K(t')` in `L` sending `t` to `t'`
(`TauCeti.primitivePerturbation_apply_inclusion_gen`). It preserves norms, and it is the unique
continuous such isomorphism (`TauCeti.primitivePerturbation_unique`). -/
def primitivePerturbation (h : ‖t' - t‖ < algebraicRadius K (algebraMap L M t)) :
    K⟮t⟯.topologicalClosure ≃ₐ[K] K⟮t'⟯.topologicalClosure :=
  (simplePerturbation h).extendTopologicalClosure (norm_coe_simplePerturbation_apply h)

variable (h : ‖t' - t‖ < algebraicRadius K (algebraMap L M t))

/-- The primitive perturbation sends `t` to `t'`. -/
@[simp]
theorem primitivePerturbation_apply_inclusion_gen :
    primitivePerturbation h (inclusion K⟮t⟯.le_topologicalClosure (AdjoinSimple.gen K t)) =
      inclusion K⟮t'⟯.le_topologicalClosure (AdjoinSimple.gen K t') := by
  rw [primitivePerturbation, AlgEquiv.extendTopologicalClosure_apply_inclusion,
    simplePerturbation_gen]

/-- The primitive perturbation preserves norms. -/
theorem norm_primitivePerturbation_apply (x : K⟮t⟯.topologicalClosure) :
    ‖(primitivePerturbation h x : L)‖ = ‖(x : L)‖ :=
  AlgEquiv.norm_extendTopologicalClosure_apply _ _ x

@[fun_prop]
theorem continuous_primitivePerturbation : Continuous (primitivePerturbation h) :=
  AlgEquiv.continuous_extendTopologicalClosure _ _

/-- The primitive perturbation moves every element `x` by at most `‖t' - t‖ / r_K(t)` times its
norm. -/
theorem norm_primitivePerturbation_apply_sub_le (x : K⟮t⟯.topologicalClosure) :
    ‖(primitivePerturbation h x : L) - x‖ ≤
      ‖t' - t‖ / algebraicRadius K (algebraMap L M t) * ‖(x : L)‖ := by
  refine K⟮t⟯.denseRange_inclusion_topologicalClosure.induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) fun a ↦ ?_
  rw [primitivePerturbation, AlgEquiv.extendTopologicalClosure_apply_inclusion]
  exact (norm_coe_simplePerturbation h a).1

/-- If `‖t' - t‖ / r_K(t) < α`, the primitive perturbation moves every nonzero `x` by less than
`α ‖x‖`. -/
theorem norm_primitivePerturbation_apply_sub_lt {α : ℝ}
    (hα : ‖t' - t‖ / algebraicRadius K (algebraMap L M t) < α) {x : K⟮t⟯.topologicalClosure}
    (hx : x ≠ 0) : ‖(primitivePerturbation h x : L) - x‖ < α * ‖(x : L)‖ :=
  (norm_primitivePerturbation_apply_sub_le h x).trans_lt <|
    mul_lt_mul_of_pos_right hα (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hx))

/-- The primitive perturbation is the only continuous `K`-algebra isomorphism between the closures
of `K(t)` and `K(t')` sending `t` to `t'`. -/
theorem primitivePerturbation_unique
    (g : K⟮t⟯.topologicalClosure ≃ₐ[K] K⟮t'⟯.topologicalClosure) (hg : Continuous g)
    (hgt : g (inclusion K⟮t⟯.le_topologicalClosure (AdjoinSimple.gen K t)) =
      inclusion K⟮t'⟯.le_topologicalClosure (AdjoinSimple.gen K t')) :
    primitivePerturbation h = g := by
  refine AlgEquiv.extendTopologicalClosure_unique _ _ g hg fun x ↦ ?_
  have : ((g : _ →ₐ[K] _).comp (inclusion K⟮t⟯.le_topologicalClosure)) =
      (inclusion K⟮t'⟯.le_topologicalClosure).comp (simplePerturbation h : K⟮t⟯ →ₐ[K] K⟮t'⟯) := by
    refine adjoin_algHom_ext K fun y hy ↦ ?_
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hgt.trans (congrArg _ (simplePerturbation_gen h)).symm
  exact congr($this x)

/-- The inverse of the primitive perturbation from `t` to `t'` is the primitive perturbation from
`t'` to `t`. -/
theorem primitivePerturbation_symm
    (h' : ‖t - t'‖ < algebraicRadius K (algebraMap L M t')) :
    (primitivePerturbation h).symm = primitivePerturbation h' := by
  refine (primitivePerturbation_unique h' _ ?_ ?_).symm
  · rw [primitivePerturbation, AlgEquiv.extendTopologicalClosure_symm]
    fun_prop
  · rw [AlgEquiv.symm_apply_eq]
    exact (primitivePerturbation_apply_inclusion_gen h).symm

/-- For `t' = t` the primitive perturbation is the identity. -/
@[simp]
theorem primitivePerturbation_self (h : ‖t - t‖ < algebraicRadius K (algebraMap L M t)) :
    primitivePerturbation h = AlgEquiv.refl :=
  primitivePerturbation_unique h _ continuous_id rfl

end TauCeti
