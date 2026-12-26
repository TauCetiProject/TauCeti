/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.GeneratorPerturbation

/-!
# Temkin's primitive perturbation

Let `L` be a complete normed field, `K` a field with a `K`-algebra structure on `L`, and `M` an
algebraically closed ultrametric normed field containing `L` isometrically, for instance a
(completed) algebraic closure of `L` with its spectral norm. For `t ∈ L` write
`r_K(t) = TauCeti.algebraicRadius K t` for the distance in `M` from `t` to the elements algebraic
over `K`.

If `‖t' - t‖ < r_K(t)`, the *primitive perturbation*
`TauCeti.primitivePerturbation : closure K(t) ≃ₐ[K] closure K(t')` is the unique continuous
`K`-isomorphism sending `t` to `t'`. It preserves norms, and it moves every element by a small
relative amount: `‖φ(x) - x‖ ≤ ‖t' - t‖ / r_K(t) * ‖x‖`, so `‖φ(x) - x‖ < α ‖x‖` for nonzero `x`
whenever `‖t' - t‖ / r_K(t) < α`.

This is `TauCeti.generatorPerturbation` for the family with the one member `t`. For `t` algebraic
over `K` the radius vanishes (`TauCeti.algebraicRadius_eq_zero_of_isAlgebraic`), so no perturbation
hypothesis can hold.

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

open IntermediateField

namespace TauCeti

variable {K L M : Type*} [Field K] [NormedField L] [NormedField M] [IsUltrametricDist M]
  [IsAlgClosed M] [Algebra K L] [Algebra K M] [NormedAlgebra L M] [IsScalarTower K L M]
  {t t' : L}

omit [IsUltrametricDist M] [IsAlgClosed M] in
/-- The hypothesis of `TauCeti.generatorPerturbation` for the families with one member. -/
private theorem norm_sub_lt_algebraicRadius_adjoin
    (h : ‖t' - t‖ < algebraicRadius K (algebraMap L M t)) (i : Unit) :
    ‖t' - t‖ < algebraicRadius (adjoin K ((fun _ : Unit ↦ t) '' {i}ᶜ)) (algebraMap L M t) := by
  rwa [algebraicRadius_adjoin_image_compl_of_subsingleton]

private theorem topologicalClosure_adjoin_simple (t : L) :
    K⟮t⟯.topologicalClosure = (adjoin K (Set.range fun _ : Unit ↦ t)).topologicalClosure := by
  rw [Set.range_const]

variable [CompleteSpace L]

/-- Temkin's *primitive perturbation*. Let `L` be a complete normed field, contained isometrically
in an algebraically closed ultrametric normed field `M`. If `t, t' ∈ L` satisfy
`‖t' - t‖ < r_K(t)`, where `r_K(t) = TauCeti.algebraicRadius K t` is computed in `M`, this is the
`K`-algebra isomorphism between the closures of `K(t)` and `K(t')` in `L` sending `t` to `t'`
(`TauCeti.primitivePerturbation_apply_inclusion_gen`). It preserves norms, and it is the unique
continuous such isomorphism (`TauCeti.primitivePerturbation_unique`). -/
def primitivePerturbation (h : ‖t' - t‖ < algebraicRadius K (algebraMap L M t)) :
    K⟮t⟯.topologicalClosure ≃ₐ[K] K⟮t'⟯.topologicalClosure :=
  (equivOfEq (topologicalClosure_adjoin_simple t)).trans <|
    (generatorPerturbation (norm_sub_lt_algebraicRadius_adjoin h)).trans
      (equivOfEq (topologicalClosure_adjoin_simple t').symm)

variable (h : ‖t' - t‖ < algebraicRadius K (algebraMap L M t))

private theorem coe_primitivePerturbation (x : K⟮t⟯.topologicalClosure) :
    (primitivePerturbation h x : L) =
      generatorPerturbation (norm_sub_lt_algebraicRadius_adjoin h)
        (equivOfEq (topologicalClosure_adjoin_simple t) x) := by
  simp [primitivePerturbation]

/-- The primitive perturbation sends `t` to `t'`. -/
@[simp]
theorem primitivePerturbation_apply_inclusion_gen :
    primitivePerturbation h (inclusion K⟮t⟯.le_topologicalClosure (AdjoinSimple.gen K t)) =
      inclusion K⟮t'⟯.le_topologicalClosure (AdjoinSimple.gen K t') := by
  refine Subtype.ext ((coe_primitivePerturbation h _).trans ?_)
  exact congrArg Subtype.val
    (generatorPerturbation_apply_inclusion_gen (norm_sub_lt_algebraicRadius_adjoin h) ())

/-- The primitive perturbation preserves norms. -/
theorem norm_primitivePerturbation_apply (x : K⟮t⟯.topologicalClosure) :
    ‖(primitivePerturbation h x : L)‖ = ‖(x : L)‖ := by
  rw [coe_primitivePerturbation, norm_generatorPerturbation_apply, equivOfEq_apply]

@[fun_prop]
theorem continuous_primitivePerturbation : Continuous (primitivePerturbation h) :=
  (continuous_equivOfEq _ (topologicalClosure_adjoin_simple t').symm).comp <|
    (continuous_generatorPerturbation (norm_sub_lt_algebraicRadius_adjoin h)).comp
      (continuous_equivOfEq _ (topologicalClosure_adjoin_simple t))

/-- If `‖t' - t‖ / r_K(t) < α`, the primitive perturbation moves every nonzero `x` by less than
`α ‖x‖`. -/
theorem norm_primitivePerturbation_apply_sub_lt {α : ℝ}
    (hα : ‖t' - t‖ / algebraicRadius K (algebraMap L M t) < α) {x : K⟮t⟯.topologicalClosure}
    (hx : x ≠ 0) : ‖(primitivePerturbation h x : L) - x‖ < α * ‖(x : L)‖ := by
  have key := norm_generatorPerturbation_apply_sub_lt (norm_sub_lt_algebraicRadius_adjoin h)
    ((div_nonneg (norm_nonneg _) algebraicRadius_nonneg).trans_lt hα)
    (fun i ↦ by
      rw [algebraicRadius_adjoin_image_compl_of_subsingleton]
      exact (div_lt_iff₀ ((norm_nonneg _).trans_lt h)).mp hα)
    ((map_ne_zero (equivOfEq (topologicalClosure_adjoin_simple t))).mpr hx)
  rwa [← coe_primitivePerturbation, equivOfEq_apply] at key

/-- The primitive perturbation moves every element `x` by at most `‖t' - t‖ / r_K(t)` times its
norm. -/
theorem norm_primitivePerturbation_apply_sub_le (x : K⟮t⟯.topologicalClosure) :
    ‖(primitivePerturbation h x : L) - x‖ ≤
      ‖t' - t‖ / algebraicRadius K (algebraMap L M t) * ‖(x : L)‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx0 : 0 < ‖(x : L)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hx)
  rw [← div_le_iff₀ hx0]
  exact le_of_forall_gt fun α hα ↦
    (div_lt_iff₀ hx0).mpr (norm_primitivePerturbation_apply_sub_lt h hα hx)

/-- The primitive perturbation is the only continuous `K`-algebra isomorphism between the closures
of `K(t)` and `K(t')` sending `t` to `t'`. -/
theorem primitivePerturbation_unique
    (g : K⟮t⟯.topologicalClosure ≃ₐ[K] K⟮t'⟯.topologicalClosure) (hg : Continuous g)
    (hgt : g (inclusion K⟮t⟯.le_topologicalClosure (AdjoinSimple.gen K t)) =
      inclusion K⟮t'⟯.le_topologicalClosure (AdjoinSimple.gen K t')) :
    primitivePerturbation h = g := by
  have key := generatorPerturbation_unique (norm_sub_lt_algebraicRadius_adjoin h)
    ((equivOfEq (topologicalClosure_adjoin_simple t).symm).trans <|
      g.trans (equivOfEq (topologicalClosure_adjoin_simple t')))
    ((continuous_equivOfEq _ (topologicalClosure_adjoin_simple t')).comp <|
      hg.comp (continuous_equivOfEq _ (topologicalClosure_adjoin_simple t).symm))
    fun _ ↦ congrArg (equivOfEq (topologicalClosure_adjoin_simple t')) hgt
  ext x
  rw [coe_primitivePerturbation, key]
  simp

/-- The inverse of the primitive perturbation from `t` to `t'` is the primitive perturbation from
`t'` to `t`. -/
theorem primitivePerturbation_symm
    (h' : ‖t - t'‖ < algebraicRadius K (algebraMap L M t')) :
    (primitivePerturbation h).symm = primitivePerturbation h' := by
  rw [primitivePerturbation, primitivePerturbation,
    ← generatorPerturbation_symm (norm_sub_lt_algebraicRadius_adjoin h)]
  rfl

/-- For `t' = t` the primitive perturbation is the identity. -/
@[simp]
theorem primitivePerturbation_self (h : ‖t - t‖ < algebraicRadius K (algebraMap L M t)) :
    primitivePerturbation h = AlgEquiv.refl :=
  primitivePerturbation_unique h _ continuous_id rfl

end TauCeti
