/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Comap
public import TauCeti.Analysis.Complex.LatticeFactor.AlternatingForm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Complex.ContinuousLog.SimplyConnected

/-!
# The alternating form of a pulled-back factor of automorphy

Let `L ⊆ V` and `L' ⊆ V'` be subgroups of real normed spaces, let `f : L → L'` be a homomorphism
and let `F : V → V'` be a continuous map with `F (z + l) = F z + f l`, for instance a linear map
that restricts to `f`. For a continuous factor of automorphy `J` of `L'` with alternating form `E`,
the pulled-back factor `(l, z) ↦ J (f l) (F z)` has the alternating form `(l, m) ↦ E (f l) (f m)`.

## Main results

* `TauCeti.AutomorphicBundles.AutomorphyFactor.continuous_comapTranslation`: the pull-back of a
  continuous factor is continuous.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.alternatingForm_comapTranslation`: the form of the
  pull-back is the pull-back of the form.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1.
-/

public section

open Complex Multiplicative
open scoped Real

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

/-- The pull-back of a continuous factor of automorphy along a continuous map is continuous. -/
theorem continuous_comapTranslation {R V V' : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [TopologicalSpace V] [AddCommMonoid V'] [Module R V'] [TopologicalSpace V']
    {L : Submodule R V} {L' : Submodule R V'} {J : AutomorphyFactor (Multiplicative L') V' ℂˣ}
    (hJ : ∀ g, Continuous fun z ↦ (J g z : ℂ)) {f : L →+ L'} {F : V → V'} (hFc : Continuous F)
    (hF : ∀ (l : L) (z : V), F (z + l) = F z + f l) (g : Multiplicative L) :
    Continuous fun z ↦ (J.comapTranslation f F hF g z : ℂ) := by
  obtain ⟨l, rfl⟩ := ofAdd.surjective g
  simpa [Function.comp_def] using (hJ (ofAdd (f l))).comp hFc

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {L : Submodule ℤ V} {L' : Submodule ℤ V'}
  {J : AutomorphyFactor (Multiplicative L') V' ℂˣ}

/-- **The alternating form of a pull-back** is the pull-back of the alternating form. -/
theorem alternatingForm_comapTranslation (hJ : ∀ g, Continuous fun z ↦ (J g z : ℂ))
    {f : L →ₗ[ℤ] L'} {F : V → V'} (hFc : Continuous F)
    (hF : ∀ (l : L) (z : V), F (z + l) = F z + f.toAddMonoidHom l) :
    (J.comapTranslation f.toAddMonoidHom F hF).alternatingForm
        (continuous_comapTranslation hJ hFc hF) =
      (J.alternatingForm hJ).compl₁₂ f f := by
  have hJF := continuous_comapTranslation hJ hFc hF
  ext l m
  obtain ⟨a, ha, haJ⟩ := (hJ (ofAdd (f l))).exists_continuous_exp_two_pi_mul_I_eq
    fun _ ↦ Units.ne_zero _
  obtain ⟨b, hb, hbJ⟩ := (hJ (ofAdd (f m))).exists_continuous_exp_two_pi_mul_I_eq
    fun _ ↦ Units.ne_zero _
  -- Logarithms of `J` composed with `F` are logarithms of the pull-back.
  have h : ((J.comapTranslation f.toAddMonoidHom F hF).alternatingForm hJF l m : ℂ) =
      (b (F (0 + l)) - b (F 0)) - (a (F (0 + m)) - a (F 0)) :=
    coe_alternatingForm_eq hJF (f := fun z ↦ a (F z)) (g := fun z ↦ b (F z)) (ha.comp hFc)
      (hb.comp hFc)
      (fun z ↦ by rw [comapTranslation_apply_ofAdd]; exact haJ (F z))
      (fun z ↦ by rw [comapTranslation_apply_ofAdd]; exact hbJ (F z)) 0
  have hl : F (0 + l) = F 0 + f l := hF l 0
  have hm : F (0 + m) = F 0 + f m := hF m 0
  have h₂ : ((J.comapTranslation f.toAddMonoidHom F hF).alternatingForm hJF l m : ℂ) =
      J.alternatingForm hJ (f l) (f m) := by
    rw [h, coe_alternatingForm_eq hJ ha hb haJ hbJ (F 0), hl, hm]
  rw [LinearMap.compl₁₂_apply]
  exact_mod_cast h₂

end TauCeti.AutomorphicBundles.AutomorphyFactor
