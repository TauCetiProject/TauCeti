/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.Analysis.Complex.AppellHumbert.Pullback

/-!
# Restriction of Appell–Humbert data to a subgroup

Let `D = (B, χ)` be an Appell–Humbert datum for a subgroup `M` of a complex normed space `V`
(`TauCeti.AppellHumbertData`), and let `L ≤ M`. Restricting the semicharacter to `L` gives a datum
`D.restrict h` for `L` with the same form (`TauCeti.AppellHumbertData.restrict`). Its Riemann form,
its twisted and normalised translations and its positivity are those of `D`, and every theta
function of `D` is a theta function of `D.restrict h`
(`TauCeti.AppellHumbertData.thetaSpace_le_thetaSpace_restrict`): the functional equation is asked
for fewer periods. The restriction of the datum of a canonical multiplier is the datum of the
canonical multiplier for `L` (`TauCeti.AppellHumbertData.restrict_ofCanonicalSemichar`).

## Main definitions

* `TauCeti.AppellHumbertData.restrict`: the restriction of a datum for `M` to a subgroup `L ≤ M`.

## Main results

* `TauCeti.AppellHumbertData.thetaSpace_le_thetaSpace_restrict`: theta functions of `D` are theta
  functions of the restriction of `D`.
* `TauCeti.AppellHumbertData.isPositive_restrict_iff`: the restriction is positive if and only if
  `D` is.

## References

* Compare `New.ThetaTori.PeriodMap.isAppellHumbert_of_le` (`Lib/Shimura/ThetaModuli/PELThetaTori`,
  in the folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  Appell–Humbert data on the sublattices of a lattice.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 2.
-/

public section

open Complex
open scoped Real

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L M : Submodule ℤ V}
  (D : AppellHumbertData M) (h : L ≤ M)

/-- The **restriction** of an Appell–Humbert datum `(B, χ)` for `M` to a subgroup `L ≤ M`: the same
form `B`, with the semicharacter `χ` restricted to `L`. -/
def restrict : AppellHumbertData L where
  form := D.form
  re_form_comm := D.re_form_comm
  semichar l := D.semichar (Submodule.inclusion h l)
  semichar_add_eq_circleExp_mul_mul l m := by
    rw [map_add, D.semichar_add_eq_circleExp_mul_mul, Submodule.coe_inclusion,
      Submodule.coe_inclusion]

/-- The form of the restriction of `D` is the form of `D`. -/
@[simp]
theorem form_restrict : (D.restrict h).form = D.form := (rfl)

/-- The semicharacter of the restriction of `D` is the restriction of the semicharacter of `D`. -/
@[simp]
theorem semichar_restrict_apply (l : L) :
    (D.restrict h).semichar l = D.semichar (Submodule.inclusion h l) := (rfl)

/-- Restriction to a subgroup is pullback along the identity map of the ambient space. -/
theorem restrict_eq_pullback : D.restrict h = D.pullback (ContinuousLinearMap.id ℂ V) (by
    intro x hx
    rw [ContinuousLinearMap.id_apply]
    exact h hx) := by
  apply AppellHumbertData.ext
  · simp only [form_restrict, form_pullback, ContinuousLinearMap.pullbackForm_id]
  · funext l
    simp only [semichar_restrict_apply, semichar_pullback, ContinuousLinearMap.id_apply]
    exact congrArg D.semichar (Subtype.ext (Submodule.coe_inclusion h l))

/-- Restricting a datum to its own subgroup does nothing. -/
@[simp]
theorem restrict_self : D.restrict le_rfl = D :=
  AppellHumbertData.ext (D.form_restrict le_rfl)
    (funext fun l ↦ congrArg D.semichar (Subtype.ext (by simp)))

/-- Restriction in two steps is restriction to the smaller subgroup. -/
@[simp]
theorem restrict_restrict {K : Submodule ℤ V} (h' : K ≤ L) :
    (D.restrict h).restrict h' = D.restrict (h'.trans h) :=
  AppellHumbertData.ext (by simp) (funext fun l ↦ congrArg D.semichar (Subtype.ext (by simp)))

/-- The restriction of the datum of the canonical multiplier `χ_b` of a form `B`
(`TauCeti.AppellHumbertData.ofCanonicalSemichar`) is the datum of the canonical multiplier for
the smaller subgroup. -/
theorem restrict_ofCanonicalSemichar (B : V →L[ℝ] V →L[ℂ] ℂ)
    (hB : ∀ u v, (B u v).re = (B v u).re) (b : V →L[ℂ] V)
    (hadj : ∀ u w, (B w (b u) - B (b u) w).im / (2 * π) + (B (b w) u - B u (b w)).im / (2 * π) =
      (B w u - B u w).im / (2 * π))
    (hint : ∀ l m : M, ∃ k : ℤ, (B m (b l) - B (b l) m).im / (2 * π) = k) :
    (ofCanonicalSemichar B hB b hadj hint).restrict h =
      ofCanonicalSemichar B hB b hadj fun l m ↦ hint ⟨l, h l.property⟩ ⟨m, h m.property⟩ :=
  AppellHumbertData.ext (by simp) (funext fun l ↦ by simp)

/-- The Riemann form of the restriction of `D` is the Riemann form of `D`. -/
@[simp]
theorem riemannForm_restrict : (D.restrict h).riemannForm = D.riemannForm := by
  rw [riemannForm_eq_form_riemannForm, form_restrict, riemannForm_eq_form_riemannForm]

/-- The factor of automorphy of the restriction of `D` is that of `D`, at the periods in `L`. -/
@[simp]
theorem factor_restrict (l : L) (z : V) :
    (D.restrict h).factor l z = D.factor (Submodule.inclusion h l) z := by
  simp [factor_def]

/-- The twisted translations of the restriction of `D` are those of `D`. -/
@[simp]
theorem twistedTranslate_restrict (a : V) :
    (D.restrict h).twistedTranslate a = D.twistedTranslate a := by
  ext f z
  simp

/-- The normalised translations of the restriction of `D` are those of `D`. -/
@[simp]
theorem normalizedTranslate_restrict (b : V →L[ℂ] V) (a : V) :
    (D.restrict h).normalizedTranslate b a = D.normalizedTranslate b a := by
  ext f z
  simp

/-- **Theta functions restrict**: a theta function of a datum `D` for `M` is a theta function of
the restriction of `D` to a subgroup `L ≤ M`. -/
theorem thetaSpace_le_thetaSpace_restrict : D.thetaSpace ≤ (D.restrict h).thetaSpace :=
  fun _ hf ↦ (mem_thetaSpace_iff _).mpr ⟨differentiable_of_mem_thetaSpace hf, fun l z ↦ by
    rw [factor_restrict, ← apply_add_of_mem_thetaSpace hf, Submodule.coe_inclusion]⟩

variable {D} in
/-- The restriction of `D` to a subgroup has positive Riemann form if and only if `D` has. -/
@[simp]
theorem isPositive_restrict_iff : (D.restrict h).IsPositive ↔ D.IsPositive := by
  simp [isPositive_iff]

end TauCeti.AppellHumbertData
