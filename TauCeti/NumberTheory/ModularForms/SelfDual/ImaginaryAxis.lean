/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SelfDual
public import TauCeti.NumberTheory.ModularForms.ResToImagAxis

/-!
# Self-duality on the imaginary axis

A modular form is fixed by reflection and conjugation exactly when its restriction to
the positive imaginary axis is real. Analytic uniqueness gives the criterion at every level.

## Provenance

Ramin Takloo-Bighash and Xiangmiao Yin proved the imaginary-axis criterion using their
reflection formula from [AINTLIB #5216](https://github.com/CBirkbeck/AINTLIB/pull/5216).
On the positive imaginary axis it gives the complex conjugate of the value of the form.
We apply the identity theorem to the self-duality predicate from
[Tau Ceti #53242](https://github.com/TauCetiProject/TauCeti/pull/53242).
-/

public section

open UpperHalfPlane Complex Filter Topology
open scoped ModularForm MatrixGroups Manifold ComplexConjugate

namespace UpperHalfPlane

/-- Holomorphic functions on the upper half-plane are determined by their restriction to the
positive imaginary axis. -/
theorem eq_of_resToImagAxis_eq {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (h : resToImagAxis f = resToImagAxis g) : f = g := by
  let axis (t : Set.Ioi (0 : ℝ)) : ℍ :=
    ⟨I * (t : ℝ), by simpa using (show 0 < (t : ℝ) from t.property)⟩
  have hcont : Continuous axis := continuous_induced_rng.mpr (by dsimp [axis]; fun_prop)
  have hinj : Function.Injective axis := fun _ _ he ↦
    Subtype.ext (by simpa [axis, im] using congrArg im he)
  let one : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have ht : Tendsto axis (𝓝[≠] one) (𝓝[≠] (axis one)) :=
    hcont.continuousWithinAt.tendsto_nhdsWithin fun _ ht ↦ hinj.ne ht
  refine sub_eq_zero.mp (eq_zero_of_frequently (hf.sub hg) (ht.frequently ?_))
  apply (Eventually.of_forall fun t ↦ ?_).frequently
  exact sub_eq_zero.mpr (by simpa [axis, resToImagAxis_of_pos _ t.property] using congrFun h t)

end UpperHalfPlane

/-- A modular form is self-dual exactly when it takes real values on the positive imaginary axis. -/
theorem ModularFormClass.isSelfDual_iff_realOnImagAxis {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (f : F) :
    ModularFormClass.IsSelfDual f ↔ RealOnImagAxis f := by
  have hres (t : ℝ) :
      resToImagAxis (ModularForm.translate f J) t = conj (resToImagAxis f t) := by
    rw [ModularForm.coe_translate, resToImagAxis_slash_J]
  rw [ModularFormClass.isSelfDual_iff_translate_eq]
  constructor
  · intro hf t _
    exact Complex.conj_eq_iff_im.mp ((hres t).symm.trans
      (congrArg (fun g : ℍ → ℂ ↦ resToImagAxis g t) hf))
  · intro hr
    apply eq_of_resToImagAxis_eq (ModularFormClass.holo (ModularForm.translate f J))
      (ModularFormClass.holo f)
    funext t
    rw [hres]
    by_cases ht : 0 < t
    · exact Complex.conj_eq_iff_im.mpr (hr t ht)
    · simp [resToImagAxis_of_nonpos _ (not_lt.mp ht)]
