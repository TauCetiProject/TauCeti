/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.Geometry.Hodge.WeightOne.ComplexTorus

/-!
# Riemann forms of complex tori from Appell–Humbert data

An Appell–Humbert datum `D` for a full lattice `Λ` in a complex vector space `E` has a real
alternating form on `E`, which is integral on `Λ` and invariant under multiplication by `i`. If `D`
is positive, its restriction to `Λ` is therefore a Riemann form of the complex torus `E / Λ`. In
geometric terms, the first Chern class of a positive line bundle on `E / Λ` is a Riemann form.

## Main results

* `TauCeti.ComplexTorus.exists_isRiemannForm_of_isPositive`: the form of a positive Appell–Humbert
  datum is the real extension of a Riemann form of the torus.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 2.2, 4.1, for line bundles on
  complex tori, the Appell–Humbert theorem and positivity.
-/

public section

namespace TauCeti.ComplexTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- **A positive Appell–Humbert datum gives a Riemann form**: if `D` is a positive Appell–Humbert
datum for the lattice `Λ`, its Riemann form is the real extension of an integral form on `Λ`, which
is a Riemann form for the complex torus `E / Λ`. -/
theorem exists_isRiemannForm_of_isPositive {D : AppellHumbertData Λ} (hD : D.IsPositive) :
    ∃ B : LinearMap.BilinForm ℤ Λ,
      (almostComplexStructure Λ).IsRiemannForm B ∧ realForm Λ B = D.riemannForm := by
  -- The Riemann form of `D` is integral on `Λ`, hence the real extension of an integral form.
  let B : LinearMap.BilinForm ℤ Λ :=
    (D.riemannForm.dualSubmoduleToDual Λ).comp (Submodule.inclusion D.le_dualSubmodule)
  have hB (x y : Λ) : (B x y : ℝ) = D.riemannForm x y := by
    simpa [B] using
      D.riemannForm.dualSubmodulePairing_spec (Submodule.inclusion D.le_dualSubmodule x) y
  have hreal : realForm Λ B = D.riemannForm :=
    LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ)) fun x hx ↦
      LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ)) fun y hy ↦
        (realForm_coe Λ B ⟨x, hx⟩ ⟨y, hy⟩).trans (hB ⟨x, hx⟩ ⟨y, hy⟩)
  refine ⟨B, (isRiemannForm_iff Λ B).2 ⟨fun x ↦ ?_, fun v w ↦ ?_, fun v hv ↦ ?_⟩, hreal⟩
  · exact_mod_cast (hB x x).trans (D.riemannForm_self x)
  · have h := D.form.riemannForm_I_smul_comm D.re_form_comm v (Complex.I • w)
    rw [← D.riemannForm_eq_form_riemannForm] at h
    rw [hreal, h, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply,
      ← D.riemannForm_swap]
  · rw [hreal]
    exact hD.pos hv

end TauCeti.ComplexTorus
