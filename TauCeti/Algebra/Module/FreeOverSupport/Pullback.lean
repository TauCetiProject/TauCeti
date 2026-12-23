/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.FreeOverSupport.Superfluous
import Mathlib.Algebra.Module.Projective
import TauCeti.RingTheory.Flat.Ideal

/-!
# Freeness of fibre products over their supports

For surjections `M₁ → M ← M₂` of modules free of the same rank over their scheme-theoretic
supports, the fibre product is free of that rank over its support if and only if
`Ann M = Ann M₁ + Ann M₂`, provided the target annihilator lies in the Jacobson radical.
This generalizes the local-ring criterion in `Module.isFreeOverSupport_pullback_iff_annihilator_le`.
The proof lifts a presentation of the target and uses superfluous kernels to show the lifts
are surjective.

## References

* C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and mod p
  cohomology for GL2*, Invent. Math. 234 (2023), 1–128, Lemma 8.3.8.
-/

public section

open Submodule LinearMap

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M}

/-- The pullback freeness criterion of Breuil–Herzig–Hu–Morra–Schraen, Lemma 8.3.8.
For surjections between modules free of the same rank over their supports, with common
target annihilator contained in the Jacobson radical, the fibre product is free of the same rank
over its support exactly when that annihilator is contained in the sum of the factor
annihilators. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_le_of_le_jacobson
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hI : annihilator R M ≤ Ring.jacobson R) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M ≤ annihilator R M₁ ⊔ annihilator R M₂ := by
  constructor
  · intro hP
    obtain ⟨p, hp⟩ := hP.exists_span_eq_top
    exact annihilator_le_sup_of_span_pullback_eq_top h₁ h₂ hf hp
  · intro hann
    obtain ⟨c, hc⟩ := hM.exists_surjective
    obtain ⟨a, ha⟩ := Module.projective_lifting_property f c hf
    obtain ⟨b, hb⟩ := Module.projective_lifting_property g c hg
    obtain ⟨u, hu⟩ := h₁.exists_span_eq_top
    obtain ⟨w, hw⟩ := h₂.exists_span_eq_top
    have ha' := (hM.isSuperfluous_ker hu hf hI).surjective_of_surjective_comp (ha.symm ▸ hc)
    have hb' := (hM.isSuperfluous_ker hw hg hI).surjective_of_surjective_comp (hb.symm ▸ hc)
    have h := ha.trans hb.symm
    have hs : Function.Surjective (f.pullbackLift g a b h) := by
      rw [surjective_pullbackLift_iff h ha' hb',
        (isFreeOverSupport_iff_ker_eq_annihilator_smul_top (hf.comp ha')).mp hM,
        (isFreeOverSupport_iff_ker_eq_annihilator_smul_top ha').mp h₁,
        (isFreeOverSupport_iff_ker_eq_annihilator_smul_top hb').mp h₂, ← Submodule.sup_smul]
      exact Submodule.smul_mono_left hann
    apply (isFreeOverSupport_iff_ker_eq_annihilator_smul_top hs).mpr
    rw [ker_pullbackLift, (isFreeOverSupport_iff_ker_eq_annihilator_smul_top ha').mp h₁,
      (isFreeOverSupport_iff_ker_eq_annihilator_smul_top hb').mp h₂,
      LinearMap.annihilator_pullback hf hg, Module.Flat.inf_smul_top]

/-- Under the same Jacobson radical hypothesis, freeness over the support of
the pullback is characterized by equality of the target annihilator and the sum of the two
factor annihilators. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_eq_of_le_jacobson
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hI : annihilator R M ≤ Ring.jacobson R) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M = annihilator R M₁ ⊔ annihilator R M₂ := by
  rw [h₁.pullback_iff_annihilator_le_of_le_jacobson h₂ hM hf hg hI]
  exact ⟨fun h ↦ le_antisymm h (sup_le (f.annihilator_le_of_surjective hf)
    (g.annihilator_le_of_surjective hg)), fun h ↦ h.le⟩

end Module
