/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.FreeOverSupport.Superfluous
public import TauCeti.Algebra.Module.Pullback
import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.RingTheory.Flat.Ideal
import TauCeti.RingTheory.Ideal.Operations

/-!
# Freeness of fibre products over their supports

For surjections `M₁ → M ← M₂` of modules free of the same rank over their scheme-theoretic
supports over a local ring `R`, with `M` nonzero, the fibre product is free of that rank over
its support if and only if `Ann M = Ann M₁ + Ann M₂`. This is the gluing criterion used to
establish freeness of patched modules associated to unions of weight components.

The proof uses the kernel of a presentation by the specified number of generators and the
fact that a surjection between modules of the same support-rank has superfluous kernel when
the target annihilator lies in the Jacobson radical. The criterion holds for positive rank under
this radical containment; in a local ring the nonzero target ensures both conditions.
In particular no Noetherian hypothesis is needed.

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

/-- With compatible surjective presentations of rank `r > 0`, surjectivity of the induced
map to the fibre product is equivalent to the annihilator sum condition. -/
private theorem surjective_pullbackLift_iff_annihilator_le (hr : 0 < r)
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f)
    {a : (Fin r → R) →ₗ[R] M₁} {b : (Fin r → R) →ₗ[R] M₂}
    (h : f.comp a = g.comp b) (ha : Function.Surjective a) (hb : Function.Surjective b) :
    Function.Surjective (f.pullbackLift g a b h) ↔
      annihilator R M ≤ annihilator R M₁ ⊔ annihilator R M₂ := by
  classical
  rw [LinearMap.surjective_pullbackLift_iff h ha hb,
    (isFreeOverSupport_iff_ker_eq_annihilator_smul_top (hf.comp ha)).mp hM,
    (isFreeOverSupport_iff_ker_eq_annihilator_smul_top ha).mp h₁,
    (isFreeOverSupport_iff_ker_eq_annihilator_smul_top hb).mp h₂, ← Submodule.sup_smul]
  refine ⟨fun hle x hx ↦ ?_, Submodule.smul_mono_left⟩
  let i : Fin r := ⟨0, hr⟩
  have hx' : x • (1 : Fin r → R) ∈ annihilator R M •
      (⊤ : Submodule R (Fin r → R)) := Submodule.smul_mem_smul hx Submodule.mem_top
  simpa using (LinearMap.proj i).apply_mem_of_mem_smul_top (hle hx')

/-- The pullback freeness criterion of Breuil–Herzig–Hu–Morra–Schraen, Lemma 8.3.8.
For surjections between modules free of the same positive rank over their supports, with common
target annihilator contained in the Jacobson radical, the fibre product is free of the same rank
over its support exactly when that annihilator is contained in the sum of the factor
annihilators. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_le_of_le_jacobson
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hr : 0 < r) (hI : annihilator R M ≤ Ring.jacobson R) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M ≤ annihilator R M₁ ⊔ annihilator R M₂ := by
  classical
  constructor
  · intro hP
    obtain ⟨c, hc⟩ := hP.exists_surjective
    let a := (f.pullbackFst g).comp c
    let b := (f.pullbackSnd g).comp c
    have h : f.comp a = g.comp b := by
      simp only [a, b, ← comp_assoc, f.pullback_comm_sq]
    have he : f.pullbackLift g a b h = c := by apply pullback_hom_ext <;> simp [a, b]
    exact (surjective_pullbackLift_iff_annihilator_le hr h₁ h₂ hM hf h
      ((f.surjective_pullbackFst g hg).comp hc) ((f.surjective_pullbackSnd g hf).comp hc)).mp
        (he ▸ hc)
  · intro hann
    obtain ⟨c, hc⟩ := hM.exists_surjective
    obtain ⟨a, ha⟩ := Module.projective_lifting_property f c hf
    obtain ⟨b, hb⟩ := Module.projective_lifting_property g c hg
    obtain ⟨a₀, ha₀⟩ := h₁.exists_surjective
    obtain ⟨b₀, hb₀⟩ := h₂.exists_surjective
    have ha' := (hM.isSuperfluous_ker ha₀ hf hI).surjective_of_surjective_comp (ha.symm ▸ hc)
    have hb' := (hM.isSuperfluous_ker hb₀ hg hI).surjective_of_surjective_comp (hb.symm ▸ hc)
    have h := ha.trans hb.symm
    have hs := (surjective_pullbackLift_iff_annihilator_le hr h₁ h₂ hM hf h ha' hb').mpr hann
    apply (isFreeOverSupport_iff_ker_eq_annihilator_smul_top hs).mpr
    rw [ker_pullbackLift, (isFreeOverSupport_iff_ker_eq_annihilator_smul_top ha').mp h₁,
      (isFreeOverSupport_iff_ker_eq_annihilator_smul_top hb').mp h₂,
      LinearMap.annihilator_pullback f g hf hg, Module.Flat.inf_smul_top]

/-- Under the same positive-rank and Jacobson radical hypotheses, freeness over the support of
the pullback is characterized by equality of the target annihilator and the sum of the two
factor annihilators. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_eq_of_le_jacobson
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hr : 0 < r) (hI : annihilator R M ≤ Ring.jacobson R) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M = annihilator R M₁ ⊔ annihilator R M₂ := by
  rw [h₁.pullback_iff_annihilator_le_of_le_jacobson h₂ hM hf hg hr hI]
  exact ⟨fun h ↦ le_antisymm h (sup_le (f.annihilator_le_of_surjective hf)
    (g.annihilator_le_of_surjective hg)), fun h ↦ h.le⟩

/-- Over a local ring with nonzero common target, the annihilator containment criterion for
freeness of the fibre product over its support. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_le [IsLocalRing R] [Nontrivial M]
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M ≤ annihilator R M₁ ⊔ annihilator R M₂ := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr ↦ not_subsingleton M (hr ▸ hM).subsingleton
  have hI : annihilator R M ≤ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsLocalRing.le_maximalIdeal (fun h ↦ not_subsingleton M (annihilator_eq_top_iff.mp h))
  exact h₁.pullback_iff_annihilator_le_of_le_jacobson h₂ hM hf hg hr hI

/-- Over a local ring with nonzero common target, the annihilator equality criterion for
freeness of the fibre product over its support. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_eq [IsLocalRing R] [Nontrivial M]
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M = annihilator R M₁ ⊔ annihilator R M₂ := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr ↦ not_subsingleton M (hr ▸ hM).subsingleton
  have hI : annihilator R M ≤ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsLocalRing.le_maximalIdeal (fun h ↦ not_subsingleton M (annihilator_eq_top_iff.mp h))
  exact h₁.pullback_iff_annihilator_eq_of_le_jacobson h₂ hM hf hg hr hI

end Module
