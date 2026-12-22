/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.FreeOverSupport
public import TauCeti.Algebra.Module.Pullback
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.Algebra.Module.Submodule.Superfluous
import TauCeti.RingTheory.Flat.Ideal
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.OrzechProperty

/-!
# Freeness of fibre products over their supports

For surjections `M₁ → M ← M₂` of modules free of the same rank over their scheme-theoretic
supports over a local ring `R`, with `M` nonzero, the fibre product is free of that rank over
its support if and only if `Ann M = Ann M₁ + Ann M₂`. This is the gluing criterion used to
establish freeness of patched modules associated to unions of weight components.

The proof uses the kernel of a presentation by the specified number of generators and the
fact that a surjection between modules of the same support-rank has superfluous kernel over
a local ring. In particular no Noetherian hypothesis is needed.

## References

* C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and mod p
  cohomology for GL2*, Invent. Math. 234 (2023), 1–128, Lemma 8.3.8.
-/

public section

open Submodule LinearMap

namespace Module

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {r : ℕ}

/-- A module free of rank `r` over its support is a quotient of the free module of rank `r`. -/
theorem IsFreeOverSupport.exists_surjective (h : IsFreeOverSupport R M r) :
    ∃ a : (Fin r → R) →ₗ[R] M, Function.Surjective a := by
  classical
  obtain ⟨e⟩ := isFreeOverSupport_iff.mp h
  let Q := pi Set.univ (fun _ : Fin r ↦ annihilator R M)
  exact ⟨e.symm.toLinearMap ∘ₗ (quotientPi _).toLinearMap ∘ₗ Q.mkQ,
    e.symm.surjective.comp ((quotientPi _).surjective.comp Q.mkQ_surjective)⟩

/-- In a surjective presentation by `r` generators, the kernel is the annihilator times the
free source exactly when the target is free of rank `r` over its support. -/
theorem isFreeOverSupport_iff_ker_eq_annihilator_smul_top {a : (Fin r → R) →ₗ[R] M}
    (ha : Function.Surjective a) :
    IsFreeOverSupport R M r ↔ a.ker = annihilator R M • ⊤ := by
  classical
  have : Module.Finite R M := Module.Finite.of_surjective a ha
  have hpi : annihilator R M • (⊤ : Submodule R (Fin r → R)) =
      pi Set.univ (fun _ ↦ annihilator R M) := by
    ext x
    rw [Ideal.mem_smul_top_pi_iff, mem_pi]
    simp [Ideal.mul_top]
  constructor
  · intro h
    obtain ⟨e⟩ := isFreeOverSupport_iff.mp h
    apply OrzechProperty.ker_eq_of_surjective ha
    · rw [Submodule.smul_le]
      intro c hc x _
      rw [mem_ker, map_smul]
      exact mem_annihilator.mp hc _
    · rw [hpi]
      exact e.trans (quotientPi _).symm
  · intro hker
    exact isFreeOverSupport_iff.mpr ⟨(a.quotKerEquivOfSurjective ha).symm.trans
      ((quotEquivOfEq _ _ (hker.trans hpi)).trans (quotientPi _))⟩

/-- Surjections between modules of the same support-rank whose target annihilator lies in the
Jacobson radical have superfluous kernel. -/
theorem IsFreeOverSupport.isSuperfluous_ker (hM : IsFreeOverSupport R M r)
    (hN : IsFreeOverSupport R N r) {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (hI : annihilator R N ≤ Ring.jacobson R) : TauCeti.IsSuperfluous f.ker := by
  obtain ⟨a, ha⟩ := hM.exists_surjective
  have hcomp := (isFreeOverSupport_iff_ker_eq_annihilator_smul_top
    (a := f.comp a) (hf.comp ha)).mp hN
  have : Module.Finite R M := Module.Finite.of_surjective a ha
  apply TauCeti.isSuperfluous_of_le_jacobson
  refine le_trans ?_ (Ring.jacobson_smul_top_le R M)
  intro x hx
  obtain ⟨y, rfl⟩ := ha x
  have hy : y ∈ (f.comp a).ker := hx
  rw [hcomp] at hy
  exact Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) a
    (Submodule.smul_mono_left hI hy)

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
  have hsingle : Pi.single i x ∈ annihilator R M • (⊤ : Submodule R (Fin r → R)) := by
    rw [Ideal.mem_smul_top_pi_iff]
    intro j
    by_cases hj : j = i <;> simp [hj, Ideal.mul_top, hx]
  simpa [Ideal.mem_smul_top_pi_iff, Ideal.smul_eq_mul, Ideal.mul_top] using
    (Ideal.mem_smul_top_pi_iff _).mp (hle hsingle) i

/-- The pullback freeness criterion of Breuil–Herzig–Hu–Morra–Schraen, Lemma 8.3.8.
For surjections between modules free of the same rank over their supports, with nonzero common
target over a local ring, the fibre product is free of the same rank over its support exactly
when the common target annihilator is contained in the sum of the factor annihilators. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_le [IsLocalRing R] [Nontrivial M]
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M ≤ annihilator R M₁ ⊔ annihilator R M₂ := by
  classical
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr ↦ not_subsingleton M (hr ▸ hM).subsingleton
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
    have hI : annihilator R M ≤ Ring.jacobson R := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact IsLocalRing.le_maximalIdeal (fun h ↦ not_subsingleton M (annihilator_eq_top_iff.mp h))
    have ha' := (h₁.isSuperfluous_ker hM hf hI).surjective_of_surjective_comp (ha.symm ▸ hc)
    have hb' := (h₂.isSuperfluous_ker hM hg hI).surjective_of_surjective_comp (hb.symm ▸ hc)
    have h := ha.trans hb.symm
    have hs := (surjective_pullbackLift_iff_annihilator_le hr h₁ h₂ hM hf h ha' hb').mpr hann
    apply (isFreeOverSupport_iff_ker_eq_annihilator_smul_top hs).mpr
    rw [ker_pullbackLift, (isFreeOverSupport_iff_ker_eq_annihilator_smul_top ha').mp h₁,
      (isFreeOverSupport_iff_ker_eq_annihilator_smul_top hb').mp h₂,
      LinearMap.annihilator_pullback f g hf hg, Module.Flat.inf_smul_top]

/-- Equivalently, freeness over the support of the pullback is characterized by equality of
its target annihilator and the sum of the two factor annihilators. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_eq [IsLocalRing R] [Nontrivial M]
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M = annihilator R M₁ ⊔ annihilator R M₂ := by
  rw [h₁.pullback_iff_annihilator_le h₂ hM hf hg]
  exact ⟨fun h ↦ le_antisymm h (sup_le (f.annihilator_le_of_surjective hf)
    (g.annihilator_le_of_surjective hg)), fun h ↦ h.le⟩

end Module
