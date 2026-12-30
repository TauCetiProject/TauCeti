/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import TauCeti.Algebra.Module.Generator
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.Algebra.Category.ModuleCat.Generator
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Annihilators and vanishing of `Ext` groups of modules

For modules `N` and `M` over a commutative ring `R`, the `R`-module `Ext N M n` is killed both by
the annihilator of `N` and by the annihilator of `M`, since multiplication by `r` on `Ext N M n`
is induced by multiplication by `r` on either argument. In particular `Ext N M n` vanishes when
these two annihilators are comaximal, for example `Ext (R ⧸ I) M n = 0` when `I M = M` for a
finite module `M`. Any map `f : K ⟶ F` lying in `I • ⊤` (for an ideal `I` killing `N`) induces
zero on `Ext N - n`. In particular, a map out of a projective module with image in `I F` induces
zero on `Ext N - n` whenever either the domain or `I` is finitely generated; for `N` the residue
field of a local ring this is the property of minimal free presentations used to compute depths.

Over any ring `R`, a finitely generated projective module `P` lies in the additive closure of
any generator `G`, so `Ext M P j` vanishes as soon as `Ext M G j` does.

A module with zero dual has vanishing `Ext` into a projective-injective module in every
degree. This gives dimension shifting along a projective-injective embedding even in degree zero.

## Main results

* `ModuleCat.subsingleton_ext_of_projective_of_injective`: `Ext T I i` vanishes when `T` has zero
  dual and `I` is projective-injective.
* `CategoryTheory.ShortComplex.ShortExact.subsingleton_ext_iff_of_projective_of_injective`:
  dimension shifting for such `T` along a short exact sequence `0 → X → I → Z → 0` with `I`
  projective-injective: vanishing of `Ext T Z i` is equivalent to vanishing of `Ext T X (i + 1)`,
  for every `i` including zero.
* `ModuleCat.Hom.subsingleton_ext_cokernel_iff`: its case of the cokernel sequence of a
  monomorphism `f : M ⟶ I`.
* `CategoryTheory.Abelian.Ext.smul_eq_zero_of_mem_annihilator_left` and
  `CategoryTheory.Abelian.Ext.smul_eq_zero_of_mem_annihilator_right`: elements of the annihilator
  of either argument act by zero on `Ext N M n`.
* `CategoryTheory.Abelian.Ext.subsingleton_of_annihilator_sup_eq_top`: `Ext N M n` vanishes when
  the annihilators of `N` and `M` are comaximal.
* `CategoryTheory.Abelian.Ext.comp_mk₀_eq_zero_of_mem_smul_top`,
  `CategoryTheory.Abelian.Ext.comp_mk₀_eq_zero_of_range_le_smul_top`, and
  `CategoryTheory.Abelian.Ext.comp_mk₀_eq_zero_of_range_le_smul_top_of_fg`: if `I` annihilates `N`,
  a map `K ⟶ F` in `I • ⊤` (in particular, a map from a projective module with image in `I • ⊤`
  when either `K` or `I` is finitely generated) induces zero on `Ext N - n`.
* `TauCeti.subsingleton_ext_of_subsingleton_ext_generator`: if `Ext M G j` vanishes for a
  generator `G`, then so does `Ext M P j` for every finitely generated projective module `P`.
-/

public section

universe w v u

open CategoryTheory

section ProjectiveInjective

open CategoryTheory.Abelian CategoryTheory.Limits

variable {A : Type u} [Ring A] [HasExt.{w} (ModuleCat.{v} A)]

/-- All Ext groups from a module with zero regular-module dual to a projective-injective module
vanish, including in degree zero. -/
theorem ModuleCat.subsingleton_ext_of_projective_of_injective (I : ModuleCat.{v} A)
    {T : ModuleCat.{v} A} [Module.Projective A I] [Injective I]
    (hT : Subsingleton (T →ₗ[A] A)) (i : ℕ) :
    Subsingleton (Ext.{w} T I i) := by
  cases i with
  | succ i => exact Ext.subsingleton_of_injective T I i
  | zero =>
    have := Module.subsingleton_linearMap_of_subsingleton_dual (I := I) hT
    exact (Ext.addEquiv₀.toEquiv.trans ModuleCat.homEquiv).subsingleton_congr.mpr this

/-- If `T` has zero regular-module dual and `0 → X → I → Z → 0` is short exact with `I`
projective-injective, then vanishing of `Ext T Z i` is equivalent to vanishing of `Ext T X (i + 1)`
for every `i`, including zero. -/
theorem CategoryTheory.ShortComplex.ShortExact.subsingleton_ext_iff_of_projective_of_injective
    {S : ShortComplex (ModuleCat.{v} A)} (hS : S.ShortExact)
    [Module.Projective A S.X₂] [Injective S.X₂] {T : ModuleCat.{v} A}
    (hT : Subsingleton (T →ₗ[A] A)) (i : ℕ) :
    Subsingleton (Ext.{w} T S.X₃ i) ↔ Subsingleton (Ext.{w} T S.X₁ (i + 1)) :=
  (Equiv.ofBijective _ (hS.extClass_postcomp_bijective T rfl
    (S.X₂.subsingleton_ext_of_projective_of_injective hT i)
    (S.X₂.subsingleton_ext_of_projective_of_injective hT (i + 1)))).subsingleton_congr

/-- If `T` has zero regular-module dual and `f : M ⟶ I` is a monomorphism into a
projective-injective module, then vanishing of `Ext T (cokernel f) i` is equivalent to
vanishing of `Ext T M (i + 1)` for every `i`, including zero. This is
`CategoryTheory.ShortComplex.ShortExact.subsingleton_ext_iff_of_projective_of_injective` for the
cokernel sequence of `f`. -/
theorem ModuleCat.Hom.subsingleton_ext_cokernel_iff {T M I : ModuleCat.{v} A} (f : M ⟶ I)
    [Mono f] [Module.Projective A I] [Injective I] (hT : Subsingleton (T →ₗ[A] A)) (i : ℕ) :
    Subsingleton (Ext.{w} T (cokernel f) i) ↔ Subsingleton (Ext.{w} T M (i + 1)) :=
  -- `(ShortComplex.cokernelSequence f).X₂` is `I` by definition.
  have : Module.Projective A (ShortComplex.cokernelSequence f).X₂ := ‹_›
  (TauCeti.cokernelSequence_shortExact f).subsingleton_ext_iff_of_projective_of_injective hT i

end ProjectiveInjective

namespace CategoryTheory.Abelian

variable {R : Type u} [CommRing R] {N M : ModuleCat.{v} R} [HasExt.{w} (ModuleCat.{v} R)]

/-- An element of the annihilator of `N` acts by zero on `Ext N M n`. -/
theorem Ext.smul_eq_zero_of_mem_annihilator_left {r : R} (hr : r ∈ Module.annihilator R N)
    {n : ℕ} (x : Ext.{w} N M n) : r • x = 0 :=
  Ext.smul_eq_zero_of_smul_id_eq_zero_left (ModuleCat.smul_id_eq_zero_iff_mem_annihilator.2 hr) x

/-- An element of the annihilator of `M` acts by zero on `Ext N M n`. -/
theorem Ext.smul_eq_zero_of_mem_annihilator_right {r : R} (hr : r ∈ Module.annihilator R M)
    {n : ℕ} (x : Ext.{w} N M n) : r • x = 0 :=
  Ext.smul_eq_zero_of_smul_id_eq_zero (ModuleCat.smul_id_eq_zero_iff_mem_annihilator.2 hr) x

/-- `Ext N M n` vanishes when the annihilators of `N` and `M` are comaximal. -/
theorem Ext.subsingleton_of_annihilator_sup_eq_top
    (h : Module.annihilator R N ⊔ Module.annihilator R M = ⊤) (n : ℕ) :
    Subsingleton (Ext.{w} N M n) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : (1 : R) ∈ _)
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  rw [← one_smul R z, ← hab, add_smul, smul_eq_zero_of_mem_annihilator_left ha,
    smul_eq_zero_of_mem_annihilator_right hb, add_zero]

/-- Let the ideal `I` annihilate `N`, and let `f : K ⟶ F` lie in `I • ⊤` inside `K →ₗ[R] F`.
Then `f` induces the zero map `Ext N K n → Ext N F n`. -/
theorem Ext.comp_mk₀_eq_zero_of_mem_smul_top {K F : ModuleCat.{v} R} {I : Ideal R}
    (hI : I ≤ Module.annihilator R N) (f : K ⟶ F) (hf : f.hom ∈ I • (⊤ : Submodule R (K →ₗ[R] F)))
    {n : ℕ} (x : Ext.{w} N K n) :
    x.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  let e : (K ⟶ F) ≃ₗ[R] (K →ₗ[R] F) := ModuleCat.homLinearEquiv (S := R)
  have key : ∀ g ∈ I • (⊤ : Submodule R (K →ₗ[R] F)),
      x.comp (Ext.mk₀ (e.symm g)) (add_zero n) = 0 := by
    intro g hg
    refine Submodule.smul_induction_on hg (fun a ha h _ ↦ ?_) (fun g₁ g₂ h₁ h₂ ↦ ?_)
    · rw [map_smul, Ext.mk₀_smul, Ext.comp_smul, smul_eq_zero_of_mem_annihilator_left (hI ha)]
    · rw [map_add, Ext.mk₀_add, Ext.comp_add, h₁, h₂, add_zero]
  -- `ModuleCat.homLinearEquiv` sends `f` to `f.hom` by definition.
  simpa only [e, LinearEquiv.symm_apply_apply] using key (e f) hf

/-- Let the ideal `I` annihilate `N`, and let `f : K ⟶ F` be a map out of a finitely generated
projective module whose image lies in `I • F`. Then `f` induces the zero map
`Ext N K n → Ext N F n`. -/
theorem Ext.comp_mk₀_eq_zero_of_range_le_smul_top {K F : ModuleCat.{v} R} [Module.Projective R K]
    [Module.Finite R K] {I : Ideal R} (hI : I ≤ Module.annihilator R N) (f : K ⟶ F)
    (hf : LinearMap.range f.hom ≤ I • ⊤) {n : ℕ} (x : Ext.{w} N K n) :
    x.comp (Ext.mk₀ f) (add_zero n) = 0 :=
  Ext.comp_mk₀_eq_zero_of_mem_smul_top hI f (f.hom.mem_smul_top_of_range_le_smul_top hf) x

/-- Let the finitely generated ideal `I` annihilate `N`, and let `f : K ⟶ F` be a map out of a
projective module whose image lies in `I • F`. Then `f` induces the zero map
`Ext N K n → Ext N F n`. -/
theorem Ext.comp_mk₀_eq_zero_of_range_le_smul_top_of_fg {K F : ModuleCat.{v} R}
    [Module.Projective R K] {I : Ideal R} (hI_fg : I.FG) (hI : I ≤ Module.annihilator R N)
    (f : K ⟶ F) (hf : LinearMap.range f.hom ≤ I • ⊤) {n : ℕ} (x : Ext.{w} N K n) :
    x.comp (Ext.mk₀ f) (add_zero n) = 0 :=
  Ext.comp_mk₀_eq_zero_of_mem_smul_top hI f
    (f.hom.mem_smul_top_of_range_le_smul_top_of_fg hI_fg hf) x

end CategoryTheory.Abelian

namespace TauCeti

open CategoryTheory.Abelian CategoryTheory.Limits

variable {R : Type u} [Ring R] [HasExt.{w} (ModuleCat.{v} R)]

/-- If `Ext^j(M, G)` vanishes for a generator `G`, so does `Ext^j(M, P)` for a finitely
generated projective module `P`. -/
theorem subsingleton_ext_of_subsingleton_ext_generator {M G P : ModuleCat.{v} R} {j : ℕ}
    [Module.IsGenerator R G] [Module.Finite R P] [Module.Projective R P]
    (h : Subsingleton (Ext.{w} M G j)) : Subsingleton (Ext.{w} M P j) := by
  obtain ⟨k, ⟨r⟩⟩ := ModuleCat.exists_retract_pi_of_isGenerator_of_projective G P
  let e := ModuleCat.biproductIsoPi (fun _ : Fin k ↦ G)
  have hP : additiveClosure G P := additiveClosure_iff.2 ⟨k, ⟨r.trans e.symm.retract⟩⟩
  exact subsingleton_of_forall_eq 0
    (ObjectProperty.extLeftOrthogonal_iff.1 (extLeftOrthogonal_additiveClosure_iff.2 h) hP)

end TauCeti
