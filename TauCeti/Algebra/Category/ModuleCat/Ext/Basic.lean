/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import TauCeti.Algebra.Module.Generator
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.Algebra.Category.ModuleCat.Generator
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Annihilators and vanishing of `Ext` groups of modules

For modules `N` and `M` over a commutative ring `R`, the `R`-module `Ext N M n` is killed both by
the annihilator of `N` and by the annihilator of `M`, since multiplication by `r` on `Ext N M n`
is induced by multiplication by `r` on either argument. In particular `Ext N M n` vanishes when
these two annihilators are comaximal, for example `Ext (R ⧸ I) M n = 0` when `I M = M` for a
finite module `M`. A map out of a finitely generated projective module with image in `I F`, for an
ideal `I` killing `N`, is a combination of maps with coefficients in `I`, so it induces zero on
`Ext N - n`; for `N` the residue field of a local ring this is the property of minimal free
presentations used to compute depths.

Over any ring `R`, a finitely generated projective module `P` is a retract of a finite power of
any generator `G`, so `Ext M P j` vanishes as soon as `Ext M G j` does.

A module with zero dual has vanishing `Ext` into a projective-injective module in every
degree. This gives dimension shifting along a projective-injective embedding even in degree zero.

## Main results

* `ModuleCat.subsingleton_ext_of_projective_of_injective`: `Ext T I i` vanishes when `T` has zero
  dual and `I` is projective-injective.
* `ModuleCat.subsingleton_ext_iff_of_shortExact`: dimension shifting for such `T` along a short
  exact sequence `0 → X → I → Z → 0` with `I` projective-injective: vanishing of `Ext T Z i` is
  equivalent to vanishing of `Ext T X (i + 1)`, for every `i` including zero.
* `ModuleCat.subsingleton_ext_cokernel_iff`: its case of the cokernel sequence of a monomorphism
  `f : M ⟶ I`.
* `CategoryTheory.Abelian.Ext.smul_eq_zero_of_mem_annihilator_left` and
  `CategoryTheory.Abelian.Ext.smul_eq_zero_of_mem_annihilator_right`: elements of the annihilator
  of either argument act by zero on `Ext N M n`.
* `CategoryTheory.Abelian.Ext.subsingleton_of_annihilator_sup_eq_top`: `Ext N M n` vanishes when
  the annihilators of `N` and `M` are comaximal.
* `CategoryTheory.Abelian.Ext.comp_mk₀_eq_zero_of_range_le_smul_top`: if `I` annihilates `N`, a map
  `K ⟶ F` from a finitely generated projective module with image in `I • ⊤` induces zero on
  `Ext N - n`.
* `TauCeti.subsingleton_ext_of_subsingleton_ext_generator`: if `Ext M G j` vanishes for a
  generator `G`, then so does `Ext M P j` for every finitely generated projective module `P`.
-/

public section

universe w v u

open CategoryTheory

namespace ModuleCat

open CategoryTheory.Abelian CategoryTheory.Limits

variable {A : Type u} [Ring A] [HasExt.{w} (ModuleCat.{v} A)]

/-- All Ext groups from a module with zero regular-module dual to a projective-injective module
vanish, including in degree zero. -/
theorem subsingleton_ext_of_projective_of_injective {T I : ModuleCat.{v} A}
    [Module.Projective A I] [Injective I] (hT : Subsingleton (T →ₗ[A] A)) (i : ℕ) :
    Subsingleton (Ext.{w} T I i) := by
  cases i with
  | succ i => exact Ext.subsingleton_of_injective T I i
  | zero =>
    refine Ext.addEquiv₀.subsingleton_congr.mpr (subsingleton_of_forall_eq 0 fun f ↦ ?_)
    ext x
    refine (Module.forall_dual_apply_eq_zero_iff A (f.hom x)).mp fun φ ↦ ?_
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (hT.elim (φ ∘ₗ f.hom) 0) x

/-- If `T` has zero regular-module dual and `0 → X → I → Z → 0` is short exact with `I`
projective-injective, then vanishing of `Ext T Z i` is equivalent to vanishing of `Ext T X (i + 1)`
for every `i`, including zero. -/
theorem subsingleton_ext_iff_of_shortExact {S : ShortComplex (ModuleCat.{v} A)} (hS : S.ShortExact)
    [Module.Projective A S.X₂] [Injective S.X₂] {T : ModuleCat.{v} A}
    (hT : Subsingleton (T →ₗ[A] A)) (i : ℕ) :
    Subsingleton (Ext.{w} T S.X₃ i) ↔ Subsingleton (Ext.{w} T S.X₁ (i + 1)) := by
  refine ⟨fun h₀ ↦ TauCeti.subsingleton_ext_succ_of_comp_extClass_eq_zero hS T i
    (fun x ↦ by rw [h₀.elim x 0, Ext.zero_comp]), fun h₁ ↦ ?_⟩
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ T hS x rfl (h₁.elim _ _)
  rw [(subsingleton_ext_of_projective_of_injective (I := S.X₂) hT i).elim y 0, Ext.zero_comp]

/-- If `T` has zero regular-module dual and `f : M ⟶ I` is a monomorphism into a
projective-injective module, then vanishing of `Ext T (cokernel f) i` is equivalent to
vanishing of `Ext T M (i + 1)` for every `i`, including zero. This is
`ModuleCat.subsingleton_ext_iff_of_shortExact` for the cokernel sequence of `f`. -/
theorem subsingleton_ext_cokernel_iff {T M I : ModuleCat.{v} A} (f : M ⟶ I)
    [Mono f] [Module.Projective A I] [Injective I] (hT : Subsingleton (T →ₗ[A] A)) (i : ℕ) :
    Subsingleton (Ext.{w} T (cokernel f) i) ↔ Subsingleton (Ext.{w} T M (i + 1)) :=
  subsingleton_ext_iff_of_shortExact (S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f))
    (TauCeti.cokernelSequence_shortExact f) hT i

end ModuleCat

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

/-- Let the ideal `I` annihilate `N`, and let `f : K ⟶ F` be a map out of a finitely generated
projective module whose image lies in `I • F`. Then `f` induces the zero map
`Ext N K n → Ext N F n`. -/
theorem Ext.comp_mk₀_eq_zero_of_range_le_smul_top {K F : ModuleCat.{v} R} [Module.Projective R K]
    [Module.Finite R K] {I : Ideal R} (hI : I ≤ Module.annihilator R N) (f : K ⟶ F)
    (hf : LinearMap.range f.hom ≤ I • ⊤) {n : ℕ} (x : Ext.{w} N K n) :
    x.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  obtain ⟨m, q, s, -, -, hqs⟩ := Module.Finite.exists_comp_eq_id_of_projective R K
  -- A rank-one map `k ↦ φ k • y` with `y ∈ I • F` induces zero.
  have key (φ : K →ₗ[R] R) {y : F} (hy : y ∈ I • (⊤ : Submodule R F)) :
      x.comp (Ext.mk₀ (ModuleCat.ofHom (φ.smulRight y))) (add_zero n) = 0 := by
    refine Submodule.smul_induction_on hy (fun a ha y _ ↦ ?_) (fun y z hy hz ↦ ?_)
    · have : ModuleCat.ofHom (φ.smulRight (a • y)) = a • ModuleCat.ofHom (φ.smulRight y) := by
        ext k
        simp only [ModuleCat.hom_ofHom, ModuleCat.hom_smul, LinearMap.smulRight_apply,
          LinearMap.smul_apply]
        exact smul_comm _ _ _
      rw [this, Ext.mk₀_smul, Ext.comp_smul, smul_eq_zero_of_mem_annihilator_left (hI ha)]
    · have : ModuleCat.ofHom (φ.smulRight (y + z)) =
          ModuleCat.ofHom (φ.smulRight y) + ModuleCat.ofHom (φ.smulRight z) := by
        ext; simp
      rw [this, Ext.mk₀_add, Ext.comp_add, hy, hz, add_zero]
  -- Write `f` as a sum of rank-one maps, using a splitting of `(Fin m → R) → K`.
  have hsum : f = ∑ j : Fin m,
      ModuleCat.ofHom ((LinearMap.proj j ∘ₗ s).smulRight (f (q (Pi.single j 1)))) := by
    ext k
    have hk : k = ∑ j : Fin m, s k j • q (Pi.single j 1) := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, map_sum, map_smul] using
        (LinearMap.congr_fun hqs k).symm.trans (congrArg q (pi_eq_sum_univ' (s k)))
    conv_lhs => rw [hk]
    simp
  rw [hsum, Ext.mk₀_sum, Ext.comp_sum]
  exact Finset.sum_eq_zero fun j _ ↦ key _ (hf ⟨_, rfl⟩)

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
  have hsum : Subsingleton (Ext.{w} M (⨁ fun _ : Fin k ↦ G) j) :=
    (Ext.addEquivBiproduct M (biproduct.isBilimit _) j).toEquiv.subsingleton
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hr : (r.i ≫ e.inv) ≫ (e.hom ≫ r.r) = 𝟙 P := by simp [r.retract]
  rw [← Ext.comp_mk₀_id x, ← hr, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    hsum.elim (x.comp (Ext.mk₀ (r.i ≫ e.inv)) (add_zero j)) 0, Ext.zero_comp]

end TauCeti
