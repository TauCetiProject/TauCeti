/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.Algebra.Module.Projective.Quotient
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Projectivity over the quotient by an idempotent ideal

Let `I` be an idempotent two-sided ideal of a ring `R`. An extension of `R ⧸ I`-modules formed
over `R` is again killed by `I`. Hence a module over `R ⧸ I` is projective there exactly when it
has no nonzero first extensions over `R` by modules killed by `I`. This detects relative
projectivity without leaving the category of `R`-modules.

## References

* M. Auslander, M. I. Platzeck and G. Todorov, *Homological theory of idempotent ideals*,
  Trans. Amer. Math. Soc. **332** (1992), 667–692, §1, for the comparison of extensions over an
  Artin algebra and over its quotient by an idempotent ideal.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti

universe t u v

variable {R : Type u} [Ring R] {I : Ideal R}

/-- An extension of two modules killed by an idempotent ideal is killed by it. -/
theorem smul_top_eq_bot_of_shortExact (hI : I * I = I) {S : ShortComplex (ModuleCat.{v} R)}
    (hS : S.ShortExact) (h₁ : I • (⊤ : Submodule R S.X₁) = ⊥)
    (h₃ : I • (⊤ : Submodule R S.X₃) = ⊥) : I • (⊤ : Submodule R S.X₂) = ⊥ := by
  have hle : I • (⊤ : Submodule R S.X₂) ≤ LinearMap.range S.f.hom := by
    rw [hS.exact.moduleCat_range_eq_ker, LinearMap.le_ker_iff_map, Submodule.map_smul'']
    exact eq_bot_mono (Submodule.smul_mono le_rfl le_top) h₃
  rw [← hI, Submodule.mul_smul]
  refine eq_bot_mono (Submodule.smul_mono le_rfl hle) ?_
  rw [← Submodule.map_top, ← Submodule.map_smul'', h₁, Submodule.map_bot]

/-- A module over the quotient by an ideal is killed by the ideal. -/
private theorem smul_top_eq_bot_of_isScalarTower [I.IsTwoSided] (M : Type*) [AddCommGroup M]
    [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M] : I • (⊤ : Submodule R M) = ⊥ := by
  refine le_bot_iff.mp (Submodule.smul_le.mpr fun r hr m _ ↦ ?_)
  rw [← quotient_mk_smul_of_isScalarTower (I := I), Ideal.Quotient.eq_zero_iff_mem.mpr hr,
    zero_smul]
  exact zero_mem _

variable [I.IsTwoSided] (M : ModuleCat.{v} R) [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]

/-- A projective module over the quotient by an idempotent ideal has no nonzero first extensions
by modules killed by the ideal. -/
private theorem ext_eq_zero_of_projective_quotient [HasExt.{t} (ModuleCat.{v} R)]
    (hI : I * I = I) [Module.Projective (R ⧸ I) M] {N : ModuleCat.{v} R}
    (hN : I • (⊤ : Submodule R N) = ⊥) (x : Ext.{t} M N 1) : x = 0 := by
  have hM : I • (⊤ : Submodule R M) = ⊥ := smul_top_eq_bot_of_isScalarTower M
  obtain ⟨E, i, p, h, hT, rfl⟩ := Ext.exists_extClass_eq x
  rw [hT.extClass_eq_zero_iff_exists_section]
  have hE : Module.IsTorsionBySet R E I := fun e r ↦ by
    have := smul_top_eq_bot_of_shortExact hI hT hN hM
    exact (Submodule.mem_bot R).mp (this ▸ Submodule.smul_mem_smul r.property trivial)
  let := hE.module
  have := hE.isScalarTower (S := R)
  have := hT.epi_g
  let q := I.linearMapEquivLinearMapQuotient E M p.hom
  have hq : Function.Surjective q := fun m ↦ by
    obtain ⟨e, he⟩ := (ModuleCat.epi_iff_surjective p).mp this m
    exact ⟨e, (I.linearMapEquivLinearMapQuotient_apply p.hom e).trans he⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  refine ⟨ModuleCat.ofHom (s.restrictScalars R), ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)⟩
  exact (I.linearMapEquivLinearMapQuotient_apply p.hom (s m)).symm.trans
    (LinearMap.congr_fun hs m)

/-- A module over the quotient by an ideal is projective there if its first extensions over the
original ring by modules killed by the ideal vanish. -/
private theorem projective_quotient_of_ext_eq_zero [Small.{v} R] [HasExt.{t} (ModuleCat.{v} R)]
    (h : ∀ N : ModuleCat.{v} R, I • (⊤ : Submodule R N) = ⊥ → ∀ x : Ext.{t} M N 1, x = 0) :
    Module.Projective (R ⧸ I) M := by
  have hM : I • (⊤ : Submodule R M) = ⊥ := smul_top_eq_bot_of_isScalarTower M
  -- Present `M` by the reduction of a free module.
  let F := M →₀ Shrink.{v} R
  have : Module.Projective R F :=
    Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv R R).symm)
  let π : F →ₗ[R] M := (Finsupp.linearCombination R id).comp
    (Finsupp.mapRange.linearMap (Shrink.linearEquiv R R).toLinearMap)
  have hπ : Function.Surjective π := (Finsupp.linearCombination_id_surjective R M).comp
    (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv R R)).surjective
  have hle : I • (⊤ : Submodule R F) ≤ LinearMap.ker π := by
    rw [LinearMap.le_ker_iff_map, Submodule.map_smul'']
    exact eq_bot_mono (Submodule.smul_mono le_rfl le_top) hM
  let Q := F ⧸ I • (⊤ : Submodule R F)
  let q : Q →ₗ[R] M := (I • (⊤ : Submodule R F)).liftQ π hle
  have hq : Function.Surjective q := fun m ↦ by
    obtain ⟨x, rfl⟩ := hπ m
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hQ : Module.Projective (R ⧸ I) Q :=
    RingHom.projective_quotient_smul_top (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (Ideal.mk_ker (I := I)).ge fun a x ↦ quotient_mk_smul_of_isScalarTower a x
  let S := ModuleCat.shortComplexOfCompEqZero (LinearMap.ker q).subtype q
    (LinearMap.comp_ker_subtype q)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_subtype_ker_map q) (LinearMap.ker q).injective_subtype hq
  have hK : I • (⊤ : Submodule R (LinearMap.ker q)) = ⊥ := by
    refine le_bot_iff.mp (Submodule.smul_le.mpr fun r hr x _ ↦ ?_)
    have : r • (x : Q) = 0 := by
      rw [← quotient_mk_smul_of_isScalarTower (I := I), Ideal.Quotient.eq_zero_iff_mem.mpr hr,
        zero_smul]
    exact (Submodule.mem_bot R).mpr (Subtype.ext this)
  obtain ⟨s, hs⟩ := hS.extClass_eq_zero_iff_exists_section.mp (h _ hK hS.extClass)
  refine Module.Projective.of_split (I.linearMapEquivLinearMapQuotient M Q s.hom)
    (I.linearMapEquivLinearMapQuotient Q M q) (LinearMap.ext fun m ↦ ?_)
  rw [LinearMap.comp_apply, Ideal.linearMapEquivLinearMapQuotient_apply,
    Ideal.linearMapEquivLinearMapQuotient_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) m

/-- A module over the quotient by an idempotent ideal is projective there if and only if its
first extensions over the original ring by modules killed by the ideal vanish. -/
theorem projective_quotient_iff_ext_eq_zero [Small.{v} R] [HasExt.{t} (ModuleCat.{v} R)]
    (hI : I * I = I) :
    Module.Projective (R ⧸ I) M ↔ ∀ N : ModuleCat.{v} R, I • (⊤ : Submodule R N) = ⊥ →
      ∀ x : Ext.{t} M N 1, x = 0 :=
  ⟨fun _ _ hN x ↦ ext_eq_zero_of_projective_quotient M hI hN x,
    projective_quotient_of_ext_eq_zero M⟩

end TauCeti
