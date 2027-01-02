/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Transfer
public import TauCeti.Algebra.Category.CartierModule.OperatorRing
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The abelian category of Cartier modules

The category of Cartier modules is abelian, and the forgetful functor to abelian groups creates
limits and colimits. So limits and colimits of Cartier modules, and in particular kernels and
cokernels, are those of the underlying abelian groups with the induced operators `F` and `V`, and a
sequence of Cartier modules is exact exactly when the sequence of abelian groups is.

## Main results

* The instances `Abelian (CartierModule p)`, `CreatesLimitsOfSize (forget p)` and
  `CreatesColimitsOfSize (forget p)`.
* `TauCeti.CartierModule.kernelAddEquiv` and `TauCeti.CartierModule.cokernelAddEquiv`: the
  underlying groups of a kernel and of a cokernel.
* `TauCeti.CartierModule.mono_iff_injective`, `TauCeti.CartierModule.epi_iff_surjective`,
  `TauCeti.CartierModule.isIso_iff_bijective` and `TauCeti.CartierModule.exact_iff`: categorical
  properties in terms of elements.

## Implementation notes

The group `(forget p).obj M` is `M`, and `(forget p).map f` is `f.hom`, by the definition of
`TauCeti.CartierModule.forget`. The statements in terms of elements are those for abelian groups,
read through this identification.

## References

* B. Antieau and T. Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34
  (2021), §3.1.
-/

public section

noncomputable section

universe w w' v

open CategoryTheory Limits

namespace TauCeti.CartierModule

variable {p : ℕ}

/-- The underlying abelian group of a Cartier module is that of the module over the ring of
operators. -/
private def toModuleCatCompForget₂ :
    toModuleCat.{v} p ⋙ forget₂ (ModuleCat (OperatorRing p)) AddCommGrpCat ≅ forget p :=
  Iso.refl _

instance : (forget.{v} p).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_iso toModuleCatCompForget₂

/-! ### Limits and colimits -/

instance [UnivLE.{w, v}] : HasLimitsOfSize.{w', w} (CartierModule.{v} p) :=
  have := ModuleCat.hasLimitsOfSize.{w', w, v} (R := OperatorRing p)
  Adjunction.has_limits_of_equivalence (equivModuleCat p).functor

instance [HasColimitsOfSize.{w', w} AddCommGrpCat.{v}] :
    HasColimitsOfSize.{w', w} (CartierModule.{v} p) :=
  Adjunction.has_colimits_of_equivalence (equivModuleCat p).functor

instance [UnivLE.{w, v}] : PreservesLimitsOfSize.{w', w} (forget.{v} p) :=
  preservesLimits_of_natIso toModuleCatCompForget₂

instance [HasColimitsOfSize.{w', w} AddCommGrpCat.{v}] :
    PreservesColimitsOfSize.{w', w} (forget.{v} p) :=
  preservesColimits_of_natIso toModuleCatCompForget₂

/-- The forgetful functor from Cartier modules to abelian groups creates limits: a limit of Cartier
modules is the limit of the underlying groups, with the induced operators. -/
instance [UnivLE.{w, v}] : CreatesLimitsOfSize.{w', w} (forget.{v} p) where
  CreatesLimitsOfShape := { CreatesLimit := createsLimitOfReflectsIsomorphismsOfPreserves }

/-- The forgetful functor from Cartier modules to abelian groups creates colimits: a colimit of
Cartier modules is the colimit of the underlying groups, with the induced operators. -/
instance [HasColimitsOfSize.{w', w} AddCommGrpCat.{v}] :
    CreatesColimitsOfSize.{w', w} (forget.{v} p) where
  CreatesColimitsOfShape := { CreatesColimit := createsColimitOfReflectsIsomorphismsOfPreserves }

/-! ### The abelian structure -/

/-- The category of Cartier modules is abelian. -/
instance : Abelian (CartierModule.{v} p) :=
  abelianOfEquivalence (toModuleCat.{v} p)

section Maps

variable {M N : CartierModule.{v} p} (f : M ⟶ N)

/-- A morphism of Cartier modules is a monomorphism exactly when it is injective. -/
theorem mono_iff_injective : Mono f ↔ Function.Injective f.hom :=
  ((forget p).mono_map_iff_mono f).symm.trans (AddCommGrpCat.mono_iff_injective _)

/-- A morphism of Cartier modules is an epimorphism exactly when it is surjective. -/
theorem epi_iff_surjective : Epi f ↔ Function.Surjective f.hom :=
  ((forget p).epi_map_iff_epi f).symm.trans (AddCommGrpCat.epi_iff_surjective _)

/-- A morphism of Cartier modules is an isomorphism exactly when it is bijective. -/
theorem isIso_iff_bijective : IsIso f ↔ Function.Bijective f.hom := by
  rw [isIso_iff_mono_and_epi, mono_iff_injective, epi_iff_surjective, Function.Bijective]

/-- A Cartier module is a zero object exactly when its underlying group is trivial. -/
theorem isZero_iff_subsingleton : IsZero M ↔ Subsingleton M := by
  rw [IsZero.iff_id_eq_zero]
  exact ⟨fun h ↦ ⟨fun x y ↦ by simpa [sub_eq_zero] using congr(Hom.hom $h (x - y))⟩,
    fun _ ↦ hom_ext (Subsingleton.elim _ _)⟩

/-- The kernel of a morphism of Cartier modules is the kernel of the underlying additive map. Its
operators are the restrictions of those of `M`, because `kernel.ι f` is a morphism of Cartier
modules. -/
def kernelAddEquiv : ↥(kernel f) ≃+ f.hom.ker :=
  (PreservesKernel.iso (forget p) f ≪≫
    AddCommGrpCat.kernelIsoKer ((forget p).map f)).addCommGroupIsoToAddEquiv

@[simp]
theorem coe_kernelAddEquiv_apply (x : ↥(kernel f)) :
    (kernelAddEquiv f x : M) = (kernel.ι f).hom x := by
  have h : (PreservesKernel.iso (forget p) f ≪≫
      AddCommGrpCat.kernelIsoKer ((forget p).map f)).hom ≫ AddCommGrpCat.ofHom f.hom.ker.subtype =
        (forget p).map (kernel.ι f) :=
    (Category.assoc _ _ _).trans <| (_ ≫= AddCommGrpCat.kernelIsoKer_hom_comp_subtype _).trans <|
      (PreservesKernel.iso_hom (forget p) f =≫ _).trans (kernelComparison_comp_ι f (forget p))
  exact ConcreteCategory.congr_hom h x

@[simp]
theorem kernel_ι_kernelAddEquiv_symm (y : f.hom.ker) :
    (kernel.ι f).hom ((kernelAddEquiv f).symm y) = y := by
  rw [← coe_kernelAddEquiv_apply, AddEquiv.apply_symm_apply]

/-- The cokernel of a morphism of Cartier modules is the cokernel of the underlying additive map.
Its operators are induced by those of `N`, because `cokernel.π f` is a morphism of Cartier
modules. -/
def cokernelAddEquiv : ↥(cokernel f) ≃+ N ⧸ f.hom.range :=
  (PreservesCokernel.iso (forget p) f ≪≫
    AddCommGrpCat.cokernelIsoQuotient ((forget p).map f)).addCommGroupIsoToAddEquiv

@[simp]
theorem cokernelAddEquiv_π (y : N) :
    cokernelAddEquiv f ((cokernel.π f).hom y) = (y : N ⧸ f.hom.range) := by
  have h : (forget p).map (cokernel.π f) ≫ (PreservesCokernel.iso (forget p) f ≪≫
      AddCommGrpCat.cokernelIsoQuotient ((forget p).map f)).hom =
        AddCommGrpCat.ofHom (QuotientAddGroup.mk' ((forget p).map f).hom.range) := by
    simp [AddCommGrpCat.cokernelIsoQuotient]
  exact ConcreteCategory.congr_hom h y

@[simp]
theorem cokernelAddEquiv_symm_mk (y : N) :
    (cokernelAddEquiv f).symm (y : N ⧸ f.hom.range) = (cokernel.π f).hom y := by
  rw [← cokernelAddEquiv_π, AddEquiv.symm_apply_apply]

end Maps

/-- A short complex of Cartier modules is exact exactly when the underlying short complex of abelian
groups is. -/
theorem exact_iff (S : ShortComplex (CartierModule.{v} p)) :
    S.Exact ↔ ∀ y, S.g.hom y = 0 → ∃ x, S.f.hom x = y :=
  (S.exact_map_iff_of_faithful (forget p)).symm.trans (ShortComplex.ab_exact_iff _)

end TauCeti.CartierModule
