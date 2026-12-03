/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import TauCeti.Algebra.Module.LinearMap.Index

/-!
# The ψ complex of an endomorphism

Let `ψ` be a linear endomorphism of a module `M` over a ring `C`. The *ψ complex* of `M` is the
two-term cochain complex

`M --(ψ - 1)--> M`

in degrees `1` and `2`, with zero terms elsewhere. In `(φ, Γ)`-module theory `ψ` is the left inverse
of the Frobenius on a `(φ, Γ)`-module `M`, linear over a coefficient ring `C` on which it acts
linearly, and this complex computes the local Iwasawa cohomology of the corresponding Galois
representation. The degree convention puts `ker (ψ - 1)` in degree `1`, matching
`H¹_Iw(K, T) ≅ D(T)^{ψ = 1}`.

The complex is functorial in linear maps `f` with `f ∘ₗ ψ = ψ' ∘ₗ f`, acting by `f` in both
degrees. Its cohomology is concentrated in degrees `1` and `2`: `H¹` is the module
`ker (ψ - 1)` of `ψ`-fixed vectors (Mathlib's `LinearMap.fixedSubmodule`, by
`LinearMap.fixedSubmodule_eq_ker`) and `H²` is the cokernel `M ⧸ (ψ - 1) M`, through the actual
inclusion into and projection from `M`. These identifications are natural. In particular the
complex is acyclic exactly when `ψ - 1` is bijective.

## Main definitions

* `Module.End.psiComplex`: the complex `M --(ψ - 1)--> M` in degrees `1` and `2`, with its terms
  `Module.End.psiComplexXIso₁` and `Module.End.psiComplexXIso₂` and its differential
  `Module.End.psiComplex_d`.
* `Module.End.psiComplexMap`: the map of ψ complexes induced by a linear map intertwining the two
  endomorphisms.
* `Module.End.psiComplexHomologyOneIso` and `Module.End.psiComplexHomologyTwoIso`: the
  identifications `H¹ ≅ ker (ψ - 1)` and `H² ≅ M ⧸ range (ψ - 1)`.

## Main results

* `Module.End.homologyπ_psiComplexHomologyOneIso_hom_subtype`: under
  `psiComplexHomologyOneIso`, the inclusion of `ker (ψ - 1)` into `M` is the inclusion of the
  degree-`1` cycles.
* `Module.End.mkQ_psiComplexHomologyTwoIso_inv_homologyι`: under `psiComplexHomologyTwoIso`, the
  projection of `M` onto `M ⧸ range (ψ - 1)` is the projection onto the degree-`2` opcycles.
* `Module.End.psiComplexHomologyOneIso_hom_naturality` and
  `Module.End.psiComplexHomologyTwoIso_inv_naturality`: these identifications are natural.
* `Module.End.ker_sub_one_le_comap_of_comp_eq_comp` and
  `Module.End.range_sub_one_le_comap_of_comp_eq_comp`: a linear map intertwining two
  endomorphisms preserves the kernels and the ranges of `ψ - 1`.
* `Module.End.isZero_psiComplex_homology`: the cohomology vanishes outside degrees `1` and `2`.
* `Module.End.isZero_psiComplex_homology_one_iff` and
  `Module.End.isZero_psiComplex_homology_two_iff`: `H¹` vanishes exactly when `ψ - 1` is
  injective, and `H²` exactly when `ψ - 1` is surjective.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  (φ, Γ)-modules*, J. Amer. Math. Soc. 27 (2014), Definition 4.2.2.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace Module.End

variable {C : Type u} [Ring C] {M : Type v} [AddCommGroup M] [Module C M] (ψ : Module.End C M)

section Complex

/-- The *ψ complex* `M --(ψ - 1)--> M` of a linear endomorphism `ψ`, a cochain complex of
`C`-modules concentrated in degrees `1` and `2`. -/
noncomputable def psiComplex : CochainComplex (ModuleCat.{v} C) ℤ :=
  HomologicalComplex.double (ModuleCat.ofHom (ψ - 1)) (show (ComplexShape.up ℤ).Rel 1 2 by simp)

/-- The term of the ψ complex in degree `1` is `M`. -/
noncomputable def psiComplexXIso₁ : ψ.psiComplex.X 1 ≅ ModuleCat.of C M :=
  HomologicalComplex.doubleXIso₀ _ _

/-- The term of the ψ complex in degree `2` is `M`. -/
noncomputable def psiComplexXIso₂ : ψ.psiComplex.X 2 ≅ ModuleCat.of C M :=
  HomologicalComplex.doubleXIso₁ _ _ (by decide)

/-- The differential of the ψ complex from degree `1` to degree `2` is `ψ - 1`. -/
theorem psiComplex_d :
    ψ.psiComplex.d 1 2 =
      ψ.psiComplexXIso₁.hom ≫ ModuleCat.ofHom (ψ - 1) ≫ ψ.psiComplexXIso₂.inv :=
  HomologicalComplex.double_d _ _ (by decide)

/-- The terms of the ψ complex outside degrees `1` and `2` are zero. -/
theorem isZero_psiComplex_X (n : ℤ) (h₁ : n ≠ 1) (h₂ : n ≠ 2) : IsZero (ψ.psiComplex.X n) :=
  HomologicalComplex.isZero_double_X _ _ n h₁ h₂

variable {ψ} {N P : Type v} [AddCommGroup N] [Module C N] [AddCommGroup P] [Module C P]
  {ψ' : Module.End C N} {ψ'' : Module.End C P}

/-- A linear map intertwining `ψ` and `ψ'` intertwines `ψ - 1` and `ψ' - 1`. -/
private theorem sub_one_apply_of_comp_eq_comp {f : M →ₗ[C] N} (hf : f ∘ₗ ψ = ψ' ∘ₗ f) (x : M) :
    (ψ' - 1) (f x) = f ((ψ - 1) x) := by
  simpa using congr($hf x).symm

/-- The commutative square of `ψ - 1` and `ψ' - 1` along `f`, in `ModuleCat C`. -/
private theorem ofHom_comp_ofHom_sub_one {f : M →ₗ[C] N} (hf : f ∘ₗ ψ = ψ' ∘ₗ f) :
    ModuleCat.ofHom f ≫ ModuleCat.ofHom (ψ' - 1) = ModuleCat.ofHom (ψ - 1) ≫ ModuleCat.ofHom f := by
  ext x
  exact sub_one_apply_of_comp_eq_comp hf x

/-- The map of ψ complexes induced by a linear map `f` with `f ∘ₗ ψ = ψ' ∘ₗ f`: `f` in degrees
`1` and `2`. -/
noncomputable def psiComplexMap (f : M →ₗ[C] N) (hf : f ∘ₗ ψ = ψ' ∘ₗ f) :
    ψ.psiComplex ⟶ ψ'.psiComplex :=
  HomologicalComplex.doubleMap _ (by decide) (ModuleCat.ofHom f) (ModuleCat.ofHom f)
    (ofHom_comp_ofHom_sub_one hf)

/-- The degree-`1` component of `psiComplexMap f` is `f`. -/
@[simp]
theorem psiComplexMap_f_one (f : M →ₗ[C] N) (hf : f ∘ₗ ψ = ψ' ∘ₗ f) :
    (psiComplexMap f hf).f 1 =
      ψ.psiComplexXIso₁.hom ≫ ModuleCat.ofHom f ≫ ψ'.psiComplexXIso₁.inv :=
  HomologicalComplex.doubleMap_f₀ _ _ _ _ _

/-- The degree-`2` component of `psiComplexMap f` is `f`. -/
@[simp]
theorem psiComplexMap_f_two (f : M →ₗ[C] N) (hf : f ∘ₗ ψ = ψ' ∘ₗ f) :
    (psiComplexMap f hf).f 2 =
      ψ.psiComplexXIso₂.hom ≫ ModuleCat.ofHom f ≫ ψ'.psiComplexXIso₂.inv :=
  HomologicalComplex.doubleMap_f₁ _ _ _ _ _

variable (ψ) in
/-- The identity induces the identity of ψ complexes. -/
@[simp]
theorem psiComplexMap_id :
    psiComplexMap (LinearMap.id : M →ₗ[C] M) (by rw [LinearMap.id_comp, LinearMap.comp_id]) =
      𝟙 ψ.psiComplex :=
  HomologicalComplex.doubleMap_id _ _ _

/-- The map of ψ complexes induced by a composite is the composite. -/
theorem psiComplexMap_comp (f : M →ₗ[C] N) (hf : f ∘ₗ ψ = ψ' ∘ₗ f) (g : N →ₗ[C] P)
    (hg : g ∘ₗ ψ' = ψ'' ∘ₗ g) :
    psiComplexMap (g ∘ₗ f)
        (by rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]) =
      psiComplexMap f hf ≫ psiComplexMap g hg :=
  HomologicalComplex.doubleMap_comp _ _ (ModuleCat.ofHom f) (ModuleCat.ofHom f) _
    (ModuleCat.ofHom g) (ModuleCat.ofHom g) _

end Complex

section Homology

/-- The cohomology of the ψ complex in degree `1` is the module `ker (ψ - 1)` of `ψ`-fixed
vectors. -/
noncomputable def psiComplexHomologyOneIso :
    ψ.psiComplex.homology 1 ≅ ModuleCat.of C (LinearMap.ker (ψ - 1)) :=
  HomologicalComplex.doubleHomologyIso₀ (by decide) (ModuleCat.kernelIsLimit _)

/-- Under `psiComplexHomologyOneIso`, the inclusion of `ker (ψ - 1)` into `M` is the inclusion of
the cycles in degree `1`. -/
@[reassoc (attr := simp)]
theorem homologyπ_psiComplexHomologyOneIso_hom_subtype :
    ψ.psiComplex.homologyπ 1 ≫ ψ.psiComplexHomologyOneIso.hom ≫
        ModuleCat.ofHom (LinearMap.ker (ψ - 1)).subtype =
      ψ.psiComplex.iCycles 1 ≫ ψ.psiComplexXIso₁.hom :=
  HomologicalComplex.homologyπ_doubleHomologyIso₀_hom_ι (by decide) (ModuleCat.kernelIsLimit _)

/-- The cohomology of the ψ complex in degree `2` is the cokernel `M ⧸ (ψ - 1) M`. -/
noncomputable def psiComplexHomologyTwoIso :
    ψ.psiComplex.homology 2 ≅ ModuleCat.of C (M ⧸ LinearMap.range (ψ - 1)) :=
  HomologicalComplex.doubleHomologyIso₁ (by decide) (ModuleCat.cokernelIsColimit _)

/-- Under `psiComplexHomologyTwoIso`, the projection of `M` onto `M ⧸ (ψ - 1) M` is the
projection onto the opcycles in degree `2`. -/
@[reassoc (attr := simp)]
theorem mkQ_psiComplexHomologyTwoIso_inv_homologyι :
    ModuleCat.ofHom (LinearMap.range (ψ - 1)).mkQ ≫ ψ.psiComplexHomologyTwoIso.inv ≫
        ψ.psiComplex.homologyι 2 =
      ψ.psiComplexXIso₂.inv ≫ ψ.psiComplex.pOpcycles 2 := by
  -- Elaborated directly against the goal, this term exhausts the heartbeat limit; elaborated on
  -- its own, it closes the goal at once.
  have h := HomologicalComplex.π_doubleHomologyIso₁_inv_homologyι (g := ModuleCat.ofHom (ψ - 1))
    (hi₀₁ := show (ComplexShape.up ℤ).Rel 1 2 by simp) (by decide)
    (ModuleCat.cokernelIsColimit (ModuleCat.ofHom (ψ - 1)))
  exact h

/-- The cohomology of the ψ complex vanishes outside degrees `1` and `2`. -/
theorem isZero_psiComplex_homology (n : ℤ) (h₁ : n ≠ 1) (h₂ : n ≠ 2) :
    IsZero (ψ.psiComplex.homology n) :=
  HomologicalComplex.isZero_double_homology _ _ n h₁ h₂

/-- The cohomology of the ψ complex in degree `1` vanishes exactly when `ψ - 1` is injective. -/
theorem isZero_psiComplex_homology_one_iff :
    IsZero (ψ.psiComplex.homology 1) ↔ Function.Injective ⇑(ψ - 1) := by
  rw [ψ.psiComplexHomologyOneIso.isZero_iff, ModuleCat.isZero_of_iff_subsingleton,
    Submodule.subsingleton_iff_eq_bot, LinearMap.ker_eq_bot]

/-- The cohomology of the ψ complex in degree `2` vanishes exactly when `ψ - 1` is
surjective. -/
theorem isZero_psiComplex_homology_two_iff :
    IsZero (ψ.psiComplex.homology 2) ↔ Function.Surjective ⇑(ψ - 1) := by
  rw [ψ.psiComplexHomologyTwoIso.isZero_iff, ModuleCat.isZero_of_iff_subsingleton,
    Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]

variable {ψ} {N : Type v} [AddCommGroup N] [Module C N] {ψ' : Module.End C N}

/-- A linear map intertwining `ψ` and `ψ'` maps `ker (ψ - 1)` into `ker (ψ' - 1)`. -/
theorem ker_sub_one_le_comap_of_comp_eq_comp {f : M →ₗ[C] N} (hf : f ∘ₗ ψ = ψ' ∘ₗ f) :
    LinearMap.ker (ψ - 1) ≤ (LinearMap.ker (ψ' - 1)).comap f :=
  LinearMap.ker_le_comap_ker_of_apply_eq (sub_one_apply_of_comp_eq_comp hf)

/-- A linear map intertwining `ψ` and `ψ'` maps `range (ψ - 1)` into `range (ψ' - 1)`. -/
theorem range_sub_one_le_comap_of_comp_eq_comp {f : M →ₗ[C] N} (hf : f ∘ₗ ψ = ψ' ∘ₗ f) :
    LinearMap.range (ψ - 1) ≤ (LinearMap.range (ψ' - 1)).comap f :=
  LinearMap.range_le_comap_range_of_apply_eq (sub_one_apply_of_comp_eq_comp hf)

/-- The identification of `H¹` with `ker (ψ - 1)` is natural: the map induced by `f` on `H¹` is
the restriction of `f` to the `ψ`-fixed vectors. -/
theorem psiComplexHomologyOneIso_hom_naturality (f : M →ₗ[C] N) (hf : f ∘ₗ ψ = ψ' ∘ₗ f) :
    HomologicalComplex.homologyMap (psiComplexMap f hf) 1 ≫ ψ'.psiComplexHomologyOneIso.hom =
      ψ.psiComplexHomologyOneIso.hom ≫
        ModuleCat.ofHom (f.restrict (ker_sub_one_le_comap_of_comp_eq_comp hf)) := by
  have : Mono (ModuleCat.ofHom (LinearMap.ker (ψ' - 1)).subtype) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  rw [← cancel_mono (ModuleCat.ofHom (LinearMap.ker (ψ' - 1)).subtype),
    ← cancel_epi (ψ.psiComplex.homologyπ 1)]
  have h : ModuleCat.ofHom (f.restrict (ker_sub_one_le_comap_of_comp_eq_comp hf)) ≫
        ModuleCat.ofHom (LinearMap.ker (ψ' - 1)).subtype =
      ModuleCat.ofHom (LinearMap.ker (ψ - 1)).subtype ≫ ModuleCat.ofHom f :=
    ModuleCat.hom_ext (LinearMap.subtype_comp_restrict (ker_sub_one_le_comap_of_comp_eq_comp hf))
  simp [h]

/-- The identification of `H²` with `M ⧸ (ψ - 1) M` is natural: the map induced by `f` on `H²` is
the map of quotients induced by `f`. -/
theorem psiComplexHomologyTwoIso_inv_naturality (f : M →ₗ[C] N) (hf : f ∘ₗ ψ = ψ' ∘ₗ f) :
    ψ.psiComplexHomologyTwoIso.inv ≫ HomologicalComplex.homologyMap (psiComplexMap f hf) 2 =
      ModuleCat.ofHom ((LinearMap.range (ψ - 1)).mapQ _ f
        (range_sub_one_le_comap_of_comp_eq_comp hf)) ≫ ψ'.psiComplexHomologyTwoIso.inv := by
  have : Epi (ModuleCat.ofHom (LinearMap.range (ψ - 1)).mkQ) :=
    (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  rw [← cancel_mono (ψ'.psiComplex.homologyι 2),
    ← cancel_epi (ModuleCat.ofHom (LinearMap.range (ψ - 1)).mkQ)]
  have h : ModuleCat.ofHom (LinearMap.range (ψ - 1)).mkQ ≫
        ModuleCat.ofHom ((LinearMap.range (ψ - 1)).mapQ _ f
          (range_sub_one_le_comap_of_comp_eq_comp hf)) =
      ModuleCat.ofHom f ≫ ModuleCat.ofHom (LinearMap.range (ψ' - 1)).mkQ :=
    ModuleCat.hom_ext (Submodule.mapQ_mkQ _ _ _ (h := range_sub_one_le_comap_of_comp_eq_comp hf))
  simp [reassoc_of% h]

end Homology

end Module.End
