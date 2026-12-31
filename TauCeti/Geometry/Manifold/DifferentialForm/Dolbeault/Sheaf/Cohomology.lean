/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.ScalarAction
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Module
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Resolution
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# The Dolbeault theorem

Let `M` be a finite-dimensional, Hausdorff and `σ`-compact complex manifold and `F` a complex Banach
space. The sheaves `ℰ^(p,q)` of smooth `F`-valued forms of type `(p,q)` have no cohomology in
positive degrees, and the complex `ℰ^(p,0) ⟶ ℰ^(p,1) ⟶ ⋯` with the operators `∂bar` is exact in
positive degrees. So if `0 ⟶ G ⟶ ℰ^(p,0) ⟶ ℰ^(p,1)` is an exact sequence of sheaves of complex
vector spaces, then the cohomology `H^q(M, G)` is the Dolbeault cohomology `H^(p,q)_∂bar(M; F)`:
every `∂bar`-closed form of type `(p,q)` on `M` has a class in `H^q(M, G)`, every class is of this
form, and the class of a form is zero exactly when the form is `∂bar`-exact.

There are two cases.

* For `p = 0` and `F = ℂ`, the sheaf `G` is the sheaf `𝒪` of holomorphic functions, and
  `H^q(M, 𝒪) ≃ H^(0,q)_∂bar(M)`.
* For every `p`, the sheaf `G` can be taken to be the kernel of `∂bar : ℰ^(p,0) ⟶ ℰ^(p,1)`, whose
  sections are the `∂bar`-closed forms of type `(p,0)`.

Here `H^q(M, G)` is `CategoryTheory.Sheaf.H'`, over the open subset `⊤`, of the abelian sheaf
underlying `G`, with the structure of a complex vector space given by
`CategoryTheory.Sheaf.cohomologyModule`.

## Main declarations

* `TauCeti.Dolbeault.sheafClass`: the class in `H^q(M, G)` of a `∂bar`-closed form of type `(p,q)`,
  as a linear map. It is surjective (`TauCeti.Dolbeault.sheafClass_surjective`), and its kernel
  consists of the `∂bar`-exact forms (`TauCeti.Dolbeault.sheafClass_eq_zero_iff`).
* `TauCeti.Dolbeault.sheafCohomologyEquiv`: the linear equivalence of `H^q(M, G)` with
  `H^(p,q)_∂bar(M; F)`. It sends the class of a closed form to its Dolbeault class
  (`TauCeti.Dolbeault.sheafCohomologyEquiv_sheafClass`).
* `TauCeti.Dolbeault.structureSheafCohomologyEquiv`: **the Dolbeault theorem** for `𝒪`.
* `TauCeti.Dolbeault.kernelDelBarCohomologyEquiv`: the Dolbeault theorem for the kernel of `∂bar`
  on forms of type `(p,0)`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §3.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter IV, Section 6.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.Dolbeault

open SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### The Dolbeault complex as an acyclic resolution -/

section Augmentation

variable {p : ℕ} {G : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M)}
  {ι : G ⟶ typeFormsSheaf E M F p 0}

private theorem augmentation_comp_d (hι : ι ≫ typeFormsSheaf.delBar E M F p 0 = 0) :
    (ι ≫ (dolbeaultSheafComplexXIso p 0).inv) ≫ (dolbeaultSheafComplex E M F p).d 0 1 = 0 := by
  rw [Category.assoc, (Iso.eq_comp_inv _).2 (dolbeaultSheafComplex_d p 0), Category.assoc,
    Iso.inv_hom_id_assoc, reassoc_of% hι, Limits.zero_comp]

private theorem exact_augmentation {hι : ι ≫ typeFormsSheaf.delBar E M F p 0 = 0}
    (hG : (ShortComplex.mk ι (typeFormsSheaf.delBar E M F p 0) hι).Exact) :
    (ShortComplex.mk _ _ (augmentation_comp_d hι)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).2 hG
  exact ShortComplex.isoMk (Iso.refl _) (dolbeaultSheafComplexXIso p 0)
    (dolbeaultSheafComplexXIso p 1) (by simp) (dolbeaultSheafComplex_d p 0).symm

/-- The terms of the Dolbeault complex of sheaves have no cohomology in positive degrees. -/
private theorem subsingleton_H'_X [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M]
    (p j k : ℕ) : Subsingleton (((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex E M F p).X j)).H'.{0} (k + 1) (⊤ : Opens M)) := by
  have : TopCat.Sheaf.IsFine ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj ((dolbeaultSheafComplex E M F p).X j)) :=
    .of_iso ((sheafCompose _ (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).mapIso
      (dolbeaultSheafComplexXIso p j)).symm
  exact TopCat.Sheaf.IsFine.subsingleton_H'_top_of_pos (k + 1) k.succ_pos

/-- The global section of the Dolbeault complex of sheaves given by a closed form is killed by the
differential. -/
private def closedFormsToKer (p q : ℕ) : closedForms E M F p q →ₗ[ℂ]
    LinearMap.ker (((dolbeaultSheafComplex E M F p).d q (q + 1)).hom.app (op ⊤)).hom :=
  ((dolbeaultSheafComplex.globalSectionsEquiv p q).symm.toLinearMap ∘ₗ
    (closedForms E M F p q).subtype).codRestrict _ fun φ ↦
      (dolbeaultSheafComplex.globalSectionsEquiv p (q + 1)).injective <| by
        rw [map_zero]
        refine (dolbeaultSheafComplex.globalSectionsEquiv_d p q _).trans ?_
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        exact (mem_closedForms_iff_delBarType_eq_zero p q _).1 φ.property

private theorem coe_closedFormsToKer (p q : ℕ) (φ : closedForms E M F p q) :
    (closedFormsToKer p q φ).val = (dolbeaultSheafComplex.globalSectionsEquiv p q).symm φ.val :=
  rfl

private theorem closedFormsToKer_surjective (p q : ℕ) :
    Function.Surjective (closedFormsToKer (E := E) (M := M) (F := F) p q) := fun s ↦ by
  refine ⟨⟨dolbeaultSheafComplex.globalSectionsEquiv p q s.val,
    (mem_closedForms_iff_delBarType_eq_zero p q _).2 ?_⟩, Subtype.ext ?_⟩
  · refine (dolbeaultSheafComplex.globalSectionsEquiv_d p q _).symm.trans ?_
    exact (congrArg _ s.property).trans (map_zero _)
  · exact (dolbeaultSheafComplex.globalSectionsEquiv p q).symm_apply_apply _

/-- A closed form is a boundary in the complex of global sections exactly when it is exact. -/
private theorem coe_closedFormsToKer_mem_range_iff (p q : ℕ) (φ : closedForms E M F p q) :
    (closedFormsToKer p q φ).val ∈ LinearMap.range (((dolbeaultSheafComplex E M F p).d
      ((ComplexShape.up ℕ).prev q) q).hom.app (op ⊤)).hom ↔ φ.val ∈ exactForms E M F p q := by
  rw [coe_closedFormsToKer]
  cases q with
  | zero =>
    rw [CochainComplex.prev_nat_zero, (dolbeaultSheafComplex E M F p).shape 0 0 (by simp),
      exactForms_zero, Submodule.mem_bot, ← (dolbeaultSheafComplex.globalSectionsEquiv p
        0).symm.map_eq_zero_iff]
    exact ⟨fun ⟨t, ht⟩ ↦ ht.symm, fun h ↦ ⟨0, h.symm⟩⟩
  | succ q =>
    rw [CochainComplex.prev_nat_succ, mem_exactForms_succ]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨dolbeaultSheafComplex.globalSectionsEquiv p q t, ?_⟩,
      fun ⟨ψ, hψ⟩ ↦ ⟨(dolbeaultSheafComplex.globalSectionsEquiv p q).symm ψ,
        (dolbeaultSheafComplex.globalSectionsEquiv p (q + 1)).injective ?_⟩⟩
    · rw [← coe_delBarType, ← dolbeaultSheafComplex.globalSectionsEquiv_d]
      exact congrArg Subtype.val ((congrArg _ ht).trans (LinearEquiv.apply_symm_apply _ _))
    · refine (dolbeaultSheafComplex.globalSectionsEquiv_d p q _).trans (Subtype.ext ?_)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, coe_delBarType, hψ]

end Augmentation

/-! ### Sheaf cohomology and Dolbeault cohomology -/

section Comparison

-- Instance search finds the first three instances. They are variables because they occur in the
-- type of `Sheaf.H'`, and Lean abstracts compound proof terms in the bodies of definitions but not
-- in their types; comparing the two forms is slow.
variable [HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})]
  [(Opens.grothendieckTopology (TopCat.of M)).HasSheafCompose
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})]
  [FiniteDimensional ℂ E] [CompleteSpace F] {p : ℕ}
  {G : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M)} (ι : G ⟶ typeFormsSheaf E M F p 0) [Mono ι]
  {hι : ι ≫ typeFormsSheaf.delBar E M F p 0 = 0}
  (hG : (ShortComplex.mk ι (typeFormsSheaf.delBar E M F p 0) hι).Exact) (q : ℕ)

/-- **The class of a closed form in sheaf cohomology.** For an exact sequence
`0 ⟶ G ⟶ ℰ^(p,0) ⟶ ℰ^(p,1)` of sheaves of complex vector spaces on a complex manifold `M`, a
`∂bar`-closed form of type `(p,q)` on `M` has a class in `H^q(M, G)`. -/
def sheafClass : closedForms E M F p q →ₗ[ℂ]
    ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj G).H'.{0} q (⊤ : Opens M) :=
  Sheaf.H'.resolutionClassLinear (ι ≫ (dolbeaultSheafComplexXIso p 0).inv) (augmentation_comp_d hι)
    (exact_augmentation hG) (dolbeaultSheafComplex.exactAt_succ p) (⊤ : Opens M) q ∘ₗ
      closedFormsToKer p q

/-- The class of a closed form `φ` is `CategoryTheory.Sheaf.H'.resolutionClassLinear` of the global
section `s` of the Dolbeault complex of sheaves given by `φ`. -/
theorem sheafClass_eq_resolutionClassLinear
    (h₀ : (ι ≫ (dolbeaultSheafComplexXIso p 0).inv) ≫ (dolbeaultSheafComplex E M F p).d 0 1 = 0)
    (h₁ : (ShortComplex.mk _ _ h₀).Exact) (φ : closedForms E M F p q)
    (s : LinearMap.ker (((dolbeaultSheafComplex E M F p).d q (q + 1)).hom.app (op ⊤)).hom)
    (hs : dolbeaultSheafComplex.globalSectionsEquiv p q s.val = φ.val) :
    sheafClass ι hG q φ = Sheaf.H'.resolutionClassLinear _ h₀ h₁
      (dolbeaultSheafComplex.exactAt_succ p) (⊤ : Opens M) q s :=
  congrArg (Sheaf.H'.resolutionClassLinear _ h₀ h₁ _ _ q) <| Subtype.ext <|
    (dolbeaultSheafComplex.globalSectionsEquiv p q).symm_apply_eq.2 hs.symm

variable [T2Space M] [SigmaCompactSpace M]

/-- Every class in `H^q(M, G)` is the class of a `∂bar`-closed form of type `(p,q)`. -/
theorem sheafClass_surjective : Function.Surjective (sheafClass ι hG q) :=
  (Sheaf.H'.resolutionClassLinear_surjective _ _ _ _ _ (subsingleton_H'_X p) q).comp
    (closedFormsToKer_surjective p q)

/-- A `∂bar`-closed form has zero class in `H^q(M, G)` exactly when it is `∂bar`-exact. -/
@[simp]
theorem sheafClass_eq_zero_iff (φ : closedForms E M F p q) :
    sheafClass ι hG q φ = 0 ↔ φ.val ∈ exactForms E M F p q :=
  (Sheaf.H'.resolutionClassLinear_eq_zero_iff _ _ _ _ _ (subsingleton_H'_X p) q _).trans
    (coe_closedFormsToKer_mem_range_iff p q φ)

/-- **Sheaf cohomology is Dolbeault cohomology.** Let `0 ⟶ G ⟶ ℰ^(p,0) ⟶ ℰ^(p,1)` be an exact
sequence of sheaves of complex vector spaces on a finite-dimensional, Hausdorff and `σ`-compact
complex manifold `M`, where `ℰ^(p,q)` is the sheaf of smooth forms of type `(p,q)` with values in a
complex Banach space `F`. Then `H^q(M, G)` is the Dolbeault cohomology `H^(p,q)_∂bar(M; F)`. The
class of a closed form corresponds to its Dolbeault class
(`TauCeti.Dolbeault.sheafCohomologyEquiv_sheafClass`). -/
def sheafCohomologyEquiv :
    ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj G).H'.{0} q (⊤ : Opens M) ≃ₗ[ℂ]
        dolbeaultCohomology E M F p q :=
  (sheafClass ι hG q).equivOfSurjectiveOfKerEq (dolbeaultCohomology.mk p q)
    (sheafClass_surjective ι hG q) (dolbeaultCohomology.mk_surjective p q) <| by
      ext φ
      rw [LinearMap.mem_ker, LinearMap.mem_ker, sheafClass_eq_zero_iff,
        dolbeaultCohomology.mk_eq_zero_iff]

/-- `TauCeti.Dolbeault.sheafCohomologyEquiv` sends the class of a closed form in sheaf cohomology to
its class in Dolbeault cohomology. -/
@[simp]
theorem sheafCohomologyEquiv_sheafClass (φ : closedForms E M F p q) :
    sheafCohomologyEquiv ι hG q (sheafClass ι hG q φ) = dolbeaultCohomology.mk p q φ :=
  LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ φ

/-- The inverse of `TauCeti.Dolbeault.sheafCohomologyEquiv` sends the Dolbeault class of a closed
form to its class in sheaf cohomology. -/
@[simp]
theorem sheafCohomologyEquiv_symm_mk (φ : closedForms E M F p q) :
    (sheafCohomologyEquiv ι hG q).symm (dolbeaultCohomology.mk p q φ) = sheafClass ι hG q φ := by
  rw [LinearEquiv.symm_apply_eq, sheafCohomologyEquiv_sheafClass]

variable (E M) in
/-- **The Dolbeault theorem.** On a finite-dimensional, Hausdorff and `σ`-compact complex manifold
`M`, the cohomology `H^q(M, 𝒪)` of the sheaf of holomorphic functions is the Dolbeault cohomology
`H^(0,q)_∂bar(M)`, as a complex vector space. -/
def structureSheafCohomologyEquiv :
    ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        (holomorphicStructureSheafModules 𝓘(ℂ, E) M)).H'.{0} q (⊤ : Opens M) ≃ₗ[ℂ]
          dolbeaultCohomology E M ℂ 0 q :=
  sheafCohomologyEquiv (typeFormsSheaf.holomorphicInclusion E M)
    typeFormsSheaf.exact_holomorphicInclusion q

variable (E M F p) in
/-- **The Dolbeault theorem for forms of type `(p,0)`.** On a finite-dimensional, Hausdorff and
`σ`-compact complex manifold `M`, the cohomology in degree `q` of the kernel of `∂bar` on the sheaf
of smooth forms of type `(p,0)` is the Dolbeault cohomology `H^(p,q)_∂bar(M; F)`. -/
def kernelDelBarCohomologyEquiv :
    ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        (Limits.kernel (typeFormsSheaf.delBar E M F p 0))).H'.{0} q (⊤ : Opens M) ≃ₗ[ℂ]
          dolbeaultCohomology E M F p q :=
  sheafCohomologyEquiv (Limits.kernel.ι _) (ShortComplex.exact_kernel _) q

end Comparison

end TauCeti.Dolbeault
