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
  on forms of type `(p,0)`. Both send the class of a closed form to its Dolbeault class.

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

universe t u v w

/-! ### The class of a closed form -/

section Class

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type (max u v w)} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F]

-- Instance search finds the first three instances in universe zero. They are variables because they
-- occur in the type of `Sheaf.H'`, and Lean abstracts compound proof terms in the bodies of
-- definitions but not in their types; comparing the two forms is slow.
-- That forgetting the module structures preserves homology is found when `M` is in universe zero,
-- the universe of `ℂ`.
variable [HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{max u v w}]
  [HasExt.{t} (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{max u v w})]
  [(Opens.grothendieckTopology (TopCat.of M)).HasSheafCompose
    (forget₂ (ModuleCat.{max u v w} ℂ) AddCommGrpCat.{max u v w})]
  [(sheafCompose (Opens.grothendieckTopology (TopCat.of M))
    (forget₂ (ModuleCat.{max u v w} ℂ) AddCommGrpCat.{max u v w})).PreservesHomology]
  [FiniteDimensional ℂ E] [CompleteSpace F] {p : ℕ}
  {G : TopCat.Sheaf (ModuleCat.{max u v w} ℂ) (TopCat.of M)}
  (ι : G ⟶ typeFormsSheaf E M F p 0) [Mono ι]
  {hι : ι ≫ typeFormsSheaf.delBar E M F p 0 = 0}
  (hG : (ShortComplex.mk ι (typeFormsSheaf.delBar E M F p 0) hι).Exact) (q : ℕ)

/-- **The class of a closed form in sheaf cohomology.** For an exact sequence
`0 ⟶ G ⟶ ℰ^(p,0) ⟶ ℰ^(p,1)` of sheaves of complex vector spaces on a finite-dimensional complex
manifold `M`, a `∂bar`-closed form of type `(p,q)` on `M` has a class in `H^q(M, G)`. -/
def sheafClass : closedForms E M F p q →ₗ[ℂ]
    ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{max u v w} ℂ) AddCommGrpCat.{max u v w})).obj G).H'.{t} q
        (⊤ : Opens M) :=
  Sheaf.H'.resolutionClassLinear (ι ≫ (dolbeaultSheafComplexXIso p 0).inv)
    (dolbeaultSheafComplex.augmentation_comp_d hι) (dolbeaultSheafComplex.exact_augmentation hG)
    (dolbeaultSheafComplex.exactAt_succ p) (⊤ : Opens M) q ∘ₗ
      (dolbeaultSheafComplex.closedFormsEquiv p q).symm.toLinearMap

/-- The class of a closed form `φ` is `CategoryTheory.Sheaf.H'.resolutionClassLinear` of the global
section of the Dolbeault complex of sheaves given by `φ`. -/
theorem sheafClass_eq_resolutionClassLinear (φ : closedForms E M F p q) :
    sheafClass.{t, u, v, w} ι hG q φ = Sheaf.H'.resolutionClassLinear
      (ι ≫ (dolbeaultSheafComplexXIso p 0).inv)
      (dolbeaultSheafComplex.augmentation_comp_d hι) (dolbeaultSheafComplex.exact_augmentation hG)
      (dolbeaultSheafComplex.exactAt_succ p) (⊤ : Opens M) q
      ((dolbeaultSheafComplex.closedFormsEquiv p q).symm φ) :=
  (rfl)

end Class

/-! ### The comparison with Dolbeault cohomology -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})]
  [(Opens.grothendieckTopology (TopCat.of M)).HasSheafCompose
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})] {p : ℕ}
  {G : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M)} (ι : G ⟶ typeFormsSheaf E M F p 0) [Mono ι]
  {hι : ι ≫ typeFormsSheaf.delBar E M F p 0 = 0}
  (hG : (ShortComplex.mk ι (typeFormsSheaf.delBar E M F p 0) hι).Exact) (q : ℕ)

/-- If `M` is Hausdorff and `σ`-compact, then every class in `H^q(M, G)` is the class of a
`∂bar`-closed form of type `(p,q)`. -/
theorem sheafClass_surjective : Function.Surjective (sheafClass ι hG q) :=
  (Sheaf.H'.resolutionClassLinear_surjective _ _ _ _ _
    (fun j k ↦ dolbeaultSheafComplex.subsingleton_H'_X_top_of_pos p j _ k.succ_pos) q).comp
      (dolbeaultSheafComplex.closedFormsEquiv p q).symm.surjective

/-- If `M` is Hausdorff and `σ`-compact, then a `∂bar`-closed form has zero class in `H^q(M, G)`
exactly when it is `∂bar`-exact. -/
@[simp]
theorem sheafClass_eq_zero_iff (φ : closedForms E M F p q) :
    sheafClass ι hG q φ = 0 ↔ φ.val ∈ exactForms E M F p q := by
  rw [sheafClass_eq_resolutionClassLinear, Sheaf.H'.resolutionClassLinear_eq_zero_iff _ _ _ _ _
    (fun j k ↦ dolbeaultSheafComplex.subsingleton_H'_X_top_of_pos p j _ k.succ_pos),
    dolbeaultSheafComplex.coe_closedFormsEquiv_symm_apply,
    dolbeaultSheafComplex.globalSectionsEquiv_symm_mem_range_iff]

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

/-- `TauCeti.Dolbeault.structureSheafCohomologyEquiv` is the case `𝒪 ⟶ ℰ^(0,0)` of
`TauCeti.Dolbeault.sheafCohomologyEquiv`. -/
theorem structureSheafCohomologyEquiv_eq_sheafCohomologyEquiv :
    structureSheafCohomologyEquiv E M q =
      sheafCohomologyEquiv (typeFormsSheaf.holomorphicInclusion E M)
        typeFormsSheaf.exact_holomorphicInclusion q :=
  (rfl)

/-- `TauCeti.Dolbeault.structureSheafCohomologyEquiv` sends the class of a closed form in
`H^q(M, 𝒪)` to its Dolbeault class. -/
@[simp]
theorem structureSheafCohomologyEquiv_sheafClass (φ : closedForms E M ℂ 0 q) :
    structureSheafCohomologyEquiv E M q
      (sheafClass (typeFormsSheaf.holomorphicInclusion E M)
        typeFormsSheaf.exact_holomorphicInclusion q φ) =
        dolbeaultCohomology.mk 0 q φ :=
  sheafCohomologyEquiv_sheafClass _ _ q φ

/-- The inverse of `TauCeti.Dolbeault.structureSheafCohomologyEquiv` sends the Dolbeault class of a
closed form to its class in sheaf cohomology. -/
@[simp]
theorem structureSheafCohomologyEquiv_symm_mk (φ : closedForms E M ℂ 0 q) :
    (structureSheafCohomologyEquiv E M q).symm (dolbeaultCohomology.mk 0 q φ) =
      sheafClass (typeFormsSheaf.holomorphicInclusion E M)
        typeFormsSheaf.exact_holomorphicInclusion q φ :=
  sheafCohomologyEquiv_symm_mk _ _ q φ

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

/-- `TauCeti.Dolbeault.kernelDelBarCohomologyEquiv` is the case of the kernel of `∂bar` of
`TauCeti.Dolbeault.sheafCohomologyEquiv`. -/
theorem kernelDelBarCohomologyEquiv_eq_sheafCohomologyEquiv :
    kernelDelBarCohomologyEquiv E M F p q =
      sheafCohomologyEquiv (Limits.kernel.ι (typeFormsSheaf.delBar E M F p 0))
        (ShortComplex.exact_kernel _) q :=
  (rfl)

/-- `TauCeti.Dolbeault.kernelDelBarCohomologyEquiv` sends the class of a closed form in
sheaf cohomology to its Dolbeault class. -/
@[simp]
theorem kernelDelBarCohomologyEquiv_sheafClass (φ : closedForms E M F p q) :
    kernelDelBarCohomologyEquiv E M F p q
      (sheafClass (Limits.kernel.ι (typeFormsSheaf.delBar E M F p 0))
        (ShortComplex.exact_kernel _) q φ) =
        dolbeaultCohomology.mk p q φ :=
  sheafCohomologyEquiv_sheafClass _ _ q φ

/-- The inverse of `TauCeti.Dolbeault.kernelDelBarCohomologyEquiv` sends the Dolbeault class of a
closed form to its class in sheaf cohomology. -/
@[simp]
theorem kernelDelBarCohomologyEquiv_symm_mk (φ : closedForms E M F p q) :
    (kernelDelBarCohomologyEquiv E M F p q).symm (dolbeaultCohomology.mk p q φ) =
      sheafClass (Limits.kernel.ι (typeFormsSheaf.delBar E M F p 0))
        (ShortComplex.exact_kernel _) q φ :=
  sheafCohomologyEquiv_symm_mk _ _ q φ

end TauCeti.Dolbeault
