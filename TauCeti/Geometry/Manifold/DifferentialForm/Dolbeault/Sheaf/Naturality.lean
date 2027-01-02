/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Cohomology
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Functoriality
public import TauCeti.Topology.Sheaves.Cohomology.LinearComap
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Naturality of the Dolbeault theorem

Let `f : M → M'` be a holomorphic map of complex manifolds. On Dolbeault cohomology, `f` induces the
pullback of classes of forms `TauCeti.dolbeaultCohomology.map`. On sheaf cohomology, `f` and the
morphism `𝒪_M' ⟶ f_* 𝒪_M` given by composition with `f` induce a complex-linear map
`H^q(M', 𝒪) → H^q(M, 𝒪)`, which is `TopCat.Hom.cohomologyComapLinear`. This file shows that the
Dolbeault isomorphisms `H^q(M, 𝒪) ≃ H^(0,q)_∂bar(M)` and `H^q(M', 𝒪) ≃ H^(0,q)_∂bar(M')` identify
the two maps.

The proof is on the level of forms. Pullback along `f` maps the Dolbeault complex of sheaves of `M'`
to the direct image of that of `M`, and it extends the map on holomorphic functions. So the class in
`H^q(M', 𝒪)` of a `∂bar`-closed form `α` is sent to the class of `f^* α`.

As for `TauCeti.Dolbeault.sheafClass`, the argument applies to all exact sequences
`0 ⟶ G ⟶ ℰ^(p,0)_M ⟶ ℰ^(p,1)_M` and `0 ⟶ G' ⟶ ℰ^(p,0)_M' ⟶ ℰ^(p,1)_M'` and every morphism
`φ : G' ⟶ f_* G` which is compatible with the pullback of forms. The second case is that of the
kernels of `∂bar` on forms of type `(p,0)`, for every `p`.

## Main declarations

* `TauCeti.Dolbeault.cohomologyComapLinear_sheafClass`: the map on sheaf cohomology induced by `φ`
  sends the class of a closed form to the class of its pullback.
* `TauCeti.Dolbeault.sheafCohomologyEquiv_cohomologyComapLinear`: under
  `TauCeti.Dolbeault.sheafCohomologyEquiv` it is the pullback on Dolbeault cohomology.
* `TauCeti.Dolbeault.structureSheafCohomologyEquiv_cohomologyComapLinear`: **naturality of the
  Dolbeault theorem** for the sheaf of holomorphic functions.
* `TauCeti.Dolbeault.kernelDelBarCohomologyEquiv_cohomologyComapLinear`: naturality of the Dolbeault
  theorem for the kernel of `∂bar` on forms of type `(p,0)`. The morphism of coefficients is
  `TauCeti.Dolbeault.kernelDelBarComap`.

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

universe u v w

/-! ### The class of a closed form -/

section Class

variable {E E' : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {M M' : Type (max u v w)} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

-- As for `TauCeti.Dolbeault.sheafClass`, the instances on the abelian sheaves are variables.
variable [HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{max u v w}]
  [HasSheafify (Opens.grothendieckTopology (TopCat.of M')) AddCommGrpCat.{max u v w}]
  [HasExt.{max u v w}
    (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{max u v w})]
  [HasExt.{max u v w}
    (Sheaf (Opens.grothendieckTopology (TopCat.of M')) AddCommGrpCat.{max u v w})]
  [(Opens.grothendieckTopology (TopCat.of M)).HasSheafCompose
    (forget₂ (ModuleCat.{max u v w} ℂ) AddCommGrpCat.{max u v w})]
  [(Opens.grothendieckTopology (TopCat.of M')).HasSheafCompose
    (forget₂ (ModuleCat.{max u v w} ℂ) AddCommGrpCat.{max u v w})]
  [(sheafCompose (Opens.grothendieckTopology (TopCat.of M))
    (forget₂ (ModuleCat.{max u v w} ℂ) AddCommGrpCat.{max u v w})).PreservesHomology]
  [(sheafCompose (Opens.grothendieckTopology (TopCat.of M'))
    (forget₂ (ModuleCat.{max u v w} ℂ) AddCommGrpCat.{max u v w})).PreservesHomology]
  {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
  (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) {p : ℕ}
  {G : TopCat.Sheaf (ModuleCat.{max u v w} ℂ) (TopCat.of M)}
  {G' : TopCat.Sheaf (ModuleCat.{max u v w} ℂ) (TopCat.of M')}
  (ι : G ⟶ typeFormsSheaf.{max u v w, v, w} E M F p 0) [Mono ι]
  {hι : ι ≫ typeFormsSheaf.delBar E M F p 0 = 0}
  (hG : (ShortComplex.mk ι (typeFormsSheaf.delBar E M F p 0) hι).Exact)
  (ι' : G' ⟶ typeFormsSheaf.{max u v w, v, w} E' M' F p 0) [Mono ι']
  {hι' : ι' ≫ typeFormsSheaf.delBar E' M' F p 0 = 0}
  (hG' : (ShortComplex.mk ι' (typeFormsSheaf.delBar E' M' F p 0) hι').Exact)
  (φ : G' ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ)
    (TopCat.ofHom ⟨f, hf.continuous⟩)).obj G)
  (hφ : ι' ≫ typeFormsSheaf.comap hf hJ p 0 =
    φ ≫ (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ)
      (TopCat.ofHom ⟨f, hf.continuous⟩)).map ι) (q : ℕ)

include hφ in
/-- **Pullback of the class of a closed form.** Let `f : M → M'` be a holomorphic map, and let
`φ : G' ⟶ f_* G` be compatible with the pullback of forms of type `(p,0)`. Then the map
`H^q(M', G') → H^q(M, G)` induced by `φ` sends the class of a `∂bar`-closed form `α` of type `(p,q)`
to the class of `f^* α`. -/
theorem cohomologyComapLinear_sheafClass (α : closedForms E' M' F p q) :
    (TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComapLinear φ q
        (sheafClass.{max u v w, u, v, w} ι' hG' q α) =
      sheafClass.{max u v w, u, v, w} ι hG q (closedForms.mpullback hf hJ p q α) := by
  rw [sheafClass_eq_resolutionClassLinear, sheafClass_eq_resolutionClassLinear]
  refine (TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComapLinear_resolutionClassLinear
    _ _ _ _ _ _ _ _ (dolbeaultSheafComplex.comapX hf hJ p)
    (dolbeaultSheafComplex.d_comp_comapX hf hJ p) ?_ _ _ ?_
  · rw [dolbeaultSheafComplex.comapX_eq, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.map_comp, reassoc_of% hφ]
  · rw [dolbeaultSheafComplex.coe_closedFormsEquiv_symm_apply,
      dolbeaultSheafComplex.coe_closedFormsEquiv_symm_apply]
    -- the sections of the direct image over `⊤` are the sections over `⊤` by definition
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    refine Eq.trans ?_ (dolbeaultSheafComplex.globalSectionsEquiv_comapX hf hJ p q _).symm
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext ((closedForms.coe_mpullback hf hJ p q α).trans
      (coe_mpullbackType hf hJ p q α.val).symm)

end Class

/-! ### The kernel of `∂bar` on forms of type `(p,0)` -/

section Kernel

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M M' : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : M → M'}

/-- Pullback of `∂bar`-closed forms of type `(p,0)` along a holomorphic map `f : M → M'`, as a
morphism from the kernel of `∂bar` on `M'` to the direct image of the kernel of `∂bar` on `M`. -/
def kernelDelBarComap (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p : ℕ) :
    Limits.kernel (typeFormsSheaf.delBar E' M' F p 0) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (Limits.kernel (typeFormsSheaf.delBar E M F p 0)) :=
  Limits.kernel.map _ _ (typeFormsSheaf.comap hf hJ p 0) (typeFormsSheaf.comap hf hJ p 1)
      (typeFormsSheaf.delBar_comp_comap hf hJ p 0) ≫
    (Limits.PreservesKernel.iso _ _).inv

/-- The morphism `TauCeti.Dolbeault.kernelDelBarComap` is the restriction of the pullback of forms
of type `(p,0)` to the kernels of `∂bar`. -/
@[reassoc]
theorem kernelDelBarComap_comp_map_ι (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p : ℕ) :
    kernelDelBarComap hf hJ p ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
          (Limits.kernel.ι (typeFormsSheaf.delBar E M F p 0)) =
      Limits.kernel.ι (typeFormsSheaf.delBar E' M' F p 0) ≫ typeFormsSheaf.comap hf hJ p 0 := by
  rw [kernelDelBarComap, Category.assoc, Limits.PreservesKernel.iso_inv_ι, Limits.kernel.lift_ι]

end Kernel

/-! ### The comparison with Dolbeault cohomology -/

section Comparison

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {M M' : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  [T2Space M'] [SigmaCompactSpace M']
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}]
  [HasSheafify (Opens.grothendieckTopology (TopCat.of M')) AddCommGrpCat.{0}]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology (TopCat.of M')) AddCommGrpCat.{0})]
  [(Opens.grothendieckTopology (TopCat.of M)).HasSheafCompose
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})]
  [(Opens.grothendieckTopology (TopCat.of M')).HasSheafCompose
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})]
  {f : M → M'}

section General

variable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
  (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) {p : ℕ}
  {G : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M)}
  {G' : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M')}
  (ι : G ⟶ typeFormsSheaf E M F p 0) [Mono ι]
  {hι : ι ≫ typeFormsSheaf.delBar E M F p 0 = 0}
  (hG : (ShortComplex.mk ι (typeFormsSheaf.delBar E M F p 0) hι).Exact)
  (ι' : G' ⟶ typeFormsSheaf E' M' F p 0) [Mono ι']
  {hι' : ι' ≫ typeFormsSheaf.delBar E' M' F p 0 = 0}
  (hG' : (ShortComplex.mk ι' (typeFormsSheaf.delBar E' M' F p 0) hι').Exact)
  (φ : G' ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).obj G)
  (hφ : ι' ≫ typeFormsSheaf.comap hf hJ p 0 = φ ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map ι) (q : ℕ)

include hφ in
/-- **The comparison of sheaf cohomology with Dolbeault cohomology is natural.** Let `f : M → M'` be
a holomorphic map, and let `φ : G' ⟶ f_* G` be compatible with the pullback of forms of type
`(p,0)`. Under `TauCeti.Dolbeault.sheafCohomologyEquiv`, the map `H^q(M', G') → H^q(M, G)` induced
by `φ` is the pullback `H^(p,q)_∂bar(M'; F) → H^(p,q)_∂bar(M; F)` of Dolbeault classes along `f`. -/
theorem sheafCohomologyEquiv_cohomologyComapLinear
    (x : ((sheafCompose (Opens.grothendieckTopology (TopCat.of M'))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj G').H'.{0} q (⊤ : Opens M')) :
    sheafCohomologyEquiv ι hG q
        ((TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComapLinear φ q x) =
      dolbeaultCohomology.map hf hJ p q (sheafCohomologyEquiv ι' hG' q x) := by
  obtain ⟨α, rfl⟩ := sheafClass_surjective ι' hG' q x
  rw [sheafCohomologyEquiv_sheafClass, dolbeaultCohomology.map_mk,
    ← sheafCohomologyEquiv_sheafClass ι hG q]
  exact congrArg (sheafCohomologyEquiv ι hG q)
    (cohomologyComapLinear_sheafClass.{0, 0, 0} hf hJ ι hG ι' hG' φ hφ q α)

end General

/-- **Naturality of the Dolbeault theorem for forms of type `(p,0)`.** For a holomorphic map
`f : M → M'`, the map on the cohomology of the kernels of `∂bar` induced by the pullback of forms
corresponds to the pullback `H^(p,q)_∂bar(M'; F) → H^(p,q)_∂bar(M; F)` of Dolbeault classes. -/
theorem kernelDelBarCohomologyEquiv_cohomologyComapLinear (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (x : ((sheafCompose (Opens.grothendieckTopology (TopCat.of M'))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        (Limits.kernel (typeFormsSheaf.delBar E' M' F p 0))).H'.{0} q (⊤ : Opens M')) :
    kernelDelBarCohomologyEquiv E M F p q
        ((TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComapLinear
          (kernelDelBarComap hf hJ p) q x) =
      dolbeaultCohomology.map hf hJ p q (kernelDelBarCohomologyEquiv E' M' F p q x) := by
  rw [kernelDelBarCohomologyEquiv_eq_sheafCohomologyEquiv,
    kernelDelBarCohomologyEquiv_eq_sheafCohomologyEquiv]
  exact sheafCohomologyEquiv_cohomologyComapLinear hf hJ _ _ _ _ _
    (kernelDelBarComap_comp_map_ι hf hJ p).symm q x

/-- **Naturality of the Dolbeault theorem.** For a holomorphic map `f : M → M'`, the map
`H^q(M', 𝒪) → H^q(M, 𝒪)` induced by composition of holomorphic functions with `f` corresponds under
the Dolbeault theorem to the pullback `H^(0,q)_∂bar(M') → H^(0,q)_∂bar(M)` of Dolbeault classes. -/
theorem structureSheafCohomologyEquiv_cohomologyComapLinear
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f) (q : ℕ)
    (x : ((sheafCompose (Opens.grothendieckTopology (TopCat.of M'))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        (holomorphicStructureSheafModules 𝓘(ℂ, E') M')).H'.{0} q (⊤ : Opens M')) :
    structureSheafCohomologyEquiv E M q
        ((TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComapLinear
          (holomorphicStructureSheafModules.sheafHomOfContMDiff hf) q x) =
      dolbeaultCohomology.map (by
          simpa only [modelWithCornersSelf_restrictScalars] using
            (hf.restrictScalars ℝ).of_le le_top)
        (isPseudoholomorphic_ofComplexManifold_iff.2 (hf.mdifferentiable (by simp))) 0 q
          (structureSheafCohomologyEquiv E' M' q x) := by
  rw [structureSheafCohomologyEquiv_eq_sheafCohomologyEquiv,
    structureSheafCohomologyEquiv_eq_sheafCohomologyEquiv]
  exact sheafCohomologyEquiv_cohomologyComapLinear _ _ _ _ _ _ _
    (typeFormsSheaf.holomorphicInclusion_comp_comap.{0, 0} hf) q x

end Comparison

end TauCeti.Dolbeault
