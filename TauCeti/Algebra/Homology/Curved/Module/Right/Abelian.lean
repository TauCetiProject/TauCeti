/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Kernel
public import TauCeti.Algebra.Homology.Curved.Module.Right.Cokernel
public import TauCeti.Algebra.Homology.Curved.Module.Right.Biproduct
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The closed category of curved right modules is abelian

Kernels and cokernels carry their inherited differentials. The faithful graded forgetful
functor preserves these constructions and reflects isomorphisms. The coimage-to-image
comparison in the closed category is an isomorphism, as detected in the abelian graded module
category. This characterizes the abelian structure on the closed category of curved modules.

The graded forgetful functor preserves finite limits and colimits. Short exactness of a short
complex of closed morphisms is therefore equivalent to injectivity, surjectivity, and exactness of
the underlying right-linear maps (`shortExact_iff`), a closed morphism with bijective underlying
map is an isomorphism (`isIso_of_bijective`), and the kernel of an epimorphism yields a
short exact sequence (`shortExact_kernelι`), as does the cokernel of a monomorphism
(`shortExact_cokernelπ`). This ambient abelian category and its forgetful
functor support the graded-split exact structure on curved modules.

## References

* The Tau Ceti contributors, `TauCeti.Algebra.Category.GradedModuleCat.Abelian`.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Section 7.6.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed category keeps the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w}

/-- The closed category's coimage-to-image comparison is an isomorphism. -/
noncomputable instance
    {M N : ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (CurvedDGRightModuleCat.{u, u, u} h)}
    (f : M ⟶ N) : IsIso (Abelian.coimageImageComparison f) := by
  have := IsIso.of_isIso_fac_right
    (Abelian.PreservesCoimage.hom_coimageImageComparison (forgetDifferential (h := h)) f).symm
  exact isIso_of_reflects_iso _ (forgetDifferential (h := h))

/-- The closed category of curved right modules is abelian, as detected by graded modules. -/
noncomputable instance instAbelianClosedCategory : Abelian
    (ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (CurvedDGRightModuleCat.{u, u, u} h)) :=
  Abelian.ofCoimageImageComparisonIsIso

/-- The graded forgetful functor preserves finite limits of closed curved-module diagrams. -/
noncomputable instance : PreservesFiniteLimits (forgetDifferential (h := h)) :=
  Functor.preservesFiniteLimits_of_preservesKernels _

/-- The graded forgetful functor preserves finite colimits of closed curved-module diagrams. -/
noncomputable instance : PreservesFiniteColimits (forgetDifferential (h := h)) :=
  Functor.preservesFiniteColimits_of_preservesCokernels _

/-- A short complex of closed morphisms of curved right modules is short exact if and only if
its underlying maps are injective, surjective, and exact. -/
theorem shortExact_iff
    {S : ShortComplex
      (ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (CurvedDGRightModuleCat.{u, u, u} h))} :
    S.ShortExact ↔
      Function.Injective (closedHom S.f) ∧
        Function.Surjective (closedHom S.g) ∧
        Function.Exact (closedHom S.f) (closedHom S.g) := by
  let F := forgetDifferential (h := h)
  constructor
  · intro hS
    have hS' := hS.map_of_exact F
    exact ⟨(GradedModuleCat.mono_iff_injective _).1 hS'.mono_f,
      (GradedModuleCat.epi_iff_surjective _).1 hS'.epi_g,
      GradedModuleCat.exact_iff.1 hS'.exact⟩
  · rintro ⟨hf, hg, hex⟩
    have : Mono S.f := F.mono_of_mono_map ((GradedModuleCat.mono_iff_injective _).2 hf)
    have : Epi S.g := F.epi_of_epi_map ((GradedModuleCat.epi_iff_surjective _).2 hg)
    exact { exact := (S.exact_map_iff_of_faithful F).1 (GradedModuleCat.exact_iff.2 hex) }

/-- A closed morphism of curved right modules whose underlying map is bijective is an
isomorphism in the closed category. -/
theorem isIso_of_bijective {M N : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)
    (hf : Function.Bijective (closedHom f)) : IsIso f :=
  have : IsIso ((forgetDifferential (h := h)).map f) :=
    (GradedModuleCat.isIso_iff_bijective _).2 (by rwa [forgetDifferential_map_hom])
  isIso_of_reflects_iso f (forgetDifferential (h := h))

/-- For an epimorphism `g` in the closed category of curved right modules, the short complex
`kernelObj g ⟶ Q ⟶ M` is short exact. -/
theorem shortExact_kernelι {Q M : CurvedDGRightModuleCat.{u, u, u} h}
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Q ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) [Epi g] :
    (ShortComplex.mk (kernelι g) g (kernelι_comp g)).ShortExact := by
  let e : KernelFork.ofι (kernelι g) (kernelι_comp g) ≅ kernelCone g :=
    Fork.ext (eqToIso (kernelCone_pt g).symm) (by simp)
  have hlim : IsLimit (KernelFork.ofι (kernelι g) (kernelι_comp g)) :=
    (IsLimit.equivIsoLimit e).symm (kernelIsLimit g)
  have : Mono (kernelι g) := mono_of_isLimit_fork hlim
  exact { exact := ShortComplex.exact_of_f_is_kernel _ hlim }

/-- For a monomorphism `f` in the closed category of curved right modules, the short complex
`K ⟶ Q ⟶ cokernelObj f` is short exact. -/
theorem shortExact_cokernelπ {K Q : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) K ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Q) [Mono f] :
    (ShortComplex.mk f (cokernelπ f) (comp_cokernelπ f)).ShortExact := by
  let e : CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f) ≅ cokernelCocone f :=
    Cofork.ext (eqToIso (cokernelCocone_pt f).symm) (by
      rw [eqToIso.hom, Cofork.π_ofπ, ← cancel_mono (eqToHom (cokernelCocone_pt f)),
        cokernelCocone_π, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  have hcolim : IsColimit (CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) :=
    (IsColimit.equivIsoColimit e).symm (cokernelIsColimit f)
  have : Epi (cokernelπ f) := epi_of_isColimit_cofork hcolim
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ hcolim }

end TauCeti.CurvedDGRightModuleCat
