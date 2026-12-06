/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation
public import TauCeti.Algebra.Module.Projective.Complement

/-!
# Extending local morphisms from a subbundle

In a short exact sequence with finite type subobject, finitely presented middle term and
finite locally free quotient, restriction of internal Homs to the subobject is surjective.
This is local extension of morphisms; it does not assert extension of global morphisms.
In particular, the dual of a subbundle inclusion is a surjection of sheaves.

The proof uses the internal-Hom stalk comparison and splitting over the local rings.
-/

public section

open CategoryTheory Limits MonoidalClosed

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

/-- Local morphisms from a finite type subobject extend locally to the ambient
finitely presented sheaf when the quotient is finite locally free. -/
theorem epi_pre_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsFiniteType] [S.X₂.IsFinitePresentation]
    (hQ : isFiniteLocallyFree X S.X₃) (N : X.Modules) : Epi ((pre S.f).app N) := by
  have := hS.mono_f
  have := hS.epi_g
  apply Abelian.epi_of_cokernel_π_eq_zero
  apply (isZero_iff_forall_subsingleton_stalk (cokernel ((pre S.f).app N))).mpr
    (fun x ↦ ?_) |>.eq_zero_of_tgt
  apply Hom.subsingleton_stalk_cokernel_of_surjective_stalkₗ
  intro t
  let f := S.f.stalkₗ x
  let g := S.g.stalkₗ x
  have hf := S.f.stalkₗ_injective_of_mono x
  have hg := S.g.stalkₗ_surjective_of_epi x
  have hfg : g.ker = f.range := LinearMap.exact_iff.mp (exact_stalkₗ_of_exact hS.exact x)
  have : Module.Projective (X.presheaf.stalk x) (S.X₃.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.projective_stalk ⟨S.X₃, hQ⟩ x
  have : Module.Projective (X.presheaf.stalk x) (_ ⧸ f.range) :=
    Module.Projective.of_equiv ((Submodule.quotEquivOfEq _ _ hfg.symm).trans
      (g.quotKerEquivOfSurjective hg)).symm
  let e := LinearEquiv.ofInjective f hf
  let φ := (S.X₁.ihomStalkComparison N x t).comp e.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := LinearMap.surjective_comp_subtype_of_projective_quotient φ
  obtain ⟨s, hs⟩ := S.X₂.ihomStalkComparison_surjective N x ψ
  refine ⟨s, S.X₁.ihomStalkComparison_injective N x ?_⟩
  apply LinearMap.ext
  intro m
  -- Relate the internal-Hom stalk maps to the scheme-module stalk maps.
  have hp := S.X₂.ihomStalkComparison_pre N x S.f s m
  have hmap : S.f.mapPresheaf = (PresheafOfModules.toPresheaf _).map S.f.val := (rfl)
  have hfmap : f m = _ := congrFun (Hom.coe_stalkₗ S.f x) m
  rw [hmap] at hfmap
  erw [← hfmap] at hp
  have hpre : ((pre S.f).app N).mapPresheaf =
      (PresheafOfModules.toPresheaf _).map ((pre S.f).app N).val := (rfl)
  have hpremap := congrFun (Hom.coe_stalkₗ ((pre S.f).app N) x) s
  rw [hpre] at hpremap
  erw [← hpremap] at hp
  have he : (e m : S.X₂.presheaf.stalk x) = f m := (rfl)
  have hψm := LinearMap.congr_fun hψ (e m)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, he] at hψm
  exact hp.trans ((LinearMap.congr_fun hs (f m)).trans
    (hψm.trans (by
      dsimp only [φ]
      erw [LinearMap.comp_apply]
      exact congrArg (S.X₁.ihomStalkComparison N x t) (e.symm_apply_apply m))))

end AlgebraicGeometry.Scheme.Modules
