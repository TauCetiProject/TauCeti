/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Morphisms and short exact sequences of quotients of quasi-coherent modules

Let `φ : M ⟶ M'` be a morphism of quasi-coherent modules on a scheme, and let `N ≤ M` and
`N' ≤ M'` be quasi-coherent submodules, given by their sections over the affine opens. If `φ` maps
`N` into `N'`, it induces a morphism `M / N ⟶ M' / N'`
(`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.quotientMap`). Let moreover `ψ : M' ⟶ P` be
an epimorphism of modules killing `N'`. Then

`0 ⟶ M / N ⟶ M' / N' ⟶ P ⟶ 0`

is exact as soon as, over every affine open, `N` is the inverse image of `N'` and the kernel of `ψ`
is `N' + φ M` (`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.shortExact_quotientMap`). All
conditions are on modules of sections, so in applications the sequence reduces to linear algebra
over the coordinate rings of affine opens.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 5.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

variable {X : Scheme.{u}} {M M' P : X.Modules} [M.IsQuasicoherent] [M'.IsQuasicoherent]
  (D : M.AffineSubmoduleData) (D' : M'.AffineSubmoduleData) (φ : M ⟶ M')

/-- The morphism `M / N ⟶ M' / N'` induced by a morphism `φ : M ⟶ M'` mapping `N` into `N'`. -/
def quotientMap (h : ∀ U, D.submodule U ≤ (D'.submodule U).comap (φ.appₗ U)) :
    D.quotient ⟶ D'.quotient :=
  D.desc (φ ≫ D'.π) <| (D.ι_comp_eq_zero_iff _).2 fun U s hs ↦ by
    rw [LinearMap.mem_ker, Hom.appₗ_apply, Hom.comp_app, ConcreteCategory.comp_apply,
      D'.π_app_eq_zero_iff, D'.sections_eq]
    simpa only [Submodule.mem_comap, Hom.appₗ_apply] using h U hs

variable {D D' φ} (h : ∀ U, D.submodule U ≤ (D'.submodule U).comap (φ.appₗ U))

/-- The induced morphism of quotients is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem π_quotientMap : D.π ≫ quotientMap D D' φ h = φ ≫ D'.π :=
  D.π_desc _ _

/-- **A short exact sequence of quotients.** Let `N` be a submodule of `M`, let `N'` be a submodule
of `M'`, and let `φ : M ⟶ M'` and `ψ : M' ⟶ P` be morphisms, `ψ` an epimorphism. If over every
affine open `N` is the inverse image of `N'` along `φ` and the kernel of `ψ` is `N' + φ M`, then
`0 ⟶ M / N ⟶ M' / N' ⟶ P ⟶ 0` is exact. -/
theorem shortExact_quotientMap (ψ : M' ⟶ P) [Epi ψ]
    (hcomap : ∀ U : X.affineOpens, D.submodule U = (D'.submodule U).comap (φ.appₗ U))
    (hker : ∀ U : X.affineOpens,
      LinearMap.ker (ψ.appₗ U) = D'.submodule U ⊔ LinearMap.range (φ.appₗ U)) :
    ∃ hz : quotientMap D D' φ (fun U ↦ (hcomap U).le) ≫
        D'.desc ψ ((D'.ι_comp_eq_zero_iff ψ).2 fun U ↦ le_sup_left.trans (hker U).ge) = 0,
      (ShortComplex.mk _ _ hz).ShortExact := by
  set f := quotientMap D D' φ fun U ↦ (hcomap U).le
  set g := D'.desc ψ ((D'.ι_comp_eq_zero_iff ψ).2 fun U ↦ le_sup_left.trans (hker U).ge)
  have hf (U : X.affineOpens) (s : Γ(M, U)) :
      f.app U (D.π.app U s) = D'.π.app U (φ.app U s) := by
    rw [← Hom.comp_app_apply, π_quotientMap, Hom.comp_app_apply]
  have hg (U : X.affineOpens) (s : Γ(M', U)) : g.app U (D'.π.app U s) = ψ.app U s := by
    rw [← Hom.comp_app_apply, D'.π_desc]
  have hker' (U : X.affineOpens) (s : Γ(M', U)) :
      ψ.app U s = 0 ↔ ∃ n ∈ D'.submodule U, ∃ m, n + φ.app U m = s := by
    rw [← Hom.appₗ_apply, ← LinearMap.mem_ker, hker, Submodule.mem_sup]
    simp only [LinearMap.mem_range, Hom.appₗ_apply, exists_exists_eq_and]
  have hπ' (U : X.affineOpens) (s : Γ(M', U)) : D'.π.app U s = 0 ↔ s ∈ D'.submodule U := by
    rw [D'.π_app_eq_zero_iff, D'.sections_eq]
  have hz : f ≫ g = 0 := by
    rw [← cancel_epi D.π, π_quotientMap_assoc, D'.π_desc, comp_zero]
    refine hom_ext_of_isAffineOpen fun U hU ↦ ?_
    ext s
    rw [Hom.zero_app, AddCommGrpCat.zero_apply]
    exact (hker' ⟨U, hU⟩ _).2 ⟨0, zero_mem _, s, zero_add _⟩
  have hcov := iSup_affineOpens_eq_top X
  have hmono : Mono f := by
    refine Hom.mono_of_forall_injective_app f (V := fun U : X.affineOpens ↦ U.val)
      (fun U ↦ U.property) hcov fun U ↦ (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
    obtain ⟨s, rfl⟩ := D.π.app_surjective_of_epi_of_isAffineOpen U U.property t
    rw [hf, hπ', ← Hom.appₗ_apply, ← Submodule.mem_comap, ← hcomap] at ht
    rwa [D.π_app_eq_zero_iff, D.sections_eq]
  have hepi : Epi g := epi_of_epi_fac (D'.π_desc ψ _)
  -- the sequence is exact because the map from the cokernel of `f` to `P` is a monomorphism, which
  -- can be seen on sections over affine opens
  refine ⟨hz, ⟨(ShortComplex.exact_iff_mono_cokernel_desc _).2 ?_⟩⟩
  refine Preadditive.mono_of_cancel_zero _ fun u hu ↦ hom_ext_of_isAffineOpen fun U hU ↦ ?_
  ext r
  obtain ⟨t, ht⟩ := (cokernel.π f).app_surjective_of_epi_of_isAffineOpen U hU (u.app U r)
  obtain ⟨s, rfl⟩ := D'.π.app_surjective_of_epi_of_isAffineOpen U hU t
  have hs : ψ.app U s = 0 := by
    rw [← hg ⟨U, hU⟩, ← cokernel.π_desc f g hz, Hom.comp_app_apply, ht, ← Hom.comp_app_apply, hu,
      Hom.zero_app, AddCommGrpCat.zero_apply]
  obtain ⟨n, hn, m, rfl⟩ := (hker' ⟨U, hU⟩ s).1 hs
  rw [← ht, map_add, (hπ' ⟨U, hU⟩ n).2 hn, zero_add, ← hf ⟨U, hU⟩, ← Hom.comp_app_apply,
    cokernel.condition]
  simp

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
