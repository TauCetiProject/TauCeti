/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule
import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Short exact sequences of quotients of quasi-coherent modules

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

For nested submodules `U ≤ V` of `M` this gives the exact sequence `0 ⟶ V / U ⟶ M / U ⟶ M / V ⟶ 0`
(`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.shortExact_quotient_submoduleOf`).

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 5.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

variable {X : Scheme.{u}} {M M' P : X.Modules} [M.IsQuasicoherent] [M'.IsQuasicoherent]
  {D : M.AffineSubmoduleData} {D' : M'.AffineSubmoduleData} {φ : M ⟶ M'}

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
  have : Mono f := mono_quotientMap _ fun U ↦ (hcomap U).ge
  have : Epi g := epi_of_epi_fac (D'.π_desc ψ _)
  -- Exactness is checked on sections over affine opens.
  refine ⟨hz, ⟨(ShortComplex.mk f g hz).exact_of_isBasis_sectionsFunctor X.isBasis_affineOpens
    fun U hU ↦ (ShortComplex.moduleCat_exact_iff _).2 fun (t : Γ(D'.quotient, U)) ht ↦ ?_⟩⟩
  obtain ⟨s, rfl⟩ := D'.π.app_surjective_of_epi_of_isAffineOpen U hU t
  obtain ⟨n, hn, m, rfl⟩ := (hker' ⟨U, hU⟩ s).1 ((hg ⟨U, hU⟩ s).symm.trans ht)
  refine ⟨D.π.app U m, (hf ⟨U, hU⟩ m).trans ?_⟩
  rw [map_add, (hπ' ⟨U, hU⟩ n).2 hn, zero_add]

/-- For submodules `U ≤ V` of `M`, the composite `V / U ⟶ M / U ⟶ M / V` of the morphisms induced by
the inclusion `V ⟶ M` and by the projection `M ⟶ M / V` is zero. -/
@[reassoc (attr := simp)]
theorem quotientMap_submoduleOf_desc_π (U V : M.AffineSubmoduleData)
    (h : ∀ W, U.submodule W ≤ V.submodule W) :
    quotientMap (U.submoduleOf V) U V.ι (fun W ↦ (U.submodule_submoduleOf V W).le) ≫
      U.desc V.π (by rw [← U.inclusion_ι V h, Category.assoc, V.ι_π, comp_zero]) = 0 := by
  rw [← cancel_epi (U.submoduleOf V).π, π_quotientMap_assoc, π_desc, ι_π, comp_zero]

/-- **The sequence of quotients by nested submodules.** For submodules `U ≤ V` of `M`, the sequence
`0 ⟶ V / U ⟶ M / U ⟶ M / V ⟶ 0` is exact. Its maps are induced by the inclusion `V ⟶ M` and by
the projection `M ⟶ M / V`. -/
theorem shortExact_quotient_submoduleOf (U V : M.AffineSubmoduleData)
    (h : ∀ W, U.submodule W ≤ V.submodule W) :
    (ShortComplex.mk _ _ (U.quotientMap_submoduleOf_desc_π V h)).ShortExact := by
  obtain ⟨_, hex⟩ := shortExact_quotientMap V.π (U.submodule_submoduleOf V) fun W ↦ by
    have hker : LinearMap.ker (V.π.appₗ W) = V.submodule W := by
      ext s
      rw [LinearMap.mem_ker, Hom.appₗ_apply, V.π_app_eq_zero_iff, V.sections_eq]
    rw [hker, V.range_ι_appₗ, V.sections_eq, sup_eq_right.2 (h W)]
  exact hex

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
