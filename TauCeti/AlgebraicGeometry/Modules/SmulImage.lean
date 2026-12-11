/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Multiples of a sheaf of modules as modules on a closed subscheme

Let `M` be a quasi-coherent sheaf of modules on a scheme `X` and `f` a global function. The
subsheaf `fM` is the abelian image (`CategoryTheory.Abelian.image`) of multiplication by `f`, the
kernel of the projection `M ⟶ M/fM`; multiplication by `f` factors through it as the epimorphism
`CategoryTheory.Abelian.factorThruImage`. Let `i : Z ⟶ X` be a closed immersion with ideal sheaf
`I`. If over every affine open the sections of `M` killed by `f` lie in `I · M`, then
multiplication by `f` induces `M/IM ≅ fM/IfM`. If moreover `I` kills `f`, then `IfM = 0`, so
`M/IM ≅ fM`, that is, `fM ≅ i_* i^* M` (`AlgebraicGeometry.Scheme.Modules.smulImageIso`).

The typical case is a flat family `X` over a local ring `R` and a nonzero element `r` of `R`
annihilated by the maximal ideal `𝔪`: then `rM` is the pushforward of the restriction of `M` to
the special fibre (see `TauCeti.AlgebraicGeometry.SpecialFiber.SmulImage`). With the cohomology
comparison for closed immersions (`TauCeti.AlgebraicGeometry.cohomologyPushforwardIso`), this
identifies the group `H¹(X, rL)` of obstructions to lifting a trivialization of a line bundle `L`
from `L/rL` to `L` with `H¹` of `L` on the special fibre, as in the infinitesimal step of the
theorem of the cube.

## Main results

* `isIso_pushforward_map_pullback_map_factorThruImage_globalSectionsSmul`: `i_* i^*` of the
  corestriction `M ⟶ fM` is an isomorphism, `M/IM ≅ fM/IfM`.
* `AlgebraicGeometry.Scheme.Modules.smulImageIso`: the isomorphism `fM ≅ i_* i^* M`, and
  `AlgebraicGeometry.Scheme.Modules.factorThruImage_globalSectionsSmul_comp_smulImageIso_hom`: it
  sends `f s` to the restriction of `s` to `Z`.
* `AlgebraicGeometry.Scheme.Modules.le_annihilator_image_globalSectionsSmul`: an ideal of functions
  killing `f` kills `fM`.

## References

* D. Mumford, *Abelian varieties*, §10, proof of the theorem of the cube.
* The Stacks Project, Lemma 0BF3 and Theorem 0BF4.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (f : Γ(X, ⊤))

/-- On sections, `M ⟶ fM ⟶ M` is multiplication by the restriction of `f`. Here `fM` is the
abelian image of multiplication by `f`, the kernel of the projection `M ⟶ M/fM`. -/
lemma image_ι_app_factorThruImage_globalSectionsSmul_app (U : X.Opens) (s : Γ(M, U)) :
    (Abelian.image.ι (M.globalSectionsSmul f)).app U
        ((Abelian.factorThruImage (M.globalSectionsSmul f)).app U s) =
      X.presheaf.map U.leTop.op f • s := by
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Abelian.image.fac, globalSectionsSmul_app]
  exact M.smul_apply _ s

/-- The inclusion `fM ⟶ M` is injective on sections. -/
private lemma image_ι_app_injective (U : X.Opens) :
    Function.Injective ((Abelian.image.ι (M.globalSectionsSmul f)).app U) :=
  (ModuleCat.mono_iff_injective ((sectionsFunctor U).map
    (Abelian.image.ι (M.globalSectionsSmul f)))).mp inferInstance

variable [M.IsQuasicoherent]

/-- If an ideal of functions over an affine open `U` kills the restriction of `f`, it kills the
sections of `fM` over `U`. -/
lemma le_annihilator_image_globalSectionsSmul {U : X.Opens} (hU : IsAffineOpen U)
    {J : Ideal Γ(X, U)}
    (hJ : J ≤ (Ideal.span {X.presheaf.map U.leTop.op f}).annihilator) :
    J ≤ Module.annihilator Γ(X, U) Γ(Abelian.image (M.globalSectionsSmul f), U) := by
  intro a ha
  refine Module.mem_annihilator.mpr fun k ↦ ?_
  obtain ⟨s, rfl⟩ :=
    (Abelian.factorThruImage (M.globalSectionsSmul f)).app_surjective_of_epi_of_isAffineOpen U hU k
  have ha' := (Submodule.mem_annihilator_span_singleton _ _).mp (hJ ha)
  refine image_ι_app_injective M f U ?_
  rw [Hom.app_smul, image_ι_app_factorThruImage_globalSectionsSmul_app, smul_smul, ← smul_eq_mul,
    ha', zero_smul, map_zero]

variable {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {M f}

/-- **Multiples of `M` as modules on a closed subscheme.** Let `i : Z ⟶ X` be a closed immersion
with ideal sheaf `I`, and suppose that over every affine open the sections of `M` killed by `f`
lie in `I · M`. Then `i_* i^*` of the corestriction `M ⟶ fM` of multiplication by `f` is an
isomorphism: on sections over an affine open it is `M/IM → fM/IfM`. -/
theorem isIso_pushforward_map_pullback_map_factorThruImage_globalSectionsSmul
    (hM : ∀ U : X.affineOpens,
      Submodule.torsionBy Γ(X, U) Γ(M, U) (X.presheaf.map U.val.leTop.op f) ≤
        i.ker.ideal U • ⊤) :
    IsIso ((pushforward i).map
      ((pullback i).map (Abelian.factorThruImage (M.globalSectionsSmul f)))) := by
  let p := Abelian.factorThruImage (M.globalSectionsSmul f)
  let K := Abelian.image (M.globalSectionsSmul f)
  let η := (pullbackPushforwardAdjunction i).unit
  refine Hom.isIso_of_bijective_app (M := (pushforward i).obj ((pullback i).obj M))
    (N := (pushforward i).obj ((pullback i).obj K)) _ (U := fun U : X.affineOpens ↦ U.val)
    (fun U ↦ U.property) (iSup_affineOpens_eq_top X) fun U ↦ ?_
  let T := ((pushforward i).map ((pullback i).map p)).app U.val
  -- `T` restricts `f s` to `Z` once `s` is restricted, by naturality of the unit.
  have hT (s : Γ(M, U.val)) :
      T (i.pullbackSections M U s) = i.pullbackSections K U (p.app U.val s) := by
    have h := congrArg (fun φ ↦ φ.app U.val) (η.naturality p)
    simp only [Functor.id_map, Functor.comp_map, Hom.comp_app] at h
    rw [i.pullbackSections_apply, i.pullbackSections_apply]
    exact (ConcreteCategory.congr_hom h s).symm
  have hp := p.app_surjective_of_epi_of_isAffineOpen U.val U.property
  refine ⟨(injective_iff_map_eq_zero (ConcreteCategory.hom T)).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := i.pullbackSections_surjective_of_isClosedImmersion M U.property x
    -- `f s` lies in `I · fM`, that is, `f s = f t` for some `t` in `I · M`.
    have hx' : p.app U.val s ∈ (i.ker.ideal U • ⊤ : Submodule Γ(X, U) Γ(K, U.val)) := by
      rw [← i.ker_pullbackSections_of_isClosedImmersion K U]
      exact (hT s).symm.trans hx
    obtain ⟨t, ht, hts⟩ : ∃ t ∈ (i.ker.ideal U • ⊤ : Submodule Γ(X, U) Γ(M, U.val)),
        p.app U.val t = p.app U.val s := by
      have hmap : (i.ker.ideal U • ⊤ : Submodule Γ(X, U) Γ(M, U.val)).map (p.appₗ U.val) =
          i.ker.ideal U • ⊤ := by
        rw [Submodule.map_smul'', Submodule.map_top,
          LinearMap.range_eq_top.mpr (by rwa [Hom.coe_appₗ])]
      rw [← hmap] at hx'
      obtain ⟨t, ht, hts⟩ := hx'
      exact ⟨t, ht, (Hom.appₗ_apply p U.val t).symm.trans hts⟩
    -- `s - t` is killed by `f`, so it lies in `I · M`, and hence so does `s`.
    have hst : s - t ∈ (i.ker.ideal U • ⊤ : Submodule Γ(X, U) Γ(M, U.val)) :=
      hM U <| (Submodule.mem_torsionBy_iff _ _).mpr <| by
        rw [← image_ι_app_factorThruImage_globalSectionsSmul_app, map_sub, ← hts, sub_self,
          map_zero]
    have hs : s ∈ LinearMap.ker (i.pullbackSections M U) := by
      rw [i.ker_pullbackSections_of_isClosedImmersion M U]
      simpa using add_mem hst ht
    exact hs
  · obtain ⟨k, rfl⟩ := i.pullbackSections_surjective_of_isClosedImmersion K U.property y
    obtain ⟨s, rfl⟩ := hp k
    exact ⟨_, hT s⟩

/-- **Multiples of `M` as modules on a closed subscheme.** Under the hypothesis of
`isIso_pushforward_map_pullback_map_factorThruImage_globalSectionsSmul`, and if moreover the ideal
sheaf `I` of `i` kills `f`, multiplication by `f` identifies `M/IM` with `fM`, that is,
`fM ≅ i_* i^* M`. Here `fM` is the abelian image of multiplication by `f`. -/
def smulImageIso
    (hf : ∀ U : X.affineOpens,
      i.ker.ideal U ≤ (Ideal.span {X.presheaf.map U.val.leTop.op f}).annihilator)
    (hM : ∀ U : X.affineOpens,
      Submodule.torsionBy Γ(X, U) Γ(M, U) (X.presheaf.map U.val.leTop.op f) ≤
        i.ker.ideal U • ⊤) :
    Abelian.image (M.globalSectionsSmul f) ≅ (pushforward i).obj ((pullback i).obj M) :=
  have := isIso_unit_app_of_ker_ideal_le_annihilator i
    (Abelian.image (M.globalSectionsSmul f)) fun U ↦
    M.le_annihilator_image_globalSectionsSmul f U.property (hf U)
  have := isIso_pushforward_map_pullback_map_factorThruImage_globalSectionsSmul i hM
  asIso ((pullbackPushforwardAdjunction i).unit.app (Abelian.image (M.globalSectionsSmul f)))
    ≪≫
    (asIso ((pushforward i).map
      ((pullback i).map (Abelian.factorThruImage (M.globalSectionsSmul f))))).symm

/-- The isomorphism `fM ≅ i_* i^* M` sends `f s` to the restriction of `s` to `Z`. -/
@[reassoc (attr := simp)]
theorem factorThruImage_globalSectionsSmul_comp_smulImageIso_hom
    (hf : ∀ U : X.affineOpens,
      i.ker.ideal U ≤ (Ideal.span {X.presheaf.map U.val.leTop.op f}).annihilator)
    (hM : ∀ U : X.affineOpens,
      Submodule.torsionBy Γ(X, U) Γ(M, U) (X.presheaf.map U.val.leTop.op f) ≤
        i.ker.ideal U • ⊤) :
    Abelian.factorThruImage (M.globalSectionsSmul f) ≫ (smulImageIso i hf hM).hom =
      (pullbackPushforwardAdjunction i).unit.app M := by
  have := isIso_pushforward_map_pullback_map_factorThruImage_globalSectionsSmul i hM
  have h := (pullbackPushforwardAdjunction i).unit.naturality
    (Abelian.factorThruImage (M.globalSectionsSmul f))
  simp only [Functor.id_map, Functor.comp_map] at h
  rw [smulImageIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, ← Category.assoc, h,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The inverse of `fM ≅ i_* i^* M` sends the restriction of `s` to `Z` to `f s`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_smulImageIso_inv
    (hf : ∀ U : X.affineOpens,
      i.ker.ideal U ≤ (Ideal.span {X.presheaf.map U.val.leTop.op f}).annihilator)
    (hM : ∀ U : X.affineOpens,
      Submodule.torsionBy Γ(X, U) Γ(M, U) (X.presheaf.map U.val.leTop.op f) ≤
        i.ker.ideal U • ⊤) :
    (pullbackPushforwardAdjunction i).unit.app M ≫ (smulImageIso i hf hM).inv =
      Abelian.factorThruImage (M.globalSectionsSmul f) := by
  rw [← factorThruImage_globalSectionsSmul_comp_smulImageIso_hom i hf hM, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.Scheme.Modules
