/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.GlobalSections
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Completed base rings and functions on infinitesimal fibers

For a morphism to `Spec R` and an ideal `J` of `R`, pullback defines a map from the
`J`-adic completion of `R` to the inverse limit of the rings of functions on the inverse images
of `Spec (R ⧸ J ^ (n + 1))`. The comparison is injective for universally closed,
scheme-theoretically dominant morphisms locally of finite type over a Noetherian ring.
In particular, compatible restrictions to infinitesimal fibers detect elements of the completed
local ring at an exceptional contraction.

The argument adapts [QPainleve's ideal-sheaf completion
file](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Completion.lean)
(Apache-2.0). See the use of formal functions in [Stacks, Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.formalCompletion

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
variable (f : X ⟶ Spec (.of R)) (J : Ideal R)

local notation "I" =>
  ofIdealTop (Ideal.map (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R)))) J)

local notation "K" => IdealSheafData.comap I f
local notation "𝔛" => Scheme.formalCompletion X K

/-- The projections from the infinitesimal inverse images of `V(J)` to the corresponding
affine thickenings of `V(J)` in the base spectrum. -/
noncomputable def infinitesimalFiberToSpec : 𝔛 ⟶ AdicThickeningSystem.spf J :=
  formalCompletion.map f le_rfl ≫ (specIso J).hom

/-- At each level the infinitesimal fiber is the base change along
`Spec (R ⧸ J ^ (n + 1)) ⟶ Spec R`. -/
theorem isPullback_infinitesimalFiberToSpec (n : ℕ) :
    IsPullback (toScheme X K n) ((f.infinitesimalFiberToSpec J).app n)
      f ((AdicThickeningSystem.spfToSpec J).app n) := by
  let e := AdicThickeningSystem.appIso (specIso J) n
  let q : (AdicThickeningSystem.spf J).X n ⟶ Spec (.of R) :=
    (AdicThickeningSystem.spfToSpec J).app n
  have he : e.inv ≫ toScheme _ I n = q := by
    dsimp only [e, q]
    rw [AdicThickeningSystem.appIso_inv]
    exact specIso_inv_app_toScheme J n
  exact (isPullback_map_app f rfl n).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by simp [e, infinitesimalFiberToSpec, AdicThickeningSystem.comp_app])
    (by simp) (by
      rw [Iso.refl_hom, Category.comp_id]
      exact (Iso.eq_inv_comp e.symm).2 he)

/-- Pullback from the base to the `n`-th infinitesimal fibre kills the `(n + 1)`-st
power of the defining ideal. -/
theorem appTop_baseRingToGlobalSections_eq_zero_on_infinitesimalFiber (n : ℕ) {r : R}
    (hr : r ∈ J ^ (n + 1)) :
    (toScheme X K n).appTop (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) = 0 := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  let : ((𝔛).X n).Over (Spec (.of (R ⧸ J ^ (n + 1)))) :=
    ⟨(f.infinitesimalFiberToSpec J).app n⟩
  have h := (f.isPullback_infinitesimalFiberToSpec J n).w
  rw [AdicThickeningSystem.spfToSpec_app] at h
  have hn := appTop_baseRingToGlobalSections_of_comp_eq
    (Y := (𝔛).X n) (φ := Ideal.Quotient.mk (J ^ (n + 1))) h r
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero] at hn
  rw [Modules.baseRingToGlobalSections_apply] at hn
  exact hn

private noncomputable def quotientToInfinitesimalFiberSections :
    J.quotientPowSuccDiagram ⟶ (𝔛).globalSectionsDiagram :=
  NatTrans.ofOpSequence (fun n ↦ (Scheme.ΓSpecIso _).inv ≫
    ((f.infinitesimalFiberToSpec J).app n).appTop) fun n ↦ by
      have h := congrArg Scheme.Hom.appTop ((f.infinitesimalFiberToSpec J).naturality n)
      simp only [Scheme.Hom.comp_appTop] at h
      simp only [Functor.ofOpSequence_map_homOfLE_succ]
      exact (Scheme.ΓSpecIso_inv_naturality_assoc _ _).trans
        ((congrArg (_ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)

/-- The canonical map from the completed base ring to the compatible global functions on the
infinitesimal fibers. -/
noncomputable def completionToInfinitesimalFiberSections :
    CommRingCat.of (AdicCompletion J R) ⟶ limit (𝔛).globalSectionsDiagram :=
  limit.lift _ ((Cone.postcompose (f.quotientToInfinitesimalFiberSections J)).obj
    (AdicCompletion.quotientPowSuccCone J))

/-- The component at level `n` reduces a base element modulo `J ^ (n + 1)` and pulls it back
along the projection from the infinitesimal fiber. -/
@[reassoc (attr := simp)]
theorem completionToInfinitesimalFiberSections_π (n : ℕ) :
    f.completionToInfinitesimalFiberSections J ≫ limit.π (𝔛).globalSectionsDiagram (op n) =
      CommRingCat.ofHom (AdicCompletion.evalₐ J (n + 1)).toRingHom ≫
        (Scheme.ΓSpecIso _).inv ≫ ((f.infinitesimalFiberToSpec J).app n).appTop :=
  limit.lift_π _ _

section Noetherian

variable [IsNoetherianRing R]

local notation "R̂" => AdicCompletion J R
local notation "j" => Spec.map (CommRingCat.ofHom (algebraMap R R̂))
local notation "g" => pullback.snd f j
local notation "Ĵ" => J.map (algebraMap R R̂)
local notation "Î" =>
  ofIdealTop (Ideal.map (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R̂)))) Ĵ)
local notation "K̂" => IdealSheafData.comap Î g

private theorem restrict_completedBase_eq_zero (n : ℕ) (d : R̂)
    (hd : ((f.infinitesimalFiberToSpec J).app n).appTop
      ((Scheme.ΓSpecIso _).inv (AdicCompletion.evalₐ J (n + 1) d)) = 0) :
    (toScheme _ K̂ n).appTop
      ((g).appTop ((Scheme.ΓSpecIso (.of R̂)).inv d)) = 0 := by
  let i := toScheme _ K̂ n
  let e := Spec.map (CommRingCat.ofHom (AdicCompletion.evalₐ J (n + 1)).toRingHom)
  have he : e ≫ j = (AdicThickeningSystem.spfToSpec J).app n := by
    rw [AdicThickeningSystem.spfToSpec_app, ← Spec.map_comp]
    congr 1
  have : IsClosedImmersion e :=
    IsClosedImmersion.spec_of_surjective _ (AdicCompletion.surjective_evalₐ J (n + 1))
  have hEval : RingHom.ker (AdicCompletion.evalₐ J (n + 1)).toRingHom =
      (J ^ (n + 1)).map (algebraMap R R̂) :=
    AdicCompletion.ker_evalₐ_eq_map_pow J.fg_of_isNoetherianRing (n + 1)
  have hk : e.ker.comap g = i.ker := by
    simp only [e, i, ker_Spec_map, CommRingCat.hom_ofHom, hEval, Ideal.map_pow, ofIdealTop_pow,
      comap_pow, ker_toScheme]
  have hle : e.ker ≤ (i ≫ g).ker := ker_comp i (g) ▸ le_map_iff_comap_le.mpr hk.le
  let l := IsClosedImmersion.lift e (i ≫ g) hle
  have hl : l ≫ e = i ≫ g := IsClosedImmersion.lift_fac _ _ _
  let p : (𝔛).X n ⟶ Spec (.of (R ⧸ J ^ (n + 1))) :=
    (f.infinitesimalFiberToSpec J).app n
  -- Pull the level back along the map from the completed spectrum to the base.
  let sq : IsPullback (toScheme X K n) p f (e ≫ j) :=
    he.symm ▸ f.isPullback_infinitesimalFiberToSpec J n
  let t := sq.lift (i ≫ pullback.fst f j) l
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, ← hl, Category.assoc])
  have ht : t ≫ p = l := sq.lift_snd _ _ _
  have hΓ : (Scheme.ΓSpecIso (.of R̂)).inv ≫ (g).appTop ≫ i.appTop =
      CommRingCat.ofHom (AdicCompletion.evalₐ J (n + 1)).toRingHom ≫ (Scheme.ΓSpecIso _).inv ≫
        p.appTop ≫ t.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← hl, ← ht, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [e, Scheme.ΓSpecIso_inv_naturality_assoc]
  have hdp : p.appTop ((Scheme.ΓSpecIso _).inv (AdicCompletion.evalₐ J (n + 1) d)) = 0 := hd
  exact (ConcreteCategory.congr_hom hΓ d).trans ((congrArg (t.appTop) hdp).trans (map_zero _))

/-- Every point over the completed base specializes into the inverse image of `V(Ĵ)`: the
extended ideal of definition lies in every maximal ideal of the completed ring. -/
private theorem exists_specializes_mem_support_completedBase [UniversallyClosed f]
    (x : ↥(pullback (C := Scheme) f j)) : ∃ y ∈ (K̂).support, x ⤳ y := by
  have := AdicCompletion.isAdicComplete_self J J.fg_of_isNoetherianRing
  obtain ⟨y, hxy, hy⟩ :=
    (g).isClosedMap.exists_specializes_le_asIdeal (IsAdicComplete.le_jacobson Ĵ) x
  refine ⟨y, ?_, hxy⟩
  simp only [support_comap, ← SetLike.mem_coe, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_preimage]
  exact (mem_support_ofIdealSpec_iff (R := .of R̂) Ĵ ((g) y)).mpr hy

/-- For a universally closed, scheme-theoretically dominant morphism locally of finite type over
a Noetherian affine base, the completed base ring embeds into the limit of the rings of functions
on its infinitesimal fibers. -/
theorem completionToInfinitesimalFiberSections_injective [UniversallyClosed f]
    [LocallyOfFiniteType f] [IsSchemeTheoreticallyDominant f] :
    Function.Injective (f.completionToInfinitesimalFiberSections J) := by
  -- Flat base change to the completed ring preserves schematic dominance.
  have hflat : Flat j := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : IsLocallyNoetherian (pullback f j) := LocallyOfFiniteType.isLocallyNoetherian g
  apply (injective_iff_map_eq_zero (f.completionToInfinitesimalFiberSections J).hom).mpr
  intro d hd
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R̂)).inv).injective
  apply (g).app_injective ⊤
  rw [map_zero, map_zero]
  apply (K̂).eq_zero_of_forall_formalCompletionToScheme_appTop_eq_zero
    (f.exists_specializes_mem_support_completedBase J)
  intro n
  apply f.restrict_completedBase_eq_zero J n d
  have h := ConcreteCategory.congr_hom (f.completionToInfinitesimalFiberSections_π J n) d
  rw [CommRingCat.comp_apply, hd, map_zero] at h
  exact h.symm

end Noetherian

end AlgebraicGeometry.Scheme.Hom
