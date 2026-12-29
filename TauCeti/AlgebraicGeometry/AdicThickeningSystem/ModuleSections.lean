/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Algebra.Category.ModuleCat.Tower.AddCommGroup
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.FormalCompletion
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.RingTheory.TowerLimit
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Formal sections of a sheaf of modules

Let `I` be an ideal sheaf on a scheme `X`. The infinitesimal neighbourhoods `V(I ^ (n + 1))` of the
closed subscheme `V(I)` form the formal completion `X.formalCompletion I`. The global sections of
the restrictions of an `𝒪_X`-module `M` to these neighbourhoods form a tower of abelian groups
(`Scheme.Modules.formalSectionsTower`), and a *formal section* of `M` along `V(I)` is an element of
its limit

`lim_n Γ(V(I ^ (n + 1)), M|_{V(I ^ (n + 1))})`.

Restricting global sections of `M` to all neighbourhoods is a homomorphism `M.toFormalSections I`
from `Γ(X, M)` to the group `M.formalSections I` of formal sections. It is natural in `M`, so
whether every formal section of `M` comes from a unique global section only depends on `M` up to
isomorphism (`Scheme.Modules.bijective_toFormalSections_iff_of_iso`). For the structure sheaf this
says that the ring `Γ(X, 𝒪_X)` is the limit of the rings `Γ(V(I ^ (n + 1)), 𝒪)` of functions on the
neighbourhoods (`Scheme.Modules.bijective_toFormalSections_unit_iff`).

The transitions of the tower are the restriction maps of the presheaf `(T, h) ↦ Γ(T, h^* M)` on the
schemes over `X` (`Scheme.Modules.bigSectionsRestrictLE`).
These constructions apply to arbitrary modules.

For finite type quasi-coherent modules on a locally Noetherian scheme,
`Scheme.Modules.toFormalSections_injective` detects sections when every point specializes to
the support of the ideal sheaf. For a closed map to an affine base,
`Scheme.Modules.toFormalSections_injective_of_isClosedMap` applies to fibres over an ideal
in the Jacobson radical.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.formalSectionsTower`: the tower of global sections of the
  restrictions of `M` to the infinitesimal neighbourhoods of `V(I)`.
* `AlgebraicGeometry.Scheme.Modules.formalSections`: the group of formal sections of `M` along
  `V(I)`, the limit of this tower.
* `AlgebraicGeometry.Scheme.Modules.toFormalSections`: the comparison of global sections with formal
  sections.

## References

* [The Stacks Project, Lemma 52.15.1](https://stacks.math.columbia.edu/tag/0EKP), which relates the
  bijectivity of this comparison for vector bundles to the full faithfulness of completion.
* [Stacks, Lemma 52.28.2](https://stacks.math.columbia.edu/tag/0EL2) for stalkwise Krull
  intersection.
* The section detection argument extends the structure-sheaf proof formerly in
  `AdicThickeningSystem.GlobalSections` and the completed-base argument in
  `AdicThickeningSystem.InfinitesimalFiberSections`. Both draw on
  [QPainleve's ideal-sheaf completion
  file](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Completion.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace TauCeti.CompactCoefficients

universe u

namespace AlgebraicGeometry.Scheme.Modules

open formalCompletion

noncomputable section

variable {X : Scheme.{u}} (M : X.Modules) (I : X.IdealSheafData)

/-- The tower `Γ(V(I), M|_{V(I)}) ← Γ(V(I ^ 2), M|_{V(I ^ 2)}) ← ⋯` of global sections of the
restrictions of an `𝒪_X`-module `M` to the infinitesimal neighbourhoods of `V(I)`, with restriction
of sections as transitions. -/
abbrev formalSectionsTower : Tower.{u} where
  obj n := Γ((pullback (toScheme X I n)).obj M, ⊤)
  map n := AddMonoidHom.mk' (bigSectionsRestrictLE M ((X.formalCompletion I).ι n)
    (ι_toScheme X I n) ⊤ ⊤ (Hom.preimage_top _).ge) fun s s' ↦ by
      simp only [bigSectionsRestrictLE_apply, map_add]

/-- The group `lim_n Γ(V(I ^ (n + 1)), M|_{V(I ^ (n + 1))})` of **formal sections** of an
`𝒪_X`-module `M` along `V(I)`: the families of global sections of the restrictions of `M` to the
infinitesimal neighbourhoods `V(I ^ (n + 1))` which are compatible with restriction. -/
abbrev formalSections : AddSubgroup (∀ n, (M.formalSectionsTower I).obj n) :=
  (M.formalSectionsTower I).lim

/-- The comparison `Γ(X, M) ⟶ lim_n Γ(V(I ^ (n + 1)), M|_{V(I ^ (n + 1))})` of global sections with
formal sections: a global section of `M` goes to the family of its restrictions. -/
def toFormalSections : Γ(M, ⊤) →+ M.formalSections I :=
  (M.formalSectionsTower I).limLift
    (fun n ↦ ((toScheme X I n).pullbackSectionsLE M ⊤ ⊤ (Hom.preimage_top _).ge).toAddMonoidHom)
    fun n s ↦ bigSectionsRestrictLE_pullbackSectionsLE M _ (ι_toScheme X I n) ⊤ ⊤ ⊤ _ _ _ s

@[simp]
theorem coe_toFormalSections_apply (s : Γ(M, ⊤)) (n : ℕ) :
    (M.toFormalSections I s : ∀ n, (M.formalSectionsTower I).obj n) n =
      (toScheme X I n).pullbackSectionsLE M ⊤ ⊤ (Hom.preimage_top _).ge s :=
  (M.formalSectionsTower I).coe_limLift_apply _ _ s n

/-! ### Functoriality -/

variable {M} {N : X.Modules}

/-- A morphism `φ : M ⟶ N` induces a morphism of the towers of sections over the infinitesimal
neighbourhoods `V(I ^ (n + 1))`, through its restrictions to them. -/
def formalSectionsTowerMap (φ : M ⟶ N) :
    Tower.Hom (M.formalSectionsTower I) (N.formalSectionsTower I) where
  app n := (((pullback (toScheme X I n)).map φ).app ⊤).hom
  comm n s := (bigSectionsRestrictLE_naturality φ _ (ι_toScheme X I n) ⊤ ⊤ _ s).symm

@[simp]
theorem formalSectionsTowerMap_app_apply (φ : M ⟶ N) (n : ℕ) (s : (M.formalSectionsTower I).obj n) :
    (formalSectionsTowerMap I φ).app n s = ((pullback (toScheme X I n)).map φ).app ⊤ s :=
  (rfl)

@[simp]
theorem formalSectionsTowerMap_id :
    formalSectionsTowerMap I (𝟙 M) = Tower.Hom.id (M.formalSectionsTower I) := by
  ext n s
  rw [formalSectionsTowerMap_app_apply, CategoryTheory.Functor.map_id, Tower.Hom.id_app,
    Hom.id_app, ConcreteCategory.id_apply, AddMonoidHom.id_apply]

@[simp]
theorem formalSectionsTowerMap_comp {P : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ P) :
    formalSectionsTowerMap I (φ ≫ ψ) =
      (formalSectionsTowerMap I ψ).comp (formalSectionsTowerMap I φ) := by
  ext n s
  rw [formalSectionsTowerMap_app_apply, Functor.map_comp, Tower.Hom.comp_app, Hom.comp_app,
    ConcreteCategory.comp_apply, AddMonoidHom.comp_apply, formalSectionsTowerMap_app_apply,
    formalSectionsTowerMap_app_apply]

/-- The comparison of global sections with formal sections is natural in the module. -/
@[simp]
theorem limMap_formalSectionsTowerMap_toFormalSections (φ : M ⟶ N) (s : Γ(M, ⊤)) :
    (formalSectionsTowerMap I φ).limMap (M.toFormalSections I s) =
      N.toFormalSections I (φ.app ⊤ s) := by
  refine Tower.lim_ext _ fun n ↦ ?_
  rw [Tower.Hom.coe_limMap_apply, Tower.Hom.onProduct_apply, formalSectionsTowerMap_app_apply,
    coe_toFormalSections_apply, coe_toFormalSections_apply]
  exact Hom.pullbackSectionsLE_naturality (toScheme X I n) M ⊤ ⊤ _ φ s

/-- Whether global sections are formal sections only depends on the module up to isomorphism. -/
theorem bijective_toFormalSections_iff_of_iso (e : M ≅ N) :
    Function.Bijective (M.toFormalSections I) ↔ Function.Bijective (N.toFormalSections I) := by
  let f : M.formalSections I ≃+ N.formalSections I :=
    AddMonoidHom.toAddEquiv (formalSectionsTowerMap I e.hom).limMap
      (formalSectionsTowerMap I e.inv).limMap
      (by rw [← Tower.Hom.limMap_comp, ← formalSectionsTowerMap_comp, e.hom_inv_id,
        formalSectionsTowerMap_id, Tower.Hom.limMap_id])
      (by rw [← Tower.Hom.limMap_comp, ← formalSectionsTowerMap_comp, e.inv_hom_id,
        formalSectionsTowerMap_id, Tower.Hom.limMap_id])
  rw [← f.bijective.of_comp_iff', ← Function.Bijective.of_comp_iff (N.toFormalSections I)
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))]
  exact iff_of_eq (congrArg _
    (funext (limMap_formalSectionsTowerMap_toFormalSections I e.hom)))

/-! ### Functions -/

private theorem toFormalSections_unit_apply (I : X.IdealSheafData) (s : Γ(X, ⊤)) (n : ℕ) :
    ((𝟙_ X.Modules).toFormalSections I s).val n =
      (pullbackObjUnitIso (toScheme X I n)).inv.app ⊤ ((toScheme X I n).appTop s) :=
  (coe_toFormalSections_apply (𝟙_ X.Modules) I s n).trans <|
    ((toScheme X I n).pullbackSectionsLE_top (𝟙_ X.Modules) s).trans <|
    (Iso.modules_hom_inv_id_app_apply (pullbackObjUnitIso (toScheme X I n)) ⊤ _).symm.trans <|
      congrArg ((pullbackObjUnitIso (toScheme X I n)).inv.app ⊤)
        (Hom.pullbackObjUnitIso_hom_app_pullbackSections (toScheme X I n) ⊤ s)

/-- **Formal sections of the structure sheaf are formal functions.** Every formal section of `𝒪_X`
along `V(I)` comes from a unique global section if and only if the ring `Γ(X, 𝒪_X)` is the limit of
the rings `Γ(V(I ^ (n + 1)), 𝒪)` of functions on the infinitesimal neighbourhoods. -/
theorem bijective_toFormalSections_unit_iff :
    Function.Bijective ((𝟙_ X.Modules).toFormalSections I) ↔
      TauCeti.IsRingTowerLimit (fun n ↦ ((X.formalCompletion I).ι n).appTop.hom)
        (fun n ↦ (toScheme X I n).appTop.hom) := by
  -- `e n` identifies functions on `V(I ^ (n + 1))` with sections of the restriction of `𝒪_X`.
  let e (n : ℕ) : Γ((X.formalCompletion I).X n, ⊤) →
      Γ((pullback (toScheme X I n)).obj (𝟙_ X.Modules), ⊤) :=
    (pullbackObjUnitIso (toScheme X I n)).inv.app ⊤
  have he (n : ℕ) : Function.Bijective (e n) := ConcreteCategory.bijective_of_isIso _
  have hr (n : ℕ) (r : Γ((X.formalCompletion I).X (n + 1), ⊤)) :
      ((𝟙_ X.Modules).formalSectionsTower I).map n (e (n + 1) r) =
        e n (((X.formalCompletion I).ι n).appTop r) :=
    let f : Over.mk (toScheme X I n) ⟶ Over.mk (toScheme X I (n + 1)) :=
      Over.homMk ((X.formalCompletion I).ι n) (ι_toScheme X I n)
    (bigSectionsRestrict_eq_bigSectionsRestrictLE _ f _).symm.trans
      (bigSectionsRestrict_pullbackObjUnitIso_inv f r)
  have ht (n : ℕ) (f : Γ(X, ⊤)) : ((𝟙_ X.Modules).toFormalSections I f).val n =
      e n ((toScheme X I n).appTop f) :=
    toFormalSections_unit_apply I f n
  rw [Function.bijective_iff_existsUnique]
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, fun a ha ↦ ?_⟩, fun h x ↦ ?_⟩
  · rw [← CommRingCat.hom_comp, ← Hom.comp_appTop, ι_toScheme]
  · obtain ⟨f, hf, huniq⟩ := h ⟨fun n ↦ e n (a n), (Tower.mem_lim _).mpr fun n ↦
      (hr n (a (n + 1))).trans (congrArg (e n) (ha n))⟩
    exact ⟨f, fun n ↦ (he n).1 ((ht n f).symm.trans (congrFun (congrArg Subtype.val hf) n)),
      fun g hg ↦ huniq g (Tower.lim_ext _ fun n ↦ (ht n g).trans (congrArg (e n) (hg n)))⟩
  · choose a ha using fun n ↦ (he n).2 (x.val n)
    obtain ⟨f, hf, huniq⟩ := h.existsUnique a fun n ↦ (he n).1 <|
      (hr n (a (n + 1))).symm.trans <| (congrArg _ (ha (n + 1))).trans <|
        ((Tower.mem_lim _).mp x.property n).trans (ha n).symm
    exact ⟨f, Tower.lim_ext _ fun n ↦ (ht n f).trans ((congrArg (e n) (hf n)).trans (ha n)),
      fun g hg ↦ huniq g fun n ↦ (he n).1 <|
        (ht n g).symm.trans ((congrFun (congrArg Subtype.val hg) n).trans (ha n).symm)⟩

end

/-! ### Vanishing on thickenings -/

/-- If every point of a locally Noetherian scheme specializes into the support of an ideal
sheaf, restriction to the thickenings of that support detects global sections of any
quasi-coherent module of finite type. -/
theorem toFormalSections_injective {X : Scheme.{u}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ y ∈ I.support, x ⤳ y) :
    Function.Injective (M.toFormalSections I) := by
  apply (injective_iff_map_eq_zero (M.toFormalSections I)).mpr
  intro s hs
  have hgerm (y : X) (hy : y ∈ I.support) : M.presheaf.germ ⊤ y (Opens.mem_top y) s = 0 := by
    have hproper := (I.mem_support_iff_stalkIdeal_ne_top y).mp hy
    rw [← Submodule.mem_bot (R := X.presheaf.stalk y),
      ← (I.stalkIdeal y).iInf_pow_smul_eq_bot_of_isLocalRing hproper,
      Submodule.mem_iInf]
    intro n
    cases n with
    | zero => simp
    | succ n =>
      let i := formalCompletion.toScheme X I n
      have hres : i.pullbackSections M ⊤ s = 0 := by
        have h := congrArg (fun t : M.formalSections I ↦ t.val n) hs
        -- Display the subgroup coercion so that `AddSubgroup.coe_zero` can rewrite it.
        change (M.toFormalSections I s : ∀ n, (M.formalSectionsTower I).obj n) n =
          ((0 : M.formalSections I) : ∀ n, (M.formalSectionsTower I).obj n) n at h
        rw [coe_toFormalSections_apply, AddSubgroup.coe_zero, Pi.zero_apply] at h
        exact (i.pullbackSectionsLE_top M s).symm.trans h
      let η := (pullbackPushforwardAdjunction i).unit.app M
      have hker := i.ker_stalkₗ_unit_app_of_isClosedImmersion M y
      rw [formalCompletion.ker_toScheme, IdealSheafData.stalkIdeal_pow] at hker
      rw [← hker, LinearMap.mem_ker]
      have hη : η.app ⊤ s = 0 := (i.pullbackSections_apply M ⊤ s).symm.trans hres
      exact (Hom.stalkₗ_germ (M := M) η ⊤ y (Opens.mem_top y) s).trans
        ((congrArg _ hη).trans (map_zero _))
  refine TopCat.Presheaf.section_ext (F := (SheafOfModules.toSheaf _).obj M) ⊤ s 0 fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := hI x
  -- Use the underlying presheaf to transport the vanishing germ along specialization.
  change M.presheaf.germ ⊤ x hx s = M.presheaf.germ ⊤ x hx 0
  rw [← M.presheaf.germ_stalkSpecializes (Opens.mem_top y) hxy]
  simp only [ConcreteCategory.comp_apply, map_zero, hgerm y hy]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Modules formalCompletion

/-- On a locally Noetherian scheme where every point specializes to the support of `I`, a
global function vanishing on every positive thickening defined by `I` is zero. -/
theorem eq_zero_of_forall_formalCompletionToScheme_appTop_eq_zero
    {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ y ∈ I.support, x ⤳ y) {s : Γ(X, ⊤)}
    (hs : ∀ n : ℕ, (toScheme X I n).appTop s = 0) : s = 0 := by
  apply (toFormalSections_injective (𝟙_ X.Modules) I hI)
  apply Tower.lim_ext _
  intro n
  have hz : (((𝟙_ X.Modules).toFormalSections I) (0 : Γ(𝟙_ X.Modules, ⊤)) :
      ∀ n, ((𝟙_ X.Modules).formalSectionsTower I).obj n) n = 0 := by
    rw [map_zero, AddSubgroup.coe_zero, Pi.zero_apply]
  exact (toFormalSections_unit_apply I s n).trans <|
    (congrArg ((pullbackObjUnitIso (toScheme X I n)).inv.app ⊤) (hs n)).trans <|
      (map_zero _).trans hz.symm

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Modules

open IdealSheafData in
/-- Under a closed map to an affine base, every point specializes into the inverse image of
the vanishing locus of an ideal contained in the Jacobson radical. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_specializes_mem_support_comap_ofIdealSpec
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (hf : IsClosedMap f) (J : Ideal R) (hJ : J ≤ Ring.jacobson R) (x : X) :
    ∃ y ∈ ((ofIdealSpec J).comap f).support, x ⤳ y := by
  obtain ⟨y, hxy, hy⟩ := hf.exists_specializes_le_asIdeal hJ x
  refine ⟨y, ?_, hxy⟩
  rw [support_comap]
  exact (mem_support_ofIdealSpec_iff (R := .of R) J (f y)).mpr hy

open IdealSheafData in
/-- For a closed map from a locally Noetherian scheme to an affine base, restriction to the
infinitesimal fibres of an ideal in the Jacobson radical detects global sections of a
quasi-coherent module of finite type. -/
theorem toFormalSections_injective_of_isClosedMap {R : Type u} [CommRing R]
    {X : Scheme.{u}} [IsLocallyNoetherian X] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (f : X ⟶ Spec (.of R)) (hf : IsClosedMap f)
    (J : Ideal R) (hJ : J ≤ Ring.jacobson R) :
    Function.Injective (M.toFormalSections ((ofIdealSpec J).comap f)) :=
  M.toFormalSections_injective _ (f.exists_specializes_mem_support_comap_ofIdealSpec hf J hJ)

/-- For a morphism `a : Y ⟶ X` with `I.comap a ≤ L`, a global section vanishing on the `n`-th
infinitesimal neighbourhood of `V(I)` pulls back to a section vanishing on the `n`-th
infinitesimal neighbourhood of `V(L)`. -/
theorem pullbackSections_zero_on_thickening {X Y : Scheme.{u}} (M : X.Modules)
    (a : Y ⟶ X) (I : X.IdealSheafData) (L : Y.IdealSheafData) (hL : I.comap a ≤ L)
    (n : ℕ) (s : Γ(M, ⊤))
    (hs : (formalCompletion.toScheme X I n).pullbackSections M ⊤ s = 0) :
    (formalCompletion.toScheme Y L n).pullbackSections
      ((pullback a).obj M) ⊤ (a.pullbackSections M ⊤ s) = 0 := by
  let iX := formalCompletion.toScheme X I n
  let iY := formalCompletion.toScheme Y L n
  let m := (formalCompletion.map a hL).app n
  have sq : CommSq m iY iX a := ⟨formalCompletion.map_app_toScheme a hL n⟩
  have h := pullbackCompIsoOfCommSq_hom_app_pullbackSections sq M s
  -- The two pullbacks along the top and left edges preserve the zero section.
  refine h.symm.trans ?_
  exact (congrArg (fun t : Γ((pullback iX).obj M, ⊤) ↦
    ((pullbackCompIsoOfCommSq sq).hom.app M).app ⊤
      (m.pullbackSections ((pullback iX).obj M) ⊤ t)) hs).trans
      ((congrArg _ (map_zero (m.pullbackSections ((pullback iX).obj M) ⊤))).trans (map_zero _))

end AlgebraicGeometry.Scheme.Modules
