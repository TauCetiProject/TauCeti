/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Pullback of local sections

The unit of pullback and pushforward gives a semilinear map on sections over every open.
These maps commute with coefficient maps (also through a commutative square of modules,
`Scheme.Hom.app_comp_pullbackSections_comp`), restriction, the identity and composition of scheme
morphisms, and they carry a relation `r • t = s|_V` to the same relation between pullbacks
(`Scheme.Hom.pullbackSections_smul_eq_map`, `Scheme.Hom.pullbackSections_smul_map_eq_map`).
Transporting a section along an isomorphism of modules does not change whether its pullback
vanishes (`Scheme.Hom.pullbackSections_hom_app_eq_zero_iff`).
`Scheme.Hom.pullbackSectionsLE` also restricts the pullback to any smaller open in the source.
The composition equation identifies direct and iterated pullback through the canonical
pullback-composition isomorphism, so sections can be compared across successive morphisms.
Pullback of sections is also compatible with the oplax monoidal structure of pullback: the
tensor comparison `g^* (M ⊗ N) ⟶ g^* M ⊗ g^* N` sends the pullback of the image of `x ⊗ y` to the
image of the tensor product of the pullbacks of `x` and `y`, and the identification
`g^* 𝒪_X ≅ 𝒪_Y` sends the pullback of a function `r` to `g^♯ r`. These make pullback of sections
multiplicative on sections of algebras. Under the same identification, the morphism `𝒪_Y ⟶ g^* M`
of a pulled-back global section is the pullback of the morphism `𝒪_X ⟶ M` of the section
(`Scheme.Modules.unitHomEquivTop_symm_pullbackSections`), so the pullback of a free generator is a
free generator (`Scheme.Modules.isIso_unitHomEquivTop_symm_pullbackSectionsLE`).
For a module `N` on `Y`, the adjunct
`g^* 𝒪_X ⟶ N` of the morphism `𝒪_X ⟶ g_* N` of a global section of `g_* N` is the morphism
`𝒪_Y ⟶ N` of the same section of `N`
(`Scheme.Hom.pullbackPushforwardAdjunction_homEquiv_symm_unitHomEquivTop_symm`).
Along the inclusion `U.ι` of an open, pulling back sections over `U` is a bijection onto the global
sections of the pullback (`Scheme.Modules.bijective_pullbackSectionsLE_ι`), linear over any ring
acting through functions (`Scheme.Modules.exists_linearEquiv_pullbackSectionsLE_ι`). Moreover, along
an open immersion the comparison of restriction with pullback sends a restricted section to the
pulled-back section (`Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv`).
Along an open immersion `g`, pulling back sections over an open in the image of `g` is bijective
(`Scheme.Hom.bijective_pullbackSections_of_le_opensRange`), so products of sections generate the
sections of a tensor product there exactly when they do after pullback
(`Scheme.Hom.surjective_sectionsFunctor_μ_iff_pullback`).
A morphism out of a pullback is determined by its values on pulled-back sections
(`Scheme.Modules.pullback_hom_ext`), even by its values on sections over affine opens
(`Scheme.Modules.pullback_hom_ext_of_isAffineOpen`), and along a composite `p ≫ g` even by
the restrictions of these values to the preimages under `p` of affine opens
(`Scheme.Modules.pullback_comp_hom_ext_of_isAffineOpen`), with its adjunction transpose evaluated by
`Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply`, dually the transpose of
`φ : M ⟶ f_* N` sends restricted pulled-back sections to restrictions of their images
(`Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_symm_app_pullbackSectionsLE`), so the
counit `f^* f_* N ⟶ N` restricts sections
(`Scheme.Modules.pullbackPushforwardAdjunction_counit_app_app_pullbackSectionsLE`), and
composite morphisms out of iterated pullbacks are evaluated by
`Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections` and
`Scheme.Modules.pullbackComp_inv_app_comp_map_comp_app_pullbackSectionsLE`. For a section `f`
of `g`, the identification `f^* g^* M ≅ M` sends iterated pulled-back sections back to themselves
(`Scheme.Modules.pullbackCompIsoId_hom_app_pullbackSectionsLE`), and along a triangle `f ≫ g = h`
the identification `f^* g^* M ≅ h^* M` sends them to the pulled-back sections along `h`
(`Scheme.Modules.pullbackCompIsoOfEq_hom_app_pullbackSectionsLE`).
An isomorphism `g^* M ≅ N` matching pulled-back sections of `M` with sections of `N` induces one
`(f ≫ g)^* M ≅ f^* N` matching their further pullbacks along `f`
(`Scheme.Hom.exists_pullbackIso_comp_of_pullback`).
Along equal morphisms, the identifications of pullbacks carry pulled-back sections to pulled-back
sections (`Scheme.Modules.eqToHom_comp_app_pullbackSections`,
`Scheme.Modules.pullbackCongr_comp_app_pullbackSections`), and transports of a pulled-back section
along equalities of modules combine (`Scheme.Modules.eqToHom_app_pullbackSectionsLE_eqToHom_app`).
Over base rings, pullback of sections of `g^* M` along `h`, with values in sections of
`(h ≫ g)^* M`, is semilinear for the ring homomorphism under `h`
(`Scheme.Modules.pullbackCompSections`), and commutes with restriction and with pullback of
sections of `M` (`Scheme.Modules.pullbackCompSections_map`,
`Scheme.Modules.pullbackCompSections_pullbackSections`).

## References

* `Scheme.Hom.surjective_sectionsFunctor_μ_iff_pullback`,
  `Scheme.Hom.bijective_pullbackSections_of_le_opensRange` and
  `Scheme.Modules.unitHomEquivTop_symm_pullbackSections` are adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Modules/Pullback/SectionProducts.lean` and
  `QPainleve/AlgebraicGeometry/Modules/Pullback/Sections.lean`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) (U : X.Opens)
/-- Pulling back sections along `g`, as a semilinear map over pullback of local functions. -/
def pullbackSections : Γ(M, U) →ₛₗ[(g.app U).hom]
    Γ((pullback g).obj M, g ⁻¹ᵁ U) where
  toFun := ((pullbackPushforwardAdjunction g).unit.app M).app U
  map_add' := map_add _
  map_smul' r s := ((pullbackPushforwardAdjunction g).unit.app M).app_smul r s
/-- Pullback of sections is the component of the pullback--pushforward adjunction unit. -/
lemma pullbackSections_apply (s : Γ(M, U)) :
    pullbackSections g M U s = ((pullbackPushforwardAdjunction g).unit.app M).app U s := (rfl)

/-- Pullback of sections is natural in the coefficient sheaf. -/
lemma pullbackSections_naturality {N : X.Modules} (f : M ⟶ N) (s : Γ(M, U)) :
    ((pullback g).map f).app (g ⁻¹ᵁ U) (pullbackSections g M U s) =
      pullbackSections g N U (f.app U s) := by
  exact congr($((pullbackPushforwardAdjunction g).unit.naturality f).app U s).symm

variable {M} {U} in
/-- For a commutative square `α ≫ b = g^* a ≫ β`, applying `a` to sections before pulling them back
and applying `β` is pulling them back and applying `α` and `b`. -/
theorem app_comp_pullbackSections_comp {N : X.Modules} {M' N' : Y.Modules} {a : M ⟶ N}
    {b : M' ⟶ N'} {α : (pullback g).obj M ⟶ M'} {β : (pullback g).obj N ⟶ N'}
    (h : α ≫ b = (pullback g).map a ≫ β) {ι : Type*} (m : ι → Γ(M, U)) :
    β.app (g ⁻¹ᵁ U) ∘ pullbackSections g N U ∘ a.app U ∘ m =
      b.app (g ⁻¹ᵁ U) ∘ α.app (g ⁻¹ᵁ U) ∘ pullbackSections g M U ∘ m := funext fun k ↦ by
  simp only [Function.comp_apply, ← ConcreteCategory.comp_apply (α.app (g ⁻¹ᵁ U)),
    ← Scheme.Modules.Hom.comp_app, h]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackSections_naturality]

/-- Pullback of sections commutes with restriction to smaller opens. -/
lemma pullbackSections_restrict {V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    ((pullback g).obj M).presheaf.map ((TopologicalSpace.Opens.map g.base).map i).op
      (pullbackSections g M U s) = pullbackSections g M V (M.presheaf.map i.op s) := by
  exact (PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction g).unit.app M).val i.op s).symm

/-- A relation `r • t = s|_V` between sections pulls back along `g`: the pullback of `r` times the
pullback of `t` is the restriction of the pullback of `s` to `g⁻¹ V`. -/
lemma pullbackSections_smul_eq_map {V : X.Opens} (i : V ⟶ U) {s : Γ(M, U)} {t : Γ(M, V)}
    {r : Γ(X, V)} (h : r • t = M.presheaf.map i.op s) :
    g.app V r • pullbackSections g M V t =
      ((pullback g).obj M).presheaf.map ((TopologicalSpace.Opens.map g.base).map i).op
        (pullbackSections g M U s) := by
  rw [pullbackSections_restrict, ← h]
  exact ((pullbackSections g M V).map_smulₛₗ r t).symm

/-- A relation `r • s|_V = t|_V` between restrictions of sections over `U` pulls back along `g` to
the same relation between the restrictions to `g⁻¹ V` of the pulled-back sections. -/
lemma pullbackSections_smul_map_eq_map {V : X.Opens} (i : V ⟶ U) {s t : Γ(M, U)} {r : Γ(X, V)}
    (h : r • M.presheaf.map i.op s = M.presheaf.map i.op t) :
    g.app V r • ((pullback g).obj M).presheaf.map ((TopologicalSpace.Opens.map g.base).map i).op
        (pullbackSections g M U s) =
      ((pullback g).obj M).presheaf.map ((TopologicalSpace.Opens.map g.base).map i).op
        (pullbackSections g M U t) := by
  rw [pullbackSections_restrict]
  exact pullbackSections_smul_eq_map g M U i h

/-- The tensor comparison `g^* (M ⊗ N) ⟶ g^* M ⊗ g^* N` of pullback sends the pullback of the
image of `x ⊗ y` in the sections of `M ⊗ N` to the image of the tensor product of the pullbacks of
`x` and `y`. -/
lemma δ_app_pullbackSections_μ (N : X.Modules) (x : Γ(M, U)) (y : Γ(N, U)) :
    (Functor.OplaxMonoidal.δ (pullback g) M N).app (g ⁻¹ᵁ U)
        (pullbackSections g (M ⊗ N) U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (x ⊗ₜ y))) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (g ⁻¹ᵁ U)) _ _
        (pullbackSections g M U x ⊗ₜ pullbackSections g N U y) := by
  exact SheafOfModules.pullback_δ_app_unit_tmul g.toRingCatSheafHom M N (op U) x y
/-- The identification `g^* 𝒪_X ≅ 𝒪_Y` sends the pullback of a function `r` on `U` to the
function `g^♯ r` on `g⁻¹ U`. -/
lemma pullbackObjUnitIso_hom_app_pullbackSections_ε (r : Γ(X, U)) :
    (pullbackObjUnitIso g).hom.app (g ⁻¹ᵁ U)
        (pullbackSections g (𝟙_ X.Modules) U
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) r)) =
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (g ⁻¹ᵁ U)) (g.app U r) := by
  -- The unit of the adjunction is monoidal, and the unit map of pushforward is `g^♯`.
  have h := congr($((pullbackPushforwardAdjunction g).unit_app_unit_comp_map_η).app U
    (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) r))
  rw [pullback_η, pushforward_ε] at h
  simp only [Scheme.Modules.sectionsFunctor_ε] at h ⊢
  exact h
/-- The identification `g^* 𝒪_X ≅ 𝒪_Y` sends the pullback of a function `r` on `U`, viewed as a
section of `𝒪_X`, to the function `g^♯ r` on `g⁻¹ U`. -/
-- Not `@[simp]`: simp first rewrites `(pullbackObjUnitIso g).hom` on the left-hand side by the simp
-- lemma `pullbackObjUnitIso_hom`, so this lemma could never fire.
lemma pullbackObjUnitIso_hom_app_pullbackSections (r : Γ(X, U)) :
    (pullbackObjUnitIso g).hom.app (g ⁻¹ᵁ U) (pullbackSections g (𝟙_ X.Modules) U r) =
      g.app U r := by
  have h := g.pullbackObjUnitIso_hom_app_pullbackSections_ε U r
  rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε] at h
  -- `h` applies the identity of `ModuleCat.of Γ(X, U) Γ(X, U)` to `r`, and that of
  -- `ModuleCat.of Γ(Y, g ⁻¹ᵁ U) Γ(Y, g ⁻¹ᵁ U)` to `g.app U r`; the carriers of these modules are
  -- the rings only up to unfolding `ModuleCat.of`, so `ModuleCat.id_apply` does not rewrite them,
  -- and the identities are removed by definitional unfolding in `exact`.
  exact h
/-- The identity comparison `(𝟙 X)^* M ≅ M` carries the pullback of a section along the identity
back to the section itself. -/
lemma pullbackSections_id (s : Γ(M, U)) :
    ((pullbackId X).hom.app M).app U (pullbackSections (𝟙 X) M U s) = s := by
  have h := CategoryTheory.unit_conjugateEquiv Adjunction.id
    (pullbackPushforwardAdjunction (𝟙 X)) (pullbackId X).hom M
  rw [conjugateEquiv_pullbackId_hom] at h
  have h' := congrArg (fun a ↦ a.app U s) h
  simp only [Modules.Hom.comp_app, Modules.pushforward_map_app,
    Modules.pushforwardId_inv_app_app] at h'
  rw [pullbackSections_apply]
  exact h'.symm
/-- **Pullback of sections along an open immersion.** Along an open immersion `g`, pulling back
sections over an open `U` contained in the image of `g` is a bijection
`Γ(M, U) → Γ(g^* M, g⁻¹ U)`. -/
theorem bijective_pullbackSections_of_le_opensRange [IsOpenImmersion g]
    (hU : U ≤ g.opensRange) : Function.Bijective (pullbackSections g M U) := by
  have := Modules.isIso_unit_app_app_of_le_opensRange g M hU
  rw [funext (pullbackSections_apply g M U)]
  exact ConcreteCategory.bijective_of_isIso (((pullbackPushforwardAdjunction g).unit.app M).app U)

open Functor.LaxMonoidal in
/-- Over an open `U` contained in the image of an open immersion `g`, products of sections of `M`
and `N` generate the sections of `M ⊗ N` exactly when products of sections of `g^* M` and `g^* N`
generate the sections of `g^* M ⊗ g^* N` over `g⁻¹ U`. -/
theorem surjective_sectionsFunctor_μ_iff_pullback [IsOpenImmersion g] (hU : U ≤ g.opensRange)
    (N : X.Modules) :
    Function.Surjective (μ (sectionsFunctor U) M N) ↔
      Function.Surjective
        (μ (sectionsFunctor (g ⁻¹ᵁ U)) ((pullback g).obj M) ((pullback g).obj N)) := by
  let μ₀ := μ (sectionsFunctor U) M N
  let μ₁ := μ (sectionsFunctor (g ⁻¹ᵁ U)) ((pullback g).obj M) ((pullback g).obj N)
  have hpb (P : X.Modules) := bijective_pullbackSections_of_le_opensRange g P U hU
  -- Pullback identifies the sections of `M ⊗ N` over `U` with those of `g^* M ⊗ g^* N`, and it
  -- sends the product of `x` and `y` to the product of their pullbacks.
  let δ := (Functor.OplaxMonoidal.δ (pullback g) M N).app (g ⁻¹ᵁ U)
  let a := δ.hom.comp (pullbackSections g (M ⊗ N) U).toAddMonoidHom
  have ha : Function.Bijective a := (ConcreteCategory.bijective_of_isIso δ).comp (hpb (M ⊗ N))
  have ht (x : Γ(M, U)) (y : Γ(N, U)) :
      a (μ₀ (x ⊗ₜ y)) = μ₁ (pullbackSections g M U x ⊗ₜ pullbackSections g N U y) := calc
    _ = δ ((pullbackSections g (M ⊗ N) U).toAddMonoidHom (μ₀ (x ⊗ₜ y))) :=
      AddMonoidHom.comp_apply _ _ _
    _ = _ := by
      rw [LinearMap.toAddMonoidHom_coe]
      exact δ_app_pullbackSections_μ g M U N x y
  constructor
  · intro h t
    obtain ⟨s, rfl⟩ := ha.surjective t
    obtain ⟨v, rfl⟩ := h s
    induction v using TensorProduct.inductionOn with
    | tmul x y => exact ⟨_, (ht x y).symm⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      refine ⟨r + s, ?_⟩
      rw [map_add μ₁.hom, hr, hs, map_add μ₀.hom]
      exact (map_add a (μ₀ x) (μ₀ y)).symm
  · intro h t
    obtain ⟨s, hs⟩ := h (a t)
    suffices ∃ v, a (μ₀ v) = μ₁ s from this.imp fun v hv ↦ ha.injective (hv.trans hs)
    clear hs
    induction s using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨x, rfl⟩ := (hpb M).surjective x
      obtain ⟨y, rfl⟩ := (hpb N).surjective y
      exact ⟨_, ht x y⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      refine ⟨r + s, ?_⟩
      rw [map_add μ₀.hom, map_add μ₁.hom, ← hr, ← hs]
      exact map_add a (μ₀ r) (μ₀ s)

variable {Z : Scheme.{u}} (f : Z ⟶ Y)
/-- The composition comparison carries the pullback of a section to its iterated pullback. -/
lemma pullbackSections_comp (s : Γ(M, U)) :
    ((pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U)
      (pullbackSections (f ≫ g) M U s) =
    pullbackSections f ((pullback g).obj M) (g ⁻¹ᵁ U)
      (pullbackSections g M U s) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv M
  rw [conjugateEquiv_pullbackComp_inv] at h
  exact (congrArg (fun a ↦ a.app U s) h).symm

variable (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U)
/-- Pull back a section along `g` and restrict it to an open contained in its inverse image. -/
def pullbackSectionsLE : Γ(M, U) →ₛₗ[(g.appLE U V hV).hom] Γ((pullback g).obj M, V) where
  toFun s := ((pullback g).obj M).presheaf.map (homOfLE hV).op (Scheme.Hom.pullbackSections g M U s)
  map_add' := by simp
  map_smul' r s := by
    rw [map_smulₛₗ, map_smul]
    rfl
/-- Pullback to a smaller open is restriction of the pullback to the full inverse image. -/
lemma pullbackSectionsLE_apply (s : Γ(M, U)) :
    pullbackSectionsLE g M U V hV s =
      ((pullback g).obj M).presheaf.map (homOfLE hV).op (g.pullbackSections M U s) :=
  (rfl)
/-- Pullback to a smaller open commutes with restriction of the section in the target. -/
lemma pullbackSectionsLE_map {U' : X.Opens} (i : U' ⟶ U) (hV' : V ≤ g ⁻¹ᵁ U') (s : Γ(M, U)) :
    pullbackSectionsLE g M U' V hV' (M.presheaf.map i.op s) = pullbackSectionsLE g M U V hV s := by
  rw [pullbackSectionsLE_apply, pullbackSectionsLE_apply, ← pullbackSections_restrict,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  -- Both sides restrict along a morphism `V ⟶ g⁻¹ U`, and `congr` uses that there is only one.
  congr 2
/-- Pullback to a smaller open is compatible with restriction in the source. -/
lemma presheaf_map_pullbackSectionsLE {V' : Y.Opens} (i : V' ⟶ V) (s : Γ(M, U)) :
    ((pullback g).obj M).presheaf.map i.op (pullbackSectionsLE g M U V hV s) =
      pullbackSectionsLE g M U V' (i.le.trans hV) s := by
  rw [pullbackSectionsLE_apply, pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp]
  -- Both sides restrict along a morphism `V' ⟶ g⁻¹ U`, and `congr` uses that there is only one.
  congr 2
/-- Pullback to the full inverse image agrees with the canonical section pullback. -/
@[simp] lemma pullbackSectionsLE_self (s : Γ(M, U)) :
    pullbackSectionsLE g M U (g ⁻¹ᵁ U) le_rfl s = Scheme.Hom.pullbackSections g M U s := by
  simp [pullbackSectionsLE]
/-- Pulling a global section back to the whole source agrees with the canonical section
pullback, the inverse image of the whole target being the whole source. -/
@[simp] lemma pullbackSectionsLE_top (s : Γ(M, ⊤)) :
    pullbackSectionsLE g M ⊤ ⊤ g.preimage_top.ge s = Scheme.Hom.pullbackSections g M ⊤ s :=
  pullbackSectionsLE_self g M ⊤ s
/-- The identification `g^* 𝒪_X ≅ 𝒪_Y` sends the pullback of a function `r` on `U` to an open
`V ≤ g⁻¹ U`, viewed as a section of `𝒪_X`, to the function `g^♯ r` on `V`. -/
lemma pullbackObjUnitIso_hom_app_pullbackSectionsLE (r : Γ(X, U)) :
    (pullbackObjUnitIso g).hom.app V (pullbackSectionsLE g (𝟙_ X.Modules) U V hV r) =
      g.appLE U V hV r := by
  have h : (pullbackObjUnitIso g).hom.app V (((pullback g).obj (𝟙_ X.Modules)).presheaf.map
        (homOfLE hV).op (pullbackSections g (𝟙_ X.Modules) U r)) =
      Y.presheaf.map (homOfLE hV).op ((pullbackObjUnitIso g).hom.app (g ⁻¹ᵁ U)
        (pullbackSections g (𝟙_ X.Modules) U r)) :=
    PresheafOfModules.naturality_apply (pullbackObjUnitIso g).hom.val (homOfLE hV).op _
  -- The steps are composed as terms: `Γ(X, U)` and `Γ(𝟙_ X.Modules, U)` agree only up to
  -- unfolding, so rewriting does not find them. By definition `g.appLE U V hV` is `g.app U`
  -- followed by restriction to `V`.
  exact (congrArg _ (pullbackSectionsLE_apply g (𝟙_ X.Modules) U V hV r)).trans
    (h.trans (congrArg (Y.presheaf.map (homOfLE hV).op)
      (g.pullbackObjUnitIso_hom_app_pullbackSections U r)))
/-- Pullback to a smaller open is natural in the coefficient sheaf. -/
lemma pullbackSectionsLE_naturality {N : X.Modules} (φ : M ⟶ N) (s : Γ(M, U)) :
    ((pullback g).map φ).app V (pullbackSectionsLE g M U V hV s) =
      pullbackSectionsLE g N U V hV (φ.app U s) := by
  have hn := PresheafOfModules.naturality_apply ((pullback g).map φ).val
    (homOfLE hV).op (Scheme.Hom.pullbackSections g M U s)
  have hu := Scheme.Hom.pullbackSections_naturality g M U φ s
  exact hn.trans (congrArg (((pullback g).obj N).presheaf.map (homOfLE hV).op) hu)
/-- The pullback comparison for equal scheme morphisms preserves pulled-back sections. -/
lemma pullbackSectionsLE_congr {g' : Y ⟶ X} (h : g = g') (s : Γ(M, U)) :
    ((pullbackCongr h).hom.app M).app V (pullbackSectionsLE g M U V hV s) =
      pullbackSectionsLE g' M U V (by simpa [← h] using hV) s := by
  subst h
  simp [pullbackCongr]
/-- The composition comparison carries direct pullback to iterated pullback on smaller opens. -/
lemma pullbackSectionsLE_comp {W : Z.Opens} (hW : W ≤ f ⁻¹ᵁ V) (s : Γ(M, U)) :
    ((pullbackComp f g).inv.app M).app W
      (pullbackSectionsLE (f ≫ g) M U W (hW.trans (Set.preimage_mono hV)) s) =
    pullbackSectionsLE f ((pullback g).obj M) V W hW
      (pullbackSectionsLE g M U V hV s) := by
  have h := Scheme.Hom.pullbackSections_comp g M U f s
  have hn := PresheafOfModules.naturality_apply ((pullbackComp f g).inv.app M).val
    (homOfLE (show W ≤ (f ≫ g) ⁻¹ᵁ U from hW.trans
      (Set.preimage_mono (show (V : Set Y) ⊆ (g ⁻¹ᵁ U : Set Y) from hV)))).op
    (Scheme.Hom.pullbackSections (f ≫ g) M U s)
  dsimp only [pullbackSectionsLE, LinearMap.coe_mk, AddHom.coe_mk]
  -- The naturality equation uses the ModuleCat components before forgetting to groups.
  erw [hn]
  erw [h]
  have hr := Scheme.Hom.pullbackSections_restrict f ((pullback g).obj M) (g ⁻¹ᵁ U)
    (homOfLE hV) (Scheme.Hom.pullbackSections g M U s)
  rw [← hr, ← ((pullback f).obj ((pullback g).obj M)).presheaf.map_comp_apply]
  rfl
/-- The forward composition comparison carries iterated pullback to direct pullback. -/
lemma pullbackSectionsLE_comp_hom {W : Z.Opens} (hW : W ≤ f ⁻¹ᵁ V)
    (s : Γ(M, U)) :
    ((pullbackComp f g).hom.app M).app W
      (pullbackSectionsLE f ((pullback g).obj M) V W hW
        (pullbackSectionsLE g M U V hV s)) =
    pullbackSectionsLE (f ≫ g) M U W
      (hW.trans (Set.preimage_mono (show (V : Set Y) ⊆ (g ⁻¹ᵁ U : Set Y) from hV))) s := by
  rw [← pullbackSectionsLE_comp g M U f V hV hW]
  simpa only [Iso.app_hom, Iso.app_inv, Modules.Hom.comp_app, Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using congrArg
    (fun a : (pullback (f ≫ g)).obj M ⟶ (pullback (f ≫ g)).obj M ↦ a.app W
      (pullbackSectionsLE (f ≫ g) M U W _ s)) ((pullbackComp f g).app M).inv_hom_id

/-- Pulling a morphism `φ` out of `g^* M` back along `f` and precomposing with the composition
comparison sends a section pulled back along `f ≫ g` to the pullback along `f` of the value of
`φ` on its pullback along `g`. -/
lemma pullbackComp_inv_app_comp_map_app_pullbackSectionsLE {N : Y.Modules}
    (φ : (pullback g).obj M ⟶ N) {W : Z.Opens} (hW : W ≤ f ⁻¹ᵁ V) (s : Γ(M, U)) :
    ((pullbackComp f g).inv.app M ≫ (pullback f).map φ).app W
      (pullbackSectionsLE (f ≫ g) M U W
        (hW.trans (Set.preimage_mono (show (V : Set Y) ⊆ (g ⁻¹ᵁ U : Set Y) from hV))) s) =
    pullbackSectionsLE f N V W hW (φ.app V (pullbackSectionsLE g M U V hV s)) := by
  rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackSectionsLE_comp g M U f V hV hW,
    pullbackSectionsLE_naturality]

/-- An isomorphism `g^* M ≅ N` carrying the pullbacks along `g` of sections `t i` of `M` to
sections `s i` of `N` induces an isomorphism `(f ≫ g)^* M ≅ f^* N` carrying the pullbacks along
`f ≫ g` of the `t i` to the pullbacks along `f` of the `s i`. -/
theorem exists_pullbackIso_comp_of_pullback {N : Y.Modules} (d : (pullback g).obj M ≅ N)
    {ι : Type*} (t : ι → Γ(M, U)) (s : ι → Γ(N, V))
    (hd : ∀ i, d.hom.app V (pullbackSectionsLE g M U V hV (t i)) = s i)
    {W : Z.Opens} (hW : W ≤ f ⁻¹ᵁ V) :
    ∃ e : (pullback (f ≫ g)).obj M ≅ (pullback f).obj N, ∀ i,
      e.hom.app W (pullbackSectionsLE (f ≫ g) M U W
        (hW.trans (Set.preimage_mono (show (V : Set Y) ⊆ (g ⁻¹ᵁ U : Set Y) from hV))) (t i)) =
      pullbackSectionsLE f N V W hW (s i) := by
  refine ⟨((pullbackComp f g).app M).symm ≪≫ (pullback f).mapIso d, fun i ↦ ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    pullbackComp_inv_app_comp_map_app_pullbackSectionsLE g M U f V hV d.hom hW, hd]

/-- Along an open immersion `j`, the comparison `N|_Z ≅ j^* N` sends the restriction of a section
`s` of `N` over `j(U)` to the pullback of `s` restricted to `U`. -/
theorem
    _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv
    (N : Y.Modules) (j : Z ⟶ Y) [IsOpenImmersion j] (U : Z.Opens) (s : Γ(N, j ''ᵁ U)) :
    ((restrictFunctorIsoPullback j).hom.app N).app U ((N.restrictAppIso j U).inv s) =
      j.pullbackSectionsLE N (j ''ᵁ U) U (j.preimage_image_eq U).ge s := by
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction j)
    (pullbackPushforwardAdjunction j) N
  -- `restrictFunctorIsoPullback j` is defined as this `leftAdjointUniq`.
  rw [← restrictFunctorIsoPullback] at hu
  have hn := NatTrans.naturality_apply ((restrictFunctorIsoPullback j).hom.app N).mapPresheaf
    (homOfLE (j.preimage_image_eq U).ge).op (((restrictAdjunction j).unit.app N).app (j ''ᵁ U) s)
  rw [mapPresheaf_app, mapPresheaf_app] at hn
  rw [pullbackSectionsLE_apply, pullbackSections_apply, ← hu]
  -- `hn` ends with the composite unit evaluated componentwise; the goal evaluates the composite,
  -- which agrees by the `rfl` lemmas `Hom.comp_app` and `pushforward_map_app`. Rewriting with them
  -- fails because the goal is only type-correct up to `Γ((pushforward j).obj _, V) = Γ(_, j⁻¹ V)`.
  refine Eq.trans ?_ (hn.trans rfl)
  apply congrArg (((restrictFunctorIsoPullback j).hom.app N).app U)
  rw [restrictAdjunction_unit_app_app]
  -- The restriction adjunction is constructed with a functor unitor; write its component
  -- through `restrictAppIso`, retaining that isomorphism rather than reducing it to identity.
  change (N.restrictAppIso j U).inv s =
    (N.restrict j).presheaf.map (homOfLE (j.preimage_image_eq U).ge).op
      ((N.restrictAppIso j (j ⁻¹ᵁ (j ''ᵁ U))).inv
        (N.presheaf.map (homOfLE (j.image_preimage_le (j ''ᵁ U))).op s))
  rw [← ConcreteCategory.comp_apply, restrictAppIso_inv_map, ConcreteCategory.comp_apply,
    ← N.presheaf.map_comp_apply, ← op_comp, homOfLE_comp,
    show homOfLE _ = 𝟙 (j ''ᵁ U) from homOfLE_refl _, op_id,
    N.presheaf.map_id, ConcreteCategory.id_apply]

/-- Pulling back sections over `U` along the open immersion `U.ι : U ⟶ Y` identifies them with the
global sections of the pullback to `U`. The global open is given as any `T` equal to `⊤`, such as
the preimage of `⊤` under a morphism into `U`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.bijective_pullbackSectionsLE_ι {Y : Scheme.{u}}
    (P : Y.Modules) (U : Y.Opens) (T : U.toScheme.Opens) (hT : T = ⊤) :
    Function.Bijective (U.ι.pullbackSectionsLE P U T (hT ▸ by simp)) := by
  subst hT
  have h := P.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv U.ι ⊤
  have he : U.ι ''ᵁ ⊤ = U := by simp
  have hfun : (U.ι.pullbackSectionsLE P (U.ι ''ᵁ ⊤) ⊤ (by simp) : Γ(P, U.ι ''ᵁ ⊤) → _) =
      ((restrictFunctorIsoPullback U.ι).hom.app P).app ⊤ ∘ (P.restrictAppIso U.ι ⊤).inv :=
    funext fun s ↦ (h s).symm
  have hb : Function.Bijective
      (U.ι.pullbackSectionsLE P (U.ι ''ᵁ ⊤) ⊤ (by simp)) := by
    rw [hfun]
    exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)
  have hi : IsIso (homOfLE (U.ι_image_le ⊤)) :=
    homOfLE_isIso_of_eq _ he
  have hf : (U.ι.pullbackSectionsLE P U ⊤ (by simp) : Γ(P, U) → _) =
      U.ι.pullbackSectionsLE P (U.ι ''ᵁ ⊤) ⊤ (by simp) ∘
        P.presheaf.map (homOfLE (U.ι_image_le ⊤)).op := by
    ext s
    exact (U.ι.pullbackSectionsLE_map P U ⊤ (by simp)
      (homOfLE (U.ι_image_le ⊤)) (by simp) s).symm
  rw [hf]
  exact hb.comp (ConcreteCategory.bijective_of_isIso _)

/-- Pulling back sections over `U` along `U.ι : U ⟶ Y` is an `R`-linear equivalence onto the global
sections of the pullback to `U`, when each `r : R` acts on the sections over `U` as a function `φ r`
on `U` and on the global sections of the pullback as the pullback of `φ r`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_linearEquiv_pullbackSectionsLE_ι
    {Y : Scheme.{u}} (P : Y.Modules) (U : Y.Opens) {R : Type*} [Semiring R] [Module R Γ(P, U)]
    [Module R Γ((pullback U.ι).obj P, ⊤)] (φ : R → Γ(Y, U))
    (h : ∀ (r : R) (s : Γ(P, U)), r • s = φ r • s)
    (h' : ∀ (r : R) (t : Γ((pullback U.ι).obj P, ⊤)),
      r • t = U.ι.appLE U ⊤ (by simp) (φ r) • t) :
    ∃ e : Γ(P, U) ≃ₗ[R] Γ((pullback U.ι).obj P, ⊤),
      ∀ s, e s = U.ι.pullbackSectionsLE P U ⊤ (by simp) s :=
  ⟨.ofBijective
    { toFun := U.ι.pullbackSectionsLE P U ⊤ (by simp)
      map_add' := map_add _
      map_smul' r s := by rw [h, map_smulₛₗ, RingHom.id_apply, h'] }
    (P.bijective_pullbackSectionsLE_ι U ⊤ rfl), LinearEquiv.ofBijective_apply _⟩

/-- For isomorphic modules `M ≅ N`, every section of `g^* M` over `g⁻¹ U` is pulled back from `M`
exactly when every section of `g^* N` over `g⁻¹ U` is pulled back from `N`. -/
theorem surjective_pullbackSections_iff_of_iso {N : X.Modules} (e : M ≅ N) :
    Function.Surjective (pullbackSections g M U) ↔
      Function.Surjective (pullbackSections g N U) := by
  have h : ⇑(pullbackSections g N U) ∘ ⇑(e.hom.app U) =
      ⇑(((pullback g).map e.hom).app (g ⁻¹ᵁ U)) ∘ ⇑(pullbackSections g M U) :=
    funext fun s ↦ (pullbackSections_naturality g M U e.hom s).symm
  rw [← Function.Surjective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    (((pullback g).map e.hom).app (g ⁻¹ᵁ U))), ← h, Function.Surjective.of_comp_iff _
      (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2]

/-- For an isomorphism `e : M ≅ N`, the pullback along `g` of the image under `e` of a section `s`
of `M` vanishes exactly when the pullback of `s` does. -/
theorem pullbackSections_hom_app_eq_zero_iff {N : X.Modules} (e : M ≅ N) (s : Γ(M, U)) :
    pullbackSections g N U (e.hom.app U s) = 0 ↔ pullbackSections g M U s = 0 := by
  rw [← pullbackSections_naturality]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1

/-- Pullback to a smaller open is injective if pullback to the full inverse image is injective
and restriction to that smaller open is an isomorphism. -/
lemma pullbackSectionsLE_injective_of_isIso
    [IsIso (homOfLE hV)] (h : Function.Injective (g.pullbackSections M U)) :
    Function.Injective (g.pullbackSectionsLE M U V hV) := by
  intro s t hst
  apply h
  exact (ConcreteCategory.bijective_of_isIso
    (((pullback g).obj M).presheaf.map (homOfLE hV).op)).injective
      ((g.pullbackSectionsLE_apply M U V hV s).symm.trans
        (hst.trans (g.pullbackSectionsLE_apply M U V hV t)))

/-- For `h : f ≫ g = gf`, pulling a global section back along `gf` and identifying
`gf^* M ≅ f^* g^* M` gives its iterated pullback along `g` and then `f`. -/
lemma pullbackSections_comp_of_eq {gf : Z ⟶ X} (h : f ≫ g = gf) (s : Γ(M, ⊤)) :
    ((pullbackComp f g).inv.app M).app ⊤ (((pullbackCongr h).inv.app M).app ⊤
      (pullbackSections gf M ⊤ s)) =
    pullbackSections f ((pullback g).obj M) ⊤ (pullbackSections g M ⊤ s) := by
  subst h
  exact pullbackSections_comp g M ⊤ f s

/-- For `h : f ≫ g = gf`, if every section of `g^* M` over `g⁻¹ U` is pulled back from `M` and every
section of `f^* g^* M` over `f⁻¹ g⁻¹ U` is pulled back from `g^* M`, then every section of `gf^* M`
over `gf⁻¹ U` is pulled back from `M`. -/
theorem surjective_pullbackSections_of_comp_eq {gf : Z ⟶ X} (h : f ≫ g = gf)
    (hg : Function.Surjective (pullbackSections g M U))
    (hf : Function.Surjective (pullbackSections f ((pullback g).obj M) (g ⁻¹ᵁ U))) :
    Function.Surjective (pullbackSections gf M U) := by
  subst h
  refine (Function.Surjective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    (((pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U))) _).mp ?_
  exact (congrArg Function.Surjective
    (funext fun s ↦ pullbackSections_comp g M U f s)).mpr (hf.comp hg)

/-- A morphism out of a pullback `g^* M` is determined by its values on the pullbacks of the
sections of `M`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.pullback_hom_ext {g : Y ⟶ X} {M : X.Modules}
    {N : Y.Modules} {φ ψ : (pullback g).obj M ⟶ N}
    (h : ∀ (U : X.Opens) (s : Γ(M, U)),
      φ.app (g ⁻¹ᵁ U) (pullbackSections g M U s) = ψ.app (g ⁻¹ᵁ U) (pullbackSections g M U s)) :
    φ = ψ := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  simp only [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app]
  have h' := h U s
  rw [pullbackSections_apply] at h'
  exact (ConcreteCategory.comp_apply _ _ s).trans
    (h'.trans (ConcreteCategory.comp_apply _ _ s).symm)

variable {U} in
/-- The inverse of the identification `g^* 𝒪_X ≅ 𝒪_Y` sends the function `g^♯ r` on an open
`V ≤ g ⁻¹ᵁ U`, for a function `r` on `U`, to the pull-back of `r`, viewed as a section of `𝒪_X`,
restricted to `V`. -/
@[simp↓]
theorem pullbackObjUnitIso_inv_app_appLE (r : Γ(X, U)) :
    (pullbackObjUnitIso g).inv.app V (g.appLE U V hV r) =
      g.pullbackSectionsLE (𝟙_ X.Modules) U V hV r :=
  (congrArg _ (g.pullbackObjUnitIso_hom_app_pullbackSectionsLE U V hV r).symm).trans
    ((pullbackObjUnitIso g).modules_hom_inv_id_app_apply V _)

open MonoidalCategory in
/-- The pullback of the global section `1` of the structure sheaf is the global section `1`,
under the identification `g^* 𝒪_X ≅ 𝒪_Y`. -/
lemma pullbackObjUnitIso_inv_app_one :
    (pullbackObjUnitIso g).inv.app ⊤ (1 : Γ(Y, ⊤)) =
      pullbackSections g (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)) := by
  have h := g.pullbackObjUnitIso_inv_app_appLE ⊤ g.preimage_top.ge (1 : Γ(X, ⊤))
  rw [map_one] at h
  exact h.trans (pullbackSectionsLE_top g _ _)

/-- The morphism `𝒪_Y ⟶ g^* M` of a pulled-back global section is the pullback of the morphism
`𝒪_X ⟶ M` of the section, under the identification `g^* 𝒪_X ≅ 𝒪_Y`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_symm_pullbackSections
    (s : Γ(M, ⊤)) :
    ((pullback g).obj M).unitHomEquivTop.symm (pullbackSections g M ⊤ s) =
      (pullbackObjUnitIso g).inv ≫ (pullback g).map (M.unitHomEquivTop.symm s) := by
  apply ((pullback g).obj M).unitHomEquivTop.symm_apply_eq.mpr
  -- Both sides evaluate the morphism at `1`; the pullback of `1` is `1`
  -- (`pullbackObjUnitIso_inv_app_one`), and `g ⁻¹ᵁ ⊤` is `⊤`.
  calc pullbackSections g M ⊤ s
      = pullbackSections g M ⊤ (M.unitHomEquivTop (M.unitHomEquivTop.symm s)) := by
        rw [Equiv.apply_symm_apply]
    _ = ((pullback g).map (M.unitHomEquivTop.symm s)).app (g ⁻¹ᵁ ⊤)
          (pullbackSections g (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤))) := by
        rw [unitHomEquivTop_apply]
        exact (pullbackSections_naturality g (𝟙_ X.Modules) ⊤ _ (1 : Γ(X, ⊤))).symm
    _ = _ := by
        rw [← pullbackObjUnitIso_inv_app_one]
        symm
        exact unitHomEquivTop_apply _ _

/-- The pullback of a free generator is a free generator of the pullback. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isIso_unitHomEquivTop_symm_pullbackSectionsLE
    {M : X.Modules} (s : Γ(M, ⊤))
    (hs : IsIso (C := X.Modules) (M.unitHomEquivTop.symm s)) :
    IsIso (C := Y.Modules)
      (((pullback g).obj M).unitHomEquivTop.symm
        (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s)) := by
  -- `𝟙_ X.Modules` is by definition `SheafOfModules.unit X.ringCatSheaf`; read as a morphism `p` of
  -- `X.Modules`, the morphism of `s` lets instance search work in the categories of modules.
  let p : unit X ⟶ M := M.unitHomEquivTop.symm s
  have : IsIso p := hs
  rw [pullbackSectionsLE_top, unitHomEquivTop_symm_pullbackSections]
  exact inferInstanceAs (IsIso ((pullbackObjUnitIso g).inv ≫ (pullback g).map p))

/-- The pullback of `1` freely generates the pullback of the structure sheaf. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isIso_unitHomEquivTop_symm_pullbackSectionsLE_one :
    IsIso (C := Y.Modules)
      (((pullback g).obj (𝟙_ X.Modules)).unitHomEquivTop.symm
        (g.pullbackSectionsLE (𝟙_ X.Modules) ⊤ ⊤ g.preimage_top.ge (1 : Γ(X, ⊤)))) :=
  isIso_unitHomEquivTop_symm_pullbackSectionsLE g (M := 𝟙_ X.Modules) (1 : Γ(X, ⊤))
    (isIso_unitHomEquivTop_symm_one (X := X))

/-- The morphism `g^* 𝒪_X ≅ 𝒪_Y ⟶ N` attached to a global section `t` sends `g^* 1` to `t`. -/
lemma pullbackObjUnitIso_hom_comp_unitHomEquivTop_symm_app_pullbackSectionsLE_one
    {N : Y.Modules} (t : Γ(N, ⊤)) :
    ((pullbackObjUnitIso g).hom ≫ (N.unitHomEquivTop.symm t : unit Y ⟶ N)).app ⊤
      (g.pullbackSectionsLE (𝟙_ X.Modules) ⊤ ⊤ g.preimage_top.ge (1 : Γ(X, ⊤))) = t := by
  -- Compose the steps explicitly since `unitHomEquivTop` takes values in `SheafOfModules`,
  -- whereas `pullbackObjUnitIso` is an isomorphism in `Y.Modules`.
  refine (Scheme.Modules.Hom.comp_app_apply (pullbackObjUnitIso g).hom
    (N.unitHomEquivTop.symm t : unit Y ⟶ N) _).trans ?_
  rw [pullbackObjUnitIso_hom_app_pullbackSectionsLE]
  -- `g^♯ 1 = 1`, and the morphism attached to `t` sends `1` to `t`.
  refine (congrArg _ (map_one (g.appLE ⊤ ⊤ g.preimage_top.ge).hom)).trans ?_
  exact (N.unitHomEquivTop_apply _).symm.trans (N.unitHomEquivTop.apply_symm_apply t)

/-- Evaluating a morphism on a pulled-back global section is the global section of the
composite with the canonical identification of the pulled-back unit. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.app_pullbackSections_eq_unitHomEquivTop_comp
    (s : Γ(M, ⊤)) {N : Y.Modules} (φ : (pullback g).obj M ⟶ N) :
    φ.app ⊤ (g.pullbackSections M ⊤ s) =
      N.unitHomEquivTop ((pullbackObjUnitIso g).inv ≫
        (pullback g).map (M.unitHomEquivTop.symm s) ≫ φ) := by
  calc
    _ = N.unitHomEquivTop
          (((pullback g).obj M).unitHomEquivTop.symm (g.pullbackSections M ⊤ s) ≫ φ) :=
      (Equiv.symm_apply_eq _).mp
        (unitHomEquivTop_symm_comp (M := (pullback g).obj M) (g.pullbackSections M ⊤ s) φ).symm
    _ = _ := by
      apply congrArg N.unitHomEquivTop
      rw [unitHomEquivTop_symm_pullbackSections g M s]
      exact Category.assoc _ _ _

/-- Multiplication by `r` on the structure sheaf corresponds to `r` as a global section. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_globalSectionsSmul_unit
    (r : Γ(Y, ⊤)) :
    (Scheme.Modules.unit Y).unitHomEquivTop (globalSectionsSmul (Scheme.Modules.unit Y) r) = r := by
  let N := Scheme.Modules.unit Y
  refine (unitHomEquivTop_apply N _).trans ?_
  -- Global sections of the structure sheaf are the global functions, with scalar action given
  -- by multiplication. Evaluate the scalar map at the unit of that ring.
  let one : Γ(N, ⊤) := (1 : Γ(Y, ⊤))
  exact (globalSectionsSmul_app_top_apply N r one).trans (mul_one r)

/-- A map to the structure sheaf evaluates a pulled-back section to `r` if the corresponding
composite out of the structure sheaf is multiplication by `r`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.app_pullbackSections_unitHomEquivTop_eq_of_comp_eq
    {X Y : Scheme.{u}} (j : Y ⟶ X) {M : X.Modules}
    (φ : Scheme.Modules.unit X ⟶ M) (τ : (pullback j).obj M ⟶ Scheme.Modules.unit Y)
    (r : Γ(Y, ⊤)) (h : (pullbackObjUnitIso j).inv ≫ (pullback j).map φ ≫ τ =
      globalSectionsSmul (Scheme.Modules.unit Y) r) :
    τ.app ⊤ (j.pullbackSections M ⊤ (M.unitHomEquivTop φ)) = r := by
  have heval := app_pullbackSections_eq_unitHomEquivTop_comp j M (M.unitHomEquivTop φ) τ
  simp only [M.unitHomEquivTop.symm_apply_apply φ] at heval
  have hscalar : τ.app ⊤ (j.pullbackSections M ⊤ (M.unitHomEquivTop φ)) =
      (Scheme.Modules.unit Y).unitHomEquivTop (globalSectionsSmul (Scheme.Modules.unit Y) r) :=
    heval.trans (congrArg (Scheme.Modules.unit Y).unitHomEquivTop h)
  exact hscalar.trans (unitHomEquivTop_globalSectionsSmul_unit r)

/-- Evaluating the pullback–pushforward adjunction transpose of `φ : f^* M ⟶ N` on a section
`s ∈ Γ(M, V)` agrees with applying `φ` to the pulled-back section `f.pullbackSections M V s`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply
    {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (φ : (pullback f).obj M ⟶ N) (V : Y.Opens) (s : Γ(M, V)) :
    (((pullbackPushforwardAdjunction f).homEquiv M N φ).app V) s =
      φ.app (f ⁻¹ᵁ V) (f.pullbackSections M V s) := by
  rw [Adjunction.homEquiv_unit]
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app]
  exact (ConcreteCategory.comp_apply _ _ s).trans
    (congrArg (φ.app (f ⁻¹ᵁ V)) (f.pullbackSections_apply M V s).symm)

/-- A morphism out of a pullback `g^* M` is determined by its values on the pullbacks of the
sections of `M` over affine opens. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.pullback_hom_ext_of_isAffineOpen {g : Y ⟶ X}
    {M : X.Modules} {N : Y.Modules} {φ ψ : (pullback g).obj M ⟶ N}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ s : Γ(M, U),
      φ.app (g ⁻¹ᵁ U) (pullbackSections g M U s) = ψ.app (g ⁻¹ᵁ U) (pullbackSections g M U s)) :
    φ = ψ := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext s
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUV ↦ ?_
  rw [← Scheme.Modules.Hom.naturality_apply, ← Scheme.Modules.Hom.naturality_apply,
    pullbackPushforwardAdjunction_homEquiv_app_apply,
    pullbackPushforwardAdjunction_homEquiv_app_apply]
  exact h U hU _

/-- A morphism out of the pullback `(p ≫ g)^* M` along a composite is determined by its values on
the pullbacks of the sections of `M` over affine opens `U`, restricted to the preimages under `p`
of the affine opens `V ≤ g⁻¹ U`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.pullback_comp_hom_ext_of_isAffineOpen
    {X Y Z : Scheme.{u}} (p : Z ⟶ Y) (g : Y ⟶ X) {M : X.Modules} {N : Z.Modules}
    {φ ψ : (pullback (p ≫ g)).obj M ⟶ N}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ V : Y.Opens, IsAffineOpen V → ∀ (hVU : V ≤ g ⁻¹ᵁ U)
      (s : Γ(M, U)),
      φ.app (p ⁻¹ᵁ V) ((p ≫ g).pullbackSectionsLE M U (p ⁻¹ᵁ V) (p.preimage_mono hVU) s) =
        ψ.app (p ⁻¹ᵁ V) ((p ≫ g).pullbackSectionsLE M U (p ⁻¹ᵁ V) (p.preimage_mono hVU) s)) :
    φ = ψ := by
  refine Scheme.Modules.pullback_hom_ext_of_isAffineOpen fun U hU s ↦
    Scheme.Modules.sections_ext_of_isAffineOpen (M := (pushforward p).obj N) (V := g ⁻¹ᵁ U)
      fun V hV hVU ↦ ?_
  -- restricting the value on the pullback of `s` is evaluating on the restricted pullback
  have hφ := φ.naturality_apply (homOfLE (p.preimage_mono hVU)) ((p ≫ g).pullbackSections M U s)
  have hψ := ψ.naturality_apply (homOfLE (p.preimage_mono hVU)) ((p ≫ g).pullbackSections M U s)
  have hs := (congrArg _ (pullbackSectionsLE_apply _ _ _ _ _ s).symm).trans
    ((h U hU V hV hVU s).trans (congrArg _ (pullbackSectionsLE_apply _ _ _ _ _ s)))
  exact hφ.symm.trans (hs.trans hψ)

/-- Evaluating a composite morphism `(f ≫ g)^* M ⟶ f^* g^* M ⟶ f^* N ⟶ P` on a pulled-back
section computes the iterated pullback and application of `α` and `β`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules} {N : Y.Modules} {P : X.Modules}
    (α : (pullback g).obj M ⟶ N) (β : (pullback f).obj N ⟶ P)
    (W : Z.Opens) (s : Γ(M, W)) :
    ((pullbackComp f g).inv.app M ≫ (pullback f).map α ≫ β).app
        ((f ≫ g) ⁻¹ᵁ W) ((f ≫ g).pullbackSections M W s) =
      β.app (f ⁻¹ᵁ (g ⁻¹ᵁ W))
        (f.pullbackSections N (g ⁻¹ᵁ W)
          (α.app (g ⁻¹ᵁ W) (g.pullbackSections M W s))) := by
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSections_comp]
  -- `((f ≫ g) ⁻¹ᵁ W)` is definitionally `f ⁻¹ᵁ (g ⁻¹ᵁ W)`.
  exact congrArg (β.app (f ⁻¹ᵁ (g ⁻¹ᵁ W)))
    (Scheme.Hom.pullbackSections_naturality f _ (g ⁻¹ᵁ W) α (g.pullbackSections M W s))

/-- Along a morphism `f` equal to `g`, the identification `f^* M = g^* M` carries pulled-back
sections to pulled-back sections. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.eqToHom_comp_app_pullbackSections
    {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules) {N : X.Modules}
    (β : (pullback g).obj M ⟶ N) (V : Y.Opens) (t : Γ(M, V)) :
    (eqToHom (congrArg (fun k ↦ (pullback k).obj M) h) ≫ β).app (f ⁻¹ᵁ V)
        (f.pullbackSections M V t) =
      N.presheaf.map (eqToHom (by rw [h])).op (β.app (g ⁻¹ᵁ V) (g.pullbackSections M V t)) := by
  subst h
  simp

/-- Transporting along `eqToHom` before and after pulling back a section is pulling back the
section directly, transported along the composite identification. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.eqToHom_app_pullbackSectionsLE_eqToHom_app
    {X Y : Scheme.{u}} {t : X ⟶ Y} {Q : X.Modules} {M N : Y.Modules}
    (p₁ : Q = (pullback t).obj M) (p₂ : M = N) {V : Y.Opens} {O : X.Opens}
    (hO : O ≤ t ⁻¹ᵁ V) (y : Γ(N, V)) :
    (eqToHom p₁.symm).app O (t.pullbackSectionsLE M V O hO ((eqToHom p₂.symm).app V y)) =
      (eqToHom (p₁.trans (congrArg (pullback t).obj p₂)).symm).app O
        (t.pullbackSectionsLE N V O hO y) := by
  subst p₂ p₁
  simp

/-- For equal morphisms `g = g'`, a morphism `g^* M ⟶ g'^* M ⟶ g'^* N ⟶ P` built from `q : M ⟶ N`
sends the pullback of a section `s` along `g` to the restriction of the image of the pullback of
`q s` along `g'`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.pullbackCongr_comp_app_pullbackSections
    {X Y : Scheme.{u}} {g g' : X ⟶ Y} (h : g = g') {M N : Y.Modules} (q : M ⟶ N) {P : X.Modules}
    (β : (pullback g').obj N ⟶ P) (U : Y.Opens) (s : Γ(M, U)) :
    ((pullbackCongr h).hom.app M ≫ (pullback g').map q ≫ β).app (g ⁻¹ᵁ U)
        (g.pullbackSections M U s) =
      P.presheaf.map (eqToHom (by rw [h])).op
        (β.app (g' ⁻¹ᵁ U) (g'.pullbackSections N U (q.app U s))) := by
  subst h
  simp [pullbackCongr, Scheme.Hom.pullbackSections_naturality]

/-- Along a commutative triangle `f ≫ g = h`, the comparison `f^* g^* ≅ h^*` sends the iterated
pullback of a section along `g` and `f` to its pullback along `h`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfEq_hom_app_pullbackSectionsLE
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) (M : Z.Modules)
    (U : Z.Opens) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ V)
    (s : Γ(M, U)) :
    ((pullbackCompIsoOfEq w).hom.app M).app W
        (f.pullbackSectionsLE _ V W hW (g.pullbackSectionsLE M U V hV s)) =
      h.pullbackSectionsLE M U W (by rw [← w]; exact hW.trans (f.preimage_mono hV)) s := by
  rw [pullbackCompIsoOfEq_hom_app, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    pullbackSectionsLE_comp_hom, pullbackSectionsLE_congr]

/-- Around a commutative square `t ≫ r = l ≫ b`, the comparison `t^* r^* ≅ l^* b^*` sends the
iterated pullback of a section along `r` and `t` to its iterated pullback along `b` and `l`, on
any open of the corner contained in both inverse images. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE
    {X Y Z W : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} (sq : CommSq t l r b)
    (M : Z.Modules) (U : Z.Opens) (V : Y.Opens) (hV : V ≤ r ⁻¹ᵁ U) (V' : W.Opens)
    (hV' : V' ≤ b ⁻¹ᵁ U) (O : X.Opens) (hO : O ≤ t ⁻¹ᵁ V) (hO' : O ≤ l ⁻¹ᵁ V') (s : Γ(M, U)) :
    ((pullbackCompIsoOfCommSq sq).hom.app M).app O
        (t.pullbackSectionsLE _ V O hO (r.pullbackSectionsLE M U V hV s)) =
      l.pullbackSectionsLE _ V' O hO' (b.pullbackSectionsLE M U V' hV' s) := by
  simp only [pullbackCompIsoOfCommSq_hom_app, Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackSectionsLE_comp_hom, pullbackSectionsLE_congr,
    pullbackSectionsLE_comp b M U l V' hV' hO']

/-- Around a commutative square `t ≫ r = l ≫ b`, the comparison `t^* r^* ≅ l^* b^*` sends the
iterated pullback of a global section along `r` and `t` to its iterated pullback along `b` and
`l`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections
    {X Y Z W : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} (sq : CommSq t l r b)
    (M : Z.Modules) (s : Γ(M, ⊤)) :
    ((pullbackCompIsoOfCommSq sq).hom.app M).app ⊤
        (t.pullbackSections _ ⊤ (r.pullbackSections M ⊤ s)) =
      l.pullbackSections _ ⊤ (b.pullbackSections M ⊤ s) := by
  rw [← pullbackSectionsLE_top r, ← pullbackSectionsLE_top t, ← pullbackSectionsLE_top b,
    ← pullbackSectionsLE_top l]
  exact pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq M ⊤ ⊤ r.preimage_top.ge ⊤
    b.preimage_top.ge ⊤ t.preimage_top.ge l.preimage_top.ge s

/-- In a commutative square, the composite of the inverse identification of the pullback
with the square comparison carries a pulled-back section to its iterated pullback. -/
theorem _root_.CategoryTheory.CommSq.pullbackCompIsoOfCommSq_mapIso_symm_hom_app_pullbackSectionsLE
    {X₀ X₁ Y₀ Y₁ : Scheme.{u}} {l : X₀ ⟶ Y₀} {i : Y₀ ⟶ Y₁}
    {j : X₀ ⟶ X₁} {a : X₁ ⟶ Y₁} (sq : CommSq l j i a)
    (Q : Y₁.Modules) {N : Y₀.Modules} (d : (pullback i).obj Q ≅ N)
    {U : Y₁.Opens} {V : X₁.Opens} {W : Y₀.Opens} {O : X₀.Opens}
    (hi : W ≤ i ⁻¹ᵁ U) (ha : V ≤ a ⁻¹ᵁ U) (hl : O ≤ l ⁻¹ᵁ W) (hj : O ≤ j ⁻¹ᵁ V)
    (x : Γ(Q, U)) (s : Γ(N, W))
    (hd : d.hom.app W (i.pullbackSectionsLE Q U W hi x) = s) :
    ((pullback l).mapIso d.symm ≪≫ (pullbackCompIsoOfCommSq sq).app Q).hom.app O
        (l.pullbackSectionsLE N W O hl s) =
      j.pullbackSectionsLE _ V O hj (a.pullbackSectionsLE Q U V ha x) := by
  have hs : d.inv.app W s = i.pullbackSectionsLE Q U W hi x := by
    rw [← hd, Iso.modules_hom_inv_id_app_apply]
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, pullbackSectionsLE_naturality, hs]
  exact pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq Q U W hi V ha O hl hj x

/-- The restriction-pullback comparison sends a pulled-back section on the source open to the
restriction of its ambient pullback. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.restrictPullbackIso_inv_app_pullbackSectionsLE
    {X X' : Scheme.{u}} (g' : X' ⟶ X) (M : X.Modules) (V : X.Opens)
    {W : X'.Opens} (e : W ≤ g' ⁻¹ᵁ V) {A : V.toScheme.Opens} {B : W.toScheme.Opens}
    (h : B ≤ (g'.resLE V W e) ⁻¹ᵁ A) (s : Γ(M.restrict V.ι, A)) :
    let N := (pullback g').obj M
    let j := W.ι
    ((restrictPullbackIso g' V W e).inv.app M).app B
        ((g'.resLE V W e).pullbackSectionsLE (M.restrict V.ι) A B h s) =
      (N.restrictAppIso j B).inv
        (g'.pullbackSectionsLE M (V.ι ''ᵁ A) (j ''ᵁ B)
          ((g'.le_resLE_preimage_iff e A B).mp h) ((M.restrictAppIso V.ι A).hom s)) := by
  dsimp only
  let j := W.ι
  let k := g'.resLE V W e
  let u := (M.restrictAppIso V.ι A).hom s
  let β := (restrictPullbackIso g' V W e).app M
  -- Use the forward comparison, which is injective on sections.
  apply (ConcreteCategory.bijective_of_isIso (β.hom.app B)).injective
  refine (β.modules_inv_hom_id_app_apply B _).trans ?_
  have hj : B ≤ j ⁻¹ᵁ (j ''ᵁ B) := (j.preimage_image_eq B).ge
  have hg' : j ''ᵁ B ≤ g' ⁻¹ᵁ (V.ι ''ᵁ A) := (g'.le_resLE_preimage_iff e A B).mp h
  have hA : A ≤ V.ι ⁻¹ᵁ (V.ι ''ᵁ A) := (V.ι.preimage_image_eq A).ge
  have hu : (M.restrictAppIso V.ι A).inv u = s := Iso.hom_inv_id_apply _ s
  -- The restricted square identifies the two composite pullbacks of the ambient section.
  have hcomp :
      ((pullbackComp k V.ι).inv.app M).app B
        (((pullbackCongr (g'.resLE_comp_ι e).symm).hom.app M).app B
          (((pullbackComp j g').hom.app M).app B
            (j.pullbackSectionsLE ((pullback g').obj M) (j ''ᵁ B) B hj
              (g'.pullbackSectionsLE M (V.ι ''ᵁ A) (j ''ᵁ B) hg' u)))) =
        k.pullbackSectionsLE ((pullback V.ι).obj M) A B h
          (V.ι.pullbackSectionsLE M (V.ι ''ᵁ A) A hA u) := by
    let sq : CommSq j k g' V.ι := ⟨(g'.resLE_comp_ι e).symm⟩
    simpa only [pullbackCompIsoOfCommSq_hom_app, Modules.Hom.comp_app,
      ConcreteCategory.comp_apply] using
      pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq M (V.ι ''ᵁ A)
        (j ''ᵁ B) hg' A hA B hj h u
  symm
  simp only [β, Iso.app_hom, restrictPullbackIso_hom_app, Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  rw [restrictFunctorIsoPullback_hom_app_restrictAppIso_inv]
  -- Move the restriction isomorphism through section pullback and cancel its inverse.
  have hcancel := ((restrictFunctorIsoPullback V.ι).app M).modules_hom_inv_id_app_apply A
    ((M.restrictAppIso V.ι A).inv u)
  simp only [Iso.app_hom, Iso.app_inv] at hcancel
  rw [hcomp, Scheme.Hom.pullbackSectionsLE_naturality,
    ← restrictFunctorIsoPullback_hom_app_restrictAppIso_inv, hcancel, hu]

/-- Pull sections back and apply a module morphism, restricting scalars to the source. -/
noncomputable def appPullbackSectionsLEₗ {N : Y.Modules} (α : (pullback g).obj M ⟶ N)
    {U : X.Opens} {V : Y.Opens} (hVU : V ≤ g ⁻¹ᵁ U) [Algebra Γ(X, U) Γ(Y, V)]
    (hA : ∀ r, algebraMap Γ(X, U) Γ(Y, V) r = g.appLE U V hVU r)
    [Module Γ(X, U) Γ(N, V)] [IsScalarTower Γ(X, U) Γ(Y, V) Γ(N, V)] :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, V) :=
  ((α.appₗ V).comp (g.pullbackSectionsLE M U V hVU)).toLinearMapOfCompHom fun r m ↦ by
    rw [← algebraMap_smul Γ(Y, V) r m, hA r]

/-- Evaluation of the restricted linear pullback of sections. -/
@[simp] theorem appPullbackSectionsLEₗ_apply {N : Y.Modules}
    (α : (pullback g).obj M ⟶ N) {U : X.Opens} {V : Y.Opens} (hVU : V ≤ g ⁻¹ᵁ U)
    [Algebra Γ(X, U) Γ(Y, V)] (hA : ∀ r, algebraMap Γ(X, U) Γ(Y, V) r = g.appLE U V hVU r)
    [Module Γ(X, U) Γ(N, V)] [IsScalarTower Γ(X, U) Γ(Y, V) Γ(N, V)] (s : Γ(M, U)) :
    g.appPullbackSectionsLEₗ M α hVU hA s = α.app V (g.pullbackSectionsLE M U V hVU s) :=
  by
    rw [appPullbackSectionsLEₗ, LinearMap.coe_toLinearMapOfCompHom, LinearMap.comp_apply,
      Scheme.Modules.Hom.appₗ_apply]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- The pullback–pushforward adjunction transpose of `φ : M ⟶ f_* N` sends the pullback of a
section `s ∈ Γ(M, V)`, restricted to an open `W ⊆ f⁻¹ V`, to the restriction of `φ(s)` to `W`. -/
lemma pullbackPushforwardAdjunction_homEquiv_symm_app_pullbackSectionsLE
    {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (φ : M ⟶ (pushforward f).obj N) (V : Y.Opens) (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ V)
    (s : Γ(M, V)) :
    (((pullbackPushforwardAdjunction f).homEquiv M N).symm φ).app W
        (f.pullbackSectionsLE M V W hW s) = N.presheaf.map (homOfLE hW).op (φ.app V s) := by
  have h := pullbackPushforwardAdjunction_homEquiv_app_apply f
    (((pullbackPushforwardAdjunction f).homEquiv M N).symm φ) V s
  rw [Equiv.apply_symm_apply] at h
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Modules.Hom.naturality_apply, ← h]

/-- The counit `f^* f_* N ⟶ N` of the pullback–pushforward adjunction sends the pullback of a
section `s` of `f_* N` over `V`, restricted to an open `W ⊆ f⁻¹ V`, to the restriction of `s`
to `W`. -/
lemma pullbackPushforwardAdjunction_counit_app_app_pullbackSectionsLE
    {X Y : Scheme.{u}} (f : X ⟶ Y) (N : X.Modules) (V : Y.Opens) (W : X.Opens)
    (hW : W ≤ f ⁻¹ᵁ V) (s : Γ(N, f ⁻¹ᵁ V)) :
    ((pullbackPushforwardAdjunction f).counit.app N).app W
        (f.pullbackSectionsLE ((pushforward f).obj N) V W hW s) =
      N.presheaf.map (homOfLE hW).op s := by
  rw [← Adjunction.homEquiv_symm_id]
  exact pullbackPushforwardAdjunction_homEquiv_symm_app_pullbackSectionsLE f (𝟙 _) V W hW s

/-- For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z`, the composite of `(f ≫ g)^* M ≅ f^* g^* M` with
`f^* α` and `β` sends the pullback along `f ≫ g` of a section `s` of `M` to `β` of the pullback
along `f` of `α` of the pullback of `s` along `g`, on opens `W ≤ f⁻¹ V` and `V ≤ g⁻¹ U`. -/
lemma pullbackComp_inv_app_comp_map_comp_app_pullbackSectionsLE {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules} {N : Y.Modules} {P : X.Modules}
    (α : (pullback g).obj M ⟶ N) (β : (pullback f).obj N ⟶ P) (U : Z.Opens) (V : Y.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ V) (s : Γ(M, U)) :
    ((pullbackComp f g).inv.app M ≫ (pullback f).map α ≫ β).app W
        ((f ≫ g).pullbackSectionsLE M U W (hW.trans (f.preimage_mono hV)) s) =
      β.app W (f.pullbackSectionsLE N V W hW (α.app V (g.pullbackSectionsLE M U V hV s))) := by
  rw [← Category.assoc, Hom.comp_app, ConcreteCategory.comp_apply]
  exact congrArg _
    (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE g M U f V hV α hW s)

/-- For a section `f` of `g`, i.e. `f ≫ g = 𝟙 X`, the identification `f^* g^* M ≅ M` sends the
pullback along `f` of the pullback along `g` of a section `s` of `M` over `U` back to `s`. -/
lemma pullbackCompIsoId_hom_app_pullbackSectionsLE {X Y : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : f ≫ g = 𝟙 X) (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ((pullbackCompIsoId h).hom.app M).app U
        (f.pullbackSectionsLE _ (g ⁻¹ᵁ U) U (by rw [← Scheme.Hom.comp_preimage, h]; exact le_rfl)
          (g.pullbackSections M U s)) = s := by
  rw [pullbackCompIsoId_hom_app, Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ← Scheme.Hom.pullbackSectionsLE_self g M U,
    Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ h]
  exact (congrArg _ (Scheme.Hom.pullbackSectionsLE_self (𝟙 X) M U s)).trans
    (Scheme.Hom.pullbackSections_id M U s)

/-! ### Pullback of sections as modules over base rings -/

section BaseRing

variable {A B : Type u} [CommRing A] [CommRing B] {X Y Z : Scheme.{u}} [Y.Over (Spec (.of A))]
  [Z.Over (Spec (.of B))]

variable {f : A →+* B} {h : Z ⟶ Y}
  (hh : h ≫ (Y ↘ Spec (.of A)) = (Z ↘ Spec (.of B)) ≫ Spec.map (CommRingCat.ofHom f))
  (g : Y ⟶ X) (M : X.Modules)

/-- Pulling back sections of `g^* M` along `h : Z ⟶ Y`, as sections of `(h ≫ g)^* M`. For `h` lying
over the morphism `Spec B ⟶ Spec A` of `f : A → B`, this map is semilinear with respect to `f`. -/
def pullbackCompSections {V : Y.Opens} {W : Z.Opens} (hW : W ≤ h ⁻¹ᵁ V) :
    ((sectionsBasePresheafFunctor A).obj ((pullback g).obj M)).obj (op V) →ₛₗ[f]
      ((sectionsBasePresheafFunctor B).obj ((pullback (h ≫ g)).obj M)).obj (op W) where
  toFun s := ((pullbackComp h g).hom.app M).app W
    (h.pullbackSectionsLE ((pullback g).obj M) V W hW s)
  map_add' s t := (congrArg _ (map_add (h.pullbackSectionsLE _ V W hW) s t)).trans (map_add _ _ _)
  map_smul' a s := by
    refine (congrArg _ ((h.pullbackSectionsLE _ V W hW).map_smulₛₗ _ s)).trans ?_
    refine (Hom.app_smul _ _ _).trans ?_
    exact congrArg (HSMul.hSMul (β := Γ((pullback (h ≫ g)).obj M, W)) · _)
      (Scheme.baseRingToStructurePresheaf_app_comp_appLE_apply hh hW a)

/-- `pullbackCompSections` is pullback of sections along `h`, followed by the identification of
`h^* g^* M` with `(h ≫ g)^* M`. -/
lemma pullbackCompSections_apply {V : Y.Opens} {W : Z.Opens} (hW : W ≤ h ⁻¹ᵁ V)
    (s : ((sectionsBasePresheafFunctor A).obj ((pullback g).obj M)).obj (op V)) :
    pullbackCompSections hh g M hW s = ((pullbackComp h g).hom.app M).app W
      (h.pullbackSectionsLE ((pullback g).obj M) V W hW s) :=
  (rfl)

/-- `pullbackCompSections` commutes with restriction. -/
lemma pullbackCompSections_map {V V' : Y.Opens} {W W' : Z.Opens} (hW : W ≤ h ⁻¹ᵁ V)
    (hW' : W' ≤ h ⁻¹ᵁ V') (i : V' ⟶ V) (j : W' ⟶ W)
    (s : ((sectionsBasePresheafFunctor A).obj ((pullback g).obj M)).obj (op V)) :
    pullbackCompSections hh g M hW'
        (((sectionsBasePresheafFunctor A).obj ((pullback g).obj M)).map i.op s) =
      ((sectionsBasePresheafFunctor B).obj ((pullback (h ≫ g)).obj M)).map j.op
        (pullbackCompSections hh g M hW s) := by
  refine (congrArg (((pullbackComp h g).hom.app M).app W') ((h.pullbackSectionsLE_map _ _ _
    (j.le.trans hW) i hW' s).trans (h.presheaf_map_pullbackSectionsLE _ _ _ hW j s).symm)).trans ?_
  exact PresheafOfModules.naturality_apply ((pullbackComp h g).hom.app M).val j.op _

/-- `pullbackCompSections` carries the pullback of a section of `M` along `g` to its pullback along
`h ≫ g`, on every open `V` contained in the inverse image. -/
@[simp]
lemma pullbackCompSections_pullbackSections {W : X.Opens} {V : Z.Opens} (hV : V ≤ h ⁻¹ᵁ g ⁻¹ᵁ W)
    (s : Γ(M, W)) :
    pullbackCompSections hh g M hV (g.pullbackSections M W s) =
      (h ≫ g).pullbackSectionsLE M W V hV s := by
  refine (congrArg (pullbackCompSections hh g M hV)
    (g.pullbackSectionsLE_self M W s).symm).trans ?_
  exact Scheme.Hom.pullbackSectionsLE_comp_hom g M W h _ le_rfl hV s

end BaseRing

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

/-- The counit `f^* f_* N ⟶ N` of the pullback–pushforward adjunction sends the pullback of a
section `s` of `f_* N` over `V` to `s`, a section of `N` over `f⁻¹ V`. -/
lemma pullbackPushforwardAdjunction_counit_app_app_pullbackSections
    {X Y : Scheme.{u}} (f : X ⟶ Y) (N : X.Modules) (V : Y.Opens) (s : Γ((pushforward f).obj N, V)) :
    ((pullbackPushforwardAdjunction f).counit.app N).app (f ⁻¹ᵁ V)
      (f.pullbackSections ((pushforward f).obj N) V s) = s := by
  rw [← f.pullbackSectionsLE_self]
  exact (pullbackPushforwardAdjunction_counit_app_app_pullbackSectionsLE f N V _ le_rfl s).trans
    congr($(N.presheaf.map_id _) s)

/-- The adjunct `g^* 𝒪_X ⟶ N` of the morphism `𝒪_X ⟶ g_* N` of a global section `s` of `g_* N` is
the morphism `𝒪_Y ⟶ N` of `s` as a global section of `N`, under the identification
`g^* 𝒪_X ≅ 𝒪_Y`. -/
theorem pullbackPushforwardAdjunction_homEquiv_symm_unitHomEquivTop_symm {X Y : Scheme.{u}}
    (g : Y ⟶ X) (N : Y.Modules) (s : Γ(N, ⊤)) :
    ((pullbackPushforwardAdjunction g).homEquiv _ _).symm
        (((pushforward g).obj N).unitHomEquivTop.symm s) =
      (pullbackObjUnitIso g).hom ≫ N.unitHomEquivTop.symm s := by
  let adj := pullbackPushforwardAdjunction g
  let M := (pushforward g).obj N
  let t := N.unitHomEquivTop.symm s
  -- The global section `s`, and the family of sections of `t`, as sections of `g_* N`.
  let s' : Γ(M, ⊤) := s
  let σ : M.sections :=
    SheafOfModules.pushforwardSections g.toRingCatSheafHom (N.unitHomEquiv t)
  have hN : N.sectionsEquivTop (N.unitHomEquiv t) = s := calc
    _ = N.unitHomEquivTop t := (N.unitHomEquivTop_eq_sectionsEquivTop t).symm
    _ = s := N.unitHomEquivTop.apply_symm_apply s
  -- Pushforward evaluates a section at the preimage, and the preimage of `⊤` is `⊤`.
  have htop : σ.val (op ⊤) = (N.unitHomEquiv t).val (op ⊤) :=
    SheafOfModules.pushforwardSections_coe g.toRingCatSheafHom (N.unitHomEquiv t) (op ⊤)
  have hσ : M.sectionsEquivTop σ = N.sectionsEquivTop (N.unitHomEquiv t) :=
    (M.sectionsEquivTop_apply σ).trans (htop.trans (N.sectionsEquivTop_apply _).symm)
  -- The composite `𝒪_X ⟶ g_* 𝒪_Y ⟶ g_* N` of the unit map and `g_* t` is the morphism of `s`.
  have ht : M.unitHomEquivTop (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
      (pushforward g).map t) = s' := calc
    _ = M.sectionsEquivTop (M.unitHomEquiv
          (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫ (pushforward g).map t)) :=
      M.unitHomEquivTop_eq_sectionsEquivTop _
    _ = M.sectionsEquivTop σ :=
      congrArg M.sectionsEquivTop
        (SheafOfModules.pushforwardSections_unitHomEquiv g.toRingCatSheafHom t).symm
    _ = s' := hσ.trans hN
  calc (adj.homEquiv _ _).symm (M.unitHomEquivTop.symm s')
    _ = (adj.homEquiv _ _).symm (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
          (pushforward g).map t) :=
      congrArg (adj.homEquiv _ _).symm (M.unitHomEquivTop.symm_apply_eq.mpr ht.symm)
    _ = (adj.homEquiv _ _).symm
          (adj.homEquiv _ _ (pullbackObjUnitIso g).hom ≫ (pushforward g).map t) :=
      congrArg (fun k ↦ (adj.homEquiv _ _).symm (k ≫ (pushforward g).map t))
        (pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom g).symm
    _ = (adj.homEquiv _ _).symm (adj.homEquiv _ _ ((pullbackObjUnitIso g).hom ≫ t)) :=
      congrArg (adj.homEquiv _ _).symm (adj.homEquiv_naturality_right _ t).symm
    _ = (pullbackObjUnitIso g).hom ≫ t := (adj.homEquiv _ _).symm_apply_apply _

end AlgebraicGeometry.Scheme.Hom
