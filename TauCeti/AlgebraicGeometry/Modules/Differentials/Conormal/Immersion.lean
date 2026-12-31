/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.NormalCone.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# The conormal map of an immersion and its functoriality

Let `i : X ⟶ Y` be an immersion of schemes over `Spec R`, with ideal `I`. The conormal map
`I/I² ⟶ i^* Ω_{Y/R}` sends the class of a function `f` to the pullback of its differential. Let
`i' : X ⟶ Y'` be a second immersion, with ideal `I'`, and let `p : Y' ⟶ Y` be a morphism over
`Spec R` with `i' ≫ p = i`. Pullback of functions along `p` gives the morphism `I/I² ⟶ I'/I'²` of
`AlgebraicGeometry.Scheme.Hom.conormalHom`, and the cotangent map of `p` gives the morphism
`i^* Ω_{Y/R} ⟶ i'^* Ω_{Y'/R}` of `AlgebraicGeometry.Scheme.Hom.pullbackCotangentMap`. Both are
compatible with the conormal maps.

For the closed subscheme of an ideal sheaf `I`, the conormal map is
`AlgebraicGeometry.Scheme.IdealSheafData.conormalMap`, after the identification of the conormal
sheaf with the pullback of `I`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.conormalModuleMap`: the conormal map `I/I² ⟶ i^* Ω_{Y/R}`, defined
  on the conormal sheaf of `i`; `AlgebraicGeometry.Scheme.Hom.conormalMap` is defined on the
  pullback of an ideal sheaf.
* `AlgebraicGeometry.Scheme.IdealSheafData.conormalModuleMap_subschemeι`: the comparison with the
  conormal map of a closed subscheme.
* `AlgebraicGeometry.Scheme.Hom.conormalHom_comp_conormalModuleMap`: the conormal maps of `i` and
  `i'` are compatible with the morphisms induced by `p`.

## References

* [The Stacks Project, Tag 01UZ](https://stacks.math.columbia.edu/tag/01UZ)
-/

public section

open CategoryTheory Opposite TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} (i : X ⟶ Y) [Y.Over (Spec (.of R))]

private theorem pullbackSectionsLE_d_mul {W : Y.Opens} {V : X.Opens} (hV : V ≤ i ⁻¹ᵁ W)
    (a : Γ(Y, W)) {f : Γ(Y, W)} (hf : f ∈ RingHom.ker (i.app W).hom) :
    i.pullbackSectionsLE (Y.relativeDifferentials R) W V hV
        ((Y.universalDerivation R).d (X := op W) (a * f)) =
      i.appLE W V hV a • i.pullbackSectionsLE (Y.relativeDifferentials R) W V hV
        ((Y.universalDerivation R).d (X := op W) f) := by
  let φ := i.pullbackSectionsLE (Y.relativeDifferentials R) W V hV
  let d : Γ(Y, W) →+ Γ(Y.relativeDifferentials R, W) := (Y.universalDerivation R).d (X := op W)
  have h0 : i.appLE W V hV f = 0 := RingHom.mem_ker.mp (i.ker_app_le_ker_appLE hV hf)
  have hd : d (a * f) = a • d f + f • d a := (Y.universalDerivation R).d_mul (X := op W) a f
  refine (congrArg φ hd).trans ?_
  rw [map_add, φ.map_smulₛₗ, φ.map_smulₛₗ]
  refine (congrArg (_ + ·) ((congrArg (· • φ (d a)) h0).trans (zero_smul _ _))).trans ?_
  exact add_zero _

private def conormalMapFamily (W : Y.Opens) :
    RingHom.ker (i.app W).hom →ₛₗ[(i.app W).hom]
      Γ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials R), i ⁻¹ᵁ W) where
  toFun f := i.pullbackSectionsLE (Y.relativeDifferentials R) W (i ⁻¹ᵁ W) le_rfl
    ((Y.universalDerivation R).d (X := op W) f.val)
  map_add' f g := by
    exact (congrArg _ ((Y.universalDerivation R).d.map_add f.val g.val)).trans (map_add _ _ _)
  map_smul' a f := by
    exact (pullbackSectionsLE_d_mul R i le_rfl a f.property).trans
      (congrArg (· • _) (ConcreteCategory.congr_hom i.app_eq_appLE a).symm)

variable [IsImmersion i]

/-- The conormal map `I/I² ⟶ i^* Ω_{Y/R}` of an immersion `i : X ⟶ Y` over `Spec R`, which sends
the class of a function `f` to the pullback of its differential `df`. -/
def conormalModuleMap :
    i.conormalModule ⟶ (Scheme.Modules.pullback i).obj (Y.relativeDifferentials R) :=
  i.conormalDesc (i.conormalMapFamily R) fun W W' k f ↦ by
    refine Eq.trans ?_ (i.presheaf_map_pullbackSectionsLE _ _ _ _ _ _).symm
    refine Eq.trans ?_ (i.pullbackSectionsLE_map _ W _ (i.preimage_mono k.le) k le_rfl _)
    exact congrArg _ ((Y.universalDerivation R).d_map k.op f.val)

/-- The conormal map sends the class of `f` to the pullback of `df`. -/
@[simp]
theorem conormalModuleMap_app_conormalMk (W : Y.Opens) (V : X.Opens) (hV : V ≤ i ⁻¹ᵁ W)
    (f : RingHom.ker (i.app W).hom) :
    (i.conormalModuleMap R).app V (i.conormalMk W V hV f) =
      i.pullbackSectionsLE (Y.relativeDifferentials R) W V hV
        ((Y.universalDerivation R).d (X := op W) f.val) :=
  (i.conormalDesc_app_conormalMk _ _ W V hV f).trans
    (i.presheaf_map_pullbackSectionsLE _ _ _ le_rfl _ _)

section Tower

variable {i}

variable {Y' : Scheme.{u}} [Y'.Over (Spec (.of R))] {i' : X ⟶ Y'} {p : Y' ⟶ Y}
  [p.IsOver (Spec (.of R))] (h : i' ≫ p = i)

/-- The conormal maps of `i` and `i'` are compatible with the morphisms induced by `p`. -/
@[reassoc]
theorem conormalHom_comp_conormalModuleMap [IsImmersion i'] :
    conormalHom h ≫ i'.conormalModuleMap R =
      i.conormalModuleMap R ≫ pullbackCotangentMap R p h := by
  refine conormalModule_hom_ext i fun W _ _ f ↦ ?_
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, conormalHom_app_conormalMk, conormalModuleMap_app_conormalMk,
    conormalModuleMap_app_conormalMk]
  exact (pullbackCotangentMap_app_pullbackSectionsLE_d R h W _ le_rfl f.val).symm

end Tower

end

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData) (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- The conormal map of the immersion of the closed subscheme of `I` is the conormal map of `I`,
after the identification of the conormal sheaf with the pullback of `I`. -/
theorem conormalModuleMap_subschemeι :
    I.subschemeι.conormalModuleMap R =
      Iso.hom (C := I.subscheme.Modules) I.subschemeι.conormalObjIsoPullbackKer ≫
        eqToHom (congrArg (fun K ↦ (Scheme.Modules.pullback I.subschemeι).obj (sheaf K))
          I.ker_subschemeι) ≫ I.conormalMap R := by
  -- The conormal map of `I`, on the sections of an ideal sheaf that is equal to `I`.
  have key : ∀ (K : X.IdealSheafData) (h : K = I) (W : X.Opens) (s : Γ(K.sheaf, W)),
      (eqToHom (congrArg (fun K ↦ (Scheme.Modules.pullback I.subschemeι).obj (sheaf K)) h) ≫
          I.conormalMap R).app _ (I.subschemeι.pullbackSections K.sheaf W s) =
        I.subschemeι.pullbackSections (X.relativeDifferentials R) W
          ((X.universalDerivation R).d (X := op W) (K.sheafι.app W s)) := by
    rintro K rfl W s
    rw [eqToHom_refl, Category.id_comp]
    exact K.conormalMap_app_pullbackSections R W s
  let e : I.subschemeι.conormalModule ≅
      (Scheme.Modules.pullback I.subschemeι).obj I.subschemeι.ker.sheaf :=
    I.subschemeι.conormalObjIsoPullbackKer
  refine (e.inv_comp_eq).mp (Scheme.Modules.pullback_hom_ext_of_isAffineOpen fun W _ s ↦ ?_)
  have hs := I.subschemeι.ker.sheafι_app_mem W s
  obtain ⟨f, hf⟩ : ∃ f : RingHom.ker (I.subschemeι.app W).hom,
      f.val = I.subschemeι.ker.sheafι.app W s :=
    ⟨⟨_, (Scheme.Hom.mem_ker_sections_iff I.subschemeι).mp hs⟩, rfl⟩
  have hs' : I.subschemeι.ker.sectionMk f.val (hf ▸ hs) = s :=
    I.subschemeι.ker.sheafι_app_injective W ((sheafι_app_sectionMk _ _ _).trans hf)
  have h := I.subschemeι.conormalObjIsoPullbackKer_inv_app_pullbackSectionsLE W _ le_rfl f (hf ▸ hs)
  rw [hs', Scheme.Hom.pullbackSectionsLE_self] at h
  refine Eq.trans ?_ (key _ I.ker_subschemeι W s).symm
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg _ h).trans ?_
  rw [Scheme.Hom.conormalModuleMap_app_conormalMk]
  exact (I.subschemeι.pullbackSectionsLE_self _ W _).trans
    (congrArg (fun x ↦ I.subschemeι.pullbackSections (X.relativeDifferentials R) W
      ((X.universalDerivation R).d (X := op W) x)) hf)

end AlgebraicGeometry.Scheme.IdealSheafData
