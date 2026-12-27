/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.NormalCone.Sections

/-!
# The conormal map of an immersion and its functoriality

Let `i : X ⟶ Y` be an immersion of schemes over `Spec R`, with ideal `I`. The conormal map
`I/I² ⟶ i^* Ω_{Y/R}` sends the class of a function `f` to the pullback of its differential. Let
`i' : X ⟶ Y'` be a second immersion, with ideal `I'`, and let `p : Y' ⟶ Y` be a morphism over
`Spec R` with `i' ≫ p = i`. Pullback of functions along `p` gives the morphism `I/I² ⟶ I'/I'²` of
`AlgebraicGeometry.Scheme.Hom.conormalHom`, and the cotangent map of `p` gives a morphism
`i^* Ω_{Y/R} ⟶ i'^* Ω_{Y'/R}`. Both are functorial in `p` and compatible with the conormal maps.

For the closed subscheme of an ideal sheaf the conormal map is also available as
`AlgebraicGeometry.Scheme.IdealSheafData.conormalMap`; the version of this file applies to an
arbitrary immersion and is written on the classes `AlgebraicGeometry.Scheme.Hom.conormalMk`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.conormalDifferential`: the conormal map `I/I² ⟶ i^* Ω_{Y/R}`.
* `AlgebraicGeometry.Scheme.Hom.pullbackCotangentMap`: the morphism `i^* Ω_{Y/R} ⟶ i'^* Ω_{Y'/R}`.
* `AlgebraicGeometry.Scheme.Hom.conormalHom_comp_conormalDifferential`: their compatibility.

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
  have h0 : i.appLE W V hV f = 0 :=
    (congrArg (X.presheaf.map _) hf).trans (map_zero (X.presheaf.map _).hom)
  have hd : d (a * f) = a • d f + f • d a := (Y.universalDerivation R).d_mul (X := op W) a f
  refine (congrArg φ hd).trans ?_
  rw [map_add, φ.map_smulₛₗ, φ.map_smulₛₗ]
  refine (congrArg (_ + ·) ((congrArg (· • φ (d a)) h0).trans (zero_smul _ _))).trans ?_
  exact add_zero _

private def conormalDifferentialFamily (W : Y.Opens) :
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
def conormalDifferential :
    i.conormalModule ⟶ (Scheme.Modules.pullback i).obj (Y.relativeDifferentials R) :=
  i.conormalDesc (i.conormalDifferentialFamily R) fun W W' k f ↦ by
    refine Eq.trans ?_ (i.presheaf_map_pullbackSectionsLE _ _ _ _ _ _).symm
    refine Eq.trans ?_ (i.pullbackSectionsLE_map _ W _ (i.preimage_mono k.le) k le_rfl _)
    exact congrArg _ ((Y.universalDerivation R).d_map k.op f.val)

/-- The conormal map sends the class of `f` to the pullback of `df`. -/
@[simp]
theorem conormalDifferential_app_conormalMk (W : Y.Opens) (V : X.Opens) (hV : V ≤ i ⁻¹ᵁ W)
    (f : RingHom.ker (i.app W).hom) :
    (i.conormalDifferential R).app V (i.conormalMk W V hV f) =
      i.pullbackSectionsLE (Y.relativeDifferentials R) W V hV
        ((Y.universalDerivation R).d (X := op W) f.val) :=
  (i.conormalDesc_app_conormalMk _ _ W V hV f).trans
    (i.presheaf_map_pullbackSectionsLE _ _ _ le_rfl _ _)

section Tower

variable {i}

omit [IsImmersion i] in
/-- For morphisms `i : X ⟶ Y`, `i' : X ⟶ Y'` and `p : Y' ⟶ Y` over `Spec R` with `i' ≫ p = i`, the
morphism `i^* Ω_{Y/R} ⟶ i'^* Ω_{Y'/R}`, the pullback along `i'` of the cotangent map of `p`. -/
def pullbackCotangentMap {Y' : Scheme.{u}} [Y'.Over (Spec (.of R))] {i' : X ⟶ Y'} (p : Y' ⟶ Y)
    [p.IsOver (Spec (.of R))] (h : i' ≫ p = i) :
    (Scheme.Modules.pullback i).obj (Y.relativeDifferentials R) ⟶
      (Scheme.Modules.pullback i').obj (Y'.relativeDifferentials R) :=
  (Scheme.Modules.pullbackCongr h).inv.app _ ≫ (Scheme.Modules.pullbackComp i' p).inv.app _ ≫
    (Scheme.Modules.pullback i').map (cotangentMap R p)

variable {Y' : Scheme.{u}} [Y'.Over (Spec (.of R))] {i' : X ⟶ Y'} {p : Y' ⟶ Y}
  [p.IsOver (Spec (.of R))] (h : i' ≫ p = i)

omit [IsImmersion i] in
/-- `pullbackCotangentMap` is the pullback along `i'` of the cotangent map of `p`, after the
identification of `i^*` with `i'^* p^*`. -/
theorem pullbackCotangentMap_def :
    pullbackCotangentMap R p h =
      (Scheme.Modules.pullbackCongr h).inv.app _ ≫ (Scheme.Modules.pullbackComp i' p).inv.app _ ≫
        (Scheme.Modules.pullback i').map (cotangentMap R p) :=
  (rfl)

omit [IsImmersion i] in
/-- The pulled-back cotangent map of `p` sends the pullback of `da` to the pullback of `d(p^♯ a)`.
-/
@[simp]
theorem pullbackCotangentMap_app_pullbackSectionsLE_d (W : Y.Opens) (V : X.Opens)
    (hV : V ≤ i ⁻¹ᵁ W) (a : Γ(Y, W)) :
    (pullbackCotangentMap R p h).app V (i.pullbackSectionsLE (Y.relativeDifferentials R) W V hV
        ((Y.universalDerivation R).d (X := op W) a)) =
      i'.pullbackSectionsLE (Y'.relativeDifferentials R) (p ⁻¹ᵁ W) V
        (le_preimage_preimage_of_comp_eq h hV)
        ((Y'.universalDerivation R).d (X := op (p ⁻¹ᵁ W)) (p.app W a)) := by
  subst h
  rw [pullbackCotangentMap]
  have h0 : (Scheme.Modules.pullbackCongr (rfl : i' ≫ p = i' ≫ p)).inv.app
      (Y.relativeDifferentials R) = 𝟙 _ := by simp [Scheme.Modules.pullbackCongr]
  rw [h0, Category.id_comp]
  refine (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE p _ W i' (p ⁻¹ᵁ W) le_rfl
    (cotangentMap R p) hV _).trans (congrArg _ ?_)
  refine (cotangentMap_app_pullbackSectionsLE_d R p W _ le_rfl a).trans ?_
  rw [Scheme.Hom.app_eq_appLE]

/-- The conormal maps of `i` and `i'` are compatible with the morphisms induced by `p`. -/
@[reassoc]
theorem conormalHom_comp_conormalDifferential [IsImmersion i'] :
    conormalHom h ≫ i'.conormalDifferential R =
      i.conormalDifferential R ≫ pullbackCotangentMap R p h := by
  refine conormalModule_hom_ext i fun W _ _ f ↦ ?_
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, conormalHom_app_conormalMk, conormalDifferential_app_conormalMk,
    conormalDifferential_app_conormalMk]
  exact (pullbackCotangentMap_app_pullbackSectionsLE_d R h W _ le_rfl f.val).symm

omit [IsImmersion i] [Y'.Over (Spec (.of R))] [p.IsOver (Spec (.of R))] in
private theorem pullback_hom_ext_LE {M : X.Modules}
    {φ ψ : (Scheme.Modules.pullback i).obj (Y.relativeDifferentials R) ⟶ M}
    (h : ∀ (W : Y.Opens) (a : Γ(Y, W)),
      φ.app _ (i.pullbackSectionsLE (Y.relativeDifferentials R) W (i ⁻¹ᵁ W) le_rfl
        ((Y.universalDerivation R).d (X := op W) a)) =
      ψ.app _ (i.pullbackSectionsLE (Y.relativeDifferentials R) W (i ⁻¹ᵁ W) le_rfl
        ((Y.universalDerivation R).d (X := op W) a))) : φ = ψ :=
  pullback_relativeDifferentials_hom_ext fun W a ↦ by
    have e := i.pullbackSectionsLE_self (Y.relativeDifferentials R) W
      ((Y.universalDerivation R).d (X := op W) a)
    exact (congrArg (φ.app _) e).symm.trans ((h W a).trans (congrArg (ψ.app _) e))

omit [IsImmersion i] in
/-- `pullbackCotangentMap` along the identity is the identity. -/
@[simp]
theorem pullbackCotangentMap_id (h : i ≫ 𝟙 Y = i) : pullbackCotangentMap R (𝟙 Y) h = 𝟙 _ := by
  refine pullback_hom_ext_LE R fun W a ↦ ?_
  refine (pullbackCotangentMap_app_pullbackSectionsLE_d R h W _ le_rfl a).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (Scheme.Modules.Hom.id_app _) _).symm
  exact congrArg (fun x ↦ i.pullbackSectionsLE _ W _ le_rfl
    ((Y.universalDerivation R).d (X := op W) x))
      (ConcreteCategory.congr_hom (Scheme.Hom.id_app W) a)

omit [IsImmersion i] in
/-- `pullbackCotangentMap` is compatible with composition. -/
@[reassoc]
theorem pullbackCotangentMap_comp {Y'' : Scheme.{u}} [Y''.Over (Spec (.of R))] {i'' : X ⟶ Y''}
    {q : Y'' ⟶ Y'} [q.IsOver (Spec (.of R))] (h' : i'' ≫ q = i') (h'' : i'' ≫ q ≫ p = i) :
    pullbackCotangentMap R p h ≫ pullbackCotangentMap R q h' =
      pullbackCotangentMap R (q ≫ p) h'' := by
  refine pullback_hom_ext_LE R fun W a ↦ ?_
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg _ (pullbackCotangentMap_app_pullbackSectionsLE_d R h W _ le_rfl a)).trans ?_
  refine (pullbackCotangentMap_app_pullbackSectionsLE_d R h' _ _ _ _).trans ?_
  refine Eq.trans ?_ (pullbackCotangentMap_app_pullbackSectionsLE_d R h'' W _ le_rfl a).symm
  exact congrArg (fun x ↦ i''.pullbackSectionsLE _ (q ⁻¹ᵁ (p ⁻¹ᵁ W)) _ _
    ((Y''.universalDerivation R).d (X := op (q ⁻¹ᵁ (p ⁻¹ᵁ W))) x))
      (ConcreteCategory.congr_hom (Scheme.Hom.comp_app q p W) a).symm

end Tower

end

end AlgebraicGeometry.Scheme.Hom
