/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.ClassGroup
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# Pullback of Cartier divisors

Let `f : Y ⟶ X` be a morphism of integral schemes and `D` a Cartier divisor on `X`. If the image of
the generic point `η` of `Y` does not lie in the support of `D`, that is, if `1` is a local equation
of `D` at `f η`, then every local equation of `D` at a point `f y` is a unit of the local ring
`𝒪_{X, f η}`, and its image in `κ(η) = K(Y)` is a local equation at `y` of a Cartier divisor `f^* D`
on `Y`. The two main cases are dominant morphisms, for which the condition always holds, and the
restriction of `D` to an integral closed subscheme not contained in its support.

The line bundle of `f^* D` is the pullback of the line bundle of `D`. Since the condition can be
arranged by adding a principal divisor to `D`
(`Scheme.CartierDivisor.IsLocalEquationAt.sub_principalCartierDivisor`), this computes the pullback
along `f` of every line bundle on `X` by local equations.

## Main declarations

* `Scheme.CartierDivisor.pullback`: the pullback `f^* D`;
* `Scheme.CartierDivisor.isLocalEquationAt_pullback`: its local equations;
* `Scheme.CartierDivisor.pullback_add`, `Scheme.CartierDivisor.pullback_id` and
  `Scheme.CartierDivisor.pullback_comp`: pullback is additive and functorial;
* `Scheme.CartierDivisor.toLineBundleClass_pullback`: `𝒪_Y(f^* D) ≅ f^* 𝒪_X(D)`;
* `Scheme.CartierDivisor.isLocalEquationAt_one_of_isDominant` and
  `Scheme.CartierDivisor.isLocalEquationAt_pullback_of_isDominant`: along a dominant morphism every
  Cartier divisor can be pulled back, and its local equations are pulled back as rational functions.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.2.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ X)

/-- The map from the units of the local ring at the image of the generic point of `Y` to the nonzero
rational functions on `Y`. -/
noncomputable def pullbackUnit : (X.presheaf.stalk (f (genericPoint Y)))ˣ →* Y.functionFieldˣ :=
  Units.map (f.stalkMap (genericPoint Y)).hom.toMonoidHom

/-- As a rational function on `Y`, `f.pullbackUnit a` is the image of `a` under the map of
stalks. -/
@[simp]
theorem coe_pullbackUnit (a : (X.presheaf.stalk (f (genericPoint Y)))ˣ) :
    (f.pullbackUnit a : Y.functionField) = f.stalkMap (genericPoint Y) a :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

noncomputable section

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-! ### The pullback -/

variable (f : Y ⟶ X)

/-- The map from the units of the local ring at `x` to the nonzero rational functions on `X`. -/
private abbrev toFF (x : X) : (X.presheaf.stalk x)ˣ →* X.functionFieldˣ :=
  Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom

variable {f}

/-- Functions with the same class over `U` have pullbacks with the same class over `f⁻¹ U`. -/
private theorem rationalUnitClass_pullbackUnit_eq {U : X.Opens} (hU : f (genericPoint Y) ∈ U)
    {a b : (X.presheaf.stalk (f (genericPoint Y)))ˣ}
    (h : haveI : Nonempty U := ⟨⟨_, hU⟩⟩
      rationalUnitClass X U (.ofMul (toFF _ a)) = rationalUnitClass X U (.ofMul (toFF _ b))) :
    haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
    rationalUnitClass Y (f ⁻¹ᵁ U) (.ofMul (f.pullbackUnit a)) =
      rationalUnitClass Y (f ⁻¹ᵁ U) (.ofMul (f.pullbackUnit b)) := by
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
  obtain ⟨r, hr⟩ := (rationalUnitClass_eq_rationalUnitClass_iff X U _ _).mp h
  refine (rationalUnitClass_eq_rationalUnitClass_iff Y _ _ _).mpr
    ⟨Units.map (f.app U).hom.toMonoidHom r, Units.ext ?_⟩
  have hab : X.presheaf.germ U _ hU (r : Γ(X, U)) *
      (b : X.presheaf.stalk (f (genericPoint Y))) = a := by
    refine FaithfulSMul.algebraMap_injective _ X.functionField ?_
    rw [map_mul, _root_.AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField]
    rw [regularUnitToFunctionField_apply] at hr
    exact congrArg Units.val hr
  have h' := congrArg (f.stalkMap (genericPoint Y)) hab
  rw [map_mul, Scheme.Hom.germ_stalkMap_apply] at h'
  rw [regularUnitToFunctionField_apply, Units.val_mul, Scheme.Hom.coe_pullbackUnit,
    Scheme.Hom.coe_pullbackUnit]
  exact h'

variable (f)

/-- The local equations of the pullback glue to a Cartier divisor. -/
private theorem exists_pullback (D : CartierDivisor X)
    (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1) :
    ∃ E : CartierDivisor Y, ∀ (U : X.Opens) (hU : f (genericPoint Y) ∈ U)
      (a : (X.presheaf.stalk (f (genericPoint Y)))ˣ),
      haveI : Nonempty U := ⟨⟨_, hU⟩⟩
      haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
      rationalUnitClass X U (.ofMul (toFF _ a)) = D |_ U →
        E |_ (f ⁻¹ᵁ U) = rationalUnitClass Y (f ⁻¹ᵁ U) (.ofMul (f.pullbackUnit a)) := by
  let ι := {p : {U : X.Opens // f (genericPoint Y) ∈ U} ×
      (X.presheaf.stalk (f (genericPoint Y)))ˣ //
    haveI : Nonempty p.1.val := ⟨⟨_, p.1.property⟩⟩
    rationalUnitClass X p.1.val (.ofMul (toFF _ p.2)) = D |_ p.1.val}
  let W : ι → Y.Opens := fun p ↦ f ⁻¹ᵁ p.val.1.val
  have hne (U : X.Opens) (hU : f (genericPoint Y) ∈ U) : Nonempty (f ⁻¹ᵁ U) :=
    ⟨⟨genericPoint Y, hU⟩⟩
  let s : ∀ p : ι, ((cartierDivisorSheaf Y).obj.obj (op (W p)) : Type u) := fun p ↦
    haveI := hne _ p.val.1.property
    rationalUnitClass Y (f ⁻¹ᵁ p.val.1.val) (.ofMul (f.pullbackUnit p.val.2))
  have hs : TopCat.Presheaf.IsCompatible (cartierDivisorSheaf Y).obj W s := by
    rintro ⟨⟨⟨U, hU⟩, a⟩, ha⟩ ⟨⟨⟨V, hV⟩, b⟩, hb⟩
    have hUV : f (genericPoint Y) ∈ U ⊓ V := ⟨hU, hV⟩
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    have : Nonempty V := ⟨⟨_, hV⟩⟩
    have : Nonempty (U ⊓ V : X.Opens) := ⟨⟨_, hUV⟩⟩
    have := hne U hU
    have := hne V hV
    have := hne _ hUV
    have hab := rationalUnitClass_pullbackUnit_eq hUV
      ((rationalUnitClass_eq_of_le inf_le_left ha).trans
        (rationalUnitClass_eq_of_le inf_le_right hb).symm)
    exact (rationalUnitClass_restrict Y (U := f ⁻¹ᵁ U) (V := f ⁻¹ᵁ (U ⊓ V))
      (f.preimage_mono inf_le_left) _).trans (hab.trans
        (rationalUnitClass_restrict Y (U := f ⁻¹ᵁ V) (V := f ⁻¹ᵁ (U ⊓ V))
          (f.preimage_mono inf_le_right) _).symm)
  have hcover : ⊤ ≤ iSup W := fun y _ ↦ by
    obtain ⟨g, hg⟩ := D.exists_isLocalEquationAt (f y)
    have hspec : f (genericPoint Y) ⤳ f y :=
      (genericPoint_specializes y).map f.continuous
    obtain ⟨a, rfl⟩ := (hg.of_specializes hspec).exists_unit_eq hD
    obtain ⟨U, hyU, hU⟩ := isLocalEquationAt_iff.mp hg
    exact Opens.mem_iSup.mpr
      ⟨⟨⟨⟨U, hspec.mem_open U.isOpen hyU⟩, a⟩, hU⟩, hyU⟩
  obtain ⟨E, hE, -⟩ := (cartierDivisorSheaf Y).existsUnique_gluing' W ⊤
    (fun _ ↦ homOfLE le_top) hcover s hs
  exact ⟨E, fun U hU a ha ↦ hE ⟨⟨⟨U, hU⟩, a⟩, ha⟩⟩

/-- **The pullback of a Cartier divisor** `D` on `X` along a morphism `f : Y ⟶ X` of integral
schemes that maps the generic point of `Y` outside the support of `D`: its local equations at `y`
are the pullbacks to `K(Y)` of the local equations of `D` at `f y`
(`isLocalEquationAt_pullback`). -/
def pullback (D : CartierDivisor X) (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1) :
    CartierDivisor Y :=
  (exists_pullback f D hD).choose

variable {f} {D E : CartierDivisor X}

/-- An equation of `D` over `U` pulls back to an equation of `f^* D` over `f⁻¹ U`. -/
theorem rationalUnitClass_pullbackUnit (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1)
    {U : X.Opens} (hU : f (genericPoint Y) ∈ U) {a : (X.presheaf.stalk (f (genericPoint Y)))ˣ}
    (ha : haveI : Nonempty U := ⟨⟨_, hU⟩⟩
      rationalUnitClass X U (.ofMul (Units.map (algebraMap _ X.functionField).toMonoidHom a)) =
        D |_ U) :
    haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
    rationalUnitClass Y (f ⁻¹ᵁ U) (.ofMul (f.pullbackUnit a)) = D.pullback f hD |_ (f ⁻¹ᵁ U) :=
  ((exists_pullback f D hD).choose_spec U hU a ha).symm

/-- **Local equations of the pullback.** If the unit `a` of `𝒪_{X, f η}` is a local equation of `D`
at `f y`, then its image in `K(Y)` is a local equation of `f^* D` at `y`. -/
theorem isLocalEquationAt_pullback (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1) {y : Y}
    {a : (X.presheaf.stalk (f (genericPoint Y)))ˣ}
    (ha : D.IsLocalEquationAt (f y)
      (Units.map (algebraMap _ X.functionField).toMonoidHom a)) :
    (D.pullback f hD).IsLocalEquationAt y (f.pullbackUnit a) := by
  obtain ⟨U, hyU, hU⟩ := isLocalEquationAt_iff.mp ha
  have hη : f (genericPoint Y) ∈ U :=
    ((genericPoint_specializes y).map f.continuous).mem_open U.isOpen hyU
  exact isLocalEquationAt_iff.mpr ⟨f ⁻¹ᵁ U, hyU, rationalUnitClass_pullbackUnit hD hη hU⟩

/-- Every point `f y` has a local equation of `D` that is a unit at the image of the generic
point. -/
theorem exists_isLocalEquationAt_unit (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1) (y : Y) :
    ∃ a : (X.presheaf.stalk (f (genericPoint Y)))ˣ, D.IsLocalEquationAt (f y)
      (Units.map (algebraMap _ X.functionField).toMonoidHom a) := by
  obtain ⟨g, hg⟩ := D.exists_isLocalEquationAt (f y)
  obtain ⟨a, rfl⟩ :=
    (hg.of_specializes ((genericPoint_specializes y).map f.continuous)).exists_unit_eq hD
  exact ⟨a, hg⟩

/-- Pullback of Cartier divisors is additive. -/
theorem pullback_add (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1)
    (hE : E.IsLocalEquationAt (f (genericPoint Y)) 1) :
    (D + E).pullback f (by simpa using hD.mul hE) = D.pullback f hD + E.pullback f hE :=
  eq_of_forall_exists_isLocalEquationAt fun y ↦ by
    obtain ⟨a, ha⟩ := exists_isLocalEquationAt_unit hD y
    obtain ⟨b, hb⟩ := exists_isLocalEquationAt_unit hE y
    refine ⟨f.pullbackUnit (a * b), isLocalEquationAt_pullback _ ?_, ?_⟩
    · rw [map_mul]
      exact ha.mul hb
    · rw [map_mul]
      exact (isLocalEquationAt_pullback hD ha).mul (isLocalEquationAt_pullback hE hb)

/-- The pullback of the principal divisor of a unit `a` at the image of the generic point is the
principal divisor of the pullback of `a`. -/
theorem pullback_principalCartierDivisor (a : (X.presheaf.stalk (f (genericPoint Y)))ˣ)
    (h : (principalCartierDivisor X (Units.map (algebraMap _ X.functionField).toMonoidHom
      a)).IsLocalEquationAt (f (genericPoint Y)) 1) :
    (principalCartierDivisor X (Units.map (algebraMap _ X.functionField).toMonoidHom a)).pullback
      f h = principalCartierDivisor Y (f.pullbackUnit a) :=
  eq_of_forall_exists_isLocalEquationAt fun _ ↦ ⟨f.pullbackUnit a,
    isLocalEquationAt_pullback h (isLocalEquationAt_principalCartierDivisor _ _),
    isLocalEquationAt_principalCartierDivisor _ _⟩

/-- The pullback of the zero divisor is zero. -/
@[simp]
theorem pullback_zero (h : (0 : CartierDivisor X).IsLocalEquationAt (f (genericPoint Y)) 1) :
    (0 : CartierDivisor X).pullback f h = 0 :=
  eq_of_forall_exists_isLocalEquationAt fun _ ↦ ⟨f.pullbackUnit 1,
    isLocalEquationAt_pullback h (by rw [map_one]; exact isLocalEquationAt_zero _),
    by rw [map_one]; exact isLocalEquationAt_zero _⟩

/-- Pullback of Cartier divisors commutes with negation. -/
theorem pullback_neg (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1) :
    (-D).pullback f (by simpa using hD.inv) = -D.pullback f hD :=
  eq_of_forall_exists_isLocalEquationAt fun y ↦ by
    obtain ⟨a, ha⟩ := exists_isLocalEquationAt_unit hD y
    refine ⟨f.pullbackUnit a⁻¹, isLocalEquationAt_pullback _ ?_, ?_⟩
    · rw [map_inv]
      exact ha.inv
    · rw [map_inv]
      exact (isLocalEquationAt_pullback hD ha).inv

/-- Pullback of Cartier divisors is contravariantly functorial under composition. -/
theorem pullback_comp {Z : Scheme.{u}} [IsIntegral Z] (g : Z ⟶ Y)
    (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1)
    (hg : (D.pullback f hD).IsLocalEquationAt (g (genericPoint Z)) 1)
    (h : D.IsLocalEquationAt ((g ≫ f) (genericPoint Z)) 1) :
    (D.pullback f hD).pullback g hg = D.pullback (g ≫ f) h :=
  eq_of_forall_exists_isLocalEquationAt fun z ↦ by
    obtain ⟨a, ha⟩ := exists_isLocalEquationAt_unit h z
    have hspec : f (genericPoint Y) ⤳ f (g (genericPoint Z)) :=
      (genericPoint_specializes _).map f.continuous
    -- The unit `a` as a unit of the local rings at `f η_Y` and at `g η_Z`.
    let b := Units.map (X.presheaf.stalkSpecializes hspec).hom.toMonoidHom a
    let c := Units.map (f.stalkMap (g (genericPoint Z))).hom.toMonoidHom a
    have hb : Units.map (algebraMap (X.presheaf.stalk (f (genericPoint Y)))
        X.functionField).toMonoidHom b =
          Units.map (algebraMap (X.presheaf.stalk (f (g (genericPoint Z))))
            X.functionField).toMonoidHom a := by
      ext
      exact algebraMap_stalkSpecializes hspec a.val
    have hc : Units.map (algebraMap (Y.presheaf.stalk (g (genericPoint Z)))
        Y.functionField).toMonoidHom c = f.pullbackUnit b := by
      ext
      rw [Scheme.Hom.coe_pullbackUnit, Units.coe_map, RingHom.algebraMap_toAlgebra]
      exact (Scheme.Hom.stalkSpecializes_stalkMap_apply f _ _ (genericPoint_specializes _) _).symm
    refine ⟨(g ≫ f).pullbackUnit a, ?_, isLocalEquationAt_pullback h ha⟩
    convert isLocalEquationAt_pullback hg (a := c)
      (hc ▸ isLocalEquationAt_pullback hD (y := g z) (hb ▸ ha)) using 1
    ext
    rw [Scheme.Hom.coe_pullbackUnit, Scheme.Hom.coe_pullbackUnit]
    exact congrArg (fun φ ↦ φ.hom a.val) (Scheme.Hom.stalkMap_comp g f (genericPoint Z))

/-! ### Dominant morphisms -/

section Dominant

variable [IsDominant f]

/-- Along a dominant morphism, `1` is a local equation of every Cartier divisor at the image of the
generic point, so every Cartier divisor can be pulled back. -/
theorem isLocalEquationAt_one_of_isDominant (f : Y ⟶ X) [IsDominant f] (D : CartierDivisor X) :
    D.IsLocalEquationAt (f (genericPoint Y)) 1 :=
  f.genericPoint_eq_of_isDominant ▸ D.isLocalEquationAt_genericPoint 1

/-- Along a dominant morphism `f`, the pullback `f^* g` of a local equation `g` of `D` at `f y` is a
local equation of `f^* D` at `y`. -/
theorem isLocalEquationAt_pullback_of_isDominant (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1)
    {y : Y} {g : X.functionFieldˣ} (hg : D.IsLocalEquationAt (f y) g) :
    (D.pullback f hD).IsLocalEquationAt y (Units.map f.functionFieldMap.hom.toMonoidHom g) := by
  obtain ⟨a, rfl⟩ :=
    (hg.of_specializes ((genericPoint_specializes y).map f.continuous)).exists_unit_eq hD
  convert isLocalEquationAt_pullback hD hg using 1
  ext
  simp only [Units.coe_map, RingHom.coe_toMonoidHom, Scheme.Hom.coe_pullbackUnit]
  rw [Scheme.Hom.functionFieldMap_algebraMap_stalk]
  simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl,
    CommRingCat.id_apply]

/-- Pulling back a Cartier divisor along the identity does nothing. -/
@[simp]
theorem pullback_id (D : CartierDivisor X)
    (h : D.IsLocalEquationAt ((𝟙 X : X ⟶ X) (genericPoint X)) 1) : D.pullback (𝟙 X) h = D :=
  eq_of_forall_exists_isLocalEquationAt fun x ↦ by
    obtain ⟨g, hg⟩ := D.exists_isLocalEquationAt x
    refine ⟨g, ?_, hg⟩
    convert isLocalEquationAt_pullback_of_isDominant h (y := x) (g := g) hg using 1
    ext
    simp [Scheme.Hom.functionFieldMap_id]

/-- The pullback of the principal divisor of `g` along a dominant morphism `f` is the principal
divisor of `f^* g`. -/
@[simp]
theorem pullback_principalCartierDivisor_of_isDominant (g : X.functionFieldˣ)
    (h : (principalCartierDivisor X g).IsLocalEquationAt (f (genericPoint Y)) 1) :
    (principalCartierDivisor X g).pullback f h =
      principalCartierDivisor Y (Units.map f.functionFieldMap.hom.toMonoidHom g) :=
  eq_of_forall_exists_isLocalEquationAt fun _ ↦ ⟨_,
    isLocalEquationAt_pullback_of_isDominant h (isLocalEquationAt_principalCartierDivisor _ _),
    isLocalEquationAt_principalCartierDivisor _ _⟩

end Dominant

/-! ### The line bundle of the pullback -/

section LineBundle

open _root_.AlgebraicGeometry.Scheme.Modules (pullbackPushforwardAdjunction)

variable (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1)

include hD in
/-- A section of `𝒪_X(D)` near `f η` is regular at `f η`, since `1` is a local equation there. -/
private theorem exists_algebraMap_eq {U : X.Opens} (hU : f (genericPoint Y) ∈ U)
    (s : Γ(D.sheaf, U)) :
    haveI : Nonempty U := ⟨⟨_, hU⟩⟩
    ∃ a : X.presheaf.stalk (f (genericPoint Y)), algebraMap _ X.functionField a =
      rationalFunctionsEquiv U (Scheme.Modules.Hom.app D.sheafι U s) := by
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  simpa using mem_sections.mp (D.sheafι_app_mem _ s) _ hU 1 hD

/-- The section `t` of `𝒪_Y(f^* D)` over `f⁻¹ U` is the pullback of the section `s` of `𝒪_X(D)`
over `U`: as rational functions, `s` is regular at `f η` and `t` is its image in `K(Y)`. -/
private def IsPullbackSection {U : X.Opens} (s : Γ(D.sheaf, U))
    (t : Γ((D.pullback f hD).sheaf, f ⁻¹ᵁ U)) : Prop :=
  ∀ hU : f (genericPoint Y) ∈ U,
    haveI : Nonempty U := ⟨⟨_, hU⟩⟩
    haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
    ∀ a : X.presheaf.stalk (f (genericPoint Y)), algebraMap _ X.functionField a =
      rationalFunctionsEquiv U (Scheme.Modules.Hom.app D.sheafι U s) →
      rationalFunctionsEquiv (f ⁻¹ᵁ U)
        (Scheme.Modules.Hom.app (D.pullback f hD).sheafι (f ⁻¹ᵁ U) t) =
          f.stalkMap (genericPoint Y) a

private theorem IsPullbackSection.eq {U : X.Opens} {s : Γ(D.sheaf, U)}
    {t t' : Γ((D.pullback f hD).sheaf, f ⁻¹ᵁ U)} (h : IsPullbackSection hD s t)
    (h' : IsPullbackSection hD s t') : t = t' := by
  by_cases hU : f (genericPoint Y) ∈ U
  · have : Nonempty U := ⟨⟨_, hU⟩⟩
    have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
    obtain ⟨a, ha⟩ := exists_algebraMap_eq hD hU s
    exact (D.pullback f hD).sheafι_app_injective _
      ((rationalFunctionsEquiv (f ⁻¹ᵁ U)).injective ((h hU a ha).trans (h' hU a ha).symm))
  · -- A nonempty open subset of `Y` contains the generic point, so `f⁻¹ U` is empty.
    have : IsEmpty (f ⁻¹ᵁ U) := ⟨fun y ↦
      hU (((genericPoint_specializes y.val).map f.continuous).mem_open U.isOpen y.property)⟩
    exact Scheme.Modules.section_ext_of_isEmpty t t'

private theorem exists_isPullbackSection {U : X.Opens} (s : Γ(D.sheaf, U)) :
    ∃ t, IsPullbackSection hD s t := by
  by_cases hU : f (genericPoint Y) ∈ U
  · have : Nonempty U := ⟨⟨_, hU⟩⟩
    have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
    obtain ⟨a, ha⟩ := exists_algebraMap_eq hD hU s
    refine ⟨sectionMk ((rationalFunctionsEquiv (f ⁻¹ᵁ U)).symm (f.stalkMap (genericPoint Y) a))
      (mem_sections_iff_exists.mpr fun y hy ↦ ?_), fun _ b hb ↦ ?_⟩
    · obtain ⟨g, hg⟩ := exists_isLocalEquationAt_unit hD y
      refine ⟨_, isLocalEquationAt_pullback hD hg, ?_⟩
      -- `g s` is regular at `f y`, so its pullback is regular at `y`.
      obtain ⟨c, hc⟩ := mem_sections.mp (D.sheafι_app_mem _ s) (f y) hy _ hg
      have hspec := genericPoint_specializes y
      have hc' : X.presheaf.stalkSpecializes (hspec.map f.continuous) c = g * a := by
        refine FaithfulSMul.algebraMap_injective _ X.functionField ?_
        rw [map_mul, ha, algebraMap_stalkSpecializes]
        exact hc
      refine ⟨f.stalkMap y c, ?_⟩
      rw [LinearEquiv.apply_symm_apply]
      refine (Scheme.Hom.stalkSpecializes_stalkMap_apply f _ _ hspec c).symm.trans ?_
      rw [hc', map_mul, Scheme.Hom.coe_pullbackUnit]
    · rw [sheafι_app_sectionMk, LinearEquiv.apply_symm_apply,
        FaithfulSMul.algebraMap_injective _ X.functionField (ha.trans hb.symm)]
  · exact ⟨0, fun h ↦ (hU h).elim⟩

/-- The pullback of a section of `𝒪_X(D)`, as a section of `𝒪_Y(f^* D)`. -/
private def pullbackSection {U : X.Opens} (s : Γ(D.sheaf, U)) :
    Γ((D.pullback f hD).sheaf, f ⁻¹ᵁ U) :=
  (exists_isPullbackSection hD s).choose

private theorem isPullbackSection_pullbackSection {U : X.Opens} (s : Γ(D.sheaf, U)) :
    IsPullbackSection hD s (pullbackSection hD s) :=
  (exists_isPullbackSection hD s).choose_spec

private theorem pullbackSection_add {U : X.Opens} (s t : Γ(D.sheaf, U)) :
    pullbackSection hD (s + t) = pullbackSection hD s + pullbackSection hD t := by
  refine (isPullbackSection_pullbackSection hD _).eq hD fun hU a ha ↦ ?_
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
  obtain ⟨b, hb⟩ := exists_algebraMap_eq hD hU s
  obtain ⟨c, hc⟩ := exists_algebraMap_eq hD hU t
  obtain rfl : a = b + c := FaithfulSMul.algebraMap_injective _ X.functionField (by
    rw [ha, map_add, map_add, map_add, hb, hc])
  rw [map_add, map_add, map_add, isPullbackSection_pullbackSection hD s hU b hb,
    isPullbackSection_pullbackSection hD t hU c hc]

private theorem pullbackSection_smul {U : X.Opens} (r : Γ(X, U)) (s : Γ(D.sheaf, U)) :
    pullbackSection hD (r • s) = f.app U r • pullbackSection hD s := by
  refine (isPullbackSection_pullbackSection hD _).eq hD fun hU a ha ↦ ?_
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
  obtain ⟨b, hb⟩ := exists_algebraMap_eq hD hU s
  obtain rfl : a = X.presheaf.germ U _ hU r * b :=
    FaithfulSMul.algebraMap_injective _ X.functionField (by
      rw [ha, Scheme.Modules.Hom.rationalFunctionsEquiv_app_smul, map_mul, hb,
        _root_.AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField])
  rw [Scheme.Modules.Hom.rationalFunctionsEquiv_app_smul,
    isPullbackSection_pullbackSection hD s hU b hb, map_mul, Scheme.Hom.germ_stalkMap_apply]

private theorem pullbackSection_map {U V : X.Opens} (i : V ⟶ U) (s : Γ(D.sheaf, U)) :
    pullbackSection hD (D.sheaf.presheaf.map i.op s) =
      (D.pullback f hD).sheaf.presheaf.map ((Opens.map f.base).map i).op
        (pullbackSection hD s) := by
  refine (isPullbackSection_pullbackSection hD _).eq hD fun hV a ha ↦ ?_
  have hU := i.le hV
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨genericPoint Y, hV⟩⟩
  rw [Scheme.Modules.Hom.naturality_apply, rationalFunctionsEquiv_map] at ha ⊢
  exact isPullbackSection_pullbackSection hD s hU a ha

/-- The morphism `𝒪_X(D) ⟶ f_* 𝒪_Y(f^* D)` given by the pullback of sections. -/
private def toPushforward :
    D.sheaf ⟶ (Scheme.Modules.pushforward f).obj (D.pullback f hD).sheaf where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (pullbackSection hD (U := U.unop)) (pullbackSection_add hD))
      naturality U V i := by
        ext s
        exact pullbackSection_map hD i.unop s }
    fun U r s ↦ pullbackSection_smul hD (U := U.unop) r s

/-- The morphism `f^* 𝒪_X(D) ⟶ 𝒪_Y(f^* D)` given by the pullback of sections. -/
private def pullbackSheafHom :
    (Scheme.Modules.pullback f).obj D.sheaf ⟶ (D.pullback f hD).sheaf :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (toPushforward hD)

private theorem pullbackSheafHom_app_pullbackSections {U : X.Opens} (s : Γ(D.sheaf, U)) :
    (pullbackSheafHom hD).app (f ⁻¹ᵁ U) (f.pullbackSections D.sheaf U s) =
      pullbackSection hD s := by
  rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply, pullbackSheafHom,
    Equiv.apply_symm_apply]
  -- `toPushforward hD` is `pullbackSection hD` on sections, by definition.
  rfl

/-- Over an open subset where `D` has the equation `a`, the pullback of the generator `a⁻¹` of
`𝒪_X(D)` generates `𝒪_Y(f^* D)`. -/
private theorem epi_pullbackSheafHom : Epi (pullbackSheafHom hD) := by
  refine Scheme.Modules.Hom.epi_of_forall_exists_surjective_smul _ fun y ↦ ?_
  obtain ⟨a, ha⟩ := exists_isLocalEquationAt_unit hD y
  obtain ⟨U, hyU, hUa⟩ := isLocalEquationAt_iff.mp ha
  have hU : f (genericPoint Y) ∈ U :=
    ((genericPoint_specializes y).map f.continuous).mem_open U.isOpen hyU
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hU⟩⟩
  let b : X.presheaf.stalk (f (genericPoint Y)) := (a⁻¹).val
  have hab : (a : X.presheaf.stalk (f (genericPoint Y))) * b = 1 := Units.mul_inv a
  have hs : (rationalFunctionsEquiv U).symm (algebraMap _ X.functionField b) ∈ D.sections U := by
    refine (mem_sections_iff_of_rationalUnitClass_eq le_rfl hUa).mpr ⟨1, ?_⟩
    rw [map_one, LinearEquiv.apply_symm_apply]
    exact ((map_mul (algebraMap _ X.functionField) _ b).symm.trans
      ((congrArg _ hab).trans (map_one _))).symm
  refine ⟨f ⁻¹ᵁ U, hyU, f.pullbackSections D.sheaf U (sectionMk _ hs), fun W i t ↦ ?_⟩
  rcases isEmpty_or_nonempty W with hW | hW
  · exact ⟨0, Scheme.Modules.section_ext_of_isEmpty _ _⟩
  obtain ⟨r, hr⟩ := (mem_sections_iff_of_rationalUnitClass_eq i.le
    (rationalUnitClass_pullbackUnit hD hU hUa)).mp ((D.pullback f hD).sheafι_app_mem _ t)
  refine ⟨r, (D.pullback f hD).sheafι_app_injective W ((rationalFunctionsEquiv W).injective ?_)⟩
  have hsec := isPullbackSection_pullbackSection hD (sectionMk _ hs) hU b
    (by rw [sheafι_app_sectionMk, LinearEquiv.apply_symm_apply])
  -- As a rational function, `r` is `f^* a * t`, the generator is `f^* b`, and `a * b = 1`.
  rw [Scheme.Modules.Hom.rationalFunctionsEquiv_app_smul, Scheme.Modules.Hom.naturality_apply,
    rationalFunctionsEquiv_map, pullbackSheafHom_app_pullbackSections, hsec, hr, mul_right_comm]
  rw [Scheme.Hom.coe_pullbackUnit, ← map_mul, hab, map_one, one_mul]

/-- **The line bundle of the pullback of a Cartier divisor** is the pullback of its line bundle:
`𝒪_Y(f^* D) ≅ f^* 𝒪_X(D)`. -/
@[simp]
theorem toLineBundleClass_pullback :
    (D.pullback f hD).toLineBundleClass = LineBundleClass.pullback f D.toLineBundleClass := by
  have := epi_pullbackSheafHom hD
  have := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible (pullbackSheafHom hD)
  have h : D.toLineBundleClass = LineBundleClass.mk D.toInvertibleSheaf :=
    toLineBundleClass_eq_mk_iff.mpr ⟨eqToIso D.toInvertibleSheaf_obj.symm⟩
  rw [h, LineBundleClass.pullback_mk, toLineBundleClass_eq_mk_iff]
  exact ⟨(asIso (pullbackSheafHom hD)).symm ≪≫
    (Scheme.Modules.pullback f).mapIso (eqToIso D.toInvertibleSheaf_obj.symm)⟩

end LineBundle

end

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
