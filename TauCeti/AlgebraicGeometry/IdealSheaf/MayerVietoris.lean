/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Recognition
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The Mayer–Vietoris sequence of two closed subschemes

Let `I` and `J` be ideal sheaves on a scheme `X`. The closed subschemes `V(I)` and `V(J)` have the
union `V(I ⊓ J)` and the intersection `V(I ⊔ J)`. Write `𝒪_{V(I)}` for the direct image on `X` of
the structure sheaf of `V(I)`; it is the quotient `𝒪_X ⧸ I`
(`Scheme.IdealSheafData.shortExact_toPushforwardSubscheme`). For `I ≤ J` the restriction
`𝒪_X ⟶ 𝒪_{V(J)}` kills `I`, so it factors through `𝒪_{V(I)}`
(`Scheme.IdealSheafData.pushforwardSubschemeMap`, characterized by
`Scheme.IdealSheafData.toPushforwardSubscheme_pushforwardSubschemeMap`): this is restriction of
functions from `V(I)` to the smaller closed subscheme `V(J)`.

The restrictions give the sequence

`0 ⟶ 𝒪_{V(I ⊓ J)} ⟶ 𝒪_{V(I)} ⊞ 𝒪_{V(J)} ⟶ 𝒪_{V(I ⊔ J)} ⟶ 0`

(`Scheme.IdealSheafData.mayerVietoris`), with a sign on `𝒪_{V(J)}` in the first map, and it is
short exact (`Scheme.IdealSheafData.shortExact_mayerVietoris`). A function vanishing on `V(I)` and
on `V(J)` vanishes on `V(I ⊓ J)`, since the sections of `I ⊓ J` are those of both `I` and `J`
(`Scheme.IdealSheafData.sections_inf`); this makes the first map a monomorphism. Exactness in the
middle and at the end comes from the sections of `I ⊔ J` over an affine open, which are sums of
sections of `I` and of `J`. The proof works with morphisms up to refinements of their sources, as
in an arbitrary abelian category.

This is the sequence through which Euler characteristics, and so degrees of line bundles, on a
union of closed subschemes are computed from those on the pieces and on their intersection. No
hypothesis on `X`, `I` or `J` is needed.

On sections, the functions on the union over each open are the pairs of functions on `V(I)` and
`V(J)` that agree on `V(I ⊔ J)` (`Scheme.IdealSheafData.isPullback_app_inclusion`). So the union is
the pushout of `V(I)` and `V(J)` along their intersection
(`Scheme.IdealSheafData.isGeometricPushout_inclusion`). In particular,
if all functions on `V(I)` and `V(J)` are constants from a field of functions on `X`, and `V(I)`
meets `V(J)`, then so are all functions on the union
(`Scheme.IdealSheafData.inf_subschemeι_appTop_surjective`). If `V(I)` and `V(J)` cover `X`, that is
`I ⊓ J = ⊥`, the functions on an open `U` of `X` are the pairs of functions on `V(I) ∩ U` and
`V(J) ∩ U` that agree on `V(I ⊔ J) ∩ U`
(`Scheme.IdealSheafData.isPullback_app_subschemeι_of_inf_eq_bot`), so a function on `V(I) ∩ U`
extends uniquely to `U` as soon as functions on `V(I ⊔ J) ∩ U` extend uniquely to `V(J) ∩ U`
(`Scheme.IdealSheafData.isIso_app_subschemeι_of_inf_eq_bot`).

## References

* [The Stacks Project, Lemma 33.4.6, Tag 0C4J](https://stacks.math.columbia.edu/tag/0C4J): the
  scheme-theoretic union `Y ∪ Z` of two closed subschemes and the short exact sequence
  `0 → 𝒪_{Y ∪ Z} → 𝒪_Y × 𝒪_Z → 𝒪_{Y ∩ Z} → 0`.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I J : X.IdealSheafData)

/-- The inclusion `I ⟶ 𝒪_X` as a morphism of `X.Modules`. `I.sheafι` is a morphism of
`SheafOfModules X.ringCatSheaf`, whose category structure is not reducibly that of `X.Modules`.
Stated with `I.sheafι`, the sums of composites below find no `Add` instance on morphisms, and `rw`
does not match the composites with morphisms of `X.Modules` such as `toPushforwardSubscheme`. -/
private abbrev sheafι' : I.sheaf ⟶ Scheme.Modules.unit X := I.sheafι

variable {I J}

/-! ### The Mayer–Vietoris sequence -/

/-- The sum map `I ⊞ J ⟶ I ⊔ J` of the inclusions. -/
private def sumToSup : I.sheaf ⊞ J.sheaf ⟶ (I ⊔ J).sheaf :=
  biprod.desc ((I ⊔ J).sheafLift I.sheafι fun U s ↦
      sections_mono le_sup_left U (I.sheafι_app_mem U s))
    ((I ⊔ J).sheafLift J.sheafι fun U s ↦ sections_mono le_sup_right U (J.sheafι_app_mem U s))

private lemma inl_sumToSup_sheafι :
    biprod.inl ≫ sumToSup ≫ (I ⊔ J).sheafι' = I.sheafι' :=
  (biprod.inl_desc_assoc _ _ _).trans ((I ⊔ J).sheafLift_ι _ _)

private lemma inr_sumToSup_sheafι :
    biprod.inr ≫ sumToSup ≫ (I ⊔ J).sheafι' = J.sheafι' :=
  (biprod.inr_desc_assoc _ _ _).trans ((I ⊔ J).sheafLift_ι _ _)

private lemma sumToSup_sheafι :
    sumToSup ≫ (I ⊔ J).sheafι' = biprod.fst ≫ I.sheafι' + biprod.snd ≫ J.sheafι' := by
  rw [← biprod.desc_eq]
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [inl_sumToSup_sheafι, biprod.inl_desc]
  · rw [inr_sumToSup_sheafι, biprod.inr_desc]

/-- Over an affine open the sections of `I ⊔ J` are sums of sections of `I` and of `J`, so the sum
map `I ⊞ J ⟶ I ⊔ J` is an epimorphism. -/
private lemma epi_sumToSup : Epi (sumToSup (I := I) (J := J)) := by
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU t ↦ ?_
  -- On the affine open `U` the section `t` of `I ⊔ J` is a sum of sections of `I` and of `J`.
  have ht : _ ∈ I.ideal ⟨U, hU⟩ ⊔ J.ideal ⟨U, hU⟩ :=
    (SetLike.ext_iff.mp ((I ⊔ J).sections_eq_ideal ⟨U, hU⟩) _).mp ((I ⊔ J).sheafι_app_mem U t)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ht
  rw [← I.sections_eq_ideal ⟨U, hU⟩] at ha
  rw [← J.sections_eq_ideal ⟨U, hU⟩] at hb
  refine ⟨Scheme.Modules.Hom.app (biprod.inl : I.sheaf ⟶ I.sheaf ⊞ J.sheaf) U (I.sectionMk a ha) +
    Scheme.Modules.Hom.app (biprod.inr : J.sheaf ⟶ I.sheaf ⊞ J.sheaf) U (J.sectionMk b hb), ?_⟩
  apply (I ⊔ J).sheafι_app_injective U
  have hl : Scheme.Modules.Hom.app (biprod.inl ≫ sumToSup ≫ (I ⊔ J).sheafι') U (I.sectionMk a ha) =
      Scheme.Modules.Hom.app I.sheafι' U (I.sectionMk a ha) := by
    rw [inl_sumToSup_sheafι]
  have hr : Scheme.Modules.Hom.app (biprod.inr ≫ sumToSup ≫ (I ⊔ J).sheafι') U (J.sectionMk b hb) =
      Scheme.Modules.Hom.app J.sheafι' U (J.sectionMk b hb) := by
    rw [inr_sumToSup_sheafι]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hl hr
  rw [map_add, map_add, hl, hr, sheafι_app_sectionMk, sheafι_app_sectionMk]
  exact hab

/-- A regular function restricting to zero on `V(I)` and on `V(J)` restricts to zero on
`V(I ⊓ J)`. -/
private lemma toPushforwardSubscheme_inf_eq_zero {T : X.Modules} (x : T ⟶ Scheme.Modules.unit X)
    (hI : x ≫ I.toPushforwardSubscheme = 0) (hJ : x ≫ J.toPushforwardSubscheme = 0) :
    x ≫ (I ⊓ J).toPushforwardSubscheme = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  have hI' := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · U) hI) t
  have hJ' := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · U) hJ) t
  -- Evaluate the composites and the zero morphisms on `t`.
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_comp,
    AddCommGrpCat.hom_zero, AddMonoidHom.coe_comp, Function.comp_apply,
    zero_apply] at hI' hJ' ⊢
  refine (I ⊓ J).subschemeι_app_eq_zero_iff.mpr ?_
  rw [sections_inf]
  exact ⟨I.subschemeι_app_eq_zero_iff.mp hI', J.subschemeι_app_eq_zero_iff.mp hJ'⟩

variable (I J) in
/-- **The Mayer–Vietoris sequence of two closed subschemes**
`ι_* 𝒪_{V(I ⊓ J)} ⟶ ι_* 𝒪_{V(I)} ⊞ ι_* 𝒪_{V(J)} ⟶ ι_* 𝒪_{V(I ⊔ J)}`, whose maps are the
restrictions of functions, with a sign on `ι_* 𝒪_{V(J)}` in the first map. -/
@[expose] def mayerVietoris : ShortComplex X.Modules where
  f := biprod.lift (pushforwardSubschemeMap inf_le_left) (-pushforwardSubschemeMap inf_le_right)
  g := biprod.desc (pushforwardSubschemeMap (le_sup_left : I ≤ I ⊔ J))
    (pushforwardSubschemeMap (le_sup_right : J ≤ I ⊔ J))
  zero := by
    rw [← cancel_epi (I ⊓ J).toPushforwardSubscheme]
    simp

variable (I J) in
/-- The first term of the Mayer–Vietoris sequence is `ι_* 𝒪_{V(I ⊓ J)}`. -/
@[simp]
lemma mayerVietoris_X₁ : (mayerVietoris I J).X₁ = (I ⊓ J).pushforwardSubscheme :=
  rfl

variable (I J) in
/-- The middle term of the Mayer–Vietoris sequence is `ι_* 𝒪_{V(I)} ⊞ ι_* 𝒪_{V(J)}`. -/
@[simp]
lemma mayerVietoris_X₂ :
    (mayerVietoris I J).X₂ = (I.pushforwardSubscheme ⊞ J.pushforwardSubscheme) :=
  rfl

variable (I J) in
/-- The last term of the Mayer–Vietoris sequence is `ι_* 𝒪_{V(I ⊔ J)}`. -/
@[simp]
lemma mayerVietoris_X₃ : (mayerVietoris I J).X₃ = (I ⊔ J).pushforwardSubscheme :=
  rfl

variable (I J) in
/-- The first map of the Mayer–Vietoris sequence is the lift of the two restrictions. -/
@[simp]
lemma mayerVietoris_f : (mayerVietoris I J).f =
    biprod.lift (pushforwardSubschemeMap inf_le_left) (-pushforwardSubschemeMap inf_le_right) :=
  rfl

variable (I J) in
/-- The second map of the Mayer–Vietoris sequence is the sum of the two restrictions. -/
@[simp]
lemma mayerVietoris_g : (mayerVietoris I J).g =
    biprod.desc (pushforwardSubschemeMap (le_sup_left : I ≤ I ⊔ J))
      (pushforwardSubschemeMap (le_sup_right : J ≤ I ⊔ J)) :=
  rfl

/-- A regular function vanishing on `V(I ⊔ J)` is, after refining its source, a sum of a section of
`I` and a section of `J`. -/
private lemma exists_eq_add_of_comp_toPushforwardSubscheme_sup_eq_zero {A : X.Modules}
    (y : A ⟶ Scheme.Modules.unit X) (hy : y ≫ (I ⊔ J).toPushforwardSubscheme = 0) :
    ∃ (A' : X.Modules) (π : A' ⟶ A) (_ : Epi π) (c : A' ⟶ I.sheaf) (e : A' ⟶ J.sheaf),
      π ≫ y = c ≫ I.sheafι' + e ≫ J.sheafι' := by
  have hS := (I ⊔ J).shortExact_toPushforwardSubscheme
  have := hS.mono_f
  have := epi_sumToSup (I := I) (J := J)
  -- `y` is a section of `I ⊔ J`, which is a sum after refinement since `I ⊞ J ⟶ I ⊔ J` is epi.
  obtain ⟨A', π, _, d, hd⟩ := surjective_up_to_refinements_of_epi sumToSup (hS.exact.lift _ hy)
  refine ⟨A', π, inferInstance, d ≫ biprod.fst, d ≫ biprod.snd, ?_⟩
  have h := hd =≫ (I ⊔ J).sheafι'
  rw [Category.assoc, hS.exact.lift_f, Category.assoc, sumToSup_sheafι] at h
  simpa only [Category.assoc, Preadditive.comp_add] using h

variable (I J)

/-- The first map of the Mayer–Vietoris sequence is a monomorphism: a function vanishing on `V(I)`
and on `V(J)` vanishes on `V(I ⊓ J)`. -/
private lemma mono_mayerVietoris_f : Mono (mayerVietoris I J).f := by
  dsimp only [mayerVietoris_X₁, mayerVietoris_X₂, mayerVietoris_f]
  refine Preadditive.mono_of_cancel_zero _ fun {T} h hh ↦ ?_
  -- Lift `h` to `𝒪_X` after a refinement of its source.
  obtain ⟨T', π, _, x, hx⟩ :=
    surjective_up_to_refinements_of_epi (I ⊓ J).toPushforwardSubscheme h
  rw [← cancel_epi π, comp_zero, hx]
  have h₁ := π ≫= hh =≫ biprod.fst
  have h₂ := π ≫= hh =≫ biprod.snd
  simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, Preadditive.comp_neg, zero_comp,
    comp_zero, neg_eq_zero] at h₁ h₂
  rw [← Category.assoc, hx, Category.assoc, toPushforwardSubscheme_pushforwardSubschemeMap]
    at h₁ h₂
  exact toPushforwardSubscheme_inf_eq_zero x h₁ h₂

/-- The second map of the Mayer–Vietoris sequence is an epimorphism. -/
private lemma epi_mayerVietoris_g : Epi (mayerVietoris I J).g := by
  dsimp only [mayerVietoris_X₂, mayerVietoris_X₃, mayerVietoris_g]
  have : Epi (biprod.inl ≫ biprod.desc (pushforwardSubschemeMap (le_sup_left : I ≤ I ⊔ J))
      (pushforwardSubschemeMap (le_sup_right : J ≤ I ⊔ J))) := by
    rw [biprod.inl_desc]
    infer_instance
  exact epi_of_epi biprod.inl _

/-- The Mayer–Vietoris sequence is exact in the middle. -/
private lemma exact_mayerVietoris : (mayerVietoris I J).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  dsimp only [mayerVietoris_X₁, mayerVietoris_X₂, mayerVietoris_X₃, mayerVietoris_f,
    mayerVietoris_g]
  intro A x₂ hx₂
  -- Lift both components of `x₂` to `𝒪_X` after refining `A`.
  obtain ⟨A₁, π₁, _, a, ha⟩ :=
    surjective_up_to_refinements_of_epi I.toPushforwardSubscheme (x₂ ≫ biprod.fst)
  obtain ⟨A₂, π₂, _, b, hb⟩ :=
    surjective_up_to_refinements_of_epi J.toPushforwardSubscheme (π₁ ≫ x₂ ≫ biprod.snd)
  -- The sum of the lifts vanishes on `V(I ⊔ J)`, so it is a section of `I ⊔ J` ...
  have hx₂' : x₂ ≫ biprod.fst ≫ pushforwardSubschemeMap (le_sup_left : I ≤ I ⊔ J) +
      x₂ ≫ biprod.snd ≫ pushforwardSubschemeMap (le_sup_right : J ≤ I ⊔ J) = 0 := by
    rw [← Preadditive.comp_add, ← biprod.desc_eq]
    exact hx₂
  have e₁ : a ≫ (I ⊔ J).toPushforwardSubscheme =
      π₁ ≫ x₂ ≫ biprod.fst ≫ pushforwardSubschemeMap (le_sup_left : I ≤ I ⊔ J) := by
    rw [reassoc_of% ha, toPushforwardSubscheme_pushforwardSubschemeMap]
  have e₂ : b ≫ (I ⊔ J).toPushforwardSubscheme =
      π₂ ≫ π₁ ≫ x₂ ≫ biprod.snd ≫ pushforwardSubschemeMap (le_sup_right : J ≤ I ⊔ J) := by
    rw [reassoc_of% hb, toPushforwardSubscheme_pushforwardSubschemeMap]
  have hab : (π₂ ≫ a + b) ≫ (I ⊔ J).toPushforwardSubscheme = 0 := by
    rw [Preadditive.add_comp, Category.assoc, e₁, e₂]
    simpa only [Category.assoc, Preadditive.comp_add, comp_zero] using π₂ ≫= π₁ ≫= hx₂'
  -- ... and, after a further refinement, a sum of a section of `I` and a section of `J`.
  obtain ⟨A₃, π₃, _, c, e, hce⟩ := exists_eq_add_of_comp_toPushforwardSubscheme_sup_eq_zero _ hab
  rw [Preadditive.comp_add] at hce
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance,
    (π₃ ≫ π₂ ≫ a - c ≫ I.sheafι') ≫ (I ⊓ J).toPushforwardSubscheme, ?_⟩
  have hb' : π₃ ≫ π₂ ≫ a - c ≫ I.sheafι' = e ≫ J.sheafι' - π₃ ≫ b := by
    rw [sub_eq_sub_iff_add_eq_add, hce, add_comm]
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.lift_fst, toPushforwardSubscheme_pushforwardSubschemeMap,
      Preadditive.sub_comp]
    rw [ha, sheafι_toPushforwardSubscheme_of_le le_rfl, comp_zero, sub_zero]
  · rw [hb']
    simp only [Category.assoc, biprod.lift_snd, Preadditive.comp_neg,
      toPushforwardSubscheme_pushforwardSubschemeMap, Preadditive.sub_comp]
    rw [hb, sheafι_toPushforwardSubscheme_of_le le_rfl, comp_zero, neg_zero, zero_sub, neg_neg]

/-- **The Mayer–Vietoris sequence of two closed subschemes is short exact**:
`0 ⟶ ι_* 𝒪_{V(I ⊓ J)} ⟶ ι_* 𝒪_{V(I)} ⊞ ι_* 𝒪_{V(J)} ⟶ ι_* 𝒪_{V(I ⊔ J)} ⟶ 0`. -/
theorem shortExact_mayerVietoris : (mayerVietoris I J).ShortExact where
  mono_f := mono_mayerVietoris_f I J
  epi_g := epi_mayerVietoris_g I J
  exact := exact_mayerVietoris I J

end

/-! ### Functions on the union -/

section Functions

variable {X : Scheme.{u}} (I J : X.IdealSheafData)

/-- The square of inclusions of `V(I ⊔ J)`, `V(I)`, `V(J)` and `V(I ⊓ J)` commutes. -/
theorem commSq_inclusion : CommSq (inclusion (le_sup_left : I ≤ I ⊔ J))
    (inclusion (le_sup_right : J ≤ I ⊔ J)) (inclusion (inf_le_left : I ⊓ J ≤ I))
    (inclusion (inf_le_right : I ⊓ J ≤ J)) :=
  ⟨by simp⟩

/-- **Functions glue on a union of two closed subschemes.** Over every open of `V(I ⊓ J)`, a
function is the same as a function on `V(I)` and a function on `V(J)` with the same restriction to
`V(I ⊔ J)`. This is the section-wise form of `shortExact_mayerVietoris`. -/
theorem isPullback_app_inclusion (U : (I ⊓ J).subscheme.Opens) :
    IsPullback ((inclusion (inf_le_left : I ⊓ J ≤ I)).app U)
      ((inclusion (inf_le_right : I ⊓ J ≤ J)).app U)
      ((inclusion (le_sup_left : I ≤ I ⊔ J)).app ((inclusion inf_le_left) ⁻¹ᵁ U))
      ((inclusion (le_sup_right : J ≤ I ⊔ J)).appLE ((inclusion inf_le_right) ⁻¹ᵁ U)
        ((inclusion le_sup_left) ⁻¹ᵁ (inclusion inf_le_left) ⁻¹ᵁ U)
        ((commSq_inclusion I J).preimage_preimage_eq U).le) := by
  refine (commSq_inclusion I J).isPullback_app_of_isBasis
    ((I ⊓ J).subschemeι.isBasis_range_preimage_affineOpens_of_isInducing
      (I ⊓ J).subschemeι.isClosedEmbedding.isInducing) (fun V ↦ ?_) U
  have key {K L : X.IdealSheafData} (h : K ≤ L) :
      L.subschemeι ⁻¹ᵁ V.val = inclusion h ⁻¹ᵁ K.subschemeι ⁻¹ᵁ V.val :=
    (inclusion_preimage_subschemeι_preimage h V.val).symm
  refine ((commSq_inclusion I J).isPullback_appLE_iff rfl (key inf_le_left) (key inf_le_right)
    ((key le_sup_left).trans congr(inclusion le_sup_left ⁻¹ᵁ $(key inf_le_left)))).1 ?_
  -- Every function over `V` on one of these subschemes lifts to `Γ(X, V)`.
  have hres {K L : X.IdealSheafData} (h : K ≤ L) (a : Γ(X, V)) :
      (inclusion h).appLE (K.subschemeι ⁻¹ᵁ V.val) (L.subschemeι ⁻¹ᵁ V.val) (key h).le
        (K.subschemeι.app V.val a) = L.subschemeι.app V.val a := by
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.app_eq_appLE]
    simp only [inclusion_subschemeι]
  have hker (K : X.IdealSheafData) (a : Γ(X, V)) :
      K.subschemeι.app V.val a = 0 ↔ a ∈ K.ideal V := by
    rw [← K.ker_subschemeι_app V, RingHom.mem_ker]
  have hsurj (K : X.IdealSheafData) := K.subschemeι_app_surjective V
  refine .of_map (CategoryTheory.forget CommRingCat) ?_
    ((Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩)
  · simp [Scheme.Hom.appLE_comp_appLE]
  · ext x
    simp [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
  · rintro x y ⟨h₁, h₂⟩
    obtain ⟨a, rfl⟩ := hsurj _ x
    obtain ⟨b, rfl⟩ := hsurj _ y
    simp only [TypeCat.ofHom_apply, hres] at h₁ h₂
    rw [← sub_eq_zero, ← map_sub, hker] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩
  · intro x y h
    obtain ⟨a, rfl⟩ := hsurj _ x
    obtain ⟨b, rfl⟩ := hsurj _ y
    simp only [TypeCat.ofHom_apply, hres] at h
    rw [← sub_eq_zero, ← map_sub, hker] at h
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 h
    refine ⟨(I ⊓ J).subschemeι.app V.val (a - p), ?_, ?_⟩
    · simp only [TypeCat.ofHom_apply, hres]
      rw [map_sub, (hker I p).2 hp, sub_zero]
    · simp only [TypeCat.ofHom_apply, hres]
      rw [show a - p = b + q by rw [sub_eq_iff_eq_add, add_assoc, add_comm q, hpq]; ring,
        map_add, (hker J q).2 hq, add_zero]

/-- **The union of two closed subschemes is their pushout along the intersection.** The square of
`V(I ⊔ J)`, `V(I)`, `V(J)` and `V(I ⊓ J)` is a pushout of topological spaces and of structure
sheaves, hence of schemes (`TauCeti.AlgebraicGeometry.IsGeometricPushout.isPushout`). -/
theorem isGeometricPushout_inclusion :
    TauCeti.AlgebraicGeometry.IsGeometricPushout (inclusion (le_sup_left : I ≤ I ⊔ J))
      (inclusion (le_sup_right : J ≤ I ⊔ J)) (inclusion (inf_le_left : I ⊓ J ≤ I))
      (inclusion (inf_le_right : I ⊓ J ≤ J)) :=
  (commSq_inclusion I J).isGeometricPushout_of_isPullback_affineOpens
    fun U ↦ isPullback_app_inclusion I J U

/-- If the global functions on `X` form a field and restrict surjectively to those of `V(I)` and of
`V(J)`, and `V(I)` meets `V(J)`, then they restrict surjectively to the global functions on the
union `V(I ⊓ J)`: every function on the union is a constant. -/
theorem inf_subschemeι_appTop_surjective (hX : IsField Γ(X, ⊤))
    (hI : Function.Surjective I.subschemeι.appTop) (hJ : Function.Surjective J.subschemeι.appTop)
    [Nonempty (I ⊔ J).subscheme] : Function.Surjective (I ⊓ J).subschemeι.appTop := by
  intro z
  let i₁ := inclusion (inf_le_left : I ⊓ J ≤ I)
  let i₂ := inclusion (inf_le_right : I ⊓ J ≤ J)
  let j₁ := inclusion (le_sup_left : I ≤ I ⊔ J)
  let j₂ := inclusion (le_sup_right : J ≤ I ⊔ J)
  have hj : j₁ ≫ i₁ = j₂ ≫ i₂ := (commSq_inclusion I J).w
  have h₁ (a) : i₁.appTop ((I ⊓ J).subschemeι.appTop a) = I.subschemeι.appTop a := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, inclusion_subschemeι]
  have h₂ (a) : i₂.appTop ((I ⊓ J).subschemeι.appTop a) = J.subschemeι.appTop a := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, inclusion_subschemeι]
  obtain ⟨a, ha⟩ := hI (i₁.appTop z)
  obtain ⟨b, hb⟩ := hJ (i₂.appTop z)
  -- `a` and `b` are constants with the same value on the nonempty scheme `V(I ⊔ J)`.
  let := hX.toField
  have hab : a = b := by
    refine RingHom.injective (I ⊔ J).subschemeι.appTop.hom ?_
    have h₁' := congr(j₁.appTop $ha)
    have h₂' := congr(j₂.appTop $hb)
    simp only [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
      inclusion_subschemeι, j₁, j₂] at h₁' h₂'
    exact h₁'.trans (congr((Scheme.Hom.appTop $hj) z).trans h₂'.symm)
  subst hab
  refine ⟨a, ?_⟩
  exact ((Types.isPullback_iff _ _ _ _).1 ((isPullback_app_inclusion I J ⊤).map
    (CategoryTheory.forget CommRingCat))).2.1 _ _ ⟨(h₁ a).trans ha, (h₂ a).trans hb⟩

/-- The square of inclusions of `V(I ⊔ J)`, `V(I)` and `V(J)` into `X` commutes. -/
theorem commSq_inclusion_subschemeι : CommSq (inclusion (le_sup_left : I ≤ I ⊔ J))
    (inclusion (le_sup_right : J ≤ I ⊔ J)) I.subschemeι J.subschemeι :=
  ⟨by simp only [inclusion_subschemeι]⟩

variable {I J} in
/-- **Functions glue on two closed subschemes that cover `X`.** If `I ⊓ J = ⊥`, then a
function on an open `U` of `X` is the same as a function on `V(I) ∩ U` and a function on `V(J) ∩ U`
with the same restriction to `V(I ⊔ J) ∩ U`: the structure sheaf of `X` is the fibre product of
those of `V(I)` and `V(J)` over that of their intersection. -/
theorem isPullback_app_subschemeι_of_inf_eq_bot (h : I ⊓ J = ⊥) (U : X.Opens) :
    IsPullback (I.subschemeι.app U) (J.subschemeι.app U)
      ((inclusion (le_sup_left : I ≤ I ⊔ J)).app (I.subschemeι ⁻¹ᵁ U))
      ((inclusion (le_sup_right : J ≤ I ⊔ J)).appLE (J.subschemeι ⁻¹ᵁ U)
        ((inclusion le_sup_left) ⁻¹ᵁ I.subschemeι ⁻¹ᵁ U)
        ((commSq_inclusion_subschemeι I J).preimage_preimage_eq U).le) := by
  have : IsIso (I ⊓ J).subschemeι := (isIso_subschemeι_iff_eq_bot _).mpr h
  -- Since `V(I ⊓ J) = X`, this is the square of functions on the union `V(I ⊓ J)`.
  have hI := inclusion_preimage_subschemeι_preimage (inf_le_left : I ⊓ J ≤ I) U
  have hJ := inclusion_preimage_subschemeι_preimage (inf_le_right : I ⊓ J ≤ J) U
  refine ((commSq_inclusion_subschemeι I J).isPullback_appLE_iff rfl hI hJ
    congr(inclusion le_sup_left ⁻¹ᵁ $hI)).1 ?_
  refine (isPullback_app_inclusion I J ((I ⊓ J).subschemeι ⁻¹ᵁ U)).of_iso
    (asIso ((I ⊓ J).subschemeι.app U)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
      subschemeι_app_inclusion_app]
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
      subschemeι_app_inclusion_app]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, Scheme.Hom.app_eq_appLE]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

variable {I J} in
/-- If `I ⊓ J = ⊥` and, for an open `U` of `X`, restriction of functions from `V(J) ∩ U` to
`V(I ⊔ J) ∩ U` is bijective, then so is restriction of functions from `U` to `V(I) ∩ U`. -/
theorem isIso_app_subschemeι_of_inf_eq_bot (h : I ⊓ J = ⊥) (U : X.Opens)
    [IsIso ((inclusion (le_sup_right : J ≤ I ⊔ J)).app (J.subschemeι ⁻¹ᵁ U))] :
    IsIso (I.subschemeι.app U) :=
  (isPullback_app_subschemeι_of_inf_eq_bot h U).isIso_fst_of_isIso
    ((inclusion (le_sup_right : J ≤ I ⊔ J)).isIso_appLE
      ((commSq_inclusion_subschemeι I J).preimage_preimage_eq U))

end Functions

end AlgebraicGeometry.Scheme.IdealSheafData
