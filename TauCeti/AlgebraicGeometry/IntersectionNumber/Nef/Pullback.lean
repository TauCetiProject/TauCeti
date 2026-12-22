/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericalSpace
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Lift
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula

/-!
# Pullback of nef and numerically trivial line-bundle classes

On a separated scheme locally of finite type over a field, nefness can be tested using
morphisms from proper integral curves; on a proper scheme, so can numerical triviality. The
degree on such a curve is zero when it is contracted and otherwise a multiple of the degree on
its image. This proves that nefness and numerical triviality on such a scheme
pull back to any proper scheme mapping to it, also one proper over a finite extension of the field
in the case of numerical triviality. When the morphism is surjective,
a closed point of the generic fibre lifts each test curve to a curve of positive degree,
so the pullback also detects nefness. Applying these results on the fibres gives the
corresponding relative statements. Testing a line bundle and its inverse for relative
nefness also shows that surjective pullback detects relative numerical triviality.

Consequently, for proper morphisms `f : X ⟶ S` and `f' : X' ⟶ S` and a morphism `g : X' ⟶ X` with
`g ≫ f = f'`, pullback of line bundles induces a homomorphism `g^* : Num(X/S) ⟶ Num(X'/S)` of
relative numerical groups and its real scalar extension `g^* : N¹(X/S) ⟶ N¹(X'/S)`. The
homomorphism is contravariantly functorial, and it is injective when `g` is surjective.

## Main results

* `LineBundleClass.IsNef.pullback` and `LineBundleClass.NumericallyTrivial.pullback`: over a field,
  nefness and numerical triviality pull back along a morphism from a proper scheme.
* `LineBundleClass.NumericallyTrivial.pullback_of_finiteDimensional`: numerical triviality is
  preserved by finite extension of the ground field.
* `LineBundleClass.isRelNef_pullback_iff_of_surjective`: surjective pullback
  detects relative nefness.
* `LineBundleClass.RelNumericallyTrivial.pullback`: relative numerical triviality pulls back
  along a morphism of proper schemes over the base.
* `LineBundleClass.relNumericallyTrivial_pullback_iff_of_surjective`: surjective
  pullback detects relative numerical triviality.
* `LineBundleClass.relNumericalPullback`: the pullback `g^* : Num(X/S) ⟶ Num(X'/S)`, with its
  identity and composition laws and `LineBundleClass.relNumericalPullback_injective` for
  surjective `g`.
* `LineBundleClass.relRealNumericalPullback`: the real-linear pullback `N¹(X/S) ⟶ N¹(X'/S)`.

## References

* W. Fulton, *Intersection Theory*, Proposition 2.5 (c), the projection formula.
* Adapted from QPainleve (Apache-2.0),
  [IntersectionNumber/Nef/Pullback](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/Nef/Pullback.lean).
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

section Absolute

variable {k : Type u} [Field k] {C X Y : Scheme.{u}} {y : Y ⟶ Spec (.of k)}
  {a : LineBundleClass Y}

/-- The degree of `a` along a morphism over the field from a proper integral curve lies in an
additive submonoid `S` of `ℤ` once the degree along every closed integral curve does: it is zero
when the curve is contracted and otherwise a positive multiple of the degree along the image
curve. -/
private lemma intersectionNumber_mem_of_isCurveOver [IsSeparated y] [LocallyOfFiniteType y]
    (S : AddSubmonoid ℤ)
    (h : ∀ (D : Scheme.{u}) [D.Over (Spec (.of k))] [D.IsCurveOver k] (j : D ⟶ Y)
      [IsClosedImmersion j], D ↘ Spec (.of k) = j ≫ y → intersectionNumber k j a ∈ S)
    [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ Y) (hi : C ↘ Spec (.of k) = i ≫ y) :
    intersectionNumber k i a ∈ S := by
  let : Y.Over (Spec (.of k)) := ⟨y⟩
  have : IsSeparated (Y ↘ Spec (.of k)) := ‹IsSeparated y›
  have : LocallyOfFiniteType (Y ↘ Spec (.of k)) := ‹LocallyOfFiniteType y›
  have : i.IsOver (Spec (.of k)) := ⟨hi.symm⟩
  by_cases hsub : Subsingleton i.image
  · rw [intersectionNumber_eq_zero_of_subsingleton_image k i hsub]
    exact S.zero_mem
  have := i.isCurveOver_image_of_not_subsingleton (k := k) hsub
  rw [intersectionNumber_eq_finrank_mul_of_not_subsingleton_image k i hsub, ← nsmul_eq_mul]
  exact S.nsmul_mem (h _ i.imageι (comp_over _ _).symm) _

/-- A nef class has nonnegative degree along every morphism over the field from a proper
integral curve. -/
theorem IsNef.intersectionNumber_nonneg_of_isCurveOver [IsSeparated y] [LocallyOfFiniteType y]
    (ha : IsNef k y a) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ Y)
    (hi : C ↘ Spec (.of k) = i ≫ y) : 0 ≤ intersectionNumber k i a :=
  AddSubmonoid.mem_nonneg.mp <| intersectionNumber_mem_of_isCurveOver _
    (fun _ _ _ j _ hj ↦ AddSubmonoid.mem_nonneg.mpr <|
      ha.intersectionNumber_nonneg j hj (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)) i hi

/-- Nefness on a separated scheme locally of finite type over the field can be tested on all
morphisms over the field from proper integral curves. -/
theorem isNef_iff_intersectionNumber_nonneg [IsSeparated y] [LocallyOfFiniteType y] :
    IsNef k y a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ Y),
        C ↘ Spec (.of k) = i ≫ y → 0 ≤ intersectionNumber k i a := by
  refine ⟨fun h _ _ _ i hi ↦ h.intersectionNumber_nonneg_of_isCurveOver i hi, fun h ↦ ?_⟩
  refine (isNef_iff k _ _).mpr fun C _ _ _ i _ hi hC ↦ ?_
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hC⟩
  exact h C i hi

/-- A numerically trivial class has degree zero along every morphism over the field from a proper
integral curve. -/
theorem NumericallyTrivial.intersectionNumber_eq_zero_of_isCurveOver [IsSeparated y]
    [LocallyOfFiniteType y] (ha : NumericallyTrivial k y a) [C.Over (Spec (.of k))]
    [C.IsCurveOver k] (i : C ⟶ Y) (hi : C ↘ Spec (.of k) = i ≫ y) :
    intersectionNumber k i a = 0 :=
  AddSubmonoid.mem_bot.mp <| intersectionNumber_mem_of_isCurveOver _
    (fun _ _ _ j _ hj ↦ AddSubmonoid.mem_bot.mpr <|
      ha.intersectionNumber_eq_zero j hj (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)) i hi

/-- **Numerical triviality tested on morphisms from curves.** On a proper scheme over `k`, a class
is numerically trivial exactly when its degree vanishes along every morphism over `k` from a
proper integral curve over `k`, constant morphisms included. -/
theorem numericallyTrivial_iff_intersectionNumber_eq_zero [IsProper y] :
    NumericallyTrivial k y a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ Y),
        C ↘ Spec (.of k) = i ≫ y → intersectionNumber k i a = 0 := by
  refine ⟨fun h _ _ _ i hi ↦ h.intersectionNumber_eq_zero_of_isCurveOver i hi, fun h ↦ ?_⟩
  refine (numericallyTrivial_iff _ _ _).mpr fun C _ _ i _ hi hC ↦ ?_
  have : IsProper (C ↘ Spec (.of k)) := hi ▸ inferInstance
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hC⟩
  exact h C i hi

/-- A nef class on a separated scheme locally of finite type over the field has nef pullback
along a morphism from a proper scheme over the field. -/
theorem IsNef.pullback [IsSeparated y] [LocallyOfFiniteType y] (ha : IsNef k y a) (f : X ⟶ Y)
    [IsProper (f ≫ y)] : IsNef k (f ≫ y) (pullback f a) :=
  isNef_iff_intersectionNumber_nonneg.mpr fun _ _ _ i hi ↦ by
    rw [intersectionNumber_pullback]
    exact ha.intersectionNumber_nonneg_of_isCurveOver (i ≫ f) (hi.trans (Category.assoc _ _ _).symm)

/-- **Numerical triviality is preserved by pullback.** For a morphism `f : X ⟶ Y` over `k` with `X`
proper and `Y` separated and locally of finite type over `k`, the pullback of a numerically trivial
class is numerically trivial. -/
theorem NumericallyTrivial.pullback [IsSeparated y] [LocallyOfFiniteType y]
    (ha : NumericallyTrivial k y a) (f : X ⟶ Y) [IsProper (f ≫ y)] :
    NumericallyTrivial k (f ≫ y) (pullback f a) :=
  numericallyTrivial_iff_intersectionNumber_eq_zero.mpr fun _ _ _ i hi ↦ by
    rw [intersectionNumber_pullback]
    exact ha.intersectionNumber_eq_zero_of_isCurveOver (i ≫ f)
      (hi.trans (Category.assoc _ _ _).symm)

/-- **Numerical triviality is preserved by finite extension of the ground field.** Let `K / k` be a
finite field extension, `X` a proper scheme over `K` and `f : X ⟶ Y` a morphism over
`Spec K ⟶ Spec k`, for instance the projection from the base change of `Y`. Then the pullback along
`f` of a class numerically trivial over `k` is numerically trivial over `K`. -/
theorem NumericallyTrivial.pullback_of_finiteDimensional [IsSeparated y] [LocallyOfFiniteType y]
    (ha : NumericallyTrivial k y a) {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K]
    {x : X ⟶ Spec (.of K)} [IsProper x] {f : X ⟶ Y}
    (w : f ≫ y = x ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    NumericallyTrivial K x (LineBundleClass.pullback f a) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsProper (f ≫ y) := w ▸ inferInstance
  rw [← numericallyTrivial_iff_of_finiteDimensional (k := k), ← w]
  exact ha.pullback f

/-- Pullback along a surjection from a proper scheme over a field to a separated scheme locally
of finite type over the field detects nefness. -/
theorem isNef_pullback_iff_of_surjective [IsSeparated y] [LocallyOfFiniteType y] (f : X ⟶ Y)
    [IsProper (f ≫ y)] [Surjective f] : IsNef k (f ≫ y) (pullback f a) ↔ IsNef k y a := by
  refine ⟨fun h ↦ isNef_iff_intersectionNumber_nonneg.mpr ?_, fun h ↦ h.pullback f⟩
  intro C _ _ i hi
  have hdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k
  let T := Limits.pullback f i
  let r : T ⟶ C := pullback.snd f i
  let l : T ⟶ X := pullback.fst f i
  let : T.Over (Spec (.of k)) := ⟨r ≫ C ↘ Spec (.of k)⟩
  have : r.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper f := .of_comp f y
  have : IsProper r := inferInstanceAs (IsProper (pullback.snd f i))
  have : Surjective r := inferInstanceAs (Surjective (pullback.snd f i))
  have hl : l ≫ f = r ≫ i := pullback.condition
  obtain ⟨I, hI, hdom⟩ := r.exists_isCurveOver_subscheme_of_surjective (k := k)
  let p := I.subschemeι ≫ r
  have : IsFinite p := p.isFinite_of_isDominant_of_isCurveOver (k := k)
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  have hdeg : 0 < p.toRationalMap.topologicalDegree :=
    (Scheme.RationalMap.topologicalDegree_pos_iff k p.toRationalMap).2
      ((Scheme.IsCurveOver.topologicalKrullDim_eq_one k).trans hdim.symm)
  rw [Scheme.Hom.topologicalDegree_toRationalMap] at hdeg
  have hover : I.subscheme ↘ Spec (.of k) = (I.subschemeι ≫ l) ≫ f ≫ y := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, ← comp_over r (Spec (.of k)), hi,
      Category.assoc, reassoc_of% hl]
  have hpos := h.intersectionNumber_nonneg_of_isCurveOver (I.subschemeι ≫ l) hover
  rw [intersectionNumber_pullback_of_isDominant k p i f
    (by simpa only [p, Category.assoc] using congrArg (I.subschemeι ≫ ·) hl) a] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by exact_mod_cast hdeg)

end Absolute

section Relative

variable {X Y S : Scheme.{u}}

/-- Relative nefness of a pullback class, tested fibrewise along the induced morphisms of fibres
`g.fiberCompMap f s` over the fibres of `f`. -/
private theorem isRelNef_comp_pullback_iff (g : X ⟶ Y) (f : Y ⟶ S) (a : LineBundleClass Y) :
    IsRelNef (g ≫ f) (pullback g a) ↔ ∀ s : S, IsNef (S.residueField s)
      (g.fiberCompMap f s ≫ f.fiberToSpecResidueField s)
      (pullback (g.fiberCompMap f s) (pullback (f.fiberι s) a)) := by
  refine (isRelNef_iff _ _).trans (forall_congr' fun s ↦ ?_)
  rw [pullback_comp, ← Scheme.Hom.fiberCompMap_fiberι, ← pullback_comp,
    Scheme.Hom.fiberCompMap_fiberToSpecResidueField]

/-- A relatively nef class for a separated morphism `f` locally of finite type pulls back to a
relatively nef class along a morphism `g` with `g ≫ f` proper. -/
theorem IsRelNef.pullback {f : Y ⟶ S} [IsSeparated f] [LocallyOfFiniteType f] (g : X ⟶ Y)
    [IsProper (g ≫ f)] {a : LineBundleClass Y} (ha : IsRelNef f a) :
    IsRelNef (g ≫ f) (pullback g a) := by
  refine (isRelNef_comp_pullback_iff g f a).mpr fun s ↦ ?_
  have hs := (isRelNef_iff f a).mp ha s
  have : IsSeparated (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹_›
  have : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹_›
  have : IsProper (g.fiberCompMap f s ≫ f.fiberToSpecResidueField s) := by
    rw [Scheme.Hom.fiberCompMap_fiberToSpecResidueField]; infer_instance
  exact hs.pullback (g.fiberCompMap f s)

/-- Pullback along a surjection `g` with `g ≫ f` proper detects relative nefness for a separated
morphism `f` locally of finite type. -/
theorem isRelNef_pullback_iff_of_surjective {f : Y ⟶ S} [IsSeparated f] [LocallyOfFiniteType f]
    (g : X ⟶ Y) [IsProper (g ≫ f)] [Surjective g] {a : LineBundleClass Y} :
    IsRelNef (g ≫ f) (pullback g a) ↔ IsRelNef f a := by
  refine ⟨fun h ↦ (isRelNef_iff f a).mpr fun s ↦ ?_, fun h ↦ h.pullback g⟩
  have : IsProper f := IsProper.of_comp_surjective g f
  have : IsProper (g.fiberCompMap f s ≫ f.fiberToSpecResidueField s) := by
    rw [Scheme.Hom.fiberCompMap_fiberToSpecResidueField]; infer_instance
  have : Surjective (g.fiberCompMap f s) :=
    MorphismProperty.of_isPullback (g.isPullback_fiberCompMap f s).flip inferInstance
  exact (isNef_pullback_iff_of_surjective _).mp ((isRelNef_comp_pullback_iff g f a).mp h s)

/-- Relative numerical triviality for a proper morphism `f` pulls back along a morphism `g` with
`g ≫ f` proper. -/
theorem RelNumericallyTrivial.pullback {f : Y ⟶ S} [IsProper f] (g : X ⟶ Y) [IsProper (g ≫ f)]
    {a : LineBundleClass Y} (ha : RelNumericallyTrivial f a) :
    RelNumericallyTrivial (g ≫ f) (pullback g a) := by
  rw [relNumericallyTrivial_iff_isRelNef_and_isRelNef_inv] at ha ⊢
  rw [← pullback_inv]
  exact ⟨ha.1.pullback g, ha.2.pullback g⟩

/-- A surjective pullback detects relative numerical triviality of a line-bundle class.
The target morphism is separated and locally of finite type, and the composite is proper. -/
theorem relNumericallyTrivial_pullback_iff_of_surjective {f : Y ⟶ S} [IsSeparated f]
    [LocallyOfFiniteType f] (g : X ⟶ Y) [IsProper (g ≫ f)] [Surjective g]
    {a : LineBundleClass Y} :
    RelNumericallyTrivial (g ≫ f) (pullback g a) ↔ RelNumericallyTrivial f a := by
  have : IsProper f := IsProper.of_comp_surjective g f
  rw [relNumericallyTrivial_iff_isRelNef_and_isRelNef_inv (f := g ≫ f),
    relNumericallyTrivial_iff_isRelNef_and_isRelNef_inv (f := f), ← pullback_inv]
  exact and_congr (isRelNef_pullback_iff_of_surjective g)
    (isRelNef_pullback_iff_of_surjective g)

end Relative

section NumericalPullback

open TensorProduct

noncomputable section

variable {X X' X'' S : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S} {f'' : X'' ⟶ S}
  [IsProper f] [IsProper f']

variable (f f') in
/-- The **pullback** `g^* : Num(X/S) ⟶ Num(X'/S)` of relative numerical classes along a morphism
`g : X' ⟶ X` over `S`, induced by pullback of line-bundle classes. -/
def relNumericalPullback (g : X' ⟶ X) (hg : g ≫ f = f') :
    LineBundleClass X ⧸ relNumericallyTrivialClasses f →*
      LineBundleClass X' ⧸ relNumericallyTrivialClasses f' :=
  QuotientGroup.map _ _ (pullbackHom g) fun a ha ↦ by
    subst hg
    rw [Subgroup.mem_comap, pullbackHom_apply, mem_relNumericallyTrivialClasses]
    exact (mem_relNumericallyTrivialClasses.mp ha).pullback g

/-- The pullback of the numerical class of `a` is the numerical class of `g^* a`. -/
@[simp]
theorem relNumericalPullback_mk (g : X' ⟶ X) (hg : g ≫ f = f') (a : LineBundleClass X) :
    relNumericalPullback f f' g hg a =
      (pullback g a : LineBundleClass X' ⧸ relNumericallyTrivialClasses f') := by
  rw [relNumericalPullback, QuotientGroup.map_mk, pullbackHom_apply]

variable (f) in
/-- Pullback along the identity is the identity of `Num(X/S)`. -/
@[simp]
theorem relNumericalPullback_id :
    relNumericalPullback f f (𝟙 X) (Category.id_comp f) = MonoidHom.id _ := by
  ext a
  simp [pullback_id]

/-- Pullback of numerical classes is contravariantly functorial: `(h ≫ g)^* = h^* ∘ g^*`. -/
theorem relNumericalPullback_comp [IsProper f''] (g : X' ⟶ X) (h : X'' ⟶ X')
    (hg : g ≫ f = f') (hh : h ≫ f' = f'') :
    relNumericalPullback f f'' (h ≫ g) (by rw [Category.assoc, hg, hh]) =
      (relNumericalPullback f' f'' h hh).comp (relNumericalPullback f f' g hg) := by
  ext a
  simp

/-- Pullback of numerical classes along a surjective morphism over `S` is injective, since a
surjective pullback detects relative numerical triviality. -/
theorem relNumericalPullback_injective (g : X' ⟶ X) [Surjective g] (hg : g ≫ f = f') :
    Function.Injective (relNumericalPullback f f' g hg) := by
  subst hg
  refine (QuotientGroup.map_injective_iff _ _ _ _).mpr fun a ha ↦ ?_
  rw [Subgroup.mem_comap, pullbackHom_apply, mem_relNumericallyTrivialClasses] at ha
  exact mem_relNumericallyTrivialClasses.mpr
    ((relNumericallyTrivial_pullback_iff_of_surjective g).mp ha)

variable (f f') in
/-- The real-linear **pullback** `g^* : N¹(X/S) ⟶ N¹(X'/S)` along a morphism `g : X' ⟶ X` over
`S`, the real scalar extension of `LineBundleClass.relNumericalPullback`. -/
def relRealNumericalPullback (g : X' ⟶ X) (hg : g ≫ f = f') :
    RelRealNumericalClasses f →ₗ[ℝ] RelRealNumericalClasses f' :=
  LinearMap.baseChange ℝ (MonoidHom.toAdditive (relNumericalPullback f f' g hg)).toIntLinearMap

/-- The real pullback sends `r ⊗ [a]` to `r ⊗ [g^* a]`. -/
@[simp]
theorem relRealNumericalPullback_tmul (g : X' ⟶ X) (hg : g ≫ f = f') (r : ℝ)
    (a : LineBundleClass X) :
    relRealNumericalPullback f f' g hg
        (r ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) =
      r ⊗ₜ Additive.ofMul
        (pullback g a : LineBundleClass X' ⧸ relNumericallyTrivialClasses f') := by
  simp [relRealNumericalPullback]

end

end NumericalPullback

end TauCeti.AlgebraicGeometry.LineBundleClass
