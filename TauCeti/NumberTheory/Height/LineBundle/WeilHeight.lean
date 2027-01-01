/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints.BaseChange
public import TauCeti.NumberTheory.Height.LineBundle.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Presentation
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
import TauCeti.Topology.Sets.OpenCover

/-!
# Weil heights of line bundles

Let `K` be a generalized global field, `Ω` an algebraic extension of `K`, for instance an algebraic
closure, and `X` a projective scheme over `K`. This file constructs the *Weil height*
(`TauCeti.AlgebraicGeometry.weilHeight`), a homomorphism

  `Pic X → {functions X(Ω) → ℝ} / {bounded functions}`,

from the group of isomorphism classes of line bundles on `X` to the height classes on the set `X(Ω)`
of points of `X` over `K` with values in `Ω`. If finitely many global sections `s i` of `L` have no
common zero, then the class of `L` goes to the class of the height for the `s i`, the normalized
height `h_K` of the image of a point under the morphism to projective space defined by the `s i`
(`TauCeti.AlgebraicGeometry.weilHeight_mk`). This property determines the homomorphism
(`TauCeti.AlgebraicGeometry.eq_weilHeight`), because every line bundle on `X` is a difference
of two globally generated ones
(`TauCeti.AlgebraicGeometry.LineBundleClass.exists_isGloballyGenerated_eq_div`).

For a globally generated class the value does not depend on the line bundle or the sections, by
`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_sectionsHeight_eq_of_iso`, and it is additive, by the
formula for the height for products of sections. It extends to all classes by the universal property
of the localization, since the line bundle classes are the group of fractions of the globally
generated ones
(`TauCeti.AlgebraicGeometry.LineBundleClass.isLocalizationMap_globallyGeneratedClasses`).

## Main results

* `TauCeti.AlgebraicGeometry.weilHeight_pullback`: for a morphism `f : Y ⟶ X` over `K`, the height
  of `f^* L` is the height of `L` composed with `f`.
* `TauCeti.AlgebraicGeometry.weilHeight_pullback_extend`: extension of the base field from `K` to
  `K'` multiplies the Weil height by `[K' : K]`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsGloballyGenerated.exists_nonneg_mk_eq_weilHeight`: a
  globally generated line bundle has a nonnegative height function.
* `TauCeti.AlgebraicGeometry.pullback_mapAlgHom_weilHeight`: the Weil height is compatible with
  extension of the field of values `Ω`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.exists_neg_le_of_mk_eq_weilHeight`: the
  height functions of a semiample line bundle, for instance an ample one, are bounded below.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_abs_le_of_mk_eq_weilHeight`: if `a` is
  ample and `b` is arbitrary, then `|h_b| ≤ c h_a + C` for some constants `c > 0` and `C`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
* A. J. de Jong, *Notes on Heights*, §14,
  <https://www.math.columbia.edu/~dejong/courses/heights.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.SchemePointTopology

universe u

namespace TauCeti.AlgebraicGeometry

section

variable (K : Type u) [Field K] [Height.GeneralizedGlobalField K]
  {X : Scheme.{u}} [X.Over (Spec (.of K))] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

open Classical in
/-- The height class of a globally generated line bundle class, for some choice of a line bundle and
of finitely many sections without common zero; the value is zero for all other classes. -/
private noncomputable def generatedHeight (a : LineBundleClass X) :
    HeightClass (Points (R := Ω) (X ↘ Spec (.of K))) :=
  if h : ∃ (L : InvertibleSheaf X) (n : ℕ) (s : Fin n → Γ(L.obj, ⊤)),
      LineBundleClass.mk L = a ∧ ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤ then
    HeightClass.mk fun x ↦
      h.choose.sectionsHeight K h.choose_spec.choose_spec.choose x.val
  else 0

private theorem generatedHeight_mk [IsProper (X ↘ Spec (.of K))] {ι : Type*} [Finite ι]
    (L : InvertibleSheaf X) {s : ι → Γ(L.obj, ⊤)}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    generatedHeight K Ω (LineBundleClass.mk L) =
      HeightClass.mk fun x : Points (R := Ω) (X ↘ Spec (.of K)) ↦ L.sectionsHeight K s x.val := by
  have h : ∃ (L' : InvertibleSheaf X) (n : ℕ) (s : Fin n → Γ(L'.obj, ⊤)),
      LineBundleClass.mk L' = LineBundleClass.mk L ∧
        ⨆ i, L'.obj.nonvanishingLocus (s i) = ⊤ := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    exact ⟨L, n, s ∘ e.symm, rfl,
      (e.symm.iSup_comp (g := fun i ↦ L.obj.nonvanishingLocus (s i))).trans hs⟩
  obtain ⟨h₁, h₂⟩ := h.choose_spec.choose_spec.choose_spec
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp h₁
  rw [generatedHeight, dite_eq_left h]
  exact InvertibleSheaf.mk_sectionsHeight_eq_of_iso K _ Ω h₂ e hs

private theorem generatedHeight_mul [IsProper (X ↘ Spec (.of K))] {a b : LineBundleClass X}
    (ha : a.IsGloballyGenerated) (hb : b.IsGloballyGenerated) :
    generatedHeight K Ω (a * b) = generatedHeight K Ω a + generatedHeight K Ω b := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  obtain ⟨L, rfl, hL⟩ := LineBundleClass.isGloballyGenerated_iff.mp ha
  obtain ⟨M, rfl, hM⟩ := LineBundleClass.isGloballyGenerated_iff.mp hb
  obtain ⟨m, s, hs⟩ := hL.exists_finite_iSup_nonvanishingLocus_eq_top
  obtain ⟨n, t, ht⟩ := hM.exists_finite_iSup_nonvanishingLocus_eq_top
  rw [← LineBundleClass.mk_tensorProduct, generatedHeight_mk K Ω L hs, generatedHeight_mk K Ω M ht,
    generatedHeight_mk K Ω _ (InvertibleSheaf.iSup_nonvanishingLocus_tensorProduct_eq_top hs ht),
    ← Submodule.Quotient.mk_add]
  congr 1
  funext x
  exact InvertibleSheaf.sectionsHeight_tensorProduct K
    ((TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem _).mp hs _)
    ((TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem _).mp ht _)

/-- The height class of a globally generated line bundle class, as a homomorphism on the submonoid
of these classes. -/
private noncomputable def generatedHeightHom [IsProper (X ↘ Spec (.of K))] :
    LineBundleClass.globallyGeneratedClasses X →*
      Multiplicative (HeightClass (Points (R := Ω) (X ↘ Spec (.of K)))) :=
  MonoidHom.mk' (fun a ↦ .ofAdd (generatedHeight K Ω a.val)) fun a b ↦
    congrArg Multiplicative.ofAdd (generatedHeight_mul K Ω
      (LineBundleClass.mem_globallyGeneratedClasses.mp a.property)
      (LineBundleClass.mem_globallyGeneratedClasses.mp b.property))

private theorem generatedHeightHom_apply [IsProper (X ↘ Spec (.of K))]
    (a : LineBundleClass.globallyGeneratedClasses X) :
    generatedHeightHom K Ω a = .ofAdd (generatedHeight K Ω a.val) := by
  rw [generatedHeightHom, MonoidHom.mk'_apply]

variable [X.IsProjectiveOver K]

variable (X) in
/-- The inclusion of the globally generated classes in the group of line bundle classes, as a
localization map. -/
private noncomputable def generatedLocalizationMap :
    (⊤ : Submonoid (LineBundleClass.globallyGeneratedClasses X)).LocalizationMap
      (LineBundleClass X) where
  toMulHom := (LineBundleClass.globallyGeneratedClasses X).subtype.toMulHom
  isLocalizationMap := LineBundleClass.isLocalizationMap_globallyGeneratedClasses K

omit [Height.GeneralizedGlobalField K] in
private theorem generatedLocalizationMap_apply (a : LineBundleClass.globallyGeneratedClasses X) :
    generatedLocalizationMap K X a = a.val :=
  -- The map is defined by the inclusion of the submonoid.
  rfl

/-- **The Weil height of line bundles.** For a projective scheme `X` over a generalized global field
`K` and an algebraic extension `Ω` of `K`, the homomorphism from the group of line bundle classes on
`X`, written additively, to the real functions modulo bounded functions on the set of points of `X`
over `K` with values in `Ω`. It takes the class of a line bundle `L` to the class of the height for
any finitely many sections of `L` without common zero
(`TauCeti.AlgebraicGeometry.weilHeight_mk`), and is the only homomorphism with this property
(`TauCeti.AlgebraicGeometry.eq_weilHeight`).

The height is the normalized height `h_K` relative to `K`: on points with coordinates in `K` it is
the logarithmic height `Height.logHeight` of `K`, with archimedean places counted with multiplicity,
and it is not divided by a degree of `K` over a smaller field. For a number field it is `[K : ℚ]`
times the absolute height. -/
noncomputable def weilHeight :
    Additive (LineBundleClass X) →+ HeightClass (Points (R := Ω) (X ↘ Spec (.of K))) :=
  MonoidHom.toAdditiveLeft
    ((generatedLocalizationMap K X).lift
      (g := generatedHeightHom K Ω) fun _ ↦ Group.isUnit _)

/-- **The Weil height on generated line bundles.** If the finitely many global sections `s i` of `L`
have no common zero, then the Weil height of `L` is the class of the height for the `s i`: the
normalized height of the image of a point under the morphism to projective space defined by the
`s i`. -/
theorem weilHeight_mk {ι : Type*} [Finite ι] (L : InvertibleSheaf X) {s : ι → Γ(L.obj, ⊤)}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    weilHeight K Ω (Additive.ofMul (LineBundleClass.mk L)) =
      HeightClass.mk fun x : Points (R := Ω) (X ↘ Spec (.of K)) ↦ L.sectionsHeight K s x.val := by
  have hL : (LineBundleClass.mk L).IsGloballyGenerated :=
    LineBundleClass.isGloballyGenerated_mk_iff.mpr
      (InvertibleSheaf.isGloballyGenerated_of_iSup_nonvanishingLocus_eq_top hs)
  let a : LineBundleClass.globallyGeneratedClasses X :=
    ⟨.mk L, LineBundleClass.mem_globallyGeneratedClasses.mpr hL⟩
  have ha : LineBundleClass.mk L = generatedLocalizationMap K X a :=
    (generatedLocalizationMap_apply K a).symm
  rw [weilHeight, MonoidHom.coe_toAdditiveLeft, Function.comp_apply, Function.comp_apply,
    toMul_ofMul, ha, Submonoid.LocalizationMap.lift_eq, generatedHeightHom_apply, toAdd_ofAdd,
    generatedHeight_mk K Ω L hs]

/-- **Uniqueness of the Weil height.** A homomorphism from the line bundle classes on `X` to height
classes is the Weil height if, for finitely many sections `s i` without common zero of a line bundle
`L`, it takes the class of `L` to the class of the height for the `s i`. -/
theorem eq_weilHeight
    {φ : Additive (LineBundleClass X) →+ HeightClass (Points (R := Ω) (X ↘ Spec (.of K)))}
    (h : ∀ (L : InvertibleSheaf X) (n : ℕ) (s : Fin n → Γ(L.obj, ⊤)),
      ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤ → φ (Additive.ofMul (LineBundleClass.mk L)) =
        HeightClass.mk fun x : Points (R := Ω) (X ↘ Spec (.of K)) ↦ L.sectionsHeight K s x.val) :
    φ = weilHeight K Ω := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  refine LineBundleClass.addMonoidHom_ext_of_isGloballyGenerated K ?_
  intro b hb
  obtain ⟨L, rfl, hL⟩ := LineBundleClass.isGloballyGenerated_iff.mp hb
  obtain ⟨n, s, hs⟩ := hL.exists_finite_iSup_nonvanishingLocus_eq_top
  rw [h L n s hs, weilHeight_mk K Ω L hs]

/-- **Extension of the field of values.** The Weil height on `X(Ω)` is the restriction of the Weil
height on `X(Ω')` along a homomorphism `ψ : Ω → Ω'` of algebraic extensions of `K`. For an
automorphism `ψ` of `Ω` over `K`, this is the invariance of the Weil height under `ψ`. -/
theorem pullback_mapAlgHom_weilHeight {Ω' : Type u} [Field Ω'] [Algebra K Ω']
    [Algebra.IsAlgebraic K Ω'] (ψ : Ω →ₐ[K] Ω') (a : Additive (LineBundleClass X)) :
    HeightClass.pullback (mapAlgHom ψ) (weilHeight K Ω' a) = weilHeight K Ω a := by
  refine DFunLike.congr_fun (eq_weilHeight K Ω (φ := (HeightClass.pullback
    (mapAlgHom ψ)).toAddMonoidHom.comp (weilHeight K Ω')) fun L n s hs ↦ ?_) a
  rw [AddMonoidHom.comp_apply, weilHeight_mk K Ω' L hs, LinearMap.toAddMonoidHom_coe,
    HeightClass.pullback_mk]
  refine congrArg HeightClass.mk (funext fun x ↦ ?_)
  rw [Function.comp_apply, mapAlgHom_val, InvertibleSheaf.sectionsHeight_specMap]

/-- The Weil height of the pullback `f^* L` along a morphism `f` from a projective scheme over `K'`,
for finitely many sections `s i` of `L` without common zero: the class of the height of `f(y)` for
the `s i`. -/
private theorem weilHeight_pullback_mk (K' : Type u) [Field K'] [Height.GeneralizedGlobalField K']
    [Algebra K' Ω] [Algebra.IsAlgebraic K' Ω] {X X' : Scheme.{u}} [X'.Over (Spec (.of K'))]
    [X'.IsProjectiveOver K'] (f : X' ⟶ X) {ι : Type*} [Finite ι] (L : InvertibleSheaf X)
    {s : ι → Γ(L.obj, ⊤)} (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    weilHeight K' Ω (Additive.ofMul (LineBundleClass.pullback f (LineBundleClass.mk L))) =
      HeightClass.mk fun y : Points (R := Ω) (X' ↘ Spec (.of K')) ↦
        L.sectionsHeight K' s (y.val ≫ f) := by
  have hΦ := f.isSectionLift_of_iso (eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm)
  have hs' : ⨆ i, ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus
      ((eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm).hom.app ⊤
        (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (s i))) = ⊤ := by
    simp only [hΦ.nonvanishingLocus_apply, ← Scheme.Hom.preimage_iSup, hs, Scheme.Hom.preimage_top]
  rw [LineBundleClass.pullback_mk, weilHeight_mk K' Ω _ hs']
  exact congrArg HeightClass.mk
    (funext fun y ↦ InvertibleSheaf.sectionsHeight_comp_isSectionLift K' hΦ y.val)

/-- **Change of the base field.** Let `K'` be a finite extension of `K` inside `Ω`, with the places
extended from `K`, let `X'` be a projective scheme over `K'`, and `f : X' ⟶ X` a morphism over
`Spec K' ⟶ Spec K`. The Weil height of `f^* a` relative to `K'` is `[K' : K]` times the Weil height
of `a` relative to `K`, composed with the map `X'(Ω) → X(Ω)` defined by `f`. If `X'` is the base
change of `X`, this map is the bijection `TauCeti.SchemePointTopology.pointsBaseChangeEquiv`
(`TauCeti.SchemePointTopology.coe_pointsBaseChangeEquiv`). -/
theorem weilHeight_pullback_extend (K' : Type u) [Field K'] [Algebra K K'] [FiniteDimensional K K']
    [Algebra K' Ω] [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K' Ω] {X' : Scheme.{u}}
    [X'.Over (Spec (.of K'))] [X'.IsProjectiveOver K'] (f : X' ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = (X' ↘ Spec (.of K')) ≫ Spec.algebraMap K K')
    (a : LineBundleClass X) :
    (letI := Height.GeneralizedGlobalField.extend K K';
      weilHeight K' Ω (Additive.ofMul (LineBundleClass.pullback f a))) =
      Module.finrank K K' • HeightClass.pullback (map f hf ∘ restrictBase _)
        (weilHeight K Ω (Additive.ofMul a)) := by
  let := Height.GeneralizedGlobalField.extend K K'
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  suffices h : (weilHeight K' Ω).comp (LineBundleClass.pullbackHom f).toAdditive =
      Module.finrank K K' •
        (HeightClass.pullback (map f hf ∘ restrictBase _)).toAddMonoidHom.comp
          (weilHeight K Ω) by
    simpa using DFunLike.congr_fun h (Additive.ofMul a)
  refine LineBundleClass.addMonoidHom_ext_of_isGloballyGenerated K fun b hb ↦ ?_
  obtain ⟨L, rfl, hL⟩ := LineBundleClass.isGloballyGenerated_iff.mp hb
  obtain ⟨n, s, hs⟩ := hL.exists_finite_iSup_nonvanishingLocus_eq_top
  suffices h : weilHeight K' Ω (Additive.ofMul (LineBundleClass.pullback f (.mk L))) =
      Module.finrank K K' • HeightClass.pullback (map f hf ∘ restrictBase _)
        (weilHeight K Ω (Additive.ofMul (.mk L))) by simpa using h
  rw [weilHeight_pullback_mk Ω K' f L hs, weilHeight_mk K Ω L hs, HeightClass.pullback_mk,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Submodule.Quotient.mk_smul]
  congr 1
  funext y
  exact (InvertibleSheaf.sectionsHeight_extend K K' L s _).trans (by simp)

/-- **Functoriality of the Weil height.** For a morphism `f : Y ⟶ X` over `K` of projective schemes
over `K`, the Weil height of the pullback `f^* a` is the Weil height of `a` composed with the map
`Y(Ω) → X(Ω)` defined by `f`. -/
theorem weilHeight_pullback {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K]
    (f : Y ⟶ X) [f.IsOver (Spec (.of K))] (a : LineBundleClass X) :
    weilHeight K Ω (Additive.ofMul (LineBundleClass.pullback f a)) =
      HeightClass.pullback (map f (comp_over f _)) (weilHeight K Ω (Additive.ofMul a)) := by
  have hf : f ≫ (X ↘ Spec (.of K)) = (Y ↘ Spec (.of K)) ≫ Spec.algebraMap K K := by
    rw [comp_over, Spec.algebraMap_self, Category.comp_id]
  have hmap : map (R := Ω) f hf ∘ restrictBase _ = map f (comp_over f _) :=
    funext fun _ ↦ Subtype.ext (by simp)
  have h := weilHeight_pullback_extend K Ω K f hf a
  rwa [Height.GeneralizedGlobalField.extend_self, Module.finrank_self, one_smul, hmap] at h

namespace LineBundleClass

/-- A globally generated line bundle has a nonnegative height function. -/
theorem IsGloballyGenerated.exists_nonneg_mk_eq_weilHeight {a : LineBundleClass X}
    (ha : a.IsGloballyGenerated) :
    ∃ h : Points (R := Ω) (X ↘ Spec (.of K)) → ℝ, 0 ≤ h ∧
      HeightClass.mk h = weilHeight K Ω (Additive.ofMul a) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  obtain ⟨L, rfl, hL⟩ := LineBundleClass.isGloballyGenerated_iff.mp ha
  obtain ⟨n, s, hs⟩ := hL.exists_finite_iSup_nonvanishingLocus_eq_top
  exact ⟨_, fun x ↦ L.sectionsHeight_nonneg K s x.val, (weilHeight_mk K Ω L hs).symm⟩

variable {K Ω}

/-- The height functions of a semiample line bundle are bounded below. -/
theorem IsSemiample.exists_neg_le_of_mk_eq_weilHeight {a : LineBundleClass X} (ha : a.IsSemiample)
    {h : Points (R := Ω) (X ↘ Spec (.of K)) → ℝ}
    (hh : HeightClass.mk h = weilHeight K Ω (Additive.ofMul a)) :
    ∃ C : ℝ, ∀ x, -C ≤ h x := by
  obtain ⟨n, hn, hgen⟩ := isSemiample_iff.mp ha
  obtain ⟨g, hg, hg'⟩ := hgen.exists_nonneg_mk_eq_weilHeight K Ω
  have hng : HeightClass.mk ((n : ℝ) • h) = HeightClass.mk g := by
    rw [hg', ofMul_pow, map_nsmul, ← hh, ← Nat.cast_smul_eq_nsmul ℝ, ← Submodule.Quotient.mk_smul]
  obtain ⟨C, hC⟩ := HeightClass.mk_eq_mk_iff.1 hng
  refine ⟨C / n, fun x ↦ ?_⟩
  have h₀ : 0 ≤ g x := hg x
  have h₁ : -C ≤ n * h x - g x := (abs_le.mp (hC x)).1
  rw [← neg_div, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  linarith

/-- **An ample line bundle dominates the heights of all line bundles.** Let `h_a` be a height
function of an ample line bundle class `a` and `h_b` one of an arbitrary class `b` on `X`. There are
constants `c > 0` and `C` with `|h_b| ≤ c h_a + C` on all points of `X` with values in `Ω`. -/
theorem IsAmple.exists_abs_le_of_mk_eq_weilHeight {a b : LineBundleClass X} (ha : a.IsAmple)
    {h_a h_b : Points (R := Ω) (X ↘ Spec (.of K)) → ℝ}
    (h₁ : HeightClass.mk h_a = weilHeight K Ω (Additive.ofMul a))
    (h₂ : HeightClass.mk h_b = weilHeight K Ω (Additive.ofMul b)) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x, |h_b x| ≤ c * h_a x + C := by
  obtain ⟨n, ⟨hn, hn'⟩, hn₀⟩ := (((ha.eventually_isGloballyGenerated_mul_pow b).and
    (ha.eventually_isGloballyGenerated_mul_pow b⁻¹)).and (Filter.eventually_gt_atTop 0)).exists
  -- If `b' * a ^ n` is globally generated, then `h_b' + n h_a` is bounded below.
  have key {b' : LineBundleClass X} (hb' : (b' * a ^ n).IsGloballyGenerated)
      {h' : Points (R := Ω) (X ↘ Spec (.of K)) → ℝ}
      (hh' : HeightClass.mk h' = weilHeight K Ω (Additive.ofMul b')) :
      ∃ C : ℝ, ∀ x, -C ≤ h' x + n * h_a x :=
    hb'.isSemiample.exists_neg_le_of_mk_eq_weilHeight (h := h' + (n : ℝ) • h_a) (by
      rw [ofMul_mul, ofMul_pow, map_add, map_nsmul, ← h₁, ← hh', ← Nat.cast_smul_eq_nsmul ℝ,
        ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add])
  obtain ⟨C, hC⟩ := key hn h₂
  obtain ⟨C', hC'⟩ := key hn' (h' := -h_b) (by
    rw [ofMul_inv, map_neg, ← h₂, ← Submodule.Quotient.mk_neg])
  refine ⟨n, max C C', Nat.cast_pos.mpr hn₀, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hC x, le_max_left C C']
  · have := hC' x
    rw [Pi.neg_apply] at this
    linarith [le_max_right C C']

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
