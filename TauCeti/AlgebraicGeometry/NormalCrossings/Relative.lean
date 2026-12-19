/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.CoordinateHyperplane
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.IdealSheaf.SmoothRelativeCodimension
public import TauCeti.AlgebraicGeometry.NormalCrossings.Basic
public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# Relative strict normal crossings divisors

Let `f : X ⟶ S` be a smooth morphism of schemes. A finite family of ideal sheaves `C = (D_i)` on
`X` is *relatively transverse over `S`* (`AlgebraicGeometry.Scheme.SNCData.IsRelativeTransverse`)
if for every nonempty finite subset `J` of components, the partial intersection
`D_J = ⨆_{j ∈ J} D_j` is smooth over `S`, and near every point of `D_J` the morphisms `f` and
`D_J ⟶ S` are smooth of relative dimensions `n` and `m` with `n = m + #J` (so `D_J` is empty
where `#J` exceeds the local relative dimension). An ideal sheaf `D` is a *relative strict normal
crossings divisor* (`AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeStrictNormalCrossings`) if
`f` is smooth and `D` is the divisor `∏ D_i` of a global finite relatively transverse family
`C : X.SNCData`. Matching `IsStrictNormalCrossings`, this requires a single global finite
decomposition into components (bounding local branch counts by `Fintype.card C.ι`); on
non-quasi-compact schemes it is strictly stronger than being locally strict normal crossings.
The local chart characterization for a given finite family remains to be formalized.

Relative transversality is stable under smooth morphisms `Y ⟶ X` (replacing `f` by `Y ⟶ S`),
under arbitrary base change `S' ⟶ S` without flatness hypotheses, and under étale surjections on
the source. Any finite set of coordinate hyperplanes in finite-dimensional affine space forms a
model relatively strict normal crossings divisor over any base scheme `S`. The hyperplanes
`coordHyperplane` and the isomorphism `coordStratumIso` identifying their intersections with
smaller affine spaces come from `TauCeti.AlgebraicGeometry.AffineSpace.CoordinateHyperplane`.

Over a regular scheme `S`, relative strict normal crossings implies the absolute notion
`AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings`. Over a perfect field `k`, the
two notions coincide on regular schemes locally of finite type over `k`.

Allowing branches to cross themselves, an ideal sheaf `D` on `X` is a *relative normal crossings
divisor* over `f : X ⟶ S` (`AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeNormalCrossings`)
if it becomes relatively strict normal crossings after base change along some surjective étale
morphism `u : X' ⟶ X`. This notion is stable under smooth pullback on `X` and arbitrary base
change on `S`, satisfies étale descent and étale locality on quasi-compact support, implies the
absolute `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings` over a regular base, and
agrees with it over a perfect field.

## Main declarations

* `AlgebraicGeometry.AffineSpace.coordHyperplaneSNCData`: the family of hyperplanes indexed by
  a finite set of coordinates.
* `AlgebraicGeometry.AffineSpace.isRelativeStrictNormalCrossings_prod_coordHyperplane`: products of
  distinct coordinate hyperplanes are relatively strict normal crossings over `S`.
* `AlgebraicGeometry.Scheme.SNCData.IsRelativeTransverse`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeStrictNormalCrossings`, and
  `AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeNormalCrossings`: relative transversality,
  relative strict normal crossings, and relative normal crossings divisors over a base scheme.
* `AlgebraicGeometry.Scheme.IdealSheafData.isRelativeStrictNormalCrossings_sigma` and
  `isRelativeStrictNormalCrossings_sigma_iff`: finite disjoint unions of relative strict normal
  crossings divisors.
* `AlgebraicGeometry.Scheme.SNCData.IsRelativeTransverse.comap`, `.baseChange`, and
  `.of_etale_surjective`: stability and étale descent of relative transversality.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeNormalCrossings.comap`, `.baseChange`,
  `isRelativeNormalCrossings_iff_of_finite_family_of_etale`, and
  `isRelativeNormalCrossings_of_forall_exists_etale`: stability and étale descent of relative
  normal crossings.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeStrictNormalCrossings.isStrictNormalCrossings`,
  `isRelativeStrictNormalCrossings_iff_isStrictNormalCrossings_of_perfectField`,
  `IsRelativeNormalCrossings.isNormalCrossings`, and
  `isRelativeNormalCrossings_iff_isNormalCrossings_of_perfectField`.

## References

* [Stacks Project, Definition 41.21.1 (0BI9)](https://stacks.math.columbia.edu/tag/0BI9)
  for the absolute notion.
* [Stacks Project, Lemma 10.163.10 (07NF)](https://stacks.math.columbia.edu/tag/07NF)
  for ascent of regularity along smooth maps and
  [Lemma 10.106.3 (00NQ)](https://stacks.math.columbia.edu/tag/00NQ) for the absolute
  regular-parameter model.
* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20 (1992), §2,
  for the coordinate model underlying logarithmic forms.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Order Topology TopologicalSpace

universe u

/-! ### Relative transversality and relative strict normal crossings -/

namespace AlgebraicGeometry.Scheme

namespace SNCData

variable {X S : Scheme.{u}} (C : X.SNCData)

/-- A finite family of ideal sheaves `C` on `X` is *relatively transverse over `S`* along
`f : X ⟶ S` if every nonempty partial intersection `C.stratum J` is smooth over `S` and, near each
point of `C.stratum J`, `f` and `C.stratum J ⟶ S` are smooth of relative dimensions `n` and `m`
with `n = m + #J` (so `C.stratum J` is empty where `#J` exceeds the local relative dimension). -/
def IsRelativeTransverse (f : X ⟶ S) : Prop :=
  ∀ J : Finset C.ι, J.Nonempty → (C.stratum J).IsSmoothOfRelativeCodimension f J.card

/-- A family is relatively transverse exactly when each nonempty intersection is smooth over the
base of relative codimension given by the number of intersecting components. -/
theorem isRelativeTransverse_iff (f : X ⟶ S) :
    C.IsRelativeTransverse f ↔
      ∀ J : Finset C.ι, J.Nonempty → (C.stratum J).IsSmoothOfRelativeCodimension f J.card :=
  Iff.rfl

namespace IsRelativeTransverse

variable {C} {f : X ⟶ S}

/-- The partial intersections of a relatively transverse datum are smooth over the base. -/
theorem smooth_stratum (hC : C.IsRelativeTransverse f) {J : Finset C.ι} (hJ : J.Nonempty) :
    Smooth ((C.stratum J).subschemeι ≫ f) :=
  ((C.stratum J).isSmoothOfRelativeCodimension_iff f J.card |>.mp (hC J hJ)).1

/-- The components of a relatively transverse datum are smooth over the base. -/
theorem smooth_comp (hC : C.IsRelativeTransverse f) (i : C.ι) :
    Smooth ((C.comp i).subschemeι ≫ f) := by
  rw [← C.stratum_singleton i]
  exact hC.smooth_stratum (Finset.singleton_nonempty i)

/-- **A repeated component is empty.** If two distinct indices of a relatively transverse datum
carry the same ideal sheaf, its support is empty. -/
theorem support_eq_bot_of_comp_eq (hC : C.IsRelativeTransverse f) {i j : C.ι} (hij : i ≠ j)
    (h : C.comp i = C.comp j) : (C.comp i).support = ⊥ := by
  classical
  refine eq_bot_iff.mpr fun x hx ↦ (?_ : False).elim
  have hpair : C.stratum {i, j} = C.stratum {i} := by
    rw [stratum_pair, stratum_singleton, h, sup_idem]
  have hx₁ : x ∈ Set.range (C.stratum {i}).subschemeι := by
    rwa [IdealSheafData.range_subschemeι, stratum_singleton]
  obtain ⟨y₁, rfl⟩ := hx₁
  have h₁ := hC {i} (Finset.singleton_nonempty i)
  have h₂ : (C.stratum {i}).IsSmoothOfRelativeCodimension f ({i, j} : Finset C.ι).card :=
    hpair ▸ hC {i, j} (Finset.insert_nonempty i {j})
  rw [IdealSheafData.isSmoothOfRelativeCodimension_iff] at h₁ h₂
  obtain ⟨U₁, n₁, m₁, hyU₁, hn₁, hm₁, hdim₁⟩ := h₁.2 y₁
  obtain ⟨U₂, n₂, m₂, hyU₂, hn₂, hm₂, hdim₂⟩ := h₂.2 y₁
  have : Smooth (U₁.ι ≫ f) := SmoothOfRelativeDimension.smooth n₁ _
  have : Smooth (U₂.ι ≫ f) := SmoothOfRelativeDimension.smooth n₂ _
  have : Smooth ((((C.stratum {i}).subschemeι ⁻¹ᵁ U₁).ι) ≫ (C.stratum {i}).subschemeι ≫ f) :=
    SmoothOfRelativeDimension.smooth m₁ _
  have : Smooth ((((C.stratum {i}).subschemeι ⁻¹ᵁ U₂).ι) ≫ (C.stratum {i}).subschemeι ≫ f) :=
    SmoothOfRelativeDimension.smooth m₂ _
  have hn : n₁ = n₂ := f.relativeDimension_eq_of_mem (n₁ := n₁) (n₂ := n₂) hyU₁ hyU₂
  have hm : m₁ = m₂ :=
    ((C.stratum {i}).subschemeι ≫ f).relativeDimension_eq_of_mem (n₁ := m₁) (n₂ := m₂)
      ((C.stratum {i}).subschemeι.mem_preimage.mpr hyU₁)
      ((C.stratum {i}).subschemeι.mem_preimage.mpr hyU₂)
  rw [Finset.card_singleton] at hdim₁
  rw [Finset.card_pair hij] at hdim₂
  omega

/-- Over an étale morphism, every component of a relatively transverse family is empty. -/
theorem comp_eq_top_of_etale (hC : C.IsRelativeTransverse f) [Etale f] (i : C.ι) :
    C.comp i = ⊤ := by
  rw [← IdealSheafData.support_eq_bot_iff, eq_bot_iff]
  intro x hx
  have hx₁ : x ∈ Set.range (C.stratum {i}).subschemeι := by
    rwa [IdealSheafData.range_subschemeι, stratum_singleton]
  obtain ⟨y, rfl⟩ := hx₁
  have h := hC {i} (Finset.singleton_nonempty i)
  rw [IdealSheafData.isSmoothOfRelativeCodimension_iff] at h
  obtain ⟨U, n, m, hyU, hn, -, hnm⟩ := h.2 y
  have : Smooth (U.ι ≫ f) := SmoothOfRelativeDimension.smooth n _
  have hz : SmoothOfRelativeDimension 0 ((⊤ : X.Opens).ι ≫ f) :=
    IsZariskiLocalAtSource.comp (inferInstanceAs (SmoothOfRelativeDimension 0 f)) _
  have hn0 : n = 0 := f.relativeDimension_eq_of_mem (n₁ := n) (n₂ := 0) (V := ⊤) hyU (by simp)
  rw [Finset.card_singleton] at hnm
  omega

end IsRelativeTransverse

/-- A subfamily of a relatively transverse datum is relatively transverse. -/
theorem IsRelativeTransverse.restrict {C : X.SNCData} {f : X ⟶ S}
    (hC : C.IsRelativeTransverse f) (K : Finset C.ι) :
    (C.restrict K).IsRelativeTransverse f := by
  intro J hJ
  have h := hC (J.map (.subtype (· ∈ K))) hJ.map
  have hc : (J.map (.subtype (· ∈ K))).card = J.card := Finset.card_map _
  rw [hc] at h
  rwa [C.stratum_restrict K J]

/-- When `f` is smooth of fixed relative dimension `n`, relative transversality simplifies to every
nonempty partial intersection `C.stratum J` being smooth over `S`, with every point of
`C.stratum J` having an open neighbourhood on which `C.stratum J` is smooth of relative dimension
`m` satisfying `n = m + #J` (so in particular `C.stratum J` is empty whenever `#J > n`). -/
theorem isRelativeTransverse_iff_of_smoothOfRelativeDimension {C : X.SNCData} {f : X ⟶ S} (n : ℕ)
    [SmoothOfRelativeDimension n f] :
    C.IsRelativeTransverse f ↔
      ∀ J : Finset C.ι, J.Nonempty →
        Smooth ((C.stratum J).subschemeι ≫ f) ∧
        ∀ y : (C.stratum J).subscheme,
          ∃ (U : X.Opens) (m : ℕ),
            (C.stratum J).subschemeι y ∈ U ∧
            SmoothOfRelativeDimension m
              (((C.stratum J).subschemeι ⁻¹ᵁ U).ι ≫ (C.stratum J).subschemeι ≫ f) ∧
            n = m + J.card := by
  simp only [isRelativeTransverse_iff, IdealSheafData.isSmoothOfRelativeCodimension_iff]
  refine ⟨fun hC J hJ ↦ ⟨(hC J hJ).left, fun y ↦ ?_⟩, fun hC J hJ ↦ ⟨(hC J hJ).left, fun y ↦ ?_⟩⟩
  · obtain ⟨U, n', m, hyU, hn', hm, hnm⟩ := (hC J hJ).right y
    have ht : SmoothOfRelativeDimension n ((⊤ : X.Opens).ι ≫ f) :=
      IsZariskiLocalAtSource.comp ‹_› _
    have : Smooth (U.ι ≫ f) := SmoothOfRelativeDimension.smooth n' _
    have : Smooth ((⊤ : X.Opens).ι ≫ f) := SmoothOfRelativeDimension.smooth n _
    have hn : n' = n := f.relativeDimension_eq_of_mem (n₁ := n') (n₂ := n) (V := ⊤) hyU (by simp)
    exact ⟨U, m, hyU, hm, hn ▸ hnm⟩
  · obtain ⟨U, m, hyU, hm, hnm⟩ := (hC J hJ).right y
    have : SmoothOfRelativeDimension n (U.ι ≫ f) := IsZariskiLocalAtSource.comp ‹_› U.ι
    exact ⟨U, n, m, hyU, inferInstance, hm, hnm⟩

/-- **Relative transversality pulls back along smooth morphisms.** For any smooth `u : Y ⟶ X`,
the inverse image of a relatively transverse datum is relatively transverse over `S`. -/
theorem IsRelativeTransverse.comap {Y : Scheme.{u}} {C : X.SNCData} {f : X ⟶ S}
    (hC : C.IsRelativeTransverse f) (u : Y ⟶ X) [Smooth u] :
    (C.comap u).IsRelativeTransverse (u ≫ f) := by
  intro J hJ
  rw [C.stratum_comap u J]
  let I := C.stratum J
  let v := IdealSheafData.subschemeMap (I.comap u) I u (I.le_map_comap u)
  have hpb : IsPullback (I.comap u).subschemeι v u I.subschemeι :=
    I.isPullback_comap_subschemeι u
  have hv : Smooth v := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨hs, hdim⟩ := (IdealSheafData.isSmoothOfRelativeCodimension_iff _ _ _).mp (hC J hJ)
  apply (IdealSheafData.isSmoothOfRelativeCodimension_iff _ _ _).mpr
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [← Category.assoc _ u f, hpb.w, Category.assoc]
    infer_instance
  · obtain ⟨U, n₀, m₀, hyU, hn₀, hm₀, hnm₀⟩ := hdim (v y)
    have hxU : u ((I.comap u).subschemeι y) ∈ U := by
      rwa [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]
    obtain ⟨W, k, hyW, hk⟩ :=
      u.exists_smoothOfRelativeDimension_ι_comp_of_smooth ((I.comap u).subschemeι y)
    let W' := W ⊓ u ⁻¹ᵁ U
    have hW'U : W' ≤ u ⁻¹ᵁ U := inf_le_right
    have hk' : SmoothOfRelativeDimension k (W'.ι ≫ u) :=
      IsZariskiLocalAtSource.ι_comp_of_le hk inf_le_left
    have hu_res : SmoothOfRelativeDimension k (u.resLE U W' hW'U) :=
      (MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
        (P := @SmoothOfRelativeDimension k)).of_postcomp _ U.ι
        (inferInstanceAs (Mono U.ι)) ((u.resLE_comp_ι hW'U).symm ▸ hk')
    have hW'f : SmoothOfRelativeDimension (k + n₀) (W'.ι ≫ u ≫ f) := by
      rw [← Category.assoc W'.ι u f, ← u.resLE_comp_ι hW'U, Category.assoc]
      infer_instance
    refine ⟨W', k + n₀, k + m₀, ⟨hyW, hxU⟩, hW'f, ?_, by omega⟩
    let Z := (I.comap u).subschemeι ⁻¹ᵁ W'
    let Z₀ := I.subschemeι ⁻¹ᵁ U
    have hZ : Z ≤ v ⁻¹ᵁ Z₀ :=
      ((I.comap u).subschemeι.preimage_mono hW'U).trans
        (IdealSheafData.preimage_subschemeMap (I.le_map_comap u) U).ge
    have hv' : SmoothOfRelativeDimension k (v.resLE Z₀ Z hZ) :=
      MorphismProperty.of_isPullback (I.isPullback_resLE_subschemeMap u U W' hW'U hZ) hu_res
    have hcomp : v.resLE Z₀ Z hZ ≫ Z₀.ι ≫ I.subschemeι ≫ f =
        Z.ι ≫ (I.comap u).subschemeι ≫ u ≫ f := by
      rw [Scheme.Hom.resLE_comp_ι_assoc, ← Category.assoc v, ← hpb.w, Category.assoc]
    rw [← hcomp]
    infer_instance

/-- **Relative transversality is stable under arbitrary base change.** For any morphism
`g : S' ⟶ S`, the pullback of a relatively transverse datum on `X ⟶ S` to `X ×_S S' ⟶ S'` is
relatively transverse. -/
theorem IsRelativeTransverse.baseChange {S' : Scheme.{u}} {C : X.SNCData} {f : X ⟶ S}
    (hC : C.IsRelativeTransverse f) (g : S' ⟶ S) :
    (C.comap (pullback.fst f g)).IsRelativeTransverse (pullback.snd f g) := by
  intro J hJ
  rw [C.stratum_comap (pullback.fst f g) J]
  let p := pullback.fst f g
  let f' := pullback.snd f g
  let I := C.stratum J
  let v := IdealSheafData.subschemeMap (I.comap p) I p (I.le_map_comap p)
  have hpb_I : IsPullback (I.comap p).subschemeι v p I.subschemeι :=
    I.isPullback_comap_subschemeι p
  have hpb_S : IsPullback v ((I.comap p).subschemeι ≫ f') (I.subschemeι ≫ f) g :=
    hpb_I.flip.paste_vert (IsPullback.of_hasPullback f g)
  obtain ⟨hs, hdim⟩ := (IdealSheafData.isSmoothOfRelativeCodimension_iff _ _ _).mp (hC J hJ)
  apply (IdealSheafData.isSmoothOfRelativeCodimension_iff _ _ _).mpr
  refine ⟨MorphismProperty.of_isPullback hpb_S inferInstance, fun y ↦ ?_⟩
  obtain ⟨U, n, m, hyU, hn, hm, hnm⟩ := hdim (v y)
  have hyU' : (I.comap p).subschemeι y ∈ p ⁻¹ᵁ U := by
    rw [← (I.comap p).subschemeι.mem_preimage,
      ← IdealSheafData.preimage_subschemeMap (I.le_map_comap p) U, v.mem_preimage,
      I.subschemeι.mem_preimage]
    exact hyU
  refine ⟨p ⁻¹ᵁ U, n, m, hyU',
    MorphismProperty.of_isPullback (f.isPullback_pullback_fst_preimage U g) hn, ?_, hnm⟩
  let Z := (I.comap p).subschemeι ⁻¹ᵁ (p ⁻¹ᵁ U)
  let Z₀ := I.subschemeι ⁻¹ᵁ U
  have hZ : Z ≤ v ⁻¹ᵁ Z₀ :=
    (IdealSheafData.preimage_subschemeMap (I.le_map_comap p) U).ge
  have hpb_res : IsPullback ((I.comap p).subschemeι.resLE (p ⁻¹ᵁ U) Z le_rfl)
      (v.resLE Z₀ Z hZ) (p ∣_ U) (I.subschemeι.resLE U Z₀ le_rfl) := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict]
    exact I.isPullback_resLE_subschemeMap p U (p ⁻¹ᵁ U) le_rfl hZ
  have hpb_Z : IsPullback (v.resLE Z₀ Z hZ)
      (Z.ι ≫ (I.comap p).subschemeι ≫ f') (Z₀.ι ≫ I.subschemeι ≫ f) g := by
    have hleft : ((I.comap p).subschemeι.resLE (p ⁻¹ᵁ U) Z le_rfl) ≫ (p ⁻¹ᵁ U).ι ≫ f' =
        Z.ι ≫ (I.comap p).subschemeι ≫ f' :=
      Scheme.Hom.resLE_comp_ι_assoc _ _ _
    have hright : I.subschemeι.resLE U Z₀ le_rfl ≫ U.ι ≫ f = Z₀.ι ≫ I.subschemeι ≫ f :=
      Scheme.Hom.resLE_comp_ι_assoc _ _ _
    rw [← hleft, ← hright]
    exact hpb_res.flip.paste_vert (f.isPullback_pullback_fst_preimage U g)
  exact MorphismProperty.of_isPullback hpb_Z hm

/-- **Étale descent of relative transversality.** If `u : Y ⟶ X` is étale and surjective,
`f : X ⟶ S` is smooth, and `C.comap u` is relatively transverse over `S`, then `C` is relatively
transverse over `S`. -/
theorem IsRelativeTransverse.of_etale_surjective {Y : Scheme.{u}} {C : X.SNCData} {f : X ⟶ S}
    (u : Y ⟶ X) [Etale u] [Surjective u] [Smooth f]
    (hC : (C.comap u).IsRelativeTransverse (u ≫ f)) : C.IsRelativeTransverse f := by
  intro J hJ
  let I := C.stratum J
  let v := IdealSheafData.subschemeMap (I.comap u) I u (I.le_map_comap u)
  have hpb : IsPullback (I.comap u).subschemeι v u I.subschemeι :=
    I.isPullback_comap_subschemeι u
  have hv_et : Etale v := MorphismProperty.of_isPullback hpb inferInstance
  have hv_surj : Surjective v := MorphismProperty.of_isPullback hpb inferInstance
  have hI : (I.comap u).IsSmoothOfRelativeCodimension (u ≫ f) J.card :=
    C.stratum_comap u J ▸ hC J hJ
  obtain ⟨hs, hdim⟩ := (IdealSheafData.isSmoothOfRelativeCodimension_iff _ _ _).mp hI
  have hcomp : v ≫ I.subschemeι ≫ f = (I.comap u).subschemeι ≫ u ≫ f := by
    rw [← Category.assoc, ← hpb.w, Category.assoc]
  have hcomp_sm : Smooth (v ≫ I.subschemeι ≫ f) := hcomp ▸ hs
  have : LocallyOfFinitePresentation (I.subschemeι ≫ f) :=
    LocallyOfFinitePresentation.of_comp_surjective v (I.subschemeι ≫ f)
  have : Smooth (I.subschemeι ≫ f) := Smooth.of_comp_surjective v (I.subschemeι ≫ f)
  refine I.isSmoothOfRelativeCodimension_of_local_dimensions f
    fun y U₁ V₁ n₁ m₁ hyU₁ hyV₁ hn₁ hm₁ ↦ ?_
  obtain ⟨y', rfl⟩ := v.surjective y
  obtain ⟨W₂, n₂, m₂, hyW₂, hn₂, hm₂, hnm₂⟩ := hdim y'
  have hn : n₁ = n₂ := u.relativeDimension_eq_of_etale f hn₁ hn₂ hyW₂ (by
    rwa [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply])
  have hm : m₁ = m₂ := v.relativeDimension_eq_of_etale (I.subschemeι ≫ f)
    hm₁ (hcomp ▸ hm₂) (((I.comap u).subschemeι.mem_preimage).mpr hyW₂) hyV₁
  omega

end SNCData

namespace IdealSheafData

variable {X S : Scheme.{u}}

/-- An ideal sheaf `D` on `X` is a *relative strict normal crossings divisor* over `f : X ⟶ S` if
`f` is smooth and `D` is the product `∏ D_i` of a global finite relatively transverse family
`C : X.SNCData` over `S`.

In alignment with `IsStrictNormalCrossings`, this requires a single global finite decomposition
into components, globally bounding the number of branches by `Fintype.card C.ι`. On
non-quasi-compact schemes this is strictly stronger than being locally strict normal crossings;
the local chart characterization for a given finite family remains to be formalized. -/
def IsRelativeStrictNormalCrossings (D : X.IdealSheafData) (f : X ⟶ S) : Prop :=
  Smooth f ∧ ∃ C : X.SNCData, D = C.divisor ∧ C.IsRelativeTransverse f

/-- Unfolding characterization of `IsRelativeStrictNormalCrossings`: `f` is smooth and `D` is the
divisor of a global finite relatively transverse family `C : X.SNCData`. -/
theorem isRelativeStrictNormalCrossings_iff {D : X.IdealSheafData} (f : X ⟶ S) :
    D.IsRelativeStrictNormalCrossings f ↔
      Smooth f ∧ ∃ C : X.SNCData, D = C.divisor ∧ C.IsRelativeTransverse f :=
  Iff.rfl

theorem IsRelativeStrictNormalCrossings.smooth {D : X.IdealSheafData} {f : X ⟶ S}
    (hD : D.IsRelativeStrictNormalCrossings f) : Smooth f :=
  hD.left

/-- Over an étale morphism, the only relative strict normal crossings divisor is the empty
divisor. -/
theorem IsRelativeStrictNormalCrossings.eq_top_of_etale {D : X.IdealSheafData} {f : X ⟶ S}
    (hD : D.IsRelativeStrictNormalCrossings f) [Etale f] : D = ⊤ := by
  obtain ⟨-, C, rfl, hC⟩ := hD
  rw [SNCData.divisor_def]
  exact Finset.prod_eq_one fun i _ ↦ hC.comp_eq_top_of_etale i

/-- **The empty divisor is relatively strict normal crossings** along any smooth morphism. -/
theorem isRelativeStrictNormalCrossings_top (f : X ⟶ S) [Smooth f] :
    (⊤ : X.IdealSheafData).IsRelativeStrictNormalCrossings f :=
  ⟨‹_›, ⟨PEmpty, PEmpty.elim⟩, by simp [SNCData.divisor_def],
    fun J hJ ↦ (hJ.ne_empty (Subsingleton.elim _ _)).elim⟩

/-- **A smooth divisor of relative codimension one is relatively strict normal crossings.** -/
theorem isRelativeStrictNormalCrossings_of_smooth {D : X.IdealSheafData} (f : X ⟶ S) [Smooth f]
    (hD : D.IsSmoothOfRelativeCodimension f 1) : D.IsRelativeStrictNormalCrossings f := by
  let C : X.SNCData := ⟨PUnit, fun _ ↦ D⟩
  refine ⟨‹_›, C, by simp [C, SNCData.divisor_def], fun J hJ ↦ ?_⟩
  obtain ⟨⟨⟩, hJ⟩ := hJ
  obtain rfl : J = {PUnit.unit} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hJ, fun _ _ ↦ rfl⟩
  rw [C.stratum_singleton, Finset.card_singleton]
  exact hD

/-- **Relative strict normal crossings divisors pull back along smooth morphisms.** -/
theorem IsRelativeStrictNormalCrossings.comap {Y : Scheme.{u}} {D : X.IdealSheafData} {f : X ⟶ S}
    (hD : D.IsRelativeStrictNormalCrossings f) (u : Y ⟶ X) [Smooth u] :
    (D.comap u).IsRelativeStrictNormalCrossings (u ≫ f) := by
  have := hD.smooth
  obtain ⟨-, C, rfl, hC⟩ := hD
  exact ⟨inferInstance, C.comap u, (C.divisor_comap u).symm, hC.comap u⟩

/-- **Relative strict normal crossings divisors are stable under arbitrary base change.** -/
theorem IsRelativeStrictNormalCrossings.baseChange {S' : Scheme.{u}} {D : X.IdealSheafData}
    {f : X ⟶ S} (hD : D.IsRelativeStrictNormalCrossings f) (g : S' ⟶ S) :
    (D.comap (pullback.fst f g)).IsRelativeStrictNormalCrossings (pullback.snd f g) := by
  have := hD.smooth
  obtain ⟨-, C, rfl, hC⟩ := hD
  exact ⟨inferInstance, C.comap (pullback.fst f g), (C.divisor_comap _).symm, hC.baseChange g⟩

section Coproduct

private theorem smoothOfRelativeDimension_preimage_comp {Y Z : Scheme.{u}}
    (j : Y ⟶ Z) [IsOpenImmersion j] (U : Z.Opens) (h : Z ⟶ S) (d : ℕ)
    [SmoothOfRelativeDimension d (U.ι ≫ h)] :
    SmoothOfRelativeDimension d ((j ⁻¹ᵁ U).ι ≫ j ≫ h) := by
  have heq : (j ⁻¹ᵁ U).ι ≫ j ≫ h = (j.resLE U _ le_rfl) ≫ U.ι ≫ h := by
    rw [Scheme.Hom.resLE_comp_ι_assoc]
  have : IsOpenImmersion (j.resLE U _ le_rfl) :=
    MorphismProperty.of_isPullback (j.isPullback_resLE_of_eq U rfl).flip inferInstance
  rw [heq]
  simpa only [zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0 + d) ((j.resLE U _ le_rfl) ≫ U.ι ≫ h))

private theorem isRelativeTransverse_sigmaSNCData {ι : Type u} [Fintype ι] (X : ι → Scheme.{u})
    (C : ∀ i, (X i).SNCData) {f : (∐ X) ⟶ S} [Smooth f]
    (hC : ∀ i, (C i).IsRelativeTransverse (Sigma.ι X i ≫ f)) :
    (sigmaSNCData X C).IsRelativeTransverse f := by
  classical
  intro J hJ; dsimp only [sigmaSNCData] at J; obtain ⟨p₀, hp₀⟩ := hJ
  by_cases hmix : ∃ p ∈ J, p.1 ≠ p₀.1
  · have htop : (sigmaSNCData X C).stratum J = ⊤ :=
      ext_of_comap_openCover (sigmaOpenCover X) fun i ↦ by
        rw [comap_top]; by_cases hi : p₀.1 = i
        · exact comap_stratum_sigmaSNCData_of_ne X C (let ⟨p, hp, hpi⟩ := hmix; ⟨p, hp, hi ▸ hpi⟩)
        · exact comap_stratum_sigmaSNCData_of_ne X C ⟨p₀, hp₀, hi⟩
    have : IsEmpty ((sigmaSNCData X C).stratum J).subscheme := htop ▸ inferInstance
    refine (isSmoothOfRelativeCodimension_iff _ _ _).mpr ⟨?_, fun y ↦ IsEmpty.elim this y⟩
    have : SmoothOfRelativeDimension 0 (((sigmaSNCData X C).stratum J).subschemeι ≫ f) :=
      IsZariskiLocalAtSource.of_forall_exists_ι_comp fun y ↦ IsEmpty.elim this y
    infer_instance
  · push Not at hmix
    let J' := J.preimage (@Sigma.mk _ (fun j ↦ (C j).ι) p₀.1) sigma_mk_injective.injOn
    have hcard : J'.card = J.card := by
      rw [Finset.card_preimage, Finset.filter_true_of_mem]; simpa [Set.range_sigmaMk] using hmix
    have hcomap := comap_stratum_sigmaSNCData_of_all_eq X C p₀.1 hmix
    let I := (sigmaSNCData X C).stratum J; let I' := (C p₀.1).stratum J'
    let g := subschemeMap I' I (Sigma.ι X p₀.1) (le_map_iff_comap_le.mpr hcomap.le)
    have : IsIso g := I.isIso_subschemeMap_of_comap_eq _ hcomap
      (support_stratum_sigmaSNCData_subset_range X C hp₀)
    have hcomp : g ≫ I.subschemeι ≫ f = I'.subschemeι ≫ Sigma.ι X p₀.1 ≫ f := by
      rw [← Category.assoc, subschemeMap_subschemeι, Category.assoc]
    obtain ⟨_, hdim'⟩ := (isSmoothOfRelativeCodimension_iff _ _ _).mp
      (hC p₀.1 J' ⟨p₀.2, Finset.mem_preimage.mpr hp₀⟩)
    have : Smooth (I.subschemeι ≫ f) := by
      rw [show I.subschemeι ≫ f = inv g ≫ I'.subschemeι ≫ Sigma.ι X p₀.1 ≫ f by
        rw [← hcomp, IsIso.inv_hom_id_assoc]]; infer_instance
    refine I.isSmoothOfRelativeCodimension_of_local_dimensions f fun y U₁ V₁ n m hy₁ hy₂ _ _ ↦ ?_
    let y' := inv g y; have hy : g y' = y := by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; simp
    obtain ⟨U', n', m', hyU', hn', hm', hnm'⟩ := hdim' y'
    have := smoothOfRelativeDimension_preimage_comp (Sigma.ι X p₀.1) U₁ f n
    have := smoothOfRelativeDimension_preimage_comp g V₁ (I.subschemeι ≫ f) m; rw [hcomp] at this
    have h₁ : I'.subschemeι y' ∈ Sigma.ι X p₀.1 ⁻¹ᵁ U₁ := by
      rw [Scheme.Hom.mem_preimage, ← subschemeMap_apply_subschemeι
        (le_map_iff_comap_le.mpr hcomap.le), hy]; exact hy₁
    let f₀ := Sigma.ι X p₀.1 ≫ f
    have : Smooth (U'.ι ≫ f₀) := SmoothOfRelativeDimension.smooth n' _
    have : Smooth ((Sigma.ι X p₀.1 ⁻¹ᵁ U₁).ι ≫ f₀) := SmoothOfRelativeDimension.smooth n _
    have : Smooth ((I'.subschemeι ⁻¹ᵁ U').ι ≫ I'.subschemeι ≫ f₀) :=
      SmoothOfRelativeDimension.smooth m' _
    have : Smooth ((g ⁻¹ᵁ V₁).ι ≫ I'.subschemeι ≫ f₀) := SmoothOfRelativeDimension.smooth m _
    have := f₀.relativeDimension_eq_of_mem (n₁ := n) (n₂ := n') h₁ hyU'
    have := (I'.subschemeι ≫ f₀).relativeDimension_eq_of_mem (n₁ := m) (n₂ := m')
      (by rwa [Scheme.Hom.mem_preimage, hy]) (I'.subschemeι.mem_preimage.mpr hyU'); omega

/-- **Finite disjoint unions of relative strict normal crossings divisors are relatively strict
normal crossings.** -/
theorem isRelativeStrictNormalCrossings_sigma {ι : Type*} [Finite ι] (X : ι → Scheme.{u})
    {f : (∐ X) ⟶ S} {D : (∐ X).IdealSheafData}
    (hD : ∀ i, (D.comap (Sigma.ι X i)).IsRelativeStrictNormalCrossings (Sigma.ι X i ≫ f)) :
    D.IsRelativeStrictNormalCrossings f := by
  let e := equivShrink.{u} ι; let X' : Shrink.{u} ι → Scheme.{u} := X ∘ e.symm
  let iso : ∐ X' ≅ ∐ X := Sigma.reindex e.symm X
  have := Finite.of_equiv ι e; have : Fintype (Shrink.{u} ι) := Fintype.ofFinite _
  have hD' : ∀ j, ((D.comap iso.hom).comap (Sigma.ι X' j)).IsRelativeStrictNormalCrossings
      (Sigma.ι X' j ≫ iso.hom ≫ f) := fun j ↦ by
    have hι : Sigma.ι X' j ≫ iso.hom = Sigma.ι X (e.symm j) := Sigma.ι_reindex_hom _ _ _
    rw [← comap_comp, hι, ← Category.assoc, hι]; exact hD (e.symm j)
  have : IsZariskiLocalAtSource @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have hsm' : Smooth (iso.hom ≫ f) :=
    IsZariskiLocalAtSource.of_openCover (sigmaOpenCover X') fun j ↦ (hD' j).smooth
  simp only [isRelativeStrictNormalCrossings_iff] at hD'
  choose _ C hCdiv hCtrans using hD'
  have hSNC' : (D.comap iso.hom).IsRelativeStrictNormalCrossings (iso.hom ≫ f) :=
    ⟨hsm', sigmaSNCData X' C, ext_of_comap_openCover (sigmaOpenCover X') fun j ↦
      (hCdiv j).trans (comap_divisor_sigmaSNCData X' C j).symm,
      isRelativeTransverse_sigmaSNCData X' C hCtrans⟩
  simpa only [← comap_comp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, comap_id] using
    hSNC'.comap iso.inv

/-- **Finite disjoint unions characterize relative strict normal crossings divisors.** -/
theorem isRelativeStrictNormalCrossings_sigma_iff {ι : Type*} [Finite ι] (X : ι → Scheme.{u})
    {f : (∐ X) ⟶ S} {D : (∐ X).IdealSheafData} :
    D.IsRelativeStrictNormalCrossings f ↔
      ∀ i, (D.comap (Sigma.ι X i)).IsRelativeStrictNormalCrossings (Sigma.ι X i ≫ f) :=
  ⟨fun h i ↦ h.comap (Sigma.ι X i), isRelativeStrictNormalCrossings_sigma X⟩

end Coproduct

/-! ### Relative normal crossings divisors -/

/-- An ideal sheaf `D` on `X` is a *relative normal crossings divisor* over `f : X ⟶ S` if there
is a surjective étale morphism `u : X' ⟶ X` such that `D.comap u` is a relative strict normal
crossings divisor over `u ≫ f`. Unlike relative strict normal crossings, a component of `D` may
cross itself (for example, an irreducible nodal curve on a smooth surface). -/
def IsRelativeNormalCrossings (D : X.IdealSheafData) (f : X ⟶ S) : Prop :=
  ∃ (X' : Scheme.{u}) (u : X' ⟶ X),
    Etale u ∧ Surjective u ∧ (D.comap u).IsRelativeStrictNormalCrossings (u ≫ f)

theorem isRelativeNormalCrossings_iff {D : X.IdealSheafData} (f : X ⟶ S) :
    D.IsRelativeNormalCrossings f ↔
      ∃ (X' : Scheme.{u}) (u : X' ⟶ X),
        Etale u ∧ Surjective u ∧ (D.comap u).IsRelativeStrictNormalCrossings (u ≫ f) :=
  Iff.rfl

/-- **Every relative strict normal crossings divisor is relative normal crossings.** -/
theorem IsRelativeStrictNormalCrossings.isRelativeNormalCrossings {D : X.IdealSheafData}
    {f : X ⟶ S} (hD : D.IsRelativeStrictNormalCrossings f) : D.IsRelativeNormalCrossings f :=
  ⟨X, 𝟙 X, inferInstance, inferInstance, by simpa only [comap_id, Category.id_comp] using hD⟩

/-- **The empty divisor is relative normal crossings** along any smooth morphism. -/
@[simp]
theorem isRelativeNormalCrossings_top (f : X ⟶ S) [Smooth f] :
    (⊤ : X.IdealSheafData).IsRelativeNormalCrossings f :=
  (isRelativeStrictNormalCrossings_top f).isRelativeNormalCrossings

/-- The source morphism of a relative normal crossings divisor is smooth. -/
theorem IsRelativeNormalCrossings.smooth {D : X.IdealSheafData} {f : X ⟶ S}
    (hD : D.IsRelativeNormalCrossings f) : Smooth f := by
  obtain ⟨X', u, _, _, hSNC⟩ := hD
  have := hSNC.smooth; have := LocallyOfFinitePresentation.of_comp_surjective u f
  exact Smooth.of_comp_surjective u f

/-- Over an étale morphism, the only relative normal crossings divisor is the empty divisor. -/
theorem IsRelativeNormalCrossings.eq_top_of_etale {D : X.IdealSheafData} {f : X ⟶ S}
    (hD : D.IsRelativeNormalCrossings f) [Etale f] : D = ⊤ := by
  obtain ⟨X', u, _, _, hSNC⟩ := hD
  have htop : D.comap u = ⊤ := hSNC.eq_top_of_etale
  rw [← support_eq_bot_iff, eq_bot_iff]; intro x hx
  obtain ⟨x', rfl⟩ := u.surjective x
  have hx' : x' ∈ (D.comap u).support := (support_comap D u).symm ▸ hx
  rw [htop, support_top] at hx'; exact hx'.elim

/-- **Relative normal crossings divisors pull back along smooth morphisms** (in particular, along
étale morphisms and open immersions). -/
theorem IsRelativeNormalCrossings.comap {Y : Scheme.{u}} {D : X.IdealSheafData} {f : X ⟶ S}
    (hD : D.IsRelativeNormalCrossings f) (v : Y ⟶ X) [Smooth v] :
    (D.comap v).IsRelativeNormalCrossings (v ≫ f) := by
  obtain ⟨X', u, _, _, hSNC⟩ := hD
  refine ⟨pullback v u, pullback.fst v u, inferInstance, inferInstance, ?_⟩
  rw [← comap_comp, pullback.condition, comap_comp, ← Category.assoc, pullback.condition,
    Category.assoc]; exact hSNC.comap (pullback.snd v u)

/-- **Relative normal crossings divisors are stable under arbitrary base change** on the base
scheme, including arbitrary field extensions. -/
theorem IsRelativeNormalCrossings.baseChange {S' : Scheme.{u}} {D : X.IdealSheafData}
    {f : X ⟶ S} (hD : D.IsRelativeNormalCrossings f) (g : S' ⟶ S) :
    (D.comap (pullback.fst f g)).IsRelativeNormalCrossings (pullback.snd f g) := by
  obtain ⟨X', u, _, _, hSNC⟩ := hD
  let p := pullback.fst f g; let e := pullbackRightPullbackFstIso f g u
  have hpb := (hSNC.baseChange g).comap e.hom
  refine ⟨pullback u p, pullback.snd u p, inferInstance, inferInstance, ?_⟩
  rw [← comap_comp, pullbackRightPullbackFstIso_hom_fst f g u, ← comap_comp, pullback.condition,
    comap_comp, pullbackRightPullbackFstIso_hom_snd f g u] at hpb; exact hpb

section Cover

private theorem isRelativeNormalCrossings_of_finite_family_of_etale_of_union_range_eq_univ
    {ι : Type*} [Finite ι] {U : ι → Scheme.{u}} {f : X ⟶ S}
    (u : ∀ i, U i ⟶ X) [∀ i, Etale (u i)] (hcov : ⋃ i, Set.range (u i) = Set.univ)
    {D : X.IdealSheafData} (hD : ∀ i, (D.comap (u i)).IsRelativeNormalCrossings (u i ≫ f)) :
    D.IsRelativeNormalCrossings f := by
  simp only [isRelativeNormalCrossings_iff] at hD
  choose V g hgE hgS hgSNC using hD
  let q : (∐ V) ⟶ X := Sigma.desc fun i ↦ g i ≫ u i
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have hqS : Surjective q := Surjective.sigmaDesc_of_union_range_eq_univ <| by
    simpa only [fun i ↦ range_eq_range_of_surjective _ _ (g i) rfl] using hcov
  refine ⟨∐ V, q, IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance, hqS,
    isRelativeStrictNormalCrossings_sigma V fun i ↦ ?_⟩
  rw [← comap_comp, Sigma.ι_comp_desc, comap_comp, ← Category.assoc, Sigma.ι_comp_desc,
    Category.assoc]; exact hgSNC i

/-- A finite family of étale morphisms whose images cover the support detects relative normal
crossings divisors. -/
theorem isRelativeNormalCrossings_of_finite_family_of_etale {ι : Type*} [Finite ι]
    {U : ι → Scheme.{u}} {f : X ⟶ S} [Smooth f] (u : ∀ i, U i ⟶ X) [∀ i, Etale (u i)]
    {D : X.IdealSheafData} (hcov : (D.support : Set X) ⊆ ⋃ i, Set.range (u i))
    (hD : ∀ i, (D.comap (u i)).IsRelativeNormalCrossings (u i ≫ f)) :
    D.IsRelativeNormalCrossings f := by
  let W : X.Opens := D.support.compl
  let g : ∀ i : Option ι, i.elim W.toScheme U ⟶ X | none => W.ι | some i => u i
  have : ∀ i, Etale (g i) := fun
    | none => (inferInstance : Etale W.ι) | some i => ‹∀ i, Etale (u i)› i
  refine isRelativeNormalCrossings_of_finite_family_of_etale_of_union_range_eq_univ g ?_ ?_
  · apply Set.eq_univ_of_univ_subset
    rw [Set.iUnion_option, show Set.range (g none) = (D.support : Set X)ᶜ from W.range_ι,
      ← Set.compl_union_self (D.support : Set X)]
    exact Set.union_subset_union_right (D.support : Set X)ᶜ hcov
  · rintro (_ | i)
    · change (D.comap W.ι).IsRelativeNormalCrossings (W.ι ≫ f)
      rw [(D.comap_eq_top_iff W.ι).mpr W.ι_preimage_self]; exact isRelativeNormalCrossings_top _
    · exact hD i

/-- A divisor on a smooth `S`-scheme is relative normal crossings iff its inverse image along each
member of a finite étale family covering its support is relative normal crossings. -/
theorem isRelativeNormalCrossings_iff_of_finite_family_of_etale {ι : Type*} [Finite ι]
    {U : ι → Scheme.{u}} {f : X ⟶ S} [Smooth f] (u : ∀ i, U i ⟶ X) [∀ i, Etale (u i)]
    {D : X.IdealSheafData} (hcov : (D.support : Set X) ⊆ ⋃ i, Set.range (u i)) :
    D.IsRelativeNormalCrossings f ↔ ∀ i, (D.comap (u i)).IsRelativeNormalCrossings (u i ≫ f) :=
  ⟨fun h i ↦ h.comap (u i), isRelativeNormalCrossings_of_finite_family_of_etale u hcov⟩

/-- Relative normal crossings descends along an étale morphism whose image contains the support. -/
theorem IsRelativeNormalCrossings.of_etale_of_support_subset_range {Y : Scheme.{u}}
    {D : Y.IdealSheafData} {f : Y ⟶ S} [Smooth f] (u : X ⟶ Y) [Etale u]
    (hcov : (D.support : Set Y) ⊆ Set.range u)
    (hD : (D.comap u).IsRelativeNormalCrossings (u ≫ f)) : D.IsRelativeNormalCrossings f :=
  isRelativeNormalCrossings_of_finite_family_of_etale (fun _ : Unit ↦ u)
    (fun _ hx ↦ Set.mem_iUnion.mpr ⟨(), hcov hx⟩) (fun _ ↦ hD)

/-- Relative normal crossings can be checked after pullback along an étale morphism whose image
contains the support. -/
theorem isRelativeNormalCrossings_comap_iff_of_etale_of_support_subset_range {Y : Scheme.{u}}
    {D : Y.IdealSheafData} {f : Y ⟶ S} [Smooth f] (u : X ⟶ Y) [Etale u]
    (hcov : (D.support : Set Y) ⊆ Set.range u) :
    (D.comap u).IsRelativeNormalCrossings (u ≫ f) ↔ D.IsRelativeNormalCrossings f :=
  ⟨IsRelativeNormalCrossings.of_etale_of_support_subset_range u hcov, fun h ↦ h.comap u⟩

/-- An ideal sheaf with quasi-compact support on a smooth `S`-scheme is relative normal crossings
if it is étale locally relative normal crossings around each point of its support. -/
theorem isRelativeNormalCrossings_of_forall_exists_etale {D : X.IdealSheafData} {f : X ⟶ S}
    [Smooth f] (hcomp : IsCompact (D.support : Set X))
    (hD : ∀ x : D.support, ∃ (U : Scheme.{u}) (u : U ⟶ X),
      Etale u ∧ (x : X) ∈ Set.range u ∧ (D.comap u).IsRelativeNormalCrossings (u ≫ f)) :
    D.IsRelativeNormalCrossings f := by
  choose U u huE hxu huNC using hD
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun x ↦ Set.range (u x))
    (fun x ↦ (u x).isOpenMap.isOpen_range) fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxu ⟨x, hx⟩⟩
  refine isRelativeNormalCrossings_of_finite_family_of_etale (ι := s) (fun i ↦ u i.val)
    (fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyx⟩) fun i ↦ huNC i.val

end Cover

end IdealSheafData

end AlgebraicGeometry.Scheme

/-! ### Coordinate hyperplanes are relatively strict normal crossings -/

namespace AlgebraicGeometry.AffineSpace

/-- The family of coordinate hyperplanes indexed by a finite set of coordinates `K`.
Its index type reduces to the subtype of coordinates in `K`. -/
noncomputable abbrev coordHyperplaneSNCData (S : Scheme.{u}) {σ : Type u} (K : Finset σ) :
    (𝔸(σ; S)).SNCData where
  ι := K
  comp i := coordHyperplane S i

/-- The component at an index is the hyperplane of the corresponding coordinate. -/
@[simp]
theorem coordHyperplaneSNCData_comp (S : Scheme.{u}) {σ : Type u} (K : Finset σ) (i : K) :
    (coordHyperplaneSNCData S K).comp i = coordHyperplane S i.val :=
  (rfl)

/-- A stratum of the coordinate hyperplane family is the intersection of the selected
coordinate hyperplanes. -/
@[simp]
theorem coordHyperplaneSNCData_stratum (S : Scheme.{u}) {σ : Type u} (K : Finset σ)
    (J : Finset K) :
    (coordHyperplaneSNCData S K).stratum J =
      ⨆ i ∈ J.map (.subtype (· ∈ K)), coordHyperplane S i := by
  classical
  rw [Scheme.SNCData.stratum_def, Finset.map_eq_image, Finset.iSup_finset_image]
  simp only [Function.Embedding.subtype_apply]

/-- Any finite set of coordinate hyperplanes in finite-dimensional affine space is relatively
transverse over the base. -/
theorem isRelativeTransverse_coordHyperplaneSNCData (S : Scheme.{u}) {σ : Type u} [Finite σ]
    (K : Finset σ) : (coordHyperplaneSNCData S K).IsRelativeTransverse (𝔸(σ; S) ↘ S) := by
  classical
  let := Fintype.ofFinite σ
  have : SmoothOfRelativeDimension (Fintype.card σ) (𝔸(σ; S) ↘ S) :=
    AffineSpace.smoothOfRelativeDimension_of_card_eq S (Nat.card_eq_fintype_card (α := σ))
  rw [Scheme.SNCData.isRelativeTransverse_iff_of_smoothOfRelativeDimension (Fintype.card σ)]
  intro J _
  let J' := J.map (Function.Embedding.subtype (· ∈ K))
  have hstr := coordHyperplaneSNCData_stratum S K J
  have hcard : J'.card = J.card := Finset.card_map _
  have hle : J.card ≤ Fintype.card σ := hcard ▸ Finset.card_le_univ J'
  have hsm : SmoothOfRelativeDimension (Fintype.card σ - J.card)
      (((coordHyperplaneSNCData S K).stratum J).subschemeι ≫ 𝔸(σ; S) ↘ S) := by
    rw [hstr, ← hcard]
    exact smoothOfRelativeDimension_coordStratum S J'
  refine ⟨SmoothOfRelativeDimension.smooth (Fintype.card σ - J.card) _, fun y ↦ ?_⟩
  exact ⟨⊤, Fintype.card σ - J.card, by simp, IsZariskiLocalAtSource.comp hsm
    (((coordHyperplaneSNCData S K).stratum J).subschemeι ⁻¹ᵁ ⊤).ι, by omega⟩

/-- A product of distinct coordinate hyperplanes in finite-dimensional affine space is relatively
strict normal crossings over the base. -/
theorem isRelativeStrictNormalCrossings_prod_coordHyperplane (S : Scheme.{u}) {σ : Type u}
    [Finite σ] (K : Finset σ) :
    (∏ i ∈ K, coordHyperplane S i).IsRelativeStrictNormalCrossings (𝔸(σ; S) ↘ S) := by
  refine ⟨inferInstance, coordHyperplaneSNCData S K, ?_,
    isRelativeTransverse_coordHyperplaneSNCData S K⟩
  rw [Scheme.SNCData.divisor_def, ← Finset.prod_coe_sort]

end AlgebraicGeometry.AffineSpace

/-! ### Comparison with absolute strict normal crossings -/

namespace AlgebraicGeometry.Scheme

open TauCeti TauCeti.AlgebraicGeometry

namespace SNCData

variable {X S : Scheme.{u}}

/-- **Relative transversality implies absolute transversality** when the base scheme `S` is
regular. -/
theorem IsRelativeTransverse.isTransverse {C : X.SNCData} {f : X ⟶ S}
    [TauCeti.AlgebraicGeometry.IsRegular S] (hC : C.IsRelativeTransverse f) :
    C.IsTransverse := by
  rw [SNCData.isTransverse_iff]
  intro J hJ
  have hsm := hC.smooth_stratum hJ
  refine ⟨IsRegular.of_smooth ((C.stratum J).subschemeι ≫ f), fun y ↦ ?_⟩
  have h := hC J hJ
  rw [IdealSheafData.isSmoothOfRelativeCodimension_iff] at h
  obtain ⟨U, n, m, hyU, hn, hm, hnm⟩ := h.2 y
  let ιU := (C.stratum J).subschemeι.resLE U ((C.stratum J).subschemeι ⁻¹ᵁ U) le_rfl
  have hpbU : IsPullback ιU ((C.stratum J).subschemeι ⁻¹ᵁ U).ι U.ι (C.stratum J).subschemeι :=
    (C.stratum J).subschemeι.isPullback_resLE_of_eq U rfl
  have : IsClosedImmersion ιU := MorphismProperty.of_isPullback hpbU.flip inferInstance
  have hcomp : ιU ≫ U.ι ≫ f =
      ((C.stratum J).subschemeι ⁻¹ᵁ U).ι ≫ (C.stratum J).subschemeι ≫ f := by
    simp [ιU, Scheme.Hom.resLE_comp_ι_assoc]
  have : SmoothOfRelativeDimension m (ιU ≫ U.ι ≫ f) := hcomp ▸ hm
  let y' : ((C.stratum J).subschemeι ⁻¹ᵁ U).toScheme := ⟨y, hyU⟩
  have hcoh := ιU.coheight_eq_add_of_smoothOfRelativeDimension (U.ι ≫ f) hnm y'
  have hy_eq : U.ι (ιU y') = (C.stratum J).subschemeι y := by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply,
      Scheme.Opens.ι_apply]
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, ← hy_eq,
    coheight_eq_of_isOpenImmersion U.ι, hcoh,
    ← coheight_eq_of_isOpenImmersion ((C.stratum J).subschemeι ⁻¹ᵁ U).ι (x := y'),
    Scheme.Opens.ι_apply]
  -- The underlying point of `y'` is `y`.
  rfl

end SNCData

namespace IdealSheafData

variable {X S : Scheme.{u}}

/-- The source of a relative strict normal crossings divisor over a regular scheme is regular. -/
theorem IsRelativeStrictNormalCrossings.isRegular {D : X.IdealSheafData} {f : X ⟶ S}
    [TauCeti.AlgebraicGeometry.IsRegular S] (hD : D.IsRelativeStrictNormalCrossings f) :
    TauCeti.AlgebraicGeometry.IsRegular X :=
  have := hD.smooth
  IsRegular.of_smooth f

/-- **Relative strict normal crossings implies absolute strict normal crossings** when the base
scheme is regular. -/
theorem IsRelativeStrictNormalCrossings.isStrictNormalCrossings {D : X.IdealSheafData}
    {f : X ⟶ S} [TauCeti.AlgebraicGeometry.IsRegular S]
    (hD : D.IsRelativeStrictNormalCrossings f) : D.IsStrictNormalCrossings := by
  have := hD.isRegular
  obtain ⟨-, C, rfl, hC⟩ := hD
  exact IdealSheafData.isStrictNormalCrossings_iff.mpr
    ⟨C, rfl, fun x _ ↦ inferInstance, hC.isTransverse⟩

/-- The source of a relative normal crossings divisor over a regular scheme is regular. -/
theorem IsRelativeNormalCrossings.isRegular {D : X.IdealSheafData} {f : X ⟶ S}
    [TauCeti.AlgebraicGeometry.IsRegular S] (hD : D.IsRelativeNormalCrossings f) :
    TauCeti.AlgebraicGeometry.IsRegular X := have := hD.smooth; IsRegular.of_smooth f

/-- **Relative normal crossings implies absolute normal crossings** when the base scheme is
regular. -/
theorem IsRelativeNormalCrossings.isNormalCrossings {D : X.IdealSheafData}
    {f : X ⟶ S} [TauCeti.AlgebraicGeometry.IsRegular S]
    (hD : D.IsRelativeNormalCrossings f) : D.IsNormalCrossings := by
  obtain ⟨X', u, _, _, hSNC⟩ := hD
  exact isNormalCrossings_iff.mpr
    ⟨X', u, inferInstance, inferInstance, hSNC.isStrictNormalCrossings⟩

end IdealSheafData

section PerfectField

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f]

/-- Over a perfect field, a family on a regular scheme locally of finite type is relatively
transverse if and only if it is absolutely transverse. -/
theorem SNCData.isRelativeTransverse_iff_isTransverse_of_perfectField [PerfectField k]
    (C : X.SNCData) [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] :
    C.IsRelativeTransverse f ↔ C.IsTransverse := by
  refine ⟨fun hC ↦ ?_, fun hC J hJ ↦ ?_⟩
  · have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have : TauCeti.AlgebraicGeometry.IsRegular X := ⟨‹_›⟩
    exact hC.isTransverse
  · have hf : Smooth f := f.smooth_of_isRegularLocalRing_stalk
    have := hC.isRegular hJ
    have hj : Smooth ((C.stratum J).subschemeι ≫ f) :=
      ((C.stratum J).subschemeι ≫ f).smooth_of_isRegularLocalRing_stalk
    exact (C.stratum J).isSmoothOfRelativeCodimension_of_local_dimensions f
      fun y _ _ n m hyU₁ hyV₁ _ _ ↦
        (C.stratum J).subschemeι.relativeDimension_eq_add_of_ringKrullDim_stalk_eq_add f y
          (n := n) (m := m) hyU₁ hyV₁ (((SNCData.isTransverse_iff C).mp hC J hJ).right y)

/-- **Over a perfect field, relative and absolute strict normal crossings coincide** on regular
schemes locally of finite type. -/
theorem IdealSheafData.isRelativeStrictNormalCrossings_iff_isStrictNormalCrossings_of_perfectField
    [PerfectField k] (D : X.IdealSheafData)
    [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] :
    D.IsRelativeStrictNormalCrossings f ↔ D.IsStrictNormalCrossings := by
  refine ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩
  · have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    exact hD.isStrictNormalCrossings
  · obtain ⟨C, rfl, -, hC⟩ := IdealSheafData.isStrictNormalCrossings_iff.mp hD
    exact ⟨f.smooth_of_isRegularLocalRing_stalk, C, rfl,
      (C.isRelativeTransverse_iff_isTransverse_of_perfectField f).mpr hC⟩

/-- **Over a perfect field, relative and absolute normal crossings coincide** on regular schemes
locally of finite type. -/
theorem IdealSheafData.isRelativeNormalCrossings_iff_isNormalCrossings_of_perfectField
    [PerfectField k] (D : X.IdealSheafData)
    [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] :
    D.IsRelativeNormalCrossings f ↔ D.IsNormalCrossings := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine ⟨fun hD ↦ hD.isNormalCrossings, fun hD ↦ ?_⟩
  obtain ⟨X', u, _, _, hSNC⟩ := IdealSheafData.isNormalCrossings_iff.mp hD
  have : Smooth f := f.smooth_of_isRegularLocalRing_stalk; have : Smooth (u ≫ f) := inferInstance
  have := TauCeti.AlgebraicGeometry.IsRegular.of_smooth (u ≫ f)
  exact ⟨X', u, inferInstance, inferInstance,
    (isRelativeStrictNormalCrossings_iff_isStrictNormalCrossings_of_perfectField (u ≫ f)
      (D.comap u)).mpr hSNC⟩

end PerfectField

end AlgebraicGeometry.Scheme
