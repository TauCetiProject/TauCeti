/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.CoordinateHyperplane
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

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
non-quasi-compact schemes it is strictly stronger than being locally strict normal crossings, and
local chart equivalences apply to a given finite family `C : X.SNCData`.

Relative transversality is stable under smooth morphisms `Y ⟶ X` (replacing `f` by `Y ⟶ S`),
under arbitrary base change `S' ⟶ S` without flatness hypotheses, and under étale surjections on
the source. Any finite set of coordinate hyperplanes in finite-dimensional affine space forms a
model relatively strict normal crossings divisor over any base scheme `S`.

Over a regular scheme `S`, relative strict normal crossings implies the absolute notion
`AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings`. Over a perfect field `k`, the
two notions coincide on regular schemes locally of finite type over `k`.

## Main declarations

* `AlgebraicGeometry.AffineSpace.coordHyperplane`,
  `AlgebraicGeometry.AffineSpace.coordHyperplaneSNCData`: coordinate hyperplanes on affine space
  over a scheme `S`, with `coordStratumIso` identifying their partial intersections with smaller
  affine spaces over `S`.
* `AlgebraicGeometry.AffineSpace.isRelativeStrictNormalCrossings_prod_coordHyperplane`: products of
  distinct coordinate hyperplanes are relatively strict normal crossings over `S`.
* `AlgebraicGeometry.Scheme.SNCData.IsRelativeTransverse` and
  `AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeStrictNormalCrossings`: relative
  transversality and relative strict normal crossings divisors over a base scheme.
* `AlgebraicGeometry.Scheme.SNCData.IsRelativeTransverse.comap`, `.baseChange`, and
  `.of_etale_surjective`: stability and étale descent of relative transversality.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeStrictNormalCrossings.isStrictNormalCrossings`
  and `isRelativeStrictNormalCrossings_iff_isStrictNormalCrossings_of_perfectField`.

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
  ∀ J : Finset C.ι, J.Nonempty →
    Smooth ((C.stratum J).subschemeι ≫ f) ∧
    ∀ y : (C.stratum J).subscheme,
      ∃ (U : X.Opens) (n m : ℕ),
        (C.stratum J).subschemeι y ∈ U ∧
        SmoothOfRelativeDimension n (U.ι ≫ f) ∧
        SmoothOfRelativeDimension m
          (((C.stratum J).subschemeι ⁻¹ᵁ U).ι ≫ (C.stratum J).subschemeι ≫ f) ∧
        n = m + J.card

theorem isRelativeTransverse_iff (f : X ⟶ S) :
    C.IsRelativeTransverse f ↔
      ∀ J : Finset C.ι, J.Nonempty →
        Smooth ((C.stratum J).subschemeι ≫ f) ∧
        ∀ y : (C.stratum J).subscheme,
          ∃ (U : X.Opens) (n m : ℕ),
            (C.stratum J).subschemeι y ∈ U ∧
            SmoothOfRelativeDimension n (U.ι ≫ f) ∧
            SmoothOfRelativeDimension m
              (((C.stratum J).subschemeι ⁻¹ᵁ U).ι ≫ (C.stratum J).subschemeι ≫ f) ∧
            n = m + J.card :=
  Iff.rfl

namespace IsRelativeTransverse

variable {C} {f : X ⟶ S}

/-- The partial intersections of a relatively transverse datum are smooth over the base. -/
theorem smooth_stratum (hC : C.IsRelativeTransverse f) {J : Finset C.ι} (hJ : J.Nonempty) :
    Smooth ((C.stratum J).subschemeι ≫ f) :=
  (hC J hJ).left

private theorem stratum_transverse_of_eq {X S : Scheme.{u}} {f : X ⟶ S}
    {I₁ I₂ : X.IdealSheafData} (h : I₁ = I₂) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (hI : Smooth (I₁.subschemeι ≫ f) ∧
      ∀ y : I₁.subscheme, ∃ (U : X.Opens) (n m : ℕ), I₁.subschemeι y ∈ U ∧
        SmoothOfRelativeDimension n (U.ι ≫ f) ∧
        SmoothOfRelativeDimension m ((I₁.subschemeι ⁻¹ᵁ U).ι ≫ I₁.subschemeι ≫ f) ∧
        n = m + k₁) :
    Smooth (I₂.subschemeι ≫ f) ∧
      ∀ y : I₂.subscheme, ∃ (U : X.Opens) (n m : ℕ), I₂.subschemeι y ∈ U ∧
        SmoothOfRelativeDimension n (U.ι ≫ f) ∧
        SmoothOfRelativeDimension m ((I₂.subschemeι ⁻¹ᵁ U).ι ≫ I₂.subschemeι ≫ f) ∧
        n = m + k₂ := by
  subst h hk
  exact hI

/-- The components of a relatively transverse datum are smooth over the base. -/
theorem smooth_comp (hC : C.IsRelativeTransverse f) (i : C.ι) :
    Smooth ((C.comp i).subschemeι ≫ f) :=
  (stratum_transverse_of_eq (C.stratum_singleton i) rfl
    (hC {i} (Finset.singleton_nonempty i))).left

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
  obtain ⟨U₁, n₁, m₁, hyU₁, hn₁, hm₁, hdim₁⟩ := (hC {i} (Finset.singleton_nonempty i)).right y₁
  obtain ⟨U₂, n₂, m₂, hyU₂, hn₂, hm₂, hdim₂⟩ :=
    (stratum_transverse_of_eq hpair rfl (hC {i, j} (Finset.insert_nonempty i {j}))).right y₁
  let U := U₁ ⊓ U₂
  have hyU : (C.stratum {i}).subschemeι y₁ ∈ U := ⟨hyU₁, hyU₂⟩
  have : Nonempty U := ⟨⟨_, hyU⟩⟩
  have hn1' : SmoothOfRelativeDimension n₁ (U.ι ≫ f) :=
    f.smoothOfRelativeDimension_ι_comp_of_le inf_le_left hn₁
  have hn2' : SmoothOfRelativeDimension n₂ (U.ι ≫ f) :=
    f.smoothOfRelativeDimension_ι_comp_of_le inf_le_right hn₂
  have hn : n₁ = n₂ := TauCeti.AlgebraicGeometry.PureRelativeDimension.unique (U.ι ≫ f)
  let V := (C.stratum {i}).subschemeι ⁻¹ᵁ U
  have : Nonempty V := ⟨⟨y₁, hyU⟩⟩
  have hm1' : SmoothOfRelativeDimension m₁ (V.ι ≫ (C.stratum {i}).subschemeι ≫ f) :=
    ((C.stratum {i}).subschemeι ≫ f).smoothOfRelativeDimension_ι_comp_of_le
      (Scheme.Hom.preimage_mono _ inf_le_left) hm₁
  have hm2' : SmoothOfRelativeDimension m₂ (V.ι ≫ (C.stratum {i}).subschemeι ≫ f) :=
    ((C.stratum {i}).subschemeι ≫ f).smoothOfRelativeDimension_ι_comp_of_le
      (Scheme.Hom.preimage_mono _ inf_le_right) hm₂
  have hm : m₁ = m₂ :=
    TauCeti.AlgebraicGeometry.PureRelativeDimension.unique (V.ι ≫ (C.stratum {i}).subschemeι ≫ f)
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
  obtain ⟨U, n, m, hyU, hn, -, hnm⟩ := (hC {i} (Finset.singleton_nonempty i)).right y
  have : Nonempty U := ⟨⟨_, hyU⟩⟩
  have : SmoothOfRelativeDimension 0 (U.ι ≫ f) :=
    IsZariskiLocalAtSource.comp (inferInstanceAs (SmoothOfRelativeDimension 0 f)) _
  have hn0 : n = 0 := TauCeti.AlgebraicGeometry.PureRelativeDimension.unique (U.ι ≫ f)
  rw [Finset.card_singleton] at hnm
  omega

end IsRelativeTransverse

/-- A subfamily of a relatively transverse datum is relatively transverse. -/
theorem IsRelativeTransverse.restrict {C : X.SNCData} {f : X ⟶ S}
    (hC : C.IsRelativeTransverse f) (K : Finset C.ι) :
    (C.restrict K).IsRelativeTransverse f := fun J hJ ↦
  stratum_transverse_of_eq (C.stratum_restrict K J).symm (Finset.card_map _)
    (hC (J.map (.subtype (· ∈ K))) hJ.map)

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
  refine ⟨fun hC J hJ ↦ ⟨(hC J hJ).left, fun y ↦ ?_⟩, fun hC J hJ ↦ ⟨(hC J hJ).left, fun y ↦ ?_⟩⟩
  · obtain ⟨U, n', m, hyU, hn', hm, hnm⟩ := (hC J hJ).right y
    have : Nonempty U := ⟨⟨_, hyU⟩⟩
    have : SmoothOfRelativeDimension n (U.ι ≫ f) := IsZariskiLocalAtSource.comp ‹_› U.ι
    have hn : n' = n := TauCeti.AlgebraicGeometry.PureRelativeDimension.unique (U.ι ≫ f)
    exact ⟨U, m, hyU, hm, hn ▸ hnm⟩
  · obtain ⟨U, m, hyU, hm, hnm⟩ := (hC J hJ).right y
    have : SmoothOfRelativeDimension n (U.ι ≫ f) := IsZariskiLocalAtSource.comp ‹_› U.ι
    exact ⟨U, n, m, hyU, inferInstance, hm, hnm⟩

private theorem exists_smoothOfRelativeDimension_opens {X S : Scheme.{u}}
    (I : X.IdealSheafData) (f : X ⟶ S) [Smooth f] [Smooth (I.subschemeι ≫ f)] {k : ℕ}
    (y : I.subscheme)
    (hdim : ∀ (U₁ : X.Opens) (V₁ : I.subscheme.Opens) (n m : ℕ),
      I.subschemeι y ∈ U₁ → y ∈ V₁ →
      SmoothOfRelativeDimension n (U₁.ι ≫ f) →
      SmoothOfRelativeDimension m (V₁.ι ≫ I.subschemeι ≫ f) → n = m + k) :
    ∃ (U : X.Opens) (n m : ℕ),
      I.subschemeι y ∈ U ∧
      SmoothOfRelativeDimension n (U.ι ≫ f) ∧
      SmoothOfRelativeDimension m ((I.subschemeι ⁻¹ᵁ U).ι ≫ I.subschemeι ≫ f) ∧
      n = m + k := by
  obtain ⟨U₁, n, hyU₁, hn⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth (I.subschemeι y)
  obtain ⟨V₁, m, hyV₁, hm⟩ :=
    (I.subschemeι ≫ f).exists_smoothOfRelativeDimension_ι_comp_of_smooth y
  obtain ⟨U₂s, hU₂o, hU₂pre⟩ := I.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp V₁.isOpen
  let U₂ : X.Opens := ⟨U₂s, hU₂o⟩
  have hyU₂ : I.subschemeι y ∈ U₂ := (Set.ext_iff.mp hU₂pre y).mpr hyV₁
  refine ⟨U₁ ⊓ U₂, n, m, ⟨hyU₁, hyU₂⟩, ?_, ?_, hdim U₁ V₁ n m hyU₁ hyV₁ hn hm⟩
  · exact f.smoothOfRelativeDimension_ι_comp_of_le inf_le_left hn
  · have hle : I.subschemeι ⁻¹ᵁ (U₁ ⊓ U₂) ≤ V₁ := fun z hz ↦ (Set.ext_iff.mp hU₂pre z).mp hz.right
    exact (I.subschemeι ≫ f).smoothOfRelativeDimension_ι_comp_of_le hle hm

/-- **Relative transversality pulls back along smooth morphisms.** For any smooth `u : Y ⟶ X`,
the inverse image of a relatively transverse datum is relatively transverse over `S`. -/
theorem IsRelativeTransverse.comap {Y : Scheme.{u}} {C : X.SNCData} {f : X ⟶ S}
    (hC : C.IsRelativeTransverse f) (u : Y ⟶ X) [Smooth u] :
    (C.comap u).IsRelativeTransverse (u ≫ f) := by
  intro J hJ
  refine stratum_transverse_of_eq (C.stratum_comap u J).symm rfl ?_
  let I := C.stratum J
  let v := IdealSheafData.subschemeMap (I.comap u) I u (I.le_map_comap u)
  have hpb : IsPullback (I.comap u).subschemeι v u I.subschemeι :=
    I.isPullback_comap_subschemeι u
  have hv : Smooth v := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨hs, hdim⟩ := hC J hJ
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
      u.smoothOfRelativeDimension_ι_comp_of_le inf_le_left hk
    have hu_res := u.smoothOfRelativeDimension_resLE_of_ι_comp U W' hW'U hk'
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
      MorphismProperty.of_isPullback (I.isPullback_resLE_subschemeMap u U W' hW'U) hu_res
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
  refine stratum_transverse_of_eq (C.stratum_comap (pullback.fst f g) J).symm rfl ?_
  let p := pullback.fst f g
  let f' := pullback.snd f g
  let I := C.stratum J
  let v := IdealSheafData.subschemeMap (I.comap p) I p (I.le_map_comap p)
  have hpb_I : IsPullback (I.comap p).subschemeι v p I.subschemeι :=
    I.isPullback_comap_subschemeι p
  have hpb_S : IsPullback v ((I.comap p).subschemeι ≫ f') (I.subschemeι ≫ f) g :=
    hpb_I.flip.paste_vert (IsPullback.of_hasPullback f g)
  obtain ⟨hs, hdim⟩ := hC J hJ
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
    exact I.isPullback_resLE_subschemeMap p U (p ⁻¹ᵁ U) le_rfl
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
  obtain ⟨hs, hdim⟩ := stratum_transverse_of_eq (C.stratum_comap u J) rfl (hC J hJ)
  have hcomp : v ≫ I.subschemeι ≫ f = (I.comap u).subschemeι ≫ u ≫ f := by
    rw [← Category.assoc, ← hpb.w, Category.assoc]
  have hcomp_sm : Smooth (v ≫ I.subschemeι ≫ f) := hcomp ▸ hs
  have : LocallyOfFinitePresentation (I.subschemeι ≫ f) :=
    LocallyOfFinitePresentation.of_comp_surjective v (I.subschemeι ≫ f)
  have : Smooth (I.subschemeι ≫ f) := Smooth.of_comp_surjective v (I.subschemeι ≫ f)
  refine ⟨‹_›, fun y ↦ exists_smoothOfRelativeDimension_opens I f y
      fun U₁ V₁ n₁ m₁ hyU₁ hyV₁ hn₁ hm₁ ↦ ?_⟩
  obtain ⟨y', rfl⟩ := v.surjective y
  obtain ⟨W₂, n₂, m₂, hyW₂, hn₂, hm₂, hnm₂⟩ := hdim y'
  have hn : n₁ = n₂ := u.smoothOfRelativeDimension_eq_of_etale f hn₁ hn₂ hyW₂ (by
    rwa [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply])
  have hm : m₁ = m₂ := v.smoothOfRelativeDimension_eq_of_etale (I.subschemeι ≫ f)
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
local coordinate-hyperplane chart equivalences apply to a given finite family `C : X.SNCData`. -/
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
    [Smooth (D.subschemeι ≫ f)]
    (hdim : ∀ y : D.subscheme, ∃ (U : X.Opens) (n m : ℕ), D.subschemeι y ∈ U ∧
      SmoothOfRelativeDimension n (U.ι ≫ f) ∧
      SmoothOfRelativeDimension m ((D.subschemeι ⁻¹ᵁ U).ι ≫ D.subschemeι ≫ f) ∧ n = m + 1) :
    D.IsRelativeStrictNormalCrossings f := by
  refine ⟨‹_›, ⟨PUnit, fun _ ↦ D⟩, by simp [SNCData.divisor_def], fun J hJ ↦ ?_⟩
  obtain ⟨⟨⟩, hJ⟩ := hJ
  obtain rfl : J = {PUnit.unit} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hJ, fun _ _ ↦ rfl⟩
  exact SNCData.IsRelativeTransverse.stratum_transverse_of_eq
    ((⟨PUnit, fun _ ↦ D⟩ : X.SNCData).stratum_singleton PUnit.unit).symm
    (Finset.card_singleton _).symm ⟨inferInstance, hdim⟩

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

end IdealSheafData

end AlgebraicGeometry.Scheme

/-! ### Coordinate hyperplanes are relatively strict normal crossings -/

namespace AlgebraicGeometry.AffineSpace

/-- The family of coordinate hyperplanes indexed by a finite set of coordinates. -/
noncomputable def coordHyperplaneSNCData (S : Scheme.{u}) {σ : Type u} (K : Finset σ) :
    (𝔸(σ; S)).SNCData where
  ι := K
  comp i := coordHyperplane S i

/-- Identify the indices of the coordinate hyperplane family with the selected coordinates. -/
noncomputable def coordHyperplaneSNCDataIndexEquiv (S : Scheme.{u}) {σ : Type u} (K : Finset σ) :
    (coordHyperplaneSNCData S K).ι ≃ K :=
  Equiv.refl _

/-- The component at an index is the hyperplane of the corresponding coordinate. -/
@[simp]
theorem coordHyperplaneSNCData_comp (S : Scheme.{u}) {σ : Type u} (K : Finset σ)
    (i : (coordHyperplaneSNCData S K).ι) :
    (coordHyperplaneSNCData S K).comp i =
      coordHyperplane S (coordHyperplaneSNCDataIndexEquiv S K i).val :=
  (rfl)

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
  let e := (coordHyperplaneSNCDataIndexEquiv S K).toEmbedding.trans
    (Function.Embedding.subtype (· ∈ K))
  let J' := J.map e
  have hstr : (coordHyperplaneSNCData S K).stratum J = ⨆ i ∈ J', coordHyperplane S i := by
    dsimp only [J']
    rw [Scheme.SNCData.stratum_def, Finset.map_eq_image, Finset.iSup_finset_image]
    simp only [coordHyperplaneSNCData_comp, e, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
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
  exact (Fintype.prod_equiv (coordHyperplaneSNCDataIndexEquiv S K) _ _
    (coordHyperplaneSNCData_comp S K)).symm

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
  obtain ⟨U, n, m, hyU, hn, hm, hnm⟩ := (hC J hJ).right y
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
    refine ⟨hj, fun y ↦ SNCData.exists_smoothOfRelativeDimension_opens (C.stratum J) f y
      fun _ _ _ _ hyU₁ hyV₁ hn hm ↦
        (C.stratum J).subschemeι.smoothOfRelativeDimension_eq_add_of_stalk f y
          hyU₁ hyV₁ hn hm (((SNCData.isTransverse_iff C).mp hC J hJ).right y)⟩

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

end PerfectField

end AlgebraicGeometry.Scheme
