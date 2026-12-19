/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.RationalCurves
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.FlatBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import Mathlib.AlgebraicGeometry.Fiber
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Reduced

/-!
# Hilbert families from pencils of sections

Two sections of a line bundle define a section of the external tensor product of that bundle
with the degree-one twist over the parameter line. The two homogeneous coordinates give its
coefficients. On a smooth proper geometrically integral curve, independent sections give a
finite locally free Hilbert family of degree equal to the Euler degree of the line bundle.
Its coordinate fibers are the zero schemes of the two sections. A morphism from a representing
Hilbert scheme to an abelian variety gives equal composites at every pair of rational parameters
by `projectiveLine.homEquiv_symm_map_comp_eq`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

namespace InvertibleSheaf

section CommRing

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))
local notation "p" => (projectiveLine k ↘ Spec (CommRingCat.of k))
local notation "Y" => Limits.pullback p f
local notation "p₁" => (pullback.fst p f)
local notation "p₂" => (pullback.snd p f)

local notation "𝒯" => (projectiveLine.twistingLineBundleOne k)
local notation "F₂" => (Scheme.Modules.pullback p₂)
local notation "F₁" => (Scheme.Modules.pullback p₁)

/-- The line bundle over the pencil, the tensor product of the pullback of the curve's
line bundle with the pullback of the degree-one twist from the parameter line. -/
def pencilLineBundle (L : InvertibleSheaf X) : InvertibleSheaf Y :=
  (pullback p₂).obj L ⊗ (pullback p₁).obj 𝒯

/-- The underlying sheaf is the tensor product of the two pulled-back sheaves. -/
theorem pencilLineBundle_obj (L : InvertibleSheaf X) :
    (pencilLineBundle k L).obj = (F₂).obj L.obj ⊗ (F₁).obj (𝒯).obj :=
  (rfl)

/-- The universal section `∑ i, sᵢ ⊗ xᵢ` of `pr₂^* L ⊗ pr₁^* 𝒪(1)`, pairing the
`i`th section with the `i`th homogeneous coordinate. -/
def pencilSection (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) :
    Γ((pencilLineBundle k L).obj, ⊤) :=
  ∑ i : Fin 2,
    tmulRight _ (Scheme.Hom.pullbackSectionsLE p₁ _ ⊤ ⊤ (by simp)
      (projectiveLine.coordinateSection k i)) (Scheme.Hom.pullbackSectionsLE p₂ _ ⊤ ⊤
        (by simp) (s i))

/-- In the tensor product model of the pencil bundle, the pencil section is the sum of
the paired sections and coordinates. -/
theorem pencilSection_def (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) :
    (eqToHom (pencilLineBundle_obj k L)).app ⊤ (pencilSection k L s) =
      ∑ i : Fin 2, tmulRight _ (Scheme.Hom.pullbackSectionsLE p₁ _ ⊤ ⊤ (by simp)
        (projectiveLine.coordinateSection k i))
        (Scheme.Hom.pullbackSectionsLE p₂ _ ⊤ ⊤ (by simp) (s i)) :=
  (rfl)

/-- The tensor comparison carries the pulled-back pencil to the corresponding sum of products
of pulled-back sections. -/
theorem δ_app_pullbackSections_pencilSection {Z : Scheme.{u}} (g : Z ⟶ Y)
    (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) :
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g)
      ((F₂).obj L.obj) ((F₁).obj (𝒯).obj)).app (g ⁻¹ᵁ ⊤)
        (g.pullbackSections _ ⊤
          ((eqToHom (pencilLineBundle_obj k L)).app ⊤ (pencilSection k L s))) =
      ∑ i : Fin 2,
        tmulRight _ (g.pullbackSections ((F₁).obj (𝒯).obj) ⊤
          (Scheme.Hom.pullbackSectionsLE p₁ _ ⊤ ⊤ (by simp) (projectiveLine.coordinateSection k i)))
          (g.pullbackSections ((F₂).obj L.obj) ⊤
            (Scheme.Hom.pullbackSectionsLE p₂ _ ⊤ ⊤ (by simp) (s i))) := by
  rw [pencilSection_def]
  rw [map_sum]
  simp only [← Hom.appₗ_apply, map_sum]
  simp only [Hom.appₗ_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e := Scheme.Hom.pullbackSectionsLE p₁ _ ⊤ ⊤ (by simp)
    (projectiveLine.coordinateSection k i)
  let t := Scheme.Hom.pullbackSectionsLE p₂ _ ⊤ ⊤ (by simp) (s i)
  -- Expose the section abbreviations before applying the pullback tensor comparison.
  change (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g)
    ((F₂).obj L.obj) ((F₁).obj (𝒯).obj)).app (g ⁻¹ᵁ ⊤)
    (g.pullbackSections (((F₂).obj L.obj) ⊗ ((F₁).obj (𝒯).obj)) ⊤
    (tmulRight ((F₂).obj L.obj) e t)) = _
  rw [← g.pullbackSectionsLE_self _ ⊤, g.δ_app_pullbackSectionsLE_tmulRight]
  exact congrArg₂ (fun a b ↦ tmulRight _ a b)
    (g.pullbackSectionsLE_self _ ⊤ e) (g.pullbackSectionsLE_self _ ⊤ t)

private def pencilPullbackIso {Z T : Scheme.{u}} (L : InvertibleSheaf X)
    {g : Z ⟶ Y} {q : Z ⟶ T} {a : T ⟶ projectiveLine k} {v : Z ⟶ X}
    (h₁ : CommSq g q p₁ a) (h₂ : g ≫ p₂ = v) :
    (Scheme.Modules.pullback g).obj (pencilLineBundle k L).obj ≅
      (Scheme.Modules.pullback v).obj L.obj ⊗
        (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback a).obj (𝒯).obj) :=
  let δ := Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) ((F₂).obj L.obj)
    ((F₁).obj (𝒯).obj)
  @asIso Z.Modules _ _ _ δ (Scheme.Modules.isIso_pullback_δ g _ _) ≪≫
    (((Scheme.Modules.pullbackComp g p₂).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr h₂).app L.obj) ⊗ᵢ
      (pullbackCompIsoOfCommSq h₁).app (𝒯).obj)

private theorem pencilPullbackIso_hom_app {Z T : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤))
    {g : Z ⟶ Y} {q : Z ⟶ T} {a : T ⟶ projectiveLine k} {v : Z ⟶ X}
    (h₁ : CommSq g q p₁ a) (h₂ : g ≫ p₂ = v) :
    (pencilPullbackIso k L h₁ h₂).hom.app ⊤
        (g.pullbackSections _ ⊤ (pencilSection k L s)) =
      ∑ i : Fin 2, tmulRight ((Scheme.Modules.pullback v).obj L.obj)
        (q.pullbackSections _ ⊤ (a.pullbackSections _ ⊤ (projectiveLine.coordinateSection k i)))
        (v.pullbackSections L.obj ⊤ (s i)) := by
  let e := (Scheme.Modules.pullbackComp g p₂).app L.obj ≪≫
    (Scheme.Modules.pullbackCongr h₂).app L.obj
  let d := (pullbackCompIsoOfCommSq h₁).app (𝒯).obj
  let ψ := e.hom ⊗ₘ d.hom
  have hae (i : Fin 2) : e.inv.app ⊤ (v.pullbackSections L.obj ⊤ (s i)) =
      g.pullbackSections _ ⊤ (Scheme.Hom.pullbackSections p₂ L.obj ⊤ (s i)) := by
    exact Scheme.Hom.pullbackSections_comp_of_eq p₂ L.obj g h₂ (s i)
  -- Evaluating the composite isomorphism first applies the pullback tensor comparison.
  change ψ.app ⊤ ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g)
    ((F₂).obj L.obj) ((F₁).obj (𝒯).obj)).app (g ⁻¹ᵁ ⊤)
      (g.pullbackSections _ ⊤
        ((eqToHom (pencilLineBundle_obj k L)).app ⊤ (pencilSection k L s)))) = _
  rw [δ_app_pullbackSections_pencilSection k g L s]
  simp only [Scheme.Hom.pullbackSectionsLE_top]
  let t (i : Fin 2) : Γ((Scheme.Modules.pullback g).obj ((F₁).obj (𝒯).obj), ⊤) :=
    g.pullbackSections ((F₁).obj (𝒯).obj) ⊤
      (Scheme.Hom.pullbackSections p₁ (𝒯).obj ⊤ (projectiveLine.coordinateSection k i))
  let r (i : Fin 2) : Γ((Scheme.Modules.pullback g).obj ((F₂).obj L.obj), ⊤) :=
    g.pullbackSections ((F₂).obj L.obj) ⊤ (Scheme.Hom.pullbackSections p₂ L.obj ⊤ (s i))
  let z (i : Fin 2) : Γ(((Scheme.Modules.pullback g).obj ((F₂).obj L.obj)) ⊗
      ((Scheme.Modules.pullback g).obj ((F₁).obj (𝒯).obj)), ⊤) :=
    tmulRight _ (t i) (r i)
  -- Write the summands as global sections before applying the module morphism's sum law.
  change ψ.app ⊤ (∑ i, z i) = _
  simp only [← Hom.appₗ_apply, map_sum]
  simp only [Hom.appₗ_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- The tensor comparison acts on the two factors through their projection comparisons.
  change (((Scheme.Modules.pullback v).obj L.obj) ◁ d.hom).app ⊤
    ((e.hom ▷ (Scheme.Modules.pullback g).obj ((F₁).obj (𝒯).obj)).app ⊤
      (tmulRight _ (t i) (r i))) = _
  rw [whiskerRight_app_tmulRight, whiskerLeft_app_tmulRight]
  have hd : d.hom.app ⊤ (t i) =
      q.pullbackSections _ ⊤ (a.pullbackSections _ ⊤ (projectiveLine.coordinateSection k i)) :=
    pullbackCompIsoOfCommSq_hom_app_pullbackSections h₁ (𝒯).obj
      (projectiveLine.coordinateSection k i)
  have he : e.hom.app ⊤ (r i) = v.pullbackSections L.obj ⊤ (s i) := by
    -- Express the local summand through the inverse comparison before cancelling the isomorphism.
    rw [show r i = e.inv.app ⊤ (v.pullbackSections L.obj ⊤ (s i)) from (hae i).symm]
    exact CategoryTheory.Iso.modules_inv_hom_id_app_apply e _ _
  exact congrArg₂ (fun t r ↦ tmulRight ((Scheme.Modules.pullback v).obj L.obj) t r) hd he

/-- The ideal sheaf cut out by the universal section of the pencil. -/
def pencilIdeal (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) :
    (Limits.pullback p f).IdealSheafData :=
  (pencilLineBundle k L).zeroIdealSheaf (pencilSection k L s)

/-- The pencil ideal is the zero ideal of the universal section. -/
theorem pencilIdeal_def (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) :
    pencilIdeal k L s = (pencilLineBundle k L).zeroIdealSheaf (pencilSection k L s) :=
  (rfl)

end CommRing

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))
local notation "p" => (projectiveLine k ↘ Spec (CommRingCat.of k))
local notation "p₁" => (pullback.fst p f)
local notation "p₂" => (pullback.snd p f)
local notation "𝒯" => (projectiveLine.twistingLineBundleOne k)

private theorem exists_chartOriginBaseChangeSection_pullbackSections_pencilSection
    (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤)) (i : Fin 2) :
    let g := projectiveLine.chartOriginBaseChangeSection (X := X) k i
    ∃ c : ((pullback g).obj (pencilLineBundle k L)).obj ≅ L.obj,
      c.hom.app ⊤ (g.pullbackSections _ ⊤ (pencilSection k L s)) = s i := by
  intro g
  let a := projectiveLine.polynomialPoint k (RingHom.id k) i 0
  have h₁ : CommSq g f p₁ a := ⟨projectiveLine.chartOriginBaseChangeSection_fst k i⟩
  have h₂ : g ≫ p₂ = 𝟙 X := projectiveLine.chartOriginBaseChangeSection_snd k i
  let K₀ := (InvertibleSheaf.pullback a).obj 𝒯
  let K := (InvertibleSheaf.pullback f).obj K₀
  let F := (Scheme.Modules.pullback (𝟙 X)).obj L.obj
  let t₀ : Γ(K₀.obj, ⊤) := a.pullbackSections (𝒯).obj ⊤ (projectiveLine.coordinateSection k i)
  let t : Γ(K.obj, ⊤) := Scheme.Hom.pullbackSections f K₀.obj ⊤ t₀
  have ht₀ : t₀ ≠ 0 := fun hz ↦
    (projectiveLine.polynomialPoint_zero_pullbackSections_coordinateSection_eq_zero_iff
      k i i).mp hz rfl
  have : SheafOfModules.isInvertible (Spec (.of k)) K₀.obj := K₀.property
  have : SheafOfModules.isInvertible X K.obj := K.property
  have ht : ⊤ ≤ K.obj.nonvanishingLocus t :=
    (Scheme.Hom.nonvanishingLocus_pullbackSections_eq_top_of_ne_zero_of_field
      f (F := K₀.obj) ht₀).ge
  let e := pencilPullbackIso k L h₁ h₂
  let b := tensorWithSectionIsoOfNonvanishing F t ht
  have he : e.hom.app ⊤ (g.pullbackSections _ ⊤ (pencilSection k L s)) =
      b.hom.app ⊤ (Scheme.Hom.pullbackSections (𝟙 X) L.obj ⊤ (s i)) := by
    -- Evaluate the tensor comparison before specializing the sum to its surviving term.
    rw [show e.hom.app ⊤ (g.pullbackSections _ ⊤ (pencilSection k L s)) = _ from
      pencilPullbackIso_hom_app k L s h₁ h₂, Finset.sum_eq_single i]
    · let r := Scheme.Hom.pullbackSections (𝟙 X) L.obj ⊤ (s i)
      have hb : b.hom = tensorWithSection F t :=
        tensorWithSectionIsoOfNonvanishing_hom F t ht
      exact ((congrArg (fun m : F ⟶ F ⊗ K.obj ↦ m.app ⊤ r) hb).trans
        (tensorWithSection_app_top F t r)).symm
    · intro j _ hji
      have hj : a.pullbackSections (𝒯).obj ⊤ (projectiveLine.coordinateSection k j) = 0 :=
        (projectiveLine.polynomialPoint_zero_pullbackSections_coordinateSection_eq_zero_iff
          k i j).mpr hji.symm
      let q := Scheme.Hom.pullbackSections f K₀.obj ⊤
      let r : Γ(F, ⊤) := Scheme.Hom.pullbackSections (𝟙 X) L.obj ⊤ (s j)
      have hz := (congrArg q hj).trans (map_zero q)
      exact (congrArg (fun u : Γ(K.obj, ⊤) ↦ tmulRight F u r) hz).trans (tmulRight_zero F r)
    · simp
  refine ⟨e ≪≫ b.symm ≪≫ (Scheme.Modules.pullbackId X).app L.obj, ?_⟩
  -- The surviving section spans the pulled-back twisting line, and the curve projection is
  -- the identity.
  change ((Scheme.Modules.pullbackId X).hom.app L.obj).app ⊤
    (b.inv.app ⊤ (e.hom.app ⊤ (g.pullbackSections _ ⊤ (pencilSection k L s)))) = _
  rw [he, CategoryTheory.Iso.modules_hom_inv_id_app_apply b ⊤
    (Scheme.Hom.pullbackSections (𝟙 X) L.obj ⊤ (s i))]
  exact Scheme.Hom.pullbackSections_id L.obj ⊤ (s i)

/-- The zero scheme of the pencil specializes at the `i`th coordinate fiber to the zero scheme of
the `i`th section. -/
@[simp]
theorem pencilIdeal_comap_chartOriginBaseChangeSection (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤)) (i : Fin 2) :
    (pencilIdeal k L s).comap (projectiveLine.chartOriginBaseChangeSection (X := X) k i) =
      L.zeroIdealSheaf (s i) := by
  rw [pencilIdeal_def]
  let g := projectiveLine.chartOriginBaseChangeSection (X := X) k i
  obtain ⟨c, hc⟩ := exists_chartOriginBaseChangeSection_pullbackSections_pencilSection k L s i
  calc
    _ = ((pullback g).obj (pencilLineBundle k L)).zeroIdealSheaf
        (g.pullbackSections _ ⊤ (pencilSection k L s)) :=
      ((pencilLineBundle k L).zeroIdealSheaf_pullbackSections g _).symm
    _ = L.zeroIdealSheaf (c.hom.app ⊤ (g.pullbackSections _ ⊤ (pencilSection k L s))) :=
      (((pullback g).obj (pencilLineBundle k L)).zeroIdealSheaf_hom_app c _).symm
    _ = L.zeroIdealSheaf (s i) := congrArg L.zeroIdealSheaf hc

end InvertibleSheaf

namespace InvertibleSheaf

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Z : Scheme.{u}} [X.Over (Spec (.of k))] [Z.Over (Spec (.of K))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))
local notation "p" => (projectiveLine k ↘ Spec (CommRingCat.of k))
local notation "Y" => Limits.pullback p f
local notation "q" => (Z ↘ Spec (CommRingCat.of K))
local notation "𝒯" => (projectiveLine.twistingLineBundleOne k)

/-- The pullback of the pencil section to a field-valued parameter fibre is nonzero when
the two original sections are linearly independent. -/
theorem pullbackSections_pencilSection_ne_zero [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {s : Fin 2 → Γ(L.obj, ⊤)} (hs : LinearIndependent k s)
    {a : Spec (.of K) ⟶ projectiveLine k} {v : Z ⟶ X} {g : Z ⟶ Y}
    (h₁ : CommSq g q (pullback.fst p f) a) (h₂ : g ≫ pullback.snd p f = v)
    (h : IsPullback v q f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    g.pullbackSections _ ⊤ (pencilSection k L s) ≠ 0 := by
  let P := (Scheme.Modules.pullback a).obj (𝒯).obj
  let F := (Scheme.Modules.pullback v).obj L.obj
  have hP := ((InvertibleSheaf.pullback a).obj 𝒯).property
  rw [InvertibleSheaf.pullback_obj_obj] at hP
  have : SheafOfModules.isInvertible (Spec (.of K)) P := hP
  have hQ := ((InvertibleSheaf.pullback q).obj ((InvertibleSheaf.pullback a).obj 𝒯)).property
  rw [InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj] at hQ
  have : SheafOfModules.isInvertible Z ((Scheme.Modules.pullback q).obj P) := hQ
  obtain ⟨t₀, c, hi, hci, hc⟩ :=
    projectiveLine.exists_pullbackSections_coordinateSection_eq_smul k a
  -- Pull back the generator given by the coordinate trivialization.
  let t := Scheme.Hom.pullbackSectionsLE q P ⊤ ⊤ (Scheme.Hom.preimage_top q).ge t₀
  have ht : ⊤ ≤ ((Scheme.Modules.pullback q).obj P).nonvanishingLocus t := by
    dsimp only [t]
    rw [Scheme.Hom.pullbackSectionsLE_top]
    exact (Scheme.Hom.nonvanishingLocus_pullbackSections_eq_top_of_ne_zero_of_field
      q (F := P) hi).ge
  have hcoeff (j : Fin 2) : Scheme.Hom.pullbackSectionsLE q P ⊤ ⊤ (Scheme.Hom.preimage_top q).ge
      (a.pullbackSections (𝒯).obj ⊤ (projectiveLine.coordinateSection k j)) = c j • t := by
    rw [hc j]
    exact pullbackSectionsLE_ΓSpecIso_inv_smul (Z := Z) P (c j) t₀
  let w : Fin 2 → Γ(F, ⊤) := fun j ↦ v.pullbackSections L.obj ⊤ (s j)
  have hLI : LinearIndependent K w := by
    simpa only [w, v.pullbackSectionsLE_top] using
      v.linearIndependent_pullbackSections_of_isPullback L.obj h hs
  have htinj : Function.Injective (tmulRight F t) := by
    intro x y hxy
    apply (bijective_tensorWithSection_app F t ht).injective
    exact (tensorWithSection_app_top F t x).trans
      (hxy.trans (tensorWithSection_app_top F t y).symm)
  intro hz
  apply sum_tmulRight_ne_zero_of_linearIndependent hLI t htinj hci
  have hsum := pencilPullbackIso_hom_app k L s h₁ h₂
  have hs₀ := hsum.symm.trans (congrArg ((pencilPullbackIso k L h₁ h₂).hom.app ⊤) hz)
  have hs₀' := hs₀.trans (map_zero ((pencilPullbackIso k L h₁ h₂).hom.app ⊤).hom)
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hs₀'
  exact congrArg (fun u ↦ tmulRight F u (v.pullbackSections L.obj ⊤ (s j)))
    ((hcoeff j).symm.trans (Scheme.Hom.pullbackSectionsLE_top q P _))

end InvertibleSheaf

namespace InvertibleSheaf

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))
local notation "p" => (projectiveLine k ↘ Spec (CommRingCat.of k))
local notation "π" => (pullback.fst p f)

/-- A pencil of linearly independent sections gives a nonzero section on every
scheme-theoretic fibre over the parameter line. -/
theorem pullbackSections_pencilSection_fiber_ne_zero [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {s : Fin 2 → Γ(L.obj, ⊤)} (hs : LinearIndependent k s)
    (x : projectiveLine k) :
    (Scheme.Hom.fiberι π x).pullbackSections _ ⊤ (pencilSection k L s) ≠ 0 := by
  let a := (projectiveLine k).fromSpecResidueField x
  let g := Scheme.Hom.fiberι π x
  let q := Scheme.Hom.fiberToSpecResidueField π x
  let : (Scheme.Hom.fiber π x).Over (Spec ((projectiveLine k).residueField x)) :=
    Scheme.Hom.fiberOverSpecResidueField π x
  have h₁ : IsPullback g q π a := IsPullback.of_hasPullback π a
  exact L.pullbackSections_pencilSection_ne_zero (K := (projectiveLine k).residueField x)
    (Z := Scheme.Hom.fiber π x) (a := a) (g := g) hs h₁.toCommSq rfl
    (Scheme.Hom.isPullback_fiber_pullback_fst_over_spec f x)

/-- The zero scheme of the pencil is an effective Cartier divisor on each integral fibre. -/
theorem isEffectiveCartier_comap_fiberι_pencilIdeal [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {s : Fin 2 → Γ(L.obj, ⊤)} (hs : LinearIndependent k s)
    (x : projectiveLine k) [IsIntegral (Scheme.Hom.fiber π x)] :
    ((pencilIdeal k L s).comap (Scheme.Hom.fiberι π x)).IsEffectiveCartier := by
  rw [pencilIdeal_def, ← InvertibleSheaf.zeroIdealSheaf_pullbackSections]
  exact ((InvertibleSheaf.pullback (Scheme.Hom.fiberι π x)).obj
    (pencilLineBundle k L)).isEffectiveCartier_zeroIdealSheaf
      (L.pullbackSections_pencilSection_fiber_ne_zero hs x)

/-- The degree of the pencil line bundle on each parameter fibre equals the degree of the
original line bundle. -/
theorem eulerDegree_pullback_pencilLineBundle_fiber [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (x : projectiveLine k) :
    letI := Scheme.Hom.fiberOverSpecResidueField π x
    InvertibleSheaf.eulerDegree ((projectiveLine k).residueField x)
      ((InvertibleSheaf.pullback (Scheme.Hom.fiberι π x)).obj (pencilLineBundle k L)) =
        L.eulerDegree k := by
  let K := (projectiveLine k).residueField x
  let a := (projectiveLine k).fromSpecResidueField x
  let g := Scheme.Hom.fiberι π x
  let q := Scheme.Hom.fiberToSpecResidueField π x
  let v := g ≫ pullback.snd p f
  let := Scheme.Hom.fiberOverSpecResidueField π x
  let N := (InvertibleSheaf.pullback v).obj L
  let T₀ := (InvertibleSheaf.pullback a).obj (projectiveLine.twistingLineBundleOne k)
  let T := (InvertibleSheaf.pullback q).obj T₀
  have h₁ : CommSq g q π a := ⟨Scheme.Hom.fiber_fac π x⟩
  have hT₀ : LineBundleClass.mk T₀ = 1 := Subsingleton.elim _ _
  have hT : LineBundleClass.mk T = 1 := by
    -- Express the class of the pulled-back twist through the pullback homomorphism.
    rw [show LineBundleClass.mk T = LineBundleClass.pullback q (LineBundleClass.mk T₀) from
      (LineBundleClass.pullback_mk q T₀).symm, hT₀, LineBundleClass.pullback_one]
  let B := (InvertibleSheaf.pullback g).obj (pencilLineBundle k L)
  have hB : LineBundleClass.mk B = LineBundleClass.mk (N ⊗ T) :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨pencilPullbackIso k L h₁ rfl⟩
  -- Expose the residue-field action and the pulled-back bundle `B` for the class rewrites.
  change B.eulerDegree K = L.eulerDegree k
  -- The twisting line is pulled back from the residue field, where its class is trivial.
  rw [← LineBundleClass.eulerDegree_mk, hB, LineBundleClass.mk_tensorObj,
    hT, mul_one, LineBundleClass.eulerDegree_mk]
  exact InvertibleSheaf.eulerDegree_pullback
    (Scheme.Hom.isPullback_fiber_pullback_fst_over_spec f x) L

/-- The residue-field rank of the fiber's zero scheme equals the Euler degree of the line
bundle. -/
theorem finrank_comap_fiberι_pencilIdeal [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {s : Fin 2 → Γ(L.obj, ⊤)} (hs : LinearIndependent k s)
    (x : projectiveLine k) [IsIntegral (Scheme.Hom.fiber π x)]
    [hproper : IsProper (Scheme.Hom.fiberToSpecResidueField π x)]
    [hsmooth : SmoothOfRelativeDimension 1 (Scheme.Hom.fiberToSpecResidueField π x)]
    (y : Spec ((projectiveLine k).residueField x)) :
    ((((pencilIdeal k L s).comap (Scheme.Hom.fiberι π x)).subschemeι ≫
        Scheme.Hom.fiberToSpecResidueField π x).finrank y : ℤ) = L.eulerDegree k := by
  let K := (projectiveLine k).residueField x
  let g := Scheme.Hom.fiberι π x
  let := Scheme.Hom.fiberOverSpecResidueField π x
  -- Use the structure-map form required by the Euler-degree formula.
  change IsProper (Scheme.Hom.fiber π x ↘ Spec (.of K)) at hproper
  change SmoothOfRelativeDimension 1 (Scheme.Hom.fiber π x ↘ Spec (.of K)) at hsmooth
  let B := (InvertibleSheaf.pullback g).obj (pencilLineBundle k L)
  let t : Γ(B.obj, ⊤) := g.pullbackSections _ ⊤ (pencilSection k L s)
  have ht : t ≠ 0 := L.pullbackSections_pencilSection_fiber_ne_zero hs x
  have hc := B.isEffectiveCartier_zeroIdealSheaf ht
  have hd := hc.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K _ y
  rw [B.mk_toInvertibleSheaf_zeroIdealSheaf ht, inv_inv, LineBundleClass.eulerDegree_mk] at hd
  rw [pencilIdeal_def, ← InvertibleSheaf.zeroIdealSheaf_pullbackSections]
  exact hd.symm.trans (L.eulerDegree_pullback_pencilLineBundle_fiber x)

-- The chosen pullback comparison identifies the fibre and its structure map at once.
private theorem exists_pencilIdealFiberIso (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))
    (x : projectiveLine k) :
    ∃ e : ((pencilIdeal k L s).comap (Scheme.Hom.fiberι π x)).subscheme ≅
        ((pencilIdeal k L s).subschemeι ≫ π).fiber x,
      e.hom ≫ ((pencilIdeal k L s).subschemeι ≫ π).fiberToSpecResidueField x =
        ((pencilIdeal k L s).comap (Scheme.Hom.fiberι π x)).subschemeι ≫
          Scheme.Hom.fiberToSpecResidueField π x := by
  let I := pencilIdeal k L s
  let a := (projectiveLine k).fromSpecResidueField x
  -- The residue-field fibre is the pullback along the residue-field point.
  exact ⟨I.comapPullbackFstIso π a, I.comapPullbackFstIso_hom_snd π a⟩

private theorem isFinite_fiberToSpecResidueField_pencilIdeal [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) (hs : LinearIndependent k s)
    (x : projectiveLine k) :
    IsFinite (((pencilIdeal k L s).subschemeι ≫ π).fiberToSpecResidueField x) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨e, he⟩ := exists_pencilIdealFiberIso L s x
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) e.hom _).mp ?_
  rw [he]
  exact (L.isEffectiveCartier_comap_fiberι_pencilIdeal hs x).isFinite_subschemeι_comp

private theorem finrank_pencilIdeal_fiber [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))
    (hs : LinearIndependent k s) (x : projectiveLine k) :
    (((pencilIdeal k L s).subschemeι ≫ π).fiberToSpecResidueField x).finrank
      (IsLocalRing.closedPoint ((projectiveLine k).residueField x)) =
        (L.eulerDegree k).toNat := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨e, he⟩ := exists_pencilIdealFiberIso L s x
  let y : Spec ((projectiveLine k).residueField x) :=
    IsLocalRing.closedPoint ((projectiveLine k).residueField x)
  have := isFinite_fiberToSpecResidueField_pencilIdeal L s hs x
  have hlen := L.finrank_comap_fiberι_pencilIdeal hs x y
  have hrank := congrFun (Scheme.Hom.finrank_comp_left_of_isIso e.hom
    (((pencilIdeal k L s).subschemeι ≫ π).fiberToSpecResidueField x)) y
  rw [he] at hrank
  rw [← hrank]
  simpa only [Int.toNat_natCast] using congrArg Int.toNat hlen

/-- Independent sections on a proper smooth geometrically integral curve cut out a finite
locally free family of degree equal to the degree of the line bundle. -/
theorem isFiniteLocallyFreeOfDegree_pencilIdeal [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))
    (hs : LinearIndependent k s) :
    (pencilIdeal k L s).IsFiniteLocallyFreeOfDegree π (L.eulerDegree k).toNat := by
  let q := (pencilIdeal k L s).subschemeι ≫ π
  have : IsFinite q := by
    have : LocallyQuasiFinite q := LocallyQuasiFinite.of_fiberToSpecResidueField q fun x ↦ by
      have := isFinite_fiberToSpecResidueField_pencilIdeal L s hs x
      infer_instance
    exact IsFinite.of_isProper_of_locallyQuasiFinite q
  have hlen := finrank_pencilIdeal_fiber L s hs
  have : Flat q := q.flat_of_isLocallyConstant_finrank_fiber
    (funext hlen ▸ IsLocallyConstant.const _)
  refine Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mpr
    ⟨inferInstance, inferInstance, funext fun x ↦ ?_⟩
  let y := IsLocalRing.closedPoint ((projectiveLine k).residueField x)
  exact (congrArg q.finrank ((projectiveLine k).fromSpecResidueField_apply x y).symm).trans
    ((q.finrank_pullback_snd ((projectiveLine k).fromSpecResidueField x) y).symm.trans (hlen x))

/-- The Hilbert family of the zero schemes of the sections in a pencil. -/
def pencilHilbertPoint [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) (hs : LinearIndependent k s) :
    (hilbertFunctor f (L.eulerDegree k).toNat).obj (op (projectiveLine.toOver k)) :=
  ⟨pencilIdeal k L s, (mem_hilbertSubfunctor_obj_iff _ _).mpr
    (L.isFiniteLocallyFreeOfDegree_pencilIdeal s hs)⟩

/-- The underlying ideal of the Hilbert family is the pencil ideal. -/
@[simp]
theorem pencilHilbertPoint_val [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))
    (hs : LinearIndependent k s) : (L.pencilHilbertPoint s hs).val = pencilIdeal k L s :=
  (rfl)

/-- Restricting the Hilbert family to a coordinate parameter recovers the zero ideal of
the corresponding section, under the canonical identification of the fibre with the curve. -/
@[simp↓ high] -- Apply the coordinate formula before `hilbertFunctor_map_val`.
theorem pencilHilbertPoint_map_chartOrigin_val [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))
    (hs : LinearIndependent k s) (i : Fin 2) :
    ((hilbertFunctor f (L.eulerDegree k).toNat).map (projectiveLine.chartOrigin k i).op
      (L.pencilHilbertPoint s hs)).val =
      (L.zeroIdealSheaf (s i)).comap (pullback.snd (𝟙 _) f) := by
  calc
    _ = (pencilIdeal k L s).comap ((Over.pullback f).map (projectiveLine.chartOrigin k i)).left :=
      hilbertFunctor_map_val f (L.eulerDegree k).toNat (projectiveLine.chartOrigin k i).op
        (L.pencilHilbertPoint s hs)
    _ = _ := by
      rw [projectiveLine.pullback_map_chartOrigin_left, Scheme.IdealSheafData.comap_comp]
      exact congrArg (fun I : X.IdealSheafData ↦ I.comap (pullback.snd (𝟙 _) f))
        (pencilIdeal_comap_chartOriginBaseChangeSection k L s i)

end InvertibleSheaf

end TauCeti.AlgebraicGeometry
