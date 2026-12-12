/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.RationalCurves
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Fiber
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Reduced
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Sections of a pencil over the projective line

Two sections of a line bundle define a section of the external tensor product of that bundle
with the degree-one twist over the parameter line. The two homogeneous coordinates give its
coefficients.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

namespace projectiveLine

variable (k : Type u) [Field k]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)

/-- The degree-one twisting line bundle on the projective line. -/
def twistingLineBundleOne : InvertibleSheaf (projectiveLine k) :=
  ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩

/-- A homogeneous coordinate as a global section of the degree-one twist. -/
def coordinateSection (i : Fin 2) : Γ((twistingLineBundleOne k).obj, ⊤) :=
  Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨coord k i, coord_mem k i⟩

/-- A coordinate section generates the twisting line on its standard open. -/
theorem nonvanishingLocus_coordinateSection (i : Fin 2) :
    Scheme.Modules.nonvanishingLocus (twistingLineBundleOne k).obj (coordinateSection k i) =
      Proj.basicOpen 𝒜 (coord k i) := by
  exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
    (fun j : ULift.{u} (Fin 2) ↦ coord k j.down) (fun j ↦ coord_mem k j.down)
    (by simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top k)
    1 ⟨coord k i, coord_mem k i⟩

/-- At least one coordinate section pulls back nontrivially to any nonempty scheme. -/
theorem exists_pullback_coordinateSection_ne_zero {T : Scheme.{u}} [Nonempty T]
    (a : T ⟶ projectiveLine k) :
    ∃ i : Fin 2,
      a.pullbackSections (twistingLineBundleOne k).obj ⊤ (coordinateSection k i) ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty T›
  have hx : a x ∈ (⨆ i : Fin 2, Proj.basicOpen 𝒜 (coord k i)) := by
    rw [iSup_basicOpen_coord_eq_top k]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have : SheafOfModules.isInvertible (projectiveLine k) (twistingLineBundleOne k).obj :=
    (twistingLineBundleOne k).property
  have : SheafOfModules.isInvertible T
      ((Scheme.Modules.pullback a).obj (twistingLineBundleOne k).obj) :=
    ((InvertibleSheaf.pullback a).obj (twistingLineBundleOne k)).property
  have hn : a x ∈ Scheme.Modules.nonvanishingLocus (twistingLineBundleOne k).obj
      (coordinateSection k i) := by
    rwa [nonvanishingLocus_coordinateSection k i]
  refine ⟨i, fun hz ↦ ?_⟩
  have hmem : x ∈ ((Scheme.Modules.pullback a).obj (twistingLineBundleOne k).obj).nonvanishingLocus
      (a.pullbackSections (twistingLineBundleOne k).obj ⊤ (coordinateSection k i)) :=
    (a.nonvanishingLocus_pullbackSections (coordinateSection k i)).symm ▸ a.mem_preimage.mpr hn
  rw [hz, Scheme.Modules.nonvanishingLocus_zero] at hmem
  exact hmem

/-- At the origin of the `i`th chart, exactly the `i`th coordinate section survives. -/
theorem pullbackSections_coordinateSection_at_polynomialPoint_zero_eq_zero_iff (i j : Fin 2) :
    (polynomialPoint k (RingHom.id k) i 0).pullbackSections (twistingLineBundleOne k).obj ⊤
      (coordinateSection k j) = 0 ↔ i ≠ j := by
  let g := polynomialPoint k (RingHom.id k) i 0
  let L := (twistingLineBundleOne k).obj
  have : SheafOfModules.isInvertible (projectiveLine k) L :=
    (twistingLineBundleOne k).property
  have : SheafOfModules.isInvertible (Spec (.of k)) ((Scheme.Modules.pullback g).obj L) :=
    ((InvertibleSheaf.pullback g).obj (twistingLineBundleOne k)).property
  -- The polynomial point defines the pullback morphism and its source is reduced.
  change g.pullbackSections L ⊤ (coordinateSection k j) = 0 ↔ i ≠ j
  rw [← Scheme.Modules.nonvanishingLocus_eq_bot_iff, g.nonvanishingLocus_pullbackSections,
    nonvanishingLocus_coordinateSection k j, ← opensRange_polynomialChartι k j]
  constructor
  · rintro h rfl
    let x : Spec (.of k) := ⟨⊥, Ideal.isPrime_bot⟩
    have hx : x ∈ g ⁻¹ᵁ (polynomialChartι k i).opensRange :=
      (g.mem_preimage).mpr (by
        rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange]
        exact polynomialPoint_mem_range_polynomialChartι k (RingHom.id k) i 0 x)
    simp only [h, TopologicalSpace.Opens.mem_bot] at hx
  · intro h
    apply bot_unique
    intro x hx
    have hx' := (g.mem_preimage).mp hx
    rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange] at hx'
    exact ((polynomialPoint_mem_range_polynomialChartι_iff_of_ne k (RingHom.id k) h 0 x).mp
      hx' (Ideal.zero_mem _)).elim

end projectiveLine

namespace InvertibleSheaf

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))
local notation "p" => (projectiveLine k ↘ Spec (CommRingCat.of k))
local notation "Y" => Limits.pullback p f
local notation "p₁" => (pullback.fst p f)
local notation "p₂" => (pullback.snd p f)

local notation "𝒯" => (projectiveLine.twistingLineBundleOne k)
local notation "F₁" => (Scheme.Modules.pullback p₂)
local notation "F₂" => (Scheme.Modules.pullback p₁)

/-- The line bundle over the pencil, the tensor product of the pullback of the curve's
line bundle with the pullback of the degree-one twist from the parameter line. -/
@[expose]
def pencilLineBundle (L : InvertibleSheaf X) : InvertibleSheaf Y :=
  ⟨(F₁).obj L.obj ⊗ (F₂).obj (𝒯).obj, by
    let L' := (pullback p₂).obj L
    let T' := (pullback p₁).obj 𝒯
    let : SheafOfModules.IsInvertible (R := (Y).ringCatSheaf) (tensorProduct L' T').obj :=
      (tensorProduct L' T').property
    exact TauCeti.SheafOfModules.IsInvertible.of_iso (R := (Y).ringCatSheaf)
      (tensorProductObjIso L' T')⟩

/-- The section with homogeneous-coordinate coefficients on the parameter line. -/
def pencilSection (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) :
    Γ((L.pencilLineBundle (k := k)).obj, ⊤) :=
  ∑ i : Fin 2,
    tmulRight _ (Scheme.Hom.pullbackSectionsLE p₁ _ ⊤ ⊤ (by simp)
      (projectiveLine.coordinateSection k i)) (Scheme.Hom.pullbackSectionsLE p₂ _ ⊤ ⊤
        (by simp) (s i))

/-- The tensor comparison carries the pulled-back pencil to the corresponding sum of products
of pulled-back sections. -/
theorem pullbackSections_pencilSection {Z : Scheme.{u}} (g : Z ⟶ Y)
    (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) :
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) ((F₁).obj L.obj) ((F₂).obj (𝒯).obj)).app
        (g ⁻¹ᵁ ⊤) (g.pullbackSections (L.pencilLineBundle (k := k)).obj ⊤
          (L.pencilSection (k := k) s)) =
      ∑ i : Fin 2,
        tmulRight _ (g.pullbackSections ((F₂).obj (𝒯).obj) ⊤
          (Scheme.Hom.pullbackSectionsLE p₁ _ ⊤ ⊤ (by simp) (projectiveLine.coordinateSection k i)))
          (g.pullbackSections ((F₁).obj L.obj) ⊤
            (Scheme.Hom.pullbackSectionsLE p₂ _ ⊤ ⊤ (by simp) (s i))) := by
  let δ := (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g)
    ((F₁).obj L.obj) ((F₂).obj (𝒯).obj)).app (g ⁻¹ᵁ ⊤)
  let transport :=
    δ.hom.comp (g.pullbackSections (L.pencilLineBundle (k := k)).obj ⊤).toAddMonoidHom
  -- The composite additive map distributes over the defining sum.
  change transport (L.pencilSection (k := k) s) = _
  rw [pencilSection]
  erw [map_sum transport]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [tmulRight_apply, tmulRight_apply]
  -- The monoidal pullback computation uses the comparison map on the two pulled-back factors.
  change δ (g.pullbackSections _ ⊤ _) = _
  exact g.δ_app_pullbackSections_μ ((F₁).obj L.obj) ⊤ ((F₂).obj (𝒯).obj)
    (Scheme.Hom.pullbackSectionsLE p₂ _ ⊤ ⊤ (by simp) (s i))
    (Scheme.Hom.pullbackSectionsLE p₁ _ ⊤ ⊤ (by simp) (projectiveLine.coordinateSection k i))

private def pencilPullbackIso {Z T : Scheme.{u}} (L : InvertibleSheaf X)
    {g : Z ⟶ Y} {q : Z ⟶ T} {a : T ⟶ projectiveLine k} {v : Z ⟶ X}
    (h₁ : CommSq g q p₁ a) (h₂ : g ≫ p₂ = v) :
    (Scheme.Modules.pullback g).obj (L.pencilLineBundle (k := k)).obj ≅
      (Scheme.Modules.pullback v).obj L.obj ⊗
        (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback a).obj (𝒯).obj) :=
  let δ := Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) ((F₁).obj L.obj)
    ((F₂).obj (𝒯).obj)
  @asIso Z.Modules _ _ _ δ (Scheme.Modules.isIso_pullback_δ g _ _) ≪≫
    (((Scheme.Modules.pullbackComp g p₂).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr h₂).app L.obj) ⊗ᵢ
      (pullbackCompIsoOfCommSq h₁).app (𝒯).obj)

private theorem pencilPullbackIso_hom_app {Z T : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤))
    {g : Z ⟶ Y} {q : Z ⟶ T} {a : T ⟶ projectiveLine k} {v : Z ⟶ X}
    (h₁ : CommSq g q p₁ a) (h₂ : g ≫ p₂ = v) :
    (L.pencilPullbackIso h₁ h₂).hom.app ⊤
        (g.pullbackSections _ ⊤ (L.pencilSection (k := k) s)) =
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
    ((F₁).obj L.obj) ((F₂).obj (𝒯).obj)).app (g ⁻¹ᵁ ⊤)
      (g.pullbackSections (L.pencilLineBundle (k := k)).obj ⊤ (L.pencilSection s))) = _
  rw [pullbackSections_pencilSection]
  simp only [Scheme.Hom.pullbackSectionsLE_top]
  erw [map_sum (ψ.app ⊤).hom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let t : Γ((Scheme.Modules.pullback g).obj ((F₂).obj (𝒯).obj), ⊤) :=
    g.pullbackSections ((F₂).obj (𝒯).obj) ⊤
      (Scheme.Hom.pullbackSections p₁ (𝒯).obj ⊤ (projectiveLine.coordinateSection k i))
  let r : Γ((Scheme.Modules.pullback g).obj ((F₁).obj L.obj), ⊤) :=
    g.pullbackSections ((F₁).obj L.obj) ⊤ (Scheme.Hom.pullbackSections p₂ L.obj ⊤ (s i))
  -- The tensor comparison acts on the two factors through their projection comparisons.
  change (((Scheme.Modules.pullback v).obj L.obj) ◁ d.hom).app ⊤
    ((e.hom ▷ (Scheme.Modules.pullback g).obj ((F₂).obj (𝒯).obj)).app ⊤
      (tmulRight _ t r)) = _
  rw [whiskerRight_app_tmulRight, whiskerLeft_app_tmulRight]
  have hd : d.hom.app ⊤ t =
      q.pullbackSections _ ⊤ (a.pullbackSections _ ⊤ (projectiveLine.coordinateSection k i)) :=
    pullbackCompIsoOfCommSq_hom_app_pullbackSections h₁ (𝒯).obj
      (projectiveLine.coordinateSection k i)
  have he : e.hom.app ⊤ r = v.pullbackSections L.obj ⊤ (s i) := by
    -- Express the local summand through the inverse comparison before cancelling the isomorphism.
    rw [show r = e.inv.app ⊤ (v.pullbackSections L.obj ⊤ (s i)) from (hae i).symm]
    exact congrArg (fun m ↦ Hom.app m ⊤ (v.pullbackSections L.obj ⊤ (s i))) e.inv_hom_id
  exact congrArg₂ (fun t r ↦ tmulRight ((Scheme.Modules.pullback v).obj L.obj) t r) hd he

/-- The inclusion of the fibre over the origin of the `i`th parameter chart. -/
def pencilEndpoint (i : Fin 2) : X ⟶ Y :=
  pullback.lift (f ≫ projectiveLine.polynomialPoint k (RingHom.id k) i 0) (𝟙 X) (by
    rw [Category.assoc, projectiveLine.polynomialPoint_over]
    simp)

private theorem top_le_nonvanishingLocus_of_ne_zero_over_field {K : Type u} [Field K]
    {F : (Spec (.of K)).Modules} [SheafOfModules.isInvertible (Spec (.of K)) F]
    {s : Γ(F, ⊤)} (hs : s ≠ 0) : ⊤ ≤ F.nonvanishingLocus s := by
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp
    ((Scheme.Modules.nonvanishingLocus_eq_bot_iff s).not.mpr hs)
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact fun y _ ↦ (Subsingleton.elim x y) ▸ hx

private def tensorWithSectionIsoOfNonvanishing {Z : Scheme.{u}} {K : Z.Modules}
    [SheafOfModules.isInvertible Z K] (F : Z.Modules) (t : Γ(K, ⊤))
    (ht : ⊤ ≤ K.nonvanishingLocus t) : F ≅ F ⊗ K :=
  @asIso Z.Modules _ _ _ (tensorWithSection F t) (Hom.isIso_iff_isIso_app.mpr fun W ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_tensorWithSection_app F t ((show W ≤ ⊤ from le_top).trans ht)))

private theorem tensorWithSection_app_top {Z : Scheme.{u}} {K : Z.Modules}
    (F : Z.Modules) (t : Γ(K, ⊤)) (s : Γ(F, ⊤)) :
    (tensorWithSection F t).app ⊤ s = tmulRight F t s := by
  have ht : K.presheaf.map (⊤ : Z.Opens).leTop.op t = t := by
    rw [show (⊤ : Z.Opens).leTop = 𝟙 _ from Subsingleton.elim _ _, op_id]
    exact congrArg (fun m ↦ m t) (K.presheaf.map_id _)
  exact (tensorWithSection_app_apply F t ⊤ s).trans (congrArg (fun u ↦ tmulRight F u s) ht)

/-- The zero scheme of the pencil specializes at the `i`th endpoint to the zero scheme of
the `i`th section. -/
theorem zeroIdealSheaf_pencilSection_comap_endpoint (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤)) (i : Fin 2) :
    ((L.pencilLineBundle (k := k)).zeroIdealSheaf (L.pencilSection s)).comap
      (pencilEndpoint (X := X) (k := k) i) = L.zeroIdealSheaf (s i) := by
  let a := projectiveLine.polynomialPoint k (RingHom.id k) i 0
  let g := pencilEndpoint (X := X) (k := k) i
  have h₁ : CommSq g f p₁ a := ⟨pullback.lift_fst _ _ _⟩
  have h₂ : g ≫ p₂ = 𝟙 X := pullback.lift_snd _ _ _
  let K₀ := (InvertibleSheaf.pullback a).obj 𝒯
  let K := (InvertibleSheaf.pullback f).obj K₀
  let F := (Scheme.Modules.pullback (𝟙 X)).obj L.obj
  let t₀ : Γ(K₀.obj, ⊤) := a.pullbackSections (𝒯).obj ⊤ (projectiveLine.coordinateSection k i)
  let t : Γ(K.obj, ⊤) := Scheme.Hom.pullbackSections f K₀.obj ⊤ t₀
  have ht₀ : t₀ ≠ 0 := fun hz ↦
    (projectiveLine.pullbackSections_coordinateSection_at_polynomialPoint_zero_eq_zero_iff
      k i i).mp hz rfl
  have : SheafOfModules.isInvertible (Spec (.of k)) K₀.obj := K₀.property
  have : SheafOfModules.isInvertible X K.obj := K.property
  have ht : ⊤ ≤ K.obj.nonvanishingLocus t := by
    have htop : K₀.obj.nonvanishingLocus t₀ = ⊤ :=
      top_unique (top_le_nonvanishingLocus_of_ne_zero_over_field ht₀)
    exact le_of_eq ((Scheme.Hom.nonvanishingLocus_pullbackSections f t₀).trans
      ((congrArg (fun U ↦ f ⁻¹ᵁ U) htop).trans (Scheme.Hom.preimage_top f))).symm
  let e := L.pencilPullbackIso h₁ h₂
  let b := tensorWithSectionIsoOfNonvanishing F t ht
  have he : e.hom.app ⊤ (g.pullbackSections _ ⊤ (L.pencilSection s)) =
      b.hom.app ⊤ (Scheme.Hom.pullbackSections (𝟙 X) L.obj ⊤ (s i)) := by
    -- Evaluate the tensor comparison before specializing the sum to its surviving term.
    rw [show e.hom.app ⊤ (g.pullbackSections _ ⊤ (L.pencilSection s)) = _ from
      L.pencilPullbackIso_hom_app s h₁ h₂, Finset.sum_eq_single i]
    · exact (tensorWithSection_app_top F t _).symm
    · intro j _ hji
      have hj : a.pullbackSections (𝒯).obj ⊤ (projectiveLine.coordinateSection k j) = 0 :=
        (projectiveLine.pullbackSections_coordinateSection_at_polynomialPoint_zero_eq_zero_iff
          k i j).mpr hji.symm
      erw [hj, map_zero, tmulRight_zero]
    · simp
  let c := e ≪≫ b.symm ≪≫ (Scheme.Modules.pullbackId X).app L.obj
  have hc : c.hom.app ⊤ (g.pullbackSections _ ⊤ (L.pencilSection s)) = s i := by
    -- The surviving section spans the pulled-back twisting line, and the curve projection is
    -- the identity.
    change ((Scheme.Modules.pullbackId X).hom.app L.obj).app ⊤
      (b.inv.app ⊤ (e.hom.app ⊤ (g.pullbackSections _ ⊤ (L.pencilSection s)))) = _
    rw [he]
    have hc' := congrArg (fun m ↦ Hom.app m ⊤
      (Scheme.Hom.pullbackSections (𝟙 X) L.obj ⊤ (s i))) b.hom_inv_id
    exact (congrArg (((Scheme.Modules.pullbackId X).hom.app L.obj).app ⊤) hc').trans
      (Scheme.Hom.pullbackSections_id L.obj ⊤ (s i))
  exact ((L.pencilLineBundle (k := k)).zeroIdealSheaf_pullbackSections g _).symm.trans
    ((((pullback g).obj (L.pencilLineBundle (k := k))).zeroIdealSheaf_hom_app c _).symm.trans
      (congrArg L.zeroIdealSheaf hc))

end InvertibleSheaf

section FieldExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Z : Scheme.{u}} [X.Over (Spec (.of k))] [Z.Over (Spec (.of K))]

/-- Linearly independent sections stay independent after extending the base field. -/
private theorem linearIndependent_pullbackSections_of_isPullback {ι : Type*}
    (g : Z ⟶ X) (M : X.Modules) [M.IsQuasicoherent] [CompactSpace X] [QuasiSeparatedSpace X]
    (h : IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) {s : ι → Γ(M, ⊤)}
    (hs : LinearIndependent k s) :
    letI := sectionsBaseModule K ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
    LinearIndependent K (fun i ↦ g.pullbackSections M ⊤ (s i)) := by
  let N := (Scheme.Modules.pullback g).obj M
  let U := g ⁻¹ᵁ (⊤ : X.Opens)
  let : Algebra k Γ(X, ⊤) :=
    ((X.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
  let : Algebra K Γ(Z, U) :=
    ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let := sectionsBaseModule K N U
  let : Module k Γ(N, U) := Module.compHom _ (algebraMap k K)
  have : IsScalarTower k Γ(X, ⊤) Γ(M, ⊤) :=
    .of_algebraMap_smul fun r m ↦ (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul
      k X M r m).symm
  have : IsScalarTower K Γ(Z, U) Γ(N, U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower k K Γ(N, U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have hc := g.isBaseChange_pullbackSections_of_isQuasiSeparated M h
    (U := ⊤) isCompact_univ isQuasiSeparated_univ
  have hi := Module.Flat.linearIndependent_one_tmul (S := K) hs
  have hm := hi.map' hc.equiv.toLinearMap (LinearMap.ker_eq_bot.mpr hc.equiv.injective)
  -- Evaluate the base-change linear equivalence on the generators of its tensor product.
  change LinearIndependent K (fun i ↦ hc.equiv ((1 : K) ⊗ₜ[k] s i)) at hm
  simpa only [IsBaseChange.equiv_tmul, one_smul,
    Scheme.Hom.pullbackSectionsBaseLinear_apply] using hm

end FieldExtension

section Coefficients

variable {K : Type u} [Field K] {Z : Scheme.{u}} [Z.Over (Spec (.of K))]

/-- Tensoring the terms of a nonzero linear combination by a fixed basis section preserves
nonvanishing. This applies after choosing a basis at a field-valued parameter of a pencil. -/
private theorem sum_tmulRight_ne_zero_of_linearIndependent {ι : Type*} [Fintype ι]
    {F L : Z.Modules} {s : ι → Γ(F, ⊤)} (hs : LinearIndependent K s)
    (e : Γ(L, ⊤)) (he : Function.Injective (tmulRight F e))
    {c : ι → K} (hc : ∃ i, c i ≠ 0) : (∑ i, tmulRight F (c i • e) (s i)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hc
  intro h
  have hzero : ∑ j, c j • s j = 0 := by
    apply he
    rw [map_zero, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    erw [base_smul_globalSections, base_smul_globalSections, (tmulRight F e).map_smul,
      tmulRight_smul]
    rfl
  exact hi ((linearIndependent_iff'.mp hs) Finset.univ c hzero i (Finset.mem_univ i))

end Coefficients

namespace InvertibleSheaf

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Z : Scheme.{u}} [X.Over (Spec (.of k))] [Z.Over (Spec (.of K))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))
local notation "p" => (projectiveLine k ↘ Spec (CommRingCat.of k))
local notation "Y" => Limits.pullback p f
local notation "q" => (Z ↘ Spec (CommRingCat.of K))
local notation "𝒯" => (projectiveLine.twistingLineBundleOne k)

private theorem exists_sections_coefficients (P : InvertibleSheaf (Spec (.of K)))
    (t₀ : Fin 2 → Γ(P.obj, ⊤)) (i : Fin 2) (hi : t₀ i ≠ 0) :
    ∃ c : Fin 2 → K, c i ≠ 0 ∧ ∀ j,
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (c j) • t₀ i = t₀ j := by
  have : SheafOfModules.isInvertible (Spec (.of K)) P.obj := P.property
  have ht := top_le_nonvanishingLocus_of_ne_zero_over_field hi
  choose r hr using fun j ↦ surjective_smul_of_le_nonvanishingLocus ht (t₀ j)
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  let c : Fin 2 → K := fun j ↦ e.hom (r j)
  have hc (j : Fin 2) : e.inv (c j) = r j :=
    congrArg (fun m ↦ m (r j)) e.hom_inv_id
  refine ⟨c, ?_, fun j ↦ (congrArg (· • t₀ i) (hc j)).trans (hr j)⟩
  · intro hz
    have hr0 : r i = 0 := (hc i).symm.trans (by rw [hz, map_zero])
    apply hi
    simpa only [hr0, zero_smul] using (hr i).symm

/-- The pullback of the pencil section to a field-valued parameter fibre is nonzero when
the two original sections are linearly independent. -/
theorem pullbackSections_pencilSection_ne_zero [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {s : Fin 2 → Γ(L.obj, ⊤)} (hs : LinearIndependent k s)
    {a : Spec (.of K) ⟶ projectiveLine k} {v : Z ⟶ X} {g : Z ⟶ Y}
    (h₁ : CommSq g q (pullback.fst p f) a) (h₂ : g ≫ pullback.snd p f = v)
    (h : IsPullback v q f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    g.pullbackSections _ ⊤ (L.pencilSection (k := k) s) ≠ 0 := by
  obtain ⟨i, hi⟩ := projectiveLine.exists_pullback_coordinateSection_ne_zero k a
  let P := (InvertibleSheaf.pullback a).obj 𝒯
  let Q := (InvertibleSheaf.pullback q).obj P
  let F := (Scheme.Modules.pullback v).obj L.obj
  have : SheafOfModules.isInvertible (Spec (.of K)) P.obj := P.property
  have : SheafOfModules.isInvertible Z Q.obj := Q.property
  let t₀ : Fin 2 → Γ(P.obj, ⊤) := fun j ↦
    a.pullbackSections (𝒯).obj ⊤ (projectiveLine.coordinateSection k j)
  -- The selected coordinate is the generator of the field-valued twisting line.
  change t₀ i ≠ 0 at hi
  let t : Γ(Q.obj, ⊤) := Scheme.Hom.pullbackSections q P.obj ⊤ (t₀ i)
  have ht₀ : ⊤ ≤ P.obj.nonvanishingLocus (t₀ i) :=
    top_le_nonvanishingLocus_of_ne_zero_over_field hi
  have ht : ⊤ ≤ Q.obj.nonvanishingLocus t := by
    have ht₀' := top_unique ht₀
    exact le_of_eq ((Scheme.Hom.nonvanishingLocus_pullbackSections q (t₀ i)).trans
      ((congrArg (fun U ↦ q ⁻¹ᵁ U) ht₀').trans (Scheme.Hom.preimage_top q))).symm
  obtain ⟨c, hci, hc⟩ := exists_sections_coefficients P t₀ i hi
  have hcoeff (j : Fin 2) : Scheme.Hom.pullbackSections q P.obj ⊤ (t₀ j) = c j • t := by
    rw [← hc j]
    refine ((Scheme.Hom.pullbackSections q P.obj ⊤).map_smulₛₗ _ (t₀ i)).trans ?_
    rw [base_smul_globalSections, baseRingToGlobalSections_apply]
    rfl
  have hL : L.obj.IsQuasicoherent := inferInstance
  let w : Fin 2 → Γ(F, ⊤) := fun j ↦ v.pullbackSections L.obj ⊤ (s j)
  have hLI : LinearIndependent K w := by
    let := sectionsBaseModule K ((Scheme.Modules.pullback v).obj L.obj) (v ⁻¹ᵁ ⊤)
    have hbase := linearIndependent_pullbackSections_of_isPullback v L.obj h hs
    refine linearIndependent_iff'.mpr fun U b hsum j hj ↦
      (linearIndependent_iff'.mp hbase) U b ?_ j hj
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hsum
    exact (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul K Z F (b m) (w m)).symm
  have htinj : Function.Injective (tmulRight F t) := by
    intro x y hxy
    apply (bijective_tensorWithSection_app F t ht).injective
    exact (tensorWithSection_app_top F t x).trans
      (hxy.trans (tensorWithSection_app_top F t y).symm)
  intro hz
  apply sum_tmulRight_ne_zero_of_linearIndependent hLI t htinj ⟨i, hci⟩
  have hsum := L.pencilPullbackIso_hom_app s h₁ h₂
  have hs₀ := hsum.symm.trans (congrArg ((L.pencilPullbackIso h₁ h₂).hom.app ⊤) hz)
  have hs₀' := hs₀.trans (map_zero ((L.pencilPullbackIso h₁ h₂).hom.app ⊤).hom)
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hs₀'
  exact congrArg (fun u ↦ tmulRight F u (v.pullbackSections L.obj ⊤ (s j))) (hcoeff j).symm

end InvertibleSheaf

namespace InvertibleSheaf

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))
local notation "p" => (projectiveLine k ↘ Spec (CommRingCat.of k))
local notation "π" => (pullback.fst p f)

private theorem isPullback_pencilFiber_curveProjection (x : projectiveLine k) :
    IsPullback (Scheme.Hom.fiberι π x ≫ pullback.snd p f) (Scheme.Hom.fiberToSpecResidueField π x)
      f (Spec.map (CommRingCat.ofHom (algebraMap k ((projectiveLine k).residueField x)))) := by
  have h := (IsPullback.of_hasPullback π ((projectiveLine k).fromSpecResidueField x)).paste_horiz
    (IsPullback.of_hasPullback p f).flip
  rw [(projectiveLine k).fromSpecResidueField_comp_over (k := k) x] at h
  exact h

/-- A pencil of linearly independent sections gives a nonzero section on every
scheme-theoretic fibre over the parameter line. -/
theorem pullbackSections_pencilSection_fiber_ne_zero [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {s : Fin 2 → Γ(L.obj, ⊤)} (hs : LinearIndependent k s)
    (x : projectiveLine k) :
    (Scheme.Hom.fiberι π x).pullbackSections _ ⊤ (L.pencilSection (k := k) s) ≠ 0 := by
  let a := (projectiveLine k).fromSpecResidueField x
  let g := Scheme.Hom.fiberι π x
  let q := Scheme.Hom.fiberToSpecResidueField π x
  let : (Scheme.Hom.fiber π x).Over (Spec ((projectiveLine k).residueField x)) :=
    Scheme.Hom.fiberOverSpecResidueField π x
  have h₁ : IsPullback g q π a := IsPullback.of_hasPullback π a
  exact L.pullbackSections_pencilSection_ne_zero (K := (projectiveLine k).residueField x)
    (Z := Scheme.Hom.fiber π x) (a := a) (g := g) hs h₁.toCommSq rfl
    (isPullback_pencilFiber_curveProjection x)

/-- The zero scheme of the pencil is an effective Cartier divisor on each integral fibre. -/
theorem isEffectiveCartier_comap_pencilSection [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {s : Fin 2 → Γ(L.obj, ⊤)} (hs : LinearIndependent k s)
    (x : projectiveLine k) [IsIntegral (Scheme.Hom.fiber π x)] :
    (((L.pencilLineBundle (k := k)).zeroIdealSheaf (L.pencilSection s)).comap
      (Scheme.Hom.fiberι π x)).IsEffectiveCartier := by
  rw [← InvertibleSheaf.zeroIdealSheaf_pullbackSections]
  exact ((InvertibleSheaf.pullback (Scheme.Hom.fiberι π x)).obj
    (L.pencilLineBundle (k := k))).isEffectiveCartier_zeroIdealSheaf
      (L.pullbackSections_pencilSection_fiber_ne_zero hs x)

/-- The degree of the pencil line bundle on each parameter fibre equals the degree of the
original line bundle. -/
theorem eulerDegree_pullback_pencilLineBundle_fiber [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (x : projectiveLine k) :
    letI := Scheme.Hom.fiberOverSpecResidueField π x
    InvertibleSheaf.eulerDegree ((projectiveLine k).residueField x)
      ((InvertibleSheaf.pullback (Scheme.Hom.fiberι π x)).obj (L.pencilLineBundle (k := k))) =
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
  let B := (InvertibleSheaf.pullback g).obj (L.pencilLineBundle (k := k))
  have hB : LineBundleClass.mk B = LineBundleClass.mk (tensorProduct N T) :=
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨L.pencilPullbackIso h₁ rfl ≪≫ (tensorProductObjIso N T).symm⟩
  -- The twisting line is pulled back from the residue field, where its class is trivial.
  change B.eulerDegree K = L.eulerDegree k
  rw [← LineBundleClass.eulerDegree_mk, hB, LineBundleClass.mk_tensorProduct,
    hT, mul_one, LineBundleClass.eulerDegree_mk]
  exact InvertibleSheaf.eulerDegree_pullback (isPullback_pencilFiber_curveProjection x) L

/-- On a smooth proper integral fibre, the pencil cuts out a finite subscheme of length equal to
the degree of the original line bundle. -/
theorem finrank_zeroIdealSheaf_pencilSection_fiber [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {s : Fin 2 → Γ(L.obj, ⊤)} (hs : LinearIndependent k s)
    (x : projectiveLine k) [IsIntegral (Scheme.Hom.fiber π x)]
    [IsProper (Scheme.Hom.fiberToSpecResidueField π x)]
    [SmoothOfRelativeDimension 1 (Scheme.Hom.fiberToSpecResidueField π x)]
    (y : Spec ((projectiveLine k).residueField x)) :
    (((((L.pencilLineBundle (k := k)).zeroIdealSheaf (L.pencilSection s)).comap
      (Scheme.Hom.fiberι π x)).subschemeι ≫
        Scheme.Hom.fiberToSpecResidueField π x).finrank y : ℤ) = L.eulerDegree k := by
  let K := (projectiveLine k).residueField x
  let g := Scheme.Hom.fiberι π x
  let := Scheme.Hom.fiberOverSpecResidueField π x
  have : IsProper (Scheme.Hom.fiber π x ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (Scheme.Hom.fiberToSpecResidueField π x))
  have : SmoothOfRelativeDimension 1 (Scheme.Hom.fiber π x ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Scheme.Hom.fiberToSpecResidueField π x))
  let B := (InvertibleSheaf.pullback g).obj (L.pencilLineBundle (k := k))
  let t : Γ(B.obj, ⊤) := g.pullbackSections _ ⊤ (L.pencilSection s)
  have ht : t ≠ 0 := L.pullbackSections_pencilSection_fiber_ne_zero hs x
  have hc := B.isEffectiveCartier_zeroIdealSheaf ht
  have hd := hc.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K _ y
  rw [B.mk_toInvertibleSheaf_zeroIdealSheaf ht, inv_inv, LineBundleClass.eulerDegree_mk] at hd
  rw [← InvertibleSheaf.zeroIdealSheaf_pullbackSections]
  exact hd.symm.trans (L.eulerDegree_pullback_pencilLineBundle_fiber x)

/-- The ideal sheaf cut out by the universal section of the pencil. -/
def pencilIdeal (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) :
    (Limits.pullback p f).IdealSheafData :=
  (L.pencilLineBundle (k := k)).zeroIdealSheaf (L.pencilSection s)

private theorem isIntegral_pencilFiber [GeometricallyIntegral f] (x : projectiveLine k) :
    IsIntegral (Scheme.Hom.fiber π x) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _
    (isPullback_pencilFiber_curveProjection x)

private theorem isFinite_pencilIdeal_fiber [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))
    (hs : LinearIndependent k s) (x : projectiveLine k) :
    IsFinite (((L.pencilIdeal s).comap (Scheme.Hom.fiberι π x)).subschemeι ≫
      Scheme.Hom.fiberToSpecResidueField π x) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : IsIntegral (Scheme.Hom.fiber π x) := isIntegral_pencilFiber x
  have : IsProper (Scheme.Hom.fiberToSpecResidueField π x) :=
    MorphismProperty.of_isPullback (isPullback_pencilFiber_curveProjection x) inferInstance
  have : SmoothOfRelativeDimension 1 (Scheme.Hom.fiberToSpecResidueField π x) :=
    MorphismProperty.of_isPullback (isPullback_pencilFiber_curveProjection x) inferInstance
  exact (L.isEffectiveCartier_comap_pencilSection hs x).isFinite_subschemeι_comp

private theorem isFinite_fiberToSpecResidueField_pencilIdeal [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) (hs : LinearIndependent k s)
    (x : projectiveLine k) :
    IsFinite (pullback.snd ((L.pencilIdeal s).subschemeι ≫ π)
      ((projectiveLine k).fromSpecResidueField x)) := by
  have h := (L.pencilIdeal s).isPullback_subschemeMap_comap π
    (IsPullback.of_hasPullback π ((projectiveLine k).fromSpecResidueField x))
  exact h.isoPullback_inv_snd ▸
    (MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) h.isoPullback.inv _).mpr
      (isFinite_pencilIdeal_fiber L s hs x)

private theorem finrank_pencilIdeal_fiber [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))
    (hs : LinearIndependent k s) (x : projectiveLine k) :
    (((L.pencilIdeal s).subschemeι ≫ π).fiberToSpecResidueField x).finrank
      (IsLocalRing.closedPoint ((projectiveLine k).residueField x)) =
        (L.eulerDegree k).toNat := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : IsIntegral (Scheme.Hom.fiber π x) := isIntegral_pencilFiber x
  have : IsProper (Scheme.Hom.fiberToSpecResidueField π x) :=
    MorphismProperty.of_isPullback (isPullback_pencilFiber_curveProjection x) inferInstance
  have : SmoothOfRelativeDimension 1 (Scheme.Hom.fiberToSpecResidueField π x) :=
    MorphismProperty.of_isPullback (isPullback_pencilFiber_curveProjection x) inferInstance
  have h := (L.pencilIdeal s).isPullback_subschemeMap_comap π
    (IsPullback.of_hasPullback π ((projectiveLine k).fromSpecResidueField x))
  let y : Spec ((projectiveLine k).residueField x) :=
    IsLocalRing.closedPoint ((projectiveLine k).residueField x)
  have := isFinite_fiberToSpecResidueField_pencilIdeal L s hs x
  have hlen := L.finrank_zeroIdealSheaf_pencilSection_fiber hs x y
  have hrank := congrFun (Scheme.Hom.finrank_comp_left_of_isIso h.isoPullback.hom
    (pullback.snd ((L.pencilIdeal s).subschemeι ≫ π)
      ((projectiveLine k).fromSpecResidueField x))) y
  rw [h.isoPullback_hom_snd] at hrank
  exact hrank.symm.trans (congrArg Int.toNat hlen)

/-- Independent sections on a proper smooth geometrically integral curve cut out a finite
locally free family of degree equal to the degree of the line bundle. -/
theorem isFiniteLocallyFreeOfDegree_pencilIdeal [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))
    (hs : LinearIndependent k s) :
    (L.pencilIdeal s).IsFiniteLocallyFreeOfDegree π (L.eulerDegree k).toNat := by
  let q := (L.pencilIdeal s).subschemeι ≫ π
  have : IsFinite q := by
    have : LocallyQuasiFinite q := LocallyQuasiFinite.of_fiberToSpecResidueField q fun x ↦ by
      have := isFinite_fiberToSpecResidueField_pencilIdeal L s hs x
      exact inferInstanceAs
        (LocallyQuasiFinite (pullback.snd q ((projectiveLine k).fromSpecResidueField x)))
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
  ⟨L.pencilIdeal s, (mem_hilbertSubfunctor_obj_iff _ _).mpr
    (L.isFiniteLocallyFreeOfDegree_pencilIdeal s hs)⟩

open CartesianMonoidalCategory

/-- The rational parameter at the origin of the `i`th chart of the pencil. -/
def pencilParameter (i : Fin 2) :
    𝟙_ (Over (Spec (.of k))) ⟶ projectiveLine.toOver k :=
  Over.homMk (projectiveLine.polynomialPoint k (RingHom.id k) i 0) (by
    -- The two over-category structure maps are the projective-line projection and the identity.
    change projectiveLine.polynomialPoint k (RingHom.id k) i 0 ≫ p = 𝟙 _
    simpa using projectiveLine.polynomialPoint_over k (RingHom.id k) i 0)

private theorem pullback_map_pencilParameter (i : Fin 2) :
    ((Over.pullback f).map (pencilParameter i)).left =
      pullback.snd (𝟙 _) f ≫ pencilEndpoint (X := X) (k := k) i := by
  let a := projectiveLine.polynomialPoint k (RingHom.id k) i 0
  let v := pullback.snd (𝟙 _) f
  -- Evaluate the two projections of the chosen pullback lift.
  change pullback.lift (pullback.fst (𝟙 _) f ≫ a) v _ = v ≫ pencilEndpoint i
  apply pullback.hom_ext
  · have hv : pullback.fst (𝟙 _) f = v ≫ f := by
      simpa only [Category.comp_id] using
        (show pullback.fst (𝟙 _) f ≫ 𝟙 _ = v ≫ f from pullback.condition)
    calc
      _ = pullback.fst (𝟙 _) f ≫ a := pullback.lift_fst _ _ _
      _ = v ≫ f ≫ a := (congrArg (· ≫ a) hv).trans (Category.assoc _ _ _)
      _ = _ := (congrArg (v ≫ ·) (pullback.lift_fst (f ≫ a) (𝟙 X) _)).symm.trans
        (Category.assoc _ _ _).symm
  · exact (pullback.lift_snd _ _ _).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (v ≫ ·) (pullback.lift_snd (f ≫ a) (𝟙 X) _)).trans
          (Category.comp_id v))).symm

/-- Restricting the Hilbert family to a coordinate parameter recovers the zero ideal of
the corresponding section, under the canonical identification of the fibre with the curve. -/
theorem pencilHilbertPoint_map_parameter_val [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))
    (hs : LinearIndependent k s) (i : Fin 2) :
    ((hilbertFunctor f (L.eulerDegree k).toNat).map (pencilParameter i).op
      (L.pencilHilbertPoint s hs)).val =
      (L.zeroIdealSheaf (s i)).comap (pullback.snd (𝟙 _) f) := by
  calc
    _ = (L.pencilIdeal s).comap ((Over.pullback f).map (pencilParameter i)).left :=
      hilbertFunctor_map_val f (L.eulerDegree k).toNat (pencilParameter (k := k) i).op
        (L.pencilHilbertPoint s hs)
    _ = _ := by
      rw [pullback_map_pencilParameter, Scheme.IdealSheafData.comap_comp]
      exact congrArg (fun I : X.IdealSheafData ↦ I.comap (pullback.snd (𝟙 _) f))
        (L.zeroIdealSheaf_pencilSection_comap_endpoint s i)

end InvertibleSheaf

section Hilbert

open CartesianMonoidalCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (d : ℕ)

/-- A represented Hilbert family over the projective line has the same image at every rational
parameter under any morphism from its representing scheme to an abelian variety. -/
theorem hilbertFunctor_image_eq_of_projectiveLine
    {H : Over (Spec (.of k))} (e : (hilbertFunctor f d).RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    (D : (hilbertFunctor f d).obj (op (projectiveLine.toOver k)))
    (x y : 𝟙_ (Over (Spec (.of k))) ⟶ projectiveLine.toOver k) :
    e.homEquiv.symm ((hilbertFunctor f d).map x.op D) ≫ a =
      e.homEquiv.symm ((hilbertFunctor f d).map y.op D) ≫ a := by
  rw [← Functor.RepresentableBy.comp_homEquiv_symm e D x,
    ← Functor.RepresentableBy.comp_homEquiv_symm e D y, Category.assoc, Category.assoc]
  obtain ⟨c, hc, _⟩ := projectiveLine.existsUnique_constant A (e.homEquiv.symm D ≫ a)
  rw [hc]
  simp only [← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp]

/-- The coordinate divisors of a pencil have the same image under any morphism from the
degree Hilbert scheme of the curve to an abelian variety. -/
theorem InvertibleSheaf.pencilHilbertPoint_image_eq [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤)) (hs : LinearIndependent k s)
    {H : Over (Spec (.of k))}
    (e : (hilbertFunctor (X ↘ Spec (.of k)) (L.eulerDegree k).toNat).RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver) (i j : Fin 2) :
    e.homEquiv.symm ((hilbertFunctor _ _).map (pencilParameter i).op
      (L.pencilHilbertPoint s hs)) ≫ a =
    e.homEquiv.symm ((hilbertFunctor _ _).map (pencilParameter j).op
      (L.pencilHilbertPoint s hs)) ≫ a :=
  hilbertFunctor_image_eq_of_projectiveLine _ _ e A a (L.pencilHilbertPoint s hs) _ _

end Hilbert

end TauCeti.AlgebraicGeometry
