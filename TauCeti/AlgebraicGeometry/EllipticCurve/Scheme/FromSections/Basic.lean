/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Quotient
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.Topology.Sets.OpenCover
-- The chart formula for `projModelPoint` is needed only in the proof of the projection rule.
import all TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points

/-!
# Morphisms to a Weierstrass cubic defined by sections

Let `L` be an invertible sheaf on a scheme `X`, let `s₀, s₁, s₂` be global sections of `L` that
generate it, and let `W` be a Weierstrass curve over a ring `R` with a ring map
`c : R →+* Γ(X, ⊤)`. If on each chart where `sᵢ` does not vanish the three ratios `sⱼ / sᵢ`
satisfy the homogeneous Weierstrass equation of `W`, then the charts glue to a morphism from `X`
to the projective model of `W`. The gluing follows `InvertibleSheaf.projectiveMap`: on each
chart the morphism is the point of the cubic given by the ratios, and two charts agree on their
overlap because their ratio vectors differ by a unit.

## Main results

* `WeierstrassCurve.SectionEquation`: the Weierstrass equation for the section ratios on every
  chart.
* `WeierstrassCurve.projModelMapOfSections`: the glued morphism to the projective model.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.equation_sectionRatio_of_frame`: the Weierstrass
  equation for the coefficients of the sections in a local frame gives it for their ratios.
* `WeierstrassCurve.ι_projModelMapOfSections`: on each chart it is the point given by the
  ratios.
* `WeierstrassCurve.projModelMapOfSections_projι`: composing with the cubic immersion recovers
  the projective map defined by the three sections.
* `WeierstrassCurve.sectionEquation_iff_exists_comp_projι_eq`: the chart equations hold exactly
  when the projective map factors through the cubic.
* `WeierstrassCurve.eq_projModelMapOfSections_iff`: it is the only morphism with these
  restrictions to the charts.
* `WeierstrassCurve.projModelMapOfSections_preimage_basicOpen`: the inverse image of the chart
  where a homogeneous coordinate is invertible is the locus where the matching section generates.
* `WeierstrassCurve.projModelMapOfSections_projModelOver`: it lies over the base given by `c`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry.Scheme.Modules in
/-- **The Weierstrass equation in a local frame.** Let `V` lie in the chart where `s i`
generates `L`, and let `e` be a section of `L` over `V` with `s k = P k • e` on `V` for every `k`.
If `P` satisfies a projective Weierstrass equation over `Γ(X, V)`, so do the ratios `s k / s i`
restricted to `V`. -/
theorem equation_sectionRatio_of_frame {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Fin 3 → Γ(L.obj, ⊤)) (i : Fin 3) {V : X.Opens}
    (hV : V ≤ L.obj.nonvanishingLocus (s i)) (e : Γ(L.obj, V)) (P : Fin 3 → Γ(X, V))
    (hs : ∀ k, L.obj.presheaf.map V.leTop.op (s k) = P k • e)
    (W' : WeierstrassCurve.Projective Γ(X, V)) (hP : W'.Equation P) :
    W'.Equation ((X.presheaf.map (homOfLE hV).op).hom ∘ L.sectionRatio s i) := by
  -- Where `s i = P i • e` generates, both `P i` is invertible and `e` generates.
  have hle : V ≤ X.basicOpen (P i) ⊓ L.obj.nonvanishingLocus e := by
    have h := congrArg L.obj.nonvanishingLocus (hs i)
    rw [nonvanishingLocus_map, inf_eq_left.mpr hV, nonvanishingLocus_smul] at h
    exact h.le
  let ψ := (X.presheaf.map (homOfLE hV).op).hom
  have hinj := injective_smul_of_le_nonvanishingLocus (hle.trans inf_le_right)
  have hunit : IsUnit (P i) := X.toRingedSpace.isUnit_of_isUnit_germ V (P i) fun p hp ↦
    (X.mem_basicOpen _ p hp).mp (hle hp).1
  have hcoeff (k : Fin 3) : ψ (L.sectionRatio s i k) * P i = P k := by
    apply hinj
    dsimp only
    rw [mul_smul, ← hs i, ← hs k]
    exact L.map_sectionRatio_smul s i k hV
  have hv : P = P i • (ψ ∘ L.sectionRatio s i) := funext fun k ↦
    (hcoeff k).symm.trans (mul_comm _ _)
  exact (W'.equation_smul _ hunit).mp (hv ▸ hP)

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (W : WeierstrassCurve R)
  (L : InvertibleSheaf X) (s : Fin 3 → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))

/-- The homogeneous Weierstrass equation for three sections in their local trivializations. -/
abbrev SectionEquation : Prop :=
  ∀ i, (W.toProjective.map
    ((X.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op).hom.comp c)).Equation
      (L.sectionRatio s i)

variable (h : W.SectionEquation L s c)

/-- The morphism to the cubic on the chart trivialized by the `i`th section. -/
def localProjModelMap (i : Fin 3) : (L.obj.nonvanishingLocus (s i)).toScheme ⟶ W.projModel :=
  (L.obj.nonvanishingLocus (s i)).toSpecΓ ≫ W.projModelPoint _ (h i)
    (L.isUnit_sectionRatio_self s i)

/-- On its chart, the local morphism is the point of the cubic given by the section ratios. -/
theorem localProjModelMap_def (i : Fin 3) :
    W.localProjModelMap L s c h i = (L.obj.nonvanishingLocus (s i)).toSpecΓ ≫
      W.projModelPoint _ (h i) (L.isUnit_sectionRatio_self s i) :=
  (rfl)

private theorem localProjModelMap_compat (i j : Fin 3) :
    X.homOfLE (inf_le_left : L.obj.nonvanishingLocus (s i) ⊓
        L.obj.nonvanishingLocus (s j) ≤ L.obj.nonvanishingLocus (s i)) ≫
        W.localProjModelMap L s c h i =
      X.homOfLE (inf_le_right : L.obj.nonvanishingLocus (s i) ⊓
        L.obj.nonvanishingLocus (s j) ≤ L.obj.nonvanishingLocus (s j)) ≫
        W.localProjModelMap L s c h j := by
  let U := L.obj.nonvanishingLocus (s i) ⊓ L.obj.nonvanishingLocus (s j)
  rw [localProjModelMap_def, localProjModelMap_def,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]
  rw [← CommRingCat.ofHom_hom (X.presheaf.map (homOfLE (inf_le_left : U ≤ _)).op),
    ← CommRingCat.ofHom_hom (X.presheaf.map (homOfLE (inf_le_right : U ≤ _)).op),
    WeierstrassCurve.SpecMap_projModelPoint, WeierstrassCurve.SpecMap_projModelPoint]
  apply congrArg (U.toSpecΓ ≫ ·)
  apply WeierstrassCurve.projModelPoint_eq_projModelPoint_iff.mpr
  constructor
  · -- Both sides restrict `c` from `⊤` to `U`, through the two charts.
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc]
    exact congrArg (·.comp c) ((X.presheaf_map_homOfLE_comp inf_le_left le_top).trans
      (X.presheaf_map_homOfLE_comp inf_le_right le_top).symm)
  · -- The ratios are compared in `Γ(X, U)` itself, so the coefficient map is the identity.
    exact L.exists_units_smul_map_sectionRatio s j i inf_le_right inf_le_left (RingHom.id Γ(X, U))

variable (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

/-- A generating triple of sections satisfying the Weierstrass equation defines a morphism
to the projective cubic. -/
def projModelMapOfSections : X ⟶ W.projModel :=
  (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)).glueMorphisms
    (W.localProjModelMap L s c h)
    (Scheme.openCoverOfIsOpenCover_fst_comp_eq_snd_comp _ _ (W.localProjModelMap_compat L s c h))

/-- On a nonvanishing chart the morphism evaluates at the three section ratios. -/
@[reassoc (attr := simp)]
theorem ι_projModelMapOfSections (i : Fin 3) :
    (L.obj.nonvanishingLocus (s i)).ι ≫ W.projModelMapOfSections L s c h hcover =
      W.localProjModelMap L s c h i :=
  Scheme.Cover.ι_glueMorphisms (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)) _ _ i

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On each frame chart of three sections satisfying the chart equations, composing the
local map to the cubic with its immersion gives the local projective map. -/
@[simp]
theorem localProjModelMap_projι (i : Fin 3) :
    W.localProjModelMap L s c h i ≫ W.toProjective.homogeneousIdeal.projι =
      L.localProjectiveMap s c i := by
  let U := L.obj.nonvanishingLocus (s i)
  let j : W.projModel ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
    W.toProjective.homogeneousIdeal.projι
  -- View the cubic grading as the quotient grading to compose with the immersion.
  change W.localProjModelMap L s c h i ≫ j = _
  rw [localProjModelMap_def, L.localProjectiveMap_eq s c i]
  -- Express both chart maps over the global sections of the open subscheme.
  rw [Scheme.Opens.toSpecΓ, Category.assoc, ← CommRingCat.ofHom_hom U.topIso.inv,
    Category.assoc, W.SpecMap_projModelPoint_assoc]
  refine congrArg (U.toScheme.toSpecΓ ≫ ·) ?_
  rw [projModelPoint, Projective.awayEvalHom_def, Category.assoc]
  unfold j
  rw [HomogeneousIdeal.projι_def]
  refine (Proj.SpecMap_awayLift_awayι_comp_map W.toProjective.homogeneousIdeal.quotientGradingMk
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      W.toProjective.homogeneousIdeal.quotientGradingMk_surjective)
    (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos (W.toProjective.coord_mem_grading i)
    (HomogeneousIdeal.quotientGradingMk_apply _ _) _ _ ?_).trans ?_
  · erw [RingHom.comp_apply, HomogeneousIdeal.toRingHom_quotientGradingMk,
      Projective.evalHom_mk, MvPolynomial.eval₂_X]
    exact (L.isUnit_sectionRatio_self s i).map U.topIso.inv.hom
  -- The quotient evaluation sends each polynomial to its value on the same ratios.
  refine congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f) ≫ _)
    (HomogeneousLocalization.Away.lift_eq_of_forall_mem _ _ 1 (fun n p _ ↦ ?_)
      (MvPolynomial.X_mem_homogeneousSubmodule i) _ _)
  rw [Units.val_one, one_pow, one_mul, L.coordinateRingHom_def s c i, MvPolynomial.coe_eval₂Hom]
  erw [RingHom.comp_apply, HomogeneousIdeal.toRingHom_quotientGradingMk, Projective.evalHom_mk]
  -- Both restrictions are along the unique inclusion of the frame chart into the top open.
  rw [Subsingleton.elim U.leTop (homOfLE le_top)]
  rfl

-- The reassoc attribute leaves the left side left-associated here because the cubic
-- grading and its presentation as a quotient agree only after unfolding definitions.
/-- On a frame chart of three sections satisfying the chart equations, composing the
local map with the cubic immersion gives the local projective map even after postcomposition
by any morphism from the ambient projective plane. -/
@[simp]
theorem localProjModelMap_projι_assoc (i : Fin 3) {Y : Scheme.{u}}
    (g : Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R) ⟶ Y) :
    W.localProjModelMap L s c h i ≫ W.toProjective.homogeneousIdeal.projι ≫ g =
      L.localProjectiveMap s c i ≫ g :=
  (Category.assoc _ _ g).symm.trans
    (congrArg (· ≫ g) (W.localProjModelMap_projι L s c h i))

/-- Composing the map defined by three generating sections satisfying the chart equations
with the cubic immersion gives the projective map of those sections. -/
@[simp]
theorem projModelMapOfSections_projι :
    W.projModelMapOfSections L s c h hcover ≫ W.toProjective.homogeneousIdeal.projι =
      L.projectiveMap s c hcover :=
  (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)).hom_ext _ _ fun i ↦
    (W.ι_projModelMapOfSections_assoc L s c h hcover i _).trans
      ((W.localProjModelMap_projι L s c h i).trans (L.ι_projectiveMap s c hcover i).symm)

/-- For three generating sections satisfying the chart equations, composing the cubic map
with the immersion gives the same result as the projective map even after postcomposition
by any morphism from the ambient projective plane. -/
@[simp]
theorem projModelMapOfSections_projι_assoc {Y : Scheme.{u}}
    (g : Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R) ⟶ Y) :
    W.projModelMapOfSections L s c h hcover ≫ W.toProjective.homogeneousIdeal.projι ≫ g =
      L.projectiveMap s c hcover ≫ g :=
  (Category.assoc _ _ g).symm.trans
    (congrArg (· ≫ g) (W.projModelMapOfSections_projι L s c h hcover))

/-- The ratios of three generating sections satisfy the Weierstrass equation on every frame
chart exactly when their projective map factors through the projective model. -/
theorem sectionEquation_iff_exists_comp_projι_eq :
    W.SectionEquation L s c ↔
      ∃ p : X ⟶ W.projModel,
        p ≫ W.toProjective.homogeneousIdeal.projι = L.projectiveMap s c hcover := by
  refine ⟨fun h ↦ ⟨_, W.projModelMapOfSections_projι L s c h hcover⟩, ?_⟩
  rintro ⟨p, hp⟩ i
  have hmem : W.toProjective.polynomial ∈ W.toProjective.homogeneousIdeal.toIdeal := by
    rw [Projective.toIdeal_homogeneousIdeal]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hzero := L.coordinateRingHom_eq_zero_of_comp_projι_eq s c hcover hp
    hmem i
  rw [Projective.Equation, Projective.map_polynomial, MvPolynomial.eval_map]
  apply (ConcreteCategory.bijective_of_isIso (L.obj.nonvanishingLocus (s i)).topIso.inv).injective
  rw [map_zero, MvPolynomial.hom_eval₂ _ _ (L.obj.nonvanishingLocus (s i)).topIso.inv.hom]
  rw [L.coordinateRingHom_def, MvPolynomial.coe_eval₂Hom] at hzero
  -- Here the chart restriction uses `leTop`, the same inclusion as `homOfLE le_top`.
  exact hzero

/-- **Uniqueness of the morphism to the cubic.** A morphism to the projective model is the one
defined by the three sections exactly when, on each nonvanishing chart, it evaluates at the section
ratios. -/
theorem eq_projModelMapOfSections_iff (f : X ⟶ W.projModel) :
    f = W.projModelMapOfSections L s c h hcover ↔
      ∀ i, (L.obj.nonvanishingLocus (s i)).ι ≫ f = W.localProjModelMap L s c h i := by
  refine ⟨fun hf i ↦ hf ▸ W.ι_projModelMapOfSections L s c h hcover i, fun hf ↦ ?_⟩
  exact (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)).hom_ext _ _ fun i ↦
    (hf i).trans (W.ι_projModelMapOfSections L s c h hcover i).symm

/-- A homogeneous coordinate is invertible at the image of a point precisely where its
corresponding section generates the line bundle. -/
@[simp] theorem projModelMapOfSections_preimage_basicOpen (j : Fin 3) :
    W.projModelMapOfSections L s c h hcover ⁻¹ᵁ
        Proj.basicOpen W.toProjective.grading (W.toProjective.coord j) =
      L.obj.nonvanishingLocus (s j) := by
  let Z := Proj.basicOpen W.toProjective.grading (W.toProjective.coord j)
  have hlocal (i : Fin 3) : L.obj.nonvanishingLocus (s i) ⊓
      (W.projModelMapOfSections L s c h hcover ⁻¹ᵁ Z) =
      L.obj.nonvanishingLocus (s i) ⊓ L.obj.nonvanishingLocus (s j) := by
    let U := L.obj.nonvanishingLocus (s i)
    let a := (X.presheaf.map U.leTop.op).hom.comp c
    have hi := L.isUnit_sectionRatio_self s i
    have hpt : (W.projModelPoint a (h i) hi) ⁻¹ᵁ Z =
        PrimeSpectrum.basicOpen (L.sectionRatio s i j) := by
      ext x
      exact W.projModelPoint_mem_basicOpen_iff hi x j
    rw [Scheme.Opens.inf_preimage_eq_ι_image, W.ι_projModelMapOfSections,
      localProjModelMap_def, Scheme.Hom.comp_preimage, hpt,
      U.toSpecΓ_preimage_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf,
      L.basicOpen_sectionRatio, Scheme.Opens.opensRange_ι, inf_left_idem]
  exact (IsOpenCover.mk hcover).eq_of_forall_inf_eq hlocal

/-- The morphism defined by the three sections has the prescribed base morphism. -/
@[reassoc (attr := simp)]
theorem projModelMapOfSections_projModelOver :
    W.projModelMapOfSections L s c h hcover ≫ W.projModelOver =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) := by
  have hchart (i : Fin 3) : (L.obj.nonvanishingLocus (s i)).ι ≫
      W.projModelMapOfSections L s c h hcover ≫ W.projModelOver =
        (L.obj.nonvanishingLocus (s i)).ι ≫ X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) := by
    rw [W.ι_projModelMapOfSections_assoc L s c h hcover i, localProjModelMap_def, Category.assoc,
      projModelPoint_projModelOver, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc,
      ← Spec.map_comp, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom,
      Subsingleton.elim (L.obj.nonvanishingLocus (s i)).leTop (homOfLE le_top)]
  exact (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)).hom_ext _ _ hchart

end WeierstrassCurve
