/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.Scheme.Opens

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
* `WeierstrassCurve.Projective.equation_sectionRatio_of_frame`: the Weierstrass equation for the
  coefficients of the sections in a local frame gives it for their ratios.
* `WeierstrassCurve.ι_projModelMapOfSections`: on each chart it is the point given by the
  ratios.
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

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (W : WeierstrassCurve R)
  (L : InvertibleSheaf X) (s : Fin 3 → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))

/-- The homogeneous Weierstrass equation for three sections in their local trivializations. -/
abbrev SectionEquation : Prop :=
  ∀ i, (W.toProjective.map
    ((X.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op).hom.comp c)).Equation
      (L.sectionRatio s i)

open Scheme.Modules in
/-- **The Weierstrass equation in a local frame.** Let `V` lie in the chart where `s i`
generates `L`, and let `e` be a section of `L` over `V` with `s k = P k • e` on `V` for every `k`.
If `P` satisfies a projective Weierstrass equation over `Γ(X, V)`, so do the ratios `s k / s i`
restricted to `V`. -/
theorem Projective.equation_sectionRatio_of_frame (i : Fin 3) {V : X.Opens}
    (hV : V ≤ L.obj.nonvanishingLocus (s i)) (e : Γ(L.obj, V)) (P : Fin 3 → Γ(X, V))
    (hs : ∀ k, L.obj.presheaf.map V.leTop.op (s k) = P k • e)
    (W' : WeierstrassCurve.Projective Γ(X, V)) (hP : W'.Equation P) :
    W'.Equation ((X.presheaf.map (homOfLE hV).op).hom ∘ L.sectionRatio s i) := by
  have he : V ≤ L.obj.nonvanishingLocus e := by
    have h := congrArg L.obj.nonvanishingLocus (hs i)
    rw [nonvanishingLocus_map, inf_eq_left.mpr hV, nonvanishingLocus_smul] at h
    exact h.le.trans inf_le_right
  let ψ := (X.presheaf.map (homOfLE hV).op).hom
  have hgen : V ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map V.leTop.op (s i)) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl hV
  have hinj := injective_smul_of_le_nonvanishingLocus he
  have hunit : IsUnit (P i) := by
    obtain ⟨v, hv⟩ := surjective_smul_of_le_nonvanishingLocus hgen e
    have h' : v * P i = 1 := by
      apply hinj
      dsimp only
      rw [mul_smul, ← hs i, one_smul]
      exact hv
    exact isUnit_of_dvd_one ⟨v, h'.symm.trans (mul_comm _ _)⟩
  have hcoeff (k : Fin 3) : ψ (L.sectionRatio s i k) * P i = P k := by
    apply hinj
    dsimp only
    rw [mul_smul, ← hs i, ← hs k]
    exact L.map_sectionRatio_smul s i k hV
  have hv : P = P i • (ψ ∘ L.sectionRatio s i) := funext fun k ↦
    (hcoeff k).symm.trans (mul_comm _ _)
  exact (W'.equation_smul _ hunit).mp (hv ▸ hP)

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
  let a : Fin 3 → Γ(X, U) := fun k ↦
    X.presheaf.map (homOfLE inf_le_left).op (L.sectionRatio s i k)
  let b : Fin 3 → Γ(X, U) := fun k ↦
    X.presheaf.map (homOfLE inf_le_right).op (L.sectionRatio s j k)
  have hratio (k : Fin 3) : a j * b k = a k :=
    L.sectionRatio_mul_sectionRatio s j i k inf_le_right inf_le_left
  have hu : IsUnit (a j) := IsUnit.of_mul_eq_one (b i) <| by
    rw [hratio]
    simp [a]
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
  · refine ⟨hu.unit, funext fun k ↦ ?_⟩
    rw [Function.comp_apply, Pi.smul_apply, Function.comp_apply, Units.smul_def, smul_eq_mul,
      hu.unit_spec]
    exact (hratio k).symm

variable (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

/-- A generating triple of sections satisfying the Weierstrass equation defines a morphism
to the projective cubic. -/
def projModelMapOfSections : X ⟶ W.projModel :=
  (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)).glueMorphisms
    (W.localProjModelMap L s c h) (by
      intro i j
      -- The cover's overlap maps are the two pullback projections, as in `projectiveMap`.
      change pullback.fst (L.obj.nonvanishingLocus (s i)).ι _ ≫ _ =
        pullback.snd _ (L.obj.nonvanishingLocus (s j)).ι ≫ _
      rw [← cancel_epi (isPullback_opens_inf _ _).isoPullback.hom,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
      exact W.localProjModelMap_compat L s c h i j)

/-- On a nonvanishing chart the morphism evaluates at the three section ratios. -/
@[reassoc (attr := simp)]
theorem ι_projModelMapOfSections (i : Fin 3) :
    (L.obj.nonvanishingLocus (s i)).ι ≫ W.projModelMapOfSections L s c h hcover =
      W.localProjModelMap L s c h i :=
  Scheme.Cover.ι_glueMorphisms (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)) _ _ i

/-- **Uniqueness of the morphism to the cubic.** A morphism to the projective model is the one
defined by the three sections exactly when, on each nonvanishing chart, it evaluates at the section
ratios. -/
theorem eq_projModelMapOfSections_iff (f : X ⟶ W.projModel) :
    f = W.projModelMapOfSections L s c h hcover ↔
      ∀ i, (L.obj.nonvanishingLocus (s i)).ι ≫ f = W.localProjModelMap L s c h i := by
  refine ⟨fun hf i ↦ hf ▸ W.ι_projModelMapOfSections L s c h hcover i, fun hf ↦ ?_⟩
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Opens.mem_top x))
  exact ⟨_, hi, (hf i).trans (W.ι_projModelMapOfSections L s c h hcover i).symm⟩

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
    rw [← Scheme.Opens.opensRange_ι (L.obj.nonvanishingLocus (s i)),
      ← Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.comp_preimage,
      W.ι_projModelMapOfSections, localProjModelMap_def, Scheme.Hom.comp_preimage, hpt,
      U.toSpecΓ_preimage_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf,
      L.basicOpen_sectionRatio, Scheme.Opens.opensRange_ι, inf_left_idem]
  ext x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Opens.mem_top x))
  have hx := congrArg (fun U : X.Opens ↦ x ∈ U) (hlocal i)
  -- Express the extensionality goal in open-set membership before cancelling the chart.
  change x ∈ (W.projModelMapOfSections L s c h hcover ⁻¹ᵁ Z) ↔ x ∈ L.obj.nonvanishingLocus (s j)
  simpa only [Opens.mem_inf, hi, true_and] using Iff.of_eq hx

/-- The morphism defined by the three sections has the prescribed base morphism. -/
@[reassoc (attr := simp)]
theorem projModelMapOfSections_projModelOver :
    W.projModelMapOfSections L s c h hcover ≫ W.projModelOver =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) := by
  -- It is enough to compare the two sides on the charts, which cover `X`.
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Opens.mem_top x))
  refine ⟨_, hi, ?_⟩
  rw [W.ι_projModelMapOfSections_assoc L s c h hcover i, localProjModelMap_def, Category.assoc,
    projModelPoint_projModelOver, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc,
    ← Spec.map_comp, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom,
    Subsingleton.elim (L.obj.nonvanishingLocus (s i)).leTop (homOfLE le_top)]

end WeierstrassCurve
