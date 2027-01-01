/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveLineFibration.Basic
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Intersection
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Relative
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# The fibre degree of a line bundle on a fibration by projective lines

Let `p : X ⟶ Y` be a fibration by projective lines and let `L` be a line bundle on `X`. By
definition `L` has fibre degree `d` if there are charts of `p` forming an fpqc cover on which `L`
becomes `𝒪(d)`. This file shows that the charts do not matter: `L` has fibre degree `d` if and only
if it has degree `d` on every fibre `ℙ¹_K` over a point of `Y` with values in a field `K`
(`TauCeti.AlgebraicGeometry.hasFiberDegree_iff_forall_eulerDegree_eq`).

The degree on the fibre over a point with values in `K` does not depend on the identification of the
fibre with `ℙ¹_K`, and it does not change under extensions of `K`. After such an extension the point
lifts to a chart of the cover, where the degree can be computed. Conversely, a line
bundle on `ℙ¹_R` that has degree `d` on the fibre over a point of `Spec R` is isomorphic to `𝒪(d)`
over a neighbourhood of that point. Restricting charts to basic opens gives an fpqc cover
of the base on which finitely many line bundles with given fibre degrees become twisting sheaves.

## Main results

* `TauCeti.AlgebraicGeometry.HasFiberDegree.isInvertible`: a quasi-coherent module with a
  fibre degree is a line bundle.
* `TauCeti.AlgebraicGeometry.ProjectiveLineChart.exists_refinement`: the refinement of a given
  cover, and `TauCeti.AlgebraicGeometry.HasFiberDegree.exists_common_charts`: common charts for
  finitely many line bundles.
* `TauCeti.AlgebraicGeometry.HasFiberDegree.unique`: the fibre degree is unique if the base is not
  empty.
* `TauCeti.AlgebraicGeometry.HasFiberDegree.tensorObj` and
  `TauCeti.AlgebraicGeometry.HasFiberDegree.dual`: fibre degrees add under tensor products and
  change sign under duals of quasi-coherent modules.
* `AlgebraicGeometry.Scheme.Hom.hasFiberDegree_pullback_zero` and
  `AlgebraicGeometry.Scheme.Hom.hasFiberDegree_tensorUnit`: pullbacks of line bundles from the base
  and the structure sheaf have fibre degree zero.

## References

* The fibre criterion, the common refinement of charts and the degree formulas are adapted from
  Richard Eager's unpublished Lean formalization of Grassmannians.
* M. Demazure, *Une démonstration algébrique d'un théorème de Bott*, Invent. Math. 5 (1968),
  349–356, no. 1, for the degree of a line bundle on a locally trivial form of the projective line.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

universe v u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

/-! ### The fibrewise criterion -/

private lemma HasFiberDegree.exists_invertible_charts {L : X.Modules} {d : ℤ}
    (h : HasFiberDegree p L d) :
    ∃ (ι : Type u) (c : ι → ProjectiveLineChart p),
      Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈ Scheme.fpqcTopology Y ∧
      ∀ i, SheafOfModules.isInvertible _ ((Scheme.Modules.pullback (c i).total).obj L) := by
  obtain ⟨ι, c, hc, hL⟩ := hasFiberDegree_iff.mp h
  exact ⟨ι, c, hc, fun i ↦ (SheafOfModules.isInvertible _).prop_of_iso (hL i).some.symm
    inferInstance⟩

/-- A quasi-coherent module that has a fibre degree is a line bundle. -/
theorem HasFiberDegree.isInvertible {L : X.Modules} [L.IsQuasicoherent] {d : ℤ}
    (h : HasFiberDegree p L d) : SheafOfModules.isInvertible X L := by
  obtain ⟨ι, c, hc, hL⟩ := h.exists_invertible_charts
  unfold Sieve.ofArrows at hc
  rw [← GrothendieckTopology.mem_toPrecoverage_iff] at hc
  have hc' := Precoverage.mem_coverings_of_isPullback (J := Scheme.fpqcTopology.toPrecoverage)
    _ hc p _ _ fun i ↦ (c i).isPullback
  rw [GrothendieckTopology.mem_toPrecoverage_iff] at hc'
  rw [SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology _ hc']
  exact hL

/-- If `L` has fibre degree `d`, then `L` has degree `d` on every fibre
presented as a projective line over a field. -/
theorem HasFiberDegree.eulerDegree_eq {L : InvertibleSheaf X} {d : ℤ}
    (h : HasFiberDegree p L.obj d) {K : Type u} [Field K] {y : Spec (.of K) ⟶ Y}
    {t : projectiveLine K ⟶ X} (H : IsPullback t (projectiveLine K ↘ Spec (.of K)) p y) :
    ((LineBundleClass.mk L).pullback t).eulerDegree K = d := by
  obtain ⟨ι, c, hc, hL⟩ := hasFiberDegree_iff.mp h
  obtain ⟨Ω, _, f, hf⟩ := Scheme.exists_field_of_mem_fpqcTopology
    (Scheme.fpqcTopology.pullback_stable y hc)
  rw [Sieve.pullback_apply] at hf
  obtain ⟨i, a, hab⟩ := Sieve.ofArrows.exists hf
  let := (Spec.preimage a).hom.toAlgebra
  let := f.toAlgebra
  have H₁ := (projectiveLine.isPullback_baseChangeProjection_of_spec (c i).R a).flip.paste_horiz
    (c i).isPullback
  have H₂ := (projectiveLine.isPullback_baseChangeProjection K Ω).paste_horiz H
  rw [hab] at H₂
  have hi : (LineBundleClass.mk L).pullback (c i).total =
      projectiveLine.twistingSheafClass (c i).R d := by
    rw [LineBundleClass.pullback_mk, projectiveLine.twistingSheafClass_eq_mk,
      LineBundleClass.mk_eq_mk_iff]
    simpa only [InvertibleSheaf.pullback_obj_obj] using hL i
  rw [← LineBundleClass.eulerDegree_pullback (projectiveLine.isPullback_baseChangeProjection K Ω),
    LineBundleClass.pullback_comp, H₂.eulerDegree_pullback_eq H₁]
  rw [← LineBundleClass.intersectionNumber_def]
  exact
    projectiveLine.intersectionNumber_baseChangeProjection_comp_of_pullback_eq_twistingSheafClass
      (k := Ω) hi

namespace ProjectiveLineChart

/-- **Refinement of charts.** Suppose finitely many line bundles have the prescribed degrees
on every fibre presented as a projective line over a field. Any fpqc cover by charts admits
an fpqc refinement on which all these bundles become the corresponding twists. Each new chart
is the restriction of an original chart to a basic open `D(a)`. -/
theorem exists_refinement {ι : Type v} {c : ι → ProjectiveLineChart p}
    (hc : Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈ Scheme.fpqcTopology Y)
    {κ : Type*} [Finite κ] {L : κ → InvertibleSheaf X} {d : κ → ℤ}
    (hL : ∀ j ⦃K : Type u⦄ [Field K] ⦃y : Spec (.of K) ⟶ Y⦄ ⦃t : projectiveLine K ⟶ X⦄,
      IsPullback t (projectiveLine K ↘ Spec (.of K)) p y →
        ((LineBundleClass.mk (L j)).pullback t).eulerDegree K = d j) :
    ∃ (σ : Type (max u v)) (c' : σ → ProjectiveLineChart p),
      Sieve.ofArrows (fun k ↦ Spec (.of (c' k).R)) (fun k ↦ (c' k).base) ∈
        Scheme.fpqcTopology Y ∧
      ∀ k, (∃ (i : ι) (a : (c i).R) (_ : Algebra (c i).R (c' k).R), IsLocalization.Away a (c' k).R ∧
          (c' k).base = Spec.map (CommRingCat.ofHom (algebraMap (c i).R (c' k).R)) ≫ (c i).base ∧
          (c' k).total = projectiveLine.baseChangeProjection (c i).R (c' k).R ≫ (c i).total) ∧
        ∀ j, Nonempty ((Scheme.Modules.pullback (c' k).total).obj (L j).obj ≅ Proj.twistingSheaf
          (SymmetricAlgebra.homogeneousSubmodule (c' k).R (Fin 2 → (c' k).R)) (d j)) := by
  choose a ha e using fun i (P : PrimeSpectrum (c i).R) ↦
    projectiveLine.exists_notMem_forall_nonempty_iso_twistingSheaf (c i).R
      (fun j ↦ (InvertibleSheaf.pullback (c i).total).obj (L j)) (d := d) P fun j ↦ by
        rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
        exact hL j ((projectiveLine.isPullback_baseChangeProjection _ _).paste_horiz
          (c i).isPullback)
  have hspan (i : ι) : Ideal.span (Set.range (a i)) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.1 <| top_le_iff.1 fun P _ ↦
      TopologicalSpace.Opens.mem_iSup.2 ⟨P, ha i P⟩
  -- The ring of the chart `localizationAway _ a` is `Localization.Away a` by definition.
  -- Rewriting it fails, because the other fields of the chart depend on its ring.
  refine ⟨Σ i, PrimeSpectrum (c i).R, fun k ↦ (c k.1).localizationAway (a k.1 k.2),
    ofArrows_localizationAway_mem_fpqcTopology hc hspan, fun k ↦ ⟨⟨k.1, a k.1 k.2,
      inferInstanceAs (Algebra _ (Localization.Away (a k.1 k.2))),
      inferInstanceAs (IsLocalization.Away _ (Localization.Away (a k.1 k.2))),
      localizationAway_base _ _, localizationAway_total _ _⟩, fun j ↦ ?_⟩⟩
  rw [localizationAway_total]
  have he := e k.1 k.2 j
  rw [InvertibleSheaf.pullback_obj_obj] at he
  exact ⟨((Scheme.Modules.pullbackComp _ _).app (L j).obj).symm ≪≫ he.some⟩

end ProjectiveLineChart

/-- **Fibrewise criterion for the fibre degree.** A line bundle `L` on a fibration by projective
lines has fibre degree `d` if and only if it has degree `d` on every fibre `ℙ¹_K` over a point of
the base with values in a field `K`. -/
theorem hasFiberDegree_iff_forall_eulerDegree_eq [IsProjectiveLineFibration p]
    {L : InvertibleSheaf X} {d : ℤ} :
    HasFiberDegree p L.obj d ↔
      ∀ ⦃K : Type u⦄ [Field K] ⦃y : Spec (.of K) ⟶ Y⦄ ⦃t : projectiveLine K ⟶ X⦄,
        IsPullback t (projectiveLine K ↘ Spec (.of K)) p y →
          ((LineBundleClass.mk L).pullback t).eulerDegree K = d := by
  refine ⟨fun h K _ y t H ↦ h.eulerDegree_eq H, fun h ↦ ?_⟩
  obtain ⟨ι, c, hc⟩ := IsProjectiveLineFibration.exists_charts (p := p)
  obtain ⟨_, c', hc', h'⟩ := ProjectiveLineChart.exists_refinement hc (κ := Unit) fun _ ↦ h
  exact .of_charts c' hc' fun k ↦ (h' k).2 ()

/-- **Common charts.** Finitely many line bundles with fibre degrees along a fibration by projective
lines become twisting sheaves on the charts of one fpqc cover. -/
theorem HasFiberDegree.exists_common_charts [IsProjectiveLineFibration p] {κ : Type*} [Finite κ]
    {L : κ → InvertibleSheaf X} {d : κ → ℤ} (hL : ∀ j, HasFiberDegree p (L j).obj (d j)) :
    ∃ (ι : Type u) (c : ι → ProjectiveLineChart p),
      Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈ Scheme.fpqcTopology Y ∧
        ∀ i j, Nonempty ((Scheme.Modules.pullback (c i).total).obj (L j).obj ≅ Proj.twistingSheaf
          (SymmetricAlgebra.homogeneousSubmodule (c i).R (Fin 2 → (c i).R)) (d j)) := by
  obtain ⟨_, _, hc⟩ := IsProjectiveLineFibration.exists_charts (p := p)
  obtain ⟨ι, c, hc', h⟩ := ProjectiveLineChart.exists_refinement hc fun j _ _ _ _ ↦
    (hL j).eulerDegree_eq
  exact ⟨ι, c, hc', fun i ↦ (h i).2⟩

/-- **Uniqueness of the fibre degree.** Over a nonempty base, a module has at most one
fibre degree. -/
theorem HasFiberDegree.unique [Nonempty Y] {L : X.Modules} {d e : ℤ}
    (h : HasFiberDegree p L d) (h' : HasFiberDegree p L e) : d = e := by
  obtain ⟨ι, c, hc, hL⟩ := h.exists_invertible_charts
  obtain ⟨i, P, -⟩ := Scheme.jointlySurjective_of_mem_fpqcTopology hc (Classical.arbitrary Y)
  let P' : PrimeSpectrum (c i).R := P
  let L' : InvertibleSheaf (projectiveLine (c i).R) := ⟨_, hL i⟩
  have H := projectiveLine.isPullback_baseChangeProjection (c i).R P'.asIdeal.ResidueField
  exact (HasFiberDegree.eulerDegree_eq (L := L') (h.of_isPullback (c i).isPullback) H).symm.trans
    (HasFiberDegree.eulerDegree_eq (L := L') (h'.of_isPullback (c i).isPullback) H)

/-! ### Tensor products, duals and line bundles from the base -/

private lemma HasFiberDegree.tensorObj_of_invertible {L : InvertibleSheaf X} {M : X.Modules}
    {d e : ℤ} (hL : HasFiberDegree p L.obj d) (hM : HasFiberDegree p M e) :
    HasFiberDegree p (L.obj ⊗ M) (d + e) := by
  obtain ⟨ι, c, hc, h⟩ := hM.exists_invertible_charts
  refine .of_mem_fpqcTopology hc (fun i ↦ (c i).isPullback) fun i ↦ ?_
  let L' := (InvertibleSheaf.pullback (c i).total).obj L
  let M' : InvertibleSheaf (projectiveLine (c i).R) := ⟨_, h i⟩
  refine .of_iso ((hasFiberDegree_iff_forall_eulerDegree_eq (L := L'.tensorProduct M')).mpr
    fun K _ y t H ↦ ?_) (L'.tensorProductObjIso M' ≪≫
      Functor.Monoidal.μIso (Scheme.Modules.pullback (c i).total) L.obj M)
  rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul,
    LineBundleClass.eulerDegree_mul_of_isIntegral]
  rw [HasFiberDegree.eulerDegree_eq (L := L') (hL.of_isPullback (c i).isPullback) H,
    HasFiberDegree.eulerDegree_eq (L := M') (hM.of_isPullback (c i).isPullback) H]

/-- **Fibre degrees add under tensor products.** -/
theorem HasFiberDegree.tensorObj {L M : X.Modules} {d e : ℤ}
    (hL : HasFiberDegree p L d) (hM : HasFiberDegree p M e) :
    HasFiberDegree p (L ⊗ M) (d + e) := by
  obtain ⟨ι, c, hc, h⟩ := hL.exists_invertible_charts
  refine .of_mem_fpqcTopology hc (fun i ↦ (c i).isPullback) fun i ↦ ?_
  let L' : InvertibleSheaf (projectiveLine (c i).R) := ⟨_, h i⟩
  exact .of_iso (HasFiberDegree.tensorObj_of_invertible (L := L')
    (hL.of_isPullback (c i).isPullback) (hM.of_isPullback (c i).isPullback))
      (Functor.Monoidal.μIso (Scheme.Modules.pullback (c i).total) L M)

/-- **The dual of a quasi-coherent module of fibre degree `d` has fibre degree `-d`.** -/
theorem HasFiberDegree.dual {L : X.Modules} [L.IsQuasicoherent] {d : ℤ}
    (h : HasFiberDegree p L d) : HasFiberDegree p L.dual (-d) := by
  have := h.isProjectiveLineFibration
  let L' : InvertibleSheaf X := ⟨L, h.isInvertible⟩
  refine .of_iso ((hasFiberDegree_iff_forall_eulerDegree_eq (L := L'.dual)).mpr
    fun K _ y t H ↦ ?_) (eqToIso L'.dual_obj)
  rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
    LineBundleClass.eulerDegree_inv_of_isIntegral, HasFiberDegree.eulerDegree_eq (L := L') h H]

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **Line bundles pulled back from the base have fibre degree zero.** -/
@[simp]
theorem hasFiberDegree_pullback_zero (p : X ⟶ Y) [IsProjectiveLineFibration p]
    (N : InvertibleSheaf Y) :
    HasFiberDegree p ((Scheme.Modules.pullback p).obj N.obj) 0 := by
  refine .of_iso ((hasFiberDegree_iff_forall_eulerDegree_eq
    (L := (InvertibleSheaf.pullback p).obj N)).mpr fun K _ y t H ↦ ?_)
      (eqToIso (InvertibleSheaf.pullback_obj_obj p N))
  rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
  rw [← LineBundleClass.intersectionNumber_def]
  exact LineBundleClass.intersectionNumber_eq_zero_of_eq_comp K _ _ y H.w
    IsLocalRing.specializes_closedPoint _

/-- **The structure sheaf has fibre degree zero.** -/
@[simp]
theorem hasFiberDegree_tensorUnit (p : X ⟶ Y) [IsProjectiveLineFibration p] :
    HasFiberDegree p (𝟙_ X.Modules) 0 :=
  (hasFiberDegree_pullback_zero p (𝟙_ (InvertibleSheaf Y))).of_iso
    (Functor.Monoidal.εIso (Scheme.Modules.pullback p)).symm

end AlgebraicGeometry.Scheme.Hom
