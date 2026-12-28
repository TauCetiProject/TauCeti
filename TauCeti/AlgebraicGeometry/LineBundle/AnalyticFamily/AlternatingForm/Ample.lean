/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Coordinates
public import TauCeti.Analysis.Complex.AppellHumbert.AlternatingForm
import Mathlib.AlgebraicGeometry.Group.Abelian
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.Sections
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.Tensor
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.Sections
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding
import TauCeti.AlgebraicGeometry.LineBundle.Theta.Uniformization
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Hodge.WeightOne.ComplexTorus.AppellHumbert

/-!
# The form of an ample line bundle is a Riemann form

Let `A` be a proper geometrically integral group scheme over a field `k` with an algebra structure
on `ℂ`, let `e : V → A(ℂ)` be a uniformisation of its complex points, with kernel the full lattice
`L`, and let `N` be an ample line bundle on `A`. This file proves that the integral alternating form
`E` of `N` on `L` (`TauCeti.SchemePointTopology.IsUniformization.lineBundleForm`) is a Riemann form
for the complex torus `V / L`: its real extension satisfies `E (i v, i w) = E (v, w)` and
`E (i v, v) > 0` for `v ≠ 0`.

## The proof

* If sections of a line bundle `M` without common zero have theta coordinates for an Appell–Humbert
  datum `D`, the form of `M` is the integral form of `D`: the theta functions are multiplied by the
  factor of automorphy of `D` under translations.
* If the class of `N` satisfies the parallelogram law, a power `N ^ n` has sections that define an
  immersion into a projective space. These have theta coordinates for a positive `D`, so `n E` is a
  Riemann form, and hence so is `E`.
* In general `N ⊗ [-1]^* N` is ample and symmetric, so its class satisfies the parallelogram law by
  the theorem of the cube, and its form is `2 E`.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_eq_alternatingForm_of_thetaCoords`:
  the form of a line bundle with theta coordinates.
* `TauCeti.SchemePointTopology.IsUniformization.isRiemannForm_lineBundleForm_of_parallelogramLaw`:
  the form of an ample line bundle whose class satisfies the parallelogram law, on any group scheme
  locally of finite type over a ring.
* `TauCeti.SchemePointTopology.IsUniformization.isRiemannForm_lineBundleForm_of_isAmple`: the form
  of an ample line bundle is a Riemann form.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 4.1.
* D. Mumford, *Abelian Varieties*, §§1–3, 6.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing MonObj Multiplicative
open TauCeti.AlgebraicGeometry TauCeti.AutomorphicBundles

namespace TauCeti.SchemePointTopology.IsUniformization

/-- A morphism to an affine scheme is recovered from its map on global sections. -/
private theorem toSpecΓ_comp_specMap_appTop {k : Type} [CommRing k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) :
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom) = f := by
  change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) = f
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

section Theta

variable {k : Type} [CommRing k] [Algebra k ℂ] {A : Over (Spec (.of k))} [GrpObj A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)} {L : Submodule ℤ V}
  (h : IsUniformization e) (hL : e.ker = L.toAddSubgroup)

/-- **The form of a line bundle with theta coordinates.** If sections of `M` without common zero
have theta coordinates of type `D` along the uniformisation, then the form of `M` is the alternating
form of the factor of automorphy of `D`. -/
theorem lineBundleForm_eq_alternatingForm_of_thetaCoords {M : A.left.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M] {ι : Type*}
    {s : ι → Γ(M, ⊤)} (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) {D : AppellHumbertData L}
    {θ : V → ι → ℂ} (hθ : HasThetaCoordinates M s (fun z ↦ (e z).toMul.val) D θ) :
    h.lineBundleForm hL M =
      D.automorphyFactor.alternatingForm fun g ↦
        (D.differentiable_automorphyFactor g).continuous := by
  obtain ⟨T⟩ := nonempty_analyticTrivialization M h.isAnalyticFamilyAt_toMul
  have hex (z : V) : ∃ i, (e z).toMul.val (closedPoint ℂ) ∈ M.nonvanishingLocus (s i) :=
    TopologicalSpace.Opens.mem_iSup.1 (hs.ge trivial)
  refine h.lineBundleForm_eq_alternatingForm_of_family hL T (U := fun _ ↦ ⊤) s
    (w := fun i z ↦ θ z i)
    (fun i z _ ↦ (hθ.differentiable i).differentiableOn.analyticAt_of_finiteDimensional
      Filter.univ_mem)
    hex (fun z ↦ ?_) D.differentiable_automorphyFactor fun l i z _ ↦ ?_
  · obtain ⟨j, hj⟩ := hex z
    have hW := Scheme.preimage_eq_top_of_closedPoint_mem _ hj
    have hθj : θ z j ≠ 0 := (hθ.preimage_nonvanishingLocus_eq_top_iff z j).1 hW
    refine ⟨T.value (s j) z / θ z j, fun i _ ↦ ?_⟩
    -- Over the nonvanishing locus of `s j`, the section `s i` is a multiple of `s j`.
    let a : M.nonvanishingLocus (s j) ⟶ ⊤ := homOfLE le_top
    obtain ⟨r, hr⟩ := Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus
      (s := s j) le_rfl a (M.presheaf.map a.op (s i))
    have e₁ : T.value (s i) z = (e z).toMul.val.sectionValue r * T.value (s j) z := by
      rw [← T.value_res a (s i) hj, ← hr, T.value_smul, T.value_res a (s j) hj]
    have e₂ : θ z i = (e z).toMul.val.sectionValue r * θ z j := by
      have := congrArg (Scheme.ΓSpecIso (.of ℂ)).hom
        ((hθ.isHomogeneousCoordinates z).apply_eq_appLE_mul hW.ge hr.symm)
      rw [Scheme.Hom.sectionValue_of_preimage_eq_top _ hW]
      simpa using this
    change T.value (s i) z = T.value (s j) z / θ z j * θ z i
    rw [e₁, e₂, div_mul_eq_mul_div, eq_div_iff hθj]
    ring
  · change θ (z + l) i = (D.automorphyFactor (ofAdd l) z : ℂ) * θ z i
    rw [AppellHumbertData.coe_automorphyFactor_apply, toAdd_ofAdd]
    exact hθ.apply_add l z i

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- If sections of a line bundle without common zero have theta coordinates for a positive
Appell–Humbert datum, then the form of the line bundle is a Riemann form. -/
theorem isRiemannForm_lineBundleForm_of_thetaCoords {M : A.left.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M] {ι : Type*}
    {s : ι → Γ(M, ⊤)} (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) {D : AppellHumbertData L}
    (hD : D.IsPositive) {θ : V → ι → ℂ}
    (hθ : HasThetaCoordinates M s (fun z ↦ (e z).toMul.val) D θ) :
    (ComplexTorus.almostComplexStructure L).IsRiemannForm (h.lineBundleForm hL M) := by
  obtain ⟨B, hB, hBD⟩ := ComplexTorus.exists_isRiemannForm_of_isPositive hD
  have hE : h.lineBundleForm hL M = B := by
    rw [h.lineBundleForm_eq_alternatingForm_of_thetaCoords hL hs hθ]
    refine LinearMap.ext fun l ↦ LinearMap.ext fun m ↦ ?_
    have hlm := D.riemannForm_coe_eq_alternatingForm l m
    rw [← hBD, ComplexTorus.realForm_coe] at hlm
    exact_mod_cast hlm.symm
  rw [hE]
  exact hB

/-- **The form of an ample line bundle whose class satisfies the parallelogram law** is a Riemann
form, for a uniformised group scheme locally of finite type over a ring. For an abelian variety the
condition on the class is not needed: `isRiemannForm_lineBundleForm_of_isAmple`. -/
theorem isRiemannForm_lineBundleForm_of_parallelogramLaw [LocallyOfFiniteType A.hom]
    {N : InvertibleSheaf A.left} (hN : (LineBundleClass.mk N).IsAmple)
    (hNp : (LineBundleClass.mk N).ParallelogramLaw) :
    (ComplexTorus.almostComplexStructure L).IsRiemannForm (h.lineBundleForm hL N.obj) := by
  -- Sections of `N ^ d` with affine nonvanishing loci that cover `A`.
  obtain ⟨d, hd, S, haff, hS, hsec⟩ := N.exists_finset_nonvanishingLocus_eq_of_dvd hN
  choose t ht using fun U : S ↦ hsec d dvd_rfl hd U.val U.property
  have haff' (U : S) : IsAffineOpen ((N.objTensorPow d).obj.nonvanishingLocus (t U)) :=
    (congrArg IsAffineOpen (ht U)).mpr (haff U.val U.property)
  have hcov : ⨆ U : S, (N.objTensorPow d).obj.nonvanishingLocus (t U) = ⊤ :=
    (iSup_congr ht).trans ((sSup_eq_iSup' (S : Set A.left.Opens)).symm.trans hS)
  have : LocallyOfFiniteType (A.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appTop).hom)) := by
    rw [toSpecΓ_comp_specMap_appTop A.hom]
    infer_instance
  -- Sections of a further power define an immersion into a projective space over `k`.
  obtain ⟨n, hn, K, -, t', hu, himm⟩ := (N.objTensorPow d).exists_isImmersion_of_isAffineOpen t
    ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appTop).hom haff' hcov
  have hp : (LineBundleClass.mk ((N.objTensorPow d).objTensorPow n)).ParallelogramLaw := by
    rw [LineBundleClass.mk_objTensorPow, LineBundleClass.mk_objTensorPow]
    exact (hNp.pow d).pow n
  obtain ⟨D, θ, hD, hθ⟩ := exists_isPositive_hasThetaCoordinates_of_isUniformization
    (N := (N.objTensorPow d).objTensorPow n) h hL hp hu
  have hE : h.lineBundleForm hL ((N.objTensorPow d).objTensorPow n).obj =
      (d * n) • h.lineBundleForm hL N.obj := by
    rw [← lineBundleClassForm_ofMul_mk, LineBundleClass.mk_objTensorPow,
      LineBundleClass.mk_objTensorPow, ← pow_mul, ofMul_pow, map_nsmul,
      lineBundleClassForm_ofMul_mk]
  exact .of_nsmul (Nat.mul_pos hd hn)
    (hE ▸ h.isRiemannForm_lineBundleForm_of_thetaCoords hL hu hD hθ)

end Theta

section Ample

variable {k : Type} [Field k] [Algebra k ℂ] {A : Over (Spec (.of k))} [GrpObj A]
  [IsProper A.hom] [GeometricallyIntegral A.hom]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)} {L : Submodule ℤ V}
  [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The form of an ample line bundle is a Riemann form.** For an abelian variety `A` over a field
`k` with an algebra structure on `ℂ`, uniformised by `e : V → A(ℂ)` with kernel `L`, the integral
form of an ample line bundle is a Riemann form for the complex torus `V / L`. -/
theorem isRiemannForm_lineBundleForm_of_isAmple (h : IsUniformization e)
    (hL : e.ker = L.toAddSubgroup) {N : InvertibleSheaf A.left}
    (hN : (LineBundleClass.mk N).IsAmple) :
    (ComplexTorus.almostComplexStructure L).IsRiemannForm (h.lineBundleForm hL N.obj) := by
  have : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  have : IsIso ι[A].left := (Over.forget _).map_isIso ι[A]
  -- `P = N ⊗ [-1]^* N` is ample and symmetric.
  let P : InvertibleSheaf A.left :=
    InvertibleSheaf.tensorProduct N ((InvertibleSheaf.pullback ι[A].left).obj N)
  have hP : LineBundleClass.mk P =
      LineBundleClass.mk N * LineBundleClass.pullback ι[A].left (LineBundleClass.mk N) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk]
  have hample : (LineBundleClass.mk P).IsAmple := by
    rw [hP]
    exact hN.mul ((LineBundleClass.isAmple_pullback_iff_of_isIso _ _).2 hN)
  have hsym : LineBundleClass.pullback ι[A].left (LineBundleClass.mk P) =
      LineBundleClass.mk P := by
    rw [hP, LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, ← Over.comp_left,
      GrpObj.inv_comp_inv, Over.id_left, LineBundleClass.pullback_id, mul_comm]
  have hE : h.lineBundleForm hL P.obj = 2 • h.lineBundleForm hL N.obj := by
    rw [h.lineBundleForm_eq_of_iso hL (InvertibleSheaf.tensorProductObjIso _ _),
      h.lineBundleForm_tensorObj hL, two_nsmul]
    -- The sheaf underlying the pull-back of the line bundle is the pull-back of the sheaf.
    exact congrArg (h.lineBundleForm hL N.obj + ·) (h.lineBundleForm_pullback_inv hL N.obj)
  exact .of_nsmul two_pos (hE ▸ h.isRiemannForm_lineBundleForm_of_parallelogramLaw hL hample
    (LineBundleClass.parallelogramLaw_of_cubeClass_eq_one (LineBundleClass.cubeClass_eq_one _)
      hsym))

end Ample

end TauCeti.SchemePointTopology.IsUniformization
