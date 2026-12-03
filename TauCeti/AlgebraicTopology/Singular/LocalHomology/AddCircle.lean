/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real

/-!
# Fundamental classes of circles and tori

For a positive period `p`, the circuit class `AddCircle.fundamentalClass p ∈ H₁(ℝ / pℤ; ℤ)`, the
class of the loop `t ↦ [t p]`, is an integral fundamental class of the circle in the sense of
`TauCeti.IsFundamentalClass` (`AddCircle.isFundamentalClass_fundamentalClass`). Indeed the circle
is a compact oriented manifold, so it has an integral fundamental class, and every class of
`H₁(ℝ / pℤ; ℤ)` is an integer multiple of the circuit class
(`AddCircle.eq_firstHomologyAddEquiv_zsmul_fundamentalClass`); a class with a fundamental multiple
is itself fundamental.

The cross product of fundamental classes of compact connected manifolds is a fundamental class of
their product (`TauCeti.IsFundamentalClass.singularHomologyCross`), so for positive periods `p`
and `q` the class `[ℝ / pℤ] × [ℝ / qℤ]` of the parameter torus
(`TauCeti.addCircleProdFundamentalClass`) is a fundamental class of the torus
(`TauCeti.isFundamentalClass_addCircleProdFundamentalClass`).

The integral fundamental class of an oriented manifold,
`TauCeti.HomologicalOrientation.fundamentalClass`, has coefficients in `ULift ℤ`; it is carried
to the coefficients `ℤ` of `TauCeti.singularChains ℤ` along `TauCeti.integralCoeffIso`, which
preserves fundamental classes (`TauCeti.isFundamentalClass_singularHomologyFunctor_map_app_iff`).

**The sign.** Of the two orientations of the circle, the positive orientation
`AddCircle.orientation p`, on which the time form `dt_p` is positive, has integral fundamental
class **minus** the circuit class
(`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`), and the reversed
orientation has fundamental class the circuit class
(`AddCircle.intFundamentalClass_toHomologicalOrientation_neg_orientation`). The fundamental class
is determined by its image in the local homology at one point. At `[p / 2]` the local orientation
of `AddCircle.orientation p` is the image under the quotient map `ℝ → ℝ / pℤ` of the local
orientation of the positive orientation of `ℝ` at `p / 2`, since the quotient map read in charts
has derivative `1`
(`OpenPartialHomeomorph.localHomologyMap_restrict_localOrientationOfOrientedChart`). That local
orientation is minus the class of the increasing path `t ↦ t p`
(`TauCeti.coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom`), which the quotient map
sends to the image of the circuit simplex. The sign is thus the convention for the local
orientations of `ℝ`, inherited from the generator `[-1] - [1]` of the reduced homology of the
zero-sphere of `ℝ`.

**Products with a circle.** For a compact oriented manifold `N`, the product of the reversed
orientation of `ℝ / pℤ` with the orientation of `N` has integral fundamental class
`[ℝ / pℤ] × [N]_ℤ`, and its image under `𝟙 × g` for a map `g : N → Y` is `[ℝ / pℤ] × g_*[N]_ℤ`
(`AddCircle.map_prodMap_intFundamentalClass_prod`). This is the class against which the cup
pairing of `(ℝ / pℤ) × Y` is computed.

## Main results

* `AddCircle.isFundamentalClass_fundamentalClass`: the circuit class of a circle of positive
  period is a fundamental class.
* `AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`: the positive orientation
  of `ℝ / pℤ` has integral fundamental class `-[ℝ / pℤ]`.
* `AddCircle.intFundamentalClass_toHomologicalOrientation_neg_orientation`: the reversed
  orientation of `ℝ / pℤ` has integral fundamental class the circuit class `[ℝ / pℤ]`.
* `AddCircle.map_prodMap_intFundamentalClass_prod`: the image of the fundamental class of
  `ℝ / pℤ × N` under `𝟙 × g` is `[ℝ / pℤ] × g_*[N]_ℤ`.
* `TauCeti.isFundamentalClass_addCircleProdFundamentalClass`: the class of the parameter torus of
  two positive periods is a fundamental class.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace AddCircle

open TauCeti

variable (p : ℝ) [Fact (0 < p)]

/-- **The circuit class of a circle is a fundamental class.** For a positive period `p`, the
class of the loop `t ↦ [t p]` is an integral fundamental class of `ℝ / pℤ`. -/
theorem isFundamentalClass_fundamentalClass :
    IsFundamentalClass (M := AddCircle p) (N := ModuleCat.of ℤ ℤ) (fundamentalClass p) := by
  have h1 : finrank ℝ ℝ = 0 + 1 := by simp
  -- The fundamental class of the oriented circle, with coefficients carried from `ULift ℤ` to `ℤ`.
  set ν := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map integralCoeffIso.hom).app
    (TopCat.of (AddCircle p))
    ((((AddCircle.orientation p).toHomologicalOrientation h1).fundamentalClass h1))
  have hν : IsFundamentalClass ν :=
    (isFundamentalClass_singularHomologyFunctor_map_app_iff integralCoeffIso _).2
      (HomologicalOrientation.isFundamentalClass_fundamentalClass _ h1)
  -- `ν` is an integer multiple of the circuit class.
  rw [eq_firstHomologyAddEquiv_zsmul_fundamentalClass p ν, ← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]
    at hν
  exact IsFundamentalClass.of_smul hν

/-! ### The fundamental class of the positive orientation -/

/-- The open interval `(-p / 2, 3 p / 2)` of `ℝ`. It contains the segment `[0, p]` traced by the
circuit, and it meets the fibre of the quotient map `ℝ → ℝ / pℤ` over `[p / 2]` only in `p / 2`
(`AddCircle.eq_half_of_mem_circuitInterval`). -/
private abbrev circuitInterval : Set ℝ := Set.Ioo (-(p / 2)) (p + p / 2)

/-- The point `p / 2` of `AddCircle.circuitInterval p`. -/
private abbrev circuitIntervalHalf : circuitInterval p :=
  ⟨p / 2, by have : 0 < p := Fact.out; constructor <;> linarith⟩

/-- The increasing path `t ↦ t p` in `AddCircle.circuitInterval p`, which lifts the circuit. -/
private def circuitLift : C(unitInterval, circuitInterval p) :=
  ⟨fun t ↦ ⟨(t : ℝ) * p, by
    have : 0 < p := Fact.out
    constructor <;> nlinarith [t.property.1, t.property.2]⟩, by fun_prop⟩

/-- The endpoints of `AddCircle.circuitLift p` avoid `p / 2`. -/
private theorem circuitLift_mem_of_endpoint {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    circuitLift p t ∈ ({circuitIntervalHalf p}ᶜ : Set _) := fun h ↦ by
  have : 0 < p := Fact.out
  have h' : (t : ℝ) * p = p / 2 := congrArg Subtype.val h
  rcases ht with rfl | rfl
  · rw [Set.Icc.coe_zero, zero_mul] at h'
    linarith
  · rw [Set.Icc.coe_one, one_mul] at h'
    linarith

private theorem circuitLift_zero_mem : circuitLift p 0 ∈ ({circuitIntervalHalf p}ᶜ : Set _) :=
  circuitLift_mem_of_endpoint p (.inl rfl)

private theorem circuitLift_one_mem : circuitLift p 1 ∈ ({circuitIntervalHalf p}ᶜ : Set _) :=
  circuitLift_mem_of_endpoint p (.inr rfl)

omit [Fact (0 < p)] in
/-- A point of `(-p / 2, 3 p / 2)` with the same class as `p / 2` in `ℝ / pℤ` is `p / 2`. -/
private theorem eq_half_of_mem_circuitInterval {z : ℝ} (hz : z ∈ circuitInterval p)
    (h : (z : AddCircle p) = ((p / 2 : ℝ) : AddCircle p)) : z = p / 2 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  rw [zsmul_eq_mul] at hk
  -- `|k p| = |p / 2 - z| < p`, so `k = 0`.
  have hk₁ : k < 1 := by
    have : (k : ℝ) < 1 := by
      by_contra hc
      nlinarith [hz.1, hz.2]
    exact_mod_cast this
  have hk₂ : -1 < k := by
    have : (-1 : ℝ) < k := by
      by_contra hc
      nlinarith [hz.1, hz.2]
    exact_mod_cast this
  obtain rfl : k = 0 := by omega
  rw [Int.cast_zero, zero_mul] at hk
  linarith

/-- The restriction of the quotient map `ℝ → ℝ / pℤ` to `AddCircle.circuitInterval p`. -/
private abbrev circuitIntervalMap : C(circuitInterval p, AddCircle p) :=
  (⟨((↑) : ℝ → AddCircle p), continuous_quotient_mk'⟩ : C(ℝ, AddCircle p)).restrict _

private theorem circuitIntervalMap_preimage :
    circuitIntervalMap p ⁻¹' {((p / 2 : ℝ) : AddCircle p)} ⊆ {circuitIntervalHalf p} :=
  fun z hz ↦ Subtype.ext (eq_half_of_mem_circuitInterval p z.property (Set.mem_singleton_iff.1 hz))

/-- **Excision step.** Read in `AddCircle.circuitInterval p`, the local orientation at `p / 2` of
the positive orientation of `ℝ` is minus the class of the path `t ↦ t p`
(`TauCeti.coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom`). -/
private theorem coe_localOrientationEquiv_symm_circuitInterval :
    ((isOpen_Ioo.isOpenEmbedding_subtypeVal.localOrientationEquiv (circuitIntervalHalf p) 1).symm
      ((OpenPartialHomeomorph.refl ℝ).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source (p / 2))
        (Basis.singleton (Fin 1) ℝ).orientation (by simp))).val =
      -(cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (circuitLift p) (circuitLift_zero_mem p) (circuitLift_one_mem p)) _ 1).hom
        (ULift.up 1) := by
  have hp : 0 < p := Fact.out
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set γR : C(unitInterval, ℝ) := ⟨fun t ↦ (t : ℝ) * p, by fun_prop⟩
  have hγR₀ : γR 0 < p / 2 := by simp [γR]; linarith
  have hγR₁ : p / 2 < γR 1 := by simp [γR]; linarith
  have hj : Topology.IsOpenEmbedding (Subtype.val : circuitInterval p → ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  -- The inclusion of the interval carries the class of the lifted path to that of `γR`.
  have hg : cubeRelClass R ≫ TopPair.singularHomologyMap
      (pathPairHom (circuitLift p) (circuitLift_zero_mem p) (circuitLift_one_mem p)) R 1 ≫
      (localHomologyIsoOfIsOpenEmbedding R hj (circuitIntervalHalf p) 1).hom =
      cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {p / 2}ᶜ) γR (Set.mem_compl_singleton_iff.2 hγR₀.ne)
          (Set.mem_compl_singleton_iff.2 hγR₁.ne')) R 1 := by
    have hγ : (ConcreteCategory.hom (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).comp
        (circuitLift p) = γR := by
      ext t
      simp [circuitLift, γR]
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_def,
      ← TopPair.singularHomologyMap_comp, pathPairHom_comp_ofSubsetMap]
    simp only [hγ]
  rw [Topology.IsOpenEmbedding.coe_localOrientationEquiv_symm]
  rw [coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom γR hγR₀ hγR₁]
  rw [← hg, ← Category.assoc, ConcreteCategory.comp_apply, ← map_neg, Iso.hom_inv_id_apply]

/-- **Quotient step.** The quotient map carries the class of the path `t ↦ t p` of
`AddCircle.circuitInterval p` to the image of the class of the circuit simplex. -/
private theorem cubeRelClass_pathPairHom_circuitLift_localHomologyMap :
    cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (circuitLift p) (circuitLift_zero_mem p) (circuitLift_one_mem p)) _ 1 ≫
        localHomologyMap _ (circuitIntervalMap p) (circuitIntervalMap_preimage p) 1 =
      SSet.ιHomology₁ (ModuleCat.of ℤ (ULift.{0} ℤ)) _ (circuitSimplex p)
          (δ_zero_circuitSimplex_eq_δ_one p) ≫
        (TopPair.ofSubset ({((p / 2 : ℝ) : AddCircle p)}ᶜ :
          Set (TopCat.of (AddCircle p)))).singularHomologyπ _ 1 := by
  have hloop : ((ConcreteCategory.hom (TopCat.ofHom (circuitIntervalMap p))).comp
      (circuitLift p)) 0 =
      ((ConcreteCategory.hom (TopCat.ofHom (circuitIntervalMap p))).comp (circuitLift p)) 1 := by
    simp [circuitLift, circuitIntervalMap, AddCircle.coe_period]
  have hsimp : TopCat.simplex₁ ((ConcreteCategory.hom (TopCat.ofHom (circuitIntervalMap p))).comp
      (circuitLift p)) = circuitSimplex p := by
    rw [circuitSimplex_def]
    congr 1
    ext t
    simp [circuitLift, circuitIntervalMap, zsmulLoop]
  rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp, pathPairHom_comp_ofSubsetMap,
    cubeRelClass_singularHomologyMap_pathPairHom_of_eq _ _ _ _ hloop]
  simp only [hsimp]

/-- At the point `[p / 2]`, the local orientation of the positive orientation of `ℝ / pℤ` is minus
the image of the class of the circuit simplex. It is the image of the local orientation of `ℝ` at
`p / 2` under the quotient map, which read in the chart at `[p / 2]` has derivative `1`. -/
private theorem coe_toHomologicalOrientation_orientation_apply_half :
    ((AddCircle.orientation p).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1)
        ((p / 2 : ℝ) : AddCircle p)).val =
      -(SSet.ιHomology₁ (ModuleCat.of ℤ (ULift.{0} ℤ)) _ (circuitSimplex p)
          (δ_zero_circuitSimplex_eq_δ_one p) ≫
        (TopPair.ofSubset ({((p / 2 : ℝ) : AddCircle p)}ᶜ :
          Set (TopCat.of (AddCircle p)))).singularHomologyπ _ 1).hom (ULift.up 1) := by
  have h1 : finrank ℝ ℝ = 0 + 1 := by simp
  set y : AddCircle p := ((p / 2 : ℝ) : AddCircle p)
  set f : C(ℝ, AddCircle p) := ⟨((↑) : ℝ → AddCircle p), continuous_quotient_mk'⟩
  -- Read in the identity chart and the chart at `y`, the quotient map has derivative `1`, so it
  -- carries the local orientation of `ℝ` at `p / 2` to that of `ℝ / pℤ` at `y`.
  have hf : HasFDerivAt ((chartAt ℝ y) ∘ f ∘ (OpenPartialHomeomorph.refl ℝ).symm)
      (ContinuousLinearMap.id ℝ ℝ) (OpenPartialHomeomorph.refl ℝ (p / 2)) :=
    hasFDerivAt_chartAt_comp_coe (f := id) (hasMFDerivAt_id _)
  have key := OpenPartialHomeomorph.localHomologyMap_restrict_localOrientationOfOrientedChart
    (Basis.singleton (Fin 1) ℝ).orientation h1 (OpenPartialHomeomorph.refl ℝ)
    (chartAt ℝ y) f (OpenPartialHomeomorph.mem_refl_source _) (mem_chart_source ℝ y) isOpen_Ioo
    (circuitIntervalHalf p).property (fun z hz ↦ eq_half_of_mem_circuitInterval p hz) hf
    (by simp)
  have hdet : (ContinuousLinearMap.id ℝ ℝ).det = 1 := LinearMap.det_id
  rw [hdet, sign_one, SignType.coe_one, one_smul] at key
  rw [Manifold.Orientation.toHomologicalOrientation_apply, localOrientationOfManifoldOrientation_eq]
  rw [orientationAt_orientation]
  rw [← key]
  -- The local orientation of `ℝ`, read in the interval, is minus the class of the lifted circuit.
  rw [coe_localOrientationEquiv_symm_circuitInterval p, map_neg, ← ConcreteCategory.comp_apply]
  rw [Category.assoc]
  rw [cubeRelClass_pathPairHom_circuitLift_localHomologyMap p]

/-- **The fundamental class of the positive orientation of a circle**, with coefficients in
`ULift ℤ`: it is minus the class of the circuit simplex `t ↦ [t p]`
(`AddCircle.circuitSimplex`). -/
theorem fundamentalClass_toHomologicalOrientation_orientation :
    ((AddCircle.orientation p).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1)
        ).fundamentalClass (by simp) =
      -(SSet.ιHomology₁ (ModuleCat.of ℤ (ULift.{0} ℤ)) _ (circuitSimplex p)
          (δ_zero_circuitSimplex_eq_δ_one p)).hom
        (ULift.up 1) := by
  set o := (AddCircle.orientation p).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1)
  set c := (SSet.ιHomology₁ (ModuleCat.of ℤ (ULift.{0} ℤ)) _ (circuitSimplex p)
    (δ_zero_circuitSimplex_eq_δ_one p)).hom
      (ULift.up 1)
  -- The class `c` is a multiple `m • [ℝ / pℤ]` of the fundamental class; at `[p / 2]` its image is
  -- minus the local orientation, so `m = -1`.
  obtain ⟨m, hm⟩ := o.exists_eq_zsmul_fundamentalClass (by simp) c
  have hloc := congrArg (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
    ((p / 2 : ℝ) : AddCircle p) 1) hm
  rw [map_zsmul, HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass,
    singularHomologyToLocalHomology_eq_singularHomologyπ] at hloc
  have h := coe_toHomologicalOrientation_orientation_apply_half p
  have h2 : (o ((p / 2 : ℝ) : AddCircle p)).val =
      -(m • (o ((p / 2 : ℝ) : AddCircle p)).val) := by
    rw [← hloc]
    exact h
  have hm' : m = -1 := by
    have h' := o.zsmul_left_injective (by simp) ((p / 2 : ℝ) : AddCircle p)
      (a₁ := 1) (a₂ := -m) (by
        beta_reduce
        rw [one_smul, neg_zsmul]
        exact h2)
    omega
  rw [hm', neg_one_zsmul] at hm
  exact neg_eq_iff_eq_neg.mp hm.symm

/-- **The positive orientation of a circle has fundamental class minus the circuit class.** For
`p > 0`, the integral fundamental class of `ℝ / pℤ` for its positive orientation
`AddCircle.orientation p`, on which the time form `dt_p` is positive, is `-[ℝ / pℤ]`, minus the
class `AddCircle.fundamentalClass p` of the loop `t ↦ [t p]`. The sign comes from the convention
for the local orientations of `ℝ`
(`TauCeti.coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom`). -/
theorem intFundamentalClass_toHomologicalOrientation_orientation :
    ((AddCircle.orientation p).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1)
        ).intFundamentalClass (by simp) = -fundamentalClass p := by
  rw [HomologicalOrientation.intFundamentalClass_def,
    fundamentalClass_toHomologicalOrientation_orientation]
  -- `erw`: the change of coefficients is stated with `singularHomologyFunctor`, and the class it
  -- is applied to with `SSet.homology`, which agree only after unfolding.
  erw [map_neg]
  rw [← ιHomology₁_circuitSimplex]
  congr 1
  have h := congr($(SSet.ιHomology₁_coefficient_naturality uliftIntIso.hom _ (circuitSimplex p)
    (δ_zero_circuitSimplex_eq_δ_one p)).hom
    (ULift.up 1))
  refine h.trans ?_
  rw [ConcreteCategory.comp_apply]
  exact congrArg _ (uliftIntIso_hom_apply (ULift.up 1))

/-- **The orientation of a circle with fundamental class the circuit class.** For `p > 0`, the
reversed orientation `-AddCircle.orientation p` of `ℝ / pℤ` has integral fundamental class the
circuit class `[ℝ / pℤ] = AddCircle.fundamentalClass p` of the loop `t ↦ [t p]`. -/
theorem intFundamentalClass_toHomologicalOrientation_neg_orientation :
    ((-AddCircle.orientation p).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1)
        ).intFundamentalClass (by simp) = fundamentalClass p := by
  rw [Manifold.Orientation.toHomologicalOrientation_neg,
    HomologicalOrientation.intFundamentalClass_neg,
    intFundamentalClass_toHomologicalOrientation_orientation]
  exact neg_neg _

/-- **The fundamental class of a product with a circle.** Let `N` be a compact oriented
`m`-manifold, and give `ℝ / pℤ × N` the product of the reversed orientation of `ℝ / pℤ`, whose
fundamental class is the circuit class `[ℝ / pℤ]`, with the orientation of `N`, for any charted
space structure modelled on `ℝ × E`. For a map `g : N → Y`, the image of the integral fundamental
class of `ℝ / pℤ × N` under `𝟙 × g` is the cross product `[ℝ / pℤ] × g_*[N]_ℤ`. -/
theorem map_prodMap_intFundamentalClass_prod {N E : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E N] [ChartedSpace (ℝ × E) (AddCircle p × N)] {m : ℕ}
    (o : HomologicalOrientation N E m) (hm : finrank ℝ E = m) {Y : Type} [TopologicalSpace Y]
    (g : C(N, Y)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 + m)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ((ContinuousMap.id (AddCircle p)).prodMap g) :
          TopCat.of (AddCircle p × N) ⟶ TopCat.of (AddCircle p) ⊗ TopCat.of Y)).hom
        ((HomologicalOrientation.prod (by simp)
          ((-AddCircle.orientation p).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
          o).intFundamentalClass (by rw [finrank_prod, hm]; simp)) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) 1 m (1 + m)
        rfl (fundamentalClass p)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (o.intFundamentalClass hm)) := by
  rw [HomologicalOrientation.intFundamentalClass_prod (by simp) hm,
    intFundamentalClass_toHomologicalOrientation_neg_orientation]
  have h := TopCat.singularHomologyCrossBilinear_naturality ℤ (𝟙 (TopCat.of (AddCircle p)))
    (TopCat.ofHom g) 1 m (1 + m) rfl (fundamentalClass p) (o.intFundamentalClass hm)
  rw [TopCat.hom_id, ContinuousMap.singularHomologyMap_id,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at h
  exact h

end AddCircle

namespace TauCeti

variable (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]

/-- **The class of a torus is a fundamental class.** For positive periods `p` and `q`, the cross
product `[ℝ / pℤ] × [ℝ / qℤ]` of the circuit classes is an integral fundamental class of the torus
`ℝ / pℤ × ℝ / qℤ`. -/
theorem isFundamentalClass_addCircleProdFundamentalClass :
    IsFundamentalClass (M := AddCircle p × AddCircle q) (N := ModuleCat.of ℤ ℤ)
      (addCircleProdFundamentalClass p q) := by
  -- The class is the cross product followed by the coefficient identification `ℤ ⊗ ℤ ≅ ℤ`.
  have h := (isFundamentalClass_singularHomologyFunctor_map_app_iff (λ_ (𝟙_ _)) _).2
    (IsFundamentalClass.singularHomologyCross (E := ℝ) (F := ℝ) (LinearEquiv.refl ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ) (by simp) (by simp)
      (AddCircle.isFundamentalClass_fundamentalClass p)
      (AddCircle.isFundamentalClass_fundamentalClass q))
  rw [addCircleProdFundamentalClass_def, TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 1 2 rfl]
  exact h

end TauCeti
