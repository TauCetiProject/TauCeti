/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.Complex
public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward
public import TauCeti.AlgebraicTopology.CubicalModule.HomologyZero
import TauCeti.AlgebraicGeometry.AffineSpace.ProjectiveLine
import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.Compactification
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FunctionField

/-!
# The cubical higher Chow group in degree zero

Let `X` be a scheme locally of finite type over a field. This file proves that the homology in
degree zero of the cubical cycle complex of `X` in dimension grading `j` is the Chow group `CH_j(X)`
of `j`-dimensional cycles modulo rational equivalence, compatibly with proper pushforward and flat
pullback. On an equidimensional `X` of dimension `d` this is `CHᵖ(X, 0) = CHᵖ(X)` for `p = d - j`.

The `0`-cubes are the cycles on `X`, and the boundary of a cubical cycle `α` on the affine line
`𝔸¹_X` is the difference `∂⁰ α - ∂^∞ α` of its two faces, the pushforward to `X` of
`x · α - (x - 1) · α`. So the statement is that the boundaries are the cycles rationally equivalent
to zero.

* *Boundaries are rationally equivalent to zero.* In the relative projective line over `X`, the
  functions `x` and `x - 1` differ by a unit near the points at infinity. So the rational
  equivalence on `𝔸¹_X` given by the function `(x - 1) / x` on the components of `α` extends to the
  projective line without new components at infinity, and can be pushed forward to `X`.
* *Every cycle rationally equivalent to zero is a boundary.* For a rational function `r ≠ 1` on an
  integral `V`, the closure in `𝔸¹_V` of the graph of `t = 1 / (1 - r)` has the difference of faces
  `∂⁰ - ∂^∞ = -div r`, since `(t - 1) / t = r`. A locally finite family of such closures, pushed
  forward to `𝔸¹_X`, gives the general case. In the coordinate `t / (t - 1)` on `ℙ¹ \ {1}` this is
  the graph of `r⁻¹`.

## Main declarations

* `Chow.cubicalCyclesZeroEquiv_cubicalFace_sub_mem_ratEquiv`,
  `Chow.exists_cubicalFace_sub_eq_of_mem_ratEquiv` and
  `Chow.mem_ratEquiv_iff_exists_cubicalFace_sub_eq`: the boundaries of the `1`-cubes are the cycles
  rationally equivalent to zero;
* `Chow.cubicalCycleComplexHomologyZeroEquiv`: the homology in degree zero of the cubical cycle
  complex is the Chow group;
* `Chow.cubicalCycleComplexHomologyZeroEquiv_homologyMap_cubicalCycleModuleMap` and
  `Chow.cubicalCycleComplexHomologyZeroEquiv_homologyMap_cubicalCycleModulePullback`: compatibility
  with proper pushforward and flat pullback.

## References

* J. I. Burgos Gil and E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  §2.1.
* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 1.6.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order Limits
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} {j : ℤ} [IsLocallyNoetherian X]
  (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- The face `∂^ε α` of a cycle `α` on the affine line over `X`, as a cycle on `X`, is the
pushforward of the intersection `(x - ε) · α` along the projection. -/
theorem coe_cubicalCyclesZeroEquiv_cubicalFace (ε : Bool) (α : cubicalCycles X j 1) :
    (cubicalCyclesZeroEquiv X j (cubicalFace k j 0 ε α) : AlgebraicCycle X ℤ) =
      AlgebraicCycle.map (𝔸(ULift.{u} (Fin 1); X) ↘ X) height height
        (principalIntersection (cubeFaceEquation X 0 (if ε then 1 else 0)) α.val) := by
  rw [coe_cubicalCyclesZeroEquiv, ← map_cubicalFace k,
    ← AlgebraicCycle.map_height_comp_of_isClosedImmersion]
  simp only [comp_over]

/-- The difference `∂^∞ α - ∂⁰ α` of the two faces of a cycle `α` on the affine line over `X`, as a
cycle on `X`, is the pushforward of `(x - 1) · α - x · α` along the projection. -/
theorem coe_cubicalCyclesZeroEquiv_cubicalFace_sub (α : cubicalCycles X j 1) :
    (cubicalCyclesZeroEquiv X j (cubicalFace k j 0 true α - cubicalFace k j 0 false α) :
        AlgebraicCycle X ℤ) =
      AlgebraicCycle.map (𝔸(ULift.{u} (Fin 1); X) ↘ X) height height
        (principalIntersection (cubeFaceEquation X 0 1) α.val -
          principalIntersection (cubeFaceEquation X 0 0) α.val) := by
  rw [map_sub, AddSubgroup.coe_sub, coe_cubicalCyclesZeroEquiv_cubicalFace,
    coe_cubicalCyclesZeroEquiv_cubicalFace, ← AlgebraicCycle.map_sub]
  simp

omit [IsLocallyNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
/-- The equations of the two faces differ by a unit near the points at infinity of the relative
projective line. -/
private lemma exists_isUnit_cubeFaceEquation
    {z : ↥(pullback (X ↘ Spec (.of k)) (projectiveLine k ↘ Spec (.of k)))}
    (hz : z ∉ Set.range (toProjectiveLine k X)) :
    ∃ U : (pullback (X ↘ Spec (.of k)) (projectiveLine k ↘ Spec (.of k))).Opens, z ∈ U ∧
      ∃ a : Γ(pullback (X ↘ Spec (.of k)) (projectiveLine k ↘ Spec (.of k)), U), IsUnit a ∧
        𝔸(ULift.{u} (Fin 1); X).presheaf.map (homOfLE le_top).op (cubeFaceEquation X 0 0) *
            (toProjectiveLine k X).app U a =
          𝔸(ULift.{u} (Fin 1); X).presheaf.map
            (homOfLE (le_top : toProjectiveLine k X ⁻¹ᵁ U ≤ ⊤)).op (cubeFaceEquation X 0 1) := by
  simpa only [cubeFaceEquation_def, map_zero, map_one, sub_zero] using
    exists_isUnit_coord_mul_eq_coord_sub_one k X hz

/-- **The boundary of a `1`-cube is rationally equivalent to zero**: the difference of the two faces
of a cubical cycle on the affine line over `X`, as a cycle on `X`. -/
theorem cubicalCyclesZeroEquiv_cubicalFace_sub_mem_ratEquiv (α : cubicalCycles X j 1) :
    cubicalCyclesZeroEquiv X j (cubicalFace k j 0 false α - cubicalFace k j 0 true α) ∈
      RatEquiv X j := by
  rw [← neg_sub, map_neg, neg_mem_iff]
  exact mem_ratEquiv_of_coe_eq_map_principalIntersection_sub k (toProjectiveLine_fst k X)
    (fun _ ↦ exists_isUnit_cubeFaceEquation k)
    ⟨α.val, cubicalCycles_le_cyclesOfDimension α.property⟩
    (coe_cubicalCyclesZeroEquiv_cubicalFace_sub k α)

section Graph

variable [IsIntegral X]

omit [IsLocallyNoetherian X] in
/-- For a rational function `r ≠ 1` on `X`, the function `t = 1 / (1 - r)` on `Spec K(X)`, for which
`t * r = t - 1`. -/
private lemma exists_mul_functionFieldMap_eq_sub_one {r : X.functionFieldˣ} (hr : r ≠ 1) :
    ∃ t : Γ(Spec X.functionField, ⊤),
      (Spec X.functionField).germToFunctionField ⊤ t ≠ 0 ∧
      (Spec X.functionField).germToFunctionField ⊤ t - 1 ≠ 0 ∧
      (Spec X.functionField).germToFunctionField ⊤ t *
          (X.fromSpecStalk (genericPoint X)).functionFieldMap r =
        (Spec X.functionField).germToFunctionField ⊤ t - 1 := by
  let e := X.fromSpecStalk (genericPoint X)
  have h1 : 1 - e.functionFieldMap r ≠ 0 := by
    rw [sub_ne_zero, ← map_one e.functionFieldMap.hom]
    exact fun h ↦ hr (Units.ext (e.functionFieldMap.hom.injective h).symm)
  have hr0 : e.functionFieldMap r ≠ 0 := (map_ne_zero _).mpr r.ne_zero
  obtain ⟨c, hc⟩ := (IsFractionRing.surjective_iff_isField (R := X.functionField)
    (K := (Spec X.functionField).functionField)).mpr (Field.toIsField _)
      (1 - e.functionFieldMap r)⁻¹
  refine ⟨algebraMap X.functionField Γ(Spec X.functionField, ⊤) c, ?_⟩
  have ht := (Scheme.germToFunctionField_Spec_algebraMap X.functionField ⊤ c).trans hc
  have h : (1 - e.functionFieldMap r)⁻¹ * e.functionFieldMap r =
      (1 - e.functionFieldMap r)⁻¹ - 1 := by
    field_simp
    ring
  rw [ht]
  exact ⟨inv_ne_zero h1, h ▸ mul_ne_zero (inv_ne_zero h1) hr0, h⟩

/-- The equation `x - ε` of a face, restricted to the closure of the graph of a function `t` on
`Spec K(X)` and pulled back to `Spec K(X)`, is `t - ε`. -/
private lemma functionFieldMap_toImage_cubeFaceEquation {t : Γ(Spec X.functionField, ⊤)}
    (s : Spec X.functionField ⟶ 𝔸(ULift.{u} (Fin 1); X)) (hs : s.appTop (coord X (.up 0)) = t)
    (ε : Bool) :
    s.toImage.functionFieldMap (s.image.germToFunctionField ⊤
        (s.imageι.appTop (cubeFaceEquation X 0 (if ε then 1 else 0)))) =
      (Spec X.functionField).germToFunctionField ⊤ t - if ε then 1 else 0 := by
  -- the preimage of `⊤` is `⊤` by definition
  have : Nonempty (s.imageι ⁻¹ᵁ ⊤) := ⟨⟨genericPoint _, trivial⟩⟩
  have : Nonempty (s ⁻¹ᵁ ⊤) := ⟨⟨genericPoint _, trivial⟩⟩
  have h : s.appTop (cubeFaceEquation X 0 (if ε then 1 else 0)) = t - if ε then 1 else 0 := by
    rw [cubeFaceEquation_def, map_sub, hs]
    cases ε <;> simp
  calc
    _ = (Spec X.functionField).germToFunctionField ⊤ (s.appTop _) :=
      s.functionFieldMap_toImage_germToFunctionField ⊤ _
    _ = _ := by rw [h]; cases ε <;> simp

include k in
/-- **Principal cycles are boundaries.** Let `X` be integral of dimension `j + 1` and `r` a rational
function on `X`. If `r ≠ 1`, let `W` be the closure in `𝔸¹_X` of the graph of the rational function
`t = 1 / (1 - r)`. Then `(t - 1) / t = r`, so the difference of the faces of `W` is `div r`. -/
private lemma exists_cubicalFace_sub_eq_div (hX : genericPoint X ∈ pointsOfDimension X (j + 1))
    (r : X.functionFieldˣ) : ∃ α : cubicalCycles X j 1,
      (cubicalCyclesZeroEquiv X j (cubicalFace k j 0 true α - cubicalFace k j 0 false α) :
        AlgebraicCycle X ℤ) = AlgebraicCycle.div r := by
  classical
  obtain rfl | hr := eq_or_ne r 1
  · exact ⟨0, by simp⟩
  obtain ⟨t, ht0, ht1, htr⟩ := exists_mul_functionFieldMap_eq_sub_one hr
  let p := 𝔸(ULift.{u} (Fin 1); X) ↘ X
  obtain ⟨s, hsp, hs⟩ : ∃ s : Spec X.functionField ⟶ 𝔸(ULift.{u} (Fin 1); X),
      s ≫ p = X.fromSpecStalk (genericPoint X) ∧ s.appTop (coord X (.up 0)) = t :=
    ⟨homOfVector _ fun _ ↦ t, homOfVector_over _ _, homOfVector_appTop_coord _ _ _⟩
  have : IsDominant (s ≫ p) := hsp ▸ inferInstance
  have : IsDominant (s.imageι ≫ p) := s.isDominant_imageι_comp p
  -- the functions `x - ε` on the closure of the graph, as elements of `K(X)`
  have hcoord := functionFieldMap_toImage_cubeFaceEquation s hs
  have hne (ε : Bool) : s.image.germToFunctionField ⊤
      (s.imageι.appTop (cubeFaceEquation X 0 (if ε then 1 else 0))) ≠ 0 := fun h ↦ by
    have := (hcoord ε).symm.trans ((congrArg _ h).trans (map_zero s.toImage.functionFieldMap.hom))
    cases ε
    · exact ht0 (by simpa using this)
    · exact ht1 (by simpa using this)
  have : SurjectiveOnStalks (s ≫ p) := hsp ▸ inferInstance
  have hdeg := s.residueDegree_imageι_genericPoint_eq_one p
  have hv : s.imageι (genericPoint s.image) ∈ pointsOfDimension _ (j + 1) := by
    rwa [mem_pointsOfDimension, ← height_apply_eq_height_of_residueDegree_ne_zero k p
      (hdeg.trans_ne one_ne_zero), ← Scheme.Hom.comp_apply,
      (s.imageι ≫ p).genericPoint_eq_of_isDominant, ← mem_pointsOfDimension]
  have hα : Function.locallyFinsuppWithin.single (s.imageι (genericPoint s.image)) 1 ∈
      cubicalCycles X j 1 := by
    refine single_mem_cubicalCycles_iff.mpr (.inr (mem_admissibleCubePoints_one_iff.mpr
      ⟨hv, fun ε ↦ ?_⟩))
    rw [mem_range_cubeFace_iff, not_not, ← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top,
      Scheme.mem_basicOpen_top]
    exact isUnit_iff_ne_zero.mpr (hne ε)
  have h := map_principalIntersection_single_sub k (toProjectiveLine_fst k X)
    (fun _ ↦ exists_isUnit_cubeFaceEquation k) s.imageι
    (r := r) (by simpa using hne true) (s.toImage.functionFieldMap.hom.injective ?_)
  · rw [hdeg, one_smul] at h
    exact ⟨⟨_, hα⟩, (coe_cubicalCyclesZeroEquiv_cubicalFace_sub k _).trans h⟩
  · have h0 := hcoord false
    have h1 := hcoord true
    have hr' := congr($(s.functionFieldMap_imageι_comp_toImage p hsp) r)
    simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero] at h0 h1
    -- `functionFieldMap.hom` in the goal is `functionFieldMap`, applied as a ring homomorphism
    exact (map_mul _ _ _).trans ((congr($h0 * $hr')).trans (htr.trans h1.symm))

end Graph

include k in
/-- Each summand of the cycle of a rational equivalence is the difference of the faces of a cubical
cycle on the affine line over `X`, supported over the corresponding closed subscheme of `X`. -/
private lemma exists_cubicalFace_sub_eq_component (F : RatEquivFamily X j) (b : F.ι) :
    ∃ α : cubicalCycles X j 1,
      (α : AlgebraicCycle _ ℤ).support ⊆ (𝔸(ULift.{u} (Fin 1); X) ↘ X) ⁻¹' Set.range (F.i b) ∧
      (cubicalCyclesZeroEquiv X j (cubicalFace k j 0 true α - cubicalFace k j 0 false α) :
        AlgebraicCycle X ℤ) = F.component b := by
  have : IsLocallyNoetherian (F.W b) := LocallyOfFiniteType.isLocallyNoetherian (F.i b)
  refine (F.i b).induced_over (Spec (.of k)) ?_
  intro _ _ _
  obtain ⟨α, hα⟩ := exists_cubicalFace_sub_eq_div k (F.genericPoint_mem b) (F.r b)
  refine ⟨cubicalCyclesMap (F.i b) j 1 α, ?_, ?_⟩
  · intro x hx
    rw [coe_cubicalCyclesMap] at hx
    by_contra hxi
    refine hx (AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ ?_)
    rintro ⟨y, rfl⟩
    refine hxi ⟨(𝔸(ULift.{u} (Fin 1); F.W b) ↘ F.W b) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, map_over]
  · rw [← cubicalCyclesMap_cubicalFace, ← cubicalCyclesMap_cubicalFace, ← map_sub,
      cubicalCyclesZeroEquiv_cubicalCyclesMap (k := k), coe_cyclesMap, hα, F.component_def]

/-- **Every cycle rationally equivalent to zero is the boundary of a `1`-cube**: the difference of
the two faces of a cubical cycle on the affine line over `X`. -/
theorem exists_cubicalFace_sub_eq_of_mem_ratEquiv {β : cyclesOfDimension X j}
    (hβ : β ∈ RatEquiv X j) : ∃ α : cubicalCycles X j 1,
      cubicalCyclesZeroEquiv X j (cubicalFace k j 0 false α - cubicalFace k j 0 true α) = β := by
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp (neg_mem hβ)
  choose α hs hα using exists_cubicalFace_sub_eq_component k F
  have hlf : LocallyFinite fun b ↦ (α b : AlgebraicCycle _ ℤ).support :=
    (F.locallyFinite.preimage_continuous (𝔸(ULift.{u} (Fin 1); X) ↘ X).continuous).subset hs
  let γ := Function.locallyFinsupp.locallyFiniteSum (fun b ↦ (α b).val) hlf
  have hγ : γ ∈ cubicalCycles X j 1 := by
    refine mem_cubicalCycles_iff.mpr fun x hx ↦ ?_
    obtain ⟨b, hb⟩ : ∃ b, (α b).val x ≠ 0 := by
      by_contra! h
      exact hx ((Function.locallyFinsupp.locallyFiniteSum_apply _ _ x).trans
        (finsum_eq_zero_of_forall_eq_zero h))
    exact mem_cubicalCycles_iff.mp (α b).property hb
  have hface (ε : Bool) (y : 𝔸(ULift.{u} (Fin 0); X)) :
      (cubicalFace k j 0 ε ⟨γ, hγ⟩ : AlgebraicCycle _ ℤ) y =
        ∑ᶠ b, (cubicalFace k j 0 ε (α b) : AlgebraicCycle _ ℤ) y := by
    simp only [cubicalFace_apply, γ, principalIntersection_locallyFiniteSum,
      Function.locallyFinsupp.locallyFiniteSum_apply]
  have hfin (ε : Bool) (y : 𝔸(ULift.{u} (Fin 0); X)) : (Function.support fun b ↦
      (cubicalFace k j 0 ε (α b) : AlgebraicCycle _ ℤ) y).Finite := by
    simp only [cubicalFace_apply]
    exact Function.locallyFinsupp.finite_support_apply _
      (locallyFinite_support_principalIntersection _ hlf) _
  refine ⟨⟨γ, hγ⟩, ?_⟩
  rw [← neg_sub, map_neg, neg_eq_iff_eq_neg]
  refine Subtype.ext (.trans ?_ hF)
  ext x
  obtain ⟨y, rfl⟩ := (𝔸(ULift.{u} (Fin 0); X) ↘ X).surjective x
  simp only [F.cycle_apply, ← hα, cubicalCyclesZeroEquiv_apply, AddSubgroup.coe_sub,
    Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, hface]
  exact (finsum_sub_distrib (hfin true y) (hfin false y)).symm

/-- A cycle on `X` is rationally equivalent to zero exactly when it is the difference
`∂⁰ α - ∂^∞ α` of the two faces of a cubical cycle `α` on `𝔸¹_X`. -/
theorem mem_ratEquiv_iff_exists_cubicalFace_sub_eq {β : cyclesOfDimension X j} :
    β ∈ RatEquiv X j ↔ ∃ α : cubicalCycles X j 1,
      cubicalCyclesZeroEquiv X j (cubicalFace k j 0 false α - cubicalFace k j 0 true α) = β :=
  ⟨exists_cubicalFace_sub_eq_of_mem_ratEquiv k,
    fun ⟨α, h⟩ ↦ h ▸ cubicalCyclesZeroEquiv_cubicalFace_sub_mem_ratEquiv k α⟩

/-! ### The homology in degree zero -/

section HomologyZero

variable (X j) in
/-- The class map from cycles on `X` to the homology in degree zero of the cubical cycle complex. -/
private def cyclesHomologyClass :
    cyclesOfDimension X j →+ (cubicalCycleComplex k X j).homology 0 :=
  (cubicalCycleModule k X j).homologyZeroClass.toAddMonoidHom.comp
    (cubicalCyclesZeroEquiv X j).symm.toAddMonoidHom

omit [IsLocallyNoetherian X] in
/-- The class of the cycle on `X` given by a `0`-cube is the class of the `0`-cube. -/
private lemma cyclesHomologyClass_cubicalCyclesZeroEquiv (α : cubicalCycles X j 0) :
    cyclesHomologyClass X j k (cubicalCyclesZeroEquiv X j α) =
      (cubicalCycleModule k X j).homologyZeroClass α :=
  congrArg (cubicalCycleModule k X j).homologyZeroClass
    ((cubicalCyclesZeroEquiv X j).symm_apply_apply α)

/-- The class of a cycle on `X` vanishes exactly when it is rationally equivalent to zero. -/
private lemma ker_cyclesHomologyClass : (cyclesHomologyClass X j k).ker = RatEquiv X j := by
  ext β
  rw [AddMonoidHom.mem_ker, mem_ratEquiv_iff_exists_cubicalFace_sub_eq k]
  refine (cubicalCycleModule k X j).homologyZeroClass_eq_zero_iff.trans
    (exists_congr fun α ↦ ?_)
  have h : (cubicalCycleModule k X j).faceDiff 0 α =
      cubicalFace k j 0 false α - cubicalFace k j 0 true α :=
    ((cubicalCycleModule k X j).faceDiff_apply 0 α).trans (congrArg₂ (· - ·)
      (cubicalCycleModule_face_apply k 0 false α) (cubicalCycleModule_face_apply k 0 true α))
  rw [h]
  -- the `0`-cubes of `cubicalCycleModule k X j` are by definition the cubical cycles
  exact (cubicalCyclesZeroEquiv X j).eq_symm_apply

/-- The class map descends to an isomorphism from the Chow group. -/
private lemma bijective_lift_cyclesHomologyClass : Function.Bijective
    (ChowGroup.lift (cyclesHomologyClass X j k) (ker_cyclesHomologyClass k).ge) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨β, rfl⟩ := cycleClass_surjective c
    rw [ChowGroup.lift_cycleClass, ← AddMonoidHom.mem_ker, ker_cyclesHomologyClass] at hc
    exact cycleClass_eq_zero_iff.mpr hc
  · obtain ⟨α, rfl⟩ := (cubicalCycleModule k X j).homologyZeroClass_surjective h
    exact ⟨cycleClass (cubicalCyclesZeroEquiv X j α),
      (ChowGroup.lift_cycleClass _ _ _).trans (cyclesHomologyClass_cubicalCyclesZeroEquiv k α)⟩

/-- **The cubical higher Chow group in degree zero is the Chow group**: the homology in degree zero
of the cubical cycle complex of `X` in dimension grading `j` is `CH_j(X)`, by sending the class of a
`0`-cube, a `j`-dimensional cycle on `X`, to its cycle class. -/
def cubicalCycleComplexHomologyZeroEquiv (X : Scheme.{u}) [IsLocallyNoetherian X]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) :
    (cubicalCycleComplex k X j).homology 0 ≃+ ChowGroup X j :=
  (AddEquiv.ofBijective _ (bijective_lift_cyclesHomologyClass k)).symm

/-- The comparison sends the homology class of a `0`-cube to the class of the cycle on `X`. -/
@[simp]
theorem cubicalCycleComplexHomologyZeroEquiv_homologyZeroClass (α : cubicalCycles X j 0) :
    cubicalCycleComplexHomologyZeroEquiv k X j
      ((cubicalCycleModule k X j).homologyZeroClass α) =
        cycleClass (cubicalCyclesZeroEquiv X j α) :=
  (AddEquiv.symm_apply_eq _).mpr
    ((ChowGroup.lift_cycleClass _ _ _).trans
      (cyclesHomologyClass_cubicalCyclesZeroEquiv k α)).symm

/-- The inverse of the comparison sends the class of a cycle on `X` to the homology class of the
corresponding `0`-cube. -/
@[simp]
theorem cubicalCycleComplexHomologyZeroEquiv_symm_cycleClass (β : cyclesOfDimension X j) :
    (cubicalCycleComplexHomologyZeroEquiv k X j).symm (cycleClass β) =
      (cubicalCycleModule k X j).homologyZeroClass ((cubicalCyclesZeroEquiv X j).symm β) := by
  rw [AddEquiv.symm_apply_eq]
  exact ((cubicalCycleComplexHomologyZeroEquiv_homologyZeroClass k _).trans
    (congrArg cycleClass ((cubicalCyclesZeroEquiv X j).apply_symm_apply β))).symm

variable {Y : Scheme.{u}} [IsLocallyNoetherian Y] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- In degree zero, the proper pushforward on the homology of the cubical cycle complexes is the
proper pushforward of Chow groups. -/
theorem cubicalCycleComplexHomologyZeroEquiv_homologyMap_cubicalCycleModuleMap (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] [IsProper f] (x : (cubicalCycleComplex k X j).homology 0) :
    cubicalCycleComplexHomologyZeroEquiv k Y j (HomologicalComplex.homologyMap
      (CubicalModule.normalizedComplexFunctor.map (cubicalCycleModuleMap k f j)) 0 x) =
      ChowGroup.properPushforward k f (cubicalCycleComplexHomologyZeroEquiv k X j x) := by
  obtain ⟨α, rfl⟩ := (cubicalCycleModule k X j).homologyZeroClass_surjective x
  rw [CubicalModule.homologyMap_homologyZeroClass,
    cubicalCycleComplexHomologyZeroEquiv_homologyZeroClass k (X := X) α,
    ChowGroup.properPushforward_cycleClass, ← cubicalCyclesZeroEquiv_cubicalCyclesMap f α]
  -- the `0`-cubes of `cubicalCycleModule k Y j` are by definition the cubical cycles
  exact congr(cubicalCycleComplexHomologyZeroEquiv k Y j
    ((cubicalCycleModule k Y j).homologyZeroClass $(cubicalCycleModuleMap_f_apply k f α))).trans
      (cubicalCycleComplexHomologyZeroEquiv_homologyZeroClass k (cubicalCyclesMap f j 0 α))

/-- In degree zero, the flat pullback on the homology of the cubical cycle complexes is the flat
pullback of Chow groups. -/
theorem cubicalCycleComplexHomologyZeroEquiv_homologyMap_cubicalCycleModulePullback (f : Y ⟶ X)
    [Flat f] [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] {j' : ℤ} (h : j + e = j')
    (x : (cubicalCycleComplex k X j).homology 0) :
    cubicalCycleComplexHomologyZeroEquiv k Y j' (HomologicalComplex.homologyMap
      (CubicalModule.normalizedComplexFunctor.map (cubicalCycleModulePullback k f e h)) 0 x) =
      ChowGroup.congr h (ChowGroup.flatPullback k f e
        (cubicalCycleComplexHomologyZeroEquiv k X j x)) := by
  subst h
  obtain ⟨α, rfl⟩ := (cubicalCycleModule k X j).homologyZeroClass_surjective x
  rw [CubicalModule.homologyMap_homologyZeroClass,
    cubicalCycleComplexHomologyZeroEquiv_homologyZeroClass k (X := X) α,
    ChowGroup.flatPullback_cycleClass, ← cubicalCyclesZeroEquiv_cubicalCyclesPullback f e α]
  have hα : (cubicalCycleModulePullback k f e rfl).f 0 α = cubicalCyclesPullback k f e j 0 α :=
    Subtype.ext (coe_cubicalCycleModulePullback_f_apply f e rfl α)
  -- the `0`-cubes of `cubicalCycleModule k Y (j + e)` are by definition the cubical cycles
  exact congr(cubicalCycleComplexHomologyZeroEquiv k Y (j + e)
    ((cubicalCycleModule k Y (j + e)).homologyZeroClass $hα)).trans
      ((cubicalCycleComplexHomologyZeroEquiv_homologyZeroClass k _).trans
        (ChowGroup.congr_cycleClass rfl rfl).symm)

end HomologyZero

end TauCeti.AlgebraicGeometry.Chow
