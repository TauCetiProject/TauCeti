/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Bott.Map
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Analysis.CStarAlgebra.Cone.Circle
import TauCeti.Analysis.CStarAlgebra.Projection.ProjectiveModule
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.IdempotentLoop.Splitting
import TauCeti.Topology.Instances.Matrix

/-!
# Bott periodicity

For every C⋆-algebra `A`, possibly without unit, the positive Bott map
`b_A : K₀(A) → K₁(SA)`, `[e] - [p] ↦ [f_e f_p⁻¹]` with `f_e(t) = exp(2πit) e + (1 - e)`, is an
isomorphism (`TauCeti.UnitizationKZero.bottEquiv`).

The proof reduces to the splitting `TauCeti.StableComponentGroup.loopEquiv` for the unital
C⋆-algebra `A⁺`, by which `K₀(A⁺)` embeds into `π₀GL_∞(C(ℝ / ℤ, A⁺))` through the loops
`1 + (z - 1) e`, with the constant loops as a complement. The unitized suspension `(SA)⁺` is the
algebra of the loops in `A⁺` with constant scalar part and with scalar value at `0`
(`TauCeti.CStarSuspension.unitizationToCircleMap`), and this inclusion is injective on stable
component groups: an invertible matrix of loops `g` can be retracted to one with value `1` at `0`
and scalar part `1`, continuously in `g`. Under the inclusion, `b_A(x)` becomes the difference of
the loops of `x` and of its scalar part, which is the loop of `x` for `x ∈ K₀(A)`. This proves
injectivity. For surjectivity, let `y ∈ K₁(SA)`. The value of `y` at `0` is scalar, so `y` has no
constant factor and is the loop of some `x ∈ K₀(A⁺)`. The scalar part of `y` is constant, so the
scalar part of `x` vanishes, that is, `x ∈ K₀(A)`.

## Main definitions

* `TauCeti.UnitizationKZero.bottEquiv`: the Bott isomorphism `K₀(A) ≃+ K₁(SA)`.

## Main statements

* `TauCeti.UnitizationKZero.bott_bijective`: **Bott periodicity**, the positive Bott map is
  bijective.
* `TauCeti.UnitizationKZero.bottEquiv_symm_map`: naturality of the inverse of the Bott isomorphism.
  Naturality of the Bott map itself is `TauCeti.UnitizationKZero.bott_comp_map`.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta
  Mathematica 112 (1964), 229–247.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), Definition 9.1.1 and Theorem 9.2.1.
* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*, London
  Mathematical Society Student Texts 49, Cambridge University Press (2000), Chapter 11.
-/

public section

noncomputable section

open Matrix Set Topology
open Algebra (GrothendieckAddGroup)

namespace TauCeti

/-! ## Loops of projections in a unital C⋆-algebra -/

section CircleLoop

variable {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]

variable (B) in
/-- The homomorphism `K₀(B) → π₀GL_∞(C(ℝ / ℤ, B))` sending the class of a projection `e` to the
class of the loop `1 + (z - 1) e`. -/
private def circleLoop :
    ProjectionKZero B →+ Additive (StableComponentGroup C(UnitAddCircle, B)) :=
  (StableComponentGroup.idempotentLoopHom B 1).comp
    (GrothendieckAddGroup.congr (ProjectionMonoid.idempotentMonoidEquiv B)).toAddMonoidHom

private theorem circleLoop_apply (x : ProjectionKZero B) :
    circleLoop B x = StableComponentGroup.idempotentLoopHom B 1
      (GrothendieckAddGroup.congr (ProjectionMonoid.idempotentMonoidEquiv B) x) := by
  rw [circleLoop, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

variable (B) in
private theorem circleLoop_injective : Function.Injective (circleLoop B) := fun x y h ↦ by
  rw [circleLoop_apply, circleLoop_apply] at h
  exact AddEquiv.injective _ (StableComponentGroup.idempotentLoopHom_injective B 1 h)

private theorem circleLoop_of (x : ProjectionMonoid B) :
    circleLoop B (GrothendieckAddGroup.of x) =
      StableComponentGroup.idempotentLoopHom B 1
        (GrothendieckAddGroup.of (ProjectionMonoid.toIdempotentMonoid x)) := by
  rw [circleLoop_apply, GrothendieckAddGroup.congr_of, ProjectionMonoid.idempotentMonoidEquiv_apply]

private theorem circleLoop_of_mk {k : ℕ} {e : Matrix (Fin k) (Fin k) B} (he : IsStarProjection e)
    {u : GL (Fin k) C(UnitAddCircle, B)} (hu : u.val = linearLoop 1 e) :
    circleLoop B (GrothendieckAddGroup.of (ProjectionMonoid.mk e he)) =
      Additive.ofMul (StableComponentGroup.mk _ k u) := by
  rw [circleLoop_of, ProjectionMonoid.toIdempotentMonoid_mk,
    StableComponentGroup.idempotentLoopHom_of_mk _ hu]

private theorem map_circleLoop (φ : B →⋆ₐ[ℂ] C) (hφ : Continuous (φ : B →+* C))
    (x : ProjectionKZero B) :
    StableComponentGroup.map ((φ : B →+* C).compLeftContinuous UnitAddCircle hφ)
        (RingHom.continuous_compLeftContinuous _ _ hφ) (circleLoop B x).toMul =
      (circleLoop C (ProjectionKZero.map (NonUnitalStarRingHom.ofClass φ) x)).toMul := by
  suffices h : (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp
      (IdempotentMonoid.map ((φ : B →ₐ[ℂ] C) : B →+* C).toNonUnitalRingHom))).comp
        (GrothendieckAddGroup.congr (ProjectionMonoid.idempotentMonoidEquiv B)).toAddMonoidHom =
      (GrothendieckAddGroup.congr (ProjectionMonoid.idempotentMonoidEquiv C)).toAddMonoidHom.comp
        (ProjectionKZero.map (NonUnitalStarRingHom.ofClass φ)) by
    have hx := DFunLike.congr_fun h x
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hx
    -- The two ways to view `φ` as a ring homomorphism agree at every point.
    have hring : ((φ : B →ₐ[ℂ] C) : B →+* C) = (φ : B →+* C) := RingHom.ext fun _ ↦ rfl
    have key := StableComponentGroup.map_idempotentLoopHom (T := 1) (φ : B →ₐ[ℂ] C)
      (hring ▸ hφ) (GrothendieckAddGroup.congr (ProjectionMonoid.idempotentMonoidEquiv B) x)
    rw [hx] at key
    simpa only [circleLoop_apply, hring] using key
  -- The two ways to view `φ` as a nonunital ring homomorphism agree at every point.
  have hcoe : ((φ : B →ₐ[ℂ] C) : B →+* C).toNonUnitalRingHom =
      (NonUnitalStarRingHom.ofClass φ).toNonUnitalRingHom :=
    NonUnitalRingHom.ext fun _ ↦ rfl
  refine GrothendieckAddGroup.addHom_ext fun y ↦ ?_
  simp only [hcoe, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    GrothendieckAddGroup.congr_of, GrothendieckAddGroup.lift_apply_of, ProjectionKZero.map_of,
    ProjectionMonoid.idempotentMonoidEquiv_apply, ← ProjectionMonoid.map_toIdempotentMonoid]

private theorem map_evalRingHom_circleLoop (x : ProjectionKZero B) :
    StableComponentGroup.map (FunLike.evalRingHom C(UnitAddCircle, B) 0)
      (ContinuousMap.continuous_evalRingHom 0) (circleLoop B x).toMul = 1 := by
  rw [circleLoop_apply, StableComponentGroup.map_evalRingHom_idempotentLoopHom]

private theorem exists_eq_map_constRingHom_mul_circleLoop
    (x : StableComponentGroup C(UnitAddCircle, B)) :
    ∃ (c : StableComponentGroup B) (k : ProjectionKZero B),
      x = StableComponentGroup.map (ContinuousMap.constRingHom UnitAddCircle B)
        ContinuousMap.continuous_constRingHom c * (circleLoop B k).toMul := by
  obtain ⟨c, k, rfl⟩ := StableComponentGroup.exists_eq_map_constRingHom_mul_idempotentLoopHom x
  exact ⟨c, (GrothendieckAddGroup.congr (ProjectionMonoid.idempotentMonoidEquiv B)).symm k,
    by simp [circleLoop_apply]⟩

end CircleLoop

/-! ## Matrices over the unitized suspension as loops of matrices -/

section Suspension

variable {A : Type*} [NonUnitalCStarAlgebra A] {n : Type*} [Fintype n] [DecidableEq n]

variable (A) in
/-- The scalar part, as an endomorphism of `A⁺`. -/
private abbrev scalarPart : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ A :=
  Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)

variable (A) in
/-- The scalar part of the values of a loop in `A⁺`. -/
private abbrev loopScalarPart :
    C(UnitAddCircle, Unitization ℂ A) →+* C(UnitAddCircle, Unitization ℂ A) :=
  (scalarPart A : Unitization ℂ A →+* Unitization ℂ A).compLeftContinuous UnitAddCircle
    (Unitization.continuous_starMap 0)

variable (A) in
/-- The constant loop with the value at `0` of a loop in `A⁺`. -/
private abbrev loopBase :
    C(UnitAddCircle, Unitization ℂ A) →+* C(UnitAddCircle, Unitization ℂ A) :=
  (ContinuousMap.constRingHom UnitAddCircle (Unitization ℂ A)).comp
    (FunLike.evalRingHom (β := fun _ ↦ Unitization ℂ A) C(UnitAddCircle, Unitization ℂ A) 0)

variable (A) in
/-- The unitized suspension as an algebra of loops in `A⁺`. -/
private abbrev toLoop : Unitization ℂ (CStarSuspension A) →+* C(UnitAddCircle, Unitization ℂ A) :=
  (CStarSuspension.unitizationToCircleMap : Unitization ℂ (CStarSuspension A) →⋆ₐ[ℂ] _)

private theorem continuous_toLoop : Continuous (toLoop A) :=
  CStarSuspension.isometry_unitizationToCircleMap.continuous

/-- The homomorphism of matrix groups induced by a ring homomorphism. -/
private abbrev mapGL {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : GL n R →* GL n S :=
  Units.map (f.mapMatrix (m := n)).toMonoidHom

private theorem continuous_mapGL {R S : Type*} [Ring R] [Ring S] [TopologicalSpace R]
    [TopologicalSpace S] {f : R →+* S} (hf : Continuous f) : Continuous (mapGL f (n := n)) :=
  Continuous.units_map _ ((continuous_id.matrix_map hf).congr fun M ↦ by simp)

/-- An invertible matrix of loops comes from the unitized suspension when the scalar part of its
values is constant, equal to the value at `0`. -/
private theorem exists_mapGL_toLoop_eq {g : GL n C(UnitAddCircle, Unitization ℂ A)}
    (hg : mapGL (loopScalarPart A) g = mapGL (loopBase A) g) :
    ∃ v : GL n (Unitization ℂ (CStarSuspension A)), mapGL (toLoop A) v = g := by
  have key {h : GL n C(UnitAddCircle, Unitization ℂ A)}
      (hh : mapGL (loopScalarPart A) h = mapGL (loopBase A) h) :
      h.val ∈ range ((toLoop A).mapMatrix (m := n)) := by
    have hij (i j : n) : h.val i j ∈ range (CStarSuspension.unitizationToCircleMap (A := A)) := by
      refine CStarSuspension.mem_range_unitizationToCircleMap_iff.2 fun x ↦ ?_
      have h1 : (mapGL (loopScalarPart A) h).val i j x = (mapGL (loopBase A) h).val i j x := by
        rw [hh]
      simpa [Unitization.algebraMap_eq_inl] using h1
    choose V hV using hij
    exact ⟨Matrix.of V, by ext1 i j; simpa using hV i j⟩
  have hinj : Function.Injective ((toLoop A).mapMatrix (m := n)) := fun M N h ↦ by
    simp only [RingHom.mapMatrix_apply, RingHom.coe_coe] at h
    exact Matrix.map_injective CStarSuspension.unitizationToCircleMap_injective h
  exact exists_units_map_eq_of_mem_range hinj (key hg)
    (key (h := g⁻¹) (by rw [map_inv, map_inv, hg]))

/-- The retraction of the invertible matrices of loops onto those with value `1` at `0` and scalar
part `1`. -/
private def loopRetract (g : GL n C(UnitAddCircle, Unitization ℂ A)) :
    GL n C(UnitAddCircle, Unitization ℂ A) :=
  g * (mapGL (loopBase A) g)⁻¹ * (mapGL (loopScalarPart A) (g * (mapGL (loopBase A) g)⁻¹))⁻¹

private theorem continuous_loopRetract :
    Continuous (loopRetract (A := A) (n := n)) := by
  have h1 : Continuous (mapGL (loopBase A) (n := n)) := continuous_mapGL <| by
    simpa only [RingHom.coe_comp] using
      ContinuousMap.continuous_constRingHom.comp (ContinuousMap.continuous_evalRingHom 0)
  have h2 : Continuous (mapGL (loopScalarPart A) (n := n)) :=
    continuous_mapGL (RingHom.continuous_compLeftContinuous _ _ _)
  exact (continuous_id.mul h1.inv).mul (h2.comp (continuous_id.mul h1.inv)).inv

private theorem mapGL_loopBase_loopBase (g : GL n C(UnitAddCircle, Unitization ℂ A)) :
    mapGL (loopBase A) (mapGL (loopBase A) g) = mapGL (loopBase A) g := by
  ext i j x : 3; simp

private theorem mapGL_loopScalarPart_loopScalarPart (g : GL n C(UnitAddCircle, Unitization ℂ A)) :
    mapGL (loopScalarPart A) (mapGL (loopScalarPart A) g) = mapGL (loopScalarPart A) g := by
  ext i j x : 3; simp

private theorem mapGL_loopBase_loopScalarPart (g : GL n C(UnitAddCircle, Unitization ℂ A)) :
    mapGL (loopBase A) (mapGL (loopScalarPart A) g) =
      mapGL (loopScalarPart A) (mapGL (loopBase A) g) := by
  ext i j x : 3; simp

private theorem exists_mapGL_toLoop_eq_loopRetract (g : GL n C(UnitAddCircle, Unitization ℂ A)) :
    ∃ v : GL n (Unitization ℂ (CStarSuspension A)), mapGL (toLoop A) v = loopRetract g := by
  refine exists_mapGL_toLoop_eq ?_
  simp only [loopRetract, map_mul, map_inv, mapGL_loopBase_loopBase, mapGL_loopBase_loopScalarPart,
    mapGL_loopScalarPart_loopScalarPart]
  group

private theorem loopRetract_mapGL_toLoop {v : GL n (Unitization ℂ (CStarSuspension A))}
    (hv : v ∈ unitizationGLFstOne ℂ (CStarSuspension A) n) :
    loopRetract (mapGL (toLoop A) v) = mapGL (toLoop A) v := by
  have hfst (i j : n) : (v.val i j).fst = (1 : Matrix n n ℂ) i j := by
    simpa using congr_fun₂ (mem_unitizationGLFstOne_iff.1 hv) i j
  have h1 : mapGL (loopBase A) (mapGL (toLoop A) v) = 1 := by
    ext i j x : 3
    by_cases h : i = j <;> simp [hfst, h]
  have h2 : mapGL (loopScalarPart A) (mapGL (toLoop A) v) = 1 := by
    ext i j x : 3
    by_cases h : i = j <;> simp [hfst, h]
  simp [loopRetract, h1, h2]

/-- An invertible matrix over `(SA)⁺` with scalar part `1` lies in the identity component when its
matrix of loops does. -/
private theorem mem_connectedComponentOfOne_of_mapGL_toLoop
    {v : GL n (Unitization ℂ (CStarSuspension A))}
    (hv : v ∈ unitizationGLFstOne ℂ (CStarSuspension A) n)
    (h : mapGL (toLoop A) v ∈ Subgroup.connectedComponentOfOne _) :
    v ∈ Subgroup.connectedComponentOfOne (GL n (Unitization ℂ (CStarSuspension A))) := by
  have hloop : IsInducing (toLoop A) := by
    simpa only [RingHom.coe_coe] using
      (CStarSuspension.isometry_unitizationToCircleMap (A := A)).isUniformInducing.isInducing
  have hcoe : ⇑((toLoop A).mapMatrix (m := n)).toMonoidHom = fun M ↦ M.map (toLoop A) :=
    funext fun M ↦ by simp
  have hind : IsInducing (mapGL (toLoop A) (n := n)) := by
    refine IsInducing.units_map ?_
    rw [hcoe]
    exact hloop.matrix_map
  let K : Set (GL n C(UnitAddCircle, Unitization ℂ A)) := loopRetract '' connectedComponent 1
  have hK : IsPreconnected K :=
    isPreconnected_connectedComponent.image _ continuous_loopRetract.continuousOn
  have hKrange : mapGL (toLoop A) '' (mapGL (toLoop A) ⁻¹' K) = K :=
    image_preimage_eq_of_subset <| by
      rintro _ ⟨g, -, rfl⟩
      exact exists_mapGL_toLoop_eq_loopRetract g
  have hK' : IsPreconnected (mapGL (toLoop A) ⁻¹' K) :=
    hind.isPreconnected_image.1 (hKrange.symm ▸ hK)
  refine hK'.subset_connectedComponent (x := 1) ?_ ?_
  · refine ⟨1, mem_connectedComponent, ?_⟩
    simpa using loopRetract_mapGL_toLoop (one_mem (unitizationGLFstOne ℂ (CStarSuspension A) n))
  · exact ⟨_, h, loopRetract_mapGL_toLoop hv⟩

variable (A) in
/-- The map of stable component groups induced by viewing the unitized suspension as an algebra of
loops. -/
private abbrev mapLoop : StableComponentGroup (Unitization ℂ (CStarSuspension A)) →*
    StableComponentGroup C(UnitAddCircle, Unitization ℂ A) :=
  StableComponentGroup.map (toLoop A) continuous_toLoop

private theorem mapLoop_injective : Function.Injective (mapLoop A) := by
  refine (injective_iff_map_eq_one _).2 fun y hy ↦ ?_
  obtain ⟨n, u, hu, rfl⟩ := UnitizationKOne.exists_mk_eq (x := y)
    (UnitizationKOne.eq_top (𝕜 := ℂ) (A := CStarSuspension A) ▸ Subgroup.mem_top y)
  rw [StableComponentGroup.map_mk, StableComponentGroup.mk_eq_one_iff] at hy
  obtain ⟨k, hk, hy⟩ := hy
  refine StableComponentGroup.mk_eq_one_iff.2 ⟨k, hk, ?_⟩
  refine mem_connectedComponentOfOne_of_mapGL_toLoop
    (stabilizeGL_mem_unitizationGLFstOne hk hu) ?_
  rwa [← stabilizeGL_map]

/-- The value at `0` of a loop over the suspension is scalar, so it contributes nothing. -/
private theorem map_evalRingHom_mapLoop
    (y : StableComponentGroup (Unitization ℂ (CStarSuspension A))) :
    StableComponentGroup.map (FunLike.evalRingHom C(UnitAddCircle, Unitization ℂ A) 0)
      (ContinuousMap.continuous_evalRingHom 0) (mapLoop A y) = 1 := by
  have h : (FunLike.evalRingHom C(UnitAddCircle, Unitization ℂ A) 0).comp (toLoop A) =
      (Unitization.inlRingHom ℂ A).comp
        (Unitization.fstHom ℂ (CStarSuspension A) : Unitization ℂ (CStarSuspension A) →+* ℂ) :=
    RingHom.ext fun y ↦ by simp
  rw [StableComponentGroup.map_map]
  simp_rw [h]
  rw [StableComponentGroup.map_comp _ (Unitization.continuous_fstHom ℂ _) _
    Unitization.continuous_inl, MonoidHom.comp_apply, Subsingleton.elim (StableComponentGroup.map
      (Unitization.fstHom ℂ (CStarSuspension A) : _ →+* ℂ) _ y) 1, map_one]

/-- The scalar part of a loop over the suspension is constant, so it contributes nothing. -/
private theorem map_loopScalarPart_mapLoop
    (y : StableComponentGroup (Unitization ℂ (CStarSuspension A))) :
    StableComponentGroup.map (loopScalarPart A) (RingHom.continuous_compLeftContinuous _ _ _)
      (mapLoop A y) = 1 := by
  have h : (loopScalarPart A).comp (toLoop A) =
      (ContinuousMap.constRingHom UnitAddCircle (Unitization ℂ A)).comp
        ((FunLike.evalRingHom C(UnitAddCircle, Unitization ℂ A) 0).comp (toLoop A)) :=
    RingHom.ext fun y ↦ ContinuousMap.ext fun x ↦ by simp [Unitization.algebraMap_eq_inl]
  rw [StableComponentGroup.map_map]
  simp_rw [h]
  rw [StableComponentGroup.map_comp _ ((ContinuousMap.continuous_evalRingHom 0).comp
    continuous_toLoop) _ ContinuousMap.continuous_constRingHom, MonoidHom.comp_apply,
    ← StableComponentGroup.map_map _ continuous_toLoop _ (ContinuousMap.continuous_evalRingHom 0),
    map_evalRingHom_mapLoop, map_one]

/-- The Bott loop of a projection `e` with scalar part `p`, as a loop of matrices over `A⁺`, is the
quotient of the loops `1 + (z - 1) e` and `1 + (z - 1) p`. -/
private theorem suspensionBottLoop_map_toLoop_mul {e : Matrix n n (Unitization ℂ A)}
    (he : IsStarProjection e) :
    e.suspensionBottLoop.map (toLoop A) * linearLoop 1 (e.map (scalarPart A)) = linearLoop 1 e := by
  refine ext_map_evalRingHom (congr_fun (AddCircle.Ico_ext 1 0 fun t ht ↦ ?_))
  rw [zero_add] at ht
  obtain rfl | h0 := ht.1.eq_or_lt
  · have h : (e.suspensionBottLoop.map (toLoop A)).map (FunLike.evalRingHom _ 0) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      have hij : (e.suspensionBottLoop i j).fst = (1 : Matrix n n ℂ) i j :=
        congr_fun₂ e.suspensionBottLoop_map_fst i j
      obtain rfl | h := eq_or_ne i j
      · simp [hij]
      · simp [hij, h]
    simp only [AddCircle.coe_zero, Matrix.map_mul, h, linearLoop_map_evalRingHom]
    simp
  · lift t to Ioo (0 : ℝ) 1 using ⟨h0, ht.2⟩
    have h : (e.suspensionBottLoop.map (toLoop A)).map (FunLike.evalRingHom _ ((t : ℝ) :
        UnitAddCircle)) = bottLoop e t * bottLoop (e.map (scalarPart A)) (-t) := by
      rw [← he.suspensionBottLoop_map_eval t, Matrix.map_map]
      exact congrArg _ (funext fun y ↦ by simp)
    have hloop (y : Matrix n n (Unitization ℂ A)) :
        1 + (AddCircle.fourier 1 ((t : ℝ) : UnitAddCircle) - 1) • y = bottLoop y t := by
      rw [bottLoop_def, AddCircle.fourier_coe_apply]
      simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, sub_smul, one_smul]
      abel
    have hs := (he.matrix_map (scalarPart A)).isIdempotentElem
    simp only [Matrix.map_mul, h, linearLoop_map_evalRingHom, hloop, mul_assoc]
    have h1 : bottLoop (e.map (scalarPart A)) (-t) * bottLoop (e.map (scalarPart A)) t = 1 := by
      simpa only [neg_neg] using bottLoop_mul_bottLoop_neg hs (-t)
    rw [h1, mul_one]

/-- The Bott map as a difference of loops of projections. -/
private theorem mapLoop_bott (x : ProjectionKZero (Unitization ℂ A)) :
    mapLoop A (ProjectionKZero.bott A x).toMul *
        (circleLoop _ (ProjectionKZero.map (NonUnitalStarRingHom.ofClass (scalarPart A)) x)).toMul =
      (circleLoop _ x).toMul := by
  -- Both sides are multiplicative in `x`, so it is enough to treat the class of a projection.
  suffices h : ∀ y : ProjectionMonoid (Unitization ℂ A),
      mapLoop A (ProjectionKZero.bott A (GrothendieckAddGroup.of y)).toMul *
          (circleLoop _ (ProjectionKZero.map (NonUnitalStarRingHom.ofClass (scalarPart A))
            (GrothendieckAddGroup.of y))).toMul =
        (circleLoop _ (GrothendieckAddGroup.of y)).toMul by
    obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
    simp only [map_sub, toMul_sub, map_div, ← h a, ← h b]
    exact div_mul_div_comm _ _ _ _
  intro y
  induction y using ProjectionMonoid.ind with | mk k e he => ?_
  have hs : IsStarProjection (e.map (scalarPart A)) := he.matrix_map _
  have hu := (he.isIdempotentElem.isUnit_linearLoop 1).unit_spec
  have hv := (hs.isIdempotentElem.isUnit_linearLoop 1).unit_spec
  have hp : circleLoop _ (ProjectionKZero.map (NonUnitalStarRingHom.ofClass (scalarPart A))
      (GrothendieckAddGroup.of (ProjectionMonoid.mk e he))) =
        Additive.ofMul
          (StableComponentGroup.mk _ k (hs.isIdempotentElem.isUnit_linearLoop 1).unit) := by
    simp only [ProjectionKZero.map_of_mk, NonUnitalStarRingHom.coe_ofClass]
    exact circleLoop_of_mk hs hv
  rw [hp, ProjectionKZero.bott_of_mk, circleLoop_of_mk he hu]
  simp only [toMul_ofMul, StableComponentGroup.map_mk, ← map_mul]
  refine congrArg _ (Units.ext ?_)
  rw [Units.val_mul, hu, hv]
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    RingHom.mapMatrix_apply, Unitary.val_toUnits_apply] using suspensionBottLoop_map_toLoop_mul he

end Suspension

/-! ## Bott periodicity -/

namespace UnitizationKZero

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

private theorem map_scalarPart_eq_zero (x : UnitizationKZero ℂ A) :
    ProjectionKZero.map (NonUnitalStarRingHom.ofClass (scalarPart A))
      (x : ProjectionKZero (Unitization ℂ A)) = 0 := by
  rw [← coe_map, map_zero, zero_apply, ZeroMemClass.coe_zero]

private theorem mapLoop_coe_bott (x : UnitizationKZero ℂ A) :
    mapLoop A (bott x).toMul = (circleLoop _ (x : ProjectionKZero (Unitization ℂ A))).toMul := by
  rw [coe_toMul_bott, ← mapLoop_bott, map_scalarPart_eq_zero, _root_.map_zero, toMul_zero, mul_one]

variable (A) in
/-- **Bott periodicity**: for every C⋆-algebra `A`, possibly without unit, the positive Bott map
`b_A : K₀(A) → K₁(SA)` is bijective. -/
theorem bott_bijective : Function.Bijective (bott (A := A)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext (circleLoop_injective _ ?_)
    rw [← ofMul_toMul (circleLoop _ (x : ProjectionKZero (Unitization ℂ A))), ← mapLoop_coe_bott,
      hx]
    simp
  · intro y
    obtain ⟨c, k, hck⟩ := exists_eq_map_constRingHom_mul_circleLoop
      (mapLoop A (y.toMul : StableComponentGroup (Unitization ℂ (CStarSuspension A))))
    -- The value at `0` shows that the constant factor is trivial.
    have hc : c = 1 := by
      have h := map_evalRingHom_mapLoop
        (y.toMul : StableComponentGroup (Unitization ℂ (CStarSuspension A)))
      rw [hck, map_mul, map_evalRingHom_circleLoop, mul_one, StableComponentGroup.map_map] at h
      simpa using h
    rw [hc, map_one, one_mul] at hck
    -- The scalar part shows that `k` lies in `K₀(A)`.
    have hk : ProjectionKZero.map (NonUnitalStarRingHom.ofClass (scalarPart A)) k = 0 := by
      refine circleLoop_injective _ (Additive.toMul.injective ?_)
      rw [← map_circleLoop _ (Unitization.continuous_starMap 0), ← hck, map_loopScalarPart_mapLoop,
        _root_.map_zero, toMul_zero]
    have hk' : k ∈ UnitizationKZero ℂ A := by
      rw [mem_iff, ← augmentation_map_starMap (0 : A →⋆ₙₐ[ℂ] A), hk, _root_.map_zero]
    refine ⟨⟨k, hk'⟩, Additive.toMul.injective (Subtype.ext (mapLoop_injective ?_))⟩
    rw [mapLoop_coe_bott, hck]

variable (A) in
/-- **The Bott isomorphism** `K₀(A) ≃ K₁(SA)` of a C⋆-algebra `A`, given by the positive Bott map
`TauCeti.UnitizationKZero.bott`. -/
def bottEquiv : UnitizationKZero ℂ A ≃+ Additive (UnitizationKOne ℂ (CStarSuspension A)) :=
  AddEquiv.ofBijective bott (bott_bijective A)

/-- The Bott isomorphism is the positive Bott map. -/
@[simp]
theorem bottEquiv_apply (x : UnitizationKZero ℂ A) : bottEquiv A x = bott x :=
  (rfl)

/-- The inverse of the Bott isomorphism is a right inverse of the positive Bott map. -/
@[simp]
theorem bott_bottEquiv_symm_apply (y : Additive (UnitizationKOne ℂ (CStarSuspension A))) :
    bott ((bottEquiv A).symm y) = y :=
  (bottEquiv A).apply_symm_apply y

/-- The inverse of the Bott isomorphism is a left inverse of the positive Bott map. -/
@[simp]
theorem bottEquiv_symm_bott (x : UnitizationKZero ℂ A) : (bottEquiv A).symm (bott x) = x :=
  (bottEquiv A).symm_apply_apply x

/-- **Naturality of the Bott isomorphism**, for the inverse: `b_B⁻¹ ∘ (Sφ)_* = φ_* ∘ b_A⁻¹`. -/
theorem bottEquiv_symm_map (φ : A →⋆ₙₐ[ℂ] B)
    (y : Additive (UnitizationKOne ℂ (CStarSuspension A))) :
    (bottEquiv B).symm (.ofMul (UnitizationKOne.map (CStarSuspension.map φ) y.toMul)) =
      map φ ((bottEquiv A).symm y) := by
  rw [AddEquiv.symm_apply_eq, bottEquiv_apply]
  simpa using (DFunLike.congr_fun (bott_comp_map φ) ((bottEquiv A).symm y)).symm

end UnitizationKZero

end TauCeti
