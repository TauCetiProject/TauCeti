/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Transport
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Fredholm.DeterminantLine.OrientationCover

/-!
# Continuous orientations of families of Fredholm operators

Let `T : X → E →L[ℝ] F` be a family of bounded operators between real Banach spaces, parametrized by
a topological space `X`. An orientation of each determinant line `det (T x)` that varies
continuously with `x` is an orientation of the determinant line bundle of the family. Continuity is
expressed by coherent families of elements of the determinant lines (`TauCeti.IsDetLineCoherentOn`):
a `TauCeti.DetLineFamilyOrientation T` is a choice of orientations that some coherent family
represents.

Over a connected space there are at most two continuous orientations, a given one and its opposite.
Over a contractible space, a continuous family of Fredholm operators has one: its determinant line
bundle is pulled back from that of the Fredholm operators, and its orientation double cover, being a
covering space, is trivialized by lifting a contraction. This is how the determinant lines of the
linearized Floer operators are oriented, since the maps of the cylinder with given asymptotics form
a contractible space.

## Main definitions

* `TauCeti.DetLineFamilyOrientation T`: the continuous orientations of the determinant lines of `T`.
* `TauCeti.DetLineFamilyOrientation.comp`: the pullback along a continuous map.

## Main results

* `ContinuousLinearMap.DetLineOrientation.eq_or_eq_neg`: a determinant line has only two
  orientations.
* `TauCeti.DetLineFamilyOrientation.eq_or_eq_neg`: over a preconnected space any two continuous
  orientations are equal or opposite.
* `TauCeti.DetLineFamilyOrientation.nonempty_of_contractibleSpace`: a continuous family of Fredholm
  operators over a contractible space has a continuous orientation.
* `TauCeti.DetLineFamilyOrientation.detLineOrientationTransport_apply`: orientation transport along
  a path carries the value of a continuous orientation at one end to its value at the other.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap Module
open scoped unitInterval

/-- The determinant line of an operator has only two orientations: any two are equal or
opposite. -/
theorem ContinuousLinearMap.DetLineOrientation.eq_or_eq_neg {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F}
    (o o' : T.DetLineOrientation) : o = o' ∨ o = -o' := by
  -- Negation of orientations of determinant lines is `Module.Ray`'s negation for the additive
  -- group structure of the tensor product (`LinearMap.instNegRayDetLine`).
  let : AddCommGroup (T : E →ₗ[ℝ] F).detLine := TensorProduct.addCommGroup
  have hrank := LinearMap.finrank_detLine (T : E →ₗ[ℝ] F)
  have := Module.finite_of_finrank_pos (hrank ▸ one_pos)
  induction o using Module.Ray.ind with | h x hx => ?_
  induction o' using Module.Ray.ind with | h y hy => ?_
  refine (sameRay_or_sameRay_neg_iff_not_linearIndependent.2 fun h ↦ ?_).imp
    (ray_eq_iff hx hy).2 fun h ↦ ((ray_eq_iff hx (neg_ne_zero.2 hy)).2 h).trans
      (neg_rayOfNeZero ℝ y hy).symm
  simpa [hrank] using h.fintype_card_le_finrank

/-- An orientation of a determinant line is the opposite of `o'` exactly when it is not `o'`. -/
theorem ContinuousLinearMap.DetLineOrientation.eq_neg_iff_ne {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F}
    {o o' : T.DetLineOrientation} : o = -o' ↔ o ≠ o' := by
  refine ⟨?_, (o.eq_or_eq_neg o').resolve_left⟩
  -- See `eq_or_eq_neg` for the additive group structure.
  let : AddCommGroup (T : E →ₗ[ℝ] F).detLine := TensorProduct.addCommGroup
  rintro rfl
  exact (Module.Ray.ne_neg_self o').symm

namespace TauCeti

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] {T : X → E →L[ℝ] F}

/-- A **continuous orientation** of the determinant lines of a family `T` of operators: an
orientation of the determinant line of `T x` for every `x`, given by a coherent family of elements
of the determinant lines (`TauCeti.IsDetLineCoherentOn`). -/
structure DetLineFamilyOrientation (T : X → E →L[ℝ] F) where
  /-- The orientation of the determinant line of `T x`. -/
  toFun : ∀ x, (T x).DetLineOrientation
  /-- The orientations are those of a coherent family of elements of the determinant lines. -/
  exists_isDetLineCoherentOn' : ∃ (v : ∀ x, (T x : E →ₗ[ℝ] F).detLine)
    (hv : IsDetLineCoherentOn T v univ),
      ∀ x, toFun x = rayOfNeZero ℝ (v x) (hv.ne_zero (mem_univ x))

namespace DetLineFamilyOrientation

instance : DFunLike (DetLineFamilyOrientation T) X fun x ↦ (T x).DetLineOrientation where
  coe := toFun
  coe_injective o o' h := by cases o; cases o'; congr

@[ext]
theorem ext {o o' : DetLineFamilyOrientation T} (h : ∀ x, o x = o' x) : o = o' :=
  DFunLike.ext _ _ h

/-- A continuous orientation is given by a coherent family of elements of the determinant lines. -/
theorem exists_isDetLineCoherentOn (o : DetLineFamilyOrientation T) :
    ∃ (v : ∀ x, (T x : E →ₗ[ℝ] F).detLine) (hv : IsDetLineCoherentOn T v univ),
      ∀ x, o x = rayOfNeZero ℝ (v x) (hv.ne_zero (mem_univ x)) :=
  o.exists_isDetLineCoherentOn'

/-- The continuous orientation given by a coherent family of elements of the determinant lines. -/
def ofIsDetLineCoherentOn (v : ∀ x, (T x : E →ₗ[ℝ] F).detLine)
    (hv : IsDetLineCoherentOn T v univ) : DetLineFamilyOrientation T where
  toFun x := rayOfNeZero ℝ (v x) (hv.ne_zero (mem_univ x))
  exists_isDetLineCoherentOn' := ⟨v, hv, fun _ ↦ rfl⟩

@[simp]
theorem ofIsDetLineCoherentOn_apply (v : ∀ x, (T x : E →ₗ[ℝ] F).detLine)
    (hv : IsDetLineCoherentOn T v univ) (x : X) :
    ofIsDetLineCoherentOn v hv x = rayOfNeZero ℝ (v x) (hv.ne_zero (mem_univ x)) :=
  (rfl)

/-- The opposite continuous orientation. -/
instance : Neg (DetLineFamilyOrientation T) where
  neg o :=
    { toFun x := -o x
      exists_isDetLineCoherentOn' := by
        obtain ⟨v, hv, h⟩ := o.exists_isDetLineCoherentOn
        -- Negation of rays is negation of representatives, by definition (`neg_rayOfNeZero`).
        exact ⟨fun x ↦ -v x, hv.neg, fun x ↦ by rw [h x]; rfl⟩ }

@[simp]
theorem neg_apply (o : DetLineFamilyOrientation T) (x : X) : (-o) x = -o x :=
  (rfl)

instance : InvolutiveNeg (DetLineFamilyOrientation T) where
  neg_neg o := ext fun x ↦ by simp only [neg_apply, neg_neg]

/-- **Pullback** of a continuous orientation along a continuous map. -/
def comp {Y : Type*} [TopologicalSpace Y] (o : DetLineFamilyOrientation T) {f : Y → X}
    (hf : Continuous f) : DetLineFamilyOrientation fun y ↦ T (f y) where
  toFun y := o (f y)
  exists_isDetLineCoherentOn' := by
    obtain ⟨v, hv, h⟩ := o.exists_isDetLineCoherentOn
    exact ⟨fun y ↦ v (f y), hv.comp hf.continuousOn (mapsTo_univ _ _), fun y ↦ h (f y)⟩

@[simp]
theorem comp_apply {Y : Type*} [TopologicalSpace Y] (o : DetLineFamilyOrientation T) {f : Y → X}
    (hf : Continuous f) (y : Y) : o.comp hf y = o (f y) :=
  (rfl)

variable [CompleteSpace E]

/-- **Uniqueness.** Two continuous orientations over a preconnected space which agree at one point
are equal. -/
theorem eq_of_apply_eq [PreconnectedSpace X] (hT : Continuous T)
    {o o' : DetLineFamilyOrientation T} {x₀ : X} (h : o x₀ = o' x₀) : o = o' := by
  obtain ⟨v, hv, ho⟩ := o.exists_isDetLineCoherentOn
  obtain ⟨w, hw, ho'⟩ := o'.exists_isDetLineCoherentOn
  refine ext fun x ↦ ?_
  rw [ho, ho', ray_eq_iff] at h ⊢
  exact hv.sameRay hT.continuousOn isPreconnected_univ hw (mem_univ x₀) (mem_univ x) h

/-- **There are at most two continuous orientations** over a preconnected space: any two are equal
or opposite. -/
theorem eq_or_eq_neg [PreconnectedSpace X] (hT : Continuous T)
    (o o' : DetLineFamilyOrientation T) : o = o' ∨ o = -o' := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact .inl (ext fun x ↦ hX.elim x)
  · exact ((o x₀).eq_or_eq_neg (o' x₀)).imp (eq_of_apply_eq hT) (eq_of_apply_eq hT)

variable [CompleteSpace F]

/-- **Orientation transport follows continuous orientations.** Along a path `γ` in the parameter
space, transport carries the value of a continuous orientation at `γ a` to its value at `γ b`. -/
theorem detLineOrientationTransport_apply (o : DetLineFamilyOrientation T) {γ : ℝ → X} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (hT : ContinuousOn (fun t ↦ T (γ t)) (uIcc a b))
    (hF : ∀ t ∈ uIcc a b, (T (γ t)).IsFredholm) :
    detLineOrientationTransport (T := fun t ↦ T (γ t)) a b hT hF (o (γ a)) = o (γ b) := by
  obtain ⟨v, hv, h⟩ := o.exists_isDetLineCoherentOn
  have hvγ : IsDetLineCoherentOn (fun t ↦ T (γ t)) (fun t ↦ v (γ t)) (uIcc a b) :=
    hv.comp hγ (mapsTo_univ _ _)
  rw [h, h]
  exact detLineOrientationTransport_rayOfNeZero hT hF hvγ

/-- **Families over contractible spaces are orientable.** The determinant lines of a continuous
family of Fredholm operators over a contractible space have a continuous orientation. -/
theorem nonempty_of_contractibleSpace [ContractibleSpace X] (hT : Continuous T)
    (hF : ∀ x, (T x).IsFredholm) : Nonempty (DetLineFamilyOrientation T) := by
  let S : C(X, {T : E →L[ℝ] F // T.IsFredholm}) := ⟨fun x ↦ ⟨T x, hF x⟩, hT.subtype_mk _⟩
  have hcov := VectorBundleOrientationCover.isCoveringMap_proj (F := ℝ)
    (E := FredholmDetLine ℝ E F) (ι := Fin 1) (by simp)
  -- A contraction of `X` to `x₀` gives a homotopy `H` from the constant family at `T x₀` to `T`.
  obtain ⟨x₀, ⟨h⟩⟩ := id_nullhomotopic X
  let H : C(I × X, {T : E →L[ℝ] F // T.IsFredholm}) := S.comp h.symm.toContinuousMap
  have := nontrivial_of_finrank_pos (R := ℝ) (M := (T x₀ : E →ₗ[ℝ] F).detLine)
    (by rw [LinearMap.finrank_detLine]; exact one_pos)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : (T x₀ : E →ₗ[ℝ] F).detLine)
  -- Lift it to the orientation double cover, from an orientation of the determinant line of
  -- `T x₀`. The end of the lift is a continuous choice of orientations along `T`.
  let O := hcov.liftHomotopy H
    (.const X ⟨S x₀, FredholmDetLine.orientationOfNeZero (T := S x₀) v₀ hv₀⟩)
    (fun x ↦ congrArg S (h.symm.apply_zero x))
  have hO (x : X) : (O (1, x)).proj = S x :=
    (congrFun (hcov.liftHomotopy_lifts H _ _) (1, x)).trans (congrArg S (h.symm.apply_one x))
  -- Every orientation of a fibre is given by a nonzero element of the determinant line.
  have hex (x : X) : ∃ (v : (T x : E →ₗ[ℝ] F).detLine) (hv : v ≠ 0),
      O (1, x) = ⟨S x, FredholmDetLine.orientationOfNeZero (T := S x) v hv⟩ := by
    have := hO x
    generalize O (1, x) = p at this
    obtain ⟨S', o⟩ := p
    subst this
    obtain ⟨v, hv, rfl⟩ := FredholmDetLine.exists_orientationOfNeZero_eq o
    exact ⟨v, hv, rfl⟩
  choose v hv0 hv using hex
  refine ⟨ofIsDetLineCoherentOn v (isDetLineCoherentOn_of_continuous_mk_orientationOfNeZero
    (S := S) S.continuous.continuousOn (fun x _ ↦ hv0 x) ?_)⟩
  exact (O.continuous.comp ((Continuous.prodMk_right 1).comp continuous_subtypeVal)).congr
    fun x ↦ hv x

end DetLineFamilyOrientation

end TauCeti
