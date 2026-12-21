/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.LinearAlgebra.Orientation.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic

/-!
# Orientability of product manifolds

The preferred transition derivative of a product is block diagonal. Products of source signs
therefore give an orientation lift of the product, including manifolds with boundary and corners.
The ordered product of tangent bases of the factors is positive for the product orientation exactly
when the two bases are both positive or both negative
(`TauCeti.Manifold.Orientation.orientation_eq_orientationAt_prod_iff`).

Exchanging the factors, `Prod.swap : M × M' → M' × M`, compares the product orientation of `M`
and `M'` with that of `M'` and `M`. Its derivative exchanges the components of tangent vectors, so
by the linear sign rule `Orientation.map_prodComm_prod` it preserves orientation at every point
when the product `m * n` of the dimensions is even, and reverses it when `m * n` is odd
(`TauCeti.Manifold.Orientation.isOrientationPreservingAt_swap_prod`,
`TauCeti.Manifold.Orientation.isOrientationReversingAt_swap_prod`). The two products are indexed by
`Fin (m + n)` and `Fin (n + m)`, identified by `TauCeti.Manifold.Orientation.reindex`.

Reassociating `(M × M') × M'' → M × (M' × M'')` preserves the product orientations at every point,
the index types `Fin (m + n + p)` and `Fin (m + (n + p))` being identified by `reindex`
(`TauCeti.Manifold.Orientation.isOrientationPreservingAt_prodAssoc`).

Exchanging the middle factors, `Equiv.prodProdProdComm : (A × B) × (S × T) → (A × S) × (B × T)`,
preserves the product orientations at every point when `b * s` is even and reverses them when it is
odd, by the linear rule `Orientation.map_prodProdProdComm_prod`
(`TauCeti.Manifold.Orientation.isOrientationPreservingAt_prodProdProdComm`,
`TauCeti.Manifold.Orientation.isOrientationReversingAt_prodProdProdComm`).

When the factors are modelled on normed spaces `E` and `E'`, the same product charts with values in
the normed space `E × E'` (`TauCeti.chartedSpaceProd`) make `M × M'` a manifold for the model
`𝓘(ℝ, E × E')`, which is orientable as soon as the factors are
(`TauCeti.orientable_chartedSpaceProd`). For this model the product of orientations `o` and `o'`
is `o.prodChartedSpaceProd o'` (`TauCeti.Manifold.Orientation.prodChartedSpaceProd`), indexed by
`Fin (finrank ℝ (E × E'))` like every orientation of a manifold modelled on `E × E'`; its tangent
orientation at `x` is the ordered product of those of `o` at `x.1` and `o'` at `x.2`
(`TauCeti.Manifold.Orientation.orientationAt_prodChartedSpaceProd`).

A product `Prod.map f g` of maps preserving orientations at `p.1` and at `p.2` preserves the
product orientations at `p` (`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.prodMap`).
So does a product of maps reversing orientations at `p.1` and at `p.2`, since the two reversals
cancel (`TauCeti.Manifold.Orientation.IsOrientationReversingAt.prodMap`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 15 (product orientations).
-/

public section

noncomputable section

open Set
open scoped Manifold

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

namespace TauCeti.Manifold.OrientationLift

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  {m n : ℕ}

/-- Product lifts use the product model orientation and the product of the source signs. -/
def prod (o : OrientationLift I M (Fin m)) (o' : OrientationLift I' M' (Fin n)) :
    OrientationLift (I.prod I') (M × M') (Fin (m + n)) := by
  let source (α : M × M') (x : (chartAt (ModelProd H H') α).source) :
      x.val ∈ (chartAt H α.1).source ×ˢ (chartAt H' α.2).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source] using x.property
  let left (α : M × M') (x : (chartAt (ModelProd H H') α).source) :
      (chartAt H α.1).source := ⟨x.val.1, (source α x).1⟩
  let right (α : M × M') (x : (chartAt (ModelProd H H') α).source) :
      (chartAt H' α.2).source := ⟨x.val.2, (source α x).2⟩
  refine {
    modelOrientation := _root_.Orientation.prod o.modelOrientation o'.modelOrientation
      (by simpa using o.card_eq.symm) (by simpa using o'.card_eq.symm)
    card_eq := by simpa [Module.finrank_prod] using congrArg₂ (· + ·) o.card_eq o'.card_eq
    sign := fun α x ↦ o.sign α.1 (left α x) * o'.sign α.2 (right α x)
    locallyConstant_sign := ?_
    compatible := ?_ }
  · intro α
    exact ((o.locallyConstant_sign α.1).comp_continuous
      ((continuous_fst.comp continuous_subtypeVal).subtype_mk _)).mul
        ((o'.locallyConstant_sign α.2).comp_continuous
          ((continuous_snd.comp continuous_subtypeVal).subtype_mk _))
  · intro α β x hα hβ
    have h₁ := o.compatible α.1 β.1 x.1 (left α ⟨x, hα⟩).property
      (left β ⟨x, hβ⟩).property
    have h₂ := o'.compatible α.2 β.2 x.2 (right α ⟨x, hα⟩).property
      (right β ⟨x, hβ⟩).property
    rw [← tangentCoordChange_def, TauCeti.Manifold.tangentCoordChange_prod
      ⟨by simpa only [extChartAt_source] using hα,
        by simpa only [extChartAt_source] using hβ⟩, ContinuousLinearMap.det,
      ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
    rw [← tangentCoordChange_def] at h₁ h₂
    simp only [Units.val_mul, Int.cast_mul]
    convert mul_pos h₁ h₂ using 1
    ring

/-- The product lift carries the product linear orientation of its two models. -/
@[simp]
theorem prod_modelOrientation (o : OrientationLift I M (Fin m))
    (o' : OrientationLift I' M' (Fin n)) :
    (o.prod o').modelOrientation = _root_.Orientation.prod o.modelOrientation o'.modelOrientation
      (by simpa using o.card_eq.symm) (by simpa using o'.card_eq.symm) := (rfl)

/-- The source sign of a product chart is the product of the signs in its factor charts. -/
@[simp]
theorem prod_sign (o : OrientationLift I M (Fin m)) (o' : OrientationLift I' M' (Fin n))
    (α : M × M') (x : (chartAt H α.1).source) (x' : (chartAt H' α.2).source) :
    (o.prod o').sign α ⟨(x.val, x'.val), by
      simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
        And.intro x.property x'.property⟩ = o.sign α.1 x * o'.sign α.2 x' := (rfl)

/-- On the source of a product chart, the total chart sign of a product lift is the product of the
total chart signs of its factors. -/
theorem prod_signAt_of_mem (o : OrientationLift I M (Fin m)) (o' : OrientationLift I' M' (Fin n))
    {α p : M × M'} (hp₁ : p.1 ∈ (chartAt H α.1).source) (hp₂ : p.2 ∈ (chartAt H' α.2).source) :
    (o.prod o').signAt α p = o.signAt α.1 p.1 * o'.signAt α.2 p.2 := by
  rw [signAt_of_mem _ (by
      simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
        And.intro hp₁ hp₂), signAt_of_mem _ hp₁, signAt_of_mem _ hp₂]
  exact prod_sign o o' α ⟨p.1, hp₁⟩ ⟨p.2, hp₂⟩

/-- A product with the lift of a model space all of whose chart signs are `1` has the total chart
signs of its first factor. -/
@[simp]
theorem prod_ofHasGroupoid_signAt (o : OrientationLift I M (Fin m))
    (model : _root_.Orientation ℝ E' (Fin n)) (hn : Fintype.card (Fin n) = Module.finrank ℝ E')
    (α p : M × E') :
    (o.prod (ofHasGroupoid (I := 𝓘(ℝ, E')) (M := E') model hn)).signAt α p =
      o.signAt α.1 p.1 := by
  by_cases hp : p.1 ∈ (chartAt H α.1).source
  · have hp₂ : p.2 ∈ (chartAt E' α.2).source := by simp
    rw [prod_signAt_of_mem _ _ hp hp₂, signAt_of_mem _ hp₂, ofHasGroupoid_sign, mul_one]
  · rw [signAt_of_notMem _ hp, signAt_of_notMem]
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod,
      chartAt_self_eq, OpenPartialHomeomorph.refl_source, mem_univ, and_true] using hp

/-- Replacing the first factor lift by its diagonal flip flips the product lift. -/
@[simp]
theorem flip_prod (o : OrientationLift I M (Fin m))
    (o' : OrientationLift I' M' (Fin n)) : o.flip.prod o' = (o.prod o').flip := by
  ext α x
  · simp only [prod_modelOrientation, flip_modelOrientation, _root_.Orientation.prod_neg_left]
  · simp only [prod, flip_sign, neg_mul]

/-- Replacing the second factor lift by its diagonal flip flips the product lift. -/
@[simp]
theorem prod_flip (o : OrientationLift I M (Fin m))
    (o' : OrientationLift I' M' (Fin n)) : o.prod o'.flip = (o.prod o').flip := by
  ext α x
  · simp only [prod_modelOrientation, flip_modelOrientation, _root_.Orientation.prod_neg_right]
  · simp only [prod, flip_sign, mul_neg]

end TauCeti.Manifold.OrientationLift

namespace TauCeti.Manifold.Orientation

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {m n : ℕ}

/-- The product orientation, with the first factor's tangent directions before the second's. -/
def prod (o : Orientation I M (Fin m)) (o' : Orientation I' M' (Fin n)) :
    Orientation (I.prod I') (M × M') (Fin (m + n)) :=
  mk ((Classical.choose o.exists_lift).prod (Classical.choose o'.exists_lift))

/-- The product does not depend on the lifts used to represent its factors. -/
@[simp]
theorem prod_mk (l : OrientationLift I M (Fin m))
    (l' : OrientationLift I' M' (Fin n)) :
    (mk l).prod (mk l') = mk (l.prod l') := by
  have h := (mk_eq_mk_iff _ _).mp (Classical.choose_spec (mk l).exists_lift)
  have h' := (mk_eq_mk_iff _ _).mp (Classical.choose_spec (mk l').exists_lift)
  unfold prod
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h']
  all_goals simp only [OrientationLift.flip_prod, OrientationLift.prod_flip,
    OrientationLift.flip_flip]
  all_goals exact (mk_eq_mk_iff _ _).mpr (.inr rfl)

/-- The product manifold orientation induces the ordered product of its tangent orientations. -/
@[simp]
theorem orientationAt_prod (o : Orientation I M (Fin m))
    (o' : Orientation I' M' (Fin n)) (x : M × M') :
    (o.prod o').orientationAt x =
      _root_.Orientation.prod (o.orientationAt x.1) (o'.orientationAt x.2)
        (by simpa using o.finrank_tangentSpace_eq x.1)
        (by simpa using o'.finrank_tangentSpace_eq x.2) := by
  induction o using Orientation.inductionOn with | h l =>
    induction o' using Orientation.inductionOn with | h l' =>
      rw [prod_mk, orientationAt_mk, OrientationLift.orientationAt_eq,
        OrientationLift.chartOrientation_eq_ite, orientationAt_mk, OrientationLift.orientationAt_eq,
        OrientationLift.chartOrientation_eq_ite, orientationAt_mk, OrientationLift.orientationAt_eq,
        OrientationLift.chartOrientation_eq_ite]
      -- Expand only the product lift fields; the chart-orientation equations above
      -- already identify each tangent orientation with its signed model orientation.
      change (if l.sign x.1 ⟨x.1, mem_chart_source H x.1⟩ *
          l'.sign x.2 ⟨x.2, mem_chart_source H' x.2⟩ = 1 then
          _root_.Orientation.prod l.modelOrientation l'.modelOrientation _ _ else
          -_root_.Orientation.prod l.modelOrientation l'.modelOrientation _ _) =
        _root_.Orientation.prod
          (if l.sign x.1 ⟨x.1, mem_chart_source H x.1⟩ = 1 then l.modelOrientation
            else -l.modelOrientation)
          (if l'.sign x.2 ⟨x.2, mem_chart_source H' x.2⟩ = 1 then l'.modelOrientation
            else -l'.modelOrientation) _ _
      have hneg : (-1 : ℤˣ) ≠ 1 := by decide
      rcases Int.units_eq_one_or (l.sign x.1 ⟨x.1, mem_chart_source H x.1⟩) with h | h <;>
        rcases Int.units_eq_one_or (l'.sign x.2 ⟨x.2, mem_chart_source H' x.2⟩) with h' | h' <;>
        simp only [h, h', one_mul, mul_one, neg_mul_neg, ite_true,
          hneg, ite_false]
      · exact (_root_.Orientation.prod_neg_right l.modelOrientation l'.modelOrientation _ _).symm
      · exact (_root_.Orientation.prod_neg_left l.modelOrientation l'.modelOrientation _ _).symm
      · exact (_root_.Orientation.prod_neg_neg l.modelOrientation l'.modelOrientation _ _).symm

/-- Reversing the first factor reverses the product manifold orientation. -/
@[simp]
theorem prod_neg_left (o : Orientation I M (Fin m)) (o' : Orientation I' M' (Fin n)) :
    (-o).prod o' = -(o.prod o') := by
  apply ext
  intro x
  simp only [orientationAt_prod, orientationAt_neg, _root_.Orientation.prod_neg_left]
  -- Tangent-space and model-space scalar structures coincide; rank proofs are proof-irrelevant.
  rfl

/-- Reversing the second factor reverses the product manifold orientation. -/
@[simp]
theorem prod_neg_right (o : Orientation I M (Fin m)) (o' : Orientation I' M' (Fin n)) :
    o.prod (-o') = -(o.prod o') := by
  apply ext
  intro x
  simp only [orientationAt_prod, orientationAt_neg, _root_.Orientation.prod_neg_right]
  -- Tangent-space and model-space scalar structures coincide; rank proofs are proof-irrelevant.
  rfl

/-- Reversing both factors preserves the product manifold orientation. -/
theorem prod_neg_neg (o : Orientation I M (Fin m)) (o' : Orientation I' M' (Fin n)) :
    (-o).prod (-o') = o.prod o' := by
  rw [prod_neg_left, prod_neg_right, neg_neg]

/-- The ordered product of tangent bases `b` at `x.1` and `c` at `x.2` is positive for the product
orientation exactly when `b` and `c` are both positive or both negative. -/
theorem orientation_eq_orientationAt_prod_iff (o : Orientation I M (Fin m))
    (o' : Orientation I' M' (Fin n)) {x : M × M'}
    (b : Module.Basis (Fin m) ℝ (TangentSpace I x.1))
    (c : Module.Basis (Fin n) ℝ (TangentSpace I' x.2)) :
    ((b.prod c).reindex finSumFinEquiv :
        Module.Basis (Fin (m + n)) ℝ (TangentSpace (I.prod I') x)).orientation =
        (o.prod o').orientationAt x ↔
      (b.orientation = o.orientationAt x.1 ↔ c.orientation = o'.orientationAt x.2) := by
  have hm : Module.finrank ℝ (TangentSpace I x.1) = m := by
    simpa using o.finrank_tangentSpace_eq x.1
  have hn : Module.finrank ℝ (TangentSpace I' x.2) = n := by
    simpa using o'.finrank_tangentSpace_eq x.2
  -- The tangent space of the product is the product of the tangent spaces.
  change ((b.prod c).reindex finSumFinEquiv).orientation = _ ↔ _
  rw [orientationAt_prod, ← _root_.Orientation.prod_basis_orientation b c hm hn]
  have h₁ := Module.Ray.ne_neg_self (o.orientationAt x.1)
  have h₂ := Module.Ray.ne_neg_self (o'.orientationAt x.2)
  have h₃ := Module.Ray.ne_neg_self
    (_root_.Orientation.prod (o.orientationAt x.1) (o'.orientationAt x.2) hm hn)
  rcases b.orientation.eq_or_eq_neg (o.orientationAt x.1) (by simpa using hm.symm) with h | h <;>
    rcases c.orientation.eq_or_eq_neg (o'.orientationAt x.2) (by simpa using hn.symm) with
      h' | h' <;>
    simp only [h, h', _root_.Orientation.prod_neg_left, _root_.Orientation.prod_neg_right,
      h₁.symm, h₂.symm, h₃.symm, iff_true, iff_false, not_true_eq_false]
  -- When both factors are negative, the two negations of the product orientation cancel.
  exact neg_neg (G := _root_.Orientation ℝ (TangentSpace I x.1 × TangentSpace I' x.2)
    (Fin (m + n))) _

section ProdMap

variable {F G N F' G' N' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N']

/-- A product of maps preserving orientations at `p.1` and at `p.2` preserves the product
orientations at `p`. -/
theorem IsOrientationPreservingAt.prodMap {o : Orientation I M (Fin m)}
    {o' : Orientation I' M' (Fin n)} {q : Orientation J N (Fin m)} {q' : Orientation J' N' (Fin n)}
    {f : M → N} {g : M' → N'} {p : M × M'} (hf : IsOrientationPreservingAt o q f p.1)
    (hg : IsOrientationPreservingAt o' q' g p.2) :
    IsOrientationPreservingAt (o.prod o') (q.prod q') (Prod.map f g) p := by
  obtain ⟨e, he, h⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp hf
  obtain ⟨e', he', h'⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp hg
  refine (isOrientationPreservingAt_iff _ _ _ _).mpr ⟨e.prodCongr e', ?_, ?_⟩
  · rw [mfderiv_prodMap (mdifferentiableAt_of_isInvertible_mfderiv ⟨e, he⟩)
      (mdifferentiableAt_of_isInvertible_mfderiv ⟨e', he'⟩), ← he, ← he']
    -- Both sides are `(v, w) ↦ (e v, e' w)` on the product of the tangent spaces.
    rfl
  · rw [orientationAt_prod, orientationAt_prod, Prod.map_fst, Prod.map_snd, ← h, ← h']
    exact _root_.Orientation.map_prod _ _ _ _ e.toLinearEquiv e'.toLinearEquiv

/-- A product of maps reversing orientations at `p.1` and at `p.2` preserves the product
orientations at `p`: the two reversals cancel. -/
theorem IsOrientationReversingAt.prodMap {o : Orientation I M (Fin m)}
    {o' : Orientation I' M' (Fin n)} {q : Orientation J N (Fin m)} {q' : Orientation J' N' (Fin n)}
    {f : M → N} {g : M' → N'} {p : M × M'} (hf : IsOrientationReversingAt o q f p.1)
    (hg : IsOrientationReversingAt o' q' g p.2) :
    IsOrientationPreservingAt (o.prod o') (q.prod q') (Prod.map f g) p := by
  rw [← prod_neg_neg q q']
  exact ((isOrientationPreservingAt_neg_right _ _ _ _).2 hf).prodMap
    ((isOrientationPreservingAt_neg_right _ _ _ _).2 hg)

end ProdMap

/-- The derivative of `Prod.swap : M × M' → M' × M` at `x`, as a continuous linear equivalence
of tangent spaces. -/
private def mfderivSwapEquiv (x : M × M') :
    TangentSpace (I.prod I') x ≃L[ℝ] TangentSpace (I'.prod I) (Prod.swap x) :=
  ContinuousLinearEquiv.prodComm ℝ (TangentSpace I x.1) (TangentSpace I' x.2)

omit [IsManifold I 1 M] [IsManifold I' 1 M'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private theorem coe_mfderivSwapEquiv (x : M × M') :
    (mfderivSwapEquiv (I := I) (I' := I') x :
      TangentSpace (I.prod I') x →L[ℝ] TangentSpace (I'.prod I) (Prod.swap x)) =
      mfderiv (I.prod I') (I'.prod I) Prod.swap x := by
  rw [TauCeti.mfderiv_swap]
  -- `ContinuousLinearEquiv.prodComm` is the map `v ↦ (v.2, v.1)`, which is `snd.prod fst`; the
  -- tangent spaces of the products are the products of the tangent spaces.
  rfl

/-- Exchanging the factors carries the product of the tangent orientations of `o` and `o'` at `x`
to `(-1) ^ (m * n)` times the product of those of `o'` and `o` at `Prod.swap x`. -/
private theorem map_mfderivSwapEquiv_orientationAt_prod (o : Orientation I M (Fin m))
    (o' : Orientation I' M' (Fin n)) (x : M × M') :
    _root_.Orientation.map (Fin (m + n)) (mfderivSwapEquiv (I := I) (I' := I') x).toLinearEquiv
        ((o.prod o').orientationAt x) =
      (-1 : ℝˣ) ^ (m * n) • ((o'.prod o).reindex (finCongr (add_comm n m))).orientationAt
        (Prod.swap x) := by
  rw [orientationAt_reindex, orientationAt_prod, orientationAt_prod]
  exact _root_.Orientation.map_prodComm_prod _ _ _ _

/-- If the product `m * n` of the dimensions is even, exchanging the factors of `M × M'` preserves
the product orientations at every point. -/
theorem isOrientationPreservingAt_swap_prod (o : Orientation I M (Fin m))
    (o' : Orientation I' M' (Fin n)) (h : Even (m * n)) (x : M × M') :
    IsOrientationPreservingAt (o.prod o') ((o'.prod o).reindex (finCongr (add_comm n m)))
      Prod.swap x := by
  rw [isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ _ (coe_mfderivSwapEquiv x),
    map_mfderivSwapEquiv_orientationAt_prod, h.neg_one_pow, one_smul]

/-- If the product `m * n` of the dimensions is odd, exchanging the factors of `M × M'` reverses
the product orientations at every point. -/
theorem isOrientationReversingAt_swap_prod (o : Orientation I M (Fin m))
    (o' : Orientation I' M' (Fin n)) (h : Odd (m * n)) (x : M × M') :
    IsOrientationReversingAt (o.prod o') ((o'.prod o).reindex (finCongr (add_comm n m)))
      Prod.swap x := by
  rw [isOrientationReversingAt_iff_of_coe_eq _ _ _ _ _ (coe_mfderivSwapEquiv x),
    map_mfderivSwapEquiv_orientationAt_prod, h.neg_one_pow, Module.Ray.neg_units_smul, one_smul]

section Assoc

variable {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M''] {p : ℕ}

/-- The derivative of `Equiv.prodAssoc M M' M''` at `x`, as a continuous linear equivalence of
tangent spaces. -/
private def mfderivAssocEquiv (x : (M × M') × M'') :
    TangentSpace ((I.prod I').prod I'') x ≃L[ℝ]
      TangentSpace (I.prod (I'.prod I'')) (Equiv.prodAssoc M M' M'' x) :=
  -- The tangent spaces of the products are the products of the model spaces `E`, `E'`, `E''`.
  ContinuousLinearEquiv.prodAssoc ℝ E E' E''

omit [IsManifold I 1 M] [IsManifold I' 1 M'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [FiniteDimensional ℝ E''] [IsManifold I'' 1 M''] in
private theorem coe_mfderivAssocEquiv (x : (M × M') × M'') :
    (mfderivAssocEquiv (I := I) (I' := I') (I'' := I'') x :
      TangentSpace ((I.prod I').prod I'') x →L[ℝ]
        TangentSpace (I.prod (I'.prod I'')) (Equiv.prodAssoc M M' M'' x)) =
      mfderiv ((I.prod I').prod I'') (I.prod (I'.prod I'')) (Equiv.prodAssoc M M' M'') x :=
  (mfderiv_prodAssoc x).symm

/-- Reassociating carries the tangent orientation of `(o × o') × o''` at `x` to that of
`o × (o' × o'')`, up to the identification of the index types. -/
private theorem map_mfderivAssocEquiv_orientationAt_prod (o : Orientation I M (Fin m))
    (o' : Orientation I' M' (Fin n)) (o'' : Orientation I'' M'' (Fin p))
    (x : (M × M') × M'') :
    _root_.Orientation.map (Fin (m + n + p))
        (mfderivAssocEquiv (I := I) (I' := I') (I'' := I'') x).toLinearEquiv
        (((o.prod o').prod o'').orientationAt x) =
      ((o.prod (o'.prod o'')).reindex (finCongr (add_assoc m n p).symm)).orientationAt
        (Equiv.prodAssoc M M' M'' x) := by
  rw [orientationAt_reindex, orientationAt_prod, orientationAt_prod, orientationAt_prod,
    orientationAt_prod]
  exact _root_.Orientation.map_prodAssoc_prod _ _ _ _ _ _

/-- **Associativity of product orientations.** Reassociating `(M × M') × M''` as `M × (M' × M'')`
preserves the product orientations at every point, once the index types `Fin (m + n + p)` and
`Fin (m + (n + p))` are identified. -/
theorem isOrientationPreservingAt_prodAssoc (o : Orientation I M (Fin m))
    (o' : Orientation I' M' (Fin n)) (o'' : Orientation I'' M'' (Fin p))
    (x : (M × M') × M'') :
    IsOrientationPreservingAt ((o.prod o').prod o'')
      ((o.prod (o'.prod o'')).reindex (finCongr (add_assoc m n p).symm))
      (Equiv.prodAssoc M M' M'') x := by
  rw [isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ _ (coe_mfderivAssocEquiv x),
    map_mfderivAssocEquiv_orientationAt_prod]

end Assoc

section ProdProdProdComm

variable {A B S T : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace S]
  [TopologicalSpace T] {EA EB ES ET HA HB HS HT : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [TopologicalSpace HA]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [TopologicalSpace HS]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET] [TopologicalSpace HT]
  {IA : ModelWithCorners ℝ EA HA} {IB : ModelWithCorners ℝ EB HB}
  {IS : ModelWithCorners ℝ ES HS} {IT : ModelWithCorners ℝ ET HT}
  [ChartedSpace HA A] [ChartedSpace HB B] [ChartedSpace HS S] [ChartedSpace HT T]
  [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IS 1 S] [IsManifold IT 1 T]
  {a b s t : ℕ}

/-- The derivative of `Equiv.prodProdProdComm A B S T` at `x`, as a continuous linear equivalence
of tangent spaces. -/
private def mfderivProdProdProdCommEquiv (x : (A × B) × (S × T)) :
    TangentSpace ((IA.prod IB).prod (IS.prod IT)) x ≃L[ℝ]
      TangentSpace ((IA.prod IS).prod (IB.prod IT)) (Equiv.prodProdProdComm A B S T x) :=
  -- The tangent spaces of the products are the products of the model spaces.
  ContinuousLinearEquiv.prodProdProdComm ℝ EA EB ES ET

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ ES]
  [FiniteDimensional ℝ ET] [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IS 1 S]
  [IsManifold IT 1 T] in
private theorem coe_mfderivProdProdProdCommEquiv (x : (A × B) × (S × T)) :
    (mfderivProdProdProdCommEquiv (IA := IA) (IB := IB) (IS := IS) (IT := IT) x :
      TangentSpace ((IA.prod IB).prod (IS.prod IT)) x →L[ℝ]
        TangentSpace ((IA.prod IS).prod (IB.prod IT)) (Equiv.prodProdProdComm A B S T x)) =
      mfderiv ((IA.prod IB).prod (IS.prod IT)) ((IA.prod IS).prod (IB.prod IT))
        (Equiv.prodProdProdComm A B S T) x := by
  have h₁ := hasMFDerivAt_fst (I := IA.prod IB) (I' := IS.prod IT) x
  have h₂ := hasMFDerivAt_snd (I := IA.prod IB) (I' := IS.prod IT) x
  have h := (((hasMFDerivAt_fst (I := IA) (I' := IB) x.1).comp x h₁).prodMk
      ((hasMFDerivAt_fst (I := IS) (I' := IT) x.2).comp x h₂)).prodMk
    (((hasMFDerivAt_snd (I := IA) (I' := IB) x.1).comp x h₁).prodMk
      ((hasMFDerivAt_snd (I := IS) (I' := IT) x.2).comp x h₂))
  -- `Equiv.prodProdProdComm` is the map `y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2))`.
  have e : ⇑(Equiv.prodProdProdComm A B S T) = fun y ↦ (((Prod.fst ∘ Prod.fst) y,
      (Prod.fst ∘ Prod.snd) y), (Prod.snd ∘ Prod.fst) y, (Prod.snd ∘ Prod.snd) y) := rfl
  rw [e, h.mfderiv]
  -- `ContinuousLinearEquiv.prodProdProdComm` is the same permutation of the components; the
  -- tangent spaces of the products are the products of the tangent spaces.
  rfl

/-- Exchanging the middle factors carries the product of the tangent orientations at `x` to
`(-1) ^ (b * s)` times the product in the new order, up to the identification of the index
types. -/
private theorem map_mfderivProdProdProdCommEquiv_orientationAt_prod
    (oA : Manifold.Orientation IA A (Fin a)) (oB : Manifold.Orientation IB B (Fin b))
    (oS : Manifold.Orientation IS S (Fin s)) (oT : Manifold.Orientation IT T (Fin t))
    (x : (A × B) × (S × T)) :
    _root_.Orientation.map (Fin (a + b + (s + t)))
        (mfderivProdProdProdCommEquiv (IA := IA) (IB := IB) (IS := IS) (IT := IT) x).toLinearEquiv
        (((oA.prod oB).prod (oS.prod oT)).orientationAt x) =
      (-1 : ℝˣ) ^ (b * s) • (((oA.prod oS).prod (oB.prod oT)).reindex
        (finCongr (by omega))).orientationAt (Equiv.prodProdProdComm A B S T x) := by
  rw [orientationAt_reindex, orientationAt_prod, orientationAt_prod, orientationAt_prod,
    orientationAt_prod, orientationAt_prod, orientationAt_prod]
  exact _root_.Orientation.map_prodProdProdComm_prod _ _ _ _ _ _ _ _

/-- **Exchanging the middle factors.** If `b * s` is even, the map
`Equiv.prodProdProdComm : (A × B) × (S × T) → (A × S) × (B × T)` preserves the product orientations
at every point, once the index types `Fin (a + b + (s + t))` and `Fin (a + s + (b + t))` are
identified. -/
theorem isOrientationPreservingAt_prodProdProdComm
    (oA : Manifold.Orientation IA A (Fin a)) (oB : Manifold.Orientation IB B (Fin b))
    (oS : Manifold.Orientation IS S (Fin s)) (oT : Manifold.Orientation IT T (Fin t))
    (h : Even (b * s)) (x : (A × B) × (S × T)) :
    IsOrientationPreservingAt ((oA.prod oB).prod (oS.prod oT))
      (((oA.prod oS).prod (oB.prod oT)).reindex (finCongr (by omega)))
      (Equiv.prodProdProdComm A B S T) x := by
  rw [isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ _ (coe_mfderivProdProdProdCommEquiv x),
    map_mfderivProdProdProdCommEquiv_orientationAt_prod, h.neg_one_pow, one_smul]

/-- If `b * s` is odd, the map `Equiv.prodProdProdComm : (A × B) × (S × T) → (A × S) × (B × T)`
reverses the product orientations at every point, once the index types are identified. -/
theorem isOrientationReversingAt_prodProdProdComm
    (oA : Manifold.Orientation IA A (Fin a)) (oB : Manifold.Orientation IB B (Fin b))
    (oS : Manifold.Orientation IS S (Fin s)) (oT : Manifold.Orientation IT T (Fin t))
    (h : Odd (b * s)) (x : (A × B) × (S × T)) :
    IsOrientationReversingAt ((oA.prod oB).prod (oS.prod oT))
      (((oA.prod oS).prod (oB.prod oT)).reindex (finCongr (by omega)))
      (Equiv.prodProdProdComm A B S T) x := by
  rw [isOrientationReversingAt_iff_of_coe_eq _ _ _ _ _ (coe_mfderivProdProdProdCommEquiv x),
    map_mfderivProdProdProdCommEquiv_orientationAt_prod, h.neg_one_pow, Module.Ray.neg_units_smul,
    one_smul]

end ProdProdProdComm

end TauCeti.Manifold.Orientation

namespace TauCeti

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- Products of orientable manifolds with corners are orientable. -/
instance [Orientable I M] [Orientable I' M'] : Orientable (I.prod I') (M × M') := by
  obtain ⟨o⟩ := Orientable.nonempty_orientation (I := I) (M := M)
  obtain ⟨o'⟩ := Orientable.nonempty_orientation (I := I') (M := M')
  constructor
  rw [Module.finrank_prod]
  exact ⟨o.prod o'⟩

section ChartedSpaceProd

attribute [local instance low] chartedSpaceProd

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  [TopologicalSpace N'] [ChartedSpace E' N'] [IsManifold 𝓘(ℝ, E') 1 N']

/-- A product of orientable manifolds modelled on normed spaces `E` and `E'` is orientable for the
model `𝓘(ℝ, E × E')` of its product charts with values in `E × E'` (`TauCeti.chartedSpaceProd`).
These are the charts of the product model `𝓘(ℝ, E).prod 𝓘(ℝ, E')`, read in the normed space
`E × E'` rather than in the type synonym `ModelProd E E'`. -/
theorem orientable_chartedSpaceProd [Orientable 𝓘(ℝ, E) N] [Orientable 𝓘(ℝ, E') N'] :
    Orientable 𝓘(ℝ, E × E') (N × N') := by
  obtain ⟨o⟩ := Orientable.nonempty_orientation (I := 𝓘(ℝ, E).prod 𝓘(ℝ, E')) (M := N × N')
  exact ⟨⟨o.congrModel modelWithCornersSelf_prod.symm⟩⟩

namespace Manifold.Orientation

attribute [local instance] isManifold_chartedSpaceProd

/-- **The product orientation in the product charts with values in `E × E'`**: the product
orientation `o.prod o'`, read for the model `𝓘(ℝ, E × E')` of the charts
`TauCeti.chartedSpaceProd` and indexed by `Fin (finrank ℝ (E × E'))`, the index type of
orientations of a manifold modelled on `E × E'`. It lists the tangent directions of `N` before
those of `N'` (`TauCeti.Manifold.Orientation.orientationAt_prodChartedSpaceProd`). -/
def prodChartedSpaceProd (o : Orientation 𝓘(ℝ, E) N (Fin (Module.finrank ℝ E)))
    (o' : Orientation 𝓘(ℝ, E') N' (Fin (Module.finrank ℝ E'))) :
    Orientation 𝓘(ℝ, E × E') (N × N') (Fin (Module.finrank ℝ (E × E'))) :=
  ((o.prod o').congrModel modelWithCornersSelf_prod.symm).reindex
    (finCongr Module.finrank_prod.symm)

/-- The product orientation in the product charts induces at `x` the ordered product of the tangent
orientations at `x.1` and `x.2`. -/
@[simp]
theorem orientationAt_prodChartedSpaceProd
    (o : Orientation 𝓘(ℝ, E) N (Fin (Module.finrank ℝ E)))
    (o' : Orientation 𝓘(ℝ, E') N' (Fin (Module.finrank ℝ E'))) (x : N × N') :
    (o.prodChartedSpaceProd o').orientationAt x =
      _root_.Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, E) x.1 × TangentSpace 𝓘(ℝ, E') x.2)
        (finCongr Module.finrank_prod.symm)
        ((o.orientationAt x.1).prod (o'.orientationAt x.2) rfl rfl) := by
  rw [prodChartedSpaceProd, orientationAt_reindex,
    orientationAt_congrModel (I := 𝓘(ℝ, E).prod 𝓘(ℝ, E')) (J := 𝓘(ℝ, E × E')),
    orientationAt_prod]
  -- The tangent spaces at `x` for the two models are both `E × E'`; the rank proofs are
  -- proof-irrelevant.
  rfl

/-- Reversing the first factor reverses the product orientation in the product charts. -/
@[simp]
theorem prodChartedSpaceProd_neg_left (o : Orientation 𝓘(ℝ, E) N (Fin (Module.finrank ℝ E)))
    (o' : Orientation 𝓘(ℝ, E') N' (Fin (Module.finrank ℝ E'))) :
    (-o).prodChartedSpaceProd o' = -o.prodChartedSpaceProd o' := by
  rw [prodChartedSpaceProd, prod_neg_left, neg_congrModel, reindex_neg, prodChartedSpaceProd]

/-- Reversing the second factor reverses the product orientation in the product charts. -/
@[simp]
theorem prodChartedSpaceProd_neg_right (o : Orientation 𝓘(ℝ, E) N (Fin (Module.finrank ℝ E)))
    (o' : Orientation 𝓘(ℝ, E') N' (Fin (Module.finrank ℝ E'))) :
    o.prodChartedSpaceProd (-o') = -o.prodChartedSpaceProd o' := by
  rw [prodChartedSpaceProd, prod_neg_right, neg_congrModel, reindex_neg, prodChartedSpaceProd]

end Manifold.Orientation

end ChartedSpaceProd

end TauCeti
