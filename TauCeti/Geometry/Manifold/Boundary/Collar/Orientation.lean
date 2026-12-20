/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.Boundary.TangentSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Orientation.MoveLast

/-!
# Collars and orientations

Let `M` be an oriented `(n + 1)`-manifold with boundary, and let `c : ∂M × [0, 1) → M` be a
smooth collar. Give `∂M` the induced (outward normal first) orientation and `[0, 1)` its
standard orientation, in which the depth direction pointing into `M` is positive. The collar
then carries the product orientation of `∂M × [0, 1)` to the orientation of `M` up to the sign
`(-1) ^ (n + 1)`: at a point of the zero slice, the product basis lists the `n` boundary
directions before the inward depth vector, while the outward-first convention lists the
negated depth vector first.

## Main definitions

* `TauCeti.normalIioOrientation`: the standard orientation of the depth parameter `[0, 1)`.

## Main results

* `TauCeti.SmoothCollar.isOrientationPreservingAt_boundaryOrientation_prod_ite`: a collar
  preserves orientations from `∂M × [0, 1)` to `(-1) ^ (n + 1)` times the orientation of `M`.
* `TauCeti.SmoothCollar.isOrientationPreservingAt_boundaryOrientation_prod`: for `n` odd, a
  collar preserves orientations from `∂M × [0, 1)` to `M`.
* `TauCeti.SmoothCollar.isOrientationReversingAt_boundaryOrientation_prod`: for `n` even, a
  collar reverses them.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218, Proposition 15.24.
-/

public section

noncomputable section

open Function Set Topology

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace Manifold.Orientation _root_.Orientation

/-- The standard orientation of the depth parameter `[0, 1)` of a collar, in which the unit
vector of `EuclideanSpace ℝ (Fin 1)`, pointing into the half-space, is positive. -/
def normalIioOrientation : Manifold.Orientation (𝓡∂ 1) (normalIioOpens 1) (Fin 1) :=
  (Manifold.Orientation.model (I := 𝓡∂ 1)
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp)).restrict (normalIioOpens 1)

/-- The standard orientation of `[0, 1)` is the constant model orientation of the unit vector,
restricted to `[0, 1)`. -/
theorem normalIioOrientation_def : normalIioOrientation =
    (Manifold.Orientation.model (I := 𝓡∂ 1) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation
      (by simp)).restrict (normalIioOpens 1) := (rfl)

/-- At every depth, the standard orientation of `[0, 1)` is the one of the unit vector. -/
@[simp]
theorem orientationAt_normalIioOrientation (t : normalIioOpens 1) :
    normalIioOrientation.orientationAt t =
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation := by
  simp only [normalIioOrientation, orientationAt_restrict, orientationAt_model]
  -- Both sides are the same orientation, read in `TangentSpace (𝓡∂ 1) t` and in the model space.
  rfl

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]

namespace SmoothCollar

local instance : IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M

variable (c : SmoothCollar n k M) (hk : 1 ≤ k)
  (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))

include hk in
omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- The derivative of a collar at a point `(x, 0)` of its zero slice restricts on the boundary
directions to the derivative of the boundary inclusion. -/
theorem mfderiv_apply_inl (x : ↥((𝓡∂ (n + 1)).boundary M))
    (v : TangentSpace (𝓡 n) x) :
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c (x, normalIioOpensZero one_pos) (v, 0) =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x v :=
  ((c.isLocalDiffeomorph (x, normalIioOpensZero one_pos)).mdifferentiableAt
    (ENat.one_le_iff_ne_zero_withTop.mp hk)).mfderiv_apply_inl_eq_of_eventuallyEq
      (.of_forall c.apply_zero) v

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- **Fermat's theorem along the depth direction.** If `f : M → ℝ` attains its minimum at a
boundary point `x`, then the derivative of `f ∘ c` at `(x, 0)` is nonnegative on the unit depth
vector: this is `mvfderiv_nonneg_of_isLocalMin` for the depth slice `t ↦ f (c (x, t))`. -/
private theorem mvfderiv_comp_apply_inr_nonneg (x : ↥((𝓡∂ (n + 1)).boundary M)) {f : M → ℝ}
    (hle : ∀ y, f x ≤ f y) :
    0 ≤ mvfderiv ((𝓡 n).prod (𝓡∂ 1)) (f ∘ c) (x, normalIioOpensZero one_pos)
      (0, EuclideanSpace.single 0 1) := by
  let t₀ : normalIioOpens 1 := normalIioOpensZero one_pos
  have hcx : c (x, t₀) = x := c.apply_zero x
  by_cases hfc : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ) (f ∘ c) (x, t₀)
  swap
  · exact not_lt.mp fun h ↦ hfc (mdifferentiableAt_of_mvfderiv_apply_ne_zero h.ne)
  have hchain := mvfderiv_comp_apply t₀ hfc
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id : MDifferentiableAt (𝓡∂ 1)
      ((𝓡 n).prod (𝓡∂ 1)) (fun t ↦ (x, t)) t₀) (EuclideanSpace.single 0 1)
  rw [mfderiv_prod_right] at hchain
  have hb : t₀ ∈ (𝓡∂ 1).boundary (normalIioOpens 1) :=
    (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ t₀)).2 (by
      -- The chart of the open subset at `t₀` is the identity of the half-space.
      change (t₀ : EuclideanHalfSpace 1).val 0 = 0
      simp [t₀, EuclideanHalfSpace.coe_normalIioOpensZero])
  refine hchain ▸ mvfderiv_nonneg_of_isLocalMin hb (.of_forall fun t ↦ ?_) ?_
  · simpa only [Function.comp_apply, hcx] using hle (c (x, t))
  · exact (isOutwardPointing_iff_proj hb).not.2 (by simp)

include hk in
/-- The derivative of a collar at a point `(x, 0)` of its zero slice carries the unit depth
vector to an inward vector: its negative points outward. -/
theorem isOutwardPointing_neg_mfderiv_apply_inr (x : ↥((𝓡∂ (n + 1)).boundary M)) :
    IsOutwardPointing (x : M) (-mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c
      (x, normalIioOpensZero one_pos) (0, EuclideanSpace.single 0 1)) := by
  let I₂ := (𝓡 n).prod (𝓡∂ 1)
  let p₀ : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 := (x, normalIioOpensZero one_pos)
  have hcx : c p₀ = x := c.apply_zero x
  have hx : (x : M) ∈ (𝓡∂ (n + 1)).boundary M := x.property
  -- The normal coordinate `x₀` of the preferred chart at `x` has a minimum at `x`.
  let x₀ : M → ℝ := fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (x : M) y).val 0
  have hle (y : M) : x₀ x ≤ x₀ y := normal_le_of_mem_boundary hx (mem_chart_source _ _) y
  have hx₀ : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) x₀ (c p₀) :=
    hcx ▸ mdifferentiableAt_chartAt_normal _
  have hne : mvfderiv (𝓡∂ (n + 1)) x₀ (x : M) ≠ 0 :=
    mvfderiv_normal_ne_zero (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
  refine (isOutwardPointing_neg_iff_mvfderiv_pos_of_isLocalMin hx (.of_forall hle) hne _).2 ?_
  have hk0 := ENat.one_le_iff_ne_zero_withTop.mp hk
  -- The derivative of `x₀ ∘ c` at `p₀` is that of `x₀` at `x` after `dc`; it is nonnegative on
  -- the depth direction, and nonzero there since it vanishes on the boundary directions and
  -- `dc` is onto.
  have hcomp := mvfderiv_comp_apply p₀ hx₀ ((c.isLocalDiffeomorph p₀).mdifferentiableAt hk0)
    (0, EuclideanSpace.single 0 1)
  rw [hcx] at hcomp
  refine (hcomp ▸ c.mvfderiv_comp_apply_inr_nonneg x hle).lt_of_ne fun h0 ↦ hne ?_
  have hL : (mvfderiv (𝓡∂ (n + 1)) x₀ (x : M)).comp (mfderiv I₂ (𝓡∂ (n + 1)) c p₀) = 0 := by
    refine ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ ?_
    have ht : ((v, t) : TangentSpace I₂ p₀) = (v, 0) + t 0 • (0, EuclideanSpace.single 0 1) := by
      ext i
      · simp
      · simp [Subsingleton.elim i 0]
    -- Name the composite: `rw` cannot match `map_add` through the `TangentSpace` types.
    let L : TangentSpace I₂ p₀ →L[ℝ] ℝ :=
      (mvfderiv (𝓡∂ (n + 1)) x₀ (x : M)).comp (mfderiv I₂ (𝓡∂ (n + 1)) c p₀)
    have h1 : L (v, 0) = 0 :=
      (mvfderiv_eq_zero_iff_mem_boundaryTangentSpace_of_isLocalMin (q := x) (.of_forall hle) hne
        _).2 (c.mfderiv_apply_inl hk x v ▸ mfderiv_subtypeVal_mem_boundaryTangentSpace x v)
    have h2 : L (0, EuclideanSpace.single 0 1) = 0 := h0.symm
    change L (v, t) = 0
    rw [ht]
    exact ((L.map_add _ _).trans (congrArg (L (v, 0) + ·) (L.map_smul _ _))).trans
      (by rw [h1, h2, smul_zero, add_zero])
  ext w
  obtain ⟨u, rfl⟩ := ((c.isLocalDiffeomorph p₀).isInvertible_mfderiv hk0).surjective w
  exact DFunLike.congr_fun hL u

include hk in
/-- At a point `(x, 0)` of the zero slice, the collar preserves orientations from the product of
the induced boundary orientation and the standard orientation of `[0, 1)` to `(-1) ^ (n + 1) o`,
that is, to `o` for `n` odd and to `-o` for `n` even. -/
private theorem isOrientationPreservingAt_zero (x : ↥((𝓡∂ (n + 1)).boundary M)) :
    IsOrientationPreservingAt ((boundaryOrientation o).prod normalIioOrientation)
      (if Even n then -o else o) c (x, normalIioOpensZero one_pos) := by
  let I₂ := (𝓡 n).prod (𝓡∂ 1)
  let p₀ : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 := (x, normalIioOpensZero one_pos)
  have hcx : c p₀ = x := c.apply_zero x
  obtain ⟨D, hD⟩ := (c.isLocalDiffeomorph p₀).isInvertible_mfderiv
    (ENat.one_le_iff_ne_zero_withTop.mp hk)
  -- The product basis at `p₀`: a basis of `T_x ∂M` followed by the unit depth vector.
  let b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) := (EuclideanSpace.basisFun _ ℝ).toBasis
  let e : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) (normalIioOpensZero one_pos (ε := 1))) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let B : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I₂ p₀) := (b.prod e).reindex finSumFinEquiv
  let B' := B.map D.toLinearEquiv
  rw [isOrientationPreservingAt_iff_of_basis B B' fun i ↦ by
    rw [Module.Basis.map_apply, ← hD, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.coe_coe]]
  have he :
      e.orientation = normalIioOrientation.orientationAt (normalIioOpensZero one_pos) :=
    (orientationAt_normalIioOrientation _).symm
  refine (orientation_eq_orientationAt_prod_iff (boundaryOrientation o) normalIioOrientation
    (x := p₀) b e).trans ?_
  rw [iff_true_right he]
  -- The outward-first basis `(-w, dι b)` of `T_x M`, where `w = dc (0, e₀)`.
  let w : TangentSpace (𝓡∂ (n + 1)) (x : M) := D (0, EuclideanSpace.single 0 1)
  have hw : IsOutwardPointing (x : M) (-w) := by
    have h := c.isOutwardPointing_neg_mfderiv_apply_inr hk x
    rwa [← hD] at h
  let B'' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) (x : M)) := B'.consNegLast
  have hB'' : ⇑B'' = Fin.cons (-w) fun i ↦ mfderiv (𝓡 n) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x (b i) := by
    refine B'.coe_consNegLast.trans (congrArg₂ Fin.cons ?_ (funext fun i ↦ ?_))
    · -- `e 0` is read in `TangentSpace (𝓡∂ 1) _`; its value is the model vector `single 0 1`.
      have h : B (Fin.last n) = (0, EuclideanSpace.single 0 1) :=
        (b.prod_reindex_finSumFinEquiv_last e).trans <| Prod.ext rfl
          (show (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0 = EuclideanSpace.single 0 1 by
            rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply])
      rw [Module.Basis.map_apply, h, ContinuousLinearEquiv.coe_toLinearEquiv]
      -- `w` is `D (0, single 0 1)`, read in `TangentSpace I₂ p₀` rather than the model.
      exact rfl
    · have h : B i.castSucc = (b i, 0) := b.prod_reindex_finSumFinEquiv_castAdd e i
      rw [Function.comp_apply, Module.Basis.map_apply, h, ← c.mfderiv_apply_inl hk x (b i), ← hD,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_coe]
      -- The two sides differ only in reading `(b i, 0)` in `TangentSpace I₂ p₀` or the model.
      exact rfl
  -- `B''` lives at `x = c p₀`; `orientationAt` has point-dependent type, hence `eq_of_heq`.
  have hO (o' : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))) :
      o'.orientationAt (c p₀) = o'.orientationAt (x : M) := eq_of_heq (by rw [hcx])
  -- `B'.orientation_consNegLast` is stated at `c p₀`; `show` reads it at `x`, as `B''` is.
  rw [boundaryOrientation_spec o x hw b B'' hB'',
    show B''.orientation = -((-1 : ℝˣ) ^ n • B'.orientation) from B'.orientation_consNegLast]
  refine (neg_neg_one_pow_smul_eq_iff (M := TangentSpace (𝓡∂ (n + 1)) (x : M)) _ _).trans ?_
  split_ifs with hn <;> simp only [orientationAt_neg, hO, hn, ↓reduceIte] <;> exact Iff.rfl

include hk in
/-- Orientation preservation by a collar is constant along each depth segment `{x} × [0, 1)`. -/
private theorem isOrientationPreservingAt_iff_zero
    (o' : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))
    (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    IsOrientationPreservingAt ((boundaryOrientation o).prod normalIioOrientation) o' c p ↔
      IsOrientationPreservingAt ((boundaryOrientation o).prod normalIioOrientation) o' c
        (p.1, normalIioOpensZero one_pos) :=
  (isPreconnected_singleton.prod isPreconnected_univ).isOrientationPreservingAt_iff
    (s := ({p.1} : Set ↥((𝓡∂ (n + 1)).boundary M)) ×ˢ univ)
    (fun q _ ↦ (c.isLocalDiffeomorph q).contMDiffAt.of_le hk)
    (fun q _ ↦ (c.isLocalDiffeomorph q).isInvertible_mfderiv
      (ENat.one_le_iff_ne_zero_withTop.mp hk)) _ _
    ⟨rfl, trivial⟩ ⟨rfl, trivial⟩

include hk in
/-- **A collar carries the product orientation to `(-1) ^ (n + 1) o`.** For an orientation `o` of
`M`, a collar `c : ∂M × [0, 1) → M` preserves orientations from the product of the induced
boundary orientation and the standard orientation of `[0, 1)` to `o` if `n` is odd and to `-o`
if `n` is even. -/
theorem isOrientationPreservingAt_boundaryOrientation_prod_ite
    (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    IsOrientationPreservingAt ((boundaryOrientation o).prod normalIioOrientation)
      (if Even n then -o else o) c p :=
  (c.isOrientationPreservingAt_iff_zero hk o _ p).2 (c.isOrientationPreservingAt_zero hk o p.1)

include hk in
/-- **A collar preserves orientations in odd boundary dimension.** For an orientation `o` of `M`
and `n` odd, a collar `c : ∂M × [0, 1) → M` preserves orientations from the product of the
induced boundary orientation and the standard orientation of `[0, 1)` to `o`. -/
theorem isOrientationPreservingAt_boundaryOrientation_prod (hn : Odd n)
    (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    IsOrientationPreservingAt ((boundaryOrientation o).prod normalIioOrientation) o c p := by
  simpa only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte] using
    c.isOrientationPreservingAt_boundaryOrientation_prod_ite hk o p

include hk in
/-- **A collar reverses orientations in even boundary dimension.** For an orientation `o` of `M`
and `n` even, a collar `c : ∂M × [0, 1) → M` reverses orientations from the product of the
induced boundary orientation and the standard orientation of `[0, 1)` to `o`. -/
theorem isOrientationReversingAt_boundaryOrientation_prod (hn : Even n)
    (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    IsOrientationReversingAt ((boundaryOrientation o).prod normalIioOrientation) o c p := by
  have h := c.isOrientationPreservingAt_boundaryOrientation_prod_ite hk o p
  simp only [hn, ↓reduceIte] at h
  exact (isOrientationPreservingAt_neg_right _ _ _ _).1 h


include c in
/-- **Orientation preservation extends from the interior along the collar.** A map out of `M` that
is `C¹` with invertible derivative everywhere preserves orientations at every point once it does at
the interior points: a boundary point `x` is joined to interior points by the collar segment through
`x`, along which orientation preservation is constant. -/
theorem isOrientationPreservingAt_of_forall_interior {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold I' 1 X] {f : M → X} (hf : ContMDiff (𝓡∂ (n + 1)) I' 1 f)
    (hd : ∀ x, (mfderiv (𝓡∂ (n + 1)) I' f x).IsInvertible)
    {O : Manifold.Orientation I' X (Fin (n + 1))}
    (h : ∀ x ∈ (𝓡∂ (n + 1)).interior M, IsOrientationPreservingAt o O f x) (x : M) :
    IsOrientationPreservingAt o O f x := by
  by_cases hx : x ∈ (𝓡∂ (n + 1)).interior M
  · exact h x hx
  have hb : x ∈ (𝓡∂ (n + 1)).boundary M := by
    rwa [← ModelWithCorners.compl_interior, mem_compl_iff]
  let half : normalIioOpens 1 := (homeomorphNormalIioOpens 1).symm ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : c (⟨x, hb⟩, half) ∈ (𝓡∂ (n + 1)).interior M := by
    rw [c.apply_mem_interior_iff, coe_homeomorphNormalIioOpens_symm,
      normalRay_coe_apply_of_nonneg (by norm_num)]
    norm_num
  have hs := (isPreconnected_range (f := fun t : normalIioOpens 1 ↦ c (⟨x, hb⟩, t))
    (c.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
    ).isOrientationPreservingAt_iff (fun y _ ↦ hf.contMDiffAt) (fun y _ ↦ hd y) o O
    ⟨half, rfl⟩ ⟨normalIioOpensZero one_pos, rfl⟩
  have h0 := hs.1 (h _ hhalf)
  simp only [c.apply_zero] at h0
  exact h0

end SmoothCollar

end TauCeti
