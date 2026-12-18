/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Orientation.Prod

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

open _root_.TauCeti.EuclideanHalfSpace Manifold.Orientation

/-- The standard orientation of the depth parameter `[0, 1)` of a collar, in which the unit
vector of `EuclideanSpace ℝ (Fin 1)`, pointing into the half-space, is positive. -/
def normalIioOrientation : Manifold.Orientation (𝓡∂ 1) (normalIioOpens 1) (Fin 1) :=
  (Manifold.Orientation.model (I := 𝓡∂ 1)
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp)).restrict (normalIioOpens 1)

/-- At every depth, the standard orientation of `[0, 1)` is the one of the unit vector. -/
@[simp]
theorem orientationAt_normalIioOrientation (t : normalIioOpens 1) :
    normalIioOrientation.orientationAt t =
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation := by
  simp only [normalIioOrientation, orientationAt_restrict, orientationAt_model]
  rfl

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]

namespace SmoothCollar

local instance : IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M

variable (c : SmoothCollar n k M) (hk : 1 ≤ k)
  (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- The derivative of a collar at a point `(x, 0)` of its zero slice restricts on the boundary
directions to the derivative of the boundary inclusion. -/
private theorem mfderiv_apply_inl (hk : 1 ≤ k) (x : ↥((𝓡∂ (n + 1)).boundary M))
    (v : TangentSpace (𝓡 n) x) :
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c (x, normalIioOpensZero one_pos) (v, 0) =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x v := by
  have hc : c ∘ (fun y ↦ (y, normalIioOpensZero one_pos)) = Subtype.val :=
    funext fun y ↦ c.apply_zero y
  have hd := (c.isLocalDiffeomorph (x, normalIioOpensZero one_pos)).mdifferentiableAt
    (ENat.one_le_iff_ne_zero_withTop.mp hk)
  have h := mfderiv_comp_apply (f := fun y : (𝓡∂ (n + 1)).boundary M ↦
    (y, normalIioOpensZero one_pos)) x hd (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
  rw [hc, mfderiv_prod_left] at h
  exact h.symm

/-- A continuous linear functional on `E × ℝ¹` vanishing on `E × 0` and on the unit vector of
`ℝ¹` vanishes. -/
private theorem continuousLinearMap_eq_zero_of_apply_inl {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (hl : ∀ v, L (v, 0) = 0)
    (hr : L (0, EuclideanSpace.single 0 1) = 0) : L = 0 := by
  refine ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ ?_
  have ht : ((v, t) : E × EuclideanSpace ℝ (Fin 1)) =
      (v, 0) + t 0 • (0, EuclideanSpace.single 0 1) := by
    ext i
    · simp
    · simp [Subsingleton.elim i 0]
  change L (v, t) = 0
  rw [ht, map_add, map_smul, hl, hr, smul_zero, add_zero]

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- **Fermat's theorem along the depth direction.** If `f : M → ℝ` attains its minimum at a
boundary point `x`, then the derivative of `f ∘ c` at `(x, 0)` is nonnegative on the unit depth
vector, which points into the product model. -/
private theorem mvfderiv_comp_apply_inr_nonneg (hk : 1 ≤ k) (x : ↥((𝓡∂ (n + 1)).boundary M))
    {f : M → ℝ} (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f x) (hle : ∀ y, f x ≤ f y) :
    0 ≤ mvfderiv ((𝓡 n).prod (𝓡∂ 1)) (f ∘ c) (x, normalIioOpensZero one_pos)
      (0, EuclideanSpace.single 0 1) := by
  let I₂ := (𝓡 n).prod (𝓡∂ 1)
  let p₀ : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 := (x, normalIioOpensZero one_pos)
  have hcx : c p₀ = x := c.apply_zero x
  have hc : MDifferentiableAt I₂ (𝓡∂ (n + 1)) c p₀ :=
    (c.isLocalDiffeomorph p₀).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hk)
  have hd := ((hcx ▸ hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f (c p₀)).comp p₀ hc).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] at hd
  have hp₀ := mem_extChartAt_source (I := I₂) p₀
  have hmin : IsLocalMinOn ((f ∘ c) ∘ (extChartAt I₂ p₀).symm) (range I₂)
      (extChartAt I₂ p₀ p₀) := by
    refine IsMinFilter.comp_of_tendsto ?_ (map_extChartAt_symm_nhdsWithin_range' hp₀).le
    rw [(extChartAt I₂ p₀).left_inv hp₀]
    exact .of_forall fun q ↦ by simpa only [Function.comp_apply, hcx] using hle (c q)
  have hcone : ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) ∈
      posTangentConeAt (range I₂) (extChartAt I₂ p₀ p₀) := by
    apply mem_posTangentConeAt_of_segment_subset
    refine I₂.convex_range.segment_subset (extChartAt_target_subset_range p₀
      (mem_extChartAt_target p₀)) ?_
    have hr := extChartAt_target_subset_range p₀ (mem_extChartAt_target (I := I₂) p₀)
    rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace] at hr ⊢
    refine ⟨by simp, ?_⟩
    have h2 : 0 ≤ (extChartAt I₂ p₀ p₀).2 0 := hr.2
    have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
    simp only [Prod.snd_add, mem_ofPred_eq, PiLp.add_apply, h1]
    linarith
  exact hmin.hasFDerivWithinAt_nonneg hd hcone

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- The normal coordinate of the preferred chart at a boundary point `x` vanishes along the
boundary, so its derivative kills the image under `dc` of every boundary direction at `(x, 0)`.
-/
private theorem mvfderiv_normal_mfderiv_apply_inl (hk : 1 ≤ k)
    (x : ↥((𝓡∂ (n + 1)).boundary M)) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡∂ (n + 1)) (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (x : M) y).val 0)
      (x : M) (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c (x, normalIioOpensZero one_pos)
        (v, 0)) = 0 := by
  have hval : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x :=
    (contMDiff_subtypeVal_boundary (k := 1) x).mdifferentiableAt one_ne_zero
  have h0 : (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (x : M) y).val 0) ∘ Subtype.val
      =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanHalfSpace (n + 1)) (x : M)).open_source.mem_nhds
        (mem_chart_source _ _))] with y hy
    exact (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hy).mp y.property
  rw [c.mfderiv_apply_inl hk x v, ← mvfderiv_comp_apply x (mdifferentiableAt_chartAt_normal _)
    hval v, h0.mvfderiv_eq, mvfderiv_const]
  rfl

/-- The derivative of a collar at a point `(x, 0)` of its zero slice carries the unit depth
vector to an inward vector: its negative points outward. -/
private theorem isOutwardPointing_neg_mfderiv_apply_inr (hk : 1 ≤ k)
    (x : ↥((𝓡∂ (n + 1)).boundary M)) :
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
  refine (hcomp ▸ c.mvfderiv_comp_apply_inr_nonneg hk x (mdifferentiableAt_chartAt_normal _)
    hle).lt_of_ne fun h0 ↦ hne ?_
  have hL := continuousLinearMap_eq_zero_of_apply_inl
    ((mvfderiv (𝓡∂ (n + 1)) x₀ (x : M)).comp (mfderiv I₂ (𝓡∂ (n + 1)) c p₀))
    (c.mvfderiv_normal_mfderiv_apply_inl hk x) h0.symm
  ext w
  obtain ⟨u, rfl⟩ := ((c.isLocalDiffeomorph p₀).isInvertible_mfderiv hk0).surjective w
  exact DFunLike.congr_fun hL u

/-- Moving the last vector of a basis to the front and negating it multiplies the orientation by
`-(-1) ^ n`. -/
private theorem exists_basis_cons_neg_last {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : Module.Basis (Fin (n + 1)) ℝ V) :
    ∃ B'' : Module.Basis (Fin (n + 1)) ℝ V,
      ⇑B'' = Fin.cons (-B (Fin.last n)) (B ∘ Fin.castSucc) ∧
        B''.orientation = -((-1 : ℝˣ) ^ n • B.orientation) := by
  classical
  refine ⟨(B.reindex (Fin.last n).cycleRange).unitsSMul (Function.update 1 0 (-1)), ?_, ?_⟩
  · funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
        Fin.cycleRange_symm_zero, Function.update_self, Units.neg_smul, one_smul, Fin.cons_zero]
    · simp only [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
        Fin.cycleRange_symm_succ, Fin.succAbove_last, Function.update_of_ne (Fin.succ_ne_zero i),
        Pi.one_apply, one_smul, Fin.cons_succ, Function.comp_apply]
  · rw [Module.Basis.orientation_neg_single, Module.Basis.orientation_reindex_cycleRange,
      Fin.val_last]

/-- The sign `-(-1) ^ n` relating two orientations, as a case split on the parity of `n`. -/
private theorem neg_neg_one_pow_smul_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X Y : _root_.Orientation ℝ V (Fin (n + 1))) :
    -((-1 : ℝˣ) ^ n • X) = Y ↔ X = if Even n then -Y else Y := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_smul]
    simp only [hn, ↓reduceIte]
    exact neg_eq_iff_eq_neg (G := _root_.Orientation ℝ V (Fin (n + 1)))
  · rw [hn.neg_one_pow, Module.Ray.units_smul_of_neg _ (by simp)]
    simp only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte]
    exact Iff.of_eq (congrArg (· = Y) (neg_neg X))

/-- At a point `(x, 0)` of the zero slice, the collar preserves orientations from the product of
the induced boundary orientation and the standard orientation of `[0, 1)` to `(-1) ^ (n + 1) o`,
that is, to `o` for `n` odd and to `-o` for `n` even. -/
private theorem isOrientationPreservingAt_zero (hk : 1 ≤ k) (x : ↥((𝓡∂ (n + 1)).boundary M)) :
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
  rw [isOrientationPreservingAt_iff_of_basis B B' fun i ↦ by rw [Module.Basis.map_apply, ← hD]; rfl]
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
  obtain ⟨B₀, hB₀, hor⟩ := exists_basis_cons_neg_last B'
  let B'' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) (x : M)) := B₀
  have hB'' : ⇑B'' = Fin.cons (-w) fun i ↦ mfderiv (𝓡 n) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x (b i) := by
    refine hB₀.trans (congrArg₂ Fin.cons ?_ ?_)
    · -- The bases below live on `TangentSpace` types while their vectors are stated in the
      -- model spaces; `simp` does not see through this, so the basis lemmas use `erw`.
      have h : (b.prod e) (Sum.inr 0) = (0, EuclideanSpace.single 0 1) :=
        Prod.ext (b.prod_apply_inr_fst e 0) ((b.prod_apply_inr_snd e 0).trans
          (show (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0 = EuclideanSpace.single 0 1 by
            rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]))
      erw [Module.Basis.map_apply, Module.Basis.reindex_apply, finSumFinEquiv_symm_last, h]
      rfl
    · funext i
      have h : (b.prod e) (Sum.inl i) = (b i, 0) :=
        Prod.ext (b.prod_apply_inl_fst e i) (b.prod_apply_inl_snd e i)
      rw [← c.mfderiv_apply_inl hk x (b i), ← hD]
      erw [Function.comp_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
        finSumFinEquiv_symm_apply_castSucc, h]
      rfl
  have hO (o' : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))) :
      o'.orientationAt (c p₀) = o'.orientationAt (x : M) := eq_of_heq (by rw [hcx])
  -- `B''` is `B₀` read in the tangent space at `x = c p₀`.
  rw [boundaryOrientation_spec o x hw b B'' hB'',
    show B''.orientation = -((-1 : ℝˣ) ^ n • B'.orientation) from hor]
  refine (neg_neg_one_pow_smul_eq_iff (V := TangentSpace (𝓡∂ (n + 1)) (x : M)) _ _).trans ?_
  split_ifs <;> simp only [orientationAt_neg, hO] <;> exact Iff.rfl

/-- Orientation preservation by a collar is constant along each depth segment `{x} × [0, 1)`. -/
private theorem isOrientationPreservingAt_iff_zero (hk : 1 ≤ k)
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
/-- **A collar preserves orientations in odd boundary dimension.** For an orientation `o` of `M`
and `n` odd, a collar `c : ∂M × [0, 1) → M` preserves orientations from the product of the
induced boundary orientation and the standard orientation of `[0, 1)` to `o`. -/
theorem isOrientationPreservingAt_boundaryOrientation_prod (hn : Odd n)
    (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    IsOrientationPreservingAt ((boundaryOrientation o).prod normalIioOrientation) o c p := by
  have h := c.isOrientationPreservingAt_zero o hk p.1
  simp only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte] at h
  exact (c.isOrientationPreservingAt_iff_zero o hk o p).2 h

include hk in
/-- **A collar reverses orientations in even boundary dimension.** For an orientation `o` of `M`
and `n` even, a collar `c : ∂M × [0, 1) → M` reverses orientations from the product of the
induced boundary orientation and the standard orientation of `[0, 1)` to `o`. -/
theorem isOrientationReversingAt_boundaryOrientation_prod (hn : Even n)
    (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    IsOrientationReversingAt ((boundaryOrientation o).prod normalIioOrientation) o c p := by
  have h := c.isOrientationPreservingAt_zero o hk p.1
  simp only [hn, ↓reduceIte] at h
  exact (isOrientationPreservingAt_neg_right _ _ _ _).1
    ((c.isOrientationPreservingAt_iff_zero o hk (-o) p).2 h)

end SmoothCollar

end TauCeti
