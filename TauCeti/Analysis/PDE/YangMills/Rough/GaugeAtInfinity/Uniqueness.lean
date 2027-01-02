/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.GoodRepresentative
import TauCeti.AlgebraicTopology.Sphere.Zero
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.ExteriorDomain
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Group
import TauCeti.Analysis.PDE.YangMills.StructureGroup.MatrixInclusion
import TauCeti.Geometry.Lie.Subgroup.Unitary.IdentityComponent
import TauCeti.MeasureTheory.Function.Lp.Homogeneous

/-!
# Uniqueness of gauges at infinity

Let `S` be a compact matrix structure group with group `G`, and let `E` be a real inner product
space of finite dimension `d ≠ 1`. Let `A` and `A'` be global potentials of the same connection,
`A' = P·A`, with good global representatives `(O, B)` and `(O', B')`
(`TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative`). Then there are constants `c, c' ∈ G`
such that on the unit sphere

`O'` is homotopic to `c O c'`.

The constants are needed if `G` is not connected: for `G = {1, -1}` both constants are gauges at
infinity for the potential `0`. If `G` is connected, `O'` is homotopic to `O`.

Outside a ball where both cut-offs are `1`, the map `U = O'⁻¹ P O` satisfies

`U;x = Ad(O'⁻¹ P) B - Ad(O'⁻¹) B'`,

so its derivative is in `Lᵈ` there, and `U` has the homotopy class of a constant on spheres
(`ClosedSubgroup.MemWkpLoc.exists_forall_sphereClass_eq_mk_const_of_memLp`). So has `P`, since it is
defined on all of `E`. The claim follows from `O' = P O U⁻¹`.

If `A' = A`, more is true: then `U = O'⁻¹ O` is homogeneous of degree zero, and it is constant since
its derivative is in `Lᵈ`. So the gauge at infinity of a fixed potential is unique up to
multiplication on the right by a constant.

The gauge transformation `P` is only assumed to be of class `G^{1,d}_loc`. This contains the
critical class `G^{2,d/2}_loc` (`ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank`).

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `IsGoodRepresentative.exists_ae_rightMaurerCartan_eq`: the formula for `U;x`.
* `IsGaugeAtInfinity.exists_homotopic_sphereRestriction`,
  `IsGaugeAtInfinity.homotopic_sphereRestriction`: uniqueness up to homotopy and constants, and
  uniqueness up to homotopy for connected `G`.
* `IsGaugeAtInfinity.exists_eq_mul_const`: the gauges at infinity of a fixed potential.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Proposition 1.6 and
  Remark 1.7.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Matrix.Norms.Frobenius

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {P O O' : E → Matrix n n ℂ}
  {A A' B B' : E → E →L[ℝ] S.NormedLieAlgebra}

/-! ### The Maurer–Cartan form of `O'⁻¹ P O` -/

/-- The matrix computation behind the formula for the Maurer–Cartan form `u` of `O'⁻¹ P O`. Here
`s`, `s'` and `t` are the forms of `O`, `O'` and `P`. -/
private theorem eq_of_maurerCartan_eq {n : Type*} [Fintype n] [DecidableEq n]
    {o' p a a' b b' s s' t u w z : Matrix n n ℂ} (ho' : IsUnit o'.det)
    (hu : u = w + o'⁻¹ * p * s * (o'⁻¹ * p)⁻¹) (hw : w = z + o'⁻¹ * t * (o'⁻¹)⁻¹)
    (hz : z = -(o'⁻¹ * s' * o')) (ha : a = b - s) (ha' : a' = b' - s')
    (hp : a' = p * a * p⁻¹ - t) :
    u = o'⁻¹ * p * b * (o'⁻¹ * p)⁻¹ - o'⁻¹ * b' * o' := by
  obtain rfl : s = b - a := by rw [ha]; abel
  obtain rfl : s' = b' - a' := by rw [ha']; abel
  obtain rfl : t = p * a * p⁻¹ - a' := by rw [hp]; abel
  rw [hu, hw, hz, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ho']
  noncomm_ring

namespace IsGoodRepresentative

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **A good representative at infinity.** Outside a ball about the origin `A = B - O;x`. -/
theorem exists_ae_coe_eq (h : S.IsGoodRepresentative O B A μ) :
    ∃ r > 0, ∀ᵐ x ∂μ, r < ‖x‖ → ∀ v,
      (A x v : Matrix n n ℂ) = (B x v : Matrix n n ℂ) - fderiv ℝ O x v * (O x)⁻¹ := by
  obtain ⟨η, hη, hA⟩ := h.exists_ae_eq
  obtain ⟨r, hr, hηr⟩ := hη.exists_forall_eq_one
  refine ⟨r, hr, hA.mono fun x hx hxr v ↦ ?_⟩
  have hO := h.isSmoothHomogeneous.eventually_mem (norm_pos_iff.1 (hr.trans hxr))
  simp [hx, hηr x hxr.le, S.coe_rightLieMaurerCartan_apply hO]

/-- **The Maurer–Cartan form of `U = O'⁻¹ P O`.** Let `(O, B)` and `(O', B')` be good
representatives of `A` and of its gauge transform `A' = P·A`. Then outside a ball about the origin
`U;x = Ad(O'⁻¹ P) B - Ad(O'⁻¹) B'`. -/
theorem exists_ae_rightMaurerCartan_eq {p : ℝ≥0∞}
    (h : S.IsGoodRepresentative O B A μ) (h' : S.IsGoodRepresentative O' B' A' μ)
    (hP : S.group.MemWkpLoc 1 p ⊤ P μ) (hp : 1 < p) (hPA : S.IsGaugeTransformOn ⊤ P A A' μ) :
    ∃ r > 0, ∀ {D}, HasWeakFDerivOn μ (normExterior E r) (O'⁻¹ * P * O) D →
      ∀ᵐ x ∂μ.restrict (normExterior E r), ∀ v, D x v * ((O' x)⁻¹ * P x * O x)⁻¹ =
        ((O' x)⁻¹ * P x) * (B x v : Matrix n n ℂ) * ((O' x)⁻¹ * P x)⁻¹ -
          (O' x)⁻¹ * (B' x v : Matrix n n ℂ) * O' x := by
  obtain ⟨r₁, hr₁, hA⟩ := h.exists_ae_coe_eq
  obtain ⟨r₂, -, hA'⟩ := h'.exists_ae_coe_eq
  refine ⟨max r₁ r₂, lt_max_of_lt_left hr₁, fun {D} hD ↦ ?_⟩
  set Ω := normExterior E (max r₁ r₂)
  have hΩ : Ω ≤ puncturedSpace E := normExterior_le_puncturedSpace (hr₁.le.trans (le_max_left _ _))
  have hΩ0 {x : E} (hx : x ∈ Ω) : x ≠ 0 := mem_puncturedSpace.1 (hΩ hx)
  have hfderiv {V : E → Matrix n n ℂ} (hV : S.group.IsSmoothHomogeneous V) :=
    ((hV.contDiffOn.of_le (by exact_mod_cast le_top) : ContDiffOn ℝ 1 V {0}ᶜ).mono
      fun _ ↦ hΩ0).hasWeakFDerivOn_fderiv (μ := μ)
  have hO := h.isSmoothHomogeneous.memWkpLoc (μ := μ) (k := 1) (p := p) hΩ
  have hO' := h'.isSmoothHomogeneous.memWkpLoc (μ := μ) (k := 1) (p := p) hΩ
  have hPΩ : S.group.MemWkpLoc 1 p Ω P μ := hP.mono le_top
  obtain ⟨DP, hDP, hPA⟩ := isGaugeTransformOn_iff.1 (hPA.mono (le_top : Ω ≤ ⊤))
  have hDO := hfderiv h.isSmoothHomogeneous
  have hDO' := hO'.hasWeakFDerivOn_inv hp (hfderiv h'.isSmoothHomogeneous)
  have hDW := hO'.inv.hasWeakFDerivOn_mul hPΩ hp hDO' hDP
  have hW := hO'.inv.mul hPΩ hp
  filter_upwards [hPA, ae_restrict_of_ae hA, ae_restrict_of_ae hA',
    hW.ae_rightMaurerCartan_mul hO hp hDW hDO hD,
    hO'.inv.ae_rightMaurerCartan_mul hPΩ hp hDO' hDP hDW,
    hO'.ae_rightMaurerCartan_inv hp (hfderiv h'.isSmoothHomogeneous) hDO', hO'.ae_mem,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hPx hAx hA'x hU hW hO'inv hO'G hx v
  have hxr := (mem_normExterior E x).1 hx
  have hdet := ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix hO'G
  have hAv := hAx ((le_max_left _ _).trans_lt hxr) v
  have hA'v := hA'x ((le_max_right _ _).trans_lt hxr) v
  have hPv := hPx v
  simp only [Pi.mul_apply, Pi.inv_apply] at hU hW hO'inv
  exact eq_of_maurerCartan_eq hdet (hU v) (hW v) (hO'inv v) hAv hA'v hPv

/-- In the situation of
`TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative.exists_ae_rightMaurerCartan_eq`
the derivative of `O'⁻¹ P O` is in `Lᵈ` outside a ball, since `B` and `B'` are. -/
theorem exists_memLp_weakFDeriv_inv_mul_mul {p : ℝ≥0∞}
    (h : S.IsGoodRepresentative O B A μ) (h' : S.IsGoodRepresentative O' B' A' μ)
    (hP : S.group.MemWkpLoc 1 p ⊤ P μ) (hp : 1 < p) (hPA : S.IsGaugeTransformOn ⊤ P A A' μ) :
    ∃ r > 0, ∀ {D}, HasWeakFDerivOn μ (normExterior E r) (O'⁻¹ * P * O) D →
      MemLp D (finrank ℝ E) (μ.restrict (normExterior E r)) := by
  obtain ⟨r, hr, hU⟩ := h.exists_ae_rightMaurerCartan_eq h' hP hp hPA
  refine ⟨r, hr, fun {D} hD ↦ ?_⟩
  have hB := (h.memD1p.mono (le_top : normExterior E r ≤ ⊤)).memLp
  have hB' := (h'.memD1p.mono (le_top : normExterior E r ≤ ⊤)).memLp
  have hΩ : normExterior E r ≤ puncturedSpace E := normExterior_le_puncturedSpace hr.le
  have hO := h.isSmoothHomogeneous.memWkpLoc (μ := μ) (k := 1) (p := p) hΩ
  have hO' := h'.isSmoothHomogeneous.memWkpLoc (μ := μ) (k := 1) (p := p) hΩ
  have hPΩ : S.group.MemWkpLoc 1 p (normExterior E r) P μ := hP.mono le_top
  have hW := hO'.inv.mul hPΩ hp
  -- The elements of `G` are bounded by `C`, and the inclusion of `𝔤` in the matrices by `K`.
  obtain ⟨C, hC⟩ := S.group.isCompact_image_coe_matrix.isBounded.exists_norm_le
  set K := ‖S.toMatrixCLM‖
  have hK (X : S.NormedLieAlgebra) : ‖(X : Matrix n n ℂ)‖ ≤ K * ‖X‖ := by
    simpa using S.toMatrixCLM.le_opNorm X
  refine (hB.norm.add hB'.norm).of_le_mul (c := C * C * C * K)
    hD.locallyIntegrableOn_deriv.aestronglyMeasurable ?_
  filter_upwards [hU hD, hW.ae_mem, hW.inv.ae_mem, hO'.ae_mem, hO'.inv.ae_mem,
    (hW.mul hO hp).ae_mem] with x hx hWG hWG' hOG hOG' hUG
  simp only [Pi.mul_apply, Pi.inv_apply] at hWG hWG' hOG' hUG
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hOG)
  have hmul {X Y : Matrix n n ℂ} (hX : ‖X‖ ≤ C) (hY : ‖Y‖ ≤ C) (Z : S.NormedLieAlgebra) :
      ‖X * (Z : Matrix n n ℂ) * Y‖ ≤ C * (K * ‖Z‖) * C :=
    (norm_mul_le _ _).trans <| mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hX (hK Z) (norm_nonneg _) hC0)) hY (norm_nonneg _) (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : D x v = (D x v * ((O' x)⁻¹ * P x * O x)⁻¹) * ((O' x)⁻¹ * P x * O x) :=
    (Matrix.nonsing_inv_mul_cancel_right _ _
      (ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix hUG)).symm
  rw [hv, hx v, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (C * (K * ‖B x v‖) * C + C * (K * ‖B' x v‖) * C) * C :=
        (norm_mul_le _ _).trans <| mul_le_mul ((norm_sub_le _ _).trans
          (add_le_add (hmul (hC _ hWG) (hC _ hWG') _) (hmul (hC _ hOG') (hC _ hOG) _)))
          (hC _ hUG) (norm_nonneg _) (by positivity)
    _ ≤ (C * (K * (‖B x‖ * ‖v‖)) * C + C * (K * (‖B' x‖ * ‖v‖)) * C) * C := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

end IsGoodRepresentative

/-! ### Uniqueness -/

namespace IsGaugeAtInfinity

/-- **Gauges at infinity are unique up to homotopy and constants**, in terms of homotopy classes.
In dimension `d ≠ 1`, let `O` be a gauge at infinity for `A` and `O'` one for `A' = P·A`, where
`P ∈ G^{1,d}_loc(E)`. Then `[O'] = [g] [O] [h]` for some constants `g, h ∈ G`. For `d = 1` and
`G = {1, -1}` the sign function and `1` are both gauges at infinity for the potential `0`. -/
theorem exists_sphereClass_eq (hO : S.IsGaugeAtInfinity O A μ) (hO' : S.IsGaugeAtInfinity O' A' μ)
    (hd : finrank ℝ E ≠ 1) (hP : S.group.MemWkpLoc 1 (finrank ℝ E) ⊤ P μ)
    (hPA : S.IsGaugeTransformOn ⊤ P A A' μ) :
    ∃ g h : S.group, S.group.sphereClass 0 1 O' μ =
      HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ g) * S.group.sphereClass 0 1 O μ *
        HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ h) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have := sphere_isEmpty_of_subsingleton (x := (0 : E)) (ε := 1)
    exact ⟨1, 1, Subsingleton.elim _ _⟩
  have hd1 : (1 : ℝ≥0∞) < finrank ℝ E := by
    exact_mod_cast lt_of_le_of_ne (finrank_pos (R := ℝ) (M := E)) hd.symm
  obtain ⟨B, hB⟩ := isGaugeAtInfinity_iff.1 hO
  obtain ⟨B', hB'⟩ := isGaugeAtInfinity_iff.1 hO'
  have hOs := hB.isSmoothHomogeneous
  have hOs' := hB'.isSmoothHomogeneous
  obtain ⟨r, hr, hU⟩ := hB.exists_memLp_weakFDeriv_inv_mul_mul hB' hP hd1 hPA
  have hr1 : r < r + 1 := lt_add_one r
  have hΩ : normExterior E r ≤ puncturedSpace E := normExterior_le_puncturedSpace hr.le
  have hset : (fun x : E ↦ ‖x‖) ⁻¹' Ioi r = normExterior E r := by
    ext x
    simp
  have hsub : (fun x : E ↦ ‖x‖) ⁻¹' Ioo r (r + 1) ⊆ normExterior E r :=
    (preimage_mono Ioo_subset_Ioi_self).trans hset.subset
  have hUG : S.group.MemWkpLoc 1 (finrank ℝ E) (normExterior E r) (O'⁻¹ * P * O) μ :=
    ((hOs'.memWkpLoc hΩ).inv.mul (hP.mono le_top) hd1).mul (hOs.memWkpLoc hΩ) hd1
  obtain ⟨D, hD, -⟩ := (hUG.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  -- On the annulus `r < ‖x‖ < r + 1` both `U = O'⁻¹ P O` and `P` have classes of constants.
  obtain ⟨h, hh⟩ := hUG.exists_forall_sphereClass_eq_mk_const_of_memLp hd hr.le
    hset.subset hD (by rw [hset]; exact hU hD)
  obtain ⟨g, hg⟩ := hP.exists_sphereClass_eq_mk_const (a := r) (b := r + 1) hr.le
    (subset_univ _)
  have hUc := hUG.hasSphereClass_sphereClass hr.le hsub
  have hPc := hP.hasSphereClass_sphereClass (a := r) (b := r + 1) hr.le (subset_univ _)
  rw [hh _ hr1] at hUc
  rw [hg] at hPc
  have hinv : HomotopyClassGroup.mk (sphere (0 : E) 1) S.group (ContinuousMap.const _ h⁻¹) =
      (HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ h))⁻¹ :=
    map_inv _ (ContinuousMap.const _ h)
  refine ⟨g, h⁻¹, ?_⟩
  rw [hinv, hOs.sphereClass_eq le_rfl zero_lt_one, hOs'.sphereClass_eq le_rfl zero_lt_one]
  refine (hOs'.hasSphereClass (μ := μ) hr.le hr1).unique
    (((hPc.mul (hOs.hasSphereClass hr.le hr1)).mul hUc.inv).congr_ae hr.le ?_) hr1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hOs'.memWkpLoc (k := 1)
      (p := finrank ℝ E) (μ := μ) hΩ).ae_mem,
    ae_restrict_of_ae_restrict_of_subset hsub (hP.mono (le_top : normExterior E r ≤ ⊤)).ae_mem,
    ae_restrict_of_ae_restrict_of_subset hsub (hOs.memWkpLoc (k := 1)
      (p := finrank ℝ E) (μ := μ) hΩ).ae_mem] with x hx' hxP hx
  -- `P O (O'⁻¹ P O)⁻¹ = O'`.
  have h1 := ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix hx
  have h2 := ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix hxP
  have h3 := ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix hx'
  simp only [Pi.mul_apply, Pi.inv_apply, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ h3]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h1,
    Matrix.mul_nonsing_inv_cancel_left _ _ h2]

/-- **Gauges at infinity are unique up to homotopy and constants.** In dimension `d ≠ 1`, let `O` be
a gauge at infinity for `A` and `O'` one for `A' = P·A`, where `P ∈ G^{1,d}_loc(E)`. Then there are
constants `g, h ∈ G` such that `O'` is homotopic to `g O h` on the unit sphere. -/
theorem exists_homotopic_sphereRestriction (hO : S.IsGaugeAtInfinity O A μ)
    (hO' : S.IsGaugeAtInfinity O' A' μ) (hd : finrank ℝ E ≠ 1)
    (hP : S.group.MemWkpLoc 1 (finrank ℝ E) ⊤ P μ) (hPA : S.IsGaugeTransformOn ⊤ P A A' μ) :
    ∃ g h : S.group, hO'.isSmoothHomogeneous.sphereRestriction.Homotopic
      (ContinuousMap.const _ g * hO.isSmoothHomogeneous.sphereRestriction *
        ContinuousMap.const _ h) := by
  obtain ⟨g, h, hgh⟩ := hO.exists_sphereClass_eq hO' hd hP hPA
  refine ⟨g, h, HomotopyClassGroup.mk_eq_mk_iff.1 ?_⟩
  rwa [hO.isSmoothHomogeneous.sphereClass_eq le_rfl zero_lt_one,
    hO'.isSmoothHomogeneous.sphereClass_eq le_rfl zero_lt_one, ← map_mul, ← map_mul] at hgh

/-- For a connected group `G` the class of a gauge at infinity does not change under gauge
transformations of the potential. -/
theorem sphereClass_eq_of_connectedSpace [ConnectedSpace S.group]
    (hO : S.IsGaugeAtInfinity O A μ) (hO' : S.IsGaugeAtInfinity O' A' μ)
    (hP : S.group.MemWkpLoc 1 (finrank ℝ E) ⊤ P μ) (hPA : S.IsGaugeTransformOn ⊤ P A A' μ) :
    S.group.sphereClass 0 1 O' μ = S.group.sphereClass 0 1 O μ := by
  have : LocallyPathConnectedSpace S.group := S.group.instLocallyPathConnectedSpace
  have : PathConnectedSpace S.group := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  by_cases hd : finrank ℝ E = 1
  · -- The unit sphere consists of two points.
    have := discreteTopology_sphere_of_finrank_eq_one hd (0 : E) 1
    have := HomotopyClassGroup.subsingleton_of_discreteTopology (sphere (0 : E) 1) S.group
    exact Subsingleton.elim _ _
  obtain ⟨g, h, hgh⟩ := hO.exists_sphereClass_eq hO' hd hP hPA
  rw [hgh, HomotopyClassGroup.mk_const_eq_one, HomotopyClassGroup.mk_const_eq_one, one_mul, mul_one]

/-- **Gauges at infinity are unique up to homotopy if `G` is connected.** Let `O` be a gauge at
infinity for `A` and `O'` one for `A' = P·A`, where `P ∈ G^{1,d}_loc(E)` and `d` is the dimension.
Then `O'` and `O` are homotopic on the unit sphere. -/
theorem homotopic_sphereRestriction [ConnectedSpace S.group] (hO : S.IsGaugeAtInfinity O A μ)
    (hO' : S.IsGaugeAtInfinity O' A' μ) (hP : S.group.MemWkpLoc 1 (finrank ℝ E) ⊤ P μ)
    (hPA : S.IsGaugeTransformOn ⊤ P A A' μ) :
    hO'.isSmoothHomogeneous.sphereRestriction.Homotopic
      hO.isSmoothHomogeneous.sphereRestriction := by
  have h := hO.sphereClass_eq_of_connectedSpace hO' hP hPA
  rw [hO.isSmoothHomogeneous.sphereClass_eq le_rfl zero_lt_one,
    hO'.isSmoothHomogeneous.sphereClass_eq le_rfl zero_lt_one] at h
  exact HomotopyClassGroup.mk_eq_mk_iff.1 h

/-- **The gauges at infinity of a fixed potential** differ by a constant factor on the right, in
dimension `d ≠ 1`. Conversely `O h` is a gauge at infinity for `A` if `O` is
(`TauCeti.CompactMatrixStructureGroup.IsGoodRepresentative.mul_const`). -/
theorem exists_eq_mul_const (hO : S.IsGaugeAtInfinity O A μ) (hO' : S.IsGaugeAtInfinity O' A μ)
    (hd : finrank ℝ E ≠ 1) :
    ∃ h : S.group, ∀ x, x ≠ 0 → O' x = O x * ((h : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨1, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  have hd1 : (1 : ℝ≥0∞) < finrank ℝ E := by
    exact_mod_cast lt_of_le_of_ne (finrank_pos (R := ℝ) (M := E)) hd.symm
  obtain ⟨B, hB⟩ := isGaugeAtInfinity_iff.1 hO
  obtain ⟨B', hB'⟩ := isGaugeAtInfinity_iff.1 hO'
  have hOs := hB.isSmoothHomogeneous
  have hOs' := hB'.isSmoothHomogeneous
  have h1 : S.group.MemWkpLoc 1 (finrank ℝ E) ⊤ (1 : E → Matrix n n ℂ) μ :=
    ClosedSubgroup.memWkpLoc_const 1
  obtain ⟨r, hr, hU⟩ := hB.exists_memLp_weakFDeriv_inv_mul_mul hB' h1 hd1 isGaugeTransformOn_one
  rw [mul_one] at hU
  have hV := hOs'.inv.mul hOs
  have hV1 : ContDiffOn ℝ 1 (O'⁻¹ * O) {0}ᶜ := hV.contDiffOn.of_le (by exact_mod_cast le_top)
  have hVD := hU ((hV1.mono fun _ hx ↦ mem_puncturedSpace.1
    (normExterior_le_puncturedSpace hr.le hx)).hasWeakFDerivOn_fderiv (μ := μ))
  rw [coe_normExterior] at hVD
  obtain ⟨y, hy⟩ := exists_forall_eq_of_homogeneous_of_memLp_fderiv hd hV1
    (fun c hc x hx ↦ hV.smul_eq c hc x hx) hVD
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  obtain ⟨g, hg, hgy⟩ := hV.mem x₀ hx₀
  refine ⟨⟨g, hg⟩⁻¹, fun x hx ↦ ?_⟩
  have h1 := ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix (hOs.mem x hx)
  have h3 := ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix (hOs'.mem x hx)
  have hyx : (g : Matrix n n ℂ) = (O' x)⁻¹ * O x := hgy.trans ((hy x₀ hx₀).trans (hy x hx).symm)
  have hinv : (((⟨g, hg⟩⁻¹ : S.group) : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      ((g : Matrix n n ℂ))⁻¹ := by simp
  rw [hinv, hyx, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ h3,
    Matrix.mul_nonsing_inv_cancel_left _ _ h1]

end IsGaugeAtInfinity

end TauCeti.CompactMatrixStructureGroup
