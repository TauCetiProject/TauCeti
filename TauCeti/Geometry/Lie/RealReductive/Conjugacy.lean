/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Conjugation
import TauCeti.Algebra.Lie.CartanInvolution.Spectral
import TauCeti.Algebra.Lie.CartanInvolution.Conjugacy
import TauCeti.Geometry.Lie.Adjoint.CartanInvolution
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.LieMap
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.RealReductive.Polar
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Restriction

/-!
# Conjugacy of Cartan involutions across components

Two Cartan involutions are conjugate under the identity component exactly when the
negative eigenspaces of their differentials meet the Lie algebra centre in the same
subspace. The conjugator in `exists_conj_lieExp_mul_lieExp_of_cartanP_inf_center_eq`
also identifies the two fixed subgroups and the two negative eigenspaces.

On the derived algebra we use `LieEquiv.IsCartanInvolution.exists_conj_normedExp_ad_eq`
(Knapp, *Lie Groups Beyond an Introduction*, second edition, Corollary 6.19).
On the centre, the fixed space is intrinsic because the corresponding one-parameter
subgroups lie in a compact subgroup.

Two Cartan involutions with the same differential may differ away from the identity
component. On the fixed subgroup of the first, the discrepancy has a logarithm in the
split centre. This logarithm is a cocycle trivial on the identity component, hence a
coboundary by `groupCohomology.IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex`.

In particular, if the Lie algebra is semisimple, a single polar exponential
conjugates the involutions on the whole group.
-/

public section

open scoped ContDiff Manifold
open LieAlgebra

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie.CartanInvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {C D : CartanInvolution I G}

/-- On the negative eigenspace of a Cartan involution, the kernel of the adjoint
action after exponentiation is exactly the split central part. -/
theorem Ad_lieExp_eq_one_iff_of_mem_cartanP {X : LeftInvariantDerivation I G}
    (hX : X ∈ C.differential.cartanP) :
    Ad (I := I) (lieExp X) = 1 ↔ X ∈ center ℝ (LeftInvariantDerivation I G) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h
    have hker : ⊤ ≤ LinearMap.ker (ad ℝ (LeftInvariantDerivation I G) X) := by
      have hs := C.isReductiveCartanInvolution_differential.iSup_eigenspace_ad_eq_top
        (x := X) (by rw [LieEquiv.mem_cartanP.mp hX, neg_add_cancel]; exact zero_mem _)
      rw [← hs]
      refine iSup_le fun μ Y hY ↦ ?_
      rw [Module.End.mem_eigenspace_iff] at hY
      rw [LinearMap.mem_ker, hY]
      by_cases h0 : Y = 0
      · simp [h0]
      rw [LeftInvariantDerivation.Ad_lieExp_eq_normedExp] at h
      have he : Real.exp μ • Y = Y := by
        rw [Real.exp_eq_exp_ℝ, ← LieDerivation.normedExp_apply_of_apply_eq_smul
          (LieDerivation.ad ℝ _ X) (x := Y) (μ := μ) (by simpa using hY), h]
        rfl
      have hμ := (Real.exp_eq_one_iff μ).mp
        (smul_left_injective ℝ h0 (he.trans (one_smul ℝ Y).symm))
      rw [hμ, zero_smul]
    intro Y
    rw [← lie_skew, ← ad_apply ℝ, LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := Y))),
      neg_zero]
  · intro h
    refine LieEquiv.ext fun Y ↦ Ad_lieExp_apply_eq_self_of_lie_eq_zero ?_
    rw [← lie_skew, h, neg_zero]

private theorem exists_log_on_fixedSubgroup (hd : C.differential = D.differential)
    (k : C.fixedSubgroup) :
    ∃ Z ∈ C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule,
      lieExp Z = D.θ k * (k : G)⁻¹ := by
  have hAd : Ad (I := I) (D.θ k) = Ad (I := I) (k : G) := by
    refine LieEquiv.ext fun Y ↦ ?_
    obtain ⟨X, rfl⟩ := EquivLike.surjective D.differential Y
    calc
      _ = D.differential (Ad (I := I) (k : G) X) :=
        (D.θ.lieEquiv_Ad (k : G) X).symm
      _ = _ := by
        rw [← hd]
        exact (C.θ.lieEquiv_Ad (I := I) (k : G) X).trans (by rw [C.mem_fixedSubgroup.mp k.property])
  obtain ⟨p, hp⟩ := D.cartanHomeomorph.surjective (k : G)⁻¹
  let X : LeftInvariantDerivation I G := p.2
  have hX : X + X ∈ C.differential.cartanP := by
    rw [hd]
    exact add_mem p.2.property p.2.property
  have he : lieExp (X + X) = D.θ k * (k : G)⁻¹ := by
    rw [lieExp_add_of_lie_eq_zero (lie_self X), ← inv_inv (D.θ k), ← map_inv, ← hp,
      D.θ_cartanHomeomorph, cartanHomeomorph_apply]
    dsimp only [X]
    group
  refine ⟨_, ⟨hX, (Ad_lieExp_eq_one_iff_of_mem_cartanP hX).mp ?_⟩, he⟩
  rw [he, map_mul, map_inv, hAd, mul_inv_cancel]

omit [T2Space G] in
private theorem θ_eq_on_connectedComponent_fixedSubgroup (hd : C.differential = D.differential)
    [IsTopologicalGroup G] (k : Subgroup.connectedComponentOfOne C.fixedSubgroup) :
    D.θ (k : G) = C.θ (k : G) := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have hk : (k : G) ∈ Subgroup.connectedComponentOfOne G :=
    Subgroup.map_connectedComponentOfOne_le (f := C.fixedSubgroup.subtype) continuous_subtypeVal
      ⟨k, k.property, rfl⟩
  rw [← closure_range_lieExp_eq_connectedComponentOfOne (I := I)] at hk
  refine MonoidHom.eqOn_closure (f := (D.θ : G →* G)) (g := (C.θ : G →* G)) ?_ hk
  rintro _ ⟨X, rfl⟩
  simp only [MonoidHom.coe_ofClass, θ_lieExp, hd]

private theorem exists_coboundary_on_fixedSubgroup (hd : C.differential = D.differential) :
    ∃ Z ∈ C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule,
      ∀ k : C.fixedSubgroup, lieExp (Ad (I := I) (k : G) Z - Z) = D.θ k * (k : G)⁻¹ := by
  let V := C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule
  let act (k : C.fixedSubgroup) (X : V) : V :=
    ⟨Ad (I := I) (k : G) X, ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv
      (C.mem_fixedSubgroup.mp k.property) X.property.1, Ad_apply_mem_center _ X.property.2⟩
  have h1 (X : V) : act 1 X = X := by ext1; simp [act]
  have hm (k l : C.fixedSubgroup) (X : V) : act (k * l) X = act k (act l X) := by
    ext1
    simp [act, mul_apply_eq_comp]
  let : DistribMulAction C.fixedSubgroup V := {
    smul := act
    one_smul := h1
    mul_smul := hm
    smul_zero k := Subtype.ext (map_zero _)
    smul_add k X Y := Subtype.ext (map_add _ _ _) }
  choose F hV hF using exists_log_on_fixedSubgroup hd
  let f : C.fixedSubgroup → V := fun k ↦ ⟨F k, hV k⟩
  have hc : groupCohomology.IsCocycle₁ f := by
    intro k l
    refine Subtype.ext (C.injOn_lieExp_cartanP (f (k * l)).property.1
      (k • f l + f k).property.1 ?_)
    have hcomm : ⁅Ad (I := I) (k : G) (F l), F k⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp (hV k).2 _
    have ha : (k • f l).val = Ad (I := I) (k : G) (F l) := rfl
    rw [hF, Submodule.coe_add, ha, lieExp_add_of_lie_eq_zero hcomm,
      (commute_lieExp_of_lie_eq_zero hcomm).eq,
      ← conj_lieExp, hF, hF, Subgroup.coe_mul, map_mul]
    group
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := isCompact_iff_compactSpace.mp C.isCompact_fixedSubgroup
  have := Subgroup.locallyPathConnectedSpace_of_isClosed I C.isClosed_fixedSubgroup
  let K₀ := Subgroup.connectedComponentOfOne C.fixedSubgroup
  have : K₀.FiniteIndex := Subgroup.finiteIndex_iff.mpr Subgroup.index_ne_zero_of_finite
  have h0 : groupCohomology.IsCoboundary₁ (fun k : K₀ ↦ f k) := by
    refine ⟨0, fun k ↦ ?_⟩
    rw [smul_zero, sub_zero]
    have he := θ_eq_on_connectedComponent_fixedSubgroup hd k
    refine Subtype.ext (C.injOn_lieExp_cartanP (zero_mem _) (hV k).1 ?_)
    dsimp only [f]
    rw [lieExp_zero, hF, he, C.mem_fixedSubgroup.mp k.val.property,
      mul_inv_cancel]
  obtain ⟨Z, hZ⟩ := hc.isCoboundary₁_of_restrict_of_finiteIndex ℝ K₀ h0
  exact ⟨Z, Z.property, fun k ↦ (congrArg (fun X : V ↦ lieExp X.val) (hZ k)).trans (hF k)⟩

/-- **Conjugacy when the differentials agree.** The conjugating element can be chosen
in the exponential of the split centre, even if the group is disconnected. -/
theorem exists_conj_lieExp_of_differential_eq (hd : C.differential = D.differential) :
    ∃ Z ∈ C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule,
      (C.conj (lieExp Z)).θ = D.θ := by
  obtain ⟨Z, hZ, h⟩ := exists_coboundary_on_fixedSubgroup hd
  have hcomm (X : LeftInvariantDerivation I G) : ⁅X, Z⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp hZ.2 X
  have hk (k : C.fixedSubgroup) : D.θ k = (lieExp Z)⁻¹ * k * lieExp Z := by
    have he := h k
    rw [sub_eq_add_neg, add_comm, lieExp_add_of_lie_eq_zero (by
      rw [← lie_skew, lie_neg, hcomm, neg_zero, neg_zero]), lieExp_neg, ← conj_lieExp] at he
    exact mul_right_cancel (he.symm.trans (by group))
  -- Conjugating the involution by exp W twists it on the left by exp (2W).
  let W := (-(2 : ℝ)⁻¹) • Z
  have hW : W ∈ C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule :=
    Submodule.smul_mem _ _ hZ
  have hWW : lieExp W * lieExp W = (lieExp Z)⁻¹ := by
    rw [← lieExp_add_of_lie_eq_zero (lie_self W), ← lieExp_neg]
    congr 1
    dsimp only [W]
    module
  refine ⟨W, hW, ContinuousMulEquiv.ext fun x ↦ ?_⟩
  calc
    _ = (lieExp Z)⁻¹ * C.θ x * lieExp Z := by
      rw [conj_θ_apply, map_mul, map_mul, map_inv, C.θ_lieExp_of_mem_cartanP hW.1]
      rw [← inv_inv (lieExp Z), ← hWW]
      simp [mul_assoc]
    _ = D.θ x := by
      obtain ⟨p, rfl⟩ := C.cartanHomeomorph.surjective x
      rw [cartanHomeomorph_apply, map_mul, map_mul, C.mem_fixedSubgroup.mp p.1.property,
        hk, θ_lieExp, θ_lieExp, ← hd]
      simp only [mul_assoc,
        (commute_lieExp_of_lie_eq_zero (hcomm _)).eq]

omit [T2Space G] in
/-- A central vector fixed by one Cartan differential is fixed by every Cartan
differential. Its one-parameter subgroup is contained in a compact group. -/
theorem differential_eq_self_of_mem_center_of_fixed (D : CartanInvolution I G)
    {X : LeftInvariantDerivation I G} (hz : X ∈ center ℝ (LeftInvariantDerivation I G))
    (hx : C.differential X = X) : D.differential X = X := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := I.t2Space_of_lieGroup (G := G) ∞
  let Y : D.differential.cartanP :=
    ⟨X - D.differential X, LieEquiv.sub_apply_mem_cartanP D.involutive_differential X⟩
  -- The polar coordinate of k θ(k)⁻¹ for k = exp(tX) is tY.
  let f (k : G) := (D.cartanHomeomorph.symm (k * (D.θ k)⁻¹)).2
  have hf (t : ℝ) : f (lieExp (t • X)) = t • Y := by
    have he : lieExp (t • X) * (D.θ (lieExp (t • X)))⁻¹ =
        D.cartanHomeomorph (1, t • Y) := by
      simp only [cartanHomeomorph_apply, θ_lieExp, map_smul, Subgroup.coe_one, one_mul,
        Submodule.coe_smul_of_tower, Y, smul_sub, ← lieExp_neg]
      rw [sub_eq_add_neg]
      exact (lieExp_add_of_lie_eq_zero (I := I) (G := G) (by
        rw [lie_neg, smul_lie, lie_smul, (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp
          (D.differential.apply_mem_center_iff.mpr hz), smul_zero, smul_zero, neg_zero])).symm
    simp only [f, he, Homeomorph.symm_apply_apply]
  have hcont : Continuous f := by unfold f; fun_prop
  obtain ⟨B, hB⟩ := C.isCompact_fixedSubgroup.exists_bound_of_continuousOn hcont.continuousOn
  have hbound (t : ℝ) : t * ‖Y‖ ≤ B := by
    have hk : lieExp (t • X) ∈ C.fixedSubgroup := by
      rw [mem_fixedSubgroup, θ_lieExp, map_smul, hx]
    have hb := hB _ hk
    rw [hf, norm_smul, Real.norm_eq_abs] at hb
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _)).trans hb
  have hY : Y = 0 := by
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    exact (not_lt_of_ge (hbound (B / ‖Y‖ + 1)))
      ((div_lt_iff₀ hp).mp (lt_add_one _))
  exact (sub_eq_zero.mp (congrArg Subtype.val hY)).symm

omit [T2Space G] in
/-- Equality of the split central parts determines the entire action of the
Cartan differential on the centre. -/
theorem centerCongr_differential_eq_of_cartanP_inf_center_eq
    (hz : C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule =
      D.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule) :
    C.differential.centerCongr = D.differential.centerCongr := by
  refine LieEquiv.ext fun X ↦ Subtype.ext ?_
  rw [LieEquiv.coe_centerCongr, LieEquiv.coe_centerCongr]
  have hp : X.val - C.differential X ∈ D.differential.cartanP ⊓
      (center ℝ (LeftInvariantDerivation I G)).toSubmodule := by
    rw [← hz]
    exact ⟨LieEquiv.sub_apply_mem_cartanP C.involutive_differential _,
      sub_mem X.property (C.differential.apply_mem_center_iff.mpr X.property)⟩
  have hm := LieEquiv.mem_cartanP.mp hp.1
  have hplus := differential_eq_self_of_mem_center_of_fixed (C := C) D
    (add_mem X.property (C.differential.apply_mem_center_iff.mpr X.property))
    (by rw [map_add, differential_differential, add_comm])
  rw [map_sub] at hm
  rw [map_add] at hplus
  apply smul_right_injective _ (two_ne_zero (α := ℝ))
  calc
    (2 : ℝ) • C.differential X = (X.val + C.differential X) + -(X.val - C.differential X) := by
      module
    _ = (2 : ℝ) • D.differential X := by rw [← hplus, ← hm]; module

-- Compare the two exponentials on the real eigenspaces of the derived Cartan pair.
private theorem derivedSeriesCongr_Ad_lieExp
    {X : derivedSeries ℝ (LeftInvariantDerivation I G) 1}
    (hX : X ∈ (C.differential.derivedSeriesCongr 1).cartanP) :
    have := C.isReductiveCartanInvolution_differential.finite_derivedSeries
    (Ad (I := I) (lieExp X.val)).derivedSeriesCongr 1 = (LieDerivation.ad ℝ _ X).normedExp := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hs := C.isReductiveCartanInvolution_differential.isCartanInvolution_derivedSeries
  refine Submodule.hom_ext_of_iSup_eq_top (hs.iSup_eigenspace_ad_eq_top hX) fun μ Y hY ↦ ?_
  rw [Module.End.mem_eigenspace_iff] at hY
  have he : ⁅X, Y⁆ = μ • Y := by simpa using hY
  have he' : ⁅X.val, Y.val⁆ = μ • Y.val := congrArg Subtype.val he
  apply Subtype.ext
  rw [LieEquiv.coe_derivedSeriesCongr, LeftInvariantDerivation.Ad_lieExp_eq_normedExp,
    LieDerivation.normedExp_apply_of_apply_eq_smul _ (μ := μ) (by simpa using he'),
    LieDerivation.normedExp_apply_of_apply_eq_smul _ (μ := μ) (by simpa using he)]
  rfl

private theorem exists_conj_differential_eq
    (hz : C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule =
      D.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule) :
    ∃ X ∈ C.differential.cartanP, (C.conj (lieExp X)).differential = D.differential := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := C.isReductiveCartanInvolution_differential.finite_derivedSeries
  have hc := C.isReductiveCartanInvolution_differential.isCartanInvolution_derivedSeries
  obtain ⟨X, hX, he⟩ := hc.exists_conj_normedExp_ad_eq
      D.isReductiveCartanInvolution_differential.isCartanInvolution_derivedSeries
  refine ⟨X.val, ?_, ?_⟩
  · rw [LieEquiv.cartanP_derivedSeriesCongr, Submodule.mem_comap, Submodule.subtype_apply] at hX
    exact hX
  have hcenter := C.cartanP_inf_center_eq_of_conj (C' := C.conj (lieExp X.val))
    (g := lieExp X.val) (lieExp_mem_connectedComponent_one _) rfl
  have hderived : (C.conj (lieExp X.val)).differential.derivedSeriesCongr 1 =
      D.differential.derivedSeriesCongr 1 := by
    rw [conj_differential, ← he, ← derivedSeriesCongr_Ad_lieExp hX]
    refine LieEquiv.ext fun Y ↦ Subtype.ext ?_
    simp only [LieEquiv.conj_apply, LieEquiv.coe_derivedSeriesCongr,
      LieEquiv.derivedSeriesCongr_symm]
  exact ((C.conj (lieExp X.val)).differential.eq_ofIsCompl_centerCongr_derivedSeriesCongr
    C.isCompl_center_derivedSeries).trans (by
      rw [hderived, centerCongr_differential_eq_of_cartanP_inf_center_eq (hcenter.trans hz),
        ← D.differential.eq_ofIsCompl_centerCongr_derivedSeriesCongr
          C.isCompl_center_derivedSeries])

/-- **Conjugacy of Cartan involutions with equal split centre.** The conjugator
is a product of a polar exponential and an exponential in the split centre.
This compares the involutions, without requiring equality of the chosen covers. -/
theorem exists_conj_lieExp_mul_lieExp_of_cartanP_inf_center_eq
    (hz : C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule =
      D.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule) :
    ∃ X ∈ C.differential.cartanP,
      ∃ Z ∈ C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule,
        let g := lieExp X * lieExp Z
        (C.conj g).θ = D.θ ∧ D.fixedSubgroup = C.fixedSubgroup.map (MulAut.conj g) ∧
          D.differential.cartanP =
            C.differential.cartanP.map (Ad (I := I) g).toLinearEquiv.toLinearMap := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨X, hX, he⟩ := exists_conj_differential_eq hz
  obtain ⟨Z, hZ, h⟩ := exists_conj_lieExp_of_differential_eq he
  rw [C.cartanP_inf_center_eq_of_conj (g := lieExp X) (C' := C.conj (lieExp X))
    (lieExp_mem_connectedComponent_one _) rfl] at hZ
  have hcomm := commute_lieExp_of_lie_eq_zero
    ((LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp hZ.2 X)
  let g := lieExp X * lieExp Z
  have hθ : (C.conj g).θ = D.θ := by
    dsimp only [g]
    rw [hcomm.eq, ← conj_conj, h]
  refine ⟨X, hX, Z, hZ, hθ, ?_, ?_⟩
  · rw [← conj_fixedSubgroup, fixedSubgroup_def, fixedSubgroup_def, hθ]
  · have hd : D.differential = (C.conj g).differential :=
      congrArg (fun θ : G ≃ₜ* G ↦ θ.lieEquiv I I) hθ.symm
    rw [hd, conj_differential, LieEquiv.cartanP_conj]

variable (C D) in
omit [T2Space G] in
/-- Two Cartan involutions are conjugate under the identity component exactly when
their split central parts agree. -/
theorem exists_conj_iff_cartanP_inf_center_eq [IsTopologicalGroup G] :
    (∃ g ∈ Subgroup.connectedComponentOfOne G, (C.conj g).θ = D.θ) ↔
      C.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule =
        D.differential.cartanP ⊓ (center ℝ (LeftInvariantDerivation I G)).toSubmodule := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact (C.cartanP_inf_center_eq_of_conj hg h.symm).symm
  · intro hz
    have := I.t2Space_of_lieGroup (G := G) ∞
    obtain ⟨X, -, Z, -, h, -⟩ := exists_conj_lieExp_mul_lieExp_of_cartanP_inf_center_eq hz
    exact ⟨_, Subgroup.mul_mem _ (lieExp_mem_connectedComponent_one X)
      (lieExp_mem_connectedComponent_one Z), h⟩

variable (C D) in
/-- For a group with semisimple Lie algebra a single polar exponential conjugates the
two involutions, even if the group is disconnected. -/
theorem exists_conj_lieExp_of_isSemisimple
    [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)] :
    ∃ X ∈ C.differential.cartanP, (C.conj (lieExp X)).θ = D.θ := by
  obtain ⟨X, hX, Z, hZ, h, -⟩ := exists_conj_lieExp_mul_lieExp_of_cartanP_inf_center_eq
    (C := C) (D := D) (by simp [LieAlgebra.center_eq_bot])
  have h0 : Z = 0 := by
    have hz : Z ∈ center ℝ (LeftInvariantDerivation I G) := hZ.2
    simpa [LieAlgebra.center_eq_bot] using hz
  exact ⟨X, hX, by simpa only [h0, lieExp_zero, mul_one] using h⟩

end TauCeti.Lie.CartanInvolution
