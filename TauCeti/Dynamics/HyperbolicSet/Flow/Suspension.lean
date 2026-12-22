/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.TopologicalMixing
public import TauCeti.Dynamics.HyperbolicSet.Basic
public import TauCeti.Dynamics.HyperbolicSet.Flow.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus
import TauCeti.Dynamics.HyperbolicSet.Flow.Uniqueness
import TauCeti.Dynamics.HyperbolicSet.Uniqueness
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.MappingTorus.Linearization
import TauCeti.Topology.Instances.AddCircle.Flow
import TauCeti.Topology.VectorBundle.DiscSphere
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# The suspension of an Anosov diffeomorphism is an Anosov flow

Let `φ` be a smooth diffeomorphism of a compact manifold `M` that is Anosov for a continuous
Riemannian metric. Its suspension flow `[t, x] ↦ [t + s, x]` on the smooth mapping torus
`Y_φ = (ℝ × M) / ((t + 1, x) ∼ (t, φ x))` is an Anosov flow for every continuous Riemannian metric
on `Y_φ` (`TauCeti.isAnosovFlow_flow_of_isAnosov`). Its generator is the vector field `∂_t`
(`TauCeti.SmoothMappingTorus.generator_flow`), and its stable and unstable subspaces at `[t, x]` are
the images of those of `φ` at `x` under the differential of the fibre inclusion `x ↦ [t, x]`
(`TauCeti.FlowHyperbolicSplitting.stable_flow_mk`,
`TauCeti.FlowHyperbolicSplitting.unstable_flow_mk`).

If `M` is nonempty, the suspension flow of any diffeomorphism `φ`, Anosov or not, is not
topologically mixing (`TauCeti.SmoothMappingTorus.not_isTopologicallyMixing_flow`), since it covers
the rotation flow of the circle.

## Proof

Write `ι_t` for the fibre inclusion `x ↦ [t, x]`. The linearized flow is
`DΦ_s (Dι_t v) = Dι_(t + s) v`, and `Dι_(r + n) v = Dι_r (Dφⁿ v)` for an integer `n`. The norms
`|Dι_r v|` and `|v|` are uniformly comparable for `r ∈ [0, 1]`, by compactness of the unit sphere
bundle of `M`. So with `t ∈ [0, 1]` and `n` the integer part of `t + s`, the decay `Cλⁿ` of `Dφⁿ` on
the stable subspaces gives the decay `e^(-κs)` of `DΦ_s` with `κ = -log λ`, up to a constant; the
unstable subspaces are treated in the same way in backward time.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  Chapter 17.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothMappingTorus

/-! ### Mixing and the generator -/

/-- **A constant-roof suspension is not mixing.** The suspension flow on the mapping torus of a
diffeomorphism of a nonempty manifold is not topologically mixing: it covers the rotation flow of
the circle, whose time-one map is the identity. -/
theorem not_isTopologicallyMixing_flow {n : ℕ∞ω} [Nonempty M] (φ : M ≃ₘ^n⟮I, I⟯ M) :
    ¬ (flow φ).IsTopologicallyMixing := fun h ↦ by
  have hs : Flow.IsSemiconjugacy (proj φ) (flow φ) (AddCircle.translationFlow 1) :=
    ⟨continuous_proj φ, proj_surjective φ, fun t y ↦ by
      rw [proj_flow, AddCircle.translationFlow_apply]⟩
  refine Flow.not_isTopologicallyMixing_of_apply_eq_id one_pos ?_ (h.of_isSemiconjugacy hs)
  exact (AddCircle.translationFlow_eq_id_iff 1).2 (AddSubgroup.mem_zmultiples 1)

section Generator

variable [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] (φ : M ≃ₘ⟮I, I⟯ M)

omit [IsManifold I ∞ M] in
/-- The generator of the suspension flow is the vector field `∂_t`. -/
theorem generator_flow : (flow φ).generator (𝓘(ℝ).prod I) = timeVectorField φ :=
  funext fun y ↦ by rw [Flow.generator_def, timeVectorField_def]

end Generator

/-! ### Subspaces along the fibres -/

section Subspace

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M)

/-- The image of the subspace `P x` of `T_xM` under the differential of the fibre inclusion
`x ↦ [t, x]`, as a subspace of the model space `ℝ × E` of the mapping torus. -/
private def fiberImage (P : ∀ x : M, Submodule ℝ (TangentSpace I x)) (t : ℝ) (x : M) :
    Submodule ℝ (ℝ × E) :=
  (P x).map (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x).toLinearMap

/-- For a family `P` with `Dφ(P x) = P (φ x)`, moving the height by an integer `k` moves the base
point by `φᵏ`. -/
private theorem fiberImage_add_intCast {P : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hP : ∀ x, (P x).map (mfderiv I I φ x).toLinearMap = P (φ x)) (k : ℤ) (t : ℝ) (x : M) :
    fiberImage φ P (t + k) x = fiberImage φ P t ((φ ^ k) x) := by
  -- One step of the seam identity.
  have hone (t : ℝ) (x : M) : fiberImage φ P (t + 1) x = fiberImage φ P t (φ x) := by
    rw [fiberImage, fiberImage, ← hP x]
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (mfderiv_mk_add_one φ (by simp) t x v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, mfderiv_mk_add_one φ (by simp) t x v⟩
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Diffeomorph.mul_apply, ← ih, ← hone]
    push_cast
    rw [add_assoc]
  | pred k ih =>
    rw [zpow_sub_one, Diffeomorph.mul_apply, ← ih]
    have h := hone (t + (-(k : ℝ) - 1)) (φ⁻¹ x)
    rw [Diffeomorph.inv_apply, φ.apply_symm_apply] at h
    push_cast
    rw [← h]
    congr 1
    ring

/-- The family of subspaces of the tangent spaces of the mapping torus induced along the fibres by a
family `P` of subspaces of the tangent spaces of `M`: at `[t, x]` it is the image of `P x` under the
differential of `x ↦ [t, x]`, for a chosen representative `(t, x)`. For an invariant family the
choice does not matter (`fiberSubspace_mk`). -/
private def fiberSubspace (P : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (y : SmoothMappingTorus φ) : Submodule ℝ (TangentSpace (𝓘(ℝ).prod I) y) :=
  fiberImage φ P (uncurry_mk_surjective φ y).choose.1 (uncurry_mk_surjective φ y).choose.2

/-- At `[t, x]` the subspace induced by an invariant family `P` is the image of `P x` under the
differential of the fibre inclusion `x ↦ [t, x]`. -/
private theorem fiberSubspace_mk {P : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hP : ∀ x, (P x).map (mfderiv I I φ x).toLinearMap = P (φ x)) (t : ℝ) (x : M) :
    fiberSubspace φ P (mk φ t x) =
      (P x).map (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x).toLinearMap := by
  obtain ⟨k, hk, hk'⟩ :=
    (mk_eq_mk_iff φ).1 (uncurry_mk_surjective φ (mk φ t x)).choose_spec
  change fiberImage φ P _ _ = fiberImage φ P t x
  rw [hk, hk', fiberImage_add_intCast φ hP, ← Diffeomorph.mul_apply, ← zpow_add, add_neg_cancel,
    zpow_zero, Diffeomorph.one_apply]

/-- The linearized suspension flow preserves the family of subspaces of the mapping torus induced
by an invariant family. -/
private theorem map_mfderiv_flow_fiberSubspace {P : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hP : ∀ x, (P x).map (mfderiv I I φ x).toLinearMap = P (φ x)) (y : SmoothMappingTorus φ)
    (s : ℝ) :
    (fiberSubspace φ P y).map
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) y).toLinearMap =
      fiberSubspace φ P (flow φ s y) := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  rw [uncurry_apply_pair, flow_mk, fiberSubspace_mk φ hP, fiberSubspace_mk φ hP]
  ext w
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, (mfderiv_flow_mfderiv_mk φ s t x v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, mfderiv_flow_mfderiv_mk φ s t x v⟩

/-- Complementary invariant families `P`, `Q` of subspaces of the tangent spaces of `M` give, with
the line of `∂_t`, a splitting of the tangent spaces of the mapping torus into three subspaces. -/
private theorem isCompl_fiberSubspace {P Q : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hP : ∀ x, (P x).map (mfderiv I I φ x).toLinearMap = P (φ x))
    (hQ : ∀ x, (Q x).map (mfderiv I I φ x).toLinearMap = Q (φ x))
    (hPQ : ∀ x, IsCompl (P x) (Q x)) (y : SmoothMappingTorus φ) :
    Disjoint (fiberSubspace φ P y) (ℝ ∙ timeVectorField φ y) ∧
      IsCompl (fiberSubspace φ P y ⊔ ℝ ∙ timeVectorField φ y) (fiberSubspace φ Q y) := by
  have hsplit := isCompl_span_timeVectorField_ker_mfderiv_proj φ y
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  rw [uncurry_apply_pair] at hsplit ⊢
  have hsup : fiberSubspace φ P (mk φ t x) ⊔ fiberSubspace φ Q (mk φ t x) =
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)).ker := by
    rw [fiberSubspace_mk φ hP, fiberSubspace_mk φ hQ, ← Submodule.map_sup, (hPQ x).sup_eq_top,
      Submodule.map_top, ← range_mfderiv_mk]
  have hdisj : Disjoint (fiberSubspace φ P (mk φ t x)) (fiberSubspace φ Q (mk φ t x)) := by
    rw [fiberSubspace_mk φ hP, fiberSubspace_mk φ hQ]
    exact Submodule.disjoint_map (injective_mfderiv_mk φ (by simp) t x) (hPQ x).disjoint
  rw [← hsup] at hsplit
  refine ⟨hsplit.symm.disjoint.mono_left le_sup_left, ?_, ?_⟩
  · refine (Disjoint.disjoint_sup_right_of_disjoint_sup_left hdisj.symm ?_).symm
    rw [sup_comm]
    exact hsplit.symm.disjoint
  · rw [codisjoint_iff, sup_right_comm]
    exact hsplit.symm.sup_eq_top

end Subspace

/-! ### Comparison of the norms along the fibre inclusions -/

section Norm

variable [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  (φ : M ≃ₘ⟮I, I⟯ M)
  [RiemannianBundle (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]
  [IsContinuousRiemannianBundle (ℝ × E)
    (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]

/-- The differentials of the fibre inclusions at heights in `[0, 1]` distort norms by at most a
uniform factor. -/
private theorem exists_norm_mfderiv_mk_le : ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M)
    (v : TangentSpace I x), ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ ≤ K * ‖v‖ ∧
      ‖v‖ ≤ K * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ := by
  let ρ : ℝ × TangentBundle I M → ℝ :=
    fun q ↦ ‖mfderiv I (𝓘(ℝ).prod I) (mk φ q.1) q.2.proj q.2.snd‖
  have hρ : Continuous ρ :=
    (continuous_norm_bundle (ℝ × E)
      (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)).comp
      ((contMDiff_uncurry_mk φ).contMDiff_tangentMap_family (n := 0) (by simp)).continuous
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ {p : TangentBundle I M | ‖p.snd‖ = 1}) :=
    isCompact_Icc.prod (isCompact_setOf_norm_eq_bundle (r := fun _ ↦ 1) continuous_const)
  have hpos : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ {p : TangentBundle I M | ‖p.snd‖ = 1}, ρ q ≠ 0 := by
    rintro ⟨t, x, v⟩ ⟨-, hv⟩ h
    have hv0 : v = 0 := injective_mfderiv_mk φ (by simp) t x
      ((norm_eq_zero.1 h).trans (map_zero _).symm)
    have hv1 : ‖v‖ = 1 := hv
    rw [hv0, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨K₁, hK₁⟩ := hS.bddAbove_image hρ.continuousOn
  obtain ⟨K₂, hK₂⟩ := hS.bddAbove_image (hρ.continuousOn.inv₀ hpos)
  refine ⟨max 1 (max K₁ K₂), lt_max_of_lt_left one_pos, fun t ht x v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ((t, ⟨x, ‖v‖⁻¹ • v⟩) : ℝ × TangentBundle I M) ∈
      Icc (0 : ℝ) 1 ×ˢ {p : TangentBundle I M | ‖p.snd‖ = 1} := by
    refine ⟨ht, ?_⟩
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
  have hscale : ρ (t, ⟨x, ‖v‖⁻¹ • v⟩) =
      ‖v‖⁻¹ * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ := by
    change ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (‖v‖⁻¹ • v)‖ = _
    rw [map_smul, norm_smul, norm_inv, norm_norm]
  have hw : 0 < ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ := norm_pos_iff.2 fun h ↦
    hv (injective_mfderiv_mk φ (by simp) t x (h.trans (map_zero _).symm))
  have hu := hK₁ (mem_image_of_mem ρ hmem)
  have hl := hK₂ (mem_image_of_mem (fun q ↦ (ρ q)⁻¹) hmem)
  rw [hscale] at hu
  simp only [hscale, mul_inv, inv_inv] at hl
  constructor
  · rw [inv_mul_le_iff₀ hv', mul_comm] at hu
    exact hu.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · rw [mul_inv_le_iff₀ hw] at hl
    exact hl.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

end Norm

end SmoothMappingTorus

/-! ### The suspension flow of an Anosov diffeomorphism -/

section Anosov

open SmoothMappingTorus

/-- Every point of the mapping torus is `[t, x]` for some `t ∈ [0, 1]`. -/
private theorem exists_mk_eq_of_mem_Icc (φ : M ≃ₘ⟮I, I⟯ M) (y : SmoothMappingTorus φ) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ x, mk φ t x = y := by
  obtain ⟨⟨t, x⟩, ⟨ht, -⟩, h⟩ := (uncurry_mk_image_Icc_prod_univ φ).symm.subset (mem_univ y)
  exact ⟨t, ht, x, h⟩

/-- A natural power of a smooth `φ` is an iterate of `φ` seen as a `C¹` diffeomorphism. -/
private theorem coe_zpow_natCast (φ : M ≃ₘ⟮I, I⟯ M) (n : ℕ) :
    ⇑(φ ^ (n : ℤ)) = (⇑(φ.ofLE (m := 1) (by simp)))^[n] := by
  rw [zpow_natCast, Diffeomorph.coe_pow, Diffeomorph.coe_ofLE]

/-- A negative power of a smooth `φ` is an iterate of the inverse of `φ` seen as a `C¹`
diffeomorphism. -/
private theorem coe_zpow_neg_natCast (φ : M ≃ₘ⟮I, I⟯ M) (n : ℕ) :
    ⇑(φ ^ (-(n : ℤ))) = (⇑(φ.ofLE (m := 1) (by simp)).symm)^[n] := by
  rw [zpow_neg, zpow_natCast, Diffeomorph.inv_def, Diffeomorph.coe_symm_pow,
    Diffeomorph.ofLE_symm, Diffeomorph.coe_ofLE]

variable [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (TangentSpace I : M → Type _)] {φ : M ≃ₘ⟮I, I⟯ M}
  [RiemannianBundle (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]
  [IsContinuousRiemannianBundle (ℝ × E)
    (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]

/-- A nonnegative real number is a point of `[0, 1]` plus a natural number. -/
private theorem exists_add_natCast_eq {a : ℝ} (ha : 0 ≤ a) :
    ∃ (n : ℕ) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ a = r + n :=
  ⟨⌊a⌋₊, a - ⌊a⌋₊, ⟨sub_nonneg.2 (Nat.floor_le ha), by linarith [Nat.lt_floor_add_one a]⟩,
    by ring⟩

/-- A real number at most `1` is a point of `[0, 1]` minus a natural number. -/
private theorem exists_sub_natCast_eq {a : ℝ} (ha : a ≤ 1) :
    ∃ (n : ℕ) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ a = r - n := by
  refine ⟨⌈-a⌉₊, a + ⌈-a⌉₊, ⟨by linarith [Nat.le_ceil (-a)], ?_⟩, by ring⟩
  rcases le_total (-a) 0 with h | h
  · rwa [Nat.ceil_eq_zero.2 h, Nat.cast_zero, add_zero]
  · linarith [Nat.ceil_lt_add_one h]

/-- Decay in continuous time from decay in discrete time: `aⁿ ≤ a⁻¹ e^(-κs)` for `κ = -log a`,
`0 < a < 1` and `s ≤ n + 1`. -/
private theorem pow_le_inv_mul_exp {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ}
    (hs : s ≤ n + 1) : a ^ n ≤ a⁻¹ * Real.exp (-(-Real.log a * s)) := by
  rw [neg_mul, neg_neg, ← Real.rpow_def_of_pos ha0, ← div_eq_inv_mul, le_div_iff₀ ha0, ← pow_succ,
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le (by push_cast; exact hs)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [IsContinuousRiemannianBundle (ℝ × E)
    (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)] in
/-- The estimate for a fibre vector `w` obtained from `v` by `n` steps of the return map, between
heights `t` and `r` in `[0, 1]`. -/
private theorem norm_mfderiv_mk_le {K C a : ℝ} (hK : 0 < K) (hC : 0 < C) (ha0 : 0 < a)
    (ha1 : a < 1)
    (hKv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M) (v : TangentSpace I x),
      ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ ≤ K * ‖v‖ ∧
        ‖v‖ ≤ K * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖)
    {t r s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) {n : ℕ} (hs : s ≤ n + 1)
    {x z : M} {v : TangentSpace I x} {w : TangentSpace I z} (hw : ‖w‖ ≤ C * a ^ n * ‖v‖) :
    ‖mfderiv I (𝓘(ℝ).prod I) (mk φ r) z w‖ ≤ K * C * K * a⁻¹ *
      Real.exp (-(-Real.log a * s)) * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ :=
  calc _ ≤ K * ‖w‖ := (hKv r hr z w).1
    _ ≤ K * (C * (a⁻¹ * Real.exp (-(-Real.log a * s))) *
        (K * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖)) := by
      gcongr
      refine hw.trans ?_
      gcongr
      exacts [pow_le_inv_mul_exp ha0 ha1 hs, (hKv t ht x v).2]
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle (ℝ × E)
    (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)] in
/-- If `t + s = r + k` for an integer `k`, the linearized flow at time `s` carries `Dι_t v` to
`Dι_r (Dφᵏ v)`. The two vectors lie in the fibres over equal points written differently, so this is
stated for their norms. -/
private theorem norm_mfderiv_flow_mfderiv_mk {t s r : ℝ} {k : ℤ} (h : t + s = r + k) (x : M)
    (v : TangentSpace I x) :
    ‖mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v)‖ =
      ‖mfderiv I (𝓘(ℝ).prod I) (mk φ r) ((φ ^ k) x) (mfderiv I I (φ ^ k) x v)‖ := by
  have hcongr {y y' : SmoothMappingTorus φ} (hy : y = y')
      (w : TangentSpace (𝓘(ℝ).prod I) y) (w' : TangentSpace (𝓘(ℝ).prod I) y')
      (hw : (show ℝ × E from w) = w') : ‖w‖ = ‖w'‖ := by
    subst hy
    exact congrArg norm hw
  refine (hcongr (flow_mk φ s t x) _ _ (mfderiv_flow_mfderiv_mk φ s t x v)).trans ?_
  rw [h]
  exact hcongr (mk_add_intCast φ r k x) _ _ (mfderiv_mk_add_intCast φ (by simp) r k x v)

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- A bound on the derivative of a map holds for an equal map. -/
private theorem norm_mfderiv_le_of_eq {g g' : M → M} (h : g = g') {x : M} {v : TangentSpace I x}
    {c : ℝ} (hc : ‖mfderiv I I g' x v‖ ≤ c) : ‖mfderiv I I g x v‖ ≤ c := by
  subst h
  exact hc

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (TangentSpace I : M → Type _)] in
/-- Invariance of a family of subspaces under a map holds for an equal map. -/
private theorem map_mfderiv_of_eq {g g' : M → M} (h : g = g')
    {V : ∀ x : (univ : Set M), Submodule ℝ (TangentSpace I (x : M))}
    (hV : ∀ x : (univ : Set M), (V x).map (mfderiv I I g' x).toLinearMap = V ⟨g' x, mem_univ _⟩)
    (x : M) : (V ⟨x, mem_univ x⟩).map (mfderiv I I g x).toLinearMap = V ⟨g x, mem_univ _⟩ := by
  subst h
  exact hV ⟨x, mem_univ x⟩

/-- **The splitting of a suspension flow.** A hyperbolic splitting of a smooth diffeomorphism `φ` of
a compact manifold induces a hyperbolic splitting of the suspension flow, for any continuous metric
on the mapping torus: its rate is `κ = -log λ`, and its subspaces at `[t, x]` are the images of
those of `φ` at `x` under the differential of `x ↦ [t, x]`. -/
theorem HyperbolicSplitting.exists_flowHyperbolicSplitting_flow
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (S : HyperbolicSplitting I (φ.ofLE (m := 1) (by simp)) univ) :
    ∃ T : FlowHyperbolicSplitting (𝓘(ℝ).prod I) (flow φ) univ, T.rate = -Real.log S.rate ∧
      (∀ t x, T.stable (SmoothMappingTorus.mk φ t x) =
        (S.stable ⟨x, mem_univ x⟩).map
          (mfderiv I (𝓘(ℝ).prod I) (SmoothMappingTorus.mk φ t) x).toLinearMap) ∧
      ∀ t x, T.unstable (SmoothMappingTorus.mk φ t x) =
        (S.unstable ⟨x, mem_univ x⟩).map
          (mfderiv I (𝓘(ℝ).prod I) (SmoothMappingTorus.mk φ t) x).toLinearMap := by
  obtain ⟨K, hK, hKv⟩ := exists_norm_mfderiv_mk_le φ
  have hφ : ⇑φ = ⇑(φ.ofLE (m := 1) (by simp)) := (φ.coe_ofLE _).symm
  have hP := map_mfderiv_of_eq hφ S.map_stable
  have hQ := map_mfderiv_of_eq hφ S.map_unstable
  have hsplit (y : SmoothMappingTorus φ) :=
    isCompl_fiberSubspace φ (P := fun x ↦ S.stable ⟨x, mem_univ x⟩)
      (Q := fun x ↦ S.unstable ⟨x, mem_univ x⟩) hP hQ (fun x ↦ S.isCompl ⟨x, mem_univ x⟩) y
  refine ⟨{
    C := K * S.C * K * S.rate⁻¹
    rate := -Real.log S.rate
    stable := fiberSubspace φ fun x ↦ S.stable ⟨x, mem_univ x⟩
    unstable := fiberSubspace φ fun x ↦ S.unstable ⟨x, mem_univ x⟩
    C_pos := by have := S.C_pos; have := S.rate_pos; positivity
    rate_pos := neg_pos.2 (Real.log_neg S.rate_pos S.rate_lt_one)
    stable_eq_bot := fun x hx ↦ (hx (mem_univ x)).elim
    unstable_eq_bot := fun x hx ↦ (hx (mem_univ x)).elim
    disjoint_span_generator := fun y _ ↦ by rw [generator_flow]; exact (hsplit y).1
    isCompl := fun y _ ↦ by rw [generator_flow]; exact (hsplit y).2
    map_stable := fun y _ s ↦
      map_mfderiv_flow_fiberSubspace φ (P := fun x ↦ S.stable ⟨x, mem_univ x⟩) hP y s
    map_unstable := fun y _ s ↦
      map_mfderiv_flow_fiberSubspace φ (P := fun x ↦ S.unstable ⟨x, mem_univ x⟩) hQ y s
    norm_stable_le := fun y _ s hs v hv ↦ ?_
    norm_unstable_le := fun y _ s hs v hv ↦ ?_ }, rfl,
    fun t x ↦ fiberSubspace_mk φ (P := fun x ↦ S.stable ⟨x, mem_univ x⟩) hP t x,
    fun t x ↦ fiberSubspace_mk φ (P := fun x ↦ S.unstable ⟨x, mem_univ x⟩) hQ t x⟩
  -- Represent `y` as `[t, x]` with `t ∈ [0, 1]`.
  · obtain ⟨t, ht, x, rfl⟩ := exists_mk_eq_of_mem_Icc φ y
    rw [fiberSubspace_mk φ (P := fun x ↦ S.stable ⟨x, mem_univ x⟩) hP] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    -- In time `s` the flow passes the fibre at height one `n` times.
    obtain ⟨n, r, hr, hrn⟩ := exists_add_natCast_eq (add_nonneg ht.1 hs)
    refine (norm_mfderiv_flow_mfderiv_mk (k := n) (by rw [hrn, Int.cast_natCast]) x v).trans_le
      (norm_mfderiv_mk_le hK S.C_pos S.rate_pos S.rate_lt_one hKv ht hr (n := n)
        (by linarith [ht.1, hr.2]) ?_)
    exact norm_mfderiv_le_of_eq (coe_zpow_natCast φ n) (S.norm_stable_le ⟨x, mem_univ x⟩ n v hv)
  · obtain ⟨t, ht, x, rfl⟩ := exists_mk_eq_of_mem_Icc φ y
    rw [fiberSubspace_mk φ (P := fun x ↦ S.unstable ⟨x, mem_univ x⟩) hQ] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨n, r, hr, hrn⟩ := exists_sub_natCast_eq (a := t + -s) (by linarith [ht.2])
    refine (norm_mfderiv_flow_mfderiv_mk (k := -n) (by rw [hrn]; push_cast; ring) x v).trans_le
      (norm_mfderiv_mk_le hK S.C_pos S.rate_pos S.rate_lt_one hKv ht hr (n := n)
        (by linarith [ht.2, hr.1]) ?_)
    exact norm_mfderiv_le_of_eq (coe_zpow_neg_natCast φ n)
      (S.norm_unstable_le ⟨x, mem_univ x⟩ n v hv)

/-- If the smooth diffeomorphism `φ` has a hyperbolic splitting over the compact manifold `M`, then
the whole mapping torus is a hyperbolic set of the suspension flow. -/
theorem HyperbolicSplitting.isFlowHyperbolicSet_flow
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (S : HyperbolicSplitting I (φ.ofLE (m := 1) (by simp)) univ) :
    IsFlowHyperbolicSet (𝓘(ℝ).prod I) (flow φ) univ := by
  obtain ⟨T, -⟩ := S.exists_flowHyperbolicSplitting_flow
  exact T.isFlowHyperbolicSet ((contMDiff_uncurry_flow φ).of_le (by simp)) isCompact_univ
    (fun _ ↦ mapsTo_univ _ _) fun y _ ↦ by
      rw [generator_flow]; exact timeVectorField_ne_zero φ y

variable (φ) in
/-- **The suspension of an Anosov diffeomorphism is an Anosov flow.** Let `φ` be a smooth
diffeomorphism of a compact manifold that is Anosov for a continuous Riemannian metric. Then the
suspension flow `[t, x] ↦ [t + s, x]` is an Anosov flow on the mapping torus of `φ`, for every
continuous Riemannian metric there. -/
theorem isAnosovFlow_flow_of_isAnosov (h : IsAnosov I (φ.ofLE (m := 1) (by simp))) :
    IsAnosovFlow (𝓘(ℝ).prod I) (flow φ) := by
  have := h.isContinuousRiemannianBundle
  exact isAnosovFlow_iff.2 ⟨inferInstance,
    h.isHyperbolicSet.nonempty_hyperbolicSplitting.some.isFlowHyperbolicSet_flow⟩

namespace FlowHyperbolicSplitting

variable [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  (T : FlowHyperbolicSplitting (𝓘(ℝ).prod I) (flow φ) univ)
  (S : HyperbolicSplitting I (φ.ofLE (m := 1) (by simp)) univ) (t : ℝ) (x : M)

/-- For every hyperbolic splitting `S` of `φ` and `T` of its suspension flow, the stable subspace of
`T` at `[t, x]` is the image of that of `S` at `x` under the differential of `x ↦ [t, x]`. -/
theorem stable_flow_mk : T.stable (SmoothMappingTorus.mk φ t x) =
    (S.stable ⟨x, mem_univ x⟩).map
      (mfderiv I (𝓘(ℝ).prod I) (SmoothMappingTorus.mk φ t) x).toLinearMap := by
  obtain ⟨T', -, hT', -⟩ := S.exists_flowHyperbolicSplitting_flow
  rw [T.stable_eq T' S.isFlowHyperbolicSet_flow, hT']

/-- For every hyperbolic splitting `S` of `φ` and `T` of its suspension flow, the unstable subspace
of `T` at `[t, x]` is the image of that of `S` at `x` under the differential of `x ↦ [t, x]`. -/
theorem unstable_flow_mk : T.unstable (SmoothMappingTorus.mk φ t x) =
    (S.unstable ⟨x, mem_univ x⟩).map
      (mfderiv I (𝓘(ℝ).prod I) (SmoothMappingTorus.mk φ t) x).toLinearMap := by
  obtain ⟨T', -, -, hT'⟩ := S.exists_flowHyperbolicSplitting_flow
  rw [T.unstable_eq T' S.isFlowHyperbolicSet_flow, hT']

end FlowHyperbolicSplitting

end Anosov

end TauCeti
