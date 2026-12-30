/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cayley.Smooth
public import TauCeti.LinearAlgebra.Complex.LinearPart
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Ring.CayleyChart
import TauCeti.Analysis.Calculus.ContDiff.Periodization
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Perturbing a loop of compatible complex structures in Cayley coordinates

Let `J_t`, `t ∈ ℝ`, be a smooth one-periodic family of almost complex structures on a
finite-dimensional real vector space `V`, compatible with a symplectic form `ω`. This file perturbs
`J_t` over a compact set `K ⊆ (0, 1) × V`, with a perturbation `B(t, y)` which ranges over a
*linear* space of smooth functions supported in `K`, those with values in the Lie algebra
`TauCeti.SymplecticForm.skewEndomorphisms ω` of endomorphisms that are skew for `ω`.

The average `C = (B + J B J) / 2` (`TauCeti.antilinearAverage`) anticommutes with `J` and is
skew for `ω`, and is `B` when `B` already has these properties. If `B` is small, `C` lies in the
compatible Cayley ball of `J`, so it is the Cayley coordinate of a compatible structure `J'`, which
is characterized by the relation

`(1 + C) J' = (1 - C) J`.

So `(1 + C) (a + J' b) = (a + J b) + C (a - J b)` is affine in `B` for all vectors `a` and `b`,
which is what makes these coordinates convenient for the Floer equation `∂_s u + J'(∂_t u - X) = 0`.

## Main definitions

* `TauCeti.antilinearAverage`: the average `(B + A B A) / 2`.
* `TauCeti.SymplecticForm.skewEndomorphisms`: the continuous endomorphisms that are skew-adjoint for
  `ω`.

## Main results

* `TauCeti.SymplecticForm.Invariant.antilinearAverage_mem_compatibleTangentSpace`: the average of a
  skew endomorphism is a compatible variation.
* `TauCeti.SymplecticForm.exists_pos_forall_exists_compatible_one_add_mul_eq`: every sufficiently
  small `B` supported in `K` defines a smooth one-periodic compatible family `J'`, which is `J` over
  the points `y` that are not in the projection of `K`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition,
  Section 2.5 (the Cayley chart on compatible complex structures).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, Section 5.
-/

public noncomputable section

open Filter Function Set Topology

namespace TauCeti

/-! ### The antilinear average -/

section Average

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The average `(B + A B A) / 2`. When `A² = -1` it is the part of `B` that anticommutes with
`A`. This is the complex-antilinear part `TauCeti.complexAntilinearPart` of `B`, as a continuous
endomorphism (`TauCeti.toLinearMap_antilinearAverage`). -/
def antilinearAverage (A B : V →L[ℝ] V) : V →L[ℝ] V :=
  (2⁻¹ : ℝ) • (B + A * B * A)

/-- The definition of the average. -/
theorem antilinearAverage_def (A B : V →L[ℝ] V) :
    antilinearAverage A B = (2⁻¹ : ℝ) • (B + A * B * A) := (rfl)

/-- The linear map underlying the average is the complex-antilinear part. -/
theorem toLinearMap_antilinearAverage (A B : V →L[ℝ] V) :
    (antilinearAverage A B).toLinearMap =
      complexAntilinearPart A.toLinearMap A.toLinearMap B.toLinearMap := by
  ext v
  simp [antilinearAverage_def]

@[simp]
theorem antilinearAverage_zero (A : V →L[ℝ] V) : antilinearAverage A 0 = 0 :=
  ContinuousLinearMap.coe_injective <| by simp [toLinearMap_antilinearAverage]

/-- The average is additive in the averaged endomorphism. -/
theorem antilinearAverage_add (A B B' : V →L[ℝ] V) :
    antilinearAverage A (B + B') = antilinearAverage A B + antilinearAverage A B' :=
  ContinuousLinearMap.coe_injective <| by
    simp only [toLinearMap_antilinearAverage, ContinuousLinearMap.toLinearMap_add, map_add]

/-- The average is homogeneous in the averaged endomorphism. -/
theorem antilinearAverage_smul (A : V →L[ℝ] V) (c : ℝ) (B : V →L[ℝ] V) :
    antilinearAverage A (c • B) = c • antilinearAverage A B :=
  ContinuousLinearMap.coe_injective <| by
    simp only [toLinearMap_antilinearAverage, ContinuousLinearMap.toLinearMap_smul, map_smul]

/-- The average is bounded by the averaged endomorphism. -/
theorem norm_antilinearAverage_le (A B : V →L[ℝ] V) :
    ‖antilinearAverage A B‖ ≤ (1 + ‖A‖ ^ 2) * ‖B‖ := by
  have h : ‖A * B * A‖ ≤ ‖A‖ ^ 2 * ‖B‖ :=
    (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg A)).trans
      (by ring_nf; rfl)
  rw [antilinearAverage_def, norm_smul, norm_inv, Real.norm_ofNat]
  nlinarith [norm_add_le B (A * B * A), norm_nonneg (B + A * B * A)]

/-- Averages of `C^n` families are `C^n`. -/
theorem _root_.ContDiff.antilinearAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A B : E → V →L[ℝ] V} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n fun x ↦ antilinearAverage (A x) (B x) :=
  (hB.add ((hA.mul hB).mul hA)).const_smul _

/-- An endomorphism that anticommutes with a complex structure is its own average. -/
theorem antilinearAverage_eq_self {J : AlmostComplexStructure V} {A B : V →L[ℝ] V}
    (hA : A.toLinearMap = J.toLinearMap) (hB : B.toLinearMap ∈ J.tangentSpace) :
    antilinearAverage A B = B := by
  rw [J.tangentSpace_eq_complexAntilinearMaps, mem_complexAntilinearMaps] at hB
  refine ContinuousLinearMap.coe_injective ?_
  rw [toLinearMap_antilinearAverage, hA]
  exact hB.complexAntilinearPart_eq J.square_neg

end Average

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The continuous endomorphisms `Y` that are skew-adjoint for `ω`, that is,
`ω(Y v, w) + ω(v, Y w) = 0`: the Lie algebra of the group of linear symplectomorphisms. -/
def skewEndomorphisms (ω : SymplecticForm V) : Submodule ℝ (V →L[ℝ] V) :=
  ω.toBilinForm.skewAdjointSubmodule.comap (ContinuousLinearMap.coeLM ℝ)

variable {ω : SymplecticForm V}

/-- Membership in the skew endomorphisms: `ω(Y v, w) + ω(v, Y w) = 0`. -/
@[simp]
theorem mem_skewEndomorphisms {Y : V →L[ℝ] V} :
    Y ∈ ω.skewEndomorphisms ↔ ∀ v w, ω (Y v) w + ω v (Y w) = 0 := by
  rw [skewEndomorphisms, Submodule.mem_comap, LinearMap.mem_skewAdjointSubmodule]
  refine forall₂_congr fun v w ↦ ?_
  -- `IsSkewAdjoint` unfolds to `IsAdjointPair`, which is stated pointwise by definition.
  change ω (Y v) w = ω v (-Y w) ↔ _
  beta_reduce
  rw [map_neg, ← sub_eq_zero, sub_neg_eq_add]

/-- The average of a skew endomorphism with respect to a structure preserving `ω` is a compatible
variation of this structure. -/
theorem Invariant.antilinearAverage_mem_compatibleTangentSpace {J : AlmostComplexStructure V}
    (h : ω.Invariant J) {A B : V →L[ℝ] V} (hA : A.toLinearMap = J.toLinearMap)
    (hB : B ∈ ω.skewEndomorphisms) :
    (antilinearAverage A B).toLinearMap ∈ ω.compatibleTangentSpace J := by
  have := Submodule.smul_mem _ (2⁻¹ : ℝ) (h.add_mul_mul_mem_compatibleTangentSpace_of_skew
    (Y := B.toLinearMap) (mem_skewEndomorphisms.1 hB))
  simpa only [antilinearAverage_def, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_mul, hA] using this

/-- A compatible variation of a compatible structure that is small for the metric lies in the
compatible Cayley ball. -/
theorem mem_compatibleCayleyBall_of_mem_compatibleTangentSpace {J : AlmostComplexStructure V}
    {C : V →L[ℝ] V} (hC : C.toLinearMap ∈ ω.compatibleTangentSpace J) {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v, a * ‖v‖ ^ 2 ≤ ω v (J v) ∧ ω v (J v) ≤ b * ‖v‖ ^ 2) (hCa : b * ‖C‖ ^ 2 < a) :
    C.toLinearMap ∈ ω.compatibleCayleyBall J := by
  have hC' := mem_compatibleTangentSpace.1 hC
  refine mem_compatibleCayleyBall.2 ⟨mem_cayleyBall.2 ⟨LinearMap.ext fun v ↦ by simpa using hC'.1 v,
    fun v hv ↦ ?_⟩, fun v w ↦
      (mem_compatibleTangentSpace_iff_isSelfAdjoint
        (compatibleTangentSpace_le_tangentSpace hC)).1 hC v w⟩
  calc ω (C v) (J (C v)) ≤ b * ‖C v‖ ^ 2 := (h _).2
    _ ≤ b * (‖C‖ * ‖v‖) ^ 2 := by gcongr; exact C.le_opNorm v
    _ = b * ‖C‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ < a * ‖v‖ ^ 2 := mul_lt_mul_of_pos_right hCa (pow_pos (norm_pos_iff.2 hv) 2)
    _ ≤ ω v (J v) := (h v).1

variable [FiniteDimensional ℝ V]

/-- **The relation defining the inverse Cayley chart.** If `J'` is the compatible structure with
Cayley coordinate `C` at `J`, then `(1 + C) J' = (1 - C) J`, and `1 + C` is invertible. -/
theorem Compatible.one_add_mul_compatibleCayleyEquiv_symm {J : AlmostComplexStructure V}
    (h : ω.Compatible J) {C : V →L[ℝ] V} (hC : C.toLinearMap ∈ ω.compatibleCayleyBall J) :
    IsUnit (1 + C) ∧
      (1 + C) * LinearMap.toContinuousLinearMap
          (h.compatibleCayleyEquiv.symm ⟨C.toLinearMap, hC⟩).val.toLinearMap =
        (1 - C) * LinearMap.toContinuousLinearMap J.toLinearMap := by
  have hu : IsUnit (1 + C) := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]
    exact isUnit_one_add_of_mem_cayleyBall (compatibleCayleyBall_subset_cayleyBall hC)
  have hC₁ := (mem_cayleyBall.1 (compatibleCayleyBall_subset_cayleyBall hC)).1
  have hanti : C * LinearMap.toContinuousLinearMap J.toLinearMap =
      -(LinearMap.toContinuousLinearMap J.toLinearMap * C) :=
    ContinuousLinearMap.coe_injective (by simpa using hC₁)
  have hJ : LinearMap.toContinuousLinearMap J.toLinearMap *
      LinearMap.toContinuousLinearMap J.toLinearMap = -1 :=
    ContinuousLinearMap.coe_injective (by simp)
  refine ⟨hu, ?_⟩
  rw [h.compatibleCayleyEquiv_symm_apply_toContinuousLinearMap C hC,
    ← cayleyParam_eq_mul_mul_inverse (isUnit_of_mul_self_eq_neg_one hJ) hanti,
    one_add_mul_cayleyParam hu]
  simpa [← sub_eq_add_neg] using (one_add_mul_eq_mul_one_sub (η := -C) (by simp [hanti])).symm

/-- For each compact set `K` there is `ε > 0` such that the average of a skew endomorphism of norm
at most `ε` lies in the compatible Cayley ball at every point of `K`. -/
private theorem exists_pos_forall_antilinearAverage_mem {X : Type*} [TopologicalSpace X]
    {J : X → AlmostComplexStructure V} {K : Set X} (hK : IsCompact K)
    (hJ : ContinuousOn (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) K)
    (hJc : ∀ x, ω.Compatible (J x)) :
    ∃ ε > 0, ∀ x ∈ K, ∀ B ∈ ω.skewEndomorphisms, ‖B‖ ≤ ε →
      (antilinearAverage (LinearMap.toContinuousLinearMap (J x).toLinearMap) B).toLinearMap ∈
        ω.compatibleCayleyBall (J x) := by
  obtain ⟨a, ha, b, hb, hab⟩ :=
    ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm hK hJ fun x _ ↦ (hJc x).tames
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hJ
  have hlim : Tendsto (fun ε : ℝ ↦ b * ((1 + M ^ 2) * ε) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun ε : ℝ ↦ b * ((1 + M ^ 2) * ε) ^ 2).tendsto' 0 0 (by simp))
  obtain ⟨ε, hε, hε₀⟩ := ((hlim.eventually_lt_const ha).and self_mem_nhdsWithin).exists
  refine ⟨ε, hε₀, fun x hx B hB hBε ↦ mem_compatibleCayleyBall_of_mem_compatibleTangentSpace
    ((hJc x).invariant.antilinearAverage_mem_compatibleTangentSpace rfl hB) hb
      (by simpa using hab x hx) (lt_of_le_of_lt ?_ hε)⟩
  gcongr
  refine (norm_antilinearAverage_le _ _).trans ?_
  gcongr
  exact hM x hx

/-- **Perturbations of a loop of compatible structures from a linear space of directions.** Let
`J_t` be a smooth one-periodic family of `ω`-compatible structures and `K ⊆ (0, 1) × V` a compact
set. There is `ε > 0` such that every smooth `B(t, y)` supported in `K`, with values in the skew
endomorphisms and of norm at most `ε`, defines a smooth one-periodic compatible family `J'_t` by the
relation `(1 + C) J' = (1 - C) J` for `t ∈ [0, 1]`, where `C = (B + J B J) / 2`; here `1 + C` is
invertible. If `K` does not meet `ℝ × {y}`, then `J'_t(y) = J_t(y)` for all `t`. -/
theorem exists_pos_forall_exists_compatible_one_add_mul_eq {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : Periodic J 1) (hJc : ∀ t y, ω.Compatible (J t y)) {K : Set (ℝ × V)}
    (hK : IsCompact K) (hK₀ : K ⊆ Ioo 0 1 ×ˢ univ) :
    ∃ ε > 0, ∀ B : ℝ × V → V →L[ℝ] V, ContDiff ℝ (⊤ : ℕ∞) B → tsupport B ⊆ K →
      (∀ p, B p ∈ ω.skewEndomorphisms) → (∀ p, ‖B p‖ ≤ ε) →
      ∃ J' : ℝ → V → AlmostComplexStructure V,
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
        Periodic J' 1 ∧ (∀ t y, ω.Compatible (J' t y)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
          IsUnit (1 + antilinearAverage (J t y).toLinearMap.toContinuousLinearMap (B (t, y))) ∧
          (1 + antilinearAverage (J t y).toLinearMap.toContinuousLinearMap (B (t, y))) *
              (J' t y).toLinearMap.toContinuousLinearMap =
            (1 - antilinearAverage (J t y).toLinearMap.toContinuousLinearMap (B (t, y))) *
              (J t y).toLinearMap.toContinuousLinearMap) ∧
        ∀ y, (∀ t, (t, y) ∉ K) → ∀ t, J' t y = J t y := by
  obtain ⟨ε, hε, hball⟩ := exists_pos_forall_antilinearAverage_mem
    (J := fun p : ℝ × V ↦ J p.1 p.2) hK hJ.continuous.continuousOn fun p ↦ hJc p.1 p.2
  refine ⟨ε, hε, fun B hB hBK hBω hBε ↦ ?_⟩
  -- The Cayley coordinate, and its repetition with period one.
  let C (p : ℝ × V) : V →L[ℝ] V :=
    antilinearAverage (J p.1 p.2).toLinearMap.toContinuousLinearMap (B p)
  have hC₀ {p : ℝ × V} (hp : p ∉ K) : C p = 0 := by
    simp [C, image_eq_zero_of_notMem_tsupport fun h ↦ hp (hBK h)]
  have hC (p : ℝ × V) : (C p).toLinearMap ∈ ω.compatibleCayleyBall (J p.1 p.2) := by
    by_cases hp : p ∈ K
    · exact hball p hp (B p) (hBω p) (hBε p)
    · rw [hC₀ hp]
      exact (hJc p.1 p.2).tames.zero_mem_compatibleCayleyBall
  have hfract (t : ℝ) : J (Int.fract t) = J t := hJper.apply_fract t
  have hC' (t : ℝ) (y : V) : (C (Int.fract t, y)).toLinearMap ∈ ω.compatibleCayleyBall (J t y) := by
    simpa only [hfract] using hC (Int.fract t, y)
  have hCK : tsupport C ⊆ K :=
    closure_minimal (fun p hp ↦ not_not.1 fun h ↦ hp (hC₀ h)) hK.isClosed
  have hCs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × V ↦ C (Int.fract p.1, p.2) :=
    (contDiff_comp_fract_snd (h := C ∘ Prod.swap)
      ((hJ.antilinearAverage hB).comp (contDiff_snd.prodMk contDiff_fst))
      (HasCompactSupport.comp_homeomorph (hK.of_isClosed_subset (isClosed_tsupport C) hCK)
        (Homeomorph.prodComm V ℝ))
      ((tsupport_comp_subset_preimage C continuous_swap).trans fun _ hz ↦
        ⟨mem_univ _, (hK₀ (hCK hz)).1⟩)).comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨fun t y ↦ ((hJc t y).compatibleCayleyEquiv.symm ⟨_, hC' t y⟩).val, ?_, fun t ↦ ?_,
    fun t y ↦ ((hJc t y).compatibleCayleyEquiv.symm ⟨_, hC' t y⟩).property, fun t ht y ↦ ?_,
    fun y hy t ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
    simp_rw [(hJc _ _).compatibleCayleyEquiv_symm_apply_toContinuousLinearMap _ (hC' _ _)]
    exact (hJ.contDiffAt.mul (contDiffAt_const.add hCs.contDiffAt)).mul
      (ContDiffAt.inverse (f := fun p : ℝ × V ↦ 1 - C (Int.fract p.1, p.2))
        (contDiffAt_const.sub hCs.contDiffAt) (isUnit_one_sub_of_toLinearMap_mem_cayleyBall
          (compatibleCayleyBall_subset_cayleyBall (hC' p.1 p.2))))
  · funext y
    refine AlmostComplexStructure.toLinearMap_injective ?_
    simp only [Compatible.compatibleCayleyEquiv_symm_apply_toLinearMap, hJper t, Int.fract_add_one]
  · -- At `t = 1` the coordinate vanishes, as it does at `t = 0`.
    have hCt : C (Int.fract t, y) = C (t, y) := by
      rcases ht.2.lt_or_eq with h1 | rfl
      · rw [Int.fract_eq_self.2 ⟨ht.1, h1⟩]
      · rw [hC₀ fun h ↦ ?_, hC₀ fun h ↦ (lt_irrefl (1 : ℝ)) (hK₀ h).1.2]
        simpa using (hK₀ h).1.1
    simpa only [hCt] using (hJc t y).one_add_mul_compatibleCayleyEquiv_symm (hC' t y)
  · have h0 : C (Int.fract t, y) = 0 := hC₀ (hy _)
    refine AlmostComplexStructure.toLinearMap_injective ?_
    rw [Compatible.compatibleCayleyEquiv_symm_apply_toLinearMap]
    simp [h0]

end SymplecticForm

end TauCeti
