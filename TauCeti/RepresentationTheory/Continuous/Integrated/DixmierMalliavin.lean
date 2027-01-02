/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Interior
public import TauCeti.Geometry.Lie.TestFunction.Basic
public import TauCeti.MeasureTheory.Integral.LocallyConvex.CompactSupport
public import TauCeti.RepresentationTheory.Continuous.Integrated.Garding
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.LocallyConvex.Polynormable
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Exponential.Product.Coordinates
import TauCeti.Geometry.Lie.TestFunction.LocalDiffeomorph
import TauCeti.LinearAlgebra.Basis.Span.Extend
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Slope
import TauCeti.RepresentationTheory.Continuous.OneParameter.Factorization
import TauCeti.RepresentationTheory.Continuous.OneParameter.StrongContinuity
import TauCeti.Topology.Algebra.Group.Baire

/-!
# The Dixmier–Malliavin theorem

Let `π` be a representation of a real Lie group `G` by continuous linear operators on a complex
Fréchet space `V` such that every vector is differentiable: the difference quotients
`t⁻¹ (π(exp (t X)) v - v)` converge for all `v` in `V` and all `X` in a set spanning the Lie
algebra. Strong continuity follows
(`ContRepresentation.continuous_apply_of_forall_continuousAt_mulInvariantExp_smul`). For instance,
`V` may be the space of smooth vectors of a representation on a Banach space. Then every vector is a
finite sum

`v = ∑ i, π(aᵢ) wᵢ`, where `π(a) w = ∫ a(g) π(g) w dμ(g)`,

with test functions `aᵢ` on `G` supported in a given neighbourhood of `1` and vectors `wᵢ`. Here `μ`
is a left Haar measure, and the integrals are those of compactly supported continuous functions with
values in `V` (`ContinuousMap.compactSupportIntegral`).

The proof factors `v` along the one-parameter subgroups of a basis `X₁, …, Xₙ` of the Lie algebra
in the spanning set, one after the other
(`ContRepresentation.exists_forall_apply_eq_integral_mulInvariantExp_smul_sub`). This gives `v` as a
sum of integrals `∫ φ(t) π(exp (t₁ X₁) ⋯ exp (tₙ Xₙ)) w dt` with smooth `φ` supported in a
small cube of `ℝⁿ`. The product of the exponentials is a local diffeomorphism at `0`, so the measure
`φ(t) dt` is carried to `a μ` for a test function `a` on `G`
(`TauCeti.LieTestFunction.exists_forall_integral_smul_eq_of_isLocalDiffeomorphAt`).

For a strongly continuous representation on a Banach space it follows that the Gårding space,
spanned by the vectors `π(a) w`, is the space of smooth vectors.

## Main results

* `ContRepresentation.exists_eq_sum_compactSupportIntegral_smul`: the Dixmier–Malliavin theorem.
* `ContRepresentation.exists_forall_apply_eq_sum_integral_smul`: the same after applying continuous
  linear maps to Banach spaces.
* `ContRepresentation.exists_eq_sum_lieIntegratedOperator`: a smooth vector `v` of a strongly
  continuous representation on a Banach space is a finite sum of vectors `π(a) w` with smooth
  vectors `w`.
* `ContRepresentation.span_lieIntegratedOperator_eq_lieSmoothVectors`: the Gårding space of a
  strongly continuous representation on a Banach space is the space of smooth vectors.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, Theorem 3.3.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §2.5.
-/

public section

open Filter MeasureTheory Set Topology TauCeti
open scoped ContDiff Manifold

namespace ContRepresentation

universe u

section Curves

variable {G : Type*} [TopologicalSpace G] [Group G] [ContinuousMul G]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]
  [CompleteSpace V] {π : ContRepresentation ℂ G V}

/-- The vectors `∫ φ(t) π(c₁(t₁) ⋯ cₙ(tₙ)) w dt` for smooth functions `φ` on `ℝⁿ` supported in
`[0, ε]ⁿ` and vectors `w`. -/
private def curveVectors {n : ℕ} (π : ContRepresentation ℂ G V) (c : Fin n → ℝ → G) (ε : ℝ) :
    Set V :=
  {v | ∃ (φ : (Fin n → ℝ) → ℂ) (w : V), ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Icc 0 (fun _ ↦ ε) ∧
    ∀ T : V →L[ℂ] ℂ, T v = ∫ t, φ t * T (π (curveProd c t) w)}

/-- Smearing along the first curve maps the vectors `curveVectors` of the remaining curves to such
vectors for all the curves. -/
private theorem exists_mem_curveVectors_forall_apply_eq (hπ : ∀ v, Continuous fun g ↦ π g v)
    {n : ℕ} {c : Fin (n + 1) → ℝ → G} (hc : ∀ i, Continuous (c i)) {ε : ℝ} {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ Icc 0 ε) {x : V}
    (hx : x ∈ curveVectors π (fun i : Fin n ↦ c i.succ) ε) :
    ∃ y ∈ curveVectors π c ε, ∀ T : V →L[ℂ] ℂ, T y = ∫ t, g t * T (π (c 0 t) x) := by
  have : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  obtain ⟨φ, w, hφ, hφs, hx⟩ := hx
  let Φ : (Fin (n + 1) → ℝ) → ℂ := fun t ↦ g (t 0) * φ fun i ↦ t i.succ
  have hΦ : ContDiff ℝ ∞ Φ := (hg.comp (contDiff_apply ..)).mul
    (hφ.comp (contDiff_pi.2 fun i ↦ contDiff_apply ..))
  have hΦs : tsupport Φ ⊆ Icc 0 fun _ ↦ ε := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    have h₀ := hgs (subset_tsupport _ (left_ne_zero_of_mul ht))
    have h₁ := hφs (subset_tsupport _ (right_ne_zero_of_mul ht))
    exact ⟨fun i ↦ i.cases h₀.1 h₁.1, fun i ↦ i.cases h₀.2 h₁.2⟩
  have hcw : Continuous fun t ↦ π (curveProd c t) w :=
    (hπ w).comp (continuous_curveProd hc)
  let F : C(Fin (n + 1) → ℝ, V) := ⟨fun t ↦ Φ t • π (curveProd c t) w, hΦ.continuous.smul hcw⟩
  have hΦc : HasCompactSupport Φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hΦs
  have hF : HasCompactSupport F := hΦc.smul_right
  have hy (T : V →L[ℂ] ℂ) : T (F.compactSupportIntegral volume hF) =
      ∫ t, Φ t * T (π (curveProd c t) w) := by
    rw [T.apply_compactSupportIntegral volume]
    simp [F]
  refine ⟨_, ⟨Φ, w, hΦ, hΦs, hy⟩, fun T ↦ ?_⟩
  have hx' (t : ℝ) : T (π (c 0 t) x) =
      ∫ s, φ s * T (π (c 0 t * curveProd (fun i : Fin n ↦ c i.succ) s) w) := by
    simpa using hx (T ∘L π (c 0 t))
  have hint : Integrable fun t ↦ Φ t * T (π (curveProd c t) w) :=
    (hΦ.continuous.mul (T.continuous.comp hcw)).integrable_of_hasCompactSupport hΦc.mul_right
  rw [hy, volume_pi, ← integral_integral_finCons _ hint]
  simp [hx', Φ, curveProd_succ, ← integral_const_mul, mul_assoc, volume_pi]

/-- Smearing along the first curve maps combinations of the vectors `curveVectors` of the remaining
curves to such combinations for all the curves. -/
private theorem exists_mem_span_curveVectors_forall_apply_eq (hπ : ∀ v, Continuous fun g ↦ π g v)
    {n : ℕ} {c : Fin (n + 1) → ℝ → G} (hc : ∀ i, Continuous (c i)) {ε : ℝ} {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ Icc 0 ε) {x : V}
    (hx : x ∈ Submodule.span ℂ (curveVectors π (fun i : Fin n ↦ c i.succ) ε)) :
    ∃ y ∈ Submodule.span ℂ (curveVectors π c ε),
      ∀ T : V →L[ℂ] ℂ, T y = ∫ t, g t * T (π (c 0 t) x) := by
  have hgc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hgs
  have hint (T : V →L[ℂ] ℂ) (x : V) : Integrable fun t ↦ g t * T (π (c 0 t) x) :=
    (hg.continuous.mul (T.continuous.comp ((hπ x).comp (hc 0))))
      |>.integrable_of_hasCompactSupport hgc.mul_right
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, hxy⟩ := exists_mem_curveVectors_forall_apply_eq hπ hc hg hgs hx
    exact ⟨y, Submodule.subset_span hy, hxy⟩
  | zero => exact ⟨0, zero_mem _, fun T ↦ by simp⟩
  | add x x' _ _ h h' =>
    obtain ⟨⟨y, hy, hxy⟩, y', hy', hxy'⟩ := h, h'
    exact ⟨y + y', add_mem hy hy', fun T ↦ by
      simp only [map_add, hxy, hxy', mul_add, integral_add (hint T x) (hint T x')]⟩
  | smul z x _ h =>
    obtain ⟨y, hy, hxy⟩ := h
    exact ⟨z • y, Submodule.smul_mem _ z hy, fun T ↦ by
      simp only [map_smul, hxy, smul_eq_mul, mul_left_comm _ z, integral_const_mul]⟩

end Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]
  [CompleteSpace V] [T2Space V] {π : ContRepresentation ℂ G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- If all vectors are differentiable along the elements `X i` of the Lie algebra, every vector is a
combination of integrals over a small cube of the orbit along the product of the one-parameter
subgroups of the `X i`. -/
private theorem span_curveVectors_eq_top [T2Space G] [FirstCountableTopology V]
    (hπ : ∀ v, Continuous fun g ↦ π g v) {n : ℕ} (X : Fin n → GroupLieAlgebra I G)
    (hX : ∀ i v, ∃ w, Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X i)) v - v))
      (𝓝[≠] 0) (𝓝 w)) {ε : ℝ} (hε : 0 < ε) :
    Submodule.span ℂ (curveVectors π (fun i t ↦ mulInvariantExp (I := I) (t • X i)) ε) = ⊤ := by
  have : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : SeparatingDual ℂ V := inferInstance
  refine Submodule.eq_top_iff'.2 fun v ↦ ?_
  induction n generalizing v with
  | zero =>
    exact Submodule.subset_span ⟨fun _ ↦ 1, v, contDiff_const, fun t _ ↦
      ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun T ↦ by
        simp [integral_unique, measureReal_def, volume_pi]⟩
  | succ n ih =>
    have hc (i : Fin (n + 1)) : Continuous fun t : ℝ ↦ mulInvariantExp (I := I) (t • X i) :=
      (contMDiff_mulInvariantExp_smul (X i)).continuous
    obtain ⟨g, h, η, hg, hh, hgs, hhs, key⟩ :=
      exists_forall_apply_eq_integral_mulInvariantExp_smul_sub (hX 0) v hε
    have hcs {g : ℝ → ℝ} (hgs : tsupport g ⊆ Icc 0 ε) : tsupport (fun t ↦ (g t : ℂ)) ⊆ Icc 0 ε :=
      (tsupport_comp_subset Complex.ofReal_zero g).trans hgs
    obtain ⟨y, hy, hTy⟩ := exists_mem_span_curveVectors_forall_apply_eq hπ hc
      (Complex.ofRealCLM.contDiff.comp hg) (hcs hgs) (ih _ (fun i ↦ hX i.succ) η)
    obtain ⟨z, hz, hTz⟩ := exists_mem_span_curveVectors_forall_apply_eq hπ hc
      (Complex.ofRealCLM.contDiff.comp hh) (hcs hhs) (ih _ (fun i ↦ hX i.succ) v)
    have hv : v = y - z := (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun T ↦ by
      simpa [hTy, hTz] using key (T.restrictScalars ℝ)
    exact hv ▸ sub_mem hy hz

variable [FirstCountableTopology V] [MeasurableSpace G] [BorelSpace G]

/-- **The Dixmier–Malliavin theorem.** Let `π` be a representation of a real Lie group `G` by
continuous linear operators on a complex Fréchet space `V`, such that the difference quotients
`t⁻¹ (π(exp (t X)) v - v)` converge for all `v` in `V` and all `X` in a set spanning the Lie
algebra. Let `μ` be a left Haar measure and `U` a neighbourhood of `1`. Then every `v` in `V` is a
finite sum `∑ i, ∫ aᵢ(g) π(g) wᵢ dμ(g)` with test functions `aᵢ` supported in `U` and vectors
`wᵢ`. -/
theorem exists_eq_sum_compactSupportIntegral_smul (μ : Measure G) [μ.IsHaarMeasure]
    {S : Set (GroupLieAlgebra I G)} (hS : Submodule.span ℝ S = ⊤)
    (hX : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      ∀ (v : V), ∀ X ∈ S, ∃ w,
        Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v)) (𝓝[≠] 0) (𝓝 w))
    {U : Set G} (hU : U ∈ 𝓝 1) (v : V) :
    ∃ (n : ℕ) (a : Fin n → LieTestFunction I G) (w : Fin n → V) (f : Fin n → C(G, V))
      (hf : ∀ i, HasCompactSupport (f i)), (∀ i, tsupport (a i) ⊆ U) ∧
      (∀ i g, f i g = a i g • π g (w i)) ∧ v = ∑ i, (f i).compactSupportIntegral μ (hf i) := by
  have : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : SeparatingDual ℂ V := inferInstance
  have : BaireSpace V := baireSpace_of_complete_isUniformAddGroup
  have hπ := continuous_apply_of_forall_continuousAt_mulInvariantExp_smul hS fun v X hXS ↦
    continuousAt_of_tendsto_slope <| by
      simpa [slope_fun_def, mulInvariantExp_zero] using (hX v X hXS).choose_spec
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := instFiniteDimensionalTangentSpace
  obtain ⟨b, hb⟩ := (Module.finBasis ℝ (GroupLieAlgebra I G)).exists_forall_mem_of_span_eq_top hS
  let c i (t : ℝ) : G := mulInvariantExp (I := I) (t • b i)
  have hΘ : IsLocalDiffeomorphAt _ I ∞ (curveProd c) 0 :=
    b.isLocalDiffeomorphAt_curveProd_mulInvariantExp_zero
  obtain ⟨W, hW, hpush⟩ :=
    LieTestFunction.exists_forall_integral_smul_eq_of_isLocalDiffeomorphAt μ volume hΘ
  -- A small cube is mapped into `U` and lies in the domain of the coordinates.
  have hUΘ : curveProd c ⁻¹' U ∈ 𝓝 0 :=
    hΘ.contMDiffAt.continuousAt.preimage_mem_nhds <| by
      rwa [curveProd_zero fun i ↦ by simp [c, mulInvariantExp_zero]]
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hW hUΘ)
  have hcube : Icc 0 (fun _ ↦ ε) ⊆ W ∩ curveProd c ⁻¹' U := fun t ht ↦ hball <| by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hε.le]
    intro i
    have hti := ht.1 i
    rw [Pi.zero_apply] at hti
    rw [Real.norm_eq_abs, abs_of_nonneg hti]
    exact ht.2 i
  have hv : v ∈ Submodule.span ℂ (curveVectors π c ε) :=
    span_curveVectors_eq_top hπ b (fun i v ↦ hX v (b i) (hb i)) hε ▸ Submodule.mem_top
  obtain ⟨n, z, x, rfl⟩ := (Submodule.mem_span_set').1 hv
  -- Push each integral over the cube forward to `G`.
  have hx (i : Fin n) : ∃ (a : LieTestFunction I G) (w : V), tsupport a ⊆ U ∧
      ∀ T : V →L[ℂ] ℂ, T (x i) = ∫ g, a g * T (π g w) ∂μ := by
    obtain ⟨φ, w, hφ, hφs, hw⟩ := (x i).property
    obtain ⟨a, has, ha⟩ := hpush φ hφ (hφs.trans (hcube.trans inter_subset_left))
    refine ⟨a, w, has.trans (image_subset_iff.2 (hφs.trans (hcube.trans inter_subset_right))),
      fun T ↦ ?_⟩
    simpa only [smul_eq_mul, hw] using (ha fun g ↦ T (π g w)).symm
  choose a w ha hw using hx
  let f i : C(G, V) := ⟨fun g ↦ (z i • a i) g • π g (w i), by fun_prop⟩
  have hf i : HasCompactSupport (f i) := (z i • a i).hasCompactSupport.smul_right
  refine ⟨n, fun i ↦ z i • a i, w, f, hf, fun i ↦ ?_, fun _ _ ↦ rfl,
    Finset.sum_congr rfl fun i _ ↦ ?_⟩
  · exact (tsupport_smul_subset_right (fun _ ↦ z i) (a i)).trans (ha i)
  · refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun T ↦ ?_
    rw [T.apply_compactSupportIntegral μ, map_smul, hw, smul_eq_mul, ← integral_const_mul]
    simp [f, mul_assoc]

/-- **The Dixmier–Malliavin theorem, after applying continuous linear maps.** In the situation of
`ContRepresentation.exists_eq_sum_compactSupportIntegral_smul`, the test functions `aᵢ` and vectors
`wᵢ` satisfy `T v = ∑ i, ∫ aᵢ(g) T (π(g) wᵢ) dμ(g)`, a sum of Bochner integrals, for every
continuous linear map `T` from `V` to a Banach space. -/
theorem exists_forall_apply_eq_sum_integral_smul (μ : Measure G) [μ.IsHaarMeasure]
    {S : Set (GroupLieAlgebra I G)} (hS : Submodule.span ℝ S = ⊤)
    (hX : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      ∀ (v : V), ∀ X ∈ S, ∃ w,
        Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v)) (𝓝[≠] 0) (𝓝 w))
    {U : Set G} (hU : U ∈ 𝓝 1) (v : V) :
    ∃ (n : ℕ) (a : Fin n → LieTestFunction I G) (w : Fin n → V), (∀ i, tsupport (a i) ⊆ U) ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : V →L[ℂ] F),
        T v = ∑ i, ∫ g, a i g • T (π g (w i)) ∂μ := by
  have : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨n, a, w, f, hf, ha, hfa, hv⟩ := exists_eq_sum_compactSupportIntegral_smul μ hS hX hU v
  refine ⟨n, a, w, ha, fun T ↦ ?_⟩
  rw [hv, map_sum]
  simp [T.apply_compactSupportIntegral μ, hfa]

section Banach

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G V} (hπ : ∀ v, Continuous fun g ↦ π g v)

/-- **The Dixmier–Malliavin theorem for smooth vectors.** Let `π` be a strongly continuous
representation of a real Lie group on a complex Banach space. Every smooth vector `v` is a
finite sum `∑ i, π(aᵢ) wᵢ` with test functions `aᵢ` supported in a given neighbourhood of `1` and
smooth vectors `wᵢ`. -/
theorem exists_eq_sum_lieIntegratedOperator (μ : Measure G) [μ.IsHaarMeasure] {U : Set G}
    (hU : U ∈ 𝓝 1) (v : lieSmoothVectors I π) :
    ∃ (n : ℕ) (a : Fin n → LieTestFunction I G) (w : Fin n → lieSmoothVectors I π),
      (∀ i, tsupport (a i) ⊆ U) ∧ (v : V) = ∑ i, lieIntegratedOperator π hπ μ (a i) (w i : V) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation (BoundarylessManifold.isInteriorPoint (I := I))
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  have : CompleteSpace (LieSmoothSpace I π b) := LieSmoothSpace.completeSpace_basis b
  let e := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  obtain ⟨n, a, w, ha, h⟩ := exists_forall_apply_eq_sum_integral_smul
    (π := LieSmoothSpace.contRepresentation I π b b.span_eq) μ Submodule.span_univ
    (fun v X _ ↦ ⟨_, by
      simpa only [lieExp_smul_eq_mulInvariantExp, e, LinearEquiv.apply_symm_apply] using
        LieSmoothSpace.tendsto_slope_contRepresentation b.span_eq (e.symm X) v⟩) hU (.ofSmooth v)
  refine ⟨n, a, fun i ↦ (w i).toSmooth, ha, ?_⟩
  simpa [lieIntegratedOperator_apply] using h (LieSmoothSpace.inclusion I π b)

/-- **The Gårding space is the space of smooth vectors.** Let `π` be a strongly continuous
representation of a real Lie group on a complex Banach space. The vectors `π(a) w`, for
test functions `a` and arbitrary vectors `w`, span the space of smooth vectors. -/
theorem span_lieIntegratedOperator_eq_lieSmoothVectors (μ : Measure G) [μ.IsHaarMeasure] :
    Submodule.span ℂ (range fun p : LieTestFunction I G × V ↦
      lieIntegratedOperator π hπ μ p.1 p.2) = lieSmoothVectors I π := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact (mem_lieSmoothVectors I π).2 (isLieSmoothVector_lieIntegratedOperator π hπ μ p.1 p.2)
  · lift v to lieSmoothVectors I π using hv
    obtain ⟨n, a, w, -, h⟩ := exists_eq_sum_lieIntegratedOperator hπ μ Filter.univ_mem v
    rw [h]
    exact sum_mem fun i _ ↦ Submodule.subset_span ⟨(a i, w i), rfl⟩

end Banach

end ContRepresentation
