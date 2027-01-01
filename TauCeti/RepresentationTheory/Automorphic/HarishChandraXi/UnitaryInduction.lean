/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.HarishChandraXi.Basic
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.Prod.Subgroup
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Harish-Chandra's `Ξ` function as a matrix coefficient

Let `G` be a unimodular Hausdorff second countable locally compact group with `G = P K`, where `P`
is a locally compact subgroup and `K` a compact subgroup. This file constructs the unitary
normalized induction `π` of the trivial character from `P` to `G`, and proves that Harish-Chandra's
function `Ξ` (`Subgroup.harishChandraXi`) is its matrix coefficient at the `K`-fixed unit vector
`e_K`:

`⟪e_K, π(g) e_K⟫_ℂ = Ξ(g)`.

The representation is realized in the compact picture, on the space `L²(K)^{P ∩ K}` of left
`(P ∩ K)`-invariant functions in `L²(K)`, for the Haar probability measure on `K`. A continuous
`(P ∩ K)`-invariant function `f` on `K` extends to `F(p k) = δ_P(p)^{1/2} f(k)` on `G`, where `δ_P`
is the modular character of `P`, and `π(g) f` is the restriction to `K` of `x ↦ F(x g)`. This
preserves the `L²` norm because `|F|²` transforms under `P` by `δ_P`
(`Subgroup.integral_mul_right_eq_of_modularCharacter_smul`), and such `f` are dense.

## Main definitions

* `Subgroup.trivialNormalizedInductionSpace P K`: the Hilbert space `L²(K)^{P ∩ K}`.
* `Subgroup.trivialNormalizedInduction P K`: the representation `π` of `G` on it.
* `Subgroup.trivialNormalizedInductionSphericalVector P K`: the vector `e_K`, the constant function
  `1` on `K`.

## Main results

* `Subgroup.coeFn_trivialNormalizedInduction_apply_toLp`: the formula for `π(g) f` for continuous
  `f`.
* `Subgroup.isUnitary_trivialNormalizedInduction`,
  `Subgroup.continuous_trivialNormalizedInduction_apply`: `π` is unitary and strongly continuous.
* `Subgroup.norm_trivialNormalizedInductionSphericalVector`,
  `Subgroup.trivialNormalizedInduction_apply_sphericalVector_of_mem`: `e_K` is a unit vector fixed
  by `K`.
* `Subgroup.inner_trivialNormalizedInductionSphericalVector`: `⟪e_K, π(g) e_K⟫_ℂ = Ξ(g)`.

## References

* [BP15] R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, arXiv:1506.01452v3, §1.5, pp. 29–30, where `Ξ` is defined as this
  matrix coefficient.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Hilbert space `L²(K)^{P ∩ K}` of left `(P ∩ K)`-invariant functions in `L²(K)`, for the Haar
probability measure on `K`. It is the space of the compact picture of the unitary normalized
induction of the trivial character of `P`. -/
abbrev trivialNormalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K] :
    Submodule ℂ (Lp ℂ 2 (TauCeti.haarProb ↥K)) :=
  ((TauCeti.leftRegularLp ℂ ↥K).restrict (P.subgroupOf K).subtype).invariants

/-- The class of a continuous left `(P ∩ K)`-invariant function on `K` lies in
`Subgroup.trivialNormalizedInductionSpace P K`. -/
theorem toLp_mem_trivialNormalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K]
    (f : C(↥K, ℂ)) (hf : ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k) :
    ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f ∈ P.trivialNormalizedInductionSpace K := by
  intro m
  rw [ContRepresentation.restrict_apply_apply, Subgroup.coe_subtype, TauCeti.leftRegularLp_toLp]
  congr 1
  ext k
  exact hf m⁻¹ k

/-! ### Continuous invariant functions on `K` -/

section InvariantFunctions

variable (P K : Subgroup G)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- The space `C(K)^{P ∩ K}` of continuous left `(P ∩ K)`-invariant functions on `K`. -/
private def invContinuousSubmodule : Submodule ℂ C(↥K, ℂ) where
  carrier := {f | ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k}
  add_mem' hf hg m k := by simp [hf m k, hg m k]
  zero_mem' _ _ := rfl
  smul_mem' c f hf m k := by simp [hf m k]

variable [CompactSpace ↥K]

/-- The map from `C(K)^{P ∩ K}` to `L²(K)^{P ∩ K}`. -/
private def invContinuousToLp :
    invContinuousSubmodule P K →ₗ[ℂ] P.trivialNormalizedInductionSpace K :=
  (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ).toLinearMap.restrict
    fun f hf ↦ P.toLp_mem_trivialNormalizedInductionSpace K f hf

private theorem coe_invContinuousToLp (f : invContinuousSubmodule P K) :
    (invContinuousToLp P K f : Lp ℂ 2 (TauCeti.haarProb ↥K)) =
      ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f :=
  rfl

private theorem inner_invContinuousToLp (f₁ f₂ : invContinuousSubmodule P K) :
    ⟪invContinuousToLp P K f₁, invContinuousToLp P K f₂⟫_ℂ =
      ∫ k : ↥K, f₂.val k * starRingEnd ℂ (f₁.val k) ∂TauCeti.haarProb ↥K := by
  rw [Submodule.coe_inner, coe_invContinuousToLp, coe_invContinuousToLp, ContinuousMap.inner_toLp]

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
/-- The left translates of a function on `K` by elements of `P ∩ K`. -/
private def leftTranslates (f : C(↥K, ℂ)) : C(↥(P.subgroupOf K), C(↥K, ℂ)) :=
  ContinuousMap.curry ⟨fun x ↦ f ((x.1 : ↥K)⁻¹ * x.2), by fun_prop⟩

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
private theorem leftTranslates_apply (f : C(↥K, ℂ)) (m : ↥(P.subgroupOf K)) :
    leftTranslates P K f m = f.comp (.mulLeft (m : ↥K)⁻¹) :=
  rfl

private theorem haarAverage_leftTranslates_mem [IsClosed (P : Set G)] (f : C(↥K, ℂ)) :
    TauCeti.haarAverage ↥(P.subgroupOf K) (𝕜 := ℂ) (leftTranslates P K f) ∈
      invContinuousSubmodule P K := by
  intro m₀ k
  have heval (x : ↥K) := (ContinuousMap.evalCLM (M := ℂ) ℂ x).haarAverage_comp_comm
    (G := ↥(P.subgroupOf K)) (leftTranslates P K f)
  simp only [ContinuousMap.evalCLM_apply] at heval
  rw [← heval, ← heval, ← TauCeti.haarAverage_comp_mulLeft ↥(P.subgroupOf K) _ m₀]
  congr 1
  ext m
  simp [leftTranslates_apply, mul_assoc]

private theorem denseRange_invContinuousToLp [IsClosed (P : Set G)] :
    DenseRange (invContinuousToLp P K) := by
  refine Metric.denseRange_iff.mpr fun v ε hε ↦ ?_
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp
    (ContinuousMap.toLp_denseRange (E := ℂ) (TauCeti.haarProb ↥K) ℂ (by norm_num)) v.val ε hε
  -- The average of `f` over `P ∩ K` is as close to the invariant vector `v` as `f` is.
  refine ⟨⟨_, haarAverage_leftTranslates_mem P K f⟩, hf.trans_le' ?_⟩
  set F := ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f
  have hint : Integrable (fun m : ↥(P.subgroupOf K) ↦ TauCeti.leftRegularLp ℂ ↥K (m : ↥K) F)
      (TauCeti.haarProb ↥(P.subgroupOf K)) :=
    ((TauCeti.continuous_leftRegularLp_apply F).comp
      continuous_subtypeVal).integrable_of_compactSpace
  have havg : ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ
      (TauCeti.haarAverage ↥(P.subgroupOf K) (𝕜 := ℂ) (leftTranslates P K f)) =
      ∫ m : ↥(P.subgroupOf K), TauCeti.leftRegularLp ℂ ↥K (m : ↥K) F
        ∂TauCeti.haarProb ↥(P.subgroupOf K) := by
    rw [← ContinuousLinearMap.haarAverage_comp_comm, TauCeti.haarAverage_apply]
    exact integral_congr_ae (.of_forall fun m ↦ (TauCeti.leftRegularLp_toLp f (m : ↥K)).symm)
  have hle (m : ↥(P.subgroupOf K)) :
      ‖TauCeti.leftRegularLp ℂ ↥K (m : ↥K) F - v.val‖ ≤ ‖F - v.val‖ := by
    have hv : TauCeti.leftRegularLp ℂ ↥K (m : ↥K) v.val = v.val := v.property m
    rw [← (TauCeti.isUnitary_leftRegularLp ℂ ↥K).norm_map (m : ↥K) (F - v.val), map_sub, hv]
  rw [dist_comm, dist_comm v.val, Subtype.dist_eq, coe_invContinuousToLp, havg, dist_eq_norm,
    dist_eq_norm]
  calc _ = ‖∫ m : ↥(P.subgroupOf K), (TauCeti.leftRegularLp ℂ ↥K (m : ↥K) F - v.val)
        ∂TauCeti.haarProb ↥(P.subgroupOf K)‖ := by
        rw [integral_sub hint (integrable_const _)]
        simp
    _ ≤ ‖F - v.val‖ := by
        simpa using norm_integral_le_of_norm_le_const
          (μ := TauCeti.haarProb ↥(P.subgroupOf K)) (.of_forall hle)

end InvariantFunctions

/-! ### The action on continuous invariant functions -/

section Action

omit [MeasurableSpace G] [BorelSpace G]

variable (P K : Subgroup G) [LocallyCompactSpace ↥P]

open Classical in
/-- The extension `F(p k) = δ_P(p)^{1/2} f(k)` of `f ∈ C(K)^{P ∩ K}` to `P K`, and by `0` to `G`. -/
private def extend (f : invContinuousSubmodule P K) (g : G) : ℂ :=
  if h : ∃ p : ↥P, ∃ k : ↥K, (p : G) * k = g then
    (√(modularCharacter h.choose : ℝ) : ℂ) * f.val h.choose_spec.choose
  else 0

variable [CompactSpace ↥K]

private theorem extend_mul (f : invContinuousSubmodule P K) (p : ↥P) (k : ↥K) :
    extend P K f ((p : G) * k) = (√(modularCharacter p : ℝ) : ℂ) * f.val k := by
  have hex : ∃ q : ↥P, ∃ l : ↥K, (q : G) * l = (p : G) * k := ⟨p, k, rfl⟩
  rw [extend, dite_eq_left hex]
  set q := hex.choose
  set l := hex.choose_spec.choose
  have hql : (q : G) * l = (p : G) * k := hex.choose_spec.choose_spec
  have hδ : (modularCharacter q : ℝ) = modularCharacter p := by
    rw [← P.harishChandraRho_mul K q l.property, hql, P.harishChandraRho_mul K p k.property]
  have hm : ((l * k⁻¹ : ↥K) : G) ∈ P := by
    have h : (l : G) * (k : G)⁻¹ = (q : G)⁻¹ * p := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← hql, inv_mul_cancel_left]
    simpa [h] using P.mul_mem (P.inv_mem q.property) p.property
  rw [hδ, ← f.property ⟨l * k⁻¹, hm⟩ k, inv_mul_cancel_right]

private theorem extend_coe (f : invContinuousSubmodule P K) (k : ↥K) :
    extend P K f k = f.val k := by
  simpa using extend_mul P K f 1 k

private theorem extend_mul_left (hPK : (P : Set G) * (K : Set G) = univ)
    (f : invContinuousSubmodule P K) (p : ↥P) (x : G) :
    extend P K f ((p : G) * x) = (√(modularCharacter p : ℝ) : ℂ) * extend P K f x := by
  obtain ⟨q, hq, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  have h := extend_mul P K f (p * ⟨q, hq⟩) ⟨k, hk⟩
  rw [Subgroup.coe_mul, mul_assoc, map_mul, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _),
    Complex.ofReal_mul, mul_assoc] at h
  rw [h, extend_mul P K f ⟨q, hq⟩ ⟨k, hk⟩]

private theorem extend_add (hPK : (P : Set G) * (K : Set G) = univ)
    (f₁ f₂ : invContinuousSubmodule P K) (x : G) :
    extend P K (f₁ + f₂) x = extend P K f₁ x + extend P K f₂ x := by
  obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  simp [fun f ↦ extend_mul P K f ⟨p, hp⟩ ⟨k, hk⟩, mul_add]

private theorem extend_smul (hPK : (P : Set G) * (K : Set G) = univ) (c : ℂ)
    (f : invContinuousSubmodule P K) (x : G) :
    extend P K (c • f) x = c * extend P K f x := by
  obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  simp [fun f ↦ extend_mul P K f ⟨p, hp⟩ ⟨k, hk⟩, mul_left_comm]

variable [T2Space G]

private theorem continuous_extend (hPK : (P : Set G) * (K : Set G) = univ)
    (f : invContinuousSubmodule P K) : Continuous (extend P K f) := by
  have hm : IsProperMap fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 :=
    P.isClosed_of_weaklyLocallyCompactSpace.isProperMap_mul_of_isCompact
      (isCompact_iff_compactSpace.mpr inferInstance)
  have hsurj : Function.Surjective fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := fun g ↦ by
    obtain ⟨p, hp, k, hk, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), h⟩
  refine (hm.isClosedMap.isQuotientMap hm.continuous hsurj).continuous_iff.mpr ?_
  have := TauCeti.continuous_modularCharacter (G := ↥P)
  exact Continuous.congr (f := fun x : ↥P × ↥K ↦ (√(modularCharacter x.1 : ℝ) : ℂ) * f.val x.2)
    (by fun_prop) fun x ↦ (extend_mul P K f x.1 x.2).symm

/-- The action of `g` on `C(K)^{P ∩ K}`: extend to `G`, translate on the right, restrict to `K`. -/
private def act (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    invContinuousSubmodule P K →ₗ[ℂ] invContinuousSubmodule P K where
  toFun f := ⟨⟨fun k ↦ extend P K f ((k : G) * g),
    (continuous_extend P K hPK f).comp (by fun_prop)⟩, fun m k ↦ by
      have h := extend_mul_left P K hPK f ⟨(m : ↥K), m.property⟩ ((k : G) * g)
      rw [← P.harishChandraRho_coe K, P.harishChandraRho_eq_one_of_mem K (m : ↥K).property] at h
      simpa [mul_assoc] using h⟩
  map_add' f₁ f₂ := Subtype.ext <| ContinuousMap.ext fun _ ↦ extend_add P K hPK f₁ f₂ _
  map_smul' c f := Subtype.ext <| ContinuousMap.ext fun _ ↦ extend_smul P K hPK c f _

private theorem act_apply (hPK : (P : Set G) * (K : Set G) = univ) (g : G)
    (f : invContinuousSubmodule P K) (k : ↥K) :
    (act P K hPK g f).val k = extend P K f ((k : G) * g) :=
  rfl

private theorem act_one (hPK : (P : Set G) * (K : Set G) = univ) (f : invContinuousSubmodule P K) :
    act P K hPK 1 f = f := by
  ext k
  rw [act_apply, mul_one, extend_coe]

private theorem act_mul (hPK : (P : Set G) * (K : Set G) = univ) (g₁ g₂ : G)
    (f : invContinuousSubmodule P K) :
    act P K hPK (g₁ * g₂) f = act P K hPK g₁ (act P K hPK g₂ f) := by
  ext k
  obtain ⟨p, hp, l, hl, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g₁))
  rw [act_apply, act_apply, ← mul_assoc, ← h, extend_mul P K _ ⟨p, hp⟩ ⟨l, hl⟩, mul_assoc,
    extend_mul_left P K hPK f ⟨p, hp⟩, act_apply]

end Action

private theorem norm_invContinuousToLp_act [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ) (g : G)
    (f : invContinuousSubmodule P K) :
    ‖invContinuousToLp P K (act P K hPK g f)‖ = ‖invContinuousToLp P K f‖ := by
  have hc := continuous_extend P K hPK f
  -- The function `|F|²` on `G` transforms under `P` by `δ_P`.
  have h := P.integral_mul_right_eq_of_modularCharacter_smul K hG hPK (TauCeti.haarProb ↥K)
    (φ := fun x ↦ extend P K f x * starRingEnd ℂ (extend P K f x))
    (hc.mul (Complex.continuous_conj.comp hc)) (fun p x ↦ by
      have hp : (√(modularCharacter p : ℝ) : ℂ) * √(modularCharacter p : ℝ) =
          (modularCharacter p : ℝ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
      rw [extend_mul_left P K hPK f p x, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, hp,
        Complex.real_smul]) g
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_invContinuousToLp,
    inner_invContinuousToLp]
  simp only [act_apply, h, extend_coe]

/-! ### The spherical vector -/

section SphericalVector

variable (P K : Subgroup G) [CompactSpace ↥K]

/-- The constant function `1` on `K`, as an invariant function. -/
private def invOne : invContinuousSubmodule P K := ⟨1, fun _ _ ↦ rfl⟩

/-- The spherical vector `e_K`: the constant function `1` on `K`. -/
def trivialNormalizedInductionSphericalVector : P.trivialNormalizedInductionSpace K :=
  invContinuousToLp P K (invOne P K)

/-- As an element of `L²(K)`, the vector `e_K` is the class of the constant function `1`. -/
@[simp]
theorem coe_trivialNormalizedInductionSphericalVector :
    (P.trivialNormalizedInductionSphericalVector K : Lp ℂ 2 (TauCeti.haarProb ↥K)) =
      ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ 1 := by
  rw [trivialNormalizedInductionSphericalVector, coe_invContinuousToLp, invOne]

/-- `e_K` is a unit vector. -/
theorem norm_trivialNormalizedInductionSphericalVector :
    ‖P.trivialNormalizedInductionSphericalVector K‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner ℂ, trivialNormalizedInductionSphericalVector, inner_invContinuousToLp]
  simp [invOne]

end SphericalVector

/-! ### The representation -/

section Representation

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

/-- The extension by continuity of the action of `g` on `C(K)^{P ∩ K}` to `L²(K)^{P ∩ K}`. -/
private def actLp (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.trivialNormalizedInductionSpace K →ₗᵢ[ℂ] P.trivialNormalizedInductionSpace K :=
  have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  ((invContinuousToLp P K).comp (act P K hPK g)).extendOfIsometry
    (denseRange_invContinuousToLp P K) (norm_invContinuousToLp_act P K hG hPK g)

private theorem actLp_invContinuousToLp (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : invContinuousSubmodule P K) :
    actLp P K hG hPK g (invContinuousToLp P K f) = invContinuousToLp P K (act P K hPK g f) :=
  have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  LinearMap.extendOfIsometry_eq _ (denseRange_invContinuousToLp P K)
    (norm_invContinuousToLp_act P K hG hPK g) f

/-- **The unitary normalized induction `π` of the trivial character from `P` to `G`**, for
`G = P K` unimodular, realized on `L²(K)^{P ∩ K}`. On a continuous `(P ∩ K)`-invariant function `f`
it is given by `(π(g) f)(k) = δ_P(p)^{1/2} f(l)` for `k g = p l` with `p ∈ P` and `l ∈ K`
(`Subgroup.coeFn_trivialNormalizedInduction_apply_toLp`). -/
def trivialNormalizedInduction (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) :
    ContRepresentation ℂ G (P.trivialNormalizedInductionSpace K) where
  toMonoidHom :=
    { toFun g := (actLp P K hG hPK g).toContinuousLinearMap
      map_one' := by
        have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
        refine ContinuousLinearMap.ext <| congrFun <| (denseRange_invContinuousToLp P K).equalizer
          (by fun_prop) (by fun_prop) <| funext fun f ↦ ?_
        simp [actLp_invContinuousToLp, act_one]
      map_mul' g₁ g₂ := by
        have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
        refine ContinuousLinearMap.ext <| congrFun <| (denseRange_invContinuousToLp P K).equalizer
          (by fun_prop) (by fun_prop) <| funext fun f ↦ ?_
        simp [actLp_invContinuousToLp, act_mul] }

private theorem trivialNormalizedInduction_invContinuousToLp
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ) (g : G)
    (f : invContinuousSubmodule P K) :
    P.trivialNormalizedInduction K hG hPK g (invContinuousToLp P K f) =
      invContinuousToLp P K (act P K hPK g f) :=
  actLp_invContinuousToLp P K hG hPK g f

/-- The formula for `π(g)` on a continuous left `(P ∩ K)`-invariant function `f` on `K`: for almost
every `k ∈ K`, `(π(g) f)(k) = δ_P(p)^{1/2} f(l)` whenever `k g = p l` with `p ∈ P` and `l ∈ K`. -/
theorem coeFn_trivialNormalizedInduction_apply_toLp (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : C(↥K, ℂ))
    (hf : ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k) :
    ∀ᵐ (k : ↥K) ∂TauCeti.haarProb ↥K, ∀ (p : ↥P) (l : ↥K), (k : G) * g = (p : G) * l →
      (P.trivialNormalizedInduction K hG hPK g
          ⟨ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f,
            P.toLp_mem_trivialNormalizedInductionSpace K f hf⟩ : Lp ℂ 2 (TauCeti.haarProb ↥K)) k =
        (√(modularCharacter p : ℝ) : ℂ) * f l := by
  have h : (P.trivialNormalizedInduction K hG hPK g
      ⟨ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f,
        P.toLp_mem_trivialNormalizedInductionSpace K f hf⟩ : Lp ℂ 2 (TauCeti.haarProb ↥K)) =
      ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ (act P K hPK g ⟨f, hf⟩).val :=
    congrArg Subtype.val (trivialNormalizedInduction_invContinuousToLp P K hG hPK g ⟨f, hf⟩)
  rw [h]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb ↥K) (𝕜 := ℂ)
    (act P K hPK g ⟨f, hf⟩).val] with k hk p l hkl
  rw [hk, act_apply, hkl, extend_mul]

/-- `π` is unitary. -/
theorem isUnitary_trivialNormalizedInduction (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) :
    (P.trivialNormalizedInduction K hG hPK).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g ↦ (actLp P K hG hPK g).norm_map

/-- `π` is strongly continuous: every orbit map `g ↦ π(g) v` is continuous. -/
@[fun_prop]
theorem continuous_trivialNormalizedInduction_apply (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (v : P.trivialNormalizedInductionSpace K) :
    Continuous fun g : G ↦ P.trivialNormalizedInduction K hG hPK g v := by
  have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  refine (P.trivialNormalizedInduction K hG hPK).continuous_apply_of_dense
    (denseRange_invContinuousToLp P K) (forall_mem_range.mpr fun f ↦ ?_) v
  simp only [trivialNormalizedInduction_invContinuousToLp]
  let F : C(G × ↥K, ℂ) :=
    ⟨fun x ↦ extend P K f ((x.2 : G) * x.1), (continuous_extend P K hPK f).comp (by fun_prop)⟩
  exact continuous_induced_rng.mpr ((ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ).continuous.comp
    (ContinuousMap.curry F).continuous)

/-- `e_K` is fixed by `K`. -/
theorem trivialNormalizedInduction_apply_sphericalVector_of_mem
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ)
    {k : G} (hk : k ∈ K) :
    P.trivialNormalizedInduction K hG hPK k (P.trivialNormalizedInductionSphericalVector K) =
      P.trivialNormalizedInductionSphericalVector K := by
  rw [trivialNormalizedInductionSphericalVector, trivialNormalizedInduction_invContinuousToLp]
  congr 1
  ext l
  exact extend_coe P K _ (l * ⟨k, hk⟩)

/-- **Harish-Chandra's `Ξ` function is a matrix coefficient** ([BP15], §1.5, pp. 29–30):
`⟪e_K, π(g) e_K⟫_ℂ = Ξ(g)` for all `g ∈ G`. -/
theorem inner_trivialNormalizedInductionSphericalVector (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    ⟪P.trivialNormalizedInductionSphericalVector K,
      P.trivialNormalizedInduction K hG hPK g (P.trivialNormalizedInductionSphericalVector K)⟫_ℂ =
      P.harishChandraXi K g := by
  rw [trivialNormalizedInductionSphericalVector, trivialNormalizedInduction_invContinuousToLp,
    inner_invContinuousToLp, harishChandraXi_def, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  obtain ⟨p, hp, l, hl, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g))
  simp only [act_apply, ← h]
  rw [extend_mul P K _ ⟨p, hp⟩ ⟨l, hl⟩, P.harishChandraRho_mul K ⟨p, hp⟩ hl]
  simp [invOne]

end Representation

end Subgroup
