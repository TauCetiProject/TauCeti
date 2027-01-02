/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Evaluation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.LineReduction
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Surjective
import TauCeti.Geometry.Manifold.Complex.EulerClass
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ModelFiber
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Divisor.Degree
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Holomorphic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Orientation
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.ModelFiber
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Trivial.Index
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive

/-!
# The Riemann–Roch index formula on a Riemann surface

Let `M` be a compact connected Riemann surface, of any genus, and let `D` be a smooth real
Cauchy–Riemann operator on a smooth complex vector bundle `E → M` of complex rank `n`, realized as
`D : W^{1,p}(M, E) → Lᵖ(M, Λ^{0,1} ⊗ E)`, `1 < p < ∞`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL`). This file proves the Riemann–Roch formula
(McDuff–Salamon, Theorem C.1.10 (ii))

`ind D = n χ(M) + 2 c₁(E)[M]`,

on line bundles, `ind D = χ(M) + 2 d` for `d = c₁(L)[M]`
(`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_eulerChar_add_two_mul`), and on bundles of
every rank
(`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_finrank_mul_eulerChar_add_two_mul`). On the
sphere, `χ(M) = 2`, the line-bundle formula reads `ind D = 2 (d + 1)`. On the holomorphic tangent
bundle, `c₁(TM)[M] = χ(M)`
(`TauCeti.evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar`), so every operator
has index `χ(M) + 2 χ(M) = 3 χ(M)`. On the sphere this is `6`, and the operator is onto with a
kernel of real dimension `6`; for `χ(M) > 0` the operator `∂bar` on the tangent bundle is also
onto on smooth sections (`TauCeti.dbarSmoothL_tangentSpace_surjective_of_eulerChar_pos`).

The proof does not twist the operator at points. Call an integer `i` an index in degree `d` if some
smooth real Cauchy–Riemann operator on some smooth complex line bundle of degree `d` has index `i`.
The argument only uses five facts about these indices:

* **Additivity.** For line bundles `L` and `O`, the direct sum `L ⊕ O` has index `ind L + ind O`
  (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_prod_of_atlas`) and first Chern class
  `c₁(L) + c₁(O)` (`TauCeti.firstChernClass_prod_eq_add`). It splits off a trivial line,
  `L ⊕ O ≅ ℂ ⊕ L'` with `c₁(L') = c₁(L) + c₁(O)`, and its index is `ind ∂bar + ind L'`
  (`TauCeti.IsRealCauchyRiemannOperator.exists_lineSubbundle_index_sobolevL`), where
  `ind ∂bar = χ(M)` (`TauCeti.RiemannSurface.index_sobolevL_dbarFunction_eq_eulerChar`). So if `x`
  and `y` are indices in degrees `a` and `b`, then `x + y - χ(M)` is an index in degree `a + b`.
* **Two bounds.** An index in degree `d` is at most `2 max(d + 1, 0)`, by the zero count
  (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_le`), and it is nonnegative when
  `d + χ(M) > 0`, since the operator is then onto
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos`).
* **Parity.** Every index is even
  (`TauCeti.IsRealCauchyRiemannOperator.even_index_sobolevL`).
* **Existence.** Every Riemann surface carries the line bundles `𝒪(±y)` of degree `±1`
  (`TauCeti.divisorCore`, `TauCeti.evalFundamentalClass_complexEulerClass_divisorCore`), and every
  bundle carries a smooth real Cauchy–Riemann operator.
* **A holomorphic section.** The operator `∂bar` on `𝒪(y)` kills the canonical section of `𝒪(y)`,
  a nonzero holomorphic section vanishing only at `y` (`TauCeti.pointTwistSection`). When
  `1 + χ(M) > 0` it is onto, so its index, the dimension of its kernel, is positive.

From these, all indices in degree `d` are equal to `χ(M) + 2 d`. Additivity and existence give an
index in every degree. In degree `0`, adding an index `z` to itself `n` times gives the index
`z + n (z - χ(M))` in degree `0`, at most `2`, and adding it to an index in a large degree keeps it
nonnegative; so `z = χ(M)`. Then two indices of the same degree `d`, each added to an index in
degree `-d`, give `χ(M)` both times, so they agree, and the common index in degree `d` is
`χ(M) + d s` for the slope `s = ind 𝒪(y) - χ(M)`. The upper bound in large degrees gives `s ≤ 2`,
the upper bound in degree `-1` gives `s ≥ χ(M)`, and nonnegativity in degree `1 - χ(M)` gives
`s ≥ 1` when `χ(M) < 0`. When `χ(M) = 0`, that is on a torus, these bounds allow `s = 0`, and the
holomorphic section excludes it: `s` is then the index in degree `1`, which is positive. So `s ≥ 1`
in every case, and since `s` is even, `s = 2`.

The line `L'` of the splitting has model fibre `Fin 1 → ℂ`. Reading it with model fibre `ℂ`
changes neither its Euler class (`TauCeti.complexEulerClass_eq_of_fiberwise`) nor the index of its
operators (`TauCeti.IsRealCauchyRiemannOperator.`
`index_sobolevL_eq_of_continuousLinearMapAt_trivializationAt`).

The formula is what embedded curves in four-manifolds need. For the normal bundle `N` of an
embedded pseudoholomorphic curve `C` of any genus it gives the normal index
`χ(C) + 2 c₁(N)[C]`, which by the adjunction formula is `C · C - κ · C`. On the sphere, for
`c₁(N)[C] ≥ -1`, it supplies the hypothesis `2 (d + 1) ≤ ind D` of the automatic regularity
results of `TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Evaluation` and of the
incidence sign (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_one_of_le_index`).

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_eulerChar_add_two_mul`:
  `ind D = χ(M) + 2 c₁(L)[M]` on a line bundle `L`.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_finrank_mul_eulerChar_add_two_mul`:
  `ind D = rank E · χ(M) + 2 c₁(E)[M]` on a bundle `E` of any rank.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_tangentSpace_eq_three_mul_eulerChar`:
  `ind D = 3 χ(M)` on the holomorphic tangent bundle.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two`,
  `TauCeti.IsRealCauchyRiemannOperator.sobolevL_tangentSpace_surjective_of_eulerChar_pos` and
  `TauCeti.IsRealCauchyRiemannOperator.`
  `finrank_ker_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two`:
  on the tangent bundle of the sphere, `ind D = 6`, the cokernel vanishes and the kernel has
  dimension `6`.
* `TauCeti.exists_dbarSmoothL_tangentSpace_eq_zero_forall_apply_eq_of_eulerChar_eq_two` and
  `TauCeti.exists_dbarSmoothL_tangentSpace_eq_zero_apply_eq_of_eulerChar_eq_two`: on the sphere,
  the smooth vector fields `a` with `∂bar a = 0` take all values at any three points, in particular
  every value at every point.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 and its proof.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Topology
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold RealInnerProductSpace

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

/-! ### The arithmetic of the indices

Throughout, `S d i` says that `i` is the index of some operator on some line bundle of degree `d`,
and `χ` plays the role of `χ(M)`. -/

/-- **Degree zero.** If indices are additive up to `χ`, bounded above by `2 max(d + 1, 0)` and
nonnegative when `d + χ > 0`, and exist in every degree, then every index in degree `0` is `χ`:
adding an index `z` to itself `n` times gives the index `z + n (z - χ)` in degree `0`, at most
`2`, and adding that to an index in a large degree keeps it nonnegative. -/
private theorem eq_of_isIndex_zero (S : ℤ → ℤ → Prop) (χ : ℤ)
    (hadd : ∀ {a b x y}, S a x → S b y → S (a + b) (x + y - χ))
    (hle : ∀ {d i}, S d i → i ≤ 2 * (d + 1).toNat)
    (hnonneg : ∀ {d i}, S d i → 0 < d + χ → 0 ≤ i)
    (hex : ∀ k, ∃ j, S k j) {z : ℤ} (hz : S 0 z) : z = χ := by
  -- An integer `c` with `n c` bounded above for all `n : ℕ` is nonpositive.
  have hnonpos : ∀ {c e : ℤ}, (∀ n : ℕ, n * c ≤ e) → c ≤ 0 := fun {c e} h ↦ by
    by_contra hc
    have := h (e.toNat + 1)
    push_cast at this
    nlinarith [Int.self_le_toNat e]
  -- Adding `z` to itself `n` times.
  have iter : ∀ n : ℕ, S 0 ((n + 1) * z - n * χ) := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      convert hadd ih hz using 1
      · rw [add_zero]
      · push_cast
        ring
  obtain ⟨q, hq⟩ := hex (χ.natAbs + 1)
  apply le_antisymm
  · have : ∀ n : ℕ, n * (z - χ) ≤ 2 - z := fun n ↦ by
      have := hle (iter n)
      simp only [zero_add, Int.toNat_one, Nat.cast_one, mul_one] at this
      linarith
    linarith [hnonpos this]
  · have : ∀ n : ℕ, n * (χ - z) ≤ q + z - χ := fun n ↦ by
      have := hnonneg (hadd hq (iter n)) (by rw [add_zero]; omega)
      linarith
    linarith [hnonpos this]

/-- **Linearity.** Under the hypotheses of `eq_of_isIndex_zero`, if indices exist in degrees `1` and
`-1`, then there is a slope `s` such that `χ + k s` is an index in degree `k`, and the only one:
two indices of the same degree `k`, each added to an index in degree `-k`, give `χ` both times. -/
private theorem exists_isIndex_eq_add_mul (S : ℤ → ℤ → Prop) (χ : ℤ)
    (hadd : ∀ {a b x y}, S a x → S b y → S (a + b) (x + y - χ))
    (hle : ∀ {d i}, S d i → i ≤ 2 * (d + 1).toNat)
    (hnonneg : ∀ {d i}, S d i → 0 < d + χ → 0 ≤ i)
    (hpos : ∃ i, S 1 i) (hneg : ∃ i, S (-1) i) :
    ∃ s : ℤ, (∀ k, S k (χ + k * s)) ∧ ∀ {k i}, S k i → i = χ + k * s := by
  obtain ⟨α, hα⟩ := hpos
  obtain ⟨β, hβ⟩ := hneg
  -- There is an index in every degree.
  have hex : ∀ k : ℤ, ∃ j, S k j := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨_, by simpa using hadd hα hβ⟩
    | succ k ih => obtain ⟨j, hj⟩ := ih; exact ⟨_, hadd hj hα⟩
    | pred k ih => obtain ⟨j, hj⟩ := ih; exact ⟨_, by simpa [sub_eq_add_neg] using hadd hj hβ⟩
  have hzero : ∀ {z}, S 0 z → z = χ := eq_of_isIndex_zero S χ hadd hle hnonneg hex
  have hβ' : β = χ - (α - χ) := by have := hzero (by simpa using hadd hα hβ); linarith
  have hlin : ∀ k : ℤ, S k (χ + k * (α - χ)) := by
    intro k
    induction k using Int.induction_on with
    | zero => obtain ⟨j, hj⟩ := hex 0; simpa [hzero hj] using hj
    | succ k ih => convert hadd ih hα using 1; ring
    | pred k ih => convert hadd ih hβ using 1 <;> [ring; (rw [hβ']; ring)]
  refine ⟨α - χ, hlin, fun {k i} h ↦ ?_⟩
  obtain ⟨y, hy⟩ := hex (-k)
  have h₁ := hzero (by simpa using hadd h hy)
  have h₂ := hzero (by simpa using hadd (hlin k) hy)
  linarith

/-- **The index arithmetic.** If indices are additive up to `χ`, bounded above by
`2 max(d + 1, 0)`, nonnegative when `d + χ > 0` and even, and indices exist in degrees `1` and
`-1`, the one in degree `1` positive when `1 + χ > 0`, then every index in degree `d` is
`χ + 2 d`. The index in degree `k` is `χ + k s` (`exists_isIndex_eq_add_mul`); the upper bound in
large degrees gives `s ≤ 2`, the upper bound in degree `-1` gives `s ≥ χ`, nonnegativity in degree
`1 - χ` gives `s ≥ 1` when `χ < 0`, positivity in degree `1` gives `s ≥ 1` when `χ = 0`, and `s`
is even. -/
private theorem eq_add_two_mul_of_isIndex (S : ℤ → ℤ → Prop) (χ : ℤ)
    (hadd : ∀ {a b x y}, S a x → S b y → S (a + b) (x + y - χ))
    (hle : ∀ {d i}, S d i → i ≤ 2 * (d + 1).toNat)
    (hnonneg : ∀ {d i}, S d i → 0 < d + χ → 0 ≤ i)
    (heven : ∀ {d i}, S d i → Even i)
    (hpos : ∃ i, S 1 i ∧ (0 < 1 + χ → 0 < i)) (hneg : ∃ i, S (-1) i)
    {d i : ℤ} (h : S d i) : i = χ + 2 * d := by
  obtain ⟨α, hα, hα_pos⟩ := hpos
  obtain ⟨s, hlin, huniq⟩ := exists_isIndex_eq_add_mul S χ hadd hle hnonneg ⟨α, hα⟩ hneg
  rw [huniq h]
  have hs_even : Even s := by
    obtain ⟨r, hr⟩ := heven (hlin 0)
    obtain ⟨r', hr'⟩ := heven (hlin 1)
    exact ⟨r' - r, by linarith⟩
  have hs_ge : χ ≤ s := by
    have := hle (hlin (-1))
    simp only [neg_add_cancel, Int.toNat_zero, Nat.cast_zero, mul_zero] at this
    linarith
  have hs_le : s ≤ 2 := by
    by_contra hs
    have := hle (hlin (χ.natAbs + 3))
    rw [show ((χ.natAbs : ℤ) + 3 + 1).toNat = χ.natAbs + 4 by omega] at this
    push_cast at this
    nlinarith [Int.natCast_natAbs χ, neg_abs_le χ]
  have hs_pos : 0 < s := by
    rcases lt_trichotomy χ 0 with hlt | rfl | hgt
    · by_contra hs
      have := hnonneg (hlin (1 - χ)) (by omega)
      nlinarith
    · simpa [huniq hα] using hα_pos
    · omega
  obtain ⟨r, hr⟩ := hs_even
  rw [show s = 2 by omega]
  ring

/-! ### Indices of operators on line bundles -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  [CompactSpace M] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (M p) in
/-- Some smooth real Cauchy–Riemann operator on some smooth complex line bundle of degree `d` over
`M` has a realization `W^{1,p} → Lᵖ` of index `i`. -/
private def IsLineIndex (d i : ℤ) : Prop :=
  ∃ (L : M → Type) (_ : TopologicalSpace (TotalSpace ℂ L)) (_ : ∀ x, AddCommGroup (L x))
    (_ : ∀ x, Module ℝ (L x)) (_ : ∀ x, Module ℂ (L x)) (_ : ∀ x, IsScalarTower ℝ ℂ (L x))
    (_ : ∀ x, TopologicalSpace (L x)) (_ : ∀ x, IsTopologicalAddGroup (L x))
    (_ : ∀ x, ContinuousSMul ℝ (L x)) (_ : ∀ x, ContinuousSMul ℂ (L x)) (_ : FiberBundle ℂ L)
    (_ : VectorBundle ℂ ℂ L) (_ : VectorBundle ℝ ℂ L) (_ : ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ))
    (A : FiniteBundleAtlas ℂ M ℂ L)
    (D : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x)
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ),
    ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down = d ∧
    (hD.sobolevL A hDs volume p).index = i


/-- A line bundle with model fibre `Fin 1 → ℂ`, such as a line subbundle, gives indices in its
degree: read with model fibre `ℂ`, it has the same Euler class, and its operators have the same
indices. -/
private theorem isLineIndex_of_fin_one {W : M → Type}
    [TopologicalSpace (TotalSpace (Fin 1 → ℂ) W)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [∀ x, ContinuousSMul ℂ (W x)] [FiberBundle (Fin 1 → ℂ) W] [VectorBundle ℂ (Fin 1 → ℂ) W]
    [VectorBundle ℝ (Fin 1 → ℂ) W] [ContMDiffVectorBundle ∞ (Fin 1 → ℂ) W 𝓘(ℝ, ℂ)]
    (C : FiniteBundleAtlas ℂ M (Fin 1 → ℂ) W)
    {DW : (Π x : M, W x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}
    (hDW : IsRealCauchyRiemannOperator (Fin 1 → ℂ) (ofComplexManifold ℂ M) DW)
    (hDWs : ContMDiffCovariantDerivativeOn (Fin 1 → ℂ) ∞ DW univ) {d : ℤ} (hp_top : p ≠ ⊤)
    (hd : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (lineFirstChernClass (Fin 1 → ℂ) W (Module.finrank_fin_fun ℂ))).down = d) :
    IsLineIndex M p d (hDW.sobolevL C hDWs volume p).index := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ
  let : TopologicalSpace (TotalSpace ℂ W) := totalSpaceModelFiberInduced (Fin 1 → ℂ) ℂ W
  have hi := isInducing_totalSpaceModelFiberInduced (Fin 1 → ℂ) ℂ W
  let : FiberBundle ℂ W := FiberBundle.ofModelFiberHomeomorph (Fin 1 → ℂ) e.toHomeomorph hi
  have : VectorBundle ℝ ℂ W := VectorBundle.ofModelFiberContinuousLinearEquiv (Fin 1 → ℂ) e hi
  have : VectorBundle ℂ ℂ W := VectorBundle.ofModelFiberContinuousLinearEquiv
    (Fin 1 → ℂ) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ) hi
  have : ContMDiffVectorBundle ∞ ℂ W 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.ofModelFiberContinuousLinearEquiv e hi
  have hDW' := hDW.ofModelFiberContinuousLinearEquiv e hi
  have hDWs' := hDWs.ofModelFiberContinuousLinearEquiv e hi DW
  obtain ⟨A'⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ) (V := W)
  rw [← index_sobolevL_eq_of_continuousLinearMapAt_trivializationAt hDW hDWs hDW' hDWs' volume
    (e : (Fin 1 → ℂ) →L[ℝ] ℂ)
    (fun x₀ x _ ↦
      FiberBundle.trivializationAt_ofModelFiberContinuousLinearEquiv_continuousLinearMapAt
        (Fin 1 → ℂ) e hi x₀ x) C A' hp_top]
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, A', DW, hDW', hDWs', ?_, rfl⟩
  rwa [complexEulerClass_eq_of_fiberwise (Module.finrank_fin_fun ℂ (n := 1)) (finrank_self ℂ)
    (φ := fun b ↦ ContinuousLinearEquiv.refl ℂ (W b))
    ((totalSpaceModelFiberHomeomorph (Fin 1 → ℂ) W hi).continuous.congr fun v ↦ by simp),
    ← lineFirstChernClass_def]

variable [ConnectedSpace M]

section Split

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealRiemannRochSplit : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instFiniteDimensionalComplexRiemannRochSplit : FiniteDimensional ℂ F :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ F

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

/-- **Splitting off trivial lines.** A bundle `E` of complex rank `n + 1` splits as `ℂⁿ ⊕ L'` with
`L'` a line of the same first Chern class
(`TauCeti.IsRealCauchyRiemannOperator.exists_lineSubbundle_index_sobolevL`), and `∂bar` has index
`χ(M)` on each trivial line; so the index of an operator on `E` is `n χ(M)` plus an index in
degree `c₁(E)[M]`. -/
private theorem exists_isLineIndex_index_sobolevL_eq {n : ℕ} (hn : finrank ℂ F = n + 1)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ i, IsLineIndex M p ((complexHomologicalOrientation M).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (firstChernClass F V)).down i ∧
      (hD.sobolevL A hDs volume p).index = n * eulerChar M + i := by
  obtain ⟨L', hL', hc, D', hD', hD's, hind⟩ :=
    exists_lineSubbundle_index_sobolevL hn A hD hDs hp hp_top
  let := subbundleTopology F (F' := Fin 1 → ℂ) L'
  let := hL'.fiberBundle
  let := hL'.vectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) fun x ↦ L' x
  let := hL'.contMDiffVectorBundle
  let := VectorBundle.continuousSMul ℝ (Fin 1 → ℂ) fun x ↦ L' x
  let := VectorBundle.continuousSMul ℂ (Fin 1 → ℂ) fun x ↦ L' x
  obtain ⟨B₀⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ) (V := Trivial M ℂ)
  obtain ⟨C⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := Fin 1 → ℂ) (V := fun x ↦ L' x)
  refine ⟨_, isLineIndex_of_fin_one C hD' hD's hp_top (by rw [hc]), ?_⟩
  rw [hind B₀ C, RiemannSurface.index_sobolevL_dbarFunction_eq_eulerChar B₀ hp hp_top]

end Split

/-- **Additivity.** If `x` and `y` are indices in degrees `a` and `b`, then `x + y - χ(M)` is an
index in degree `a + b`: the direct sum of the two lines has index `x + y`, and it splits as
`ℂ ⊕ L'` with `L'` a line of degree `a + b` and `∂bar` of index `χ(M)` on the trivial line. -/
private theorem IsLineIndex.add {a b x y : ℤ} (hx : IsLineIndex M p a x)
    (hy : IsLineIndex M p b y) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    IsLineIndex M p (a + b) (x + y - eulerChar M) := by
  obtain ⟨L, _, _, _, _, _, _, _, _, _, _, _, _, _, A, D, hD, hDs, ha, rfl⟩ := hx
  obtain ⟨O, _, _, _, _, _, _, _, _, _, _, _, _, _, AO, DO, hDO, hDOs, hb, rfl⟩ := hy
  obtain ⟨B⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ × ℂ) (V := L ×ᵇ O)
  obtain ⟨i, hi, hsum⟩ := exists_isLineIndex_index_sobolevL_eq B (hD.prod hDO)
    (hDs.sectionProdMap hDOs) (n := 1) (by simp) hp hp_top
  rw [index_sobolevL_prod_of_atlas hD hDO hDs hDOs p A AO B hp hp_top, Nat.cast_one,
    one_mul] at hsum
  convert hi using 1
  · -- The direct sum has degree `c₁(L ⊕ O)[M] = c₁(L)[M] + c₁(O)[M] = a + b`.
    simp [firstChernClass_prod_eq_add, firstChernClass_eq_lineFirstChernClass (finrank_self ℂ),
      lineFirstChernClass_def, ha, hb]
  · linarith

/-- **The upper bound.** An index in degree `d` is at most `2 max(d + 1, 0)`. -/
private theorem IsLineIndex.le_two_mul {d i : ℤ} (h : IsLineIndex M p d i) (hp : 1 < p) :
    i ≤ 2 * (d + 1).toNat := by
  obtain ⟨L, _, _, _, _, _, _, _, _, _, _, _, _, _, A, D, hD, hDs, hd, rfl⟩ := h
  exact index_sobolevL_le A hD hDs hd hp

/-- **Nonnegativity.** An index in degree `d` with `d + χ(M) > 0` is nonnegative, since the
operator is onto. -/
private theorem IsLineIndex.nonneg {d i : ℤ} (h : IsLineIndex M p d i) (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hd : 0 < d + eulerChar M) : 0 ≤ i := by
  obtain ⟨L, _, _, _, _, _, _, _, _, _, _, _, _, _, A, D, hD, hDs, rfl, rfl⟩ := h
  rw [ContinuousLinearMap.index_of_surjective (hD.sobolevL A hDs volume p)
    (sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos A hD hDs hp hp_top hd)]
  exact Int.natCast_nonneg _

omit [ConnectedSpace M] in
/-- **Parity.** Every index is even. -/
private theorem IsLineIndex.even {d i : ℤ} (h : IsLineIndex M p d i) (hp : 1 < p)
    (hp_top : p ≠ ⊤) : Even i := by
  obtain ⟨L, _, _, _, _, _, _, _, _, _, _, _, _, _, A, D, hD, hDs, -, rfl⟩ := h
  exact even_index_sobolevL A hD hDs hp hp_top

/-! ### Line bundles -/

section Line

variable {L : M → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [∀ x, ContinuousSMul ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealRiemannRochLine : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

variable [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ L)
  {D : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)

omit [ConnectedSpace M] in
include hD hDs in
/-- The index of an operator on a line bundle of degree `d` is an index in degree `d`. -/
private theorem isLineIndex_index_sobolevL {d : ℤ}
    (hd : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down = d) :
    IsLineIndex M p d (hD.sobolevL A hDs volume p).index :=
  ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, A, D, hD, hDs, hd, rfl⟩

omit [ConnectedSpace M] in
/-- **Existence.** The line bundle `𝒪(±y)` of a signed point gives an index in its degree `±1`. -/
private theorem exists_isLineIndex_divisorDegree (y : M) (b : Bool) :
    ∃ i, IsLineIndex M p (divisorDegree [(y, b)]) i := by
  have : VectorBundle ℝ ℂ (divisorCore [(y, b)]).Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ _
  obtain ⟨AO⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ)
    (V := (divisorCore [(y, b)]).Fiber)
  obtain ⟨DO, hDO, hDOs⟩ := exists_isRealCauchyRiemannOperator_contMDiffCovariantDerivativeOn
    (ofComplexManifold ℂ M) (F := ℂ) (V := (divisorCore [(y, b)]).Fiber) (n := ⊤) (k := ∞)
    (by simp)
  exact ⟨_, isLineIndex_index_sobolevL AO hDO hDOs
    (evalFundamentalClass_complexEulerClass_divisorCore [(y, b)])⟩

/-- **A positive index in degree one.** The operator `∂bar` on the line bundle `𝒪(y)`, which has
degree `1`, kills the canonical section of `𝒪(y)`. If `1 + χ(M) > 0` it is onto, so its index is
the dimension of its kernel, which is positive. -/
private theorem exists_isLineIndex_one (y : M) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ i, IsLineIndex M p 1 i ∧ (0 < 1 + eulerChar M → 0 < i) := by
  let : VectorBundle ℝ ℂ (pointTwistCore ℂ (Trivial M ℂ) y).Fiber :=
    VectorBundle.restrictScalars ℝ ℂ ℂ _
  -- Found once here, since repeating this instance search below is slow.
  have : ContMDiffVectorBundle ∞ ℂ (pointTwistCore ℂ (Trivial M ℂ) y).Fiber 𝓘(ℝ, ℂ) :=
    inferInstance
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ)
    (V := (pointTwistCore ℂ (Trivial M ℂ) y).Fiber)
  have hdeg := evalFundamentalClass_complexEulerClass_pointTwist_trivial y
  have hD := isRealCauchyRiemannOperator_dbarSection (E := ℂ) (M := M) (F := ℂ)
    (V := (pointTwistCore ℂ (Trivial M ℂ) y).Fiber)
  have hDs := contMDiffCovariantDerivativeOn_dbarSection (E := ℂ) (M := M) (F := ℂ)
    (V := (pointTwistCore ℂ (Trivial M ℂ) y).Fiber) (n := ∞) (k := ∞) (by simp) le_rfl
  refine ⟨_, isLineIndex_index_sobolevL A hD hDs hdeg, fun hpos ↦ ?_⟩
  rw [ContinuousLinearMap.index_of_surjective (hD.sobolevL A hDs volume p)
    (sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos A hD hDs hp hp_top
      (by rwa [hdeg])), Int.natCast_pos]
  have := finiteDimensional_ker_sobolevL A hD hDs hp hp_top
  -- The Sobolev section of the canonical section is a nonzero element of the kernel.
  have hσ : MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ))
      (fun z ↦ TotalSpace.mk' ℂ z (pointTwistSection y z)) :=
    (contMDiff_pointTwistSection (n := ∞) y).mdifferentiable (by simp)
  refine Submodule.one_le_finrank_iff.2 fun h ↦ ?_
  have h0 := SobolevSection.ofContMDiffSection_injective A volume p 1
    (((Submodule.eq_bot_iff _).1 h _
      (sobolevL_dbarSection_ofContMDiffSection_eq_zero A hσ)).trans (map_zero _).symm)
  exact pointTwistSection_ne_zero y (congrArg (⇑) h0)

/-- **Every index in degree `d` is `χ(M) + 2 d`.** -/
private theorem IsLineIndex.eq (hp : 1 < p) (hp_top : p ≠ ⊤) {d i : ℤ}
    (h : IsLineIndex M p d i) : i = eulerChar M + 2 * d := by
  obtain ⟨y⟩ : Nonempty M := inferInstance
  refine eq_add_two_mul_of_isIndex (IsLineIndex M p) (eulerChar M)
    (fun hx hy ↦ hx.add hy hp hp_top) (fun h ↦ h.le_two_mul hp) (fun h ↦ h.nonneg hp hp_top)
    (fun h ↦ h.even hp hp_top) (exists_isLineIndex_one y hp hp_top) ?_ h
  simpa using exists_isLineIndex_divisorDegree (p := p) y false

include hD hDs in
/-- **The Riemann–Roch formula for line bundles** (McDuff–Salamon, Theorem C.1.10 (ii)). On a
compact connected Riemann surface `M`, the realization
`D : W^{1,p}(M, L) → Lᵖ(M, Λ^{0,1} ⊗ L)`, `1 < p < ∞`, of a smooth real Cauchy–Riemann operator on
a complex line bundle `L` of degree `d = c₁(L)[M]` has index `χ(M) + 2 d`. -/
theorem index_sobolevL_eq_eulerChar_add_two_mul (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℤ}
    (hd : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down = d) :
    (hD.sobolevL A hDs volume p).index = eulerChar M + 2 * d :=
  (isLineIndex_index_sobolevL A hD hDs hd).eq hp hp_top

end Line

/-! ### Bundles of any rank -/

section Rank

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealRiemannRochRank : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instFiniteDimensionalComplexRiemannRochRank : FiniteDimensional ℂ F :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ F

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

include hD hDs in
/-- **The Riemann–Roch formula** (McDuff–Salamon, Theorem C.1.10 (ii)). On a compact connected
Riemann surface `M`, the realization `D : W^{1,p}(M, E) → Lᵖ(M, Λ^{0,1} ⊗ E)`,
`1 < p < ∞`, of a smooth real Cauchy–Riemann operator on a complex vector bundle `E` of complex
rank `n` has index `n χ(M) + 2 c₁(E)[M]`. For `n = 0` both sides are zero. For `n ≥ 1` the bundle
splits as `ℂⁿ⁻¹ ⊕ L'` with `L'` a line of the same first Chern class
(`TauCeti.IsRealCauchyRiemannOperator.exists_lineSubbundle_index_sobolevL`). -/
theorem index_sobolevL_eq_finrank_mul_eulerChar_add_two_mul (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.sobolevL A hDs volume p).index = finrank ℂ F * eulerChar M +
      2 * ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M) (firstChernClass F V)).down := by
  by_cases h0 : finrank ℂ F = 0
  · rw [index_sobolevL_eq_zero_of_finrank_eq_zero A hD hDs volume p h0,
      firstChernClass_eq_zero_of_finrank_eq_zero h0, h0]
    simp
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨i, hi, hind⟩ := exists_isLineIndex_index_sobolevL_eq A hD hDs hn hp hp_top
  rw [hind, hi.eq hp hp_top, hn]
  push_cast
  ring

end Rank

/-! ### The tangent bundle -/

section Tangent

local instance instVectorBundleRealRiemannRochTangent :
    VectorBundle ℝ ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

variable (A : FiniteBundleAtlas ℂ M ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type))
  {D : (Π x : M, TangentSpace 𝓘(ℂ, ℂ) x) →
    Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℂ, ℂ) x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)

include hD hDs in
/-- **The index on the tangent bundle.** On a compact connected Riemann surface `M`, the
realization `D : W^{1,p}(M, TM) → Lᵖ(M, Λ^{0,1} ⊗ TM)`, `1 < p < ∞`, of a smooth real
Cauchy–Riemann operator on the holomorphic tangent bundle has index
`χ(M) + 2 c₁(TM)[M] = 3 χ(M)`, since `c₁(TM)[M] = χ(M)`. In genus `g` this is `6 - 6 g`. -/
theorem index_sobolevL_tangentSpace_eq_three_mul_eulerChar (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.sobolevL A hDs volume p).index = 3 * eulerChar M := by
  rw [index_sobolevL_eq_eulerChar_add_two_mul A hD hDs hp hp_top
    evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar]
  ring

include hD hDs in
/-- **The index on the tangent bundle of the sphere.** On a compact connected Riemann surface `M`
with `χ(M) = 2`, the realization `D : W^{1,p}(M, TM) → Lᵖ(M, Λ^{0,1} ⊗ TM)`, `1 < p < ∞`, of a
smooth real Cauchy–Riemann operator on the holomorphic tangent bundle has index
`χ(M) + 2 c₁(TM)[M] = 2 + 2 · 2 = 6`, since `c₁(TM)[M] = χ(M)`. -/
theorem index_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two (hχ : eulerChar M = 2)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.sobolevL A hDs volume p).index = 6 := by
  rw [index_sobolevL_tangentSpace_eq_three_mul_eulerChar A hD hDs hp hp_top, hχ]
  norm_num

include hD hDs in
/-- **The cokernel on the tangent bundle vanishes.** On a compact connected Riemann surface `M`
with `χ(M) > 0`, the realization `D : W^{1,p}(M, TM) → Lᵖ(M, Λ^{0,1} ⊗ TM)`, `1 < p < ∞`, of a
smooth real Cauchy–Riemann operator on the holomorphic tangent bundle is onto, since
`c₁(TM)[M] + χ(M) = 2 χ(M) > 0`. -/
theorem sobolevL_tangentSpace_surjective_of_eulerChar_pos (hχ : 0 < eulerChar M) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Function.Surjective (hD.sobolevL A hDs volume p) :=
  sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos A hD hDs hp hp_top
    (by rw [evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar]; omega)

include hD hDs in
/-- **The kernel on the tangent bundle of the sphere.** On a compact connected Riemann surface `M`
with `χ(M) = 2`, the kernel of the realization `D : W^{1,p}(M, TM) → Lᵖ(M, Λ^{0,1} ⊗ TM)`,
`1 < p < ∞`, of a smooth real Cauchy–Riemann operator on the holomorphic tangent bundle has real
dimension `6`: its index is `6` and its cokernel vanishes. -/
theorem finrank_ker_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two (hχ : eulerChar M = 2)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    finrank ℝ (hD.sobolevL A hDs volume p).ker = 6 :=
  (ContinuousLinearMap.finrank_ker_eq_iff_index_eq (hD.sobolevL A hDs volume p)
    (sobolevL_tangentSpace_surjective_of_eulerChar_pos A hD hDs (by omega) hp hp_top)).2 <| by
      exact_mod_cast index_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two A hD hDs hχ hp hp_top

/-- **`∂bar` on the tangent bundle is onto on smooth sections.** On a compact connected Riemann
surface `M` with `χ(M) > 0`, every smooth `(0,1)`-form with values in the holomorphic tangent bundle
is `∂bar a` for a smooth vector field `a`. -/
theorem _root_.TauCeti.dbarSmoothL_tangentSpace_surjective_of_eulerChar_pos
    (hχ : 0 < eulerChar M) :
    Function.Surjective (dbarSmoothL ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type)) := by
  have : ContMDiffVectorBundle ∞ ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ (𝕜' := ℂ) inferInstance
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ)
    (V := (TangentSpace 𝓘(ℂ, ℂ) : M → Type))
  rw [dbarSmoothL_def, IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective A _ _
    (p := 2) (by norm_num) (by norm_num)]
  exact IsRealCauchyRiemannOperator.sobolevL_tangentSpace_surjective_of_eulerChar_pos A _ _ hχ
    (by norm_num) (by norm_num)

/-- **Holomorphic vector fields on the sphere with prescribed values.** On a compact connected
Riemann surface `M` with `χ(M) = 2`, tangent vectors `v i` at at most three distinct points `x i`
are the values at these points of a smooth vector field `a` with `∂bar a = 0`. -/
theorem _root_.TauCeti.exists_dbarSmoothL_tangentSpace_eq_zero_forall_apply_eq_of_eulerChar_eq_two
    (hχ : eulerChar M = 2) {ι : Type*} [Finite ι] {x : ι → M} (hx : Function.Injective x)
    (hι : Nat.card ι ≤ 3) (v : Π i, TangentSpace 𝓘(ℂ, ℂ) (x i)) :
    ∃ a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℂ, ℂ) : M → Type)⟯,
      dbarSmoothL ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) a = 0 ∧ ∀ i, a (x i) = v i := by
  have : ContMDiffVectorBundle ∞ ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ (𝕜' := ℂ) inferInstance
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ)
    (V := (TangentSpace 𝓘(ℂ, ℂ) : M → Type))
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hd := contMDiffCovariantDerivativeOn_dbarSection (E := ℂ) (F := ℂ) (n := ∞)
    (V := (TangentSpace 𝓘(ℂ, ℂ) : M → Type)) (by simp) le_rfl
  have hind := index_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two A
    isRealCauchyRiemannOperator_dbarSection hd hχ (p := 2) (by norm_num) (by norm_num)
  obtain ⟨s, hs, hs0, hsx⟩ := exists_contMDiff_forall_apply_eq_of_le_index A
    isRealCauchyRiemannOperator_dbarSection hd (p := 2)
    evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar (by norm_num) hx
    (by rw [hχ]; exact_mod_cast hι) (by rw [hind, hχ]; norm_num) v
  exact ⟨⟨s, hs⟩, Subtype.ext (ContMDiffSection.ext fun x ↦
    (ContMDiffSection.dbarSmoothL_apply _ x).trans (hs0 x)), hsx⟩

/-- **Holomorphic vector fields on the sphere with a prescribed value.** On a compact connected
Riemann surface `M` with `χ(M) = 2`, every tangent vector `v` at a point `y` is the value at `y` of
a smooth vector field `a` with `∂bar a = 0`. -/
theorem _root_.TauCeti.exists_dbarSmoothL_tangentSpace_eq_zero_apply_eq_of_eulerChar_eq_two
    (hχ : eulerChar M = 2) (y : M) (v : TangentSpace 𝓘(ℂ, ℂ) y) :
    ∃ a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℂ, ℂ) : M → Type)⟯,
      dbarSmoothL ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) a = 0 ∧ a y = v := by
  obtain ⟨a, ha, hav⟩ :=
    exists_dbarSmoothL_tangentSpace_eq_zero_forall_apply_eq_of_eulerChar_eq_two hχ
      (x := fun _ : Unit ↦ y) (Function.injective_of_subsingleton _)
      (by rw [Nat.card_unique]; norm_num) fun _ ↦ v
  exact ⟨a, ha, hav ()⟩

end Tangent

end IsRealCauchyRiemannOperator

end TauCeti
