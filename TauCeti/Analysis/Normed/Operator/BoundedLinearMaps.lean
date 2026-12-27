/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Bounded bilinear maps and bounded scalar actions over a normed ring

Over a seminormed commutative ring `R`, which need not be a field, an `R`-bilinear map `β` with
`‖β x y‖ ≤ C * ‖x‖ * ‖y‖` is jointly continuous (`LinearMap.continuous₂_of_bound`), and so is a
scalar action with `‖r • m‖ ≤ C * ‖r‖ * ‖m‖` (`TauCeti.continuousSMul_of_norm_smul_le`).
For an `R`-algebra `S`, a bound on the action makes the structure map bounded
(`TauCeti.exists_norm_algebraMap_le_of_norm_smul_le`), and conversely a bound on the structure map
makes the action bounded (`TauCeti.exists_norm_smul_le_of_norm_algebraMap_le`).
A bounded scalar action on the target that commutes with its base field induces a bounded
action on continuous semilinear maps (`ContinuousLinearMap.instIsBoundedSMul`).
The evaluation action of bounded operators on a seminormed space is bounded
(`ContinuousLinearMap.isBoundedSMul_apply`) and hence jointly continuous
(`IsBoundedSMul.continuousSMul`), as is every submonoid such as the unitary group.

A fibrewise linear change of coordinates `(x, v) ↦ (x, e x v)`, with `e` continuous at `a`, tends
to `(a, 0)` at `(a, 0)` (`ContinuousAt.tendsto_prodMk_clm_apply`). Along a bounded family of
vectors, operators whose difference tends to zero in norm have the same limits of evaluations
(`ContinuousLinearMap.tendsto_apply_of_tendsto_norm_sub`). Operators into a product converge when
their two components do (`Filter.Tendsto.clm_prod`).

Bounded operators act jointly continuously on their domain for the operator norm topology
(`IsBoundedSMul.continuousSMul`), and so does every submonoid of them, such as a
unitary group.
-/

public section

open Filter Topology
open scoped NNReal

variable {R : Type*} [SeminormedCommRing R]

/-- An `R`-bilinear map bounded by `C * ‖x‖ * ‖y‖` is jointly continuous. -/
theorem LinearMap.continuous₂_of_bound {X Y Z : Type*} [SeminormedAddCommGroup X]
    [Module R X] [SeminormedAddCommGroup Y] [Module R Y] [SeminormedAddCommGroup Z] [Module R Z]
    (β : X →ₗ[R] Y →ₗ[R] Z) (C : ℝ) (hβ : ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) :
    Continuous fun p : X × Y ↦ β p.1 p.2 :=
  IsBoundedBilinearMap.continuous (𝕜 := R)
    { add_left := fun x₁ x₂ y ↦ by simp
      smul_left := fun c x y ↦ by simp
      add_right := fun x y₁ y₂ ↦ by simp
      smul_right := fun c x y ↦ by simp
      bound := ⟨max C 1, by positivity, fun x y ↦
        (hβ x y).trans (by gcongr; exact le_max_left _ _)⟩ }

/-- A scalar action bounded by `C * ‖r‖ * ‖m‖` is continuous. -/
theorem TauCeti.continuousSMul_of_norm_smul_le {M : Type*} [SeminormedAddCommGroup M]
    [Module R M]
    (h : ∃ C : ℝ≥0, ∀ (r : R) (m : M), ‖r • m‖ ≤ C * ‖r‖ * ‖m‖) : ContinuousSMul R M :=
  h.elim fun C hC ↦ ⟨(LinearMap.lsmul R M).continuous₂_of_bound C hC⟩

/-- A bounded scalar action on the target that commutes with its base field induces a
bounded action on continuous semilinear maps for the operator norm. -/
instance ContinuousLinearMap.instIsBoundedSMul {𝕜 𝕜₂ R E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] [Zero R] [PseudoMetricSpace R] [DistribSMul R F]
    [IsBoundedSMul R F] [SMulCommClass 𝕜₂ R F] : IsBoundedSMul R (E →SL[σ] F) where
  dist_smul_pair' r f g := by
    rw [dist_eq_norm, dist_eq_norm f g]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [sub_apply, smul_apply, smul_apply, ← dist_eq_norm, mul_assoc]
    grw [dist_smul_pair, dist_eq_norm (f x), ← sub_apply, (f - g).le_opNorm]
  dist_pair_smul' r s f := by
    rw [dist_eq_norm, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [sub_apply, smul_apply, smul_apply, ← dist_eq_norm, mul_assoc]
    grw [dist_pair_smul, dist_zero_right, f.le_opNorm]

/-- The action of bounded operators on a seminormed space by evaluation is bounded:
`‖f v‖ ≤ ‖f‖ * ‖v‖`. In particular it is jointly continuous, and so are the actions of the units
and of submonoids such as the unitary group. -/
instance ContinuousLinearMap.isBoundedSMul_apply {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] : IsBoundedSMul (V →L[𝕜] V) V :=
  .of_norm_smul_le ContinuousLinearMap.le_opNorm

/-- If the action of `R` on an `R`-algebra `S` is bounded, `‖r • s‖ ≤ C * ‖r‖ * ‖s‖`, then so is
the structure map: `‖algebraMap R S r‖ ≤ C * ‖1‖ * ‖r‖`. -/
theorem TauCeti.exists_norm_algebraMap_le_of_norm_smul_le {S : Type*} [SeminormedRing S]
    [Algebra R S] (h : ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖) :
    ∃ C : ℝ≥0, ∀ r : R, ‖algebraMap R S r‖ ≤ C * ‖r‖ :=
  h.elim fun C hC ↦ ⟨C * ‖(1 : S)‖₊, fun r ↦ by
    simpa [Algebra.algebraMap_eq_smul_one, mul_right_comm] using hC r 1⟩

/-- If the structure map of an `R`-algebra `S` is bounded, `‖algebraMap R S r‖ ≤ C * ‖r‖`, then
so is the scalar action: `‖r • s‖ ≤ C * ‖r‖ * ‖s‖`. -/
theorem TauCeti.exists_norm_smul_le_of_norm_algebraMap_le {S : Type*} [SeminormedRing S]
    [Algebra R S] (h : ∃ C : ℝ≥0, ∀ r : R, ‖algebraMap R S r‖ ≤ C * ‖r‖) :
    ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖ :=
  h.imp fun C hC r s ↦ by
    rw [Algebra.smul_def]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC r) (norm_nonneg s))

/-- A fibrewise linear change of coordinates `(x, v) ↦ (x, e x v)`, with `e` continuous at `a`,
tends to `(a, 0)` at `(a, 0)`. -/
theorem ContinuousAt.tendsto_prodMk_clm_apply {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace X] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {e : X → E →L[𝕜] F} {a : X} (he : ContinuousAt e a) :
    Tendsto (fun z : X × E ↦ (z.1, e z.1 z.2)) (𝓝 (a, 0)) (𝓝 (a, 0)) := by
  have h : ContinuousAt (fun z : X × E ↦ e z.1 z.2) (a, 0) :=
    (he.comp (f := Prod.fst) (x := (a, (0 : E))) continuousAt_fst).clm_apply continuousAt_snd
  simpa using continuousAt_fst.tendsto.prodMk_nhds h.tendsto

/-- If `‖D i - T i‖ → 0` and the vectors `a i` are eventually bounded, then `D i (a i)` tends to
every limit of `T i (a i)`. Neither family of operators need converge or be bounded. -/
theorem ContinuousLinearMap.tendsto_apply_of_tendsto_norm_sub {𝕜 ι E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {l : Filter ι} {D T : ι → E →L[𝕜] F}
    (hDT : Tendsto (fun i ↦ ‖D i - T i‖) l (𝓝 0)) {a : ι → E} {m : ℝ}
    (ha : ∀ᶠ i in l, ‖a i‖ ≤ m) {y : F} (hT : Tendsto (fun i ↦ T i (a i)) l (𝓝 y)) :
    Tendsto (fun i ↦ D i (a i)) l (𝓝 y) := by
  have h : Tendsto (fun i ↦ (D i - T i) (a i)) l (𝓝 0) :=
    squeeze_zero_norm' (ha.mono fun i hi ↦ (D i - T i).le_opNorm_of_le hi)
      (by simpa using hDT.mul_const m)
  simpa using h.add hT

/-- Continuous linear maps into a product converge along a filter when their two components do. -/
theorem Filter.Tendsto.clm_prod {𝕜 ι E F G : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] {l : Filter ι} {A : ι → E →L[𝕜] F}
    {B : ι → E →L[𝕜] G} {A₀ : E →L[𝕜] F} {B₀ : E →L[𝕜] G} (hA : Tendsto A l (𝓝 A₀))
    (hB : Tendsto B l (𝓝 B₀)) : Tendsto (fun n ↦ (A n).prod (B n)) l (𝓝 (A₀.prod B₀)) :=
  ((ContinuousLinearMap.prodₗᵢ 𝕜).continuous.tendsto (A₀, B₀)).comp (hA.prodMk_nhds hB)

end
