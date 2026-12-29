/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.MeasureTheory.Function.L2Space.MeanZero
import TauCeti.MeasureTheory.Function.L2Space.Integral
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Uniform stability of conforming Stokes pairs

On a finite-volume domain the MINI and Taylor–Hood velocity components lie in a subspace of
`H¹₀` and the pressures in a subspace of `H¹`. Stability tests mean-zero pressures in the
L² norm against velocities measured by the L² norm of the full gradient matrix.

* `TauCeti.exists_stokes_test_of_fortin` gives the discrete test with all its pressure
  moments prescribed. A continuous divergence lifting with constant `α` and a Fortin
  bound `C` give the discrete constant `α / C`.
* `TopologicalSpace.Opens.IsUniformStokesStable.of_fortin` establishes uniform stability
  for a family of spaces with a common Fortin bound.
* `TopologicalSpace.Opens.IsUniformStokesStable.finrank_pressure_le` gives a dimension bound
  that detects pairs with too few velocity degrees of freedom.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemmas 26.9, 53.9, 54.5 and 54.9.
-/

public section

open MeasureTheory TopologicalSpace Module TauCeti
open scoped RealInnerProductSpace

variable {ι I : Type*} [Fintype ι] {Ω : Opens (EuclideanSpace ℝ ι)}

local notation "E" => EuclideanSpace ℝ ι
local notation "μ" => volume.restrict (Ω : Set E)
local notation "H" => W1p volume Ω 2
local notation "V" => W1p0 volume Ω 2
local notation "Y" => Lp ℝ 2 μ
local notation "gradNorm(" v ")" =>
  Real.sqrt (∑ i : ι, ‖W1p.gradient ((v) i : H)‖ ^ 2)
local notation "pair(" v ", " q ")" =>
  (∫ x in (Ω : Set E), (∑ i : ι, W1p.gradient ((v) i : H) x i) * W1p.value (q) x)

variable [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))]

namespace TopologicalSpace.Opens

variable (Ω) in
/-- A family of Stokes pairs is uniformly stable if one positive inf-sup constant works
for every mean-zero discrete pressure on every member of the family. The test velocity
has gradient norm at most the L² norm of the pressure. -/
def IsUniformStokesStable (S : I → Submodule ℝ V) (Q : I → Submodule ℝ H) : Prop :=
  ∃ β > (0 : ℝ), ∀ n, ∀ q ∈ Q n, W1p.value q ∈ Measure.meanZeroL2 μ ℝ →
    ∃ v : ι → V, (∀ i, v i ∈ S n) ∧ gradNorm(v) ≤ ‖W1p.value q‖ ∧
      β * ‖W1p.value q‖ ^ 2 ≤ pair(v, q)

/-- The lifting formulation of the uniform Stokes inf-sup condition. -/
theorem isUniformStokesStable_iff {S : I → Submodule ℝ V} {Q : I → Submodule ℝ H} :
    IsUniformStokesStable Ω S Q ↔
      ∃ β > (0 : ℝ), ∀ n, ∀ q ∈ Q n, (∫ x in (Ω : Set E), W1p.value q x) = 0 →
        ∃ v : ι → V, (∀ i, v i ∈ S n) ∧ gradNorm(v) ≤ ‖W1p.value q‖ ∧
          β * ‖W1p.value q‖ ^ 2 ≤ pair(v, q) := by
  simp only [IsUniformStokesStable, Measure.mem_meanZeroL2_iff]

end TopologicalSpace.Opens

/-- **Fortin's criterion for the Stokes divergence.** If a continuous velocity can be
replaced by a discrete one preserving the divergence moments with gradient bound `C`,
each mean-zero L² datum `f` has a discrete test whose divergence agrees with `(α / C) f`
against the entire pressure space. Here `α` is the continuous lifting constant.
The replacements need not depend linearly on the velocity. -/
theorem TauCeti.exists_stokes_test_of_fortin {S : Submodule ℝ V} {Q : Submodule ℝ H}
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hlift : ∀ f : Y, (∫ x in (Ω : Set E), f x) = 0 →
      ∃ u : ι → V, (fun x ↦ ∑ i, W1p.gradient (u i : H) x i) =ᵐ[μ] f ∧ α * gradNorm(u) ≤ ‖f‖)
    (hfortin : ∀ u : ι → V, ∃ v : ι → V, (∀ i, v i ∈ S) ∧
      (∀ q ∈ Q, pair(v, q) = pair(u, q)) ∧ gradNorm(v) ≤ C * gradNorm(u))
    {f : Y} (hf : f ∈ Measure.meanZeroL2 μ ℝ) :
    ∃ v : ι → V, (∀ i, v i ∈ S) ∧ gradNorm(v) ≤ ‖f‖ ∧
      ∀ q ∈ Q, pair(v, q) = α / C * ⟪f, W1p.value q⟫ := by
  have hzero := (Measure.meanZeroL2 μ ℝ).smul_mem (α / C) hf
  obtain ⟨u, hu, hgrad⟩ := hlift _ (Measure.mem_meanZeroL2_iff.mp hzero)
  obtain ⟨v, hv, he, hbound⟩ := hfortin u
  refine ⟨v, hv, hbound.trans ?_, fun q hq ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hα hC)] at hgrad
    apply le_of_mul_le_mul_left _ (div_pos hα hC)
    rwa [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  · rw [he q hq, ← real_inner_smul_left, real_inner_comm,
      L2.inner_eq_integral_mul hu.symm]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

namespace TopologicalSpace.Opens.IsUniformStokesStable

/-- A common Fortin bound transfers a continuous right inverse of the divergence to
uniform discrete Stokes stability. For the explicit bound `α / C`, see
`TauCeti.exists_stokes_test_of_fortin`. -/
theorem of_fortin {S : I → Submodule ℝ V} {Q : I → Submodule ℝ H}
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hlift : ∀ f : Y, (∫ x in (Ω : Set E), f x) = 0 →
      ∃ u : ι → V, (fun x ↦ ∑ i, W1p.gradient (u i : H) x i) =ᵐ[μ] f ∧ α * gradNorm(u) ≤ ‖f‖)
    (hfortin : ∀ n, ∀ u : ι → V, ∃ v : ι → V, (∀ i, v i ∈ S n) ∧
      (∀ q ∈ Q n, pair(v, q) = pair(u, q)) ∧ gradNorm(v) ≤ C * gradNorm(u)) :
    IsUniformStokesStable Ω S Q := by
  refine ⟨α / C, div_pos hα hC, fun n q hq hzero ↦ ?_⟩
  obtain ⟨v, hv, hgrad, he⟩ := exists_stokes_test_of_fortin hα hC hlift (hfortin n) hzero
  refine ⟨v, hv, hgrad, ?_⟩
  rw [he q hq, real_inner_self_eq_norm_sq]

/-- A discrete pressure of mean zero that annihilates every discrete divergence is zero. -/
theorem eq_zero_of_forall_setIntegral_eq_zero {S : I → Submodule ℝ V} {Q : I → Submodule ℝ H}
    (h : IsUniformStokesStable Ω S Q)
    {n : I} {q : H} (hq : q ∈ Q n) (hzero : (∫ x in (Ω : Set E), W1p.value q x) = 0)
    (hpair : ∀ v : ι → V, (∀ i, v i ∈ S n) → pair(v, q) = 0) : q = 0 := by
  obtain ⟨β, hβ, htest⟩ := isUniformStokesStable_iff.mp h
  obtain ⟨v, hv, -, hpos⟩ := htest n q hq hzero
  rw [hpair v hv] at hpos
  apply W1p.value_injective
  rw [map_zero, ← norm_eq_zero]
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hpos hβ) (sq_nonneg _))

omit [IsFiniteMeasure μ] in
private theorem pairing_eq_zero [DecidableEq ι] {q : H} {v : ι → V}
    (h : ∀ i : ι, ⟪W1p.value q, W1p.directionalGradientL (EuclideanSpace.single i 1)
      (v i : H)⟫ = 0) : pair(v, q) = 0 := by
  let f (i : ι) := W1p.directionalGradientL (EuclideanSpace.single i 1) (v i : H)
  have he (i : ι) : f i =ᵐ[μ] fun x ↦ W1p.gradient (v i : H) x i := by
    simpa [f, EuclideanSpace.inner_single_left] using
      W1p.coeFn_directionalGradientL (EuclideanSpace.single i 1) (v i : H)
  have hd := (Lp.coeFn_finsetSum Finset.univ f).trans (eventuallyEq_sum fun i _ ↦ he i)
  have hz : ⟪W1p.value q, ∑ i, f i⟫ = 0 := by
    rw [inner_sum, Finset.sum_eq_zero fun i _ ↦ h i]
  rw [L2.inner_eq_integral_mul hd] at hz
  simpa only [Finset.sum_fn, mul_comm (W1p.value q _)] using hz

/-- On a finite-measure domain, a stable pair with finite-dimensional velocity space
has at most one more pressure degree of freedom than vector velocity degrees of freedom.
The extra coordinate records the pressure integral. -/
theorem finrank_pressure_le {S : I → Submodule ℝ V} {Q : I → Submodule ℝ H}
    (h : IsUniformStokesStable Ω S Q)
    (n : I) [FiniteDimensional ℝ (S n)] :
    finrank ℝ (Q n) ≤ 1 + Fintype.card ι * finrank ℝ (S n) := by
  classical
  let J := (W1p0 volume Ω 2).subtype.comp (S n).subtype
  let D (i : ι) : S n →ₗ[ℝ] Y :=
    (W1p.directionalGradientL (EuclideanSpace.single i 1)).toLinearMap.comp J
  let B : Q n →ₗ[ℝ] (ι → Dual ℝ (S n)) := LinearMap.pi fun i ↦
    ((innerₗ Y).comp (W1p.value.toLinearMap.comp (Q n).subtype)).compl₂ (D i)
  let A := (W1p.integralL.toLinearMap.comp (Q n).subtype).prod B
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    apply Subtype.ext
    rw [Submodule.coe_zero]
    refine h.eq_zero_of_forall_setIntegral_eq_zero q.property ?_ fun v hv ↦ ?_
    · simpa [A] using congrArg Prod.fst hq
    · apply pairing_eq_zero
      intro i
      have hb : B q = 0 := congrArg Prod.snd hq
      simpa [B, D, J] using LinearMap.congr_fun (congrFun hb i) ⟨v i, hv i⟩
  -- Count the moments with an abstract velocity space to keep instance search small.
  have count (X : Type _) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
      (T : Q n →ₗ[ℝ] ℝ × (ι → Dual ℝ X)) (hT : Function.Injective T) :
      finrank ℝ (Q n) ≤ 1 + Fintype.card ι * finrank ℝ X := by
    have hc := LinearMap.finrank_le_finrank_of_injective hT
    rw [finrank_prod, finrank_pi_fintype] at hc
    simpa using hc
  exact count (S n) A hinj

end TopologicalSpace.Opens.IsUniformStokesStable
