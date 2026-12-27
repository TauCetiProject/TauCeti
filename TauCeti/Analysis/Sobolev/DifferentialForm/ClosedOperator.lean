/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
public import TauCeti.Analysis.Sobolev.DifferentialForm.Duality
public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The exterior derivative as a closed unbounded operator

This file realizes the weak exterior derivative on `Lᵖ` differential forms as a partially defined
operator

`d : LᵖΛᵏ(Ω) →ₗ.[ℝ] LᵖΛᵏ⁺¹(Ω)`

in two ways. The *maximal* exterior derivative `TauCeti.WpForm.extDerivPMap` has domain the forms
of `WᵖΛᵏ(Ω)`, and its graph is the set of pairs `(u, w)` with `du = w` weakly. The *minimal*
exterior derivative `TauCeti.WpForm0.extDerivPMap` is its restriction to the forms of `WᵖΛᵏ₀(Ω)`,
the graph-norm closure of the test forms. Both are closed for every `1 ≤ p ≤ ∞`: the jet map
`u ↦ (u, du)` of the complete space `WᵖΛᵏ(Ω)` is a closed embedding, as the graph norm is at most
the sum of the two `Lᵖ` norms, and it maps `WᵖΛᵏ(Ω)` and its closed subspace `WᵖΛᵏ₀(Ω)` onto the two
graphs. Both are densely defined for `p < ∞`, since test forms are dense in `Lᵖ`. Both satisfy
`d ∘ d = 0` in the operator sense: the range in degree `k` lies in the kernel in degree `k + 1`.
These are the two `L²` de Rham complexes of Arnold–Falk–Winther.

At `p = 2`, the adjoint of the minimal exterior derivative is the weak codifferential, with no
boundary condition (`TauCeti.WpForm0.mem_graph_adjoint_extDerivPMap_iff`). For an orientation
`o` and `k + 1 + l = n`, a pair `(w, u)` of `L²` forms of degrees `k + 1` and `k` is on the graph
of the adjoint exactly when `d(⋆w) = (-1) ^ (k + 1) ⋆u` weakly, that is when `δw = u` for the
codifferential `δ = ± ⋆ d ⋆`. Consequently the domain of the adjoint is the space `H*Λᵏ⁺¹(Ω)` of
`L²` forms whose Hodge star lies in `HΛˡ(Ω)`
(`TauCeti.WpForm0.mem_domain_adjoint_extDerivPMap_iff`).
The proof tests the adjoint relation against test forms, which are dense in `HΛᵏ₀(Ω)`, and applies
the duality characterization of the weak codifferential
`Orientation.hasWeakExtDerivOn_covectorHodgeStar_iff_integral_inner_extDeriv`.

## Main declarations

* `TauCeti.WpForm.extDerivPMap`, `TauCeti.WpForm0.extDerivPMap`: the maximal and the minimal
  exterior derivative as partially defined operators.
* `TauCeti.WpForm.mem_graph_extDerivPMap_iff`: the graph of the maximal exterior derivative is
  the weak exterior derivative relation.
* `TauCeti.WpForm.isClosed_extDerivPMap`, `TauCeti.WpForm0.isClosed_extDerivPMap`: both are
  closed operators.
* `TauCeti.WpForm.dense_domain_extDerivPMap`, `TauCeti.WpForm0.dense_domain_extDerivPMap`: both
  are densely defined for `p < ∞`.
* `TauCeti.WpForm0.extDerivPMap_le`: the minimal exterior derivative restricts the maximal one.
* `TauCeti.WpForm.range_extDerivPMap_le_ker`, `TauCeti.WpForm0.range_extDerivPMap_le_ker`: both
  form complexes.
* `TauCeti.WpForm0.mem_graph_adjoint_extDerivPMap_iff`,
  `TauCeti.WpForm0.mem_domain_adjoint_extDerivPMap_iff`: the adjoint of the minimal exterior
  derivative is the weak codifferential on `H*Λᵏ⁺¹(Ω)`.

## References

* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus, homological techniques,
  and applications*, Acta Numerica 15 (2006), §2, (2.10)–(2.11).
* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus: from Hodge theory to
  numerical stability*, Bull. Amer. Math. Soc. 47 (2010), §4.1, Theorem 4.1.
-/

public section

noncomputable section

open Module MeasureTheory TopologicalSpace TestFunction
open scoped Distributions ENNReal RealInnerProductSpace LinearPMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {Ω : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ}

/-! ### The maximal exterior derivative -/

namespace WpForm

section Maximal

variable [IsFiniteMeasureOnCompacts μ]

/-- An element of `WᵖΛᵏ(Ω)` is determined by its form. -/
theorem value_injective :
    Function.Injective (value : WpForm μ Ω p k → Lp (Covector V k) p (μ.restrict Ω)) :=
  fun _ _ ↦ ext

variable (μ Ω p k) in
/-- **The maximal exterior derivative** `LᵖΛᵏ(Ω) →ₗ.[ℝ] LᵖΛᵏ⁺¹(Ω)` as a partially defined operator.
Its domain consists of the forms of `WᵖΛᵏ(Ω)`, which it sends to their weak exterior derivatives.
It is the common-domain operator `LinearMap.domainOperator` of the pair
`(WpForm.value, WpForm.extDeriv)`. -/
def extDerivPMap :
    Lp (Covector V k) p (μ.restrict Ω) →ₗ.[ℝ] Lp (Covector V (k + 1)) p (μ.restrict Ω) :=
  value.toLinearMap.domainOperator extDeriv.toLinearMap value_injective

/-- The graph of the maximal exterior derivative is the weak exterior derivative relation: `(u, w)`
lies on it exactly when `du = w` weakly on `Ω`. -/
theorem mem_graph_extDerivPMap_iff
    {x : Lp (Covector V k) p (μ.restrict Ω) × Lp (Covector V (k + 1)) p (μ.restrict Ω)} :
    x ∈ (extDerivPMap μ Ω p k).graph ↔ HasWeakExtDerivOn μ Ω x.1 x.2 := by
  rw [extDerivPMap, LinearMap.mem_graph_domainOperator_iff]
  simp only [ContinuousLinearMap.coe_coe]
  refine ⟨?_, fun h ↦ ⟨mk x.1 x.2 h, value_mk _ _ h, extDeriv_mk _ _ h⟩⟩
  rintro ⟨u, h₁, h₂⟩
  rw [← h₁, ← h₂]
  exact hasWeakExtDerivOn u

/-- The domain of the maximal exterior derivative consists of the `Lᵖ` forms having an `Lᵖ` weak
exterior derivative. -/
theorem mem_domain_extDerivPMap_iff {u : Lp (Covector V k) p (μ.restrict Ω)} :
    u ∈ (extDerivPMap μ Ω p k).domain ↔
      ∃ w : Lp (Covector V (k + 1)) p (μ.restrict Ω), HasWeakExtDerivOn μ Ω u w := by
  simp only [LinearPMap.mem_domain_iff, mem_graph_extDerivPMap_iff]

/-- The form of an element of `WᵖΛᵏ(Ω)` lies in the domain of the maximal exterior derivative. -/
@[simp]
theorem value_mem_domain_extDerivPMap (u : WpForm μ Ω p k) :
    value u ∈ (extDerivPMap μ Ω p k).domain :=
  LinearMap.apply_mem_domain_domainOperator _ _ _ u

/-- The maximal exterior derivative sends a form represented by `u : WᵖΛᵏ(Ω)` to the weak
exterior derivative of `u`. -/
theorem extDerivPMap_apply {f : (extDerivPMap μ Ω p k).domain} {u : WpForm μ Ω p k}
    (h : value u = f) : extDerivPMap μ Ω p k f = extDeriv u :=
  LinearMap.domainOperator_apply _ _ _ h

/-- The maximal exterior derivative sends the form of `u : WᵖΛᵏ(Ω)` to the weak exterior
derivative of `u`. -/
@[simp]
theorem extDerivPMap_apply_value (u : WpForm μ Ω p k) :
    extDerivPMap μ Ω p k ⟨value u, value_mem_domain_extDerivPMap u⟩ = extDeriv u :=
  extDerivPMap_apply rfl

/-- **The maximal exterior derivative is closed.** If `uₙ → u` and `duₙ → w` in `Lᵖ`, then
`du = w` weakly. -/
theorem isClosed_extDerivPMap : (extDerivPMap μ Ω p k).IsClosed :=
  ContinuousLinearMap.isClosed_domainOperator_of_norm_le (C := 1) fun u ↦ by
    simpa only [one_mul] using norm_le_norm_value_add_norm_extDeriv u

/-- The jet map `u ↦ (u, du)` of `WᵖΛᵏ(Ω)` into pairs of `Lᵖ` forms is a closed embedding: the
graph norm is at most twice the norm of the pair. -/
theorem isClosedEmbedding_value_prod_extDeriv :
    Topology.IsClosedEmbedding (value.prod extDeriv : WpForm μ Ω p k →L[ℝ]
      Lp (Covector V k) p (μ.restrict Ω) × Lp (Covector V (k + 1)) p (μ.restrict Ω)) := by
  refine AntilipschitzWith.isClosedEmbedding (K := 2) ?_ (ContinuousLinearMap.uniformContinuous _)
  refine ContinuousLinearMap.antilipschitz_of_bound _ fun u ↦ ?_
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def, NNReal.coe_ofNat]
  linarith [norm_le_norm_value_add_norm_extDeriv u, le_max_left ‖value u‖ ‖extDeriv u‖,
    le_max_right ‖value u‖ ‖extDeriv u‖]

/-- **`d ∘ d = 0` for the maximal exterior derivative**: its range in degree `k` lies in its
kernel in degree `k + 1`. -/
theorem range_extDerivPMap_le_ker :
    LinearMap.range (extDerivPMap μ Ω p k).toFun ≤ (extDerivPMap μ Ω p (k + 1)).ker := by
  rintro _ ⟨f, rfl⟩
  obtain ⟨u, hu⟩ := (LinearMap.mem_domain_domainOperator_iff _ _ _).1 f.property
  have hf : (extDerivPMap μ Ω p k).toFun f = extDeriv u := extDerivPMap_apply hu
  rw [hf, LinearPMap.mem_ker_iff_mem_graph, mem_graph_extDerivPMap_iff]
  exact hasWeakExtDerivOn_extDeriv_zero u

end Maximal

end WpForm

/-! ### The minimal exterior derivative -/

namespace WpForm0

variable [μ.IsAddHaarMeasure]

variable (μ Ω p k) in
/-- **The minimal exterior derivative** `LᵖΛᵏ(Ω) →ₗ.[ℝ] LᵖΛᵏ⁺¹(Ω)` as a partially defined operator:
the restriction of the maximal exterior derivative `TauCeti.WpForm.extDerivPMap` to the forms of
`WᵖΛᵏ₀(Ω)`, the graph-norm closure of the test forms. -/
def extDerivPMap :
    Lp (Covector V k) p (μ.restrict Ω) →ₗ.[ℝ] Lp (Covector V (k + 1)) p (μ.restrict Ω) :=
  (WpForm.extDerivPMap μ Ω p k).domRestrict
    ((wpForm0Submodule μ Ω p k).toSubmodule.map WpForm.value.toLinearMap)

/-- The domain of the minimal exterior derivative consists of the forms of `WᵖΛᵏ₀(Ω)`. -/
theorem mem_domain_extDerivPMap_iff {f : Lp (Covector V k) p (μ.restrict Ω)} :
    f ∈ (extDerivPMap μ Ω p k).domain ↔
      ∃ u : WpForm0 μ Ω p k, WpForm.value (u : WpForm μ Ω p k) = f := by
  rw [extDerivPMap, LinearPMap.domRestrict_domain, Submodule.mem_inf, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, -⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u, u.property, rfl⟩, WpForm.value_mem_domain_extDerivPMap _⟩

/-- The form of an element of `WᵖΛᵏ₀(Ω)` lies in the domain of the minimal exterior derivative. -/
@[simp]
theorem value_mem_domain_extDerivPMap (u : WpForm0 μ Ω p k) :
    WpForm.value (u : WpForm μ Ω p k) ∈ (extDerivPMap μ Ω p k).domain :=
  mem_domain_extDerivPMap_iff.2 ⟨u, rfl⟩

/-- The minimal exterior derivative sends a form represented by `u : WᵖΛᵏ₀(Ω)` to the weak
exterior derivative of `u`. -/
theorem extDerivPMap_apply {f : (extDerivPMap μ Ω p k).domain} {u : WpForm0 μ Ω p k}
    (h : WpForm.value (u : WpForm μ Ω p k) = f) :
    extDerivPMap μ Ω p k f = WpForm.extDeriv (u : WpForm μ Ω p k) :=
  (LinearPMap.domRestrict_apply (y := ⟨_, WpForm.value_mem_domain_extDerivPMap _⟩) h.symm).trans
    (WpForm.extDerivPMap_apply_value _)

/-- The minimal exterior derivative sends the form of `u : WᵖΛᵏ₀(Ω)` to the weak exterior
derivative of `u`. -/
@[simp]
theorem extDerivPMap_apply_value (u : WpForm0 μ Ω p k) :
    extDerivPMap μ Ω p k ⟨_, value_mem_domain_extDerivPMap u⟩ =
      WpForm.extDeriv (u : WpForm μ Ω p k) :=
  extDerivPMap_apply rfl

/-- The graph of the minimal exterior derivative consists of the pairs of a form of `WᵖΛᵏ₀(Ω)` and
its weak exterior derivative. -/
theorem mem_graph_extDerivPMap_iff
    {x : Lp (Covector V k) p (μ.restrict Ω) × Lp (Covector V (k + 1)) p (μ.restrict Ω)} :
    x ∈ (extDerivPMap μ Ω p k).graph ↔
      ∃ u : WpForm0 μ Ω p k, WpForm.value (u : WpForm μ Ω p k) = x.1 ∧
        WpForm.extDeriv (u : WpForm μ Ω p k) = x.2 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨f, h₁, h₂⟩
    obtain ⟨u, hu⟩ := mem_domain_extDerivPMap_iff.1 f.property
    exact ⟨u, hu.trans h₁, (extDerivPMap_apply hu).symm.trans h₂⟩
  · rintro ⟨u, h₁, h₂⟩
    exact ⟨⟨_, value_mem_domain_extDerivPMap u⟩, h₁, (extDerivPMap_apply rfl).trans h₂⟩

/-- **The minimal exterior derivative restricts the maximal one.** -/
theorem extDerivPMap_le : extDerivPMap μ Ω p k ≤ WpForm.extDerivPMap μ Ω p k :=
  LinearPMap.domRestrict_le

/-- **The minimal exterior derivative is closed.** Its graph is the image of the closed subspace
`WᵖΛᵏ₀(Ω)` under the jet map of `WᵖΛᵏ(Ω)`, which is a closed embedding. -/
theorem isClosed_extDerivPMap : (extDerivPMap μ Ω p k).IsClosed := by
  have hgraph : ((extDerivPMap μ Ω p k).graph : Set _) =
      (WpForm.value.prod WpForm.extDeriv) '' (wpForm0Submodule μ Ω p k : Set (WpForm μ Ω p k)) := by
    ext ⟨a, b⟩
    simp only [SetLike.mem_coe, mem_graph_extDerivPMap_iff, Set.mem_image,
      ContinuousLinearMap.prod_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨u, h₁, h₂⟩
      exact ⟨u, u.property, h₁, h₂⟩
    · rintro ⟨u, hu, h₁, h₂⟩
      exact ⟨⟨u, hu⟩, h₁, h₂⟩
  rw [LinearPMap.IsClosed, hgraph]
  exact WpForm.isClosedEmbedding_value_prod_extDeriv.isClosedMap _
    (wpForm0Submodule μ Ω p k).isClosed

/-- **The minimal exterior derivative is densely defined** for `p < ∞`: its domain contains the
test forms, which are dense in `Lᵖ`. -/
theorem dense_domain_extDerivPMap (hp : p ≠ ∞) :
    Dense ((extDerivPMap μ Ω p k).domain : Set (Lp (Covector V k) p (μ.restrict Ω))) := by
  refine (denseRange_value (μ := μ) (Ω := Ω) (k := k) hp).mono ?_
  rintro _ ⟨u, rfl⟩
  exact value_mem_domain_extDerivPMap u

/-- **`d ∘ d = 0` for the minimal exterior derivative**: its range in degree `k` lies in its
kernel in degree `k + 1`. -/
theorem range_extDerivPMap_le_ker :
    LinearMap.range (extDerivPMap μ Ω p k).toFun ≤ (extDerivPMap μ Ω p (k + 1)).ker := by
  rintro _ ⟨f, rfl⟩
  obtain ⟨u, hu⟩ := mem_domain_extDerivPMap_iff.1 f.property
  have hf : (extDerivPMap μ Ω p k).toFun f = WpForm.extDeriv (u : WpForm μ Ω p k) :=
    extDerivPMap_apply hu
  rw [hf, LinearPMap.mem_ker_iff_mem_graph, mem_graph_extDerivPMap_iff]
  exact ⟨extDerivForm u, by simp⟩

end WpForm0

/-- **The maximal exterior derivative is densely defined** for `p < ∞`: it extends the minimal
one, whose domain contains the test forms. -/
theorem WpForm.dense_domain_extDerivPMap [μ.IsAddHaarMeasure] (hp : p ≠ ∞) :
    Dense ((extDerivPMap μ Ω p k).domain : Set (Lp (Covector V k) p (μ.restrict Ω))) :=
  (WpForm0.dense_domain_extDerivPMap hp).mono WpForm0.extDerivPMap_le.1

/-! ### The adjoint of the minimal exterior derivative -/

namespace WpForm0

variable [μ.IsAddHaarMeasure] {n l : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))

/-- The adjoint relation of the minimal exterior derivative, tested on its whole domain, is the
same as tested on native test forms. -/
private theorem forall_inner_iff_forall_integral (w : Lp (Covector V (k + 1)) 2 (μ.restrict Ω))
    (u : Lp (Covector V k) 2 (μ.restrict Ω)) :
    (∀ v : HForm0 μ Ω k, ⟪WpForm.extDeriv (v : HForm μ Ω k), w⟫ =
        ⟪WpForm.value (v : HForm μ Ω k), u⟫) ↔
      ∀ φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
        ∫ x, ⟪Covector.toCovector (extDerivCLM φ x), w x⟫ ∂μ =
          ∫ x, ⟪Covector.toCovector (φ x), u x⟫ ∂μ := by
  let e := postcompCLE (Ω := Ω) (n := ⊤) (Covector.ofCovectorL V k)
  have he (ψ : 𝓓(Ω, Covector V k)) : ⇑(e ψ) = fun y ↦ (ψ y).ofCovector := by
    funext y
    simp only [e, postcompCLE_apply, Covector.ofCovectorL_apply]
  have key (ψ : 𝓓(Ω, Covector V k)) :
      ⟪WpForm.extDeriv (ofTestFunctionL (μ := μ) (p := 2) ψ : HForm μ Ω k), w⟫ =
          ⟪WpForm.value (ofTestFunctionL (μ := μ) (p := 2) ψ : HForm μ Ω k), u⟫ ↔
        ∫ x, ⟪Covector.toCovector (extDerivCLM (e ψ) x), w x⟫ ∂μ =
          ∫ x, ⟪Covector.toCovector (e ψ x), u x⟫ ∂μ := by
    simp only [coe_ofTestFunctionL, WpForm.extDeriv_ofTestFunctionL,
      WpForm.value_ofTestFunctionL, inner_ambientToLp_restrict_left, covectorExtDerivCLM_apply,
      extDerivCLM_apply, he, Covector.toCovector_ofCovector]
  rw [e.surjective.forall]
  refine ⟨fun h ψ ↦ (key ψ).1 (h _), fun h v ↦ ?_⟩
  refine denseRange_ofTestFunctionL.induction_on v (isClosed_eq ?_ ?_) fun ψ ↦ (key ψ).2 (h ψ)
  · exact ((WpForm.extDeriv.continuous.comp continuous_subtypeVal).inner continuous_const)
  · exact ((WpForm.value.continuous.comp continuous_subtypeVal).inner continuous_const)

/-- **The adjoint of the minimal exterior derivative is the weak codifferential.** For an
orientation `o` and `k + 1 + l = n`, a pair `(w, u)` of `L²` forms of degrees `k + 1` and `k` is on
the graph of the adjoint of `d` on `HΛᵏ₀(Ω)` exactly when `d(⋆w) = (-1) ^ (k + 1) ⋆u` weakly, that
is when `δw = u`. No boundary condition is imposed on `w`. -/
theorem mem_graph_adjoint_extDerivPMap_iff (hkl : k + 1 + l = finrank ℝ V)
    {x : Lp (Covector V (k + 1)) 2 (μ.restrict Ω) × Lp (Covector V k) 2 (μ.restrict Ω)} :
    x ∈ (extDerivPMap μ Ω 2 k)†.graph ↔
      HasWeakExtDerivOn μ Ω (fun y ↦ o.covectorHodgeStar hkl (x.1 y))
        (fun y ↦ (-1 : ℝ) ^ (k + 1) •
          o.covectorHodgeStar (k := k) (l := l + 1) (by omega) (x.2 y)) := by
  have hd : Dense ((extDerivPMap μ Ω 2 k).domain : Set (Lp (Covector V k) 2 (μ.restrict Ω))) :=
    dense_domain_extDerivPMap ENNReal.ofNat_ne_top
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd,
    Submodule.mem_adjoint_iff,
    o.hasWeakExtDerivOn_covectorHodgeStar_iff_integral_inner_extDeriv hkl
      (Lp.locallyIntegrableOn x.1 (Fact.out : (1 : ℝ≥0∞) ≤ 2))
      (Lp.locallyIntegrableOn x.2 (Fact.out : (1 : ℝ≥0∞) ≤ 2)),
    ← forall_inner_iff_forall_integral]
  simp only [mem_graph_extDerivPMap_iff, sub_eq_zero]
  refine ⟨fun h v ↦ h _ _ ⟨v, rfl, rfl⟩, ?_⟩
  rintro h _ _ ⟨v, rfl, rfl⟩
  exact h v

/-- **The domain of the adjoint of the minimal exterior derivative is `H*Λᵏ⁺¹(Ω)`**: for
`k + 1 + l = n`, it consists of the `L²` forms `w` whose Hodge star lies in `HΛˡ(Ω)`, that is in
the domain of the maximal exterior derivative. -/
theorem mem_domain_adjoint_extDerivPMap_iff (hkl : k + 1 + l = finrank ℝ V)
    {w : Lp (Covector V (k + 1)) 2 (μ.restrict Ω)} :
    w ∈ (extDerivPMap μ Ω 2 k)†.domain ↔
      (o.covectorHodgeStar hkl).compLpₗᵢ 2 (μ.restrict Ω) w ∈
        (WpForm.extDerivPMap μ Ω 2 l).domain := by
  set S := o.covectorHodgeStar (k := k) (l := l + 1) (by omega)
  set c : ℝ := (-1) ^ (k + 1)
  have hw := (o.covectorHodgeStar hkl).coeFn_compLpₗᵢ (p := 2) (μ := μ.restrict Ω) w
  rw [LinearPMap.mem_domain_iff, WpForm.mem_domain_extDerivPMap_iff]
  simp only [mem_graph_adjoint_extDerivPMap_iff o hkl]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨c • S.compLpₗᵢ 2 (μ.restrict Ω) u, (hu.congr_ae hw.symm).congr_ae_deriv ?_⟩
    filter_upwards [Lp.coeFn_smul c (S.compLpₗᵢ 2 (μ.restrict Ω) u),
      S.coeFn_compLpₗᵢ (p := 2) (μ := μ.restrict Ω) u] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂]
  · rintro ⟨z, hz⟩
    refine ⟨S.symm.compLpₗᵢ 2 (μ.restrict Ω) (c • z), (hz.congr_ae hw).congr_ae_deriv ?_⟩
    filter_upwards [S.symm.coeFn_compLpₗᵢ (p := 2) (μ := μ.restrict Ω) (c • z),
      Lp.coeFn_smul c z] with x h₁ h₂
    rw [h₁, h₂, Pi.smul_apply, LinearIsometryEquiv.apply_symm_apply, smul_smul, ← mul_pow]
    simp

end WpForm0

end TauCeti
