/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Graph
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Hom
public import TauCeti.Analysis.ODE.Maximal
import TauCeti.Geometry.Manifold.Distribution.Transverse
import TauCeti.LinearAlgebra.Prod.Graph

/-!
# Graph connections on products of vector spaces

Regard a product `E × F` of normed spaces as the trivial family over `E` with fibre `F`, through
the first projection. A family `A : E × F → (E →L[𝕜] F)` of linear maps defines the graph
distribution `p ↦ {(v, A p v) | v : E}` (`TauCeti.graphDistribution`). It is a complement of the
vertical space `0 × F` at every point, so for a `C^n` family `A` it is a `C^n` Ehresmann
connection on the first projection (`TauCeti.isEhresmannConnection_graphDistribution`), and its
horizontal lift of `v` at `p` is `(v, A p v)` (`TauCeti.horizontalLift_graphDistribution`). For
`E` finite-dimensional these are all the Ehresmann connections on the first projection: a
distribution of rank `dim E` meeting `0 × F` only in `0` is a graph distribution, of a `C^n` family
when it is `C^n` (`TauCeti.isEhresmannConnection_fst_iff`). A tangent vector `w` at `p` is
horizontal exactly when `w.2 = A p w.1`, so a curve `t ↦ (γ t, y t)` is horizontal exactly when
`y' = A (γ, y) γ'`: this is the coordinate form `dy = A (x, y) dx` of a connection on a fibred
manifold.

The family `A = 0` gives the **product connection**, with horizontal spaces `E × 0`: its
horizontal lifts keep the fibre coordinate fixed. Products `(b, y) ↦ (g b, ψ y)` of differentiable
maps are morphisms of product connections covering `g`
(`TauCeti.isEhresmannConnectionHom_prodMap_graphDistribution_zero`).

Over `ℝ`, horizontal lifts of a path `γ` of the base are the curves `t ↦ (γ t, y t)` whose fibre
coordinate solves the time-dependent equation `y' t = A (γ t, y t) (γ' t)`
(`TauCeti.graphLiftField`, `TauCeti.hasDerivAt_graphLiftField_iff`). For `A` locally Lipschitz on
an open set `U ⊆ E × F` and `γ` of class `C¹` on an open set of times, this equation is continuous
and Lipschitz in `y`, locally uniformly in time: the velocity `γ'` is merely continuous, and no
more is needed. For complete `F`, its maximal solution `TauCeti.odeMaximalSolution` through `y₀`
at time `t₀` is therefore the unique maximal horizontal lift of `γ` through `(γ t₀, y₀)`, and a
lift whose points stay in one compact subset of `U` up to a finite time extends through that
time. Running the maximal lift backwards gives the maximal lift of the reversed path
`s ↦ γ (-s)`. A path made of two `C¹` pieces `γ₁` and `γ₂` meeting at a time `s` has velocity
jumping at `s`; a curve over it which is horizontal on each side of `s` and continuous at `s` is
the maximal lift of `γ₁` followed by the maximal lift of `γ₂` through its value at `s`. For the
product connection the maximal lift is constant.

## Main results

* `TauCeti.isEhresmannConnection_graphDistribution`: a `C^n` graph distribution is a `C^n`
  Ehresmann connection on the first projection `E × F → E`.
* `TauCeti.isEhresmannConnection_fst_iff`: for `E` finite-dimensional, the `C^n` Ehresmann
  connections on the first projection `E × F → E` are the graph distributions of the `C^n`
  families `E × F → (E →L[𝕜] F)`.
* `TauCeti.horizontalLift_graphDistribution`: its horizontal lift of `v` at `p` is `(v, A p v)`.
* `TauCeti.isEhresmannConnectionHom_prodMap_graphDistribution_zero`: product maps are morphisms
  of product connections.
* `TauCeti.hasDerivAt_graphLiftField_iff`: a curve over a path is horizontal exactly when its fibre
  coordinate solves the horizontal-lift equation `TauCeti.graphLiftField`.
* `TauCeti.isOpen_graphLiftDomain`, `TauCeti.continuousOn_graphLiftField` and
  `TauCeti.exists_lipschitzOnWith_graphLiftField`: the horizontal-lift equation along a `C¹` path
  satisfies the hypotheses of the theory of maximal solutions on its domain
  `TauCeti.graphLiftDomain`.
* `TauCeti.hasDerivAt_prodMk_odeMaximalSolution_graphLiftField`: the maximal solution of the
  horizontal-lift equation is a horizontal lift; by `TauCeti.eqOn_odeMaximalSolution` it extends
  every horizontal lift through the same initial point.
* `TauCeti.mem_odeMaximalInterval_graphLiftField_of_isCompact_of_mapsTo_Ico` and
  `TauCeti.mem_odeMaximalInterval_graphLiftField_of_isCompact_of_mapsTo_Ioc`: a horizontal lift
  confined to a compact subset of `U` extends through a finite endpoint.
* `TauCeti.neg_odeMaximalInterval_graphLiftField` and
  `TauCeti.odeMaximalSolution_graphLiftField_neg`: reversing time maps the maximal lift of `γ` to
  the maximal lift of the reversed path.
* `TauCeti.eqOn_ite_odeMaximalSolution_graphLiftField`: a curve horizontal over `γ₁` before `s`
  and over `γ₂` after `s`, continuous at `s`, is the concatenation of their maximal lifts.
* `TauCeti.odeMaximalSolution_graphLiftField_zero`: horizontal lifts of the product connection
  are constant in the fibre.
* `TauCeti.isCompact_graphLiftDomain`: the points over a compact set along a compact set of times
  form a compact set.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.3 (the local form `dy = A (x, y) dx` of a connection on a fibred manifold) and
  Theorem 9.8 (horizontal lifts of curves on their maximal interval).
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), §2.6, Corollary 2.15.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff NNReal Pointwise

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of the first projection `E × F → E`, read on the model spaces. -/
private theorem mfderiv_fst_eq (p : E × F) :
    mfderiv 𝓘(𝕜, E × F) 𝓘(𝕜, E) Prod.fst p = ContinuousLinearMap.fst 𝕜 E F :=
  (ContinuousLinearMap.fst 𝕜 E F).mfderiv_eq

/-- **Graph connections.** For a `C^n` family `A : E × F → (E →L[𝕜] F)` with `E`
finite-dimensional, the graph distribution `p ↦ {(v, A p v) | v : E}` is a `C^n` Ehresmann
connection on the first projection `E × F → E`. -/
theorem isEhresmannConnection_graphDistribution [FiniteDimensional 𝕜 E] {n : ℕ∞ω}
    {A : E × F → E →L[𝕜] F} (hA : ContDiff 𝕜 n A) :
    IsEhresmannConnection 𝓘(𝕜, E × F) 𝓘(𝕜, E) n Prod.fst (graphDistribution A) where
  mdifferentiable := (ContinuousLinearMap.fst 𝕜 E F).mdifferentiable
  isCompl_ker p := by
    rw [mfderiv_fst_eq, graphDistribution_def]
    exact LinearMap.isCompl_graph_ker_fst _
  surjective_mfderiv p := by
    rw [mfderiv_fst_eq]
    exact Prod.fst_surjective
  isContMDiffDistribution := isContMDiffDistribution_graphDistribution hA

/-- **Ehresmann connections on a product are graph connections.** For `E` finite-dimensional, a
distribution `D` on `E × F` is a `C^n` Ehresmann connection on the first projection `E × F → E`
exactly when it is the graph distribution `p ↦ {(v, A p v) | v : E}` of a `C^n` family
`A : E × F → (E →L[𝕜] F)`. -/
theorem isEhresmannConnection_fst_iff [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] {n : ℕ∞ω}
    {D : E × F → Submodule 𝕜 (E × F)} :
    IsEhresmannConnection 𝓘(𝕜, E × F) 𝓘(𝕜, E) n Prod.fst D ↔
      ∃ A : E × F → E →L[𝕜] F, ContDiff 𝕜 n A ∧ D = graphDistribution A := by
  refine ⟨fun hD ↦ ?_, fun ⟨A, hA, hDA⟩ ↦ hDA ▸ isEhresmannConnection_graphDistribution hA⟩
  obtain ⟨A, hA, hDA⟩ := exists_contDiffOn_eq_graphDistribution (V := univ)
    (fun p _ ↦ by
      obtain ⟨U, hU, hpU, X, hX⟩ := isContMDiffDistribution_iff.1 hD.isContMDiffDistribution p
      exact ⟨U, hU.mem_nhds hpU, X, hX⟩)
    (fun (p : E × F) _ ↦ mfderiv_fst_eq (𝕜 := 𝕜) p ▸ (hD.isCompl_ker p).disjoint)
  exact ⟨A, contDiffOn_univ.1 hA, funext fun p ↦ hDA p (mem_univ p)⟩

/-- The horizontal lift of the graph connection of `A` sends `v` at `p` to `(v, A p v)`. -/
@[simp]
theorem horizontalLift_graphDistribution [FiniteDimensional 𝕜 E] {n : ℕ∞ω}
    {A : E × F → E →L[𝕜] F} (hA : ContDiff 𝕜 n A) (p : E × F) (v : E) :
    ((isEhresmannConnection_graphDistribution hA).horizontalLift p v :
      TangentSpace 𝓘(𝕜, E × F) p) = (v, A p v) := by
  refine (congrArg Subtype.val ((isEhresmannConnection_graphDistribution hA).eq_horizontalLift_iff
    (w := ⟨(v, A p v), mem_graphDistribution.2 rfl⟩) |>.2 ?_)).symm
  rw [mfderiv_fst_eq]
  -- `rfl` rather than `simp`: the goal applies `ContinuousLinearMap.fst 𝕜 E F` to a vector of
  -- `TangentSpace 𝓘(𝕜, E × F) p`, which is `E × F` only up to unfolding, so `coe_fst'` does not
  -- rewrite. The goal is the first projection of the pair `(v, A p v)`.
  rfl

/-- **Morphisms of product connections.** For differentiable maps `g : E → E'` and
`ψ : F → F'`, the product map `(b, y) ↦ (g b, ψ y)` covering `g` is a morphism from the product
connection on `E × F → E` to the product connection on `E' × F' → E'`. -/
theorem isEhresmannConnectionHom_prodMap_graphDistribution_zero
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {g : E → E'} {ψ : F → F'} (hg : Differentiable 𝕜 g) (hψ : Differentiable 𝕜 ψ) :
    IsEhresmannConnectionHom 𝓘(𝕜, E × F) 𝓘(𝕜, E) 𝓘(𝕜, E' × F') 𝓘(𝕜, E') Prod.fst
      (graphDistribution 0) Prod.fst (graphDistribution 0) (Prod.map g ψ) g := by
  have hd (p : E × F) :
      HasFDerivAt (Prod.map g ψ) ((fderiv 𝕜 g p.1).prodMap (fderiv 𝕜 ψ p.2)) p :=
    (hg p.1).hasFDerivAt.prodMap p (hψ p.2).hasFDerivAt
  refine ⟨Differentiable.mdifferentiable fun p ↦ (hd p).differentiableAt, hg.mdifferentiable, rfl,
    fun p v hv ↦ ?_⟩
  rw [(hd p).hasMFDerivAt.mfderiv]
  refine mem_graphDistribution.2 ?_
  have hv' : v.2 = 0 := by simpa using mem_graphDistribution.1 hv
  -- The second component of `dg.prodMap dψ v` is `dψ v.2`. The vector `v` lives in a tangent space,
  -- so `ContinuousLinearMap.coe_prodMap'` does not rewrite and we unfold it with `change`.
  change fderiv 𝕜 ψ p.2 v.2 = 0
  rw [hv', map_zero]

section Lift

/-! ### Horizontal lifts of paths

Over `ℝ`, a curve `t ↦ (γ t, y t)` over a path `γ` of the base is horizontal for the graph
connection of `A` when its velocity is the horizontal lift `(γ' t, A (γ t, y t) (γ' t))` of the
velocity of `γ`, that is when its fibre coordinate solves the time-dependent equation
`y' t = A (γ t, y t) (γ' t)`, the equation of `TauCeti.graphLiftField A γ`. When `A` is locally
Lipschitz on an open set `U ⊆ E × F` and `γ` is `C¹` on an open set `T` of times, this field is
continuous and Lipschitz in the fibre coordinate, locally uniformly in time, on the open set
`TauCeti.graphLiftDomain U γ T`, so the theory of maximal solutions of
`TauCeti.Analysis.ODE.Maximal` applies. Only continuity of the velocity `γ'` enters, never its
differentiability. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : E × F → E →L[ℝ] F} {U : Set (E × F)} {γ : ℝ → E} {T : Set ℝ} {y : ℝ → F} {t t₀ : ℝ}
  {y₀ : F}

/-- The **horizontal-lift field** of the graph connection of `A` along a path `γ` of the base: the
time-dependent vector field `(t, y) ↦ A (γ t, y) (γ' t)` on the fibre `F`. A curve
`t ↦ (γ t, y t)` over `γ` is horizontal exactly when `y` solves `y' t = graphLiftField A γ (t, y t)`
(`TauCeti.hasDerivAt_graphLiftField_iff`). -/
noncomputable def graphLiftField (A : E × F → E →L[ℝ] F) (γ : ℝ → E) (p : ℝ × F) : F :=
  A (γ p.1, p.2) (deriv γ p.1)

@[simp]
theorem graphLiftField_apply (A : E × F → E →L[ℝ] F) (γ : ℝ → E) (p : ℝ × F) :
    graphLiftField A γ p = A (γ p.1, p.2) (deriv γ p.1) :=
  (rfl)

/-- The domain of the horizontal-lift equation of a connection given on `U ⊆ E × F` along a path
`γ` defined on a set `T` of times: the times `t ∈ T` and fibre coordinates `y` with
`(γ t, y) ∈ U`. -/
def graphLiftDomain (U : Set (E × F)) (γ : ℝ → E) (T : Set ℝ) : Set (ℝ × F) :=
  {p | p.1 ∈ T ∧ (γ p.1, p.2) ∈ U}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
@[simp]
theorem mem_graphLiftDomain {p : ℝ × F} :
    p ∈ graphLiftDomain U γ T ↔ p.1 ∈ T ∧ (γ p.1, p.2) ∈ U :=
  Iff.rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The domain of the horizontal-lift equation is the preimage of `U` under
`(t, y) ↦ (γ t, y)` on the times of `T`. -/
theorem graphLiftDomain_eq_inter_preimage :
    graphLiftDomain U γ T = T ×ˢ univ ∩ (fun p : ℝ × F ↦ (γ p.1, p.2)) ⁻¹' U := by
  ext
  simp

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Along a path continuous on an open set of times, the domain of the horizontal-lift equation
over an open set is open. -/
theorem isOpen_graphLiftDomain (hU : IsOpen U) (hγ : ContinuousOn γ T) (hT : IsOpen T) :
    IsOpen (graphLiftDomain U γ T) := by
  rw [graphLiftDomain_eq_inter_preimage]
  exact (hγ.prodMap continuousOn_id).isOpen_inter_preimage (hT.prod isOpen_univ) hU

/-- **Horizontal curves over a path.** For a path `γ` differentiable at `t`, the curve
`s ↦ (γ s, y s)` has at `t` the velocity `(γ' t, A (γ t, y t) (γ' t))`, the horizontal lift of
`γ' t` at `(γ t, y t)` for the graph connection of `A` (`TauCeti.horizontalLift_graphDistribution`),
exactly when `y` solves the horizontal-lift equation at `t`. -/
theorem hasDerivAt_graphLiftField_iff (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt y (graphLiftField A γ (t, y t)) t ↔
      HasDerivAt (fun s ↦ (γ s, y s)) (deriv γ t, A (γ t, y t) (deriv γ t)) t :=
  ⟨fun hy ↦ hγ.hasDerivAt.prodMk hy, fun h ↦ h.snd⟩

/-- The horizontal-lift field of a continuous family `A` along a `C¹` path is continuous on the
open set of times and fibre coordinates over `U`. -/
theorem continuousOn_graphLiftField (hA : ContinuousOn A U) (hγ : ContDiffOn ℝ 1 γ T)
    (hT : IsOpen T) : ContinuousOn (graphLiftField A γ) (graphLiftDomain U γ T) := by
  have hpt : ContinuousOn (fun p : ℝ × F ↦ (γ p.1, p.2)) (graphLiftDomain U γ T) :=
    (hγ.continuousOn.prodMap continuousOn_id).mono fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  exact (hA.comp hpt fun _ hp ↦ hp.2).clm_apply
    ((hγ.continuousOn_deriv_of_isOpen hT le_rfl).comp continuousOn_fst fun _ hp ↦ hp.1)

/-- **The horizontal-lift field is Lipschitz in the fibre coordinate, locally uniformly in time.**
For `A` locally Lipschitz on an open set `U` and a `C¹` path `γ` on an open set `T` of times, near
every point of `TauCeti.graphLiftDomain U γ T` the maps `y ↦ A (γ r, y) (γ' r)` share one
Lipschitz constant. -/
theorem exists_lipschitzOnWith_graphLiftField (hU : IsOpen U) (hA : LocallyLipschitzOn U A)
    (hγ : ContDiffOn ℝ 1 γ T) (hT : IsOpen T) {p : ℝ × F}
    (hp : p ∈ graphLiftDomain U γ T) :
    ∃ (K : ℝ≥0) (s : Set (ℝ × F)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun y ↦ graphLiftField A γ (r, y)) {y | (r, y) ∈ s} := by
  obtain ⟨K, s₀, hs₀, hK⟩ := hA hp.2
  rw [hU.nhdsWithin_eq hp.2] at hs₀
  -- Near `p.1` the velocity of `γ` is bounded by `M`.
  set M : ℝ≥0 := ‖deriv γ p.1‖₊ + 1
  have hdγ : ContinuousAt (deriv γ) p.1 :=
    (hγ.continuousOn_deriv_of_isOpen hT le_rfl).continuousAt (hT.mem_nhds hp.1)
  have hM : ∀ᶠ r in 𝓝 p.1, ‖deriv γ r‖ ≤ M := by
    filter_upwards [hdγ.norm.eventually (gt_mem_nhds (lt_add_one ‖deriv γ p.1‖))] with r hr
    simpa [M] using hr.le
  have hpt : ContinuousAt (fun q : ℝ × F ↦ (γ q.1, q.2)) p :=
    (hγ.continuousOn.continuousAt (hT.mem_nhds hp.1)).prodMap continuousAt_id
  refine ⟨K * M, {q | (γ q.1, q.2) ∈ s₀ ∧ ‖deriv γ q.1‖ ≤ M},
    inter_mem (hpt.preimage_mem_nhds hs₀) (continuousAt_fst.preimage_mem_nhds hM), fun r ↦ ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hA₁₂ : dist (A (γ r, y₁)) (A (γ r, y₂)) ≤ K * dist y₁ y₂ := by
    simpa [Prod.dist_eq] using hK.dist_le_mul _ hy₁.1 _ hy₂.1
  calc dist (graphLiftField A γ (r, y₁)) (graphLiftField A γ (r, y₂))
      = ‖(A (γ r, y₁) - A (γ r, y₂)) (deriv γ r)‖ := by simp [dist_eq_norm]
    _ ≤ ‖A (γ r, y₁) - A (γ r, y₂)‖ * ‖deriv γ r‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * dist y₁ y₂ * M := by
        rw [← dist_eq_norm]
        exact mul_le_mul hA₁₂ hy₁.2 (norm_nonneg _) (by positivity)
    _ = (K * M : ℝ≥0) * dist y₁ y₂ := by push_cast; ring

/-- **The maximal horizontal lift is horizontal.** For `A` locally Lipschitz on an open set `U` and
a `C¹` path `γ` on an open set `T` of times, along the maximal solution `y` of the horizontal-lift
equation through `y₀` at time `t₀` the curve `s ↦ (γ s, y s)` has velocity
`(γ' t, A (γ t, y t) (γ' t))`, the horizontal lift of `γ' t`, at every time `t` of the maximal
interval. -/
theorem hasDerivAt_prodMk_odeMaximalSolution_graphLiftField (hU : IsOpen U)
    (hA : LocallyLipschitzOn U A) (hγ : ContDiffOn ℝ 1 γ T) (hT : IsOpen T)
    (ht : t ∈ odeMaximalInterval (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀) :
    HasDerivAt (fun s ↦ (γ s,
        odeMaximalSolution (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀ s))
      (deriv γ t, A (γ t, odeMaximalSolution (graphLiftField A γ)
        (graphLiftDomain U γ T) t₀ y₀ t) (deriv γ t)) t :=
  (hasDerivAt_graphLiftField_iff ((hγ.differentiableOn one_ne_zero).differentiableAt
    (hT.mem_nhds (prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval ht).1))).1
    (hasDerivAt_odeMaximalSolution (fun _ hp ↦ exists_lipschitzOnWith_graphLiftField hU hA hγ hT hp)
      ht)

/-- **Horizontal lifts of the product connection keep the fibre coordinate fixed.** For the
product connection `A = 0`, the maximal horizontal lift of any path through `y₀`, over any set of
times and points, is constant equal to `y₀` on its maximal interval. -/
theorem odeMaximalSolution_graphLiftField_zero {S : Set (ℝ × F)}
    (ht : t ∈ odeMaximalInterval (graphLiftField 0 γ) S t₀ y₀) :
    odeMaximalSolution (graphLiftField 0 γ) S t₀ y₀ t = y₀ := by
  have hVL : ∀ p ∈ S, ∃ (K : ℝ≥0) (s : Set (ℝ × F)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun y ↦ graphLiftField 0 γ (r, y)) {y | (r, y) ∈ s} :=
    fun _ _ ↦ ⟨0, univ, univ_mem, fun _ ↦ by simp⟩
  have hd : ∀ s ∈ odeMaximalInterval (graphLiftField 0 γ) S t₀ y₀,
      HasDerivAt (odeMaximalSolution (graphLiftField 0 γ) S t₀ y₀) 0 s := fun s hs ↦ by
    simpa using hasDerivAt_odeMaximalSolution hVL hs
  rw [isOpen_odeMaximalInterval.is_const_of_deriv_eq_zero
    ordConnected_odeMaximalInterval.isPreconnected
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ (hd s hs).deriv) ht
    (self_mem_odeMaximalInterval_of_nonempty ⟨t, ht⟩), odeMaximalSolution_self]

/-- The horizontal-lift field along the reversed path `s ↦ γ (-s)` is the time reversal
`(t, y) ↦ -graphLiftField A γ (-t, y)` of the horizontal-lift field along `γ`. -/
theorem graphLiftField_comp_neg (A : E × F → E →L[ℝ] F) (γ : ℝ → E) (p : ℝ × F) :
    graphLiftField A (fun s ↦ γ (-s)) p = -graphLiftField A γ (-p.1, p.2) := by
  simp [deriv_comp_neg]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The domain of the horizontal-lift equation along the reversed path `s ↦ γ (-s)` over the
reflected set of times is the reflection `{(t, y) | (-t, y) ∈ graphLiftDomain U γ T}`. -/
theorem graphLiftDomain_comp_neg (U : Set (E × F)) (γ : ℝ → E) (T : Set ℝ) :
    graphLiftDomain U (fun s ↦ γ (-s)) (-T) = {p | (-p.1, p.2) ∈ graphLiftDomain U γ T} := by
  ext
  simp

/-- **Reversal of the maximal interval of horizontal lifts.** The times of the maximal horizontal
lift of the reversed path `s ↦ γ (-s)` through `y₀` at time `-t₀` are the negatives of those of
the maximal horizontal lift of `γ` through `y₀` at time `t₀`. -/
theorem neg_odeMaximalInterval_graphLiftField :
    -odeMaximalInterval (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀ =
      odeMaximalInterval (graphLiftField A fun s ↦ γ (-s))
        (graphLiftDomain U (fun s ↦ γ (-s)) (-T)) (-t₀) y₀ := by
  rw [funext (graphLiftField_comp_neg A γ), graphLiftDomain_comp_neg]
  exact neg_odeMaximalInterval

/-- **Reversal of maximal horizontal lifts.** For `A` locally Lipschitz on an open set `U` and a
`C¹` path `γ` on an open set `T` of times, running the maximal horizontal lift of `γ` through `y₀`
at time `t₀` backwards gives the maximal horizontal lift of the reversed path `s ↦ γ (-s)`, over
the reflected times `-T`, through `y₀` at time `-t₀`. -/
theorem odeMaximalSolution_graphLiftField_neg (hU : IsOpen U) (hA : LocallyLipschitzOn U A)
    (hγ : ContDiffOn ℝ 1 γ T) (hT : IsOpen T) (t : ℝ) :
    odeMaximalSolution (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀ (-t) =
      odeMaximalSolution (graphLiftField A fun s ↦ γ (-s))
        (graphLiftDomain U (fun s ↦ γ (-s)) (-T)) (-t₀) y₀ t := by
  rw [funext (graphLiftField_comp_neg A γ), graphLiftDomain_comp_neg]
  exact odeMaximalSolution_neg (fun _ hp ↦ exists_lipschitzOnWith_graphLiftField hU hA hγ hT hp) t

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Along a path continuous on a compact set `T` of times, the domain of the horizontal-lift
equation over a compact set `K` is compact. -/
theorem isCompact_graphLiftDomain (hT : IsCompact T) (hγ : ContinuousOn γ T) {K : Set (E × F)}
    (hK : IsCompact K) : IsCompact (graphLiftDomain K γ T) := by
  refine (hT.prod (hK.image continuous_snd)).of_isClosed_subset ?_
    fun p hp ↦ ⟨hp.1, (γ p.1, p.2), hp.2, rfl⟩
  rw [graphLiftDomain_eq_inter_preimage]
  exact (hγ.prodMap continuousOn_id).preimage_isClosed_of_isClosed
    (hT.isClosed.prod isClosed_univ) hK.isClosed

variable [CompleteSpace F]

/-- **A horizontal lift trapped in a compact set extends through a finite time.** Let `A` be locally
Lipschitz on an open set `U`, let `γ` be `C¹` on an open set `T` containing `[t₀, b]`, and let
`(γ t₀, y₀) ∈ U`. If, at the times of `[t₀, b)` where it is defined, the maximal horizontal lift
`s ↦ (γ s, y s)` through `(γ t₀, y₀)` lies in one compact subset `K` of `U`, then it is defined at
the finite time `b`. -/
theorem mem_odeMaximalInterval_graphLiftField_of_isCompact_of_mapsTo_Ico (hU : IsOpen U)
    (hA : LocallyLipschitzOn U A) (hγ : ContDiffOn ℝ 1 γ T) (hT : IsOpen T) {b : ℝ}
    (hb : t₀ ≤ b) (hbT : Icc t₀ b ⊆ T) (h₀ : (γ t₀, y₀) ∈ U) {K : Set (E × F)} (hK : IsCompact K)
    (hKU : K ⊆ U)
    (hmaps : MapsTo
      (fun t ↦ (γ t, odeMaximalSolution (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀ t))
      (odeMaximalInterval (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀ ∩ Ico t₀ b)
      K) :
    b ∈ odeMaximalInterval (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀ :=
  mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico
    (fun _ hp ↦ exists_lipschitzOnWith_graphLiftField hU hA hγ hT hp)
    (isOpen_graphLiftDomain hU hγ.continuousOn hT)
    (continuousOn_graphLiftField hA.continuousOn hγ hT) ⟨hbT ⟨le_rfl, hb⟩, h₀⟩ hb
    (isCompact_graphLiftDomain isCompact_Icc (hγ.continuousOn.mono hbT) hK)
    (fun _ hp ↦ ⟨hbT hp.1, hKU hp.2⟩)
    fun _ ht ↦ ⟨Ico_subset_Icc_self ht.2, hmaps ht⟩

/-- **A horizontal lift trapped in a compact set extends through a finite time in the past.** Let
`A` be locally Lipschitz on an open set `U`, let `γ` be `C¹` on an open set `T` containing
`[a, t₀]`, and let `(γ t₀, y₀) ∈ U`. If, at the times of `(a, t₀]` where it is defined, the maximal
horizontal lift through `(γ t₀, y₀)` lies in one compact subset `K` of `U`, then it is defined at
the finite time `a`. -/
theorem mem_odeMaximalInterval_graphLiftField_of_isCompact_of_mapsTo_Ioc (hU : IsOpen U)
    (hA : LocallyLipschitzOn U A) (hγ : ContDiffOn ℝ 1 γ T) (hT : IsOpen T) {a : ℝ}
    (ha : a ≤ t₀) (haT : Icc a t₀ ⊆ T) (h₀ : (γ t₀, y₀) ∈ U) {K : Set (E × F)} (hK : IsCompact K)
    (hKU : K ⊆ U)
    (hmaps : MapsTo
      (fun t ↦ (γ t, odeMaximalSolution (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀ t))
      (odeMaximalInterval (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀ ∩ Ioc a t₀)
      K) :
    a ∈ odeMaximalInterval (graphLiftField A γ) (graphLiftDomain U γ T) t₀ y₀ :=
  mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ioc
    (fun _ hp ↦ exists_lipschitzOnWith_graphLiftField hU hA hγ hT hp)
    (isOpen_graphLiftDomain hU hγ.continuousOn hT)
    (continuousOn_graphLiftField hA.continuousOn hγ hT) ⟨haT ⟨ha, le_rfl⟩, h₀⟩ ha
    (isCompact_graphLiftDomain isCompact_Icc (hγ.continuousOn.mono haT) hK)
    (fun _ hp ↦ ⟨haT hp.1, hKU hp.2⟩)
    fun _ ht ↦ ⟨Ioc_subset_Icc_self ht.2, hmaps ht⟩

/-- **Concatenation of maximal horizontal lifts.** Let `A` be locally Lipschitz on an open set
`U`, and let `γ₁` and `γ₂` be `C¹` paths on open sets `T₁` and `T₂` of times which meet at a time
`s ∈ T₂`, `γ₂ s = γ₁ s`. Let `a < t₀ < s < b`, and let the maximal horizontal lift `y₁` of `γ₁`
through `(γ₁ t₀, y₀)` be defined at `s`. A curve `y` with `y t₀ = y₀`, continuous at `s`, whose
points `(γ₁ t, y t)` lie in `U` and which is horizontal over `γ₁` on `Ioo a s`, and whose points
`(γ₂ t, y t)` lie in `U` and which is horizontal over `γ₂` on `Ioo s b`, is on `Ioo a b` the
concatenation of `y₁` up to `s` with the maximal horizontal lift of `γ₂` through `(γ₂ s, y₁ s)`
at time `s`. -/
theorem eqOn_ite_odeMaximalSolution_graphLiftField (hU : IsOpen U) (hA : LocallyLipschitzOn U A)
    {γ₁ γ₂ : ℝ → E} {T₁ T₂ : Set ℝ} (hγ₁ : ContDiffOn ℝ 1 γ₁ T₁) (hT₁ : IsOpen T₁)
    (hγ₂ : ContDiffOn ℝ 1 γ₂ T₂) (hT₂ : IsOpen T₂) {s a b : ℝ} (hsT₂ : s ∈ T₂)
    (hγs : γ₂ s = γ₁ s)
    (hs₁ : s ∈ odeMaximalInterval (graphLiftField A γ₁) (graphLiftDomain U γ₁ T₁) t₀ y₀)
    (ha : a < t₀) (ht₀ : t₀ < s) (hb : s < b)
    (hy₁ : ∀ t ∈ Ioo a s,
      HasDerivAt y (graphLiftField A γ₁ (t, y t)) t ∧ (t, y t) ∈ graphLiftDomain U γ₁ T₁)
    (hy₀ : y t₀ = y₀) (hyc : ContinuousAt y s)
    (hy₂ : ∀ t ∈ Ioo s b,
      HasDerivAt y (graphLiftField A γ₂ (t, y t)) t ∧ (t, y t) ∈ graphLiftDomain U γ₂ T₂) :
    EqOn y (fun r ↦ if r ≤ s then
        odeMaximalSolution (graphLiftField A γ₁) (graphLiftDomain U γ₁ T₁) t₀ y₀ r else
        odeMaximalSolution (graphLiftField A γ₂) (graphLiftDomain U γ₂ T₂) s
          (odeMaximalSolution (graphLiftField A γ₁) (graphLiftDomain U γ₁ T₁) t₀ y₀ s) r)
      (Ioo a b) := by
  have hVL₂ := fun p (hp : p ∈ graphLiftDomain U γ₂ T₂) ↦
    exists_lipschitzOnWith_graphLiftField hU hA hγ₂ hT₂ hp
  have hopen₂ := isOpen_graphLiftDomain hU hγ₂.continuousOn hT₂
  have hcont₂ := continuousOn_graphLiftField hA.continuousOn hγ₂ hT₂
  -- The junction point `(s, y₁ s)` lies in the domain of the equation along `γ₂`.
  have hmem : (s, odeMaximalSolution (graphLiftField A γ₁) (graphLiftDomain U γ₁ T₁) t₀ y₀ s) ∈
      graphLiftDomain U γ₂ T₂ :=
    ⟨hsT₂, hγs ▸ (prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval hs₁).2⟩
  exact eqOn_ite_odeMaximalSolution
    (fun _ hp ↦ exists_lipschitzOnWith_graphLiftField hU hA hγ₁ hT₁ hp) hVL₂ hs₁
    ((self_mem_odeMaximalInterval_iff hopen₂ hcont₂ hVL₂).2 hmem)
    (hcont₂.continuousAt (hopen₂.mem_nhds hmem)) ha ht₀ hb hy₁ hy₀ hyc hy₂

end Lift

end TauCeti
