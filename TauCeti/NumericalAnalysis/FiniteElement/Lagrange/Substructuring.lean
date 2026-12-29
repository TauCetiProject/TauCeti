/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.SchurComplement
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.OverlappingDecomposition
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues

/-!
# Discrete harmonic functions and the interface Schur complement

Nonoverlapping domain decomposition methods distribute the cells of a mesh of `Ω` among subdomains
`Ω_j`. Here this is a map `c` that sends each cell to its subdomain. The *interface* `Γ` is the set
of points that lie in closed cells of two different subdomains. Let `V_h` be the Lagrange functions
of positive degree in `H¹₀(Ω)`, and let `V_j` be the functions of `V_h` that vanish on all cells
outside `Ω_j`.

* A function of `V_h` vanishes on `Γ` if and only if it vanishes at the nodes in `Γ`, and if and
  only if it is a sum of functions in the `V_j`
  (`TauCeti.SimplicialMesh.mem_iSup_localLagrangeSubmoduleW1p0_iff_eqOn_interface`,
  `TauCeti.SimplicialMesh.interfaceTrace_eq_zero_iff`).
* A function of `V_h` is *discrete harmonic* if its gradient is orthogonal in `L²` to the gradients
  of all functions in all `V_j`. For all values at the nodes in `Γ` inside `Ω` there is exactly one
  discrete harmonic function with these values, their discrete harmonic extension
  (`TauCeti.SimplicialMesh.discreteHarmonicExtension`). It has the least energy `‖∇v‖²` among the
  functions of `V_h` with these values, in `Ω`
  (`TauCeti.SimplicialMesh.interfaceSchurComplement_self_le`) and in each `Ω_j` separately
  (`TauCeti.SimplicialMesh.sum_norm_gradient_discreteHarmonicExtension_sq_le`).
* The *Schur complement* `S_h` is the energy inner product of the discrete harmonic extensions
  (`TauCeti.SimplicialMesh.interfaceSchurComplement`), a positive definite form on the values at the
  nodes of the interface.
* The Galerkin problem for `-Δu = f` is equivalent to one equation with the form `S_h` for the
  values on the interface together with independent problems in the subdomains
  (`TauCeti.SimplicialMesh.isGalerkinSolution_iff_interfaceSchurComplement`).

Iterative substructuring methods such as BPS, Neumann–Neumann and BDDC are preconditioners for
`S_h`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.5.
* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Chapter 4.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} (M : SimplicialMesh d) {ι : Type*} (c : Fin M.numCells → ι)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The interface -/

/-- The interface of the decomposition of a mesh into subdomains, where `c i` is the subdomain of
the cell `i`: the points that lie in closed cells of two different subdomains. -/
def interface : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ i j, c i ≠ c j ∧ x ∈ (M.cell i).closedInterior ∧ x ∈ (M.cell j).closedInterior}

/-- A point lies on the interface if it lies in closed cells of two different subdomains. -/
@[simp]
theorem mem_interface_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ M.interface c ↔
      ∃ i j, c i ≠ c j ∧ x ∈ (M.cell i).closedInterior ∧ x ∈ (M.cell j).closedInterior := .rfl

variable (k) in
/-- The global nodes of degree `k` on the interface that lie inside the mesh domain. -/
def interfaceNodes : Set (EuclideanSpace ℝ (Fin d)) :=
  M.globalNodes k ∩ M.domainOpens ∩ M.interface c

/-- The interface nodes are the global nodes inside the mesh domain that lie on the interface. -/
@[simp]
theorem mem_interfaceNodes_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ M.interfaceNodes k c ↔ (x ∈ M.globalNodes k ∧ x ∈ M.domainOpens) ∧ x ∈ M.interface c :=
  .rfl

/-- There are finitely many interface nodes. -/
instance finite_interfaceNodes : Finite (M.interfaceNodes k c) :=
  ((M.finite_globalNodes k).subset fun _ (hx : _ ∈ M.interfaceNodes k c) ↦ hx.1.1).to_subtype

/-! ### Functions that vanish on the interface -/

variable {c}

/-- A function in the span of the local spaces of the subdomains is represented by a Lagrange
function that vanishes on the interface. -/
private theorem exists_eqOn_interface_of_mem_iSup {u : W1p0 volume M.domainOpens p}
    (hu : u ∈ ⨆ j, M.localLagrangeSubmoduleW1p0 k p (c ⁻¹' {j})) :
    ∃ v : M.lagrangeSpace k, (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u ∧
      EqOn v.val 0 (M.interface c) := by
  induction hu using Submodule.iSup_induction' with
  | mem j u hu =>
    rw [mem_localLagrangeSubmoduleW1p0_iff] at hu
    obtain ⟨v, hv⟩ := (M.lagrangeEquivW1p k p).surjective
      ⟨u, M.mem_lagrangeSubmoduleW1p0_iff.1 hu.1⟩
    have hvu : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u :=
      congrArg Subtype.val hv
    have h0 {i} (hi : c i ≠ j) : EqOn v.val 0 (M.cell i).closedInterior := by
      rw [← M.restrictL_lagrangeEquivW1p_eq_zero_iff (p := p), hvu]
      exact hu.2 i hi
    refine ⟨v, hvu, fun x ⟨i, i', hii', hi, hi'⟩ ↦ ?_⟩
    by_cases h : c i = j
    · exact h0 (fun h' ↦ hii' (h.trans h'.symm)) hi'
    · exact h0 h hi
  | zero => exact ⟨0, by simp, fun _ _ ↦ rfl⟩
  | add u u' _ _ h h' =>
    obtain ⟨v, hv, hv0⟩ := h
    obtain ⟨v', hv', hv0'⟩ := h'
    refine ⟨v + v', by simp [hv, hv'], fun x hx ↦ ?_⟩
    simp [hv0 hx, hv0' hx]

/-- **Functions that vanish on the interface**, in terms of nodal values. Let `v` be a Lagrange
function representing `u ∈ W^{1,p}_0`, `p < ∞`. Then `u` is a sum of finite element functions
supported in single subdomains if and only if `v` vanishes at the interface nodes. -/
theorem mem_iSup_localLagrangeSubmoduleW1p0_iff_eqOn_interfaceNodes (hp : p ≠ ∞)
    {v : M.lagrangeSpace k} {u : W1p0 volume M.domainOpens p}
    (hvu : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u) :
    u ∈ ⨆ j, M.localLagrangeSubmoduleW1p0 k p (c ⁻¹' {j}) ↔
      EqOn v.val 0 (M.interfaceNodes k c) := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ M.mem_iSup_localLagrangeSubmoduleW1p0 hp hvu fun a ha hva ↦ ?_⟩
  · obtain ⟨v', hv', h0⟩ := M.exists_eqOn_interface_of_mem_iSup hu
    obtain rfl : v' = v := (M.lagrangeEquivW1p k p).injective (Subtype.ext (hv'.trans hvu.symm))
    exact h0.mono fun a ha ↦ ha.2
  · -- A node off the interface has all the cells around it in one subdomain.
    obtain ⟨i, hi⟩ := M.mem_domain.1 (interior_subset (M.coe_domainOpens ▸ ha.2))
    exact ⟨c i, fun i' hi' ↦ by_contra fun h ↦ hva (hv ⟨ha, i', i, h, hi', hi⟩)⟩

/-- **Functions that vanish on the interface.** Let `v` be a Lagrange function representing
`u ∈ W^{1,p}_0`, `p < ∞`. Then `u` is a sum of finite element functions supported in single
subdomains if and only if `v` vanishes on the interface. -/
theorem mem_iSup_localLagrangeSubmoduleW1p0_iff_eqOn_interface (hp : p ≠ ∞)
    {v : M.lagrangeSpace k} {u : W1p0 volume M.domainOpens p}
    (hvu : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u) :
    u ∈ ⨆ j, M.localLagrangeSubmoduleW1p0 k p (c ⁻¹' {j}) ↔ EqOn v.val 0 (M.interface c) := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ (M.mem_iSup_localLagrangeSubmoduleW1p0_iff_eqOn_interfaceNodes
    hp hvu).2 (hv.mono fun a ha ↦ ha.2)⟩
  obtain ⟨v', hv', h0⟩ := M.exists_eqOn_interface_of_mem_iSup hu
  obtain rfl : v' = v := (M.lagrangeEquivW1p k p).injective (Subtype.ext (hv'.trans hvu.symm))
  exact h0

/-! ### Values at the interface nodes -/

variable (k p c) in
/-- The values at the interface nodes of a Lagrange finite element function in `W^{1,p}_0`. -/
def interfaceTrace :
    M.lagrangeSubmoduleW1p0 k M.domainOpens p →ₗ[ℝ] (M.interfaceNodes k c → ℝ) :=
  LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ (M.lagrangeSpace k).subtype ∘ₗ
    (M.lagrangeEquivW1p k p).symm.toLinearMap ∘ₗ
      (W1p0 volume M.domainOpens p).subtype.restrict fun _ hu ↦ M.mem_lagrangeSubmoduleW1p0_iff.1 hu

/-- The interface values of a finite element function are the values of the Lagrange function that
represents it. -/
theorem interfaceTrace_apply {v : M.lagrangeSpace k} {u : M.lagrangeSubmoduleW1p0 k M.domainOpens p}
    (hvu : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u.val)
    (a : M.interfaceNodes k c) : M.interfaceTrace k c p u a = v.val a := by
  have h : (W1p0 volume M.domainOpens p).subtype.restrict
      (fun _ hu ↦ M.mem_lagrangeSubmoduleW1p0_iff.1 hu) u = M.lagrangeEquivW1p k p v :=
    Subtype.ext hvu.symm
  simp [interfaceTrace, h, LinearMap.funLeft_apply]

/-- Every finite element function in `W^{1,p}_0` is represented by a Lagrange function. -/
private theorem exists_lagrangeEquivW1p_eq (u : M.lagrangeSubmoduleW1p0 k M.domainOpens p) :
    ∃ v : M.lagrangeSpace k, (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) =
      (u : W1p0 volume M.domainOpens p) := by
  obtain ⟨v, hv⟩ := (M.lagrangeEquivW1p k p).surjective
    ⟨_, M.mem_lagrangeSubmoduleW1p0_iff.1 u.property⟩
  exact ⟨v, congrArg Subtype.val hv⟩

/-- The interface values of a finite element function vanish if and only if it is a sum of finite
element functions supported in single subdomains. -/
theorem interfaceTrace_eq_zero_iff (hp : p ≠ ∞)
    {u : M.lagrangeSubmoduleW1p0 k M.domainOpens p} :
    M.interfaceTrace k c p u = 0 ↔
      (u : W1p0 volume M.domainOpens p) ∈ ⨆ j, M.localLagrangeSubmoduleW1p0 k p (c ⁻¹' {j}) := by
  obtain ⟨v, hv⟩ := M.exists_lagrangeEquivW1p_eq u
  rw [M.mem_iSup_localLagrangeSubmoduleW1p0_iff_eqOn_interfaceNodes hp hv, funext_iff,
    Subtype.forall]
  exact forall₂_congr fun a ha ↦ by rw [M.interfaceTrace_apply hv ⟨a, ha⟩]; rfl

variable (c) in
/-- For `p < ∞` and positive degree, all values at the interface nodes are attained by finite
element functions in `W^{1,p}_0`. -/
theorem interfaceTrace_surjective (hp : p ≠ ∞) (hk : 0 < k) :
    Function.Surjective (M.interfaceTrace k c p) := by
  classical
  intro φ
  obtain ⟨v, hv, hvφ⟩ := M.exists_mem_lagrangeSpace_eqOn_nodes hk
    fun x ↦ if h : x ∈ M.interfaceNodes k c then φ ⟨x, h⟩ else 0
  have h0 : EqOn v 0 (frontier M.domain) := by
    refine (M.eqOn_frontier_iff_eqOn_globalNodes hk hv (zero_mem _)).2 fun a ha ↦ ?_
    refine (hvφ ha.1).trans (dite_eq_right fun h ↦ ?_)
    exact disjoint_interior_frontier.notMem_of_mem_left (M.coe_domainOpens ▸ h.1.2) ha.2
  refine ⟨⟨⟨_, M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp ⟨v, hv⟩ h0⟩,
    M.mem_lagrangeSubmoduleW1p0_iff.2 (SetLike.coe_mem _)⟩, funext fun a ↦ ?_⟩
  rw [M.interfaceTrace_apply (v := ⟨v, hv⟩) rfl]
  exact (hvφ a.property.1.1).trans (dite_eq_left a.property)

/-- A linear functional on the finite element space vanishes on the functions with zero interface
values if and only if it vanishes on the local space of every subdomain. -/
private theorem forall_mem_ker_interfaceTrace_iff (hp : p ≠ ∞)
    (ℓ : M.lagrangeSubmoduleW1p0 k M.domainOpens p →ₗ[ℝ] ℝ) :
    (∀ w ∈ (M.interfaceTrace k c p).ker, ℓ w = 0) ↔
      ∀ j, ∀ w (hw : w ∈ M.localLagrangeSubmoduleW1p0 k p (c ⁻¹' {j})),
        ℓ ⟨w, M.localLagrangeSubmoduleW1p0_le _ hw⟩ = 0 := by
  refine ⟨fun h j w hw ↦ h _ ((M.interfaceTrace_eq_zero_iff hp).2
    (Submodule.mem_iSup_of_mem j hw)), fun h w hw ↦ ?_⟩
  have hle : ⨆ j, M.localLagrangeSubmoduleW1p0 k p (c ⁻¹' {j}) ≤
      ℓ.ker.map (M.lagrangeSubmoduleW1p0 k M.domainOpens p).subtype :=
    iSup_le fun j w hw ↦ ⟨_, h j w hw, rfl⟩
  obtain ⟨w', hw', h'⟩ := hle ((M.interfaceTrace_eq_zero_iff hp).1 hw)
  exact (congrArg ℓ (Subtype.ext h')).symm.trans hw'

/-- A sum of functions supported in single subdomains agrees on the subdomain `j` with one function
supported in `j`. -/
private theorem exists_mem_local_restrictL_eq {u : W1p0 volume M.domainOpens p}
    (hu : u ∈ ⨆ j, M.localLagrangeSubmoduleW1p0 k p (c ⁻¹' {j})) (j : ι) :
    ∃ r ∈ M.localLagrangeSubmoduleW1p0 k p (c ⁻¹' {j}), ∀ i, c i = j →
      W1p.restrictL (M.cellOpen_le_domainOpens i) r.val =
        W1p.restrictL (M.cellOpen_le_domainOpens i) u.val := by
  induction hu using Submodule.iSup_induction' with
  | mem j' u hu =>
    by_cases hj : j' = j
    · exact ⟨u, hj ▸ hu, fun _ _ ↦ rfl⟩
    · refine ⟨0, zero_mem _, fun i hi ↦ ?_⟩
      rw [(M.mem_localLagrangeSubmoduleW1p0_iff.1 hu).2 i fun h ↦ hj (h.symm.trans hi)]
      exact map_zero _
  | zero => exact ⟨0, zero_mem _, fun _ _ ↦ rfl⟩
  | add u u' _ _ h h' =>
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨r', hr', h'⟩ := h'
    refine ⟨r + r', add_mem hr hr', fun i hi ↦ ?_⟩
    simp only [Submodule.coe_add, map_add, h i hi, h' i hi]

/-! ### The discrete harmonic extension -/

variable (k) in
/-- The energy inner product `⟪∇u, ∇v⟫` of `-Δ` on the Lagrange functions of degree `k` in `H¹₀` of
the mesh domain. -/
def lagrangeDirichletForm :
    LinearMap.BilinForm ℝ (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) :=
  let G := W1p.gradient.toLinearMap ∘ₗ (W1p0 volume M.domainOpens 2).subtype ∘ₗ
    (M.lagrangeSubmoduleW1p0 k M.domainOpens 2).subtype
  (innerₗ _).compl₁₂ G G

/-- The energy inner product is the `L²` inner product of the gradients. -/
@[simp]
theorem lagrangeDirichletForm_apply (u v : M.lagrangeSubmoduleW1p0 k M.domainOpens 2) :
    M.lagrangeDirichletForm k u v =
      ⟪W1p.gradient u.val.val, W1p.gradient v.val.val⟫_ℝ := (rfl)

/-- The energy inner product is symmetric. -/
theorem isSymm_lagrangeDirichletForm : (M.lagrangeDirichletForm k).IsSymm :=
  ⟨fun u v ↦ by
    rw [lagrangeDirichletForm_apply, lagrangeDirichletForm_apply, real_inner_comm]⟩

/-- The energy inner product is positive definite in positive dimension. -/
theorem lagrangeDirichletForm_self_pos [NeZero d] {u : M.lagrangeSubmoduleW1p0 k M.domainOpens 2}
    (hu : u ≠ 0) : 0 < M.lagrangeDirichletForm k u u := by
  rw [lagrangeDirichletForm_apply, real_inner_self_pos]
  exact fun h ↦ hu (Subtype.ext (W1p0.eq_zero_of_gradient_eq_zero (by simp) h))

/-- The energy inner product separates every subspace. -/
private theorem lagrangeDirichletForm_separating [NeZero d]
    (W : Submodule ℝ (M.lagrangeSubmoduleW1p0 k M.domainOpens 2)) :
    ∀ w ∈ W, (∀ v ∈ W, M.lagrangeDirichletForm k w v = 0) → w = 0 :=
  fun w hw h ↦ by_contra fun hw0 ↦ (M.lagrangeDirichletForm_self_pos hw0).ne' (h w hw)

/-- A shortcut: without it, instance search for the abstract Schur complement times out. -/
local instance (priority := 1100) : AddCommGroup (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) :=
  Submodule.addCommGroup _

variable [NeZero d] (hk : 0 < k)

variable (c) in
/-- The discrete harmonic extension of values at the interface nodes: the finite element function
in `H¹₀` with these values whose gradient is orthogonal to the gradients of the finite element
functions supported in single subdomains. -/
def discreteHarmonicExtension :
    (M.interfaceNodes k c → ℝ) →ₗ[ℝ] M.lagrangeSubmoduleW1p0 k M.domainOpens 2 :=
  (M.lagrangeDirichletForm k).harmonicExtension (M.interfaceTrace_surjective c (by simp) hk)
    (M.lagrangeDirichletForm_separating _)

/-- The discrete harmonic extension has the given values at the interface nodes. -/
@[simp]
theorem interfaceTrace_discreteHarmonicExtension (φ : M.interfaceNodes k c → ℝ) :
    M.interfaceTrace k c 2 (M.discreteHarmonicExtension c hk φ) = φ :=
  LinearMap.BilinForm.apply_harmonicExtension ..

/-- **Existence and uniqueness of the discrete harmonic extension**: it is the only finite element
function in `H¹₀` with the given values at the interface nodes whose gradient is orthogonal to the
gradients of the functions in all local spaces. -/
theorem discreteHarmonicExtension_eq_iff {φ : M.interfaceNodes k c → ℝ}
    {z : M.lagrangeSubmoduleW1p0 k M.domainOpens 2} :
    M.discreteHarmonicExtension c hk φ = z ↔ M.interfaceTrace k c 2 z = φ ∧
      ∀ j, ∀ w ∈ M.localLagrangeSubmoduleW1p0 k 2 (c ⁻¹' {j}),
        ⟪W1p.gradient z.val.val, W1p.gradient w.val⟫_ℝ = 0 := by
  rw [discreteHarmonicExtension, LinearMap.BilinForm.harmonicExtension_eq_iff,
    M.forall_mem_ker_interfaceTrace_iff (by simp)]
  simp only [lagrangeDirichletForm_apply]

/-- The gradient of a discrete harmonic extension is orthogonal to the gradients of the finite
element functions supported in one subdomain. -/
theorem inner_gradient_discreteHarmonicExtension_eq_zero (φ : M.interfaceNodes k c → ℝ) {j : ι}
    {w : W1p0 volume M.domainOpens 2} (hw : w ∈ M.localLagrangeSubmoduleW1p0 k 2 (c ⁻¹' {j})) :
    ⟪W1p.gradient (M.discreteHarmonicExtension c hk φ).val.val,
      W1p.gradient w.val⟫_ℝ = 0 :=
  ((M.discreteHarmonicExtension_eq_iff hk).1 rfl).2 j w hw

/-- **Discrete harmonic extensions minimize the energy in every subdomain.** Among the finite
element functions `v` in `H¹₀` with given values at the interface nodes, the discrete harmonic
extension has the least energy `∑ i, ‖∇v‖²_{L²(K_i)}` over the cells `K_i` of each subdomain. -/
theorem sum_norm_gradient_discreteHarmonicExtension_sq_le [DecidableEq ι]
    (v : M.lagrangeSubmoduleW1p0 k M.domainOpens 2) (j : ι) :
    ∑ i with c i = j, ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
        (M.discreteHarmonicExtension c hk (M.interfaceTrace k c 2 v)).val.val)‖ ^ 2 ≤
      ∑ i with c i = j,
        ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) v.val.val)‖ ^ 2 := by
  set z := M.discreteHarmonicExtension c hk (M.interfaceTrace k c 2 v)
  have hvz : M.interfaceTrace k c 2 (v - z) = 0 := by simp [z]
  obtain ⟨r, hr, hrv⟩ := M.exists_mem_local_restrictL_eq
    ((M.interfaceTrace_eq_zero_iff (by simp)).1 hvz) j
  -- `z + r` is `v` on the subdomain `j` and `z` on the others, and its energy is at least that of
  -- `z`, by orthogonality.
  have hle : ‖W1p.gradient z.val.val‖ ^ 2 ≤ ‖W1p.gradient (z.val.val + r.val)‖ ^ 2 := by
    rw [map_add, norm_add_sq_real, M.inner_gradient_discreteHarmonicExtension_eq_zero hk _ hr]
    linarith [sq_nonneg ‖W1p.gradient r.val‖]
  have hin (i) (hi : c i = j) : W1p.restrictL (M.cellOpen_le_domainOpens i) (z.val.val + r.val) =
      W1p.restrictL (M.cellOpen_le_domainOpens i) v.val.val := by
    rw [map_add, hrv i hi, ← map_add]
    simp
  have hout (i) (hi : c i ≠ j) : W1p.restrictL (M.cellOpen_le_domainOpens i) (z.val.val + r.val) =
      W1p.restrictL (M.cellOpen_le_domainOpens i) z.val.val := by
    rw [map_add, (M.mem_localLagrangeSubmoduleW1p0_iff.1 hr).2 i hi, add_zero]
  rw [M.norm_gradient_sq_eq_sum, M.norm_gradient_sq_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not _ (c · = j),
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (c · = j))
      (f := fun i ↦ ‖W1p.gradient (W1p.restrictL _ (z.val.val + r.val))‖ ^ 2)] at hle
  rw [Finset.sum_congr rfl fun i hi ↦ congrArg (‖W1p.gradient ·‖ ^ 2)
      (hin i (Finset.mem_filter.1 hi).2),
    Finset.sum_congr rfl fun i hi ↦ congrArg (‖W1p.gradient ·‖ ^ 2)
      (hout i (Finset.mem_filter.1 hi).2)] at hle
  exact le_of_add_le_add_right hle

/-! ### The Schur complement -/

variable (c) in
/-- The Schur complement `S_h` of the energy inner product of `-Δ` on the interface: the energy
inner product of the discrete harmonic extensions of two families of values at the interface
nodes. -/
def interfaceSchurComplement : LinearMap.BilinForm ℝ (M.interfaceNodes k c → ℝ) :=
  (M.lagrangeDirichletForm k).schurComplement (M.interfaceTrace_surjective c (by simp) hk)
    (M.lagrangeDirichletForm_separating _)

/-- The Schur complement is the energy inner product of discrete harmonic extensions. -/
theorem interfaceSchurComplement_apply (φ ψ : M.interfaceNodes k c → ℝ) :
    M.interfaceSchurComplement c hk φ ψ =
      ⟪W1p.gradient (M.discreteHarmonicExtension c hk φ).val.val,
        W1p.gradient (M.discreteHarmonicExtension c hk ψ).val.val⟫_ℝ :=
  LinearMap.BilinForm.schurComplement_apply ..

/-- In the second argument of the Schur complement, the discrete harmonic extension can be replaced
by any finite element function with the same values at the interface nodes. -/
@[simp]
theorem interfaceSchurComplement_apply_interfaceTrace (φ : M.interfaceNodes k c → ℝ)
    (v : M.lagrangeSubmoduleW1p0 k M.domainOpens 2) :
    M.interfaceSchurComplement c hk φ (M.interfaceTrace k c 2 v) =
      ⟪W1p.gradient (M.discreteHarmonicExtension c hk φ).val.val,
        W1p.gradient v.val.val⟫_ℝ :=
  LinearMap.BilinForm.schurComplement_apply_apply ..

variable (c) in
/-- The Schur complement is symmetric. -/
theorem isSymm_interfaceSchurComplement : (M.interfaceSchurComplement c hk).IsSymm :=
  M.isSymm_lagrangeDirichletForm.schurComplement _ _

/-- The Schur complement is positive definite. -/
theorem interfaceSchurComplement_self_pos {φ : M.interfaceNodes k c → ℝ} (hφ : φ ≠ 0) :
    0 < M.interfaceSchurComplement c hk φ φ := by
  have h : M.discreteHarmonicExtension c hk φ ≠ 0 := fun h ↦ hφ <| by
    rw [← M.interfaceTrace_discreteHarmonicExtension hk φ, h, map_zero]
  rw [interfaceSchurComplement_apply, ← lagrangeDirichletForm_apply]
  exact M.lagrangeDirichletForm_self_pos h

/-- **The minimum property of the Schur complement.** The value of the Schur complement at the
interface values of a finite element function `v` in `H¹₀` is at most the energy `‖∇v‖²`. Equality
holds for the discrete harmonic extension, by
`TauCeti.SimplicialMesh.interfaceSchurComplement_apply`. -/
theorem interfaceSchurComplement_self_le (v : M.lagrangeSubmoduleW1p0 k M.domainOpens 2) :
    M.interfaceSchurComplement c hk (M.interfaceTrace k c 2 v) (M.interfaceTrace k c 2 v) ≤
      ‖W1p.gradient v.val.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← lagrangeDirichletForm_apply]
  exact M.isSymm_lagrangeDirichletForm.schurComplement_apply_self_le _ _
    (fun w _ ↦ by rw [lagrangeDirichletForm_apply]; exact real_inner_self_nonneg) v

/-- The reduction of a variational equation for the energy inner product to the interface. -/
private theorem forall_lagrangeDirichletForm_eq_iff (u : M.lagrangeSubmoduleW1p0 k M.domainOpens 2)
    (ℓ : M.lagrangeSubmoduleW1p0 k M.domainOpens 2 →ₗ[ℝ] ℝ) :
    (∀ v, M.lagrangeDirichletForm k u v = ℓ v) ↔
      (∀ ψ, M.interfaceSchurComplement c hk (M.interfaceTrace k c 2 u) ψ =
        ℓ (M.discreteHarmonicExtension c hk ψ)) ∧
      ∀ j, ∀ w (hw : w ∈ M.localLagrangeSubmoduleW1p0 k 2 (c ⁻¹' {j})),
        M.lagrangeDirichletForm k u ⟨w, M.localLagrangeSubmoduleW1p0_le _ hw⟩ =
          ℓ ⟨w, M.localLagrangeSubmoduleW1p0_le _ hw⟩ := by
  have hker := M.forall_mem_ker_interfaceTrace_iff (c := c) (by simp)
    (M.lagrangeDirichletForm k u - ℓ)
  simp only [LinearMap.sub_apply, sub_eq_zero] at hker
  rw [← hker]
  exact M.isSymm_lagrangeDirichletForm.forall_apply_eq_iff_schurComplement _ _

/-- **Reduction of the Galerkin problem to the interface.** A finite element function `u` in `H¹₀`
is the Galerkin solution of `-Δu = f` if and only if its values on the interface solve the equation
`S_h(u, ψ) = ∫ f E ψ` for all `ψ`, where `E` is the discrete harmonic extension, and `u` satisfies
the Galerkin equation for the test functions supported in single subdomains. -/
theorem isGalerkinSolution_iff_interfaceSchurComplement
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {u : M.lagrangeSubmoduleW1p0 k M.domainOpens 2} :
    IsGalerkinSolution (fun _ ↦ 1) 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) u ↔
      (∀ ψ, M.interfaceSchurComplement c hk (M.interfaceTrace k c 2 u) ψ =
        PDE.dirichletForcing f (M.discreteHarmonicExtension c hk ψ)) ∧
      ∀ j, ∀ w ∈ M.localLagrangeSubmoduleW1p0 k 2 (c ⁻¹' {j}),
        ⟪W1p.gradient u.val.val, W1p.gradient w.val⟫_ℝ = PDE.dirichletForcing f w := by
  have h := M.forall_lagrangeDirichletForm_eq_iff (c := c) hk u
    ((PDE.dirichletForcing f).toLinearMap.domRestrict _)
  simp only [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
    lagrangeDirichletForm_apply] at h
  rw [← h, isGalerkinSolution_iff]
  simp only [SetLike.coe_mem, true_and, PDE.energyFormH1_one_zero_zero_eq_inner, Subtype.forall]

end TauCeti.SimplicialMesh
