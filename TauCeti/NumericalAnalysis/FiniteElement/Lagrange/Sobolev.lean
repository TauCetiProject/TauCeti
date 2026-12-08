/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space

/-!
# Lagrange finite element subspaces of Sobolev spaces

Every Lagrange function has a unique Sobolev realization on the open mesh domain. Its weak
gradient is its classical gradient almost everywhere. For finite exponents, vanishing on the
mesh frontier yields a realization in the zero-boundary Sobolev space.

The realization is linear and identifies the Lagrange space with the subspace of Sobolev
functions admitting a Lagrange representative. On the mesh domain, this subspace and its
preimage in the zero-boundary space are finite-dimensional Galerkin trial spaces.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 18.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3, (3.3.17).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal Gradient

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d) {k : ℕ}

private theorem exists_lipschitzOnWith_of_mem_lagrangeSpace {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ M.lagrangeSpace k) :
    ∃ K : NNReal, ∀ i, LipschitzOnWith K f (M.cell i).closedInterior := by
  refine M.exists_lipschitzOnWith_of_contDiffOn (n := 1) (fun i ↦ ?_) one_ne_zero
  obtain ⟨q, hq, heq⟩ := (M.mem_lagrangeSpace_iff.mp hf).2 i
  exact (contDiff_of_mem_polynomialsDegLE hq).contDiffOn.congr heq

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A Lagrange function has a Sobolev realization on the open mesh domain. Its weak gradient
agrees almost everywhere with the classical gradient. -/
theorem exists_W1p_of_mem_lagrangeSpace {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ M.lagrangeSpace k) :
    ∃ u : W1p volume M.domainOpens p, W1p.value u =ᵐ[volume.restrict M.domainOpens] f ∧
      W1p.gradient u =ᵐ[volume.restrict M.domainOpens] ∇ f := by
  obtain ⟨_, hK⟩ := M.exists_lipschitzOnWith_of_mem_lagrangeSpace hf
  exact M.exists_W1p_of_lipschitzOnWith hK

/-- A Lagrange function vanishing on the mesh frontier has a zero-boundary Sobolev realization
for a finite exponent, with its classical gradient as weak gradient. -/
theorem exists_W1p0_of_mem_lagrangeSpace (hp : p ≠ ∞) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ M.lagrangeSpace k) (h₀ : EqOn f 0 (frontier M.domain)) :
    ∃ u : W1p0 volume M.domainOpens p,
      W1p.value (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] f ∧
      W1p.gradient (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] ∇ f := by
  obtain ⟨_, hK⟩ := M.exists_lipschitzOnWith_of_mem_lagrangeSpace hf
  exact M.exists_W1p0_of_lipschitzOnWith hp hK h₀

variable (k p) in
/-- Realize a Lagrange function as a Sobolev function on the open mesh domain. -/
def lagrangeToW1p :
    M.lagrangeSpace k →ₗ[ℝ] W1p volume M.domainOpens p where
  toFun f := (M.exists_W1p_of_mem_lagrangeSpace (p := p) f.property).choose
  map_add' f g := by
    apply W1p.ext_value
    apply Lp.ext
    have hf := (M.exists_W1p_of_mem_lagrangeSpace (p := p) f.property).choose_spec.1
    have hg := (M.exists_W1p_of_mem_lagrangeSpace (p := p) g.property).choose_spec.1
    exact (M.exists_W1p_of_mem_lagrangeSpace (p := p) (f + g).property).choose_spec.1.trans
      ((W1p.value_add_ae _ _).trans (hf.add hg)).symm
  map_smul' c f := by
    apply W1p.ext_value
    apply Lp.ext
    have hf := (M.exists_W1p_of_mem_lagrangeSpace (p := p) f.property).choose_spec.1
    exact (M.exists_W1p_of_mem_lagrangeSpace (p := p) (c • f).property).choose_spec.1.trans
      ((W1p.value_smul_ae _ _).trans (hf.const_smul c)).symm

/-- The Sobolev realization has the original Lagrange function as its value almost everywhere. -/
theorem value_lagrangeToW1p_ae (f : M.lagrangeSpace k) :
    W1p.value (M.lagrangeToW1p k p f) =ᵐ[volume.restrict M.domainOpens]
      (f : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (M.exists_W1p_of_mem_lagrangeSpace (p := p) f.property).choose_spec.1

/-- The Sobolev realization has the classical gradient of the Lagrange function as its weak
gradient almost everywhere. -/
theorem gradient_lagrangeToW1p_ae (f : M.lagrangeSpace k) :
    W1p.gradient (M.lagrangeToW1p k p f) =ᵐ[volume.restrict M.domainOpens]
      ∇ (f : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (M.exists_W1p_of_mem_lagrangeSpace (p := p) f.property).choose_spec.2

/-- Agreement almost everywhere with a Lagrange function determines its Sobolev realization. -/
theorem lagrangeToW1p_eq_iff (f : M.lagrangeSpace k) {u : W1p volume M.domainOpens p} :
    M.lagrangeToW1p k p f = u ↔
      W1p.value u =ᵐ[volume.restrict M.domainOpens] (f : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨fun h ↦ h ▸ M.value_lagrangeToW1p_ae f,
    fun h ↦ W1p.ext_value (Lp.ext ((M.value_lagrangeToW1p_ae f).trans h.symm))⟩

/-- For finite exponents, the realization of a Lagrange function vanishing on the mesh frontier
belongs to the zero-boundary Sobolev space. -/
theorem lagrangeToW1p_mem_w1p0Submodule (hp : p ≠ ∞) (f : M.lagrangeSpace k)
    (h₀ : EqOn (f : EuclideanSpace ℝ (Fin d) → ℝ) 0 (frontier M.domain)) :
    M.lagrangeToW1p k p f ∈ w1p0Submodule volume M.domainOpens p := by
  obtain ⟨u, hu, -⟩ := M.exists_W1p0_of_mem_lagrangeSpace hp f.property h₀
  rw [(M.lagrangeToW1p_eq_iff f).2 hu]
  exact u.property

/-- Two Lagrange functions with the same Sobolev realization agree everywhere. -/
theorem lagrangeToW1p_injective : Function.Injective (M.lagrangeToW1p k p) := by
  intro f g h
  have hae := (M.value_lagrangeToW1p_ae (p := p) f).symm.trans
    (h ▸ M.value_lagrangeToW1p_ae (p := p) g)
  rw [M.restrict_domainOpens] at hae
  have heq := Measure.eqOn_of_ae_eq hae (M.continuousOn_of_mem_lagrangeSpace k f.property)
    (M.continuousOn_of_mem_lagrangeSpace k g.property)
    (by rw [← M.coe_domainOpens, M.closure_domainOpens])
  refine Subtype.ext (funext fun x ↦ ?_)
  by_cases hx : x ∈ M.domain
  · exact heq hx
  · rw [(M.mem_lagrangeSpace_iff.mp f.property).1 hx, (M.mem_lagrangeSpace_iff.mp g.property).1 hx]

variable (k p)

/-- The Sobolev functions on `Ω` whose values agree almost everywhere with a Lagrange function
of the mesh. -/
def lagrangeSubmoduleW1p (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (W1p volume Ω p) where
  carrier := {u | ∃ f ∈ M.lagrangeSpace k, W1p.value u =ᵐ[volume.restrict Ω] f}
  zero_mem' := ⟨0, zero_mem _, W1p.value_zero_ae⟩
  add_mem' := by
    rintro u v ⟨f, hf, huf⟩ ⟨g, hg, hvg⟩
    exact ⟨f + g, add_mem hf hg, (W1p.value_add_ae u v).trans (huf.add hvg)⟩
  smul_mem' := by
    rintro c u ⟨f, hf, huf⟩
    exact ⟨c • f, Submodule.smul_mem _ c hf, (W1p.value_smul_ae c u).trans (huf.const_smul c)⟩

/-- The zero-boundary Sobolev functions on `Ω` whose values admit a Lagrange representative. -/
def lagrangeSubmoduleW1p0 (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (W1p0 volume Ω p) :=
  (M.lagrangeSubmoduleW1p k p Ω).comap (w1p0Submodule volume Ω p).toSubmodule.subtype

variable {k p} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

/-- Membership means that the Sobolev value agrees almost everywhere with a Lagrange function. -/
theorem mem_lagrangeSubmoduleW1p_iff {u : W1p volume Ω p} :
    u ∈ M.lagrangeSubmoduleW1p k p Ω ↔ ∃ f ∈ M.lagrangeSpace k,
      W1p.value u =ᵐ[volume.restrict Ω] f :=
  Iff.rfl

/-- A zero-boundary Sobolev function is a Lagrange trial function exactly when its underlying
Sobolev function is one. -/
@[simp]
theorem mem_lagrangeSubmoduleW1p0_iff {u : W1p0 volume Ω p} :
    u ∈ M.lagrangeSubmoduleW1p0 k p Ω ↔ (u : W1p volume Ω p) ∈ M.lagrangeSubmoduleW1p k p Ω :=
  Iff.rfl

/-- On the mesh domain the Lagrange Sobolev subspace is the range of the realization map. -/
@[simp]
theorem range_lagrangeToW1p :
    LinearMap.range (M.lagrangeToW1p k p) = M.lagrangeSubmoduleW1p k p M.domainOpens := by
  ext u
  rw [LinearMap.mem_range, M.mem_lagrangeSubmoduleW1p_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, f.property, M.value_lagrangeToW1p_ae f⟩
  · rintro ⟨f, hf, hu⟩
    exact ⟨⟨f, hf⟩, (M.lagrangeToW1p_eq_iff ⟨f, hf⟩).2 hu⟩

variable (k p) in
/-- The Lagrange function space and its Sobolev realization on the mesh domain are linearly
equivalent. -/
def lagrangeW1pEquiv :
    M.lagrangeSpace k ≃ₗ[ℝ] M.lagrangeSubmoduleW1p k p M.domainOpens :=
  LinearEquiv.ofInjective _ M.lagrangeToW1p_injective ≪≫ₗ
    LinearEquiv.ofEq _ _ M.range_lagrangeToW1p

/-- Forgetting subspace membership gives the original Sobolev realization. -/
@[simp]
theorem coe_lagrangeW1pEquiv_apply (f : M.lagrangeSpace k) :
    (M.lagrangeW1pEquiv k p f : W1p volume M.domainOpens p) = M.lagrangeToW1p k p f :=
  (rfl)

/-- The Lagrange subspace in `W^{1,p}` of the open mesh domain is finite-dimensional. -/
instance finiteDimensional_lagrangeSubmoduleW1p :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p k p M.domainOpens) :=
  FiniteDimensional.of_surjective (M.lagrangeW1pEquiv k p).toLinearMap
    (M.lagrangeW1pEquiv k p).surjective

/-- The Lagrange subspace in `W^{1,p}_0` of the open mesh domain is finite-dimensional. -/
instance finiteDimensional_lagrangeSubmoduleW1p0 :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p0 k p M.domainOpens) := by
  let S := (w1p0Submodule volume M.domainOpens p).toSubmodule
  have : FiniteDimensional ℝ (LinearMap.ker S.subtype) := by
    rw [Submodule.ker_subtype]
    infer_instance
  unfold lagrangeSubmoduleW1p0
  infer_instance

end TauCeti.SimplicialMesh
