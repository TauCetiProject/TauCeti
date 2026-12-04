/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.NumericalAnalysis.FiniteElement.Boundary

/-!
# Sobolev Lagrange submodules and boundary-vanishing converse

For a simplicial mesh `M`, an additive Haar measure `mu`, an exponent `1 ≤ p ≤ ∞`, and a
polynomial degree `k`, this module defines the Sobolev Lagrange submodules:

* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p`: elements of `W^{1,p}(M.domainOpens)` that agree
  almost everywhere on `M.domainOpens` with an element of `M.lagrangeSpace k`.
* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0`: the corresponding submodule of
  `W^{1,p}_0(M.domainOpens)`.

Since elements of `M.lagrangeSpace k` are continuous on `M.domain` and zero outside it, almost
everywhere agreement on `M.domainOpens` determines the Lagrange representative uniquely under any
open-positive measure (`TauCeti.SimplicialMesh.eq_of_ae_eq_of_mem_lagrangeSpace`). This induces an
injective linear map `TauCeti.SimplicialMesh.toLagrangeSpace` and proves finite-dimensionality of
both Sobolev submodules. Finally, combining continuity with
`TauCeti.SimplicialMesh.eq_zero_of_mem_frontier_of_mem_w1p0Submodule` shows that any Lagrange
function representing an element of `W^{1,p}_0(M.domainOpens)` vanishes on `frontier M.domain`.

## Main results

* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p`, `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0`:
  Sobolev and zero-boundary Sobolev Lagrange submodules.
* `TauCeti.SimplicialMesh.eq_of_ae_eq_of_mem_lagrangeSpace`: uniqueness of a global Lagrange
  function representing an almost-everywhere class on `M.domainOpens`.
* `TauCeti.SimplicialMesh.toLagrangeSpace`: injective linear map extracting the unique continuous
  Lagrange representative.
* `TauCeti.SimplicialMesh.finiteDimensional_lagrangeSubmoduleW1p` and
  `TauCeti.SimplicialMesh.finiteDimensional_lagrangeSubmoduleW1p0`: finite-dimensionality.
* `TauCeti.SimplicialMesh.toLagrangeSpace_eq_zero_of_mem_frontier`: boundary vanishing on
  `frontier M.domain` for representatives of `W^{1,p}_0(M.domainOpens)`.
-/

public section

noncomputable section

namespace TauCeti.SimplicialMesh

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

section Uniqueness

variable {d : ℕ} (M : SimplicialMesh d)

/-- Two global Lagrange functions agreeing almost everywhere on `M.domainOpens` with respect to an
open-positive measure are equal everywhere. -/
theorem eq_of_ae_eq_of_mem_lagrangeSpace {mu : Measure (EuclideanSpace ℝ (Fin d))}
    [mu.IsOpenPosMeasure] {k₁ k₂ : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ M.lagrangeSpace k₁) (hg : g ∈ M.lagrangeSpace k₂)
    (hfg : f =ᵐ[mu.restrict M.domainOpens] g) : f = g := by
  have hfc := M.continuousOn_of_mem_lagrangeSpace k₁ hf
  have hgc := M.continuousOn_of_mem_lagrangeSpace k₂ hg
  have h_open : EqOn f g M.domainOpens :=
    Measure.eqOn_open_of_ae_eq hfg M.domainOpens.isOpen
      (hfc.mono (M.coe_domainOpens ▸ interior_subset))
      (hgc.mono (M.coe_domainOpens ▸ interior_subset))
  have h_dom : EqOn f g M.domain :=
    h_open.of_subset_closure hfc hgc (M.coe_domainOpens ▸ interior_subset)
      M.closure_domainOpens.symm.subset
  ext x
  by_cases hx : x ∈ M.domain
  · exact h_dom hx
  · rw [((M.mem_lagrangeSpace_iff (k := k₁)).1 hf).1 hx,
      ((M.mem_lagrangeSpace_iff (k := k₂)).1 hg).1 hx]

end Uniqueness

section Submodules

variable {d : ℕ} (M : SimplicialMesh d)
  (mu : Measure (EuclideanSpace ℝ (Fin d))) [mu.IsAddHaarMeasure]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The submodule of `W^{1,p}(M.domainOpens)` consisting of Sobolev functions that agree almost
everywhere on `M.domainOpens` with a continuous piecewise polynomial in `M.lagrangeSpace k`. -/
def lagrangeSubmoduleW1p (k : ℕ) : Submodule ℝ (W1p mu M.domainOpens p) where
  carrier := {u | ∃ f ∈ M.lagrangeSpace k, W1p.value u =ᵐ[mu.restrict M.domainOpens] f}
  zero_mem' := ⟨0, Submodule.zero_mem _, W1p.value_zero_ae⟩
  add_mem' := by
    rintro u v ⟨f, hf, huf⟩ ⟨g, hg, hvg⟩
    exact ⟨f + g, Submodule.add_mem _ hf hg, (W1p.value_add_ae u v).trans (huf.add hvg)⟩
  smul_mem' := by
    rintro c u ⟨f, hf, huf⟩
    exact ⟨c • f, Submodule.smul_mem _ c hf, (W1p.value_smul_ae c u).trans (huf.const_smul c)⟩

theorem mem_lagrangeSubmoduleW1p_iff {k : ℕ} {u : W1p mu M.domainOpens p} :
    u ∈ M.lagrangeSubmoduleW1p mu p k ↔
      ∃ f ∈ M.lagrangeSpace k, W1p.value u =ᵐ[mu.restrict M.domainOpens] f :=
  (Iff.rfl)

theorem lagrangeSubmoduleW1p_mono : Monotone (M.lagrangeSubmoduleW1p mu p) := by
  intro k₁ k₂ hk u ⟨f, hf, huf⟩
  rw [mem_lagrangeSpace_iff] at hf
  refine ⟨f, (M.mem_lagrangeSpace_iff (k := k₂)).2 ⟨hf.1, fun i => ?_⟩, huf⟩
  obtain ⟨q, hq, hqi⟩ := hf.2 i
  exact ⟨q, polynomialsDegLE_mono _ hk hq, hqi⟩

/-- The submodule of `W^{1,p}_0(M.domainOpens)` consisting of zero-boundary Sobolev functions
that agree almost everywhere on `M.domainOpens` with an element of `M.lagrangeSpace k`. -/
def lagrangeSubmoduleW1p0 (k : ℕ) : Submodule ℝ (W1p0 mu M.domainOpens p) :=
  (M.lagrangeSubmoduleW1p mu p k).comap (w1p0Submodule mu M.domainOpens p).toSubmodule.subtype

theorem mem_lagrangeSubmoduleW1p0_iff {k : ℕ} {u : W1p0 mu M.domainOpens p} :
    u ∈ M.lagrangeSubmoduleW1p0 mu p k ↔
      ∃ f ∈ M.lagrangeSpace k,
        W1p.value (u : W1p mu M.domainOpens p) =ᵐ[mu.restrict M.domainOpens] f :=
  (Iff.rfl)

theorem lagrangeSubmoduleW1p0_mono : Monotone (M.lagrangeSubmoduleW1p0 mu p) :=
  fun _ _ hk => Submodule.comap_mono (M.lagrangeSubmoduleW1p_mono mu p hk)

end Submodules

section Representative

variable {d : ℕ} (M : SimplicialMesh d)
  (mu : Measure (EuclideanSpace ℝ (Fin d))) [mu.IsAddHaarMeasure]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Every Sobolev function in `M.lagrangeSubmoduleW1p mu p k` has a unique representative in
`M.lagrangeSpace k`. -/
theorem existsUnique_lagrangeSpace_of_mem_lagrangeSubmoduleW1p {k : ℕ}
    {u : W1p mu M.domainOpens p} (hu : u ∈ M.lagrangeSubmoduleW1p mu p k) :
    ∃! f : M.lagrangeSpace k,
      W1p.value u =ᵐ[mu.restrict M.domainOpens] (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
  obtain ⟨f, hf, huf⟩ := hu
  refine ⟨⟨f, hf⟩, huf, fun g hg => Subtype.ext ?_⟩
  exact M.eq_of_ae_eq_of_mem_lagrangeSpace g.property hf (hg.symm.trans huf)

private noncomputable def chooseLagrangeRep {k : ℕ}
    (u : M.lagrangeSubmoduleW1p mu p k) : M.lagrangeSpace k :=
  Classical.choose
    (M.existsUnique_lagrangeSpace_of_mem_lagrangeSubmoduleW1p mu p u.property).exists

private theorem value_ae_eq_chooseLagrangeRep {k : ℕ}
    (u : M.lagrangeSubmoduleW1p mu p k) :
    W1p.value (u : W1p mu M.domainOpens p) =ᵐ[mu.restrict M.domainOpens]
      (chooseLagrangeRep M mu p u : EuclideanSpace ℝ (Fin d) → ℝ) :=
  Classical.choose_spec
    (M.existsUnique_lagrangeSpace_of_mem_lagrangeSubmoduleW1p mu p u.property).exists

/-- Linear map sending a Sobolev Lagrange function in `M.lagrangeSubmoduleW1p mu p k` to its unique
continuous representative in `M.lagrangeSpace k`. -/
def toLagrangeSpace (k : ℕ) : M.lagrangeSubmoduleW1p mu p k →ₗ[ℝ] M.lagrangeSpace k where
  toFun := chooseLagrangeRep M mu p
  map_add' u v := by
    refine Subtype.ext <| M.eq_of_ae_eq_of_mem_lagrangeSpace (mu := mu)
      (chooseLagrangeRep M mu p (u + v)).property
      (chooseLagrangeRep M mu p u + chooseLagrangeRep M mu p v).property ?_
    have huv : W1p.value ((u + v : M.lagrangeSubmoduleW1p mu p k) : W1p mu M.domainOpens p)
        =ᵐ[mu.restrict M.domainOpens]
        ((chooseLagrangeRep M mu p u + chooseLagrangeRep M mu p v : M.lagrangeSpace k) :
          EuclideanSpace ℝ (Fin d) → ℝ) :=
      (W1p.value_add_ae (u : W1p mu M.domainOpens p) v).trans
        ((value_ae_eq_chooseLagrangeRep M mu p u).add (value_ae_eq_chooseLagrangeRep M mu p v))
    exact (value_ae_eq_chooseLagrangeRep M mu p (u + v)).symm.trans huv
  map_smul' c u := by
    dsimp only [RingHom.id_apply]
    refine Subtype.ext <| M.eq_of_ae_eq_of_mem_lagrangeSpace (mu := mu)
      (chooseLagrangeRep M mu p (c • u)).property
      (c • chooseLagrangeRep M mu p u).property ?_
    have hcu : W1p.value ((c • u : M.lagrangeSubmoduleW1p mu p k) : W1p mu M.domainOpens p)
        =ᵐ[mu.restrict M.domainOpens]
        ((c • chooseLagrangeRep M mu p u : M.lagrangeSpace k) :
          EuclideanSpace ℝ (Fin d) → ℝ) :=
      (W1p.value_smul_ae c (u : W1p mu M.domainOpens p)).trans
        ((value_ae_eq_chooseLagrangeRep M mu p u).const_smul c)
    exact (value_ae_eq_chooseLagrangeRep M mu p (c • u)).symm.trans hcu

theorem value_ae_eq_toLagrangeSpace {k : ℕ} (u : M.lagrangeSubmoduleW1p mu p k) :
    W1p.value (u : W1p mu M.domainOpens p) =ᵐ[mu.restrict M.domainOpens]
      (M.toLagrangeSpace mu p k u : EuclideanSpace ℝ (Fin d) → ℝ) :=
  value_ae_eq_chooseLagrangeRep M mu p u

theorem toLagrangeSpace_eq_iff {k : ℕ} (u : M.lagrangeSubmoduleW1p mu p k)
    (f : M.lagrangeSpace k) :
    M.toLagrangeSpace mu p k u = f ↔
      W1p.value (u : W1p mu M.domainOpens p) =ᵐ[mu.restrict M.domainOpens]
        (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨fun h => h ▸ M.value_ae_eq_toLagrangeSpace mu p u, fun h => Subtype.ext ?_⟩
  exact M.eq_of_ae_eq_of_mem_lagrangeSpace
    (M.toLagrangeSpace mu p k u).property f.property
    ((M.value_ae_eq_toLagrangeSpace mu p u).symm.trans h)

theorem toLagrangeSpace_injective (k : ℕ) :
    Function.Injective (M.toLagrangeSpace mu p k) := by
  intro u v huv
  have hval : W1p.value (u : W1p mu M.domainOpens p) =ᵐ[mu.restrict M.domainOpens]
      W1p.value (v : W1p mu M.domainOpens p) :=
    (M.value_ae_eq_toLagrangeSpace mu p u).trans
      (huv ▸ (M.value_ae_eq_toLagrangeSpace mu p v).symm)
  exact Subtype.ext (W1p.ext_value (Lp.ext hval))

instance finiteDimensional_lagrangeSubmoduleW1p (k : ℕ) :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p mu p k) :=
  FiniteDimensional.of_injective (M.toLagrangeSpace mu p k)
    (M.toLagrangeSpace_injective mu p k)

instance finiteDimensional_lagrangeSubmoduleW1p0 (k : ℕ) :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p0 mu p k) :=
  let inc : M.lagrangeSubmoduleW1p0 mu p k →ₗ[ℝ] M.lagrangeSubmoduleW1p mu p k :=
    { toFun := fun u => ⟨(u : W1p mu M.domainOpens p), u.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  FiniteDimensional.of_injective inc fun _ _ huv =>
    Subtype.ext (Subtype.ext (congrArg
      (fun w : M.lagrangeSubmoduleW1p mu p k => (w : W1p mu M.domainOpens p)) huv))

end Representative

section BoundaryVanishing

variable {d : ℕ} (M : SimplicialMesh d)
  {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If a Lagrange function in `M.lagrangeSpace k` represents an element of
`W^{1,p}_0(M.domainOpens)` almost everywhere on `M.domainOpens`, then it vanishes everywhere on
`frontier M.domain`. -/
theorem eq_zero_of_mem_frontier_of_mem_lagrangeSpace_of_mem_w1p0Submodule {k : ℕ}
    {u : W1p mu M.domainOpens p} (hu0 : u ∈ w1p0Submodule mu M.domainOpens p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ M.lagrangeSpace k)
    (huf : W1p.value u =ᵐ[mu.restrict M.domainOpens] f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier M.domain) : f x = 0 :=
  M.eq_zero_of_mem_frontier_of_mem_w1p0Submodule hu0
    (M.continuousOn_of_mem_lagrangeSpace k hf) huf hx

/-- The continuous Lagrange representative of a zero-boundary Sobolev Lagrange function vanishes
everywhere on `frontier M.domain`. -/
theorem toLagrangeSpace_eq_zero_of_mem_frontier {k : ℕ}
    (u : M.lagrangeSubmoduleW1p mu p k)
    (hu0 : (u : W1p mu M.domainOpens p) ∈ w1p0Submodule mu M.domainOpens p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier M.domain) :
    (M.toLagrangeSpace mu p k u : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
  M.eq_zero_of_mem_frontier_of_mem_lagrangeSpace_of_mem_w1p0Submodule hu0
    (M.toLagrangeSpace mu p k u).property (M.value_ae_eq_toLagrangeSpace mu p u) hx

end BoundaryVanishing

end TauCeti.SimplicialMesh
