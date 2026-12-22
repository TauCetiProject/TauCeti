/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.SmoothApprox.Parametric
public import TauCeti.Geometry.Manifold.SmoothApprox.NearbyFamilies
public import TauCeti.Topology.Homotopy.Cube.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.Instances.Icc.CubeCollar
import TauCeti.Geometry.Manifold.IsManifold.Pi

/-!
# Regular representatives of cubical families

Continuous cubical families of maps based at a constant map admit regular representatives
continuous in the weak Whitney topology. The homotopy to the underlying continuous family
fixes the boundary of the cube.
Conversely, a boundary-relative homotopy between the underlying continuous families
of two regular families lifts to a boundary-relative homotopy in the weak Whitney topology.
The representative theorem assumes a Hausdorff boundaryless target. The homotopy lifting
uses a smooth Euclidean embedding of the compact target.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* The loop-family formalizations in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti

section Approximation

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]

/-- A cubical family of continuous maps based at a constant map has a weak
Whitney-continuous family of regular maps in its based homotopy class. -/
theorem exists_contMDiffMap_cube_representative {ι : Type*} [Finite ι]
    (n : ℕ∞) (x : N) (f : C((ι → unitInterval), C(M, N)))
    (hf : ∀ z ∈ Cube.boundary ι, f z = ContinuousMap.const M x) :
    ∃ g : C((ι → unitInterval), C^n⟮I, M; J, N⟯),
      (∀ z ∈ Cube.boundary ι, g z = ContMDiffMap.const x) ∧
        f.HomotopicRel (ContMDiffMap.forgetManifoldWeakWhitney.comp g) (Cube.boundary ι) := by
  let _ := Fintype.ofFinite ι
  let K := ModelWithCorners.pi (fun _ : ι ↦ 𝓡∂ 1)
  let f' := f.comp (cubeCollar ι)
  have hf' : ContMDiffOn (K.prod I) J n
      (fun p : (ι → unitInterval) × M ↦ f' p.1 p.2) (cubeCollarOpen ι ×ˢ univ) := by
    refine (contMDiffOn_const (c := x)).congr ?_
    intro p hp
    exact congrArg (fun u : C(M, N) ↦ u p.2)
      (hf _ (cubeCollar_mem_boundary_of_mem_cubeCollarOpen hp.1))
  have hU := (isOpen_cubeCollarOpen ι).mem_nhdsSet.2 (boundary_subset_cubeCollarOpen ι)
  obtain ⟨u, H, _⟩ := ContinuousMap.exists_manifoldWeakWhitneyCurry_homotopyRel n f'
    Cube.isClosed_boundary hU hf' (D := univ) Filter.univ_mem
  let g := ContMDiffMap.manifoldWeakWhitneyCurry u
  refine ⟨g, ?_, ⟨(cubeCollarHomotopyRel f (ContinuousMap.const M x) hf).trans H⟩⟩
  intro z hz
  apply ContMDiffMap.ext
  intro m
  have h := (H.apply_one z).symm.trans (H.eq_fst 1 hz)
  have hval := congrArg (fun u : C(M, N) ↦ u m) (h.trans (hf _ (cubeCollar_mem_boundary hz)))
  exact (ContMDiffMap.forgetManifoldWeakWhitney_apply (g z) m).symm.trans hval

end Approximation

section Homotopy

variable {E H M F G N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

omit [CompactSpace N] in
/-- Smooth a homotopy on the collared cube while preserving its constant boundary values. -/
private theorem exists_regular_cubical_homotopy {ι : Type*} [Finite ι]
    (n : ℕ∞) (x : N) (A : C(unitInterval × (ι → unitInterval), C(M, N)))
    (hAConst : ∀ t p, p ∈ cubeCollarOpen ι → A (t, p) = ContinuousMap.const M x)
    {D : Set (N × N)} (hD : D ∈ 𝓝ˢ (diagonal N)) :
    ∃ v : C(unitInterval × (ι → unitInterval), C^n⟮I, M; J, N⟯),
      (∀ t p, p ∈ Cube.boundary ι → v (t, p) = ContMDiffMap.const x) ∧
        ∀ t p m, (v (t, p) m, A (t, p) m) ∈ D := by
  let _ := Fintype.ofFinite ι
  let K := (𝓡∂ 1).prod (ModelWithCorners.pi (fun _ : ι ↦ 𝓡∂ 1))
  have hA : ContMDiffOn (K.prod I) J n (fun p : (unitInterval × (ι → unitInterval)) × M ↦
      A p.1 p.2) ((univ ×ˢ cubeCollarOpen ι) ×ˢ univ) := by
    refine (contMDiffOn_const (c := x)).congr ?_
    intro p hp
    exact congrArg (fun u : C(M, N) ↦ u p.2) (hAConst _ _ hp.1.2)
  obtain ⟨u, U, hU⟩ := ContinuousMap.exists_manifoldWeakWhitneyCurry_homotopyRel n A
    (isClosed_univ.prod Cube.isClosed_boundary)
    ((isOpen_univ.prod (isOpen_cubeCollarOpen ι)).mem_nhdsSet.2
      (prod_mono Subset.rfl (boundary_subset_cubeCollarOpen ι))) hA hD
  let v := ContMDiffMap.manifoldWeakWhitneyCurry u
  have hv (t : unitInterval) (p : ι → unitInterval) (m : M) :
      v (t, p) m = U (1, (t, p)) m := by
    rw [U.apply_one]
    exact (ContMDiffMap.forgetManifoldWeakWhitney_apply (v (t, p)) m).symm
  refine ⟨v, ?_, fun t p m ↦ by rw [hv]; exact hU 1 (t, p) m⟩
  intro t p hp
  apply ContMDiffMap.ext
  intro m
  have hpr : (t, p) ∈ univ ×ˢ Cube.boundary ι := ⟨mem_univ _, hp⟩
  rw [hv, U.eq_fst 1 hpr, hAConst t p (boundary_subset_cubeCollarOpen ι hp),
    ContinuousMap.const_apply, ContMDiffMap.const_apply]

/-- A homotopy of the underlying continuous cubical families lifts to a weak Whitney-continuous
homotopy when the families are based at the same constant map. -/
theorem homotopicRel_of_forgetManifoldWeakWhitney_comp_homotopicRel {ι : Type*} [Finite ι]
    (e : SmoothEmbedding J 𝓘(ℝ, V) ∞ N V) (n : ℕ∞) (x : N)
    (f g : C((ι → unitInterval), C^n⟮I, M; J, N⟯))
    (hf : ∀ z ∈ Cube.boundary ι, f z = ContMDiffMap.const x)
    (hg : ∀ z ∈ Cube.boundary ι, g z = ContMDiffMap.const x)
    (h : (ContMDiffMap.forgetManifoldWeakWhitney.comp f).HomotopicRel
      (ContMDiffMap.forgetManifoldWeakWhitney.comp g) (Cube.boundary ι)) :
    f.HomotopicRel g (Cube.boundary ι) := by
  have : Nonempty N := ⟨x⟩
  obtain ⟨H⟩ := h
  obtain ⟨ε, hε, hnear⟩ := e.exists_manifoldWeakWhitney_homotopyRel_of_dist_lt (I := I) (M := M) n
  let F := f.comp (cubeCollar ι)
  let G := g.comp (cubeCollar ι)
  let A : C(unitInterval × (ι → unitInterval), C(M, N)) :=
    H.toContinuousMap.comp
      (ContinuousMap.fst.prodMk ((cubeCollar ι).comp ContinuousMap.snd))
  have hAConst (t : unitInterval) (p : ι → unitInterval) (hp : p ∈ cubeCollarOpen ι) :
      A (t, p) = ContinuousMap.const M x := by
    have hboundary := cubeCollar_mem_boundary_of_mem_cubeCollarOpen hp
    refine (H.eq_fst t hboundary).trans ?_
    ext m
    simp only [ContinuousMap.comp_apply, hf _ hboundary,
      ContMDiffMap.forgetManifoldWeakWhitney_apply, ContinuousMap.const_apply,
      ContMDiffMap.const_apply]
  let D : Set (N × N) := {p | dist (e p.1) (e p.2) < ε}
  have hD : D ∈ 𝓝ˢ (diagonal N) :=
    (isOpen_lt ((e.contMDiff.continuous.comp continuous_fst).dist
      (e.contMDiff.continuous.comp continuous_snd)) continuous_const).mem_nhdsSet.2
        (fun p hp ↦ by
          have heq : p.1 = p.2 := hp
          simpa only [mem_ofPred_eq, Function.comp_apply, heq, dist_self] using hε)
  obtain ⟨v, hvx, hU⟩ := exists_regular_cubical_homotopy (I := I) (J := J) n x A hAConst hD
  let v₀ := v.comp (ContinuousMap.const _ (0 : unitInterval) |>.prodMk (ContinuousMap.id _))
  let v₁ := v.comp (ContinuousMap.const _ (1 : unitInterval) |>.prodMk (ContinuousMap.id _))
  have hF (p : ι → unitInterval) : A (0, p) = ContMDiffMap.forgetManifoldWeakWhitney (F p) :=
    H.apply_zero (cubeCollar ι p)
  have hG (p : ι → unitInterval) : A (1, p) = ContMDiffMap.forgetManifoldWeakWhitney (G p) :=
    H.apply_one (cubeCollar ι p)
  have hFv : EqOn F v₀ (Cube.boundary ι) :=
    fun p hp ↦ (hf _ (cubeCollar_mem_boundary hp)).trans (hvx 0 p hp).symm
  have hvG : EqOn v₁ G (Cube.boundary ι) :=
    fun p hp ↦ (hvx 1 p hp).trans (hg _ (cubeCollar_mem_boundary hp)).symm
  obtain ⟨H₀⟩ := hnear F v₀ _ hFv fun p m ↦ by
    have h₀ : v₀ p = v (0, p) := rfl
    simpa only [D, mem_ofPred_eq, h₀, hF, ContMDiffMap.forgetManifoldWeakWhitney_apply]
      using hU 0 p m
  obtain ⟨H₁⟩ := hnear v₁ G _ hvG fun p m ↦ by
    have h₁ : v₁ p = v (1, p) := rfl
    simpa only [D, mem_ofPred_eq, h₁, hG, ContMDiffMap.forgetManifoldWeakWhitney_apply,
      dist_comm] using hU 1 p m
  have Hv : v₀.HomotopyRel v₁ (Cube.boundary ι) :=
    ⟨⟨v, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun t p hp ↦ (hvx t p hp).trans (hvx 0 p hp).symm⟩
  exact ⟨(cubeCollarHomotopyRel f _ hf).trans
    (H₀.trans (Hv.trans (H₁.trans (cubeCollarHomotopyRel g _ hg).symm)))⟩

end Homotopy

end TauCeti

end
