/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Principal
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square

/-!
# Circle bundles over a compact manifold are pulled back from Hopf bundles

Let `P → M` be a smooth principal circle bundle over a compact manifold. This file constructs a
smooth map `Φ` from the total space of `P` to that of a Hopf bundle `S²ⁿ⁺¹ → CPⁿ`, equivariant for
the right circle actions, covering a smooth map `f : M → CPⁿ`
(`TauCeti.ComplexProjectiveSpace.exists_contMDiff_equivariant_hopf`). So `P` is the pullback of the
Hopf bundle along `f`, a classifying map of `P`: a connection on the Hopf bundle pulls back along
`Φ` to a connection on `P`, and characteristic classes of `P` are pulled back along `f`.

Choose finitely many trivializations of `P`, with fibre coordinates `tᵢ`, and smooth functions `gᵢ`
on `M` supported in their base sets with `∑ gᵢ² = 1`. The functions `wᵢ = (gᵢ ∘ π) tᵢ` on the total
space are smooth, satisfy `wᵢ(x · u) = u wᵢ(x)`, and are the coordinates of a unit vector, so they
form an equivariant map to the unit sphere of a complex coordinate space. The dimension `n` may be
taken positive, by adding zero coordinates.

## Main results

* `TauCeti.ComplexProjectiveSpace.exists_contMDiff_equivariant_sphere`: a smooth equivariant map
  from the total space to an odd-dimensional unit sphere.
* `TauCeti.ComplexProjectiveSpace.exists_contMDiff_equivariant_hopf`: a smooth equivariant map to
  the total space of a Hopf bundle, covering a smooth map of the bases.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §12 (classifying maps from partitions of unity).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §4 (universal circle bundles and Chern classes).
-/

public section

noncomputable section

open Bundle Function Metric MulOpposite Set
open TauCeti.ManifoldTotalSpace (proj fiberCoord)
open scoped ContDiff Manifold Topology

attribute [local instance] finrank_real_complex_fact'

namespace TauCeti.ComplexProjectiveSpace

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
/-- A fibre coordinate, as a complex number, multiplied by a function on the base supported in the
base set of its trivialization, is smooth on the whole total space. -/
private theorem contMDiff_smul_fiberCoord (g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {c : M}
    (hg : tsupport g ⊆ (trivializationAt Circle P c).baseSet) :
    ContMDiff (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun x : ManifoldTotalSpace Circle P ↦
      g (proj Circle P x) • (fiberCoord Circle P c x : ℂ) := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle ↦ (z : ℂ) := contMDiff_coe_sphere
  intro x
  by_cases hx : proj Circle P x ∈ tsupport g
  · exact ((g.contMDiff.comp hπ) x).smul (hcoe.contMDiffAt.comp x
      (ManifoldTotalSpace.contMDiffAt_fiberCoord (hg hx)))
  · -- Away from the support of `g` the product vanishes.
    refine contMDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hπ.continuous.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport g).isOpen_compl.mem_nhds hx)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

variable [T2Space M] [CompactSpace M] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]

variable (I P) in
/-- **A smooth equivariant map to a sphere.** The total space of a smooth principal circle bundle
over a compact manifold has a smooth map to the unit sphere of some `ℂⁿ⁺²` carrying the right
circle action to scalar multiplication. -/
theorem exists_contMDiff_equivariant_sphere :
    ∃ (n : ℕ) (Ψ : ManifoldTotalSpace Circle P →
        sphere (0 : EuclideanSpace ℂ (Fin (n + 1 + 1))) 1),
      ContMDiff (I.prod (𝓡 1)) (𝓡 (2 * (n + 1) + 1)) ∞ Ψ ∧
        ∀ (u : Circle) (x : ManifoldTotalSpace Circle P), Ψ (op u • x) = u • Ψ x := by
  -- A finite square partition of unity subordinate to base sets of trivializations.
  obtain ⟨ι, _, c, g, hg, hsum⟩ := isCompact_univ.exists_sum_sq_eq_one I
    (U := fun x : M ↦ (trivializationAt Circle P x).baseSet) fun x _ ↦
      (trivializationAt Circle P x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt Circle P x)
  let e := Fintype.equivFin ι
  let w (i : ι) (x : ManifoldTotalSpace Circle P) : ℂ :=
    g i (proj Circle P x) • (fiberCoord Circle P (c i) x : ℂ)
  have hw (i : ι) : ContMDiff (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (w i) :=
    contMDiff_smul_fiberCoord (g i) (hg i).2
  have hwu (i : ι) (u : Circle) (x : ManifoldTotalSpace Circle P) :
      w i (op u • x) = (u : ℂ) * w i x := by
    simp only [w, ManifoldTotalSpace.proj_smul]
    by_cases hx : proj Circle P x ∈ tsupport (g i)
    · rw [PrincipalBundle.fiberCoord_op_smul ((hg i).2 hx), Circle.coe_mul, mul_comm (u : ℂ),
        smul_mul_assoc]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  -- The coordinates of the map, with two zero coordinates added.
  let W (x : ManifoldTotalSpace Circle P) : EuclideanSpace ℂ (Fin (Fintype.card ι + 1 + 1)) :=
    WithLp.toLp 2 (Fin.snoc (Fin.snoc (fun j ↦ w (e.symm j) x) 0) 0)
  have hWs : ContMDiff (I.prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (Fintype.card ι + 1 + 1))) ∞
      W := by
    refine (PiLp.contDiff_toLp (𝕜 := ℝ) (n := ∞) (p := 2)).contMDiff.comp
      (contMDiff_pi_module_iff.2 fun k ↦ ?_)
    induction k using Fin.lastCases with
    | last => simpa using contMDiff_const
    | cast k =>
      induction k using Fin.lastCases with
      | last => simpa using contMDiff_const
      | cast k => simpa using hw (e.symm k)
  have hW1 (x : ManifoldTotalSpace Circle P) : ‖W x‖ = 1 := by
    have h (i : ι) : ‖w i x‖ ^ 2 = g i (proj Circle P x) ^ 2 := by simp [w]
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [W, Fin.snoc_castSucc, Fin.snoc_last, h, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [e.symm.sum_comp fun i ↦ g i (proj Circle P x) ^ 2, hsum _ (mem_univ _)]
  refine ⟨Fintype.card ι, fun x ↦ ⟨W x, mem_sphere_zero_iff_norm.2 (hW1 x)⟩,
    hWs.codRestrict_sphere fun x ↦ mem_sphere_zero_iff_norm.2 (hW1 x), fun u x ↦ ?_⟩
  refine Subtype.ext (PiLp.ext fun k ↦ ?_)
  rw [Circle.coe_smul_sphere]
  induction k using Fin.lastCases with
  | last => simp [W]
  | cast k =>
    induction k using Fin.lastCases with
    | last => simp [W]
    | cast k => simp [W, hwu]

variable (I P) in
/-- **A smooth principal circle bundle over a compact manifold is a pullback of a Hopf bundle.**
There are a positive `n`, a smooth map `f : M → CPⁿ` and a smooth map `Φ` from the total space of
`P` to that of the Hopf bundle `S²ⁿ⁺¹ → CPⁿ` which is equivariant for the right circle actions and
covers `f`. -/
theorem exists_contMDiff_equivariant_hopf :
    ∃ (n : ℕ) (f : C^∞⟮I, M; 𝓘(ℝ, Fin (n + 1) → ℂ), ComplexProjectiveSpace (n + 1)⟯)
      (Φ : ManifoldTotalSpace Circle P →
        ManifoldTotalSpace Circle (MapFiber (mk (n + 1)))),
      ContMDiff (I.prod (𝓡 1)) ((𝓘(ℝ, Fin (n + 1) → ℂ)).prod (𝓡 1)) ∞ Φ ∧
        (∀ (u : Circle) (x : ManifoldTotalSpace Circle P), Φ (op u • x) = op u • Φ x) ∧
        ∀ x, proj Circle (MapFiber (mk (n + 1))) (Φ x) = f (proj Circle P x) := by
  obtain ⟨n, Ψ, hΨ, hu⟩ := exists_contMDiff_equivariant_sphere I P
  let D := hopfTotalSpaceDiffeomorph (n + 1) ∞
  let Φ := D.symm ∘ Ψ
  have hΦ : ContMDiff (I.prod (𝓡 1)) ((𝓘(ℝ, Fin (n + 1) → ℂ)).prod (𝓡 1)) ∞ Φ :=
    D.symm.contMDiff.comp hΨ
  have hΦu (u : Circle) (x : ManifoldTotalSpace Circle P) : Φ (op u • x) = op u • Φ x := by
    have h := hopfTotalSpaceDiffeomorph_op_smul (r := ∞) u (Φ x)
    rw [show hopfTotalSpaceDiffeomorph (n + 1) ∞ (Φ x) = Ψ x from D.apply_symm_apply _, ← hu] at h
    exact (congrArg D.symm h).symm.trans (D.symm_apply_apply _)
  let q := proj Circle (MapFiber (mk (n + 1)))
  -- `q ∘ Φ` is constant on the orbits, so it descends to `M`; it is smooth along local sections.
  have hπ {x y : ManifoldTotalSpace Circle P} (h : proj Circle P x = proj Circle P y) :
      q (Φ x) = q (Φ y) := by
    obtain ⟨u, rfl⟩ := PrincipalBundle.exists_op_smul_eq_of_proj_eq h
    rw [hΦu]
    exact (ManifoldTotalSpace.proj_smul _ _).symm
  let s := PrincipalBundle.preferredSection Circle P
  have hs (b b' : M) (hb : b' ∈ (trivializationAt Circle P b).baseSet) :
      proj Circle P (s b b') = b' := PrincipalBundle.proj_preferredSection hb
  have hb (b : M) := mem_baseSet_trivializationAt Circle P b
  let f (b : M) := q (Φ (s b b))
  have hf : ContMDiff I 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ f := fun b ↦ by
    refine ((ManifoldTotalSpace.contMDiff_proj ∞ Circle (MapFiber (mk (n + 1))) _ (𝓡 1)).comp
      hΦ).contMDiffAt.comp b (PrincipalBundle.contMDiffAt_preferredSection b)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt Circle P b).open_baseSet.mem_nhds (hb b)] with b' hb'
    exact hπ ((hs b' b' (hb b')).trans (hs b b' hb').symm)
  exact ⟨n, ⟨f, hf⟩, Φ, hΦ, hΦu, fun x ↦ hπ (hs _ _ (hb _)).symm⟩

end TauCeti.ComplexProjectiveSpace
