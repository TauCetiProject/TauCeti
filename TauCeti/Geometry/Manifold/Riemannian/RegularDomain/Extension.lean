/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.RegularDomain
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Inverse
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Topology.VectorBundle.Bilinear

/-!
# Extending bilinear forms and metrics from a regular domain

Every intrinsic bilinear tensor field of class `C^k` on a closed domain with a `C^(k+1)` atlas
of half-space restrictions extends to the ambient manifold. Equality is tested on the
differential of the inclusion. This applies in particular to regular sublevels.
Every `C^k` Riemannian metric on the domain is induced by an ambient metric of
the same regularity. This realises the domain isometrically in a manifold without
boundary while retaining its given embedding.

The differential is invertible even at the boundary. Transport by its inverse gives a section
along the inclusion, to which
`TauCeti.exists_contMDiffSection_extension_of_forall_mem_atlas_halfSpaceChart`
applies. For a metric we symmetrize the extension. Positivity persists on a neighbourhood
of the closed domain, so `TauCeti.exists_contMDiffRiemannianMetric_inner_eq_of_locallyFinite`
gives a global metric with the prescribed values.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.8.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

open TauCeti.Manifold

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {k : ℕ∞} {m : ℕ∞ω}

section RegularDomain

variable
  {D : Set M} [ChartedSpace (EuclideanHalfSpace (n + 1)) D]
  (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) D,
    ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
      (he' : ∀ w ∈ e'.source, w ∈ D ↔ 0 ≤ e' w 0) (x : D),
      e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x)
  (hD : IsClosed D) (hk : (k : ℕ∞ω) + 1 ≤ m) (hn : finrank ℝ E = n + 1)

include hD hn

/-- Every intrinsic `C^k` covariant two-tensor on a closed regular domain is the pullback of an
ambient `C^k` covariant two-tensor by the inclusion. No symmetry is required. -/
theorem exists_bilinearSection_extension_of_forall_mem_atlas_halfSpaceChart
    (b : haveI := isManifold_of_forall_mem_atlas_halfSpaceChart h
      haveI := IsManifold.of_le (I := 𝓡∂ (n + 1)) (M := D) (le_add_self.trans hk)
      BilinearSection (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace (𝓡∂ (n + 1)) : D → Type _) ℝ k) :
    haveI := isManifold_of_forall_mem_atlas_halfSpaceChart h
    haveI := IsManifold.of_le (I := 𝓡∂ (n + 1)) (M := D) (le_add_self.trans hk)
    ∃ B : BilinearSection I E (TangentSpace I : M → Type _) ℝ k,
      ∀ (x : D) (v w : TangentSpace (𝓡∂ (n + 1)) x),
        B x (mfderiv (𝓡∂ (n + 1)) I Subtype.val x v)
          (mfderiv (𝓡∂ (n + 1)) I Subtype.val x w) = b x v w := by
  have := isManifold_of_forall_mem_atlas_halfSpaceChart h
  have := IsManifold.of_le (I := 𝓡∂ (n + 1)) (M := D) (le_add_self.trans hk)
  let d := mfderiv (𝓡∂ (n + 1)) I (Subtype.val : D → M)
  have hi := isInvertible_mfderiv_subtypeVal_of_forall_mem_atlas_halfSpaceChart hn
    (ENat.one_le_iff_ne_zero_withTop.mp (le_add_self.trans hk)) h
  have hj := (contMDiff_subtypeVal_of_forall_mem_atlas_halfSpaceChart h).of_le hk
  let s (x : D) :=
    (ContinuousLinearMap.precomp ℝ (d x).inverse).comp ((b x).comp (d x).inverse)
  -- Supply the fibre instances before elaborating the iterated hom bundle.
  have : ∀ y : M, ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let : ∀ y : M, AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    fun _ ↦ inferInstance
  obtain ⟨B, hB⟩ :=
    exists_contMDiffSection_extension_of_forall_mem_atlas_halfSpaceChart
      h hD (le_self_add.trans hk)
      (k := k) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) s
      (fun x ↦ (b.contMDiff x).bilinearForm_comp_inverse_mfderiv
        (hj x) (hi x))
  refine ⟨B, fun x v w ↦ ?_⟩
  rw [hB x]
  simp only [s, d, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    (hi x).inverse_apply_self]

/-- Every `C^k` Riemannian metric on a closed regular domain is induced by a `C^k` Riemannian
metric on the entire ambient manifold, including when the domain is noncompact. -/
theorem exists_contMDiffRiemannianMetric_extension_of_forall_mem_atlas_halfSpaceChart
    (g : haveI := isManifold_of_forall_mem_atlas_halfSpaceChart h
      haveI := IsManifold.of_le (I := 𝓡∂ (n + 1)) (M := D) (le_add_self.trans hk)
      ContMDiffRiemannianMetric (𝓡∂ (n + 1)) k (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace (𝓡∂ (n + 1)) : D → Type _)) :
    haveI := isManifold_of_forall_mem_atlas_halfSpaceChart h
    haveI := IsManifold.of_le (I := 𝓡∂ (n + 1)) (M := D) (le_add_self.trans hk)
    ∃ G : ContMDiffRiemannianMetric I k E (TangentSpace I : M → Type _),
      ∀ (x : D) (v w : TangentSpace (𝓡∂ (n + 1)) x),
        G.inner x (mfderiv (𝓡∂ (n + 1)) I Subtype.val x v)
          (mfderiv (𝓡∂ (n + 1)) I Subtype.val x w) = g.inner x v w := by
  have := isManifold_of_forall_mem_atlas_halfSpaceChart h
  have := IsManifold.of_le (I := 𝓡∂ (n + 1)) (M := D) (le_add_self.trans hk)
  obtain ⟨B, hB⟩ :=
    exists_bilinearSection_extension_of_forall_mem_atlas_halfSpaceChart
      h hD hk hn (k := k) g.toBilinearSection
  let β := symmetrizeBilinearSection B
  let d := mfderiv (𝓡∂ (n + 1)) I (Subtype.val : D → M)
  have heq (x : D) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
      β x (d x v) (d x w) = g.inner x v w := by
    rw [symmetrizeBilinearSection_apply, hB, hB]
    simp only [ContMDiffRiemannianMetric.toBilinearSection_apply, smul_eq_mul, g.symm x w v]
    ring
  let U := {y : M | ∀ v : TangentSpace I y, v ≠ 0 → 0 < β y v v}
  have hU : IsOpen U :=
    isOpen_setOf_forall_bilinear_bundle_apply_self_pos.preimage β.contMDiff.continuous
  have hsub : D ⊆ U := by
    intro y hy v hv
    let x : D := ⟨y, hy⟩
    have hi := isInvertible_mfderiv_subtypeVal_of_forall_mem_atlas_halfSpaceChart hn
      (ENat.one_le_iff_ne_zero_withTop.mp (le_add_self.trans hk)) h x
    obtain ⟨w, rfl⟩ := hi.surjective v
    exact (heq x w w).symm ▸ g.pos x w (by rintro rfl; exact hv (map_zero _))
  have hs := (mem_symmetricBilinearSections β).mp (symmetrizeBilinearSection_mem B)
  obtain ⟨G, hG⟩ := exists_contMDiffRiemannianMetric_inner_eq_of_locallyFinite
    (IB := I) (n := k) (F := E) (E := TangentSpace I)
    (A := fun _ : Unit ↦ D) (U := fun _ ↦ U) (β := fun _ ↦ β)
    (fun _ ↦ hD) (locallyFinite_of_finite _)
    (fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim) (fun _ ↦ hU) (fun _ ↦ hsub)
    (fun _ ↦ β.contMDiff.contMDiffOn) (fun _ y _ ↦ hs y) (fun _ _ hy ↦ hy)
  refine ⟨G, fun x v w ↦ ?_⟩
  rw [hG () x x.property]
  exact heq x v w

end RegularDomain

variable {f : M → ℝ} {a : ℝ}
  (hf : ContMDiff I 𝓘(ℝ) m f) (hk : (k : ℕ∞ω) + 1 ≤ m)
  (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)

/-- Every intrinsic `C^k` covariant two-tensor on a regular sublevel is the pullback of an
ambient `C^k` covariant two-tensor by the inclusion. No symmetry is required. -/
theorem exists_bilinearSection_extension_scalarRegularSublevel
    (b : letI := scalarRegularSublevelChartedSpace (hf.of_le (le_add_self.trans hk)) hreg hn
      haveI := isManifold_scalarRegularSublevel hreg hn le_rfl (hf.of_le (le_add_self.trans hk))
      BilinearSection (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace (𝓡∂ (n + 1)) : {x | f x ≤ a} → Type _) ℝ k) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (le_add_self.trans hk)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn le_rfl (hf.of_le (le_add_self.trans hk))
    ∃ B : BilinearSection I E (TangentSpace I : M → Type _) ℝ k,
      ∀ (x : {x | f x ≤ a}) (v w : TangentSpace (𝓡∂ (n + 1)) x),
        B x (mfderiv (𝓡∂ (n + 1)) I Subtype.val x v)
          (mfderiv (𝓡∂ (n + 1)) I Subtype.val x w) = b x v w := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (le_add_self.trans hk)) hreg hn
  have : IsManifold I ((k : ℕ∞ω) + 1) M :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast (le_top : k + 1 ≤ (⊤ : ℕ∞)))
  exact exists_bilinearSection_extension_of_forall_mem_atlas_halfSpaceChart
    (forall_mem_atlas_scalarRegularSublevel hreg hn le_add_self (hf.of_le hk))
    (isClosed_le hf.continuous continuous_const) le_rfl hn (k := k) b

/-- Every `C^k` Riemannian metric on a regular sublevel is induced by a `C^k` Riemannian
metric on the entire ambient manifold, including when the sublevel is noncompact. -/
theorem exists_contMDiffRiemannianMetric_extension_scalarRegularSublevel
    (g : letI := scalarRegularSublevelChartedSpace (hf.of_le (le_add_self.trans hk)) hreg hn
      haveI := isManifold_scalarRegularSublevel hreg hn le_rfl (hf.of_le (le_add_self.trans hk))
      ContMDiffRiemannianMetric (𝓡∂ (n + 1)) k (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace (𝓡∂ (n + 1)) : {x | f x ≤ a} → Type _)) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (le_add_self.trans hk)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn le_rfl (hf.of_le (le_add_self.trans hk))
    ∃ G : ContMDiffRiemannianMetric I k E (TangentSpace I : M → Type _),
      ∀ (x : {x | f x ≤ a}) (v w : TangentSpace (𝓡∂ (n + 1)) x),
        G.inner x (mfderiv (𝓡∂ (n + 1)) I Subtype.val x v)
          (mfderiv (𝓡∂ (n + 1)) I Subtype.val x w) = g.inner x v w := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (le_add_self.trans hk)) hreg hn
  have : IsManifold I ((k : ℕ∞ω) + 1) M :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast (le_top : k + 1 ≤ (⊤ : ℕ∞)))
  exact exists_contMDiffRiemannianMetric_extension_of_forall_mem_atlas_halfSpaceChart
    (forall_mem_atlas_scalarRegularSublevel hreg hn le_add_self (hf.of_le hk))
    (isClosed_le hf.continuous continuous_const) le_rfl hn (k := k) g

end TauCeti
