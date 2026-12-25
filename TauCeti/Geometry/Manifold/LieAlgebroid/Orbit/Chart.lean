/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.LieAlgebroid.AnchorDistribution
public import TauCeti.Geometry.Manifold.LieAlgebroid.Orbit
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support

/-!
# Orbit charts of a Lie algebroid

Let `A` be a smooth Lie algebroid of finite rank over a finite-dimensional Hausdorff manifold `M`
without boundary, with anchor `ρ`. The rank of the anchor is constant on every orbit
(`TauCeti.LieAlgebroid.finrank_anchorDistribution_of_mem_orbit`), since the flows of anchors of
sections preserve the anchor distribution `ρ(A)`.

Sussmann's orbit charts compose these flows. For smooth sections `a 0, …, a (k-1)` with complete
anchors, the map

`t ↦ orderedFlowOf ρ(a) t x = φ^ρ(a 0)_(t 0) ∘ ⋯ ∘ φ^ρ(a (k-1))_(t (k-1)) x`

from `ℝᵏ` takes values in the orbit of `x`, and its derivative at every time takes values in the
anchor distribution (`TauCeti.LieAlgebroid.mfderiv_orderedFlowOf_anchorField_apply_mem`). If the
anchors `ρ(a i)(x)` form a basis of `ρ(A_x)`, it is an immersion near `0`, and there the image of
its derivative is the whole anchor distribution
(`TauCeti.LieAlgebroid.eventually_isImmersionAt_and_range_mfderiv_orderedFlowOf_anchorField_eq`):
it is injective, and the anchor distribution has the same dimension `k` along the orbit. Such
sections exist at every point, whatever the rank of the anchor there: lift a basis of `ρ(A_x)` to
compactly supported sections, whose anchors are then complete
(`TauCeti.LieAlgebroid.exists_linearIndependent_anchorField_span_eq`,
`TauCeti.LieAlgebroid.isCompleteVectorField_anchorField`). So every point has an orbit chart
(`TauCeti.LieAlgebroid.exists_orbitChart`).

The orbit's own topology and smooth structure, glued from these charts, are not built here.

## Main results

* `TauCeti.LieAlgebroid.finrank_anchorDistribution_of_mem_orbit`: the rank of the anchor is
  constant on orbits.
* `TauCeti.LieAlgebroid.mfderiv_orderedFlowOf_anchorField_apply_mem`: composite flows of anchors
  are tangent to the anchor distribution in the times.
* `TauCeti.LieAlgebroid.eventually_isImmersionAt_and_range_mfderiv_orderedFlowOf_anchorField_eq`:
  for anchors forming a basis of `ρ(A_x)`, the composite flow is an immersion near `0` whose
  derivative has image the anchor distribution.
* `TauCeti.LieAlgebroid.exists_orbitChart`: every point has an orbit chart.

## References

* H. J. Sussmann, *Orbits of families of vector fields and integrability of distributions*,
  Trans. Amer. Math. Soc. 180 (1973), 171–188.
* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Theorem 4.1 and Lemma 4.2 (for Poisson
  manifolds).
* R. L. Fernandes, *Lie algebroids, holonomy and characteristic classes*, Adv. Math. 170 (2002),
  119–179, Section 1.
-/

public section

noncomputable section

open Bundle Manifold Module Set Filter
open scoped ContDiff Topology

namespace TauCeti

namespace LieAlgebroid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : LieAlgebroid I F V)

/-- The anchor of a section with compact closed support is a complete vector field. -/
theorem isCompleteVectorField_anchorField [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] {a : Cₛ^∞⟮I; F, V⟯} (ha : IsCompact a.tsupport) :
    IsCompleteVectorField (A.anchorField a) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  exact isCompleteVectorField_of_isCompact_of_eq_zero_off
    ((A.anchorField a).contMDiff.of_le (by simp)) ha fun z hz ↦ by
      rw [anchorField_apply, a.eq_zero_of_notMem_tsupport hz, map_zero]

/-- For smooth sections `a i` with complete anchors, the composite flow
`t ↦ φ^ρ(a 0)_(t 0) ∘ ⋯ ∘ φ^ρ(a (k-1))_(t (k-1)) x` is smooth. -/
theorem contMDiff_orderedFlowOf_anchorField [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] {k : ℕ} {a : Fin k → Cₛ^∞⟮I; F, V⟯}
    (hc : ∀ i, IsCompleteVectorField (A.anchorField (a i))) (x : M) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞
      (fun s ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) s x) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  exact (contMDiff_orderedFlowOf_uncurry (n := (⊤ : ℕ∞)) (by simp)
    (fun i ↦ (A.anchorField (a i)).contMDiff) hc).comp (contMDiff_id.prodMk contMDiff_const)

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F V I]

/-- **Sections whose anchors form a basis of the anchor distribution at a point.** At every
point `x` there are `finrank ℝ (ρ(A_x))` compactly supported smooth sections whose anchors at `x`
are linearly independent and span `ρ(A_x)`. -/
theorem exists_linearIndependent_anchorField_span_eq (x : M) :
    ∃ a : Fin (finrank ℝ (A.anchorDistribution x)) → Cₛ^∞⟮I; F, V⟯,
      (∀ i, IsCompact (a i).tsupport) ∧ LinearIndependent ℝ (fun i ↦ A.anchorField (a i) x) ∧
        Submodule.span ℝ (range fun i ↦ A.anchorField (a i) x) = A.anchorDistribution x := by
  let b := Module.finBasis ℝ (A.anchorDistribution x)
  have hw (i) : ∃ w : V x, A.anchor x w = b i := A.mem_anchorDistribution.1 (b i).property
  choose w hw using hw
  have ha (i) := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset (I := I) (F := F)
    (n := ∞) x (w i) univ_mem
  choose a hax hac _ using ha
  have hab : (fun i ↦ A.anchorField (a i) x) = (A.anchorDistribution x).subtype ∘ b := by
    funext i
    simp only [anchorField_apply, hax, hw, Function.comp_apply, Submodule.subtype_apply]
  refine ⟨a, hac, ?_, ?_⟩
  · rw [hab]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
  · rw [hab, range_comp, Submodule.span_image, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]

variable [I.Boundaryless] [FiniteDimensional ℝ F]

/-- **The rank of the anchor is constant on orbits.** -/
theorem finrank_anchorDistribution_of_mem_orbit {x y : M} (hy : y ∈ A.orbit x) :
    finrank ℝ (A.anchorDistribution y) = finrank ℝ (A.anchorDistribution x) := by
  have h : A.orbitRel ≤ Setoid.ker fun z ↦ finrank ℝ (A.anchorDistribution z) :=
    A.orbitRel_le_iff.2 fun a _ _ ht ↦
      Setoid.ker_def.2 (A.finrank_anchorDistribution_flowOf_anchorField a ht).symm
  exact (Setoid.ker_def.1 (Setoid.le_def.1 h (A.mem_orbit_iff.1 hy))).symm

section Chart

variable {k : ℕ} {a : Fin k → Cₛ^∞⟮I; F, V⟯}

/-- **Composite flows of anchors are tangent to the anchor distribution.** For smooth sections
`a i` with complete anchors, the derivative of
`t ↦ φ^ρ(a 0)_(t 0) ∘ ⋯ ∘ φ^ρ(a (k-1))_(t (k-1)) x` at any times `t` takes values in the anchor
distribution at its value. -/
theorem mfderiv_orderedFlowOf_anchorField_apply_mem
    (hc : ∀ i, IsCompleteVectorField (A.anchorField (a i))) (x : M) (t τ : Fin k → ℝ) :
    mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun s ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) s x) t τ ∈
      A.anchorDistribution (orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  refine mfderiv_orderedFlowOf_apply_mem (fun i ↦ (A.anchorField (a i)).contMDiff.of_le (by simp))
    hc (fun i y ↦ A.anchorField_apply_mem_anchorDistribution (a i) y) (fun i s y w hw ↦ ?_) x t τ
  rw [← A.map_mfderiv_flowOf_anchorField (a i) ((hc i).mem_flowDomain s y)]
  exact Submodule.mem_map_of_mem hw

/-- **Orbit charts.** Let `a i` be smooth sections with complete anchors whose values at `x` form a
basis of the anchor distribution `ρ(A_x)`. Then, for all times `t` near `0`, the composite flow
`t ↦ φ^ρ(a 0)_(t 0) ∘ ⋯ ∘ φ^ρ(a (k-1))_(t (k-1)) x` is an immersion at `t`, and the image of its
derivative at `t` is the anchor distribution at its value. -/
theorem eventually_isImmersionAt_and_range_mfderiv_orderedFlowOf_anchorField_eq
    (hc : ∀ i, IsCompleteVectorField (A.anchorField (a i))) {x : M}
    (hli : LinearIndependent ℝ fun i ↦ A.anchorField (a i) x)
    (hspan : Submodule.span ℝ (range fun i ↦ A.anchorField (a i) x) = A.anchorDistribution x) :
    ∀ᶠ t in 𝓝 (0 : Fin k → ℝ),
      IsImmersionAt 𝓘(ℝ, Fin k → ℝ) I ∞
          (fun s ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) s x) t ∧
        LinearMap.range (mfderiv 𝓘(ℝ, Fin k → ℝ) I
            (fun s ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) s x) t :
              TangentSpace 𝓘(ℝ, Fin k → ℝ) t →ₗ[ℝ] _) =
          A.anchorDistribution (orderedFlowOf (fun i ↦ A.anchorField (a i)) t x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let φ : (Fin k → ℝ) → M := fun s ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) s x
  have hv (i) := (A.anchorField (a i)).contMDiff.of_le (m := 1) (by simp)
  have hφ : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ φ := A.contMDiff_orderedFlowOf_anchorField hc x
  have h0 : IsImmersionAt 𝓘(ℝ, Fin k → ℝ) I ∞ φ 0 :=
    (hφ.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (mem_univ _) (by simp)).2
      (injective_mfderiv_orderedFlowOf_zero hv hc hli)
  have hk : finrank ℝ (A.anchorDistribution x) = k := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  filter_upwards [IsOpen.isImmersionAt.mem_nhds h0] with t ht
  refine ⟨ht, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨τ, rfl⟩
    exact A.mfderiv_orderedFlowOf_anchorField_apply_mem hc x t τ
  · rw [LinearMap.finrank_range_of_inj (ht.mfderiv_injective (by simp)),
      A.finrank_anchorDistribution_of_mem_orbit (A.orderedFlowOf_mem_orbit a t x), hk]
    exact Module.finrank_fin_fun ℝ

end Chart

/-- **Every point has an orbit chart**, whatever the rank `k` of the anchor there. There is a
smooth map `φ : ℝᵏ → M` with `φ 0 = x` and values in the orbit of `x`, whose derivative takes values
in the anchor distribution everywhere, and which near `0` is an immersion with derivative onto
the anchor distribution. It is a composite of flows of anchors of sections. -/
theorem exists_orbitChart (x : M) :
    ∃ φ : (Fin (finrank ℝ (A.anchorDistribution x)) → ℝ) → M,
      ContMDiff 𝓘(ℝ, Fin (finrank ℝ (A.anchorDistribution x)) → ℝ) I ∞ φ ∧ φ 0 = x ∧
        (∀ t, φ t ∈ A.orbit x) ∧
        (∀ t τ, mfderiv 𝓘(ℝ, Fin (finrank ℝ (A.anchorDistribution x)) → ℝ) I φ t τ ∈
          A.anchorDistribution (φ t)) ∧
        ∀ᶠ t in 𝓝 0, IsImmersionAt 𝓘(ℝ, Fin (finrank ℝ (A.anchorDistribution x)) → ℝ) I ∞ φ t ∧
          LinearMap.range (mfderiv 𝓘(ℝ, Fin (finrank ℝ (A.anchorDistribution x)) → ℝ) I φ t :
              TangentSpace 𝓘(ℝ, Fin (finrank ℝ (A.anchorDistribution x)) → ℝ) t →ₗ[ℝ] _) =
            A.anchorDistribution (φ t) := by
  obtain ⟨a, hac, hli, hspan⟩ := A.exists_linearIndependent_anchorField_span_eq x
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc (i) := A.isCompleteVectorField_anchorField (hac i)
  exact ⟨fun s ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) s x,
    A.contMDiff_orderedFlowOf_anchorField hc x,
    congrFun (orderedFlowOf_zero _) x, fun t ↦ A.orderedFlowOf_mem_orbit a t x,
    A.mfderiv_orderedFlowOf_anchorField_apply_mem hc x,
    A.eventually_isImmersionAt_and_range_mfderiv_orderedFlowOf_anchorField_eq hc hli hspan⟩

end LieAlgebroid

end TauCeti
