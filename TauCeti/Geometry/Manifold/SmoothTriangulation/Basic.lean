/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Convex.SecantEstimate
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Data.Finsupp.MapDomain

/-!
# Smooth triangulations of manifolds

A *smooth triangulation* of a manifold `M` (Whitehead's `C¹`-triangulation, Munkres' `Cʳ`
triangulation) is a homeomorphism `f : |K| ≃ₜ M` from the geometric realization of a simplicial
complex such that on every closed simplex `f` is `Cⁿ` with injective differential. These are the
triangulations through which a smooth manifold acquires its PL structure: by Whitehead's theorem
every smooth manifold, with or without boundary, has one, and any two have linearly isomorphic
subdivisions (Munkres, Theorems 10.5 and 10.6).

A nonempty closed simplex has empty interior in the coordinate space `σ → ℝ`, so smoothness on it
is smoothness within a set.
We read a map on the closed coordinate simplex `StandardSimplex σ` in barycentric coordinates,
that is, as a map on the set of weight vectors of Mathlib's `Convexity.StdSimplex ℝ σ` inside the
finite-dimensional space `σ → ℝ`. The map is a `Cⁿ` *immersion of the simplex* if it is the
restriction of a map `(σ → ℝ) → M` which is `Cⁿ` within that set and has, at every point of the
simplex, a derivative within the simplex that is injective on the directions of the simplex, the
vectors with coordinate sum zero; all derivatives within the simplex agree on these directions.
Munkres calls such maps non-degenerate. The notion is meant for `1 ≤ n`, as in Munkres; for
`n = 0` it still asks for an injective derivative. Munkres asks for an extension to a
neighbourhood of the simplex in its plane rather than smoothness within the closed simplex. We use
smoothness within the closed simplex: it makes sense when `M` has boundary or corners, where an
extension into `M` itself need not exist (the identity of `[0, 1]` has no differentiable extension
into `[0, 1]` near `0`).

Munkres defines a `Cʳ` triangulation as a homeomorphism onto `M` whose differential is injective
on the closed star of every point, not only on every closed simplex. By his Theorem 8.4 the two
conditions agree for homeomorphisms, and we use the simplexwise one, which is Whitehead's.

## Main definitions

* `TauCeti.IsSimplexImmersion I n g`: a map from a closed coordinate simplex into a manifold is a
  `Cⁿ` immersion of the simplex.
* `TauCeti.IsSmoothTriangulation I n f`: a homeomorphism from a realization onto a manifold is a
  `Cⁿ` triangulation.

## Main results

* `TauCeti.IsSimplexImmersion.comp_of_contMDiffOn`, `TauCeti.IsSimplexImmersion.comp`:
  post-composing with a map that is `Cⁿ` within a set containing the image, with injective
  differentials within that set, preserves immersions of simplices.
* `TauCeti.IsSimplexImmersion.comp_linear`: precomposing with a map of simplices that is linear
  and injective in barycentric coordinates preserves immersions of simplices.
* `TauCeti.IsSimplexImmersion.comp_comap`: relabelling the vertices of a simplex injectively
  preserves immersions of the simplex.
* `TauCeti.IsSmoothTriangulation.trans_diffeomorph`: a smooth triangulation can be pushed forward
  along a diffeomorphism.
* `TauCeti.IsSmoothTriangulation.realizationHomeomorph_trans`: relabelling the complex of a smooth
  triangulation by a simplicial isomorphism gives a smooth triangulation.
* `TauCeti.isSmoothTriangulation_realizationOneSimplexHomeomorphUnitInterval`: the standard
  one-simplex is a smooth triangulation of the unit interval, for every smoothness exponent.
* `TauCeti.exists_contMDiff_not_isSmoothTriangulation_trans`: following that triangulation by the
  analytic homeomorphism `t ↦ t ^ 2` of the interval does not give a `Cⁿ` triangulation for any
  `n`, so the injectivity of the differential is a genuine condition.

## References

* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Definitions 8.1–8.3, Theorem 8.4, and Theorems 10.5–10.6.
-/

public section

noncomputable section

open Set Function AbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {m n : WithTop ℕ∞}

variable (I n) in
/-- A map `g` from the closed coordinate simplex on `σ` into a manifold `M` is a `Cⁿ` immersion of
the simplex if, in barycentric coordinates, it is the restriction of a map `F : (σ → ℝ) → M` that
is `Cⁿ` within the standard simplex (the weight vectors of `Convexity.StdSimplex ℝ σ`) and that
has, at every point of the simplex, a derivative within the simplex which is injective on the
directions of the simplex, the vectors with coordinate sum zero.

Because `F` is a total map, for the empty vertex set `σ = ∅` (the empty coordinate simplex) this
holds exactly when `M` is nonempty. The convention is harmless: faces of an abstract simplicial
complex are nonempty, so `IsSmoothTriangulation` never involves `σ = ∅`. -/
def IsSimplexImmersion {σ : Finset ι} (g : StandardSimplex σ → M) : Prop :=
  ∃ F : (σ → ℝ) → M, (∀ x : StandardSimplex σ, F (fun a => x.val a) = g x) ∧
    ContMDiffOn 𝓘(ℝ, σ → ℝ) I n F (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights) ∧
    ∀ t : Convexity.StdSimplex ℝ σ, ∃ F' : (σ → ℝ) →L[ℝ] E,
      HasMFDerivWithinAt 𝓘(ℝ, σ → ℝ) I F (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights)
        t.weights F' ∧
        ∀ v : σ → ℝ, ∑ a, v a = 0 → F' v = 0 → v = 0

/-- Unfold `TauCeti.IsSimplexImmersion` into its defining witness. -/
theorem isSimplexImmersion_iff {σ : Finset ι} {g : StandardSimplex σ → M} :
    IsSimplexImmersion I n g ↔
      ∃ F : (σ → ℝ) → M, (∀ x : StandardSimplex σ, F (fun a => x.val a) = g x) ∧
        ContMDiffOn 𝓘(ℝ, σ → ℝ) I n F (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights) ∧
        ∀ t : Convexity.StdSimplex ℝ σ, ∃ F' : (σ → ℝ) →L[ℝ] E,
          HasMFDerivWithinAt 𝓘(ℝ, σ → ℝ) I F
            (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights) t.weights F' ∧
            ∀ v : σ → ℝ, ∑ a, v a = 0 → F' v = 0 → v = 0 :=
  Iff.rfl

/-- Composing a linear map from simplex coordinates with a map smooth within a set gives a
simplex immersion if the composite derivatives are injective on zero-sum directions. -/
theorem _root_.LinearMap.isSimplexImmersion_comp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Finset ι}
    (L : (σ → ℝ) →ₗ[ℝ] V) {F : V → M} {s : Set V}
    (hL : MapsTo L (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights) s)
    (hF : ContMDiffOn 𝓘(ℝ, V) I n F s)
    (hF' : ∀ t : Convexity.StdSimplex ℝ σ, ∃ F' : V →L[ℝ] E,
      HasMFDerivWithinAt 𝓘(ℝ, V) I F s (L t.weights) F' ∧
        ∀ v : σ → ℝ, ∑ a, v a = 0 → F' (L v) = 0 → v = 0) :
    IsSimplexImmersion I n (fun x : StandardSimplex σ => F (L fun a => x.val a)) := by
  -- The domain of `L` is finite dimensional, so `L` is continuous, and it is its own derivative.
  rw [← LinearMap.coe_toContinuousLinearMap' L] at hL hF' ⊢
  refine ⟨F ∘ L.toContinuousLinearMap, fun _ => rfl,
    hF.comp L.toContinuousLinearMap.contMDiff.contMDiffOn hL, fun t => ?_⟩
  obtain ⟨F', hFt, hinj⟩ := hF' t
  refine ⟨F'.comp L.toContinuousLinearMap,
    hFt.comp (⇑t.weights) L.toContinuousLinearMap.hasMFDerivWithinAt hL.subset_preimage,
    fun v hv hv0 => hinj v hv ?_⟩
  rwa [ContinuousLinearMap.comp_apply] at hv0

/-- Composing the barycentric map of an affinely independent vertex family with a map smooth
within its convex hull gives an immersion if the derivative is injective along its affine span. -/
theorem isSimplexImmersion_comp_linearCombination
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ : Finset ι} {p : σ → V} (hp : AffineIndependent ℝ p) {F : V → M}
    (hF : ContMDiffOn 𝓘(ℝ, V) I n F (convexHull ℝ (range p)))
    (hF' : ∀ x ∈ convexHull ℝ (range p), ∃ F' : V →L[ℝ] E,
      HasMFDerivWithinAt 𝓘(ℝ, V) I F (convexHull ℝ (range p)) x F' ∧
        ∀ v ∈ vectorSpan ℝ (range p), F' v = 0 → v = 0) :
    IsSimplexImmersion I n (fun y : StandardSimplex σ =>
      F (Fintype.linearCombination ℝ p fun a => y.val a)) := by
  -- The barycentric map is the linear combination of the vertices.
  let L : (σ → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ p
  have hL (v : σ → ℝ) : L v = ∑ a, v a • p a := Fintype.linearCombination_apply ℝ p v
  have hmaps : MapsTo L (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights)
      (convexHull ℝ (range p)) := by
    rw [← Finset.range_standardSimplex_coordinates,
      ← Finset.range_linearCombination_standardSimplex]
    rintro _ ⟨y, rfl⟩
    exact ⟨y, by simp only [hL, Fintype.linearCombination_apply]⟩
  refine L.isSimplexImmersion_comp hmaps hF fun t => ?_
  obtain ⟨F', hFt, hinj⟩ := hF' _ (hmaps ⟨t, rfl⟩)
  refine ⟨F', hFt, fun v hv hv0 => ?_⟩
  -- A direction of the simplex is sent into the vector span of its vertices.
  have hLv : L v ∈ vectorSpan ℝ (range p) := by
    have h := weightedVSub_mem_vectorSpan (s := Finset.univ) (w := v) hv p
    rwa [Finset.weightedVSub_eq_linear_combination _ hv, ← hL] at h
  have hL0 := hinj _ hLv hv0
  rw [hL] at hL0
  exact funext fun a => hp.eq_zero_of_sum_eq_zero
    (s := Finset.univ) hv hL0 a (Finset.mem_univ a)

namespace IsSimplexImmersion

variable {σ : Finset ι} {g : StandardSimplex σ → M}

/-- An immersion of a simplex of class `Cⁿ` is one of every lower class `Cᵐ`. -/
theorem of_le (h : IsSimplexImmersion I n g) (hmn : m ≤ n) : IsSimplexImmersion I m g := by
  obtain ⟨F, hFg, hF, hF'⟩ := h
  exact ⟨F, hFg, hF.of_le hmn, hF'⟩

/-- An immersion of a simplex is continuous. -/
theorem continuous (h : IsSimplexImmersion I n g) : Continuous g := by
  obtain ⟨F, hFg, hF, -⟩ := h
  exact Finset.continuous_of_continuousOn_coordinates hFg hF.continuousOn

/-- Post-composing an immersion of a simplex with a map that is `Cⁿ` within a set containing its
image, and has an injective derivative within that set at every point of the image, gives an
immersion of the simplex. -/
theorem comp_of_contMDiffOn (h : IsSimplexImmersion I n g) {φ : M → N} {s : Set M}
    (hgs : range g ⊆ s) (hφ : ContMDiffOn I J n φ s)
    (hφ' : ∀ y ∈ range g, ∃ φ' : TangentSpace I y →L[ℝ] TangentSpace J (φ y),
      HasMFDerivWithinAt I J φ s y φ' ∧ Injective φ') :
    IsSimplexImmersion J n (φ ∘ g) := by
  obtain ⟨F, hFg, hF, hF'⟩ := h
  -- `F` maps the simplex onto the image of `g`.
  have hFrange (t : Convexity.StdSimplex ℝ σ) : F t.weights ∈ range g := by
    rw [← Finset.standardSimplexHomeomorph_symm_val_comp_val σ t, hFg]
    exact mem_range_self _
  have hmaps : MapsTo F (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights) s := by
    rintro _ ⟨t, rfl⟩
    exact hgs (hFrange t)
  refine ⟨φ ∘ F, fun x => by simp [hFg], hφ.comp hF hmaps, fun t => ?_⟩
  obtain ⟨F', hFt, hinj⟩ := hF' t
  obtain ⟨φ', hφt, hφinj⟩ := hφ' _ (hFrange t)
  exact ⟨φ'.comp F', hφt.comp (⇑t.weights) hFt hmaps.subset_preimage,
    fun v hv hv0 => hinj v hv (hφinj (hv0.trans (map_zero _).symm))⟩

/-- Post-composing an immersion of a simplex with a `Cⁿ` map whose differential is injective at
every point gives an immersion of the simplex. -/
theorem comp (h : IsSimplexImmersion I n g) {φ : M → N} (hφ : ContMDiff I J n φ)
    (hφ' : ∀ x, Injective (mfderiv I J φ x)) :
    IsSimplexImmersion J n (φ ∘ g) :=
  h.comp_of_contMDiffOn (subset_univ _) hφ.contMDiffOn fun y _ =>
    ⟨_, (mdifferentiableAt_of_mfderiv_injective (hφ' y)).hasMFDerivAt.hasMFDerivWithinAt, hφ' y⟩

/-- Precomposing an immersion of a simplex with a map of simplices that is linear in barycentric
coordinates, and injective on the directions of its domain, gives an immersion of the simplex. -/
theorem comp_linear {κ : Type*} {τ : Finset κ} (h : IsSimplexImmersion I n g)
    {φ : StandardSimplex τ → StandardSimplex σ} (L : (τ → ℝ) →ₗ[ℝ] (σ → ℝ))
    (hφ : ∀ x : StandardSimplex τ, (fun a : σ => (φ x).val a) = L fun a : τ => x.val a)
    (hL : ∀ v : τ → ℝ, ∑ a, v a = 0 → L v = 0 → v = 0) :
    IsSimplexImmersion I n (g ∘ φ) := by
  obtain ⟨F, hFg, hF, hF'⟩ := h
  -- `L` maps the simplex of `τ` into the simplex of `σ`, as `φ` does, so it preserves coordinate
  -- sums.
  have hmaps : MapsTo L (range fun t : Convexity.StdSimplex ℝ τ => ⇑t.weights)
      (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights) := by
    rw [← Finset.range_standardSimplex_coordinates, ← Finset.range_standardSimplex_coordinates]
    exact mapsTo_range_iff.mpr fun x => ⟨φ x, hφ x⟩
  have hsum := L.sum_apply_eq_of_mapsTo_range_weights hmaps
  suffices IsSimplexImmersion I n (fun x : StandardSimplex τ => F (L fun a => x.val a)) by
    simpa only [← hφ, hFg, comp_def] using this
  refine L.isSimplexImmersion_comp hmaps hF fun t => ?_
  obtain ⟨s, hs⟩ := hmaps ⟨t, rfl⟩
  obtain ⟨F', hFs, hinj⟩ := hF' s
  have hFt : HasMFDerivWithinAt 𝓘(ℝ, σ → ℝ) I F
      (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights) (L t.weights) F' := by
    rw [← hs]
    exact hFs
  exact ⟨F', hFt, fun v hv hv0 => hL v hv (hinj (L v) ((hsum v).trans hv) hv0)⟩

/-- Relabelling the vertices of a simplex along an injective map preserves immersions of the
simplex: pulling barycentric coordinates back along the relabelling is a linear isomorphism of
closed simplices. -/
theorem comp_comap {κ : Type*} [DecidableEq κ] {f : ι ↪ κ} (h : IsSimplexImmersion I n g) :
    IsSimplexImmersion I n (g ∘ fun x : StandardSimplex (σ.image f) =>
      StandardSimplex.comap (f := f) x) := by
  refine h.comp_linear (LinearMap.funLeft ℝ ℝ fun a : σ =>
      (⟨f a, Finset.mem_image_of_mem f a.property⟩ : σ.image f))
    (fun x => funext fun a => by simp [LinearMap.funLeft_apply])
    (fun v _ hv => funext fun b => ?_)
  obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.property
  have h0 := congrFun hv ⟨a, ha⟩
  simp only [LinearMap.funLeft_apply, Pi.zero_apply] at h0
  rw [Pi.zero_apply, ← h0]
  exact congrArg v (Subtype.ext hab.symm)

/-- Relabelling the vertices of a simplex along an injective map, in the other direction: pushing
barycentric coordinates forward along the relabelling is a linear isomorphism of closed simplices,
so it carries immersions of the simplex on the image to immersions of the simplex. -/
theorem comp_map {κ : Type*} [DecidableEq κ] {f : ι ↪ κ} {g : StandardSimplex (σ.image f) → M}
    (h : IsSimplexImmersion I n g) :
    IsSimplexImmersion I n (g ∘ fun x : StandardSimplex σ => StandardSimplex.map x f) := by
  -- Each vertex of the image simplex has a unique preimage in `σ`.
  have hpre (b : σ.image f) : ∃ a : σ, f a = b := by
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.property
    exact ⟨⟨a, ha⟩, hab⟩
  choose pre hpre using hpre
  have hpre_f (a : σ) : pre ⟨f a, Finset.mem_image_of_mem f a.property⟩ = a :=
    Subtype.ext (f.injective (hpre _))
  refine h.comp_linear (LinearMap.funLeft ℝ ℝ pre) (fun x => funext fun b => ?_)
    (fun v _ hv => funext fun a => ?_)
  · rw [LinearMap.funLeft_apply, StandardSimplex.map_apply,
      Finset.sum_eq_single_of_mem (pre b).val (pre b).property fun a ha hne => ?_]
    · rw [ite_eq_left (hpre b)]
    · refine ite_eq_right fun hab => absurd ?_ hne
      have := congrArg pre (Subtype.ext hab : (⟨f a, Finset.mem_image_of_mem f ha⟩ : σ.image f) = b)
      rw [hpre_f ⟨a, ha⟩] at this
      exact congrArg Subtype.val this
  · have h0 := congrFun hv ⟨f a, Finset.mem_image_of_mem f a.property⟩
    rwa [LinearMap.funLeft_apply, hpre_f] at h0

end IsSimplexImmersion

variable (I n) in
/-- A homeomorphism `f` from the realization of a simplicial complex `K` onto a manifold `M` is a
`Cⁿ` triangulation of `M` if it is a `Cⁿ` immersion on every closed simplex of `K`. This is
Whitehead's notion of a `C¹`-triangulation, in class `Cⁿ`. -/
def IsSmoothTriangulation {K : AbstractSimplicialComplex ι} (f : Realization K ≃ₜ M) : Prop :=
  ∀ σ : Face K, IsSimplexImmersion I n (f ∘ faceInclusion K σ)

/-- Unfold `TauCeti.IsSmoothTriangulation`: `f` is an immersion on every closed simplex. -/
theorem isSmoothTriangulation_iff {K : AbstractSimplicialComplex ι} {f : Realization K ≃ₜ M} :
    IsSmoothTriangulation I n f ↔ ∀ σ : Face K, IsSimplexImmersion I n (f ∘ faceInclusion K σ) :=
  Iff.rfl

namespace IsSmoothTriangulation

variable {K : AbstractSimplicialComplex ι} {f : Realization K ≃ₜ M}

/-- A smooth triangulation of class `Cⁿ` is one of every lower class `Cᵐ`. -/
theorem of_le (h : IsSmoothTriangulation I n f) (hmn : m ≤ n) : IsSmoothTriangulation I m f :=
  fun σ => (h σ).of_le hmn

/-- A smooth triangulation of `M` followed by a diffeomorphism `M ≃ N` is a smooth triangulation
of `N`. The diffeomorphism may be of any class `Cᵐ` with `n ≤ m` and `m ≠ 0`. -/
theorem trans_diffeomorph (h : IsSmoothTriangulation I n f) (Φ : M ≃ₘ^m⟮I, J⟯ N) (hnm : n ≤ m)
    (hm : m ≠ 0) : IsSmoothTriangulation J n (f.trans Φ.toHomeomorph) := fun σ =>
  -- `(f.trans Φ.toHomeomorph) ∘ faceInclusion K σ` is `Φ ∘ (f ∘ faceInclusion K σ)` by definition.
  (h σ).comp (φ := Φ) (Φ.contMDiff.of_le hnm) (fun x => by
    rw [← Φ.mfderivToContinuousLinearEquiv_coe hm]
    exact (Φ.mfderivToContinuousLinearEquiv hm x).injective)

/-- Relabelling the complex of a smooth triangulation by a simplicial isomorphism gives a smooth
triangulation: precomposing with the homeomorphism of realizations induced by mutually inverse
simplicial maps preserves smooth triangulations. -/
theorem realizationHomeomorph_trans {κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {L : AbstractSimplicialComplex κ} {f : Realization L ≃ₜ M} (h : IsSmoothTriangulation I n f)
    (φ : _root_.PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (ψ : _root_.PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    (hψφ : ψ.comp φ = .id K.toPreAbstractSimplicialComplex)
    (hφψ : φ.comp ψ = .id L.toPreAbstractSimplicialComplex) :
    IsSmoothTriangulation I n ((φ.realizationHomeomorph ψ hψφ hφψ).trans f) := fun σ => by
  -- On the face `σ`, the vertex map `φ` is injective, since `ψ` undoes it.
  have hφ : Injective φ := LeftInverse.injective (g := ψ) fun a => by
    rw [← _root_.PreAbstractSimplicialComplex.SimplicialMap.comp_apply, hψφ,
      _root_.PreAbstractSimplicialComplex.SimplicialMap.id_apply]
  let φσ : σ.val → σ.val.image φ := fun a => ⟨φ a, Finset.mem_image_of_mem φ a.property⟩
  have hφσ : Injective φσ := fun a b hab => Subtype.ext (hφ (congrArg Subtype.val hab))
  have hfactor : (φ.realizationHomeomorph ψ hψφ hφψ).trans f ∘ faceInclusion K σ =
      (f ∘ faceInclusion L ⟨σ.val.image φ, φ.map_face σ.property⟩) ∘ fun x => StandardSimplex.map x
          φ := by
    funext x
    simp only [comp_apply, Homeomorph.trans_apply,
      _root_.PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply]
    exact congrArg f (congrFun (φ.realizationMap_comp_faceInclusion σ) x)
  rw [hfactor]
  -- In barycentric coordinates, the map of simplices extends the coordinates by zero along `φ`.
  refine (h _).comp_linear (Function.ExtendByZero.linearMap ℝ ℝ φσ) (fun x => funext fun b => ?_)
    (fun v _ hv => funext fun a => ?_)
  · obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.property
    obtain rfl : b = φσ ⟨a, ha⟩ := Subtype.ext hab.symm
    rw [StandardSimplex.map_val, Finsupp.coe_mapDomain_eq_extend hφ,
      Function.ExtendByZero.linearMap_apply, hφσ.extend_apply, hφ.extend_apply]
  · simpa only [Function.ExtendByZero.linearMap_apply, hφσ.extend_apply, Pi.zero_apply] using
      congrFun hv (φσ a)

end IsSmoothTriangulation

/-! ### The standard one-simplex triangulates the unit interval -/

section UnitInterval

/-- On a face `σ` of the standard one-simplex, the barycentric coordinate at the vertex `1`, as a
linear functional on `σ → ℝ`; it vanishes when `1 ∉ σ`. -/
private def coordOne (σ : Finset (Fin 2)) : (σ → ℝ) →L[ℝ] ℝ :=
  if h : (1 : Fin 2) ∈ σ then ContinuousLinearMap.proj (⟨1, h⟩ : σ) else 0

private theorem coordOne_apply_coe {σ : Finset (Fin 2)} (x : StandardSimplex σ) :
    coordOne σ (fun a => x.val a) = x.val 1 := by
  by_cases h : (1 : Fin 2) ∈ σ
  · simp [coordOne, h]
  · simpa [coordOne, h] using
      (Finsupp.notMem_support_iff.mp fun h' => h (StandardSimplex.support_subset x h')).symm

private theorem coordOne_weights_mem_Icc {σ : Finset (Fin 2)} (t : Convexity.StdSimplex ℝ σ) :
    coordOne σ t.weights ∈ Icc (0 : ℝ) 1 := by
  by_cases h : (1 : Fin 2) ∈ σ
  · simp [coordOne, h, t.weights_apply_le_one]
  · simp [coordOne, h]

/-- The coordinate at the vertex `1` is injective on the directions of every face of the standard
one-simplex. -/
private theorem eq_zero_of_coordOne_eq_zero {σ : Finset (Fin 2)} {v : σ → ℝ}
    (hv : ∑ a, v a = 0) (hv1 : coordOne σ v = 0) : v = 0 := by
  have h1 : ∀ b : σ, (b : Fin 2) = 1 → v b = 0 := by
    intro b hb
    have h : (1 : Fin 2) ∈ σ := hb ▸ b.property
    obtain rfl : b = ⟨1, h⟩ := Subtype.ext hb
    simpa [coordOne, h] using hv1
  have key : ∀ c d : Fin 2, c ≠ 1 → d ≠ c → d = 1 := by decide
  funext a
  by_cases ha : (a : Fin 2) = 1
  · exact h1 a ha
  · rwa [Finset.sum_eq_single a (fun b _ hba => h1 b (key a b ha fun h => hba (Subtype.ext h)))
      (by simp)] at hv


/-- The within-derivative of `projIcc` composed with the barycentric coordinate at the vertex `1` is
injective on the directions of every face of the standard one-simplex. -/
private theorem eq_zero_of_mfderivWithin_projIcc_comp_coordOne {σ : Finset (Fin 2)}
    (t : Convexity.StdSimplex ℝ σ) {v : σ → ℝ} (hv : ∑ a, v a = 0)
    (hv0 : ((mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1)
      (coordOne σ t.weights)).comp (coordOne σ)) v = 0) : v = 0 := by
  have hz := coordOne_weights_mem_Icc t
  refine eq_zero_of_coordOne_eq_zero hv ?_
  -- The tangent spaces of `ℝ` are `ℝ` itself, and their unit vector is `1 : ℝ`.
  have hsmul : coordOne σ v • (1 : TangentSpace 𝓘(ℝ) (coordOne σ t.weights)) =
      coordOne σ v :=
    mul_one (M := ℝ) _
  have hv0' : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1)
      (coordOne σ t.weights) (coordOne σ v • 1) = 0 := by
    rw [hsmul]
    exact hv0
  rw [map_smul, mfderivWithin_projIcc_one hz] at hv0'
  refine (smul_eq_zero.mp hv0').resolve_right fun h1 => ?_
  -- The unit tangent vector of the interval is nonzero, since its image in `ℝ` is `1`.
  have h := mfderiv_subtypeVal_Icc_one (projIcc 0 1 zero_le_one (coordOne σ t.weights))
  rw [h1, map_zero] at h
  exact zero_ne_one (α := ℝ) h

/-- The standard one-simplex, realized as the unit interval through its second barycentric
coordinate, is a `Cⁿ` triangulation of the unit interval for every `n`. -/
theorem isSmoothTriangulation_realizationOneSimplexHomeomorphUnitInterval :
    IsSmoothTriangulation (𝓡∂ 1) n realizationOneSimplexHomeomorphUnitInterval := by
  intro σ
  refine ⟨fun y => projIcc 0 1 zero_le_one (coordOne σ.val y), fun x => ?_, ?_, fun t => ?_⟩
  · apply Subtype.ext
    dsimp only
    rw [coordOne_apply_coe, comp_apply, realizationOneSimplexHomeomorphUnitInterval_coe,
      faceInclusion_val, projIcc_of_mem]
    have hle := Realization.le_one _ (faceInclusion _ σ x) 1
    rw [faceInclusion_val] at hle
    exact ⟨StandardSimplex.nonneg x 1, hle⟩
  · exact contMDiffOn_projIcc.comp (coordOne σ.val).contMDiff.contMDiffOn
      (by rintro _ ⟨t, rfl⟩; exact coordOne_weights_mem_Icc t)
  · have hz := coordOne_weights_mem_Icc t
    have hp := ((contMDiffOn_projIcc (n := 1) _ hz).mdifferentiableWithinAt one_ne_zero)
    refine ⟨(mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1)
      (coordOne σ.val t.weights)).comp (coordOne σ.val),
      hp.hasMFDerivWithinAt.comp _ (coordOne σ.val).hasMFDerivWithinAt
        (by rintro _ ⟨t, rfl⟩; exact coordOne_weights_mem_Icc t), fun v hv hv0 => ?_⟩
    exact eq_zero_of_mfderivWithin_projIcc_comp_coordOne t hv hv0

/-- Squaring, as a self-homeomorphism of the unit interval. -/
private def sqHomeomorph : unitInterval ≃ₜ unitInterval where
  toFun t := ⟨(t : ℝ) ^ 2, by simpa [sq] using unitInterval.mul_mem t.property t.property⟩
  invFun t := ⟨√(t : ℝ), Real.sqrt_nonneg _, Real.sqrt_le_one.mpr t.property.2⟩
  left_inv t := Subtype.ext (Real.sqrt_sq t.property.1)
  right_inv t := Subtype.ext (Real.sq_sqrt t.property.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem contMDiff_sqHomeomorph : ContMDiff (𝓡∂ 1) (𝓡∂ 1) n sqHomeomorph :=
  contMDiff_iff_comp_subtypeVal_Icc.mpr
    ⟨sqHomeomorph.continuous,
      (contDiff_id.pow 2).contMDiff.comp (contMDiff_subtypeVal_Icc (x := 0) (y := 1))⟩

/-- If `F` extends the standard triangulation of the unit interval followed by squaring on a face
`σ`, then, read in `ℝ`, `F` is the square of the barycentric coordinate at the vertex `1` on the
standard simplex. -/
private theorem eqOn_sq_of_trans_sqHomeomorph {σ : Face (⊤ : AbstractSimplicialComplex (Fin 2))}
    {F : (σ.val → ℝ) → unitInterval} (hFg : ∀ x : StandardSimplex σ.val, F (fun a => x.val a) =
      (realizationOneSimplexHomeomorphUnitInterval.trans sqHomeomorph ∘ faceInclusion ⊤ σ) x)
    (i₁ : σ.val) (hi₁ : (i₁ : Fin 2) = 1) :
    EqOn (fun y => (y i₁) ^ 2) (Subtype.val ∘ F)
      (range fun t : Convexity.StdSimplex ℝ σ.val => ⇑t.weights) := by
  rw [← Finset.range_standardSimplex_coordinates]
  rintro _ ⟨x, rfl⟩
  simp [hFg, sqHomeomorph, hi₁]

/-- Smoothness of a triangulating homeomorphism on every simplex does not make it a smooth
triangulation: following the standard triangulation of the unit interval by the analytic
homeomorphism `t ↦ t ^ 2`, whose derivative vanishes at `0`, gives a homeomorphism that is not a
`Cⁿ` triangulation for any `n`. In particular, `IsSmoothTriangulation.trans_diffeomorph` fails for
smooth homeomorphisms. -/
theorem exists_contMDiff_not_isSmoothTriangulation_trans :
    ∃ h : unitInterval ≃ₜ unitInterval, ContMDiff (𝓡∂ 1) (𝓡∂ 1) ω h ∧
      ∀ n, ¬IsSmoothTriangulation (𝓡∂ 1) n
        (realizationOneSimplexHomeomorphUnitInterval.trans h) := by
  refine ⟨sqHomeomorph, contMDiff_sqHomeomorph, fun n hT => ?_⟩
  let σ : Face (⊤ : AbstractSimplicialComplex (Fin 2)) := ⟨Finset.univ, Finset.univ_nonempty⟩
  let S := range fun t : Convexity.StdSimplex ℝ σ.val => ⇑t.weights
  let i₀ : σ.val := ⟨0, Finset.mem_univ _⟩
  let i₁ : σ.val := ⟨1, Finset.mem_univ _⟩
  let t₀ : Convexity.StdSimplex ℝ σ.val := .single i₀
  let t₁ : Convexity.StdSimplex ℝ σ.val := .single i₁
  obtain ⟨F, hFg, -, hF'⟩ := hT σ
  obtain ⟨F', hFt₀, hinj⟩ := hF' t₀
  -- Read in `ℝ`, the map is `y ↦ (y i₁) ^ 2` on the simplex.
  have hformula : EqOn (fun y => (y i₁) ^ 2) (Subtype.val ∘ F) S :=
    eqOn_sq_of_trans_sqHomeomorph hFg i₁ rfl
  -- Its derivative at the vertex `i₀` is zero within the simplex.
  have hzero : HasFDerivWithinAt (Subtype.val ∘ F) (0 : (σ.val → ℝ) →L[ℝ] ℝ) S t₀.weights := by
    simpa [t₀, i₀, i₁] using ((hasFDerivWithinAt_apply (𝕜 := ℝ) i₁ (⇑t₀.weights) S).pow 2).congr
      hformula.symm (hformula ⟨t₀, rfl⟩).symm
  -- The derivative supplied by `hT`, read in `ℝ`, is another derivative of the same function
  -- within the simplex there.
  -- Typed into `ℝ` rather than a tangent space of `ℝ`, so that `ℝ`'s own instances are used.
  let L : (σ.val → ℝ) →L[ℝ] ℝ := (mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val (F t₀.weights)).comp F'
  have hG : HasFDerivWithinAt (Subtype.val ∘ F) L S t₀.weights :=
    ((((contMDiff_subtypeVal_Icc (x := 0) (y := 1) (n := 1)) (F t₀.weights)).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt _ hFt₀).hasFDerivWithinAt
  -- The edge direction from `i₀` to `i₁` has coordinate sum zero, so both derivatives agree on it.
  have hsum : ∑ a, (⇑t₁.weights - ⇑t₀.weights) a = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Convexity.StdSimplex.total_of_fintype,
      sub_self]
  have hv : L (⇑t₁.weights - ⇑t₀.weights) = 0 :=
    hG.apply_eq_of_sum_eq_zero hzero ⟨t₀, rfl⟩ hsum
  have hF'v : F' (⇑t₁.weights - ⇑t₀.weights) = 0 :=
    (isImmersionOfComplement_subtypeVal_Icc (n := 1)).mfderiv_injective one_ne_zero _
      (hv.trans (map_zero _).symm)
  have := congrFun (hinj _ hsum hF'v) i₁
  simp [t₀, t₁, i₀, i₁] at this

end UnitInterval

end TauCeti
