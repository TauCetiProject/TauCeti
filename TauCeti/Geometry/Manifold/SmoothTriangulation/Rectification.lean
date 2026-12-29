/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Perturbation

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.HalfSpace
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Approximation
import TauCeti.Geometry.Manifold.SmoothTriangulation.Edgewise
import TauCeti.Geometry.Manifold.SmoothTriangulation.Lipschitz.Basic

/-!
# Making an embedding of a complex rectilinear near a compact set

Let `f : |K| → E` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex `K` on a finite
vertex type into a finite-dimensional real normed space, let `A` be a compact subset of `E` and
`U` an open neighbourhood of `A`. For all sufficiently fine edgewise subdivisions of `K` there is
an injective star immersion `g` of the subdivision, of class `min n ∞`, which

* is uniformly as close to `f` as desired,
* equals `f ∘ π` wherever `f ∘ π` lands outside `U`, where `π` is the canonical map from the
  realization of the subdivision onto `|K|`,
* is rectilinear on every closed simplex of the subdivision whose image meets `A`: on such a
  simplex, `g` is the combination of its values at the vertices, with the barycentric coordinates
  as weights, and
* keeps every convex set `S` that `f` meets in whole closed simplices near `U`: if `f` sends
  the closed carrier simplex of every point it maps into `S ∩ U` into `S`, then `g` sends every
  point that `f ∘ π` maps into `S` into `S`, and
* preserves the inverse image of each supporting hyperplane exactly, provided membership in
  that hyperplane under `f` is equivalent to membership of all carrier vertices. In particular,
  rectification creates no new boundary points under this stronger hypothesis.

So every point of `A` in the image of `g` lies in the image of a closed simplex on which `g` is
linear, the convex hull of the images of its vertices, while `g` equals `f ∘ π` wherever `f ∘ π`
lands outside `U`: this is pointwise agreement, and no closed-support condition is asserted.
This is the step of Munkres' construction of a smooth triangulation in which
an embedded complex is straightened in a coordinate chart, before it is fitted together there with
a rectilinear triangulation of another part of the manifold.

The map `g` is the interpolation `AffineMap.lineMap (f (π x)) (s x) (ψ (f (π x)))` between `f` and
its secant map `s` on the subdivision, read through `π`, by a smooth cut-off `ψ` on `E` which is
one on a neighbourhood of `A` and whose support, the set where it is nonzero, is `U`. For fine
subdivisions it is an injective star immersion
(`TauCeti.IsStarImmersion.eventually_isStarImmersion_and_injective_lineMap_secantMap`). The closed
simplices of fine subdivisions are small, so `f ∘ π` varies little on each of them
(`Continuous.eventually_norm_sub_lt_edgewiseSubdivision`). A closed simplex whose image under `g`
meets `A` is therefore sent by `f ∘ π` into the neighbourhood of `A` where `ψ = 1`, and there `g`
is the secant map (`AbstractSimplicialComplex.lineMap_secantMap_faceInclusion_eq_sum`).

The convex-set property is what makes the perturbation usable in a chart at a boundary point of a
manifold, where the model is a closed half-space `{y | c ≤ ℓ y}`. Taking for `S` the half-space,
the perturbation stays in the range of the model. Taking for `S` the hyperplane `ℓ = c`, it keeps
the boundary, provided `f` meets the boundary in whole closed simplices. Without that, secant maps
leave the boundary: the edge `t ↦ (t, t ^ 2)`, `-1 ≤ t ≤ 1`, meets the boundary of the upper
half-plane only at its midpoint, and its secant map is the segment at height `1`. The value of
`g` at `x` lies on the segment from `f (π x)` to the secant map at `x`, a convex combination of
the values of `f ∘ π` at the vertices of the carrier of `x`, and these are mapped by `π` into the
closed carrier simplex of `π x`
(`AbstractSimplicialComplex.support_edgewiseSubdivisionRealizationMap_vertex_subset`).

The hyperplane property is the exact, two-sided boundary invariant: `g` sends a point to the
hyperplane `ℓ = c` exactly when `f ∘ π` does. It needs the stronger hypothesis that `f` sends a
point to the hyperplane exactly when it sends every vertex of its carrier there, with the image
of `f` in the half-space `c ≤ ℓ`. Meeting the boundary in whole closed simplices is not enough:
the arch `t ↦ (t, t * (1 - t))`, `0 ≤ t ≤ 1`, meets the boundary of the upper half-plane only at
its two vertices, but its secant map is the segment between them, which lies in the boundary.

## Main results

* `TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_injective_and_eq_sum`: an
  injective star immersion can be made rectilinear near a compact set, on all fine edgewise
  subdivisions, by a small perturbation which equals `f ∘ π` wherever `f ∘ π` lands outside a
  prescribed neighbourhood of that set, which keeps the convex sets that `f` meets in whole
  closed simplices, and which preserves exactly the preimage of a supporting hyperplane whose
  preimage under `f` is determined by carrier vertices.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together embedded complexes in coordinate charts).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function Filter Metric Topology AbstractSimplicialComplex TauCeti.SetLike
open scoped ContDiff

namespace TauCeti

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : AbstractSimplicialComplex ι} {n : WithTop ℕ∞} {f : Realization K → E}

namespace IsStarImmersion

private theorem exists_cutoff_and_source_extensions (h : IsStarImmersion n f) (hn : 1 ≤ n)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (σ : Face K) :
    (∃ Φ : (σ.val → ℝ) → ℝ,
      (∀ x : StandardSimplex σ.val, Φ (fun a => x.val a) = ψ (f (faceInclusion K σ x))) ∧
        ContDiffOn ℝ (min n ∞) Φ (range fun t : Convexity.StdSimplex ℝ σ.val => ⇑t.weights)) ∧
    (∃ F : (σ.val → ℝ) → E,
      (∀ x : StandardSimplex σ.val, F (fun a => x.val a) = f (faceInclusion K σ x)) ∧
        ContDiffOn ℝ 1 F (range fun t : Convexity.StdSimplex ℝ σ.val => ⇑t.weights)) := by
  obtain ⟨F, hFf, hF, -⟩ := isSimplexImmersion_iff.mp (h.isSimplexImmersion σ)
  have hF' := contMDiffOn_iff_contDiffOn.mp hF
  exact ⟨⟨ψ ∘ F, fun x => congrArg ψ (hFf x),
    (hψ.of_le (min_le_right _ _)).comp_contDiffOn (hF'.of_le (min_le_left _ _))⟩,
    ⟨F, hFf, hF'.of_le hn⟩⟩

omit [NormedSpace ℝ E] in
private theorem mem_cthickening_of_two_norm_sub_lt {A : Set E} {a b c : E} {δ r : ℝ}
    (ha : a ∈ A) (hcb : ‖c - b‖ < δ) (hab : ‖a - b‖ < δ) (hδ : δ ≤ r / 2) :
    c ∈ cthickening r A := by
  refine mem_cthickening_of_dist_le _ _ _ _ ha ?_
  calc
    dist c a ≤ dist c b + dist b a := dist_triangle _ _ _
    _ ≤ r := by
      rw [dist_eq_norm c b, dist_eq_norm b a, norm_sub_rev b a]
      linarith

/-- A prescribed cutoff gives the rectilinear perturbation by an explicit formula. One may use
the same cutoff for two embeddings and make each change arbitrarily small in the original
coordinate Lipschitz norm by taking sufficiently fine subdivisions. -/
theorem eventually_exists_rectification_of_cutoff
    [Fintype ι] [LinearOrder ι] [FiniteDimensional ℝ E] (h : IsStarImmersion n f) (hn : 1 ≤ n)
    (hf : Injective f) {A U : Set E} {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ01 : MapsTo ψ univ (Icc 0 1)) (hψU : Function.support ψ ⊆ U)
    (hψ1 : EqOn ψ (fun _ => 1) (cthickening r A)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ g : Realization (K.edgewiseSubdivision k) → E,
      IsStarImmersion (min n ∞) g ∧ Injective g ∧
      (∀ x, ‖g x - f (edgewiseSubdivisionRealizationMap K k x)‖ < ε) ∧
      (∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∉ U →
        g x = f (edgewiseSubdivisionRealizationMap K k x)) ∧
      (∀ ρ : Face (K.edgewiseSubdivision k),
        (∃ x : StandardSimplex ρ.val, g (faceInclusion _ ρ x) ∈ A) →
        ∀ x : StandardSimplex ρ.val,
          g (faceInclusion _ ρ x) = ∑ a : ρ.val, x.val a • g (vertex _ a)) ∧
      (∀ S : Set E, Convex ℝ S →
        (∀ x x' : Realization K, f x ∈ U → f x ∈ S → x'.val.support ⊆ x.val.support →
          f x' ∈ S) →
        ∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∈ S → g x ∈ S) ∧
      (∀ x, g x = AffineMap.lineMap (f (edgewiseSubdivisionRealizationMap K k x))
        ((K.edgewiseSubdivision k).secantMap (f ∘ edgewiseSubdivisionRealizationMap K k) x)
        (ψ (f (edgewiseSubdivisionRealizationMap K k x)))) ∧
      (∀ x y,
        ‖(g x - f (edgewiseSubdivisionRealizationMap K k x)) -
          (g y - f (edgewiseSubdivisionRealizationMap K k y))‖ ≤
          ε * ‖((edgewiseSubdivisionRealizationMap K k x).val : ι → ℝ) -
            (edgewiseSubdivisionRealizationMap K k y).val‖) ∧
      ∀ (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ x, c ≤ ℓ (f x)) →
        (∀ x, ℓ (f x) = c ↔ ∀ v ∈ x.val.support, ℓ (f (vertex K v)) = c) →
        ∀ x, ℓ (g x) = c ↔ ℓ (f (edgewiseSubdivisionRealizationMap K k x)) = c := by
  set δ := min (r / 2) ε
  have hδ : 0 < δ := lt_min (half_pos hr) hε
  have hext := exists_cutoff_and_source_extensions h hn hψ
  have hφ (σ : Face K) := (hext σ).1
  have hf1 (σ : Face K) := (hext σ).2
  have hn' : (1 : WithTop ℕ∞) ≤ min n ∞ := le_min hn (by exact_mod_cast le_top)
  have hφ1 (σ : Face K) : ∃ Φ : (σ.val → ℝ) → ℝ,
      (∀ x : StandardSimplex σ.val, Φ (fun a => x.val a) = ψ (f (faceInclusion K σ x))) ∧
        ContDiffOn ℝ 1 Φ (range fun t : Convexity.StdSimplex ℝ σ.val => ⇑t.weights) :=
    (hφ σ).imp fun _ hΦ => ⟨hΦ.1, hΦ.2.of_le hn'⟩
  filter_upwards [h.eventually_isStarImmersion_and_injective_lineMap_secantMap hn hf
      hn' (φ := fun y => ψ (f y)) hφ,
    h.continuous.eventually_norm_secantMap_sub_lt_edgewiseSubdivision (toFinite K.faces) hδ,
    h.continuous.eventually_norm_sub_lt_edgewiseSubdivision (toFinite K.faces) hδ,
    eventually_norm_lineMap_secantMap_sub_sub_le_edgewiseSubdivision
      (φ := fun y => ψ (f y)) hf1 hφ1 hε]
    with k ⟨hsi, hinj⟩ happrox hsmall hlip
  set π := edgewiseSubdivisionRealizationMap K k
  set g := fun x => AffineMap.lineMap (f (π x)) ((K.edgewiseSubdivision k).secantMap (f ∘ π) x)
    (ψ (f (π x))) with hg
  -- The interpolation moves `f ∘ π` by at most the secant error, less than `δ`.
  have hclose (x : Realization (K.edgewiseSubdivision k)) : ‖g x - f (π x)‖ < δ := by
    have h01 := hψ01 (mem_univ (f (π x)))
    rw [hg, ← vsub_eq_sub, AffineMap.lineMap_vsub_left, vsub_eq_sub, norm_smul,
      Real.norm_of_nonneg h01.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h01.2).trans_lt (happrox x)
  -- Outside `U` the cut-off vanishes, so `g` is `f ∘ π`.
  have hout (x) (hx : f (π x) ∉ U) : g x = f (π x) := by
    have h0 : ψ (f (π x)) = 0 := notMem_support.mp (fun hmem => hx (hψU hmem))
    simp [hg, h0]
  refine ⟨g, by rwa [← min_assoc, min_self] at hsi, hinj,
    fun x => (hclose x).trans_le (min_le_right _ _), hout,
    fun ρ ⟨x₀, hx₀⟩ => lineMap_secantMap_faceInclusion_eq_sum (f := f ∘ π)
      (φ := fun y => ψ (f (π y))) ρ ?_, (fun S hS hfS x hx => ?_), fun _ => rfl, hlip, ?_⟩
  · -- On a closed simplex whose image under `g` meets `A`, `f ∘ π` stays within `2 * δ ≤ r`
    -- of `A`, where `ψ = 1`.
    rintro _ ⟨y, rfl⟩
    exact hψ1 (mem_cthickening_of_two_norm_sub_lt hx₀ (hsmall ρ y x₀)
      (hclose (faceInclusion _ ρ x₀)) (min_le_left _ _))
  · -- In `U`, the secant map at `x` is a convex combination of points of the closed carrier
    -- simplex of `π x`, which `f` maps into `S`; so is the point `g x` of the segment from
    -- `f (π x)` to it.
    by_cases hxU : f (π x) ∈ U
    · refine hS.lineMap_mem hx (hS.secantMap_mem fun u hu => ?_)
        (hψ01 (mem_univ _))
      exact hfS _ _ hxU hx (support_edgewiseSubdivisionRealizationMap_vertex_subset hu)
    · rw [hout x hxU]
      exact hx
  · intro ℓ c hfhalf hfface x
    exact ℓ.apply_lineMap_secantMap_comp_eq_iff_of_le f hfhalf hfface π
      val_edgewiseSubdivisionRealizationMap_eq_linearExtension x (hψ01 (mem_univ _))

/-- **Making an embedding rectilinear near a compact set.** Let `f` be an injective `Cⁿ` star
immersion, `1 ≤ n`, of a complex `K` on a finite vertex type into a finite-dimensional real normed
space, let `A` be compact and `U` an open neighbourhood of `A`, and let `ε > 0`. For all
sufficiently large `k`, the `k`-th edgewise subdivision of `K` has an injective star immersion `g`
of class `min n ∞` with the following properties, where `π` is the canonical map onto `|K|`:

* `g` is within `ε` of `f ∘ π`;
* `g` agrees with `f ∘ π` at every point that `f ∘ π` sends outside `U`;
* on every closed simplex of the subdivision whose image under `g` meets `A`, `g` is linear in
  barycentric coordinates: it is the combination of the values of `g` at the vertices of the
  simplex, with the barycentric coordinates as weights;
* for every convex set `S` such that `f` sends the closed carrier simplex of each point that it
  maps into `S ∩ U` into `S` (every point whose barycentric support lies in the support of that
  point), `g` sends every point that `f ∘ π` maps into `S` into `S`;
* for every half-space containing the image of `f`, if `f` meets its supporting hyperplane
  exactly when all carrier vertices do, then `g` meets the hyperplane exactly where `f ∘ π`
  does. -/
theorem eventually_exists_isStarImmersion_and_injective_and_eq_sum
    [Finite ι] [LinearOrder ι] [FiniteDimensional ℝ E] (h : IsStarImmersion n f) (hn : 1 ≤ n)
    (hf : Injective f) {A U : Set E} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ g : Realization (K.edgewiseSubdivision k) → E,
      IsStarImmersion (min n ∞) g ∧ Injective g ∧
      (∀ x, ‖g x - f (edgewiseSubdivisionRealizationMap K k x)‖ < ε) ∧
      (∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∉ U →
        g x = f (edgewiseSubdivisionRealizationMap K k x)) ∧
      (∀ ρ : Face (K.edgewiseSubdivision k),
        (∃ x : StandardSimplex ρ.val, g (faceInclusion _ ρ x) ∈ A) →
        ∀ x : StandardSimplex ρ.val,
          g (faceInclusion _ ρ x) = ∑ a : ρ.val, x.val a • g (vertex _ a)) ∧
      (∀ S : Set E, Convex ℝ S →
        (∀ x x' : Realization K, f x ∈ U → f x ∈ S → x'.val.support ⊆ x.val.support →
          f x' ∈ S) →
        ∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∈ S → g x ∈ S) ∧
      ∀ (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ x, c ≤ ℓ (f x)) →
        (∀ x, ℓ (f x) = c ↔ ∀ v ∈ x.val.support, ℓ (f (vertex K v)) = c) →
        ∀ x, ℓ (g x) = c ↔ ℓ (f (edgewiseSubdivisionRealizationMap K k x)) = c := by
  let := Fintype.ofFinite ι
  obtain ⟨r, hr, hrU⟩ := hA.exists_cthickening_subset_open hU hAU
  obtain ⟨ψ, hψ, hψ01, hψU, hψ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU isClosed_cthickening hrU
  filter_upwards [h.eventually_exists_rectification_of_cutoff hn hf hr hψ
    (fun _ _ => hψ01 (mem_range_self _)) hψU.le
    (fun w hw => (hψ1 w).mp hw) hε]
    with k ⟨g, hstar, hi, hclose, hout, hlin, hconv, _, _, hhyp⟩
  exact ⟨g, hstar, hi, hclose, hout, hlin, hconv, hhyp⟩

end IsStarImmersion

end TauCeti
