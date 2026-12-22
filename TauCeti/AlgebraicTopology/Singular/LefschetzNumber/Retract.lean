/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.FixedPoint
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.EuclideanNeighborhoodRetract
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

/-!
# The Lefschetz fixed point theorem for compact Euclidean neighbourhood retracts

Let `k` be a field. The Lefschetz fixed point theorem for finite polyhedra
(`ContinuousMap.exists_apply_eq_of_lefschetzNumber_ne_zero`) extends to their retracts. Let `X` be
a retract of the realization `|K|` of a simplicial complex with finitely many faces, by maps
`i : X → |K|` and `r : |K| → X` with `r ∘ i = id`. A continuous map `φ : X → X` with nonzero
Lefschetz number `L(φ)` over `k` has a fixed point
(`ContinuousMap.exists_apply_eq_of_lefschetzNumber_ne_zero_of_comp_eq_id`).

The homology of `X` is a direct summand of that of `|K|`, since `r_* i_* = id`, so it is
finite-dimensional, and the trace identity `L(g ∘ f) = L(f ∘ g)` gives
`L(i ∘ φ ∘ r) = L(φ ∘ r ∘ i) = L(φ)` (`ContinuousMap.lefschetzNumber_comp_comp_of_comp_eq_id`).
So `i ∘ φ ∘ r` has a fixed point `y` in `|K|`. Then `y = i (φ (r y))`, and applying `r` gives
`r y = φ (r y)`.

Every compact Euclidean neighbourhood retract is such a retract
(`TauCeti.IsEuclideanNeighborhoodRetract.exists_realization_retract`), so the theorem holds for
compact Euclidean neighbourhood retracts
(`ContinuousMap.exists_apply_eq_of_lefschetzNumber_ne_zero_of_isEuclideanNeighborhoodRetract`):
a fixed-point-free self-map has Lefschetz number zero
(`ContinuousMap.lefschetzNumber_eq_zero_of_forall_apply_ne_of_isEuclideanNeighborhoodRetract`),
and if `X` also has finite CW type and nonzero Euler characteristic, every map homotopic to the
identity has a fixed point
(`ContinuousMap.exists_apply_eq_of_homotopic_id_of_isEuclideanNeighborhoodRetract`). In particular
these hold for every compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real vector space, which is a Euclidean neighbourhood retract
(`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`) and has finite CW type
(`TauCeti.FiniteCWType.of_isManifold`), without any triangulation of the manifold and without any
hypothesis on the fixed points.

## Main results

* `ContinuousMap.lefschetzNumber_comp_comp_of_comp_eq_id`: `L(i ∘ φ ∘ r) = L(φ)` for a retract of
  a finite polyhedron.
* `ContinuousMap.exists_apply_eq_of_lefschetzNumber_ne_zero_of_comp_eq_id`: the Lefschetz fixed
  point theorem for retracts of finite polyhedra.
* `ContinuousMap.exists_apply_eq_of_lefschetzNumber_ne_zero_of_isEuclideanNeighborhoodRetract`,
  `ContinuousMap.lefschetzNumber_eq_zero_of_forall_apply_ne_of_isEuclideanNeighborhoodRetract`:
  the Lefschetz fixed point theorem for compact Euclidean neighbourhood retracts.
* `ContinuousMap.exists_apply_eq_of_homotopic_id_of_isEuclideanNeighborhoodRetract`: on a compact
  Euclidean neighbourhood retract of finite CW type with nonzero Euler characteristic, every map
  homotopic to the identity has a fixed point.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 2.C, Theorem 2C.3
  (retracts of finite simplicial complexes), and Appendix, Corollary A.8 (compact Euclidean
  neighbourhood retracts are retracts of finite simplicial complexes).
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter IV, §8 (Euclidean
  neighbourhood retracts).
-/

public section

noncomputable section

open TauCeti AbstractSimplicialComplex

universe u

namespace ContinuousMap

variable (k : Type u) [Field k] {X : Type u} [TopologicalSpace X]

/-- **The Lefschetz number of a self-map of a retract of a finite polyhedron.** Let `X` be a retract
of the realization of a simplicial complex `K` with finitely many faces, by maps `i : X → |K|` and
`r : |K| → X` with `r ∘ i = id`. For every continuous map `φ : X → X`, the self-map `i ∘ φ ∘ r` of
`|K|` has the Lefschetz number of `φ` over every field `k`. The homology of `X` embeds in that of
`|K|` by `i_*`, since `r_* i_* = id`, so it is finite-dimensional, and the trace identity gives
`L(i ∘ φ ∘ r) = L(φ ∘ r ∘ i) = L(φ)`. -/
theorem lefschetzNumber_comp_comp_of_comp_eq_id {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (i : C(X, Realization K)) (r : C(Realization K, X))
    (hri : r.comp i = ContinuousMap.id X) (φ : C(X, X)) :
    (i.comp (φ.comp r)).lefschetzNumber k = φ.lefschetzNumber k := by
  have : Finite (TauCeti.SetLike.Face K) := hfin.to_subtype
  have (n : ℕ) : FiniteDimensional k (((singularChains k).obj (TopCat.of X)).homology n) := by
    have hid := congrArg (singularHomologyMap k n) hri
    rw [singularHomologyMap_comp', singularHomologyMap_id'] at hid
    exact Module.Finite.of_injective (singularHomologyMap k n i)
      (Function.LeftInverse.injective (g := singularHomologyMap k n r) (LinearMap.congr_fun hid))
  rw [lefschetzNumber_comp_comm (φ.comp r) i, comp_assoc, hri, comp_id]

/-- **The Lefschetz fixed point theorem for retracts of finite polyhedra.** Let `X` be a retract
of the realization of a simplicial complex `K` with finitely many faces, by maps `i : X → |K|` and
`r : |K| → X` with `r ∘ i = id`. A continuous map `φ : X → X` whose Lefschetz number over some
field `k` is nonzero has a fixed point. -/
theorem exists_apply_eq_of_lefschetzNumber_ne_zero_of_comp_eq_id {ι : Type u}
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (i : C(X, Realization K))
    (r : C(Realization K, X)) (hri : r.comp i = ContinuousMap.id X) {φ : C(X, X)}
    (h : φ.lefschetzNumber k ≠ 0) : ∃ x, φ x = x := by
  -- `i ∘ φ ∘ r` has the Lefschetz number of `φ`, and has a fixed point `y`.
  obtain ⟨y, hy⟩ := exists_apply_eq_of_lefschetzNumber_ne_zero k hfin (Homeomorph.refl _)
    (lefschetzNumber_comp_comp_of_comp_eq_id k hfin i r hri φ ▸ h)
  -- Then `r y` is a fixed point of `φ`.
  refine ⟨r y, ?_⟩
  have hy' : i (φ (r y)) = y := by
    simpa only [comp_apply, Homeomorph.refl_apply, id_eq] using hy
  have hr : r (i (φ (r y))) = φ (r y) := congrFun (congrArg DFunLike.coe hri) (φ (r y))
  rw [hy'] at hr
  exact hr.symm

variable [CompactSpace X] [IsEuclideanNeighborhoodRetract X]

/-- **The Lefschetz fixed point theorem for compact Euclidean neighbourhood retracts.** A
continuous self-map of a compact Euclidean neighbourhood retract, such as a compact boundaryless
smooth manifold, whose Lefschetz number over some field `k` is nonzero has a fixed point. -/
theorem exists_apply_eq_of_lefschetzNumber_ne_zero_of_isEuclideanNeighborhoodRetract
    {φ : C(X, X)} (h : φ.lefschetzNumber k ≠ 0) : ∃ x, φ x = x := by
  obtain ⟨_, _, hfin, i, r, hri⟩ := IsEuclideanNeighborhoodRetract.exists_realization_retract.{u} X
  exact exists_apply_eq_of_lefschetzNumber_ne_zero_of_comp_eq_id k hfin i r hri h

/-- **The Lefschetz fixed point theorem for compact Euclidean neighbourhood retracts**, in its
contrapositive form. A fixed-point-free continuous self-map of a compact Euclidean neighbourhood
retract has Lefschetz number zero over every field `k`. -/
theorem lefschetzNumber_eq_zero_of_forall_apply_ne_of_isEuclideanNeighborhoodRetract
    {φ : C(X, X)} (hφ : ∀ x, φ x ≠ x) : φ.lefschetzNumber k = 0 := by
  by_contra h
  obtain ⟨x, hx⟩ := exists_apply_eq_of_lefschetzNumber_ne_zero_of_isEuclideanNeighborhoodRetract k h
  exact hφ x hx

/-- Let `X` be a compact Euclidean neighbourhood retract of finite CW type with nonzero Euler
characteristic, such as a compact boundaryless smooth manifold with nonzero Euler characteristic.
Then every continuous self-map of `X` homotopic to the identity has a fixed point. -/
theorem exists_apply_eq_of_homotopic_id_of_isEuclideanNeighborhoodRetract [FiniteCWType X]
    {φ : C(X, X)} (hφ : φ.Homotopic (ContinuousMap.id X)) (hχ : eulerChar X ≠ 0) :
    ∃ x, φ x = x := by
  -- Over `ℚ`, the Lefschetz number of `φ` is that of the identity, the Euler characteristic.
  refine exists_apply_eq_of_lefschetzNumber_ne_zero_of_isEuclideanNeighborhoodRetract
    (ULift.{u} ℚ) fun h ↦ hχ ?_
  rw [lefschetzNumber_eq_of_homotopic hφ, lefschetzNumber_id] at h
  exact_mod_cast congrArg ULift.down h

end ContinuousMap
