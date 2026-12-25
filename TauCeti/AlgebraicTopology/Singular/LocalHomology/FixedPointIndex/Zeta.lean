/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract

/-!
# The fixed-point index zeta function

For a continuous self-map `f` of a space `X` and a `ℚ`-algebra `k`, the **fixed-point index zeta
function** of `f` is the formal power series

`ζ^ind_f = exp (∑_{n ≥ 1} i(fⁿ) tⁿ / n)`

(`ContinuousMap.fixedPointIndexZeta`), where `i(fⁿ)` is Dold's fixed-point index of the iterate
`fⁿ` on all of `X` (`ContinuousMap.globalFixedPointIndex`) when `X` is a Euclidean neighbourhood
retract and the fixed set of `fⁿ` is compact, for example when `X` is a compact manifold, and is
`0` otherwise. On a compact Euclidean neighbourhood retract it is therefore built from indices for
every continuous map, whether or not its periodic points are isolated, and on a compact Hausdorff
space it depends only
on the homotopy class of `f` (`ContinuousMap.fixedPointIndexZeta_eq_of_homotopic`), since the
iterates of homotopic maps are homotopic and the index of a self-map of a compact space is a
homotopy invariant (`ContinuousMap.globalFixedPointIndex_eq_of_homotopic`). For maps
`f : X → Y` and `g : Y → X` between Euclidean neighbourhood retracts, the self-maps `g ∘ f` and
`f ∘ g` have the same zeta function (`ContinuousMap.fixedPointIndexZeta_comp_comm`), since
`(g ∘ f)ⁿ⁺¹ = g ∘ ((f ∘ g)ⁿ ∘ f)` and `(f ∘ g)ⁿ⁺¹ = ((f ∘ g)ⁿ ∘ f) ∘ g` have the same index.
Conjugating `f` by a homeomorphism onto any space does not change its zeta function
(`ContinuousMap.fixedPointIndexZeta_homeomorph_conj`).

When the fixed points of every iterate of a self-map of a compact boundaryless manifold are
nondegenerate, `i(fⁿ)` is the count of the fixed points of `fⁿ` with their signs
`sgn det (1 - d(fⁿ)_x)` (`TauCeti.globalFixedPointIndex_eq_finsum_sign_det`), so `ζ^ind_f` is the
dynamical zeta function of `f`. This is how a degenerate map is given a zeta function without a
product over its primitive periodic orbits: through any perturbation homotopic to it whose
iterates have nondegenerate fixed points, all of which have the same dynamical zeta function. For a
compact Euclidean neighbourhood retract the Lefschetz–Hopf theorem identifies `i(fⁿ)` with the
Lefschetz number `L(fⁿ)`, and so `ζ^ind_f` with the Lefschetz zeta function
`ContinuousMap.lefschetzZeta` (`ContinuousMap.fixedPointIndexZeta_eq_lefschetzZeta`).

## Main definitions

* `ContinuousMap.fixedPointIndexZeta k f`: the fixed-point index zeta function
  `exp (∑ₙ i(fⁿ) tⁿ / n)`.

## Main results

* `ContinuousMap.fixedPointIndexZeta_eq_of_homotopic`: on a compact Hausdorff space, homotopic
  maps have the same fixed-point index zeta function.
* `ContinuousMap.fixedPointIndexZeta_comp_comm`: `ζ^ind_(g ∘ f) = ζ^ind_(f ∘ g)` for maps
  `f : X → Y` and `g : Y → X` between Euclidean neighbourhood retracts.
* `ContinuousMap.fixedPointIndexZeta_homeomorph_conj`: invariance under conjugation by a
  homeomorphism.

## References

* A. Dold, *Fixed point indices of iterated maps*, Invent. Math. 74 (1983), 419–435.
* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), 747–817 (the
  zeta function of a diffeomorphism).
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, §3.
-/

public section

noncomputable section

open Function TauCeti

open scoped PowerSeries

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The **fixed-point index zeta function** `exp (∑_{n ≥ 1} i(fⁿ) tⁿ / n)` of a continuous
self-map `f`, with `i(fⁿ)` the fixed-point index of the iterate `fⁿ` on the whole space
(`ContinuousMap.globalFixedPointIndex`). The coefficient `i(fⁿ)` is Dold's index only when `X` is a
Euclidean neighbourhood retract and the fixed set of `fⁿ` is compact, for example when `X` is a
compact manifold; otherwise it is the convention `0`. -/
def fixedPointIndexZeta (f : C(X, X)) : k⟦X⟧ :=
  (PowerSeries.exp k).subst (PowerSeries.mk fun n ↦
    (n : ℚ)⁻¹ • ((⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).globalFixedPointIndex : k))

/-- The fixed-point index zeta function is the exponential of the series
`∑ₙ i(fⁿ) tⁿ / n`. -/
theorem fixedPointIndexZeta_def (f : C(X, X)) :
    f.fixedPointIndexZeta k = (PowerSeries.exp k).subst (PowerSeries.mk fun n ↦
      (n : ℚ)⁻¹ • ((⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).globalFixedPointIndex : k)) :=
  (rfl)

variable {k}

/-- **Homotopy invariance of the fixed-point index zeta function.** On a compact Hausdorff space,
homotopic maps have the same fixed-point index zeta function: the iterates of homotopic maps are
homotopic, and homotopic maps have the same fixed-point index. -/
theorem fixedPointIndexZeta_eq_of_homotopic [CompactSpace X] [T2Space X] {f g : C(X, X)}
    (h : f.Homotopic g) : f.fixedPointIndexZeta k = g.fixedPointIndexZeta k := by
  have hn (n : ℕ) : (⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).Homotopic
      ⟨g^[n], g.continuous.iterate n⟩ := by
    induction n with
    | zero => exact Homotopic.refl _
    | succ n ih =>
      -- The iterate `f^[n + 1]` is the composite `f ∘ f^[n]`.
      convert h.comp ih using 1 <;> ext x <;> exact Function.iterate_succ_apply' _ n x
  simp only [fixedPointIndexZeta_def, globalFixedPointIndex_eq_of_homotopic (hn _)]

/-- Two self-maps whose positive iterates have the same fixed-point indices have the same
fixed-point index zeta function: the zeta function does not see the index of the identity
`f⁰`. -/
private theorem fixedPointIndexZeta_eq_of_forall_globalFixedPointIndex_iterate_succ
    {Y : Type*} [TopologicalSpace Y] {f : C(X, X)} {g : C(Y, Y)}
    (h : ∀ n, (⟨f^[n + 1], f.continuous.iterate _⟩ : C(X, X)).globalFixedPointIndex =
      (⟨g^[n + 1], g.continuous.iterate _⟩ : C(Y, Y)).globalFixedPointIndex) :
    f.fixedPointIndexZeta k = g.fixedPointIndexZeta k := by
  simp only [fixedPointIndexZeta_def]
  congr 1
  ext n
  rcases n with _ | n
  · simp
  · simp only [PowerSeries.coeff_mk, h]

/-- **Commutativity of the fixed-point index zeta function.** For maps `f : X → Y` and
`g : Y → X` between Euclidean neighbourhood retracts, the self-maps `g ∘ f` of `X` and `f ∘ g` of
`Y` have the same fixed-point index zeta function: `(g ∘ f)ⁿ⁺¹ = g ∘ ((f ∘ g)ⁿ ∘ f)` and
`(f ∘ g)ⁿ⁺¹ = ((f ∘ g)ⁿ ∘ f) ∘ g` have the same index
(`ContinuousMap.globalFixedPointIndex_comp_comm`), and the zeta function only involves the
positive iterates. -/
theorem fixedPointIndexZeta_comp_comm {Y : Type*} [TopologicalSpace Y]
    [IsEuclideanNeighborhoodRetract X] [IsEuclideanNeighborhoodRetract Y] (f : C(X, Y))
    (g : C(Y, X)) : (g.comp f).fixedPointIndexZeta k = (f.comp g).fixedPointIndexZeta k := by
  refine fixedPointIndexZeta_eq_of_forall_globalFixedPointIndex_iterate_succ fun n ↦ ?_
  -- Both iterates factor through `h = (f ∘ g)ⁿ ∘ f : X → Y`.
  let h : C(X, Y) := ⟨(f.comp g)^[n] ∘ f, ((f.comp g).continuous.iterate n).comp f.continuous⟩
  have hg : Semiconj g (f.comp g) (g.comp f) := fun _ ↦ rfl
  convert globalFixedPointIndex_comp_comm h g using 2 <;> ext x
  · exact (iterate_succ_apply _ n x).trans (hg.iterate_right n (f x)).symm
  · exact iterate_succ_apply (f.comp g) n x

/-- **Invariance of the fixed-point index zeta function under conjugation.** For a homeomorphism
`e : X ≃ₜ Y` and a self-map `f` of `X`, the self-map `e ∘ f ∘ e⁻¹` of `Y` has the fixed-point
index zeta function of `f`, since its iterates are the conjugates `e ∘ fⁿ ∘ e⁻¹`
(`ContinuousMap.globalFixedPointIndex_homeomorph_conj`). Unlike
`ContinuousMap.fixedPointIndexZeta_comp_comm`, this needs neither space to be a Euclidean
neighbourhood retract. -/
theorem fixedPointIndexZeta_homeomorph_conj {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (f : C(X, X)) :
    (e.toContinuousMap.comp (f.comp e.symm.toContinuousMap)).fixedPointIndexZeta k =
      f.fixedPointIndexZeta k := by
  refine fixedPointIndexZeta_eq_of_forall_globalFixedPointIndex_iterate_succ fun n ↦ ?_
  have he : Semiconj e f (e.toContinuousMap.comp (f.comp e.symm.toContinuousMap)) := fun x ↦ by
    simp
  rw [← globalFixedPointIndex_homeomorph_conj e]
  congr 1
  ext y
  simpa using (he.iterate_right (n + 1) (e.symm y)).symm

end ContinuousMap
