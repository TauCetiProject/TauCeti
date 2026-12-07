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
homotopy invariant (`ContinuousMap.globalFixedPointIndex_eq_of_homotopic`).

When the fixed points of every iterate of a self-map of a compact boundaryless manifold are
nondegenerate, `i(fⁿ)` is the count of the fixed points of `fⁿ` with their signs
`sgn det (1 - d(fⁿ)_x)` (`TauCeti.globalFixedPointIndex_eq_finsum_sign_det`), so `ζ^ind_f` is the
dynamical zeta function of `f`. This is how a degenerate map is given a zeta function without a
product over its primitive periodic orbits: through any perturbation homotopic to it whose
iterates have nondegenerate fixed points, all of which have the same dynamical zeta function. For a
compact Euclidean neighbourhood retract the Lefschetz–Hopf theorem identifies `i(fⁿ)` with the
Lefschetz number `L(fⁿ)`, and so `ζ^ind_f` with the Lefschetz zeta function
`ContinuousMap.lefschetzZeta`; that theorem is not proved here.

## Main definitions

* `ContinuousMap.fixedPointIndexZeta k f`: the fixed-point index zeta function
  `exp (∑ₙ i(fⁿ) tⁿ / n)`.

## Main results

* `ContinuousMap.fixedPointIndexZeta_eq_of_homotopic`: on a compact Hausdorff space, homotopic
  maps have the same fixed-point index zeta function.

## References

* A. Dold, *Fixed point indices of iterated maps*, Invent. Math. 74 (1983), 419–435.
* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), 747–817 (the
  zeta function of a diffeomorphism).
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, §3.
-/

public section

noncomputable section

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

end ContinuousMap
