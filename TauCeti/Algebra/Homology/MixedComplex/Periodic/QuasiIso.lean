/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.QuasiIso
public import TauCeti.Algebra.Homology.MixedComplex.Periodic.Basic
public import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Quasi-isomorphism invariance of periodic cyclic homology

A morphism `f : M ⟶ N` of mixed complexes of modules whose underlying `b`-chain map is a
quasi-isomorphism induces a quasi-isomorphism `CP(f) : CP(M) ⟶ CP(N)` of periodic cyclic
complexes (`TauCeti.MixedComplex.quasiIso_periodicCyclicMap`), hence isomorphisms
`HP_n(M) ≅ HP_n(N)` in every degree `n ∈ ℤ`.

The periodic cyclic complex `CP(M)` is the colimit of the stages `u ^ (-r) CC⁻(M)`, each of which
is the negative cyclic complex reindexed by `n ↦ n - 2 r`. The map induced by `f` on each stage is
therefore a quasi-isomorphism by the quasi-isomorphism invariance of `CC⁻`
(`TauCeti.MixedComplex.quasiIso_negativeCyclicMap`), and homology of complexes of modules
commutes with colimits indexed by `ℕ`, which are exact.

## Main results

* `TauCeti.MixedComplex.quasiIso_periodicCyclicStageMap`: a quasi-isomorphism of mixed complexes
  of modules induces a quasi-isomorphism on each stage `u ^ (-r) CC⁻`.
* `TauCeti.MixedComplex.quasiIso_periodicCyclicMap`: a quasi-isomorphism of mixed complexes of
  modules induces a quasi-isomorphism of periodic cyclic complexes.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Definition, p. 568.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 4.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable {R : Type u} [Ring R] {M N : MixedComplex (ModuleCat.{v} R)}

/-- A quasi-isomorphism of mixed complexes of modules induces a quasi-isomorphism on each stage
`u ^ (-r) CC⁻` of the periodic cyclic complex. -/
theorem quasiIso_periodicCyclicStageMap {f : M ⟶ N} (hf : quasiIso _ f) (r : ℕ) :
    QuasiIso (periodicCyclicStageMap f r) := by
  have H := (ChainComplex.moduleCat_quasiIso_iff _).1 (quasiIso_negativeCyclicMap hf)
  refine (ChainComplex.moduleCat_quasiIso_iff _).2 fun h i j k hh hi hj x hx y hy ↦ ?_
  -- The stage `r` is `CC⁻` reindexed by `n ↦ n - 2 r`: its terms are those of `CC⁻` by
  -- definition, and its differentials and maps are rewritten into those of `CC⁻`.
  simp only [periodicCyclicStage_d, periodicCyclicStageMap_f] at hx hy ⊢
  exact H (h - 2 * r) (i - 2 * r) (j - 2 * r) (k - 2 * r) (by omega) (by omega) (by omega) x hx y hy

/-- **Quasi-isomorphism invariance of periodic cyclic homology.** A morphism of mixed complexes of
modules whose underlying `b`-chain map is a quasi-isomorphism induces a quasi-isomorphism
`CP(M) ⟶ CP(N)` of periodic cyclic complexes, hence isomorphisms `HP_n(M) ≅ HP_n(N)` for every
`n ∈ ℤ`. -/
theorem quasiIso_periodicCyclicMap {f : M ⟶ N} (hf : quasiIso _ f) :
    QuasiIso (periodicCyclicMap f) := by
  have (r : ℕ) : QuasiIso ((periodicCyclicDiagramMap f).app r) := by
    rw [periodicCyclicDiagramMap_app]
    exact quasiIso_periodicCyclicStageMap hf r
  exact quasiIso_of_isColimit (colimit.isColimit _) (colimit.isColimit _)
    (periodicCyclicDiagramMap f) (periodicCyclicMap f) (toPeriodicCyclic_comp_periodicCyclicMap f)

end MixedComplex

end TauCeti
