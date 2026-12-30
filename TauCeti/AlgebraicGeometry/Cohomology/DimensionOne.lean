/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.KrullDimension
import TauCeti.AlgebraicGeometry.Modules.GenericRank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# Cohomology in dimension at most one

Let `X` be a quasi-compact quasi-separated scheme of dimension at most one, for instance a scheme
of finite type over a field of dimension at most one, reducible and nonreduced ones included. By
Grothendieck's vanishing theorem
(`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt`) every sheaf
of modules `M` on `X` has `Hⁿ(X, M) = 0` for all `n ≥ 2`. This makes Euler characteristics
`χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)` additive on every proper scheme of dimension at most one
over a field.

As a consequence `H¹` is right exact on sheaves of modules on `X`. If moreover `X` is integral and
its underlying space is Noetherian and Jacobson, for instance if `X` is an integral curve over a
field, coherent sheaves with zero generic stalk have no `H¹`, so a morphism from a quasi-coherent
sheaf to a coherent sheaf which is surjective at the generic point is already surjective on `H¹`.

## Main declarations

* `Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one`:
  `Hⁿ(X, M) = 0` for `n ≥ 2` on a quasi-compact quasi-separated scheme of dimension at most one.
* `Scheme.Modules.cohomologyMap_one_surjective_of_epi_of_topologicalKrullDim_le_one`: epimorphisms
  of sheaves of modules are surjective on `H¹`.
* `Scheme.Modules.cohomologyMap_one_surjective_of_surjective_stalkₗ_genericPoint`: on an integral
  Jacobson scheme, surjectivity at the generic point suffices.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Theorem 2.7 (Grothendieck vanishing).
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Vanishing of cohomology above dimension one.** On a quasi-compact quasi-separated scheme of
dimension at most one, a sheaf of modules has no cohomology in degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) (hX : topologicalKrullDim X ≤ 1) (n : ℕ)
    (hn : 2 ≤ n) : Subsingleton (Cohomology M n) :=
  subsingleton_cohomology_of_topologicalKrullDim_lt M (hX.trans_lt (by exact_mod_cast hn))

section RightExact

variable {M N : X.Modules} (hX : topologicalKrullDim X ≤ 1) (f : M ⟶ N)

include hX

/-- **`H¹` is right exact in dimension at most one**: on a quasi-compact quasi-separated scheme of
dimension at most one, an epimorphism of sheaves of modules is surjective on `H¹`. -/
theorem cohomologyMap_one_surjective_of_epi_of_topologicalKrullDim_le_one [CompactSpace X]
    [QuasiSeparatedSpace X] [Epi f] : Function.Surjective (cohomologyMap f 1) :=
  cohomologyMap_surjective (TauCeti.kernelSequence_shortExact f) 1 2 rfl
    (subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one (kernel f) hX 2 le_rfl)

/-- **Generically surjective morphisms are surjective on `H¹`.** On an integral scheme whose
underlying space is Noetherian, Jacobson and of dimension at most one, let `f : M ⟶ N` be a
morphism of quasi-coherent sheaves, with `N` of finite type, that is surjective on the stalks at
the generic point. Then `H¹(X, M) ⟶ H¹(X, N)` is surjective: the cokernel of `f` has finite
support, hence no `H¹`. -/
theorem cohomologyMap_one_surjective_of_surjective_stalkₗ_genericPoint [NoetherianSpace X]
    [IsIntegral X] [JacobsonSpace X] [M.IsQuasicoherent] [N.IsQuasicoherent] [N.IsFiniteType]
    (hf : Function.Surjective (f.stalkₗ (genericPoint X))) :
    Function.Surjective (cohomologyMap f 1) := by
  have : QuasiSeparatedSpace X := ⟨fun _ _ _ _ _ _ ↦ NoetherianSpace.isCompact _⟩
  -- The stalk of the cokernel at the generic point vanishes.
  have hπ : Subsingleton ((cokernel f).presheaf.stalk (genericPoint X)) := by
    have := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hf)
    exact (f.cokernelStalkLinearEquiv (genericPoint X)).symm.subsingleton
  have hfin := finite_setOf_nontrivial_stalk_of_genericRank_eq_zero (cokernel f) hX
    (genericRank_eq_zero_of_subsingleton _)
  exact cohomologyMap_surjective_of_kernel_of_cokernel f 1
    (subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one (kernel f) hX 2 le_rfl)
    (subsingleton_cohomology_succ_of_finite_support _ hfin 0)

end RightExact

end AlgebraicGeometry.Scheme.Modules
