/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Topology.Homotopy.HSpace
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Primitive cohomology classes of an H-space

Let `X` be an H-space with multiplication `μ`, and let `pr₁` and `pr₂` be the projections of
`X × X`. A singular cohomology class `c` of `X` is **primitive** if `μ^* c = pr₁^* c + pr₂^* c`. The
primitive classes form a submodule `TauCeti.HSpace.primitiveCohomology` of `Hⁿ(X; M)`, and H-maps
pull primitive classes back to primitive classes
(`TauCeti.HSpace.singularCohomologyMap_mem_primitiveCohomology`).

Primitive classes vanish on products of two homology classes of positive degree
(`TauCeti.HSpace.singularKronecker_pontryaginMul_eq_zero`, in
`TauCeti.AlgebraicTopology.Singular.Pontryagin.Indecomposables.Basic`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open CartesianMonoidalCategory (fst snd)

universe w

namespace TauCeti.HSpace

variable {k : Type w} [CommRing k] {X : Type w} [TopologicalSpace X] [HSpace X]

variable (X) in
/-- **The primitive cohomology classes** of an H-space `X` in degree `n`, with values in a module
`M`: the classes `c ∈ Hⁿ(X; M)` with `μ^* c = pr₁^* c + pr₂^* c` in `Hⁿ(X × X; M)`, where `μ` is the
multiplication of `X` and `pr₁`, `pr₂` are the projections of `X × X`. -/
def primitiveCohomology (M : ModuleCat.{w} k) (n : ℕ) :
    Submodule k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k M n) :=
  LinearMap.ker ((TopCat.singularCohomologyMap (hmulHom X) n).hom -
    ((TopCat.singularCohomologyMap (fst (TopCat.of X) (TopCat.of X)) n).hom +
      (TopCat.singularCohomologyMap (snd (TopCat.of X) (TopCat.of X)) n).hom))

variable {M : ModuleCat.{w} k} {n : ℕ}

/-- A class `c` is primitive exactly when `μ^* c = pr₁^* c + pr₂^* c`. -/
@[simp]
theorem mem_primitiveCohomology_iff
    {c : (TopCat.of X).singularCohomology (ModuleCat.of k k) k M n} :
    c ∈ primitiveCohomology X M n ↔ TopCat.singularCohomologyMap (hmulHom X) n c =
      TopCat.singularCohomologyMap (fst (TopCat.of X) (TopCat.of X)) n c +
        TopCat.singularCohomologyMap (snd (TopCat.of X) (TopCat.of X)) n c := by
  rw [primitiveCohomology, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.add_apply]

/-- An H-map pulls primitive cohomology classes back to primitive cohomology classes. -/
theorem singularCohomologyMap_mem_primitiveCohomology {Y : Type w} [TopologicalSpace Y] [HSpace Y]
    {f : C(X, Y)} (hf : f.IsHMap)
    {c : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k M n}
    (hc : c ∈ primitiveCohomology Y M n) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) n c ∈ primitiveCohomology X M n := by
  have hμ := TopCat.Homotopy.congr_singularCohomologyMap (homotopic_hmulHom hf).some
    (ModuleCat.of k k) k M n
  rw [mem_primitiveCohomology_iff] at hc ⊢
  simp only [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp] at hc ⊢
  rw [hμ, TopCat.singularCohomologyMap_comp, CategoryTheory.comp_apply, hc, map_add]
  simp only [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_snd]

end TauCeti.HSpace
