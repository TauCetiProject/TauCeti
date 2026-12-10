/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra

/-!
# Base change of cluster algebras

Maps out of a base-changed cluster algebra are determined by the images of its generators.
-/

public section

namespace TauCeti.Seed

open scoped TensorProduct

variable {𝕂 R I K B C D : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
  [Fintype I] [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  [CommSemiring C] [Algebra R C] [Semiring D] [Algebra C D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Two algebra maps from a base-changed cluster algebra agree if they agree on pure tensors
with left factor one and right factor a reached mutable coordinate, an initial frozen coordinate,
or a selected frozen inverse. -/
theorem clusterAlgebra_baseChange_ext (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) ⦃f g : C ⊗[R] s.clusterAlgebra S →ₐ[C] D⦄
    (hm : ∀ t (ht : s.Reachable t) k,
      f (1 ⊗ₜ ⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
        coordinate_mem_clusterAlgebra ht S (row k)⟩) =
      g (1 ⊗ₜ ⟨_, coordinate_mem_clusterAlgebra ht S (row k)⟩))
    (hf : ∀ j,
      f (1 ⊗ₜ ⟨(s.chart.monomial (Finsupp.single j.val 1) : B),
        s.frozen_coordinate_mem_clusterAlgebra S j⟩) =
      g (1 ⊗ₜ ⟨_, s.frozen_coordinate_mem_clusterAlgebra S j⟩))
    (hi : ∀ j (hj : j ∈ S),
      f (1 ⊗ₜ ⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hj⟩) =
      g (1 ⊗ₜ ⟨_, s.inv_frozen_mem_clusterAlgebra S hj⟩)) :
    f = g := by
  let : Algebra R D := Algebra.compHom D (algebraMap R C)
  have : IsScalarTower R C D := IsScalarTower.of_algebraMap_eq' rfl
  apply Algebra.TensorProduct.ext
  · exact AlgHom.ext fun a ↦ (f.commutes a).trans (g.commutes a).symm
  · apply AlgHom.ext_of_eq_adjoin (s.clusterAlgebra_def S)
    rintro _ ((hx | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · obtain ⟨t, ht, k, rfl⟩ := mem_clusterVariables_iff.mp hx
      exact hm t ht k
    · exact hf j
    · exact hi j hj

end TauCeti.Seed
