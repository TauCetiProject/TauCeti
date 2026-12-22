/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Centralizer
public import TauCeti.Geometry.Lie.Subgroup.NormalizerProduct

/-!
# Local factorization modulo the radical

For closed subgroups `N ≤ H ≤ normalizer N`, elements of `H` near the identity
are products of small elements of `N` and `centralizerModRadical H N`.
The latter subgroup centralizes the Lie algebra of `N` modulo the solvable radical
of the Lie algebra of `H`.
-/

public section

open Set Filter Topology NormedSpace TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {N : Subgroup Aˣ}

/-- Each element of `H` sufficiently close to the identity is the product
of small elements of `N` and of `centralizerModRadical H N`. -/
theorem eventually_exists_mul_centralizerModRadical (H : Subgroup Aˣ)
    (hH : IsClosed (H : Set Aˣ))
    (hN : IsClosed (N : Set Aˣ)) (hle : N ≤ H)
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) {B : Set Aˣ} (hb : B ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝[(H : Set Aˣ)] 1, ∃ n ∈ N, ∃ c ∈ centralizerModRadical H N,
      n ∈ B ∧ c ∈ B ∧ g = n * c :=
  eventually_exists_mul_of_normalizer H hH hN (isClosed_centralizerModRadical hH N)
    ((centralizerModRadical_le H N).trans hn)
    (linearLieSubalgebra_le_sup_centralizerModRadical hH hle hn) hb

end Subgroup
