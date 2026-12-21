/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Centralizer
public import TauCeti.Geometry.Lie.Subgroup.NormalizerProduct

/-!
# A local product with a normal subgroup

If two closed subgroups supply all Lie directions and the first one is
normal, their product covers a neighborhood. The Trotter product formula
keeps the first factor in the normal subgroup after the second factor has
been removed.
-/

public section

open Set Filter Topology NormedSpace TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N C : Subgroup Aˣ} {x y : A}

/-- One can choose the slice factor continuously at the identity.
The remaining factor lies in `N` near the identity of `H`. -/
theorem exists_local_centralizerModRadical_factor (H : Subgroup Aˣ)
    (hH : IsClosed (H : Set Aˣ))
    (hN : IsClosed (N : Set Aˣ)) (hle : N ≤ H)
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) :
    ∃ f : Aˣ → Aˣ, ContinuousAt f 1 ∧ f 1 = 1 ∧ (∀ g, f g ∈ centralizerModRadical H N) ∧
      ∀ᶠ g in 𝓝[(H : Set Aˣ)] 1, g * (f g)⁻¹ ∈ N :=
  exists_local_factor_of_normalizer H hH hN (isClosed_centralizerModRadical hH N)
    ((centralizerModRadical_le H N).trans hn)
    (linearLieSubalgebra_le_sup_centralizerModRadical hH hle hn)

/-- Each element of `H` sufficiently close to the identity is the product
of small elements of `N` and of the slice. -/
theorem eventually_exists_mul_centralizerModRadical (H : Subgroup Aˣ)
    (hH : IsClosed (H : Set Aˣ))
    (hN : IsClosed (N : Set Aˣ)) (hle : N ≤ H)
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) {B : Set Aˣ} (hb : B ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝[(H : Set Aˣ)] 1, ∃ n ∈ N, ∃ c ∈ centralizerModRadical H N,
      n ∈ B ∧ c ∈ B ∧ g = n * c := by
  obtain ⟨f, hf, h1, hc, he⟩ := exists_local_centralizerModRadical_factor H hH hN hle hn
  have ht : Tendsto f (𝓝[(H : Set Aˣ)] 1) (𝓝 1) := by
    simpa only [h1] using hf.tendsto.mono_left (nhdsWithin_le_nhds (s := (H : Set Aˣ)))
  have ht' : Tendsto (fun g ↦ g * (f g)⁻¹) (𝓝[(H : Set Aˣ)] 1) (𝓝 1) := by
    simpa using (show Tendsto id (𝓝[(H : Set Aˣ)] 1) (𝓝 1) from nhdsWithin_le_nhds).mul ht.inv
  filter_upwards [he, ht hb, ht' hb] with g hg hc' hn'
  exact ⟨_, hg, _, hc g, hn', hc', (inv_mul_cancel_right _ _).symm⟩

end Subgroup
