/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Integral.At
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Integrality tests on double coset representatives

For a coinduced form of character level, transport each value back to the coefficient lattice
using a representation of the ambient group. If this representation extends the inducing action,
transport removes the left covariance. The remaining right action is the character times the
inverse action of the conjugate level. When that action preserves the lattice, integrality at the
double coset representatives is equivalent to integrality everywhere, even at a shifted base
point. This permits finite coordinate tests whenever the double coset space is finite.

The adelic application is the integrality test `New.Data.mem_integralVectors_targetLattice` in
`New/Reduction/IntegralTargetForms.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`), with the coefficient lattice given by the integral Weyl basis.
-/

public section

namespace Representation

variable {k G H W : Type*} [CommSemiring k] [Group H] [AddCommMonoid W] [Module k W]
  {K : Subgroup H} {χ : K →* k}

/-- Integrality of a form of character level can be checked at one representative per double
coset. It suffices that the character times the inverse conjugated level action preserve the
coefficient lattice; the two factors need not preserve it separately. -/
theorem mem_coindIntegralAt_iff_forall_representative [Group G] {O : Type*} [Semiring O]
    [SMul O k] [Module O W] [IsScalarTower O k W] (σ : Representation k H W)
    {j : G →* H} {τ : Representation k G W} (hσ : σ.comp j = τ) (S : Submodule O W) (a : H)
    (hS : ∀ u : K, Set.MapsTo (fun v ↦ χ u • σ (a⁻¹ * (u : H)⁻¹ * a) v) (S : Set W) S)
    (c : DoubleCoset.Quotient (j.range : Set H) K → H)
    (hc : ∀ q, DoubleCoset.mk j.range K (c q) = q)
    {f : coindV j τ} (hf : f ∈ weightSpace ((coind j τ).comp K.subtype) χ) :
    f ∈ σ.coindIntegralAt S a ↔ ∀ q, σ (c q * a)⁻¹ (f.val (c q)) ∈ S := by
  rw [mem_coindIntegralAt]
  refine ⟨fun h q ↦ h (c q), fun h x ↦ ?_⟩
  obtain ⟨_, ⟨g, rfl⟩, u, hu, hx⟩ := DoubleCoset.eq.mp (hc (DoubleCoset.mk j.range K x))
  rw [hx, σ.coind_transport_mul_mul hσ hf a _ g ⟨u, hu⟩]
  exact hS ⟨u, hu⟩ (h (DoubleCoset.mk j.range K x))

end Representation
