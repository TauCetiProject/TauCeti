/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Integral.At
public import TauCeti.RepresentationTheory.Coinduced.Level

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

/-- After transporting values back by the ambient coefficient action, a left translate by an
inducing element has no effect, and a right translate by `u` acts through `χ(u)` times the inverse
of `a⁻¹ u a`. The same formula works at every base point `a`. -/
theorem coind_transport_mul_mul [Monoid G] (σ : Representation k H W)
    {j : G →* H} {τ : Representation k G W} (hσ : σ.comp j = τ)
    {f : coindV j τ} (hf : f ∈ weightSpace ((coind j τ).comp K.subtype) χ)
    (a x : H) (g : G) (u : K) :
    σ ((j g * x * u) * a)⁻¹ (f.val (j g * x * u)) =
      χ u • σ (a⁻¹ * (u : H)⁻¹ * a) (σ (x * a)⁻¹ (f.val x)) := by
  have hleft := (mem_coindV j τ f.val).mp f.property g x
  have hτ : τ g = σ (j g) := (congrArg (fun ρ : Representation k G W ↦ ρ g) hσ).symm
  have hgroup : ((j g * x * u) * a)⁻¹ * j g =
      (a⁻¹ * (u : H)⁻¹ * a) * (x * a)⁻¹ := by group
  simp only [mem_weightSpace_coind_comp_subtype_iff.mp hf u (j g * x), hleft, hτ, map_smul]
  simpa only [map_mul, mul_apply_eq_comp] using
    congrArg (fun y : H ↦ χ u • σ y (f.val x)) hgroup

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
