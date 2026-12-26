/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

/-!
# The degree of an elliptic function on its torus

Let `L` be a period pair and `X = ℂ / L` its torus. The projection `ℂ → X` maps every half-open
period parallelogram bijectively onto `X`
(`PeriodPair.bijOn_orbitRelQuotient_mk_periodParallelogram`). The descent `F` of an elliptic
function `f` to `X` (`PeriodPair.IsEllipticFunction.toMeromorphicFunction`) has the order of `f` at
the class of each point, so its poles on `X` are those of `f` in the parallelogram, with the same
multiplicities. Counting the fibre of `F : X → OnePoint ℂ` over `∞`, the **degree of the descent is
the order of `f`** (`PeriodPair.IsEllipticFunction.degree_toMeromorphicFunction`).

## Main results

* `PeriodPair.IsEllipticFunction.degree_toMeromorphicFunction`: the degree of the descent of an
  elliptic function to the torus, as a map to the Riemann sphere, is its order.
-/

public section

open MeromorphicOn Set TauCeti.RiemannSurface
open scoped OnePoint

namespace PeriodPair.IsEllipticFunction

variable {L : PeriodPair} {f : ℂ → ℂ}

/-- The orbit projection `ℂ → ℂ / L`. -/
local notation "mk" => Quotient.mk (AddAction.orbitRel L.lattice ℂ)

/-- **The degree of the descent is the order.** The descent of an elliptic function `f` to the
torus `ℂ / L`, as a map to the Riemann sphere, has degree the order of `f`: its fibre over `∞`
consists of the classes of the poles of `f`, with their multiplicities. -/
theorem degree_toMeromorphicFunction (hf : L.IsEllipticFunction f) :
    TauCeti.RiemannSurface.degree hf.toMeromorphicFunction = L.ellipticOrder f := by
  set F := hf.toMeromorphicFunction
  -- The pole order of `F` at a point of the torus.
  let h : AddAction.orbitRel.Quotient L.lattice ℂ → ℕ := fun x ↦
    (-(MeromorphicFunction.order x F).untop₀).toNat
  have hmk (z : ℂ) : (-divisor f univ z).toNat = h (mk z) := by
    rw [divisor_apply (meromorphicOn_univ.2 hf.meromorphic) (mem_univ z),
      ← order_toMeromorphicFunction_mk]
  have hsupp : Function.support h ⊆ F ⁻¹' {∞} := fun x hx ↦ by
    by_contra hx'
    refine hx ?_
    have h0 := WithTop.untop₀_nonneg.2 (MeromorphicFunction.order_nonneg_iff.2 hx')
    simp only [h]
    omega
  -- The order of `f` is the sum of the pole orders of `F` over the poles of `F`.
  have hsum : L.ellipticOrder f = ∑ᶠ x ∈ F ⁻¹' {∞}, h x := by
    rw [ellipticOrder_def, finsum_mem_def (s := F ⁻¹' {∞}), indicator_eq_self.2 hsupp,
      ← finsum_mem_univ h]
    exact finsum_mem_eq_of_bijOn _ (L.bijOn_orbitRelQuotient_mk_periodParallelogram 0)
      fun z _ ↦ hmk z
  rw [hsum]
  by_cases hne : ∃ x₁ x₂, F x₁ ≠ F x₂
  · -- At a pole, the pole order of `F` is its local multiplicity.
    let β := FiniteHolomorphicMap.ofMDifferentiable F.mdifferentiable hne
    have hdeg := fiberMultiplicitySum_eq_degree β.holomorphic β.not_eventuallyConst ∞
    rw [FiniteHolomorphicMap.coe_ofMDifferentiable] at hdeg
    rw [← hdeg, fiberMultiplicitySum_def]
    refine finsum_mem_congr rfl fun x hx ↦ ?_
    simp [h, MeromorphicFunction.order_eq_neg_localMultiplicity hne hx]
  · -- A constant `F` is not the constant `∞`, so it has no poles and degree `0`.
    push Not at hne
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (AddAction.orbitRel.Quotient L.lattice ℂ))
    have hF : ⇑F = fun _ ↦ F x₀ := funext fun x ↦ hne x x₀
    have hpole : F ⁻¹' {∞} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      F.coe_ne_infty (funext fun y ↦ (hne y x).trans hx)
    rw [hpole, finsum_mem_empty, hF, degree_const]

end PeriodPair.IsEllipticFunction
