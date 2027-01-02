/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.SkewHopfPairing
public import TauCeti.Algebra.HopfAlgebra.Opposite
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.Double

/-!
# The exchange rule for the evaluation pairing

Let `H` be a finite projective Hopf algebra over a commutative semiring, with bijective antipode
`S`. Then the co-opposite `H*ᶜᵒᵖ` of its dual is a Hopf algebra (`TauCeti.Coop.hopfAlgebra`), and
algebra maps `f : H → C` and `g : H*ᶜᵒᵖ → C` can be compatible with the evaluation pairing
(`TauCeti.SkewHopfPairing.IsCompatible`), which means that together they define an algebra map out
of the double of that pairing. This file states compatibility in terms of the coproduct of `H`:
`g(p) f(h) = Σ f(h₂) g(p(h₃ · S⁻¹(h₁)))`.

The antipode is always bijective if `H` is a finite-dimensional Hopf algebra over a field. In that
case the double is the Drinfeld double, in `TauCeti.Algebra.HopfAlgebra.FiniteDual.DrinfeldDouble`.

## Main results

* `TauCeti.SkewHopfPairing.isCompatible_eval_iff`: a pair of algebra maps out of `H` and `H*ᶜᵒᵖ` is
  compatible with the evaluation pairing exactly when it satisfies this rule.
* `TauCeti.SkewHopfPairing.IsCompatible.eval_mul_eq_sum`: the rule for a compatible pair, at a
  single element of `H`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, §7.14.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra WithConv

namespace TauCeti.SkewHopfPairing

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Module.Finite k H]
  [Module.Projective k H]

/-- The right side of the exchange rule of the double of the evaluation pairing, for maps `f` out of
`H` and `g` out of `H*ᶜᵒᵖ`, in terms of the coproducts of `h` in `H` rather than those of `p`. -/
private theorem sum_contractBoth_eq (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    {C : Type*} [NonUnitalNonAssocSemiring C] [Module k C]
    [SMulCommClass k C C] [IsScalarTower k C C] (f : H →ₗ[k] C)
    (g : Coop (ConvolutionDual k H) →ₗ[k] C) {p : ConvolutionDual k H} {ι' : Type*}
    (r' : Repr k (Coop.mk p) ι') {κ' : ι' → Type*} (s' : ∀ i, Repr k (r'.left i) (κ' i)) {h : H}
    {ι : Type*} (r : Repr k h ι) {κ : ι → Type*} (s : ∀ i, Repr k (r.right i) (κ i)) :
    letI := Coop.hopfAlgebra (ConvolutionDual.antipode_bijective hS)
    ∑ i ∈ r'.index, ∑ j ∈ (s' i).index,
      f ((eval k H).contractBoth.action ((s' i).left j ⊗ₜ[k] Coop.mk (r'.right i)) h) *
        g ((s' i).right j) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, f ((s i).left j) *
        g (Coop.mk (toConv (p.ofConv ∘ₗ LinearMap.mulLeft k ((s i).right j) ∘ₗ
          LinearMap.mulRight k (HopfAlgebra.inverseAntipode hS (r.left i))))) := by
  let := Coop.hopfAlgebra (ConvolutionDual.antipode_bijective hS)
  simp only [contractBoth_action_tmul_mk _ r s, ← r'.sum_skewHopfPairing_eval_smul s',
    apply_antipode_right _ hS, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm]
  -- It remains to exchange the sum over the coproducts of `p` with that over those of `h`. This is
  -- not an instance of `Finset.sum_comm_four`, because the types of the inner indices vary too.
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <| Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

variable (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)) {C : Type*} [Semiring C]
  [Algebra k C] {f : H →ₐ[k] C} {g : Coop (ConvolutionDual k H) →ₐ[k] C}

/-- Algebra maps `f : H → C` and `g : H*ᶜᵒᵖ → C` are compatible with the evaluation pairing exactly
when `g(p) f(h) = Σ f(h₂) g(p(h₃ · S⁻¹(h₁)))` for all `h` in `H` and `p` in `H*`. Such pairs
correspond to algebra maps out of the double of this pairing by
`TauCeti.SkewHopfPairing.Double.liftEquiv`. -/
theorem isCompatible_eval_iff {ι : H → Type*} (r : ∀ h, Repr k h (ι h)) {κ : ∀ h, ι h → Type*}
    (s : ∀ h i, Repr k ((r h).right i) (κ h i)) :
    letI := Coop.hopfAlgebra (ConvolutionDual.antipode_bijective hS)
    (eval k H).IsCompatible f g ↔ ∀ h p, g (Coop.mk p) * f h =
      ∑ i ∈ (r h).index, ∑ j ∈ (s h i).index, f ((s h i).left j) *
        g (Coop.mk (toConv (p.ofConv ∘ₗ LinearMap.mulLeft k ((s h i).right j) ∘ₗ
          LinearMap.mulRight k (HopfAlgebra.inverseAntipode hS ((r h).left i))))) := by
  let := Coop.hopfAlgebra (ConvolutionDual.antipode_bijective hS)
  rw [isCompatible_iff (fun b ↦ ℛ k b) fun b i ↦ ℛ k ((ℛ k b).left i)]
  refine forall_congr' fun h ↦ Coop.mk_surjective.forall.trans <| forall_congr' fun p ↦ ?_
  exact Eq.congr_right (sum_contractBoth_eq hS f.toLinearMap g.toLinearMap (ℛ k (Coop.mk p))
    (fun i ↦ ℛ k ((ℛ k (Coop.mk p)).left i)) (r h) (s h))

/-- The exchange rule `g(p) f(h) = Σ f(h₂) g(p(h₃ · S⁻¹(h₁)))` for a pair of algebra maps compatible
with the evaluation pairing, at a single `h`, for a representation `r` of `Δ h` and representations
`s i` of the coproducts of its right legs. -/
theorem IsCompatible.eval_mul_eq_sum
    (hc : letI := Coop.hopfAlgebra (ConvolutionDual.antipode_bijective hS)
      (eval k H).IsCompatible f g) {h : H} {ι : Type*}
    (r : Repr k h ι) {κ : ι → Type*} (s : ∀ i, Repr k (r.right i) (κ i))
    (p : ConvolutionDual k H) :
    g (Coop.mk p) * f h = ∑ i ∈ r.index, ∑ j ∈ (s i).index, f ((s i).left j) *
      g (Coop.mk (toConv (p.ofConv ∘ₗ LinearMap.mulLeft k ((s i).right j) ∘ₗ
        LinearMap.mulRight k (HopfAlgebra.inverseAntipode hS (r.left i))))) :=
  let := Coop.hopfAlgebra (ConvolutionDual.antipode_bijective hS)
  (hc.mul_eq_sum (ℛ k (Coop.mk p)) (fun i ↦ ℛ k ((ℛ k (Coop.mk p)).left i)) h).trans <|
    sum_contractBoth_eq hS f.toLinearMap g.toLinearMap (ℛ k (Coop.mk p))
      (fun i ↦ ℛ k ((ℛ k (Coop.mk p)).left i)) r s

end TauCeti.SkewHopfPairing
