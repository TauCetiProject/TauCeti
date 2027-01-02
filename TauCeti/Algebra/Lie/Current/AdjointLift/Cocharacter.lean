/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Cocharacter
public import TauCeti.Algebra.Lie.Current.AdjointLift.Basic
public import TauCeti.Algebra.Lie.Current.ExtendedAffine.MaurerCartan

/-!
# The loop of a cocharacter on the extended affine algebra

Let `G` be an affine group over a commutative ring `R` whose cotangent space at the identity is
finite projective, and let `𝔤` be its Lie algebra. A cocharacter `λ : 𝔾ₘ → G` defines the loop `t^λ`
of `G(R⸨t⸩)`, the value of `λ` at `t`, and the tangent vector `v = dλ(1)` of `𝔤`. The logarithmic
derivative of this loop is

`dlog t^λ = t⁻¹ ⊗ v`.

Let `λ` be a cocharacter of a diagonalizable group `D(M)` with a homomorphism to `G`. Then
`Ad(t^λ)` multiplies the vectors of weight `α` in `𝔤` by `t^⟨α, λ⟩`. Let `Φ` be an invariant
symmetric form on `𝔤` whose `R⸨t⸩`-bilinear extension `t^λ` preserves, and let `r` be a scalar with
`2 r Φ = Φ`. On the extended affine algebra `𝔤⸨t⸩ ⊕ R K ⊕ R d` the loop `t^λ` acts by

* `xₙ ↦ xₙ₊ₚ - δ_{n+p,0} Φ(v, x) K` for `x` of weight `α` and `p = ⟨α, λ⟩`, where `xₙ = tⁿ ⊗ x`;
* `d ↦ d - v + r Φ(v, v) K`;
* `K ↦ K`.

On the vectors of weight zero, `K` and `d`, and for `r = 1 / 2`, these are the formulas of
[Kac, §6.5] for the translation by `β = -v` with respect to the form `(x | y) = -Φ(x, y)`, namely
`y ↦ y - (β | y) K` and `d ↦ d + β - (β | β) K / 2`. So let `G` be a simple group over `ℂ` with
maximal torus `D(M)`, let `𝔥` be the Lie algebra of the torus, and let `-Φ` be the normalized
invariant form. For `λ` in the coroot lattice, `t^λ` acts on `𝔥 ⊕ ℂ K ⊕ ℂ d` as the translation by
`-λ` in the affine Weyl group. A general cocharacter gives a translation in the extended affine Weyl
group.

## Main results

* `TauCeti.CurrentAlgebra.loopLogDeriv_loopPoint`: the logarithmic derivative of `t^λ`.
* `TauCeti.CurrentAlgebra.loopAdjoint_loopPoint_tmul_of_mem_adjointWeightSpace`: the adjoint action
  of `t^λ` on currents of a given weight.
* `TauCeti.CurrentAlgebra.lift_loopPoint_single_tmul`: the action of `t^λ` on the residue central
  extension.
* `TauCeti.CurrentAlgebra.extendedLift_loopPoint_single_tmul` and
  `TauCeti.CurrentAlgebra.extendedLift_loopPoint_degreeElement`: the action of `t^λ` on the extended
  affine algebra.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., §6.5, for the translations in the affine
  Weyl group and their action on `𝔥 ⊕ ℂ K ⊕ ℂ d`.
* A. Pressley and G. Segal, *Loop Groups*, §4.9, for the loops of cocharacters and their action on
  the affine algebra with the degree derivation adjoined.
-/

public section

noncomputable section

open scoped LaurentSeries LaurentPolynomial TensorProduct
open HahnSeries LieAlgebra LieModule.Cohomology WithConv
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **The logarithmic derivative of the loop `t^λ`** of a cocharacter `λ` is `t⁻¹ ⊗ dλ(1)`. -/
@[simp]
theorem loopLogDeriv_loopPoint (l : H →ₐc[R] R[T;T⁻¹]) :
    loopLogDeriv R H (Cocharacter.loopPoint R l) =
      single (-1) 1 ⊗ₜ Cocharacter.tangentVector l := by
  rw [loopLogDeriv_def, Cocharacter.loopPoint_def, Derivation.scalarExtensionLogDeriv_pointsHom]
  simp [_root_.LaurentSeries.derivative_apply]

variable {M : Type*} [CommGroup M] (π : H →ₐc[R] MonoidAlgebra R M) (ψ : M →* Multiplicative ℤ)

/-- **The adjoint action of the loop `t^λ` on currents of weight `α`** is multiplication by
`t^⟨α, λ⟩`. -/
theorem loopAdjoint_loopPoint_tmul_of_mem_adjointWeightSpace (f : R⸨X⸩) {α : M} {x : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace π α) :
    loopAdjoint R H (Cocharacter.loopPoint R (π.cocharacter ψ)) (f ⊗ₜ x) =
      (f * single (DiagonalizableGroup.pairing α ψ) 1) ⊗ₜ x := by
  apply (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)).injective
  rw [tangentScalarExtensionEquiv_loopAdjoint,
    Derivation.adDerivation_loopPoint_tmul_of_mem_adjointWeightSpace π ψ f hx]

/-! ### The action on the residue central extension and the extended affine algebra -/

section Lift

variable {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm)
  {r : R} (hr : (2 * r) • Φ = Φ)
  {g : Derivation.adjointFormStabilizer R⸨X⸩ Φ}

local notation "c" => twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs
local notation "j" => toExtendedResidueExtension Φ hΦ hΦs
local notation "ht" => loopMaurerCartanAction_toMonoidHom_smul Φ (single 1 1)

variable {π ψ} in
/-- **The action of `t^λ` on the modes of the residue central extension.** The loop `t^λ` sends the
mode `s tⁿ ⊗ x` of a vector `x` of weight `α` to `s tⁿ⁺ᵖ ⊗ x`, where `p = ⟨α, λ⟩`, minus
`s Φ(dλ(1), x) K` if `n + p = 0`. -/
theorem lift_loopPoint_single_tmul
    (hg : (g : WithConv (H →ₐ[R] R⸨X⸩)) = Cocharacter.loopPoint R (π.cocharacter ψ)) {α : M} {x : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace π α) (n : ℤ) (s : R) :
    (loopMaurerCartanAction R H Φ).lift hΦ hΦs g (ofProd c (single n s ⊗ₜ x, 0)) =
      ofProd c (single (n + DiagonalizableGroup.pairing α ψ) s ⊗ₜ x, 0) -
        (if n + DiagonalizableGroup.pairing α ψ = 0 then
          s * Φ (Cocharacter.tangentVector (π.cocharacter ψ)) x else 0) • centralElement c := by
  rw [MaurerCartanAction.lift_apply]
  refine maurerCartanLiftEquiv_ofProd_of_eq_single_tmul hΦ hΦs _ ?_ ?_
  · rw [loopMaurerCartanAction_logDeriv, hg, loopLogDeriv_loopPoint]
  · rw [loopMaurerCartanAction_toMonoidHom_apply, hg,
      loopAdjoint_loopPoint_tmul_of_mem_adjointWeightSpace π ψ _ hx, single_mul_single, mul_one]

variable {π ψ} in
/-- **The action of `t^λ` on the modes of the extended affine algebra.** The loop `t^λ` sends the
mode `s tⁿ ⊗ x` of a vector `x` of weight `α` to `s tⁿ⁺ᵖ ⊗ x`, where `p = ⟨α, λ⟩`, minus
`s Φ(dλ(1), x) K` if `n + p = 0`. -/
theorem extendedLift_loopPoint_single_tmul
    (hg : (g : WithConv (H →ₐ[R] R⸨X⸩)) = Cocharacter.loopPoint R (π.cocharacter ψ)) {α : M} {x : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace π α) (n : ℤ) (s : R) :
    (loopMaurerCartanAction R H Φ).extendedLift hΦ hΦs hr ht g
        (j (ofProd c (single n s ⊗ₜ x, 0))) =
      j (ofProd c (single (n + DiagonalizableGroup.pairing α ψ) s ⊗ₜ x, 0)) -
        (if n + DiagonalizableGroup.pairing α ψ = 0 then
          s * Φ (Cocharacter.tangentVector (π.cocharacter ψ)) x else 0) • j (centralElement c) := by
  rw [MaurerCartanAction.extendedLift_toExtendedResidueExtension,
    lift_loopPoint_single_tmul hΦ hΦs hg hx, map_sub, map_smul]

/-- **The action of `t^λ` on the degree element.** The loop `t^λ` sends `d` to
`d - v + r Φ(v, v) K`, where `v = dλ(1)`. -/
theorem extendedLift_loopPoint_degreeElement {l : H →ₐc[R] R[T;T⁻¹]}
    (hg : (g : WithConv (H →ₐ[R] R⸨X⸩)) = Cocharacter.loopPoint R l) :
    (loopMaurerCartanAction R H Φ).extendedLift hΦ hΦs hr ht g (degreeElement Φ hΦ hΦs) =
      degreeElement Φ hΦ hΦs - j (ofProd c ((1 : R⸨X⸩) ⊗ₜ Cocharacter.tangentVector l, 0)) +
        (r * Φ (Cocharacter.tangentVector l) (Cocharacter.tangentVector l)) •
          j (centralElement c) :=
  MaurerCartanAction.extendedLift_degreeElement_of_logDeriv_eq _ hΦ hΦs hr _ <| by
    rw [loopMaurerCartanAction_logDeriv, hg, loopLogDeriv_loopPoint]

end Lift

end TauCeti.CurrentAlgebra
