/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Killing.Basic
public import TauCeti.Algebra.Lie.Oper.Miura.Basic
public import TauCeti.RingTheory.DifferentialPolynomial.Basic
import TauCeti.Algebra.Lie.Oper.Miura.Regular
import TauCeti.RingTheory.DifferentialPolynomial.Taylor

/-!
# The Miura transformation on differential polynomials

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero, and let `𝔤₀` be the centralizer of `h`. Let `p` be a basis of `ker (ad e)`
indexed by `ν`, and let `a` be a finite family in `𝔤₀` indexed by `μ`. The coordinates `q j` of the
Miura transform of `∑ i, y i ⊗ a i` in the basis `p` are differential polynomials in the `y i`.
Substitution of these polynomials is the **Miura pullback**, a homomorphism of differential algebras

`K[q j, q j', q j'', …] → K[y i, y i', y i'', …]`

(`IsSl2Triple.miuraPullback`, `IsSl2Triple.lift_miuraPullback`). A family of power series over a
commutative `K`-algebra `R` is the same as an `R`-valued point of the algebra of differential
polynomials, by its Taylor coefficients. So for a principal triple and a basis `a` of the Cartan
subalgebra, the algebras are those of the functions on opers on the formal disc and on their generic
Miura structures.

**The Miura pullback is injective** if the family `a` spans `𝔤₀` and `1` is not an eigenvalue of
`ad h` (`IsSl2Triple.miuraPullback_injective`), in particular in the principal case. This follows
from the surjectivity of the regular Miura transformation over every `K`-algebra: over the algebra
of differential polynomials in the `q j`, the family of the Taylor expansions of the `q j` is the
Miura transform of some family `y`, and evaluation at `y` followed by `X = 0` is a left inverse.

The image is computed in `TauCeti.Algebra.Lie.Oper.Miura.ScreeningKernel`. For a principal triple
and the coordinates `y i = -α_i(u)`, where the `α_i` are the simple roots and `u` is the generic
element of the Cartan subalgebra, it is the intersection of the kernels of the screening derivations
of the Cartan matrix
(`IsSl2Triple.range_miuraPullback_eq_iInf_kerSubalgebra_screening`). This is the choice of `a`
as the negatives of the fundamental coweights.

## Main definitions

* `IsSl2Triple.miuraPullback`: the Miura pullback.

## Main results

* `IsSl2Triple.miuraPullback_def`: the Miura pullback as a lift of its values on the
  indeterminates.
* `IsSl2Triple.lift_miuraPullback`: the values of the Miura pullback of a differential polynomial.
* `IsSl2Triple.miuraPullback_injective` and `IsSl2Triple.miuraPullback_coe_injective`: the Miura
  pullback is injective.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.2.1 and §8.2.3.
-/

public section

open LieAlgebra TauCeti
open scoped TensorProduct PowerSeries

namespace IsSl2Triple

section General

variable {K 𝔤 μ ν : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f) [Fintype μ] [Fintype ν]
  (p : Module.Basis ν K (ad K 𝔤 e).ker) (a : μ → 𝔤)

open DifferentialPolynomial

/-- **The Miura pullback.** For a basis `p` of `ker (ad e)` and a finite family `a` in `𝔤`, this
homomorphism of differential algebras sends the indeterminate `q j` to the `j`-th coordinate of the
normal form of the connection `δ + f + ∑ i, y i ⊗ a i`, where the `y i` are the indeterminates of
the target. The value is `0` by convention if this connection has no normal form, that is, if the
`a i` do not all have nonnegative weight. -/
noncomputable def miuraPullback : DifferentialPolynomial K ν →ₐ[K] DifferentialPolynomial K μ :=
  lift (deriv K μ) (t.normalFormCoordinates (deriv K μ) p
    (sliceConnection f a fun i ↦ MvPolynomial.X (i, 0)))

/-- The Miura pullback is the homomorphism of differential algebras with the given values on the
indeterminates. -/
theorem miuraPullback_def : t.miuraPullback p a =
    lift (deriv K μ) (t.normalFormCoordinates (deriv K μ) p
      (sliceConnection f a fun i ↦ MvPolynomial.X (i, 0))) :=
  (rfl)

/-- The Miura pullback sends the `n`-th derivative of an indeterminate to the `n`-th derivative of
the corresponding coordinate of the normal form. -/
@[simp]
theorem miuraPullback_X (j : ν × ℕ) : t.miuraPullback p a (MvPolynomial.X j) =
    (deriv K μ)^[j.2] (t.normalFormCoordinates (deriv K μ) p
      (sliceConnection f a fun i ↦ MvPolynomial.X (i, 0)) j.1) := by
  rw [miuraPullback_def, lift_X]

/-- The Miura pullback commutes with the translations. -/
@[simp]
theorem miuraPullback_deriv (P : DifferentialPolynomial K ν) :
    t.miuraPullback p a (deriv K ν P) = deriv K μ (t.miuraPullback p a P) := by
  rw [miuraPullback_def, lift_deriv]

variable {a} {B : Type*} [CommRing B] [Algebra K B] (δ : Derivation K B B)

/-- **The values of the Miura pullback.** Let the `a i` have nonnegative weight. In every
differential algebra `(B, δ)`, the value of the Miura pullback of `P` at a family `y` is the value
of `P` at the coordinates of the normal form of the connection `δ + f + ∑ i, y i ⊗ a i`. -/
theorem lift_miuraPullback (ha : ∀ i, a i ∈ (LieFiltration.ofEigenspaceAd K h).layer 0)
    (y : μ → B) (P : DifferentialPolynomial K ν) :
    lift δ y (t.miuraPullback p a P) =
      lift δ (t.normalFormCoordinates δ p (sliceConnection f a y)) P := by
  rw [miuraPullback_def, map_lift _ (lift δ y) (lift_deriv δ y)]
  congr 2
  rw [← t.normalFormCoordinates_map p (lift δ y) (fun b ↦ (lift_deriv δ y b).symm)
    (sliceConnection_sub_mem_baseChange f ha _), map_sliceConnection]
  simp

/-- **The Miura pullback is injective** if `1` is not an eigenvalue of `ad h` and the family `a`
has nonnegative weight and its span contains the centralizer of `h`. The `a i` need not be linearly
independent. -/
theorem miuraPullback_injective (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥)
    (ha0 : ∀ i, a i ∈ (LieFiltration.ofEigenspaceAd K h).layer 0)
    (ha : (ad K 𝔤 h).eigenspace 0 ≤ Submodule.span K (Set.range a)) :
    Function.Injective (t.miuraPullback p a) := by
  -- The family of Taylor expansions of the indeterminates is a Miura transform.
  obtain ⟨y, hy⟩ := t.exists_normalFormCoordinates_sliceConnection_eq p h1 ha
    fun j ↦ (deriv K ν).formalTaylor (MvPolynomial.X (j, 0))
  -- Evaluation at `y`, followed by the constant coefficient, is a left inverse.
  refine Function.LeftInverse.injective (g := fun P ↦ PowerSeries.constantCoeff
    (lift (PowerSeries.derivative.restrictScalars K) y P)) fun P ↦ ?_
  beta_reduce
  rw [t.lift_miuraPullback p _ ha0, hy, lift_formalTaylor, Derivation.constantCoeff_formalTaylor]

end General

section Principal

open LieAlgebra.IsKilling DifferentialPolynomial

-- A Lie algebra with nondegenerate Killing form is finite-dimensional.
attribute [local instance] TauCeti.finite_of_isKilling

variable {K 𝔤 μ ν : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  [Fintype μ] [Fintype ν] (p : Module.Basis ν K (ad K 𝔤 e).ker)

omit [Fintype μ] in
private theorem coe_mem_layer_zero (a : μ → H) (i : μ) :
    (a i : 𝔤) ∈ (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0 :=
  LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero _
    (b.eigenspace_ad_twoWeylVector_flip_zero ▸ SetLike.coe_mem _)

/-- **The Miura pullback is injective** for a principal triple `(2ρ^∨, e, f)` and a family `a` that
spans the Cartan subalgebra. -/
theorem miuraPullback_coe_injective {a : μ → H} (ha : Submodule.span K (Set.range a) = ⊤) :
    Function.Injective (t.miuraPullback p fun i ↦ (a i : 𝔤)) := by
  have h := congrArg (Submodule.map H.toSubmodule.subtype) ha
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
  exact t.miuraPullback_injective p b.eigenspace_ad_twoWeylVector_flip_one_eq_bot
    (coe_mem_layer_zero a) (b.eigenspace_ad_twoWeylVector_flip_zero.trans h.symm).le

end Principal

end IsSl2Triple
