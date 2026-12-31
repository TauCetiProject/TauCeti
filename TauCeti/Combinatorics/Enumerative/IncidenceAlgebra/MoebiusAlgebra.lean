/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Algebra.Order.Monoid.MeetMonoid
import Mathlib.Algebra.GroupWithZero.Indicator
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The Möbius algebra of a meet-semilattice

The Möbius algebra of a meet-semilattice `L` over `K` is the semigroup algebra of `(L, ⊓)`. If `L`
has a top element and `K` is a commutative semiring, there is an algebra homomorphism from it to
the functions `L → K` that sends `s ∈ L` to the indicator function of `{t | t ≤ s}`. If moreover
`L` is finite and `K` is a commutative ring, this homomorphism is an isomorphism, and the preimage
of the indicator function of `{t}` is `δ_t = ∑_{s ≤ t} μ(s, t) s`. So the `δ_t` then form a basis
of orthogonal idempotents, and identities between values of the Möbius function can be read off
from products in this algebra.

The element `δ_t` only depends on the order. It is defined over every ring `K`, for every locally
finite preorder in which the sets `{s | s ≤ t}` are finite. In that generality `MoebiusAlgebra K L`
is only the free `K`-module on `L`; its product needs meets.

## Main definitions

* `TauCeti.MoebiusAlgebra K L`: the Möbius algebra.
* `TauCeti.moebiusDelta K t`: the element `δ_t = ∑_{s ≤ t} μ(s, t) s`.
* `TauCeti.MoebiusAlgebra.toPi K L`: the algebra homomorphism to `L → K`, over a commutative
  semiring `K`.
* `TauCeti.MoebiusAlgebra.equivPi K L`: the algebra isomorphism with `L → K`, for finite `L` over a
  commutative ring `K`.
* `TauCeti.moebiusDeltaBasis K L`: the basis formed by the `δ_t`, for finite `L` over a commutative
  ring `K`.

## Main results

* `TauCeti.MoebiusAlgebra.single_toMeet_inf`, `TauCeti.MoebiusAlgebra.single_toMeet_finset_inf`:
  the basis elements multiply by the meet, so each of them is idempotent
  (`TauCeti.MoebiusAlgebra.isIdempotentElem_single_toMeet`).
* `TauCeti.single_eq_sum_moebiusDelta`: `s = ∑_{t ≤ s} δ_t`, for partial orders.
* `TauCeti.MoebiusAlgebra.toPi_moebiusDelta`: the homomorphism sends `δ_t` to `Pi.single t 1`.
* `TauCeti.MoebiusAlgebra.toPi_bijective`: the homomorphism is bijective for finite `L` over a
  commutative ring.
* `TauCeti.completeOrthogonalIdempotents_moebiusDelta`: for finite `L` over a commutative ring, the
  `δ_t` are orthogonal idempotents with sum `1`.
* `TauCeti.mul_moebiusDelta`: `x * δ_t` is the multiple of `δ_t` by the value of `toPi K L x` at
  `t`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Definition 3.9.1, Theorem 3.9.2
  and (3.29)–(3.30).
* C. Greene, *On the Möbius algebra of a partially ordered set*, Advances in Math. 10 (1973),
  177–187.
* AxiomMath/EnumerativeCombinatorics (Colin Defant), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>: the definitions `MoebiusAlgebra` and
  `moebiusDelta` in `EnumerativeCombinatorics/Definitions.lean`, and `moebiusIndicatorHom`,
  `moebiusTheta`, `moebiusTheta_moebiusOf`, `moebiusTheta_moebiusDelta`,
  `moebiusOf_eq_sum_moebiusDelta`, `exists_basis_moebiusDelta`, `exists_algEquiv_moebiusDelta` and
  `moebiusOf_mul_moebiusDelta_top_eq_zero` in
  `EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean`.
-/

public noncomputable section

open Finset IncidenceAlgebra MonoidAlgebra

namespace TauCeti

open MeetMonoid

/-- The Möbius algebra of `L` over `K`: the semigroup algebra of `L` with the meet as product. The
element `s : L` is `MonoidAlgebra.single (MeetMonoid.toMeet s) 1`. -/
abbrev MoebiusAlgebra (K L : Type*) [Semiring K] := MonoidAlgebra K (MeetMonoid L)

section Delta

variable (K : Type*) {L : Type*} [Ring K]

section Preorder

variable [Preorder L] [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] [DecidableEq L]

/-- The element `δ_t = ∑_{s ≤ t} μ(s, t) s` of the Möbius algebra. -/
def moebiusDelta (t : L) : MoebiusAlgebra K L :=
  ∑ s ∈ Iic t, single (toMeet s) (mu K s t)

theorem moebiusDelta_def (t : L) :
    moebiusDelta K t = ∑ s ∈ Iic t, single (toMeet s) (mu K s t) := (rfl)

/-- The coefficient of `s` in `δ_t` is `μ(s, t)`. -/
@[simp]
theorem coeff_moebiusDelta (t : L) (s : MeetMonoid L) :
    (moebiusDelta K t).coeff s = mu K (ofMeet s) t := by
  classical
  have h (r : L) : s = toMeet r ↔ ofMeet s = r := by
    rw [← toMeet.symm_apply_eq, toMeet_symm]
  simp +contextual [moebiusDelta_def, Finsupp.single_apply, h, apply_eq_zero_of_not_le]

end Preorder

/-- In a partial order, every `s : L` is the sum of the `δ_t` with `t ≤ s`. -/
theorem single_eq_sum_moebiusDelta [PartialOrder L] [LocallyFiniteOrder L]
    [LocallyFiniteOrderBot L] [DecidableEq L] (s : L) :
    single (toMeet s) (1 : K) = ∑ t ∈ Iic s, moebiusDelta K t := by
  classical
  ext r
  have h := sum_Iic_sum_Iic_mu_mul (fun z ↦ (single (toMeet z) (1 : K)).coeff r) s
  simpa [moebiusDelta_def, Finsupp.single_apply] using h.symm

end Delta

namespace MoebiusAlgebra

section Single

variable {K L : Type*}

/-- The basis elements of the Möbius algebra multiply by the meet: `[a ⊓ b] = [a] * [b]`. -/
theorem single_toMeet_inf [Semiring K] [Min L] (a b : L) :
    single (toMeet (a ⊓ b)) (1 : K) = single (toMeet a) 1 * single (toMeet b) 1 := by
  rw [single_mul_single, toMeet_inf, mul_one]

/-- Every basis element `[a]` of the Möbius algebra is idempotent. -/
theorem isIdempotentElem_single_toMeet [Semiring K] [SemilatticeInf L] (a : L) :
    IsIdempotentElem (single (toMeet a) (1 : K)) := by
  rw [IsIdempotentElem, ← single_toMeet_inf, inf_idem]

/-- The basis element of the top element is the identity of the Möbius algebra. -/
theorem single_toMeet_top [Semiring K] [Top L] : single (toMeet (⊤ : L)) (1 : K) = 1 := by
  rw [toMeet_top, one_def]

/-- Over a commutative semiring, the basis element of a finite meet is the product of the basis
elements: `[⨅_{i ∈ t} f i] = ∏_{i ∈ t} [f i]`. -/
theorem single_toMeet_finset_inf [CommSemiring K] [SemilatticeInf L] [OrderTop L] {ι : Type*}
    (t : Finset ι) (f : ι → L) :
    single (toMeet (t.inf f)) (1 : K) = ∏ i ∈ t, single (toMeet (f i)) 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.inf_empty, single_toMeet_top, Finset.prod_empty]
  | insert a t ha ih => rw [Finset.inf_insert, single_toMeet_inf, ih, Finset.prod_insert ha]

end Single

section CommSemiring

variable (K L : Type*) [CommSemiring K] [SemilatticeInf L] [OrderTop L]

/-- The algebra homomorphism from the Möbius algebra to the functions on `L` that sends `s : L` to
the indicator function of `{t | t ≤ s}`. -/
def toPi : MoebiusAlgebra K L →ₐ[K] (L → K) :=
  MonoidAlgebra.lift K (L → K) (MeetMonoid L)
    { toFun s := (Set.Iic (ofMeet s)).indicator 1
      map_one' := by simp
      map_mul' s t := by
        rw [ofMeet_mul, ← Set.Iic_inter_Iic, Set.inter_indicator_one] }

variable {K L}

@[simp]
theorem toPi_single (s : MeetMonoid L) (r : K) :
    toPi K L (single s r) = (Set.Iic (ofMeet s)).indicator fun _ ↦ r := by
  rw [toPi, MonoidAlgebra.lift_single]
  -- The monoid homomorphism in `toPi` evaluates to the indicator function by definition.
  exact funext (Set.smul_indicator_one_apply _ r)

end CommSemiring

variable (K L : Type*) [CommRing K] [SemilatticeInf L] [OrderTop L]

variable {L} in
/-- The homomorphism `toPi` sends `δ_t` to the indicator function of `{t}`. -/
@[simp]
theorem toPi_moebiusDelta [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] [DecidableEq L] (t : L) :
    toPi K L (moebiusDelta K t) = Pi.single t 1 := by
  classical
  ext u
  have hfilter : {s ∈ Iic t | u ≤ s} = Icc u t := by ext; simp [and_comm]
  simp [moebiusDelta_def, Set.indicator_apply, ← sum_filter, hfilter, sum_Icc_mu_left,
    Pi.single_apply]

/-- For finite `L` and a commutative ring `K`, the homomorphism `toPi` is bijective. -/
theorem toPi_bijective [Finite L] : Function.Bijective (toPi K L) := by
  classical
  have := Fintype.ofFinite L
  let _ : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
  let _ : LocallyFiniteOrderBot L := .ofIic' L (fun t ↦ {s | s ≤ t}) (by simp)
  let g : (L → K) →ₗ[K] MoebiusAlgebra K L := Fintype.linearCombination K (moebiusDelta K)
  have hg : g ∘ₗ (toPi K L).toLinearMap = .id := by
    ext s : 2
    simp [g, Fintype.linearCombination_apply, Set.indicator_apply, ite_smul,
      ← sum_filter, filter_ge_eq_Iic, ← single_eq_sum_moebiusDelta]
  have hg' : (toPi K L).toLinearMap ∘ₗ g = .id := by
    ext t : 2
    simp [g]
  exact Function.bijective_iff_has_inverse.2 ⟨g, LinearMap.congr_fun hg, LinearMap.congr_fun hg'⟩

/-- The Möbius algebra of a finite meet-semilattice `L` with a top element over a commutative ring
`K` is isomorphic to the algebra of functions `L → K`. The element `s : L` corresponds to the
indicator function of `{t | t ≤ s}`. -/
def equivPi [Finite L] : MoebiusAlgebra K L ≃ₐ[K] (L → K) :=
  AlgEquiv.ofBijective (toPi K L) (toPi_bijective K L)

variable {K L}

@[simp]
theorem equivPi_apply [Finite L] (x : MoebiusAlgebra K L) : equivPi K L x = toPi K L x := (rfl)

@[simp]
theorem equivPi_symm_toPi [Finite L] (x : MoebiusAlgebra K L) :
    (equivPi K L).symm (toPi K L x) = x := by
  rw [← equivPi_apply, AlgEquiv.symm_apply_apply]

@[simp]
theorem toPi_equivPi_symm [Finite L] (f : L → K) : toPi K L ((equivPi K L).symm f) = f := by
  rw [← equivPi_apply, AlgEquiv.apply_symm_apply]

variable [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] [DecidableEq L]

/-- The inverse of `equivPi` sends the function with value `r` at `t` and `0` elsewhere to
`r • δ_t`. -/
@[simp]
theorem equivPi_symm_single [Finite L] (t : L) (r : K) :
    (equivPi K L).symm (Pi.single t r) = r • moebiusDelta K t := by
  rw [AlgEquiv.symm_apply_eq]
  rw [equivPi_apply, map_smul, toPi_moebiusDelta, Pi.smul_single_one]

/-- The function `f` corresponds to `∑ t, f t • δ_t` under `equivPi`. -/
theorem equivPi_symm_apply [Fintype L] (f : L → K) :
    (equivPi K L).symm f = ∑ t, f t • moebiusDelta K t := by
  simpa only [map_sum, equivPi_symm_single] using
    congrArg (equivPi K L).symm (Finset.univ_sum_single f).symm

end MoebiusAlgebra

section Basis

variable (K L : Type*) [CommRing K] [SemilatticeInf L] [OrderTop L] [Finite L]

/-- The basis of the Möbius algebra of a finite meet-semilattice with a top element, over a
commutative ring, that consists of the elements `δ_t`. -/
def moebiusDeltaBasis : Module.Basis L K (MoebiusAlgebra K L) :=
  .ofEquivFun (MoebiusAlgebra.equivPi K L).toLinearEquiv

variable {L}

/-- The coordinates of `x` in the basis `δ` are the values of the function `toPi K L x`. -/
@[simp]
theorem moebiusDeltaBasis_repr_apply (x : MoebiusAlgebra K L) (t : L) :
    (moebiusDeltaBasis K L).repr x t = MoebiusAlgebra.toPi K L x t := by
  simp [moebiusDeltaBasis]

variable [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] [DecidableEq L]

@[simp]
theorem moebiusDeltaBasis_apply (t : L) : moebiusDeltaBasis K L t = moebiusDelta K t := by
  simp [moebiusDeltaBasis]

end Basis

section Idempotents

variable (K : Type*) {L : Type*} [CommRing K] [SemilatticeInf L] [OrderTop L]
  [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] [DecidableEq L]

/-- For a finite meet-semilattice with a top element, the elements `δ_t` of the Möbius algebra over
a commutative ring are orthogonal idempotents with sum `1`. -/
theorem completeOrthogonalIdempotents_moebiusDelta [Fintype L] :
    CompleteOrthogonalIdempotents (moebiusDelta K : L → MoebiusAlgebra K L) := by
  have h : (MoebiusAlgebra.toPi K L).toRingHom ∘ moebiusDelta K = (Pi.single · 1) := by ext; simp
  exact (CompleteOrthogonalIdempotents.map_injective_iff _
    (MoebiusAlgebra.toPi_bijective K L).injective).1 (h ▸ .single fun _ : L ↦ K)

variable {K}

/-- Multiplication by `x` scales `δ_t` by the value of the function `toPi K L x` at `t`. In
particular `s * δ_t` is `δ_t` if `t ≤ s`, and `0` otherwise. -/
theorem mul_moebiusDelta (x : MoebiusAlgebra K L) (t : L) :
    x * moebiusDelta K t = MoebiusAlgebra.toPi K L x t • moebiusDelta K t := by
  have : Finite L := Set.finite_univ_iff.1 (Set.Iic_top (α := L) ▸ Set.finite_Iic ⊤)
  apply (MoebiusAlgebra.toPi_bijective K L).injective
  rw [map_mul, map_smul, MoebiusAlgebra.toPi_moebiusDelta, ← Pi.single_mul_right, mul_one,
    Pi.smul_single_one]

end Idempotents

end TauCeti
