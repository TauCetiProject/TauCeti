/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.LinearAlgebra.Trace.Nilpotent
import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.LinearAlgebra.Trace.Basic
import Mathlib.Algebra.Lie.Engel

/-!
# Identities for the trace form of a Lie module

Let `M` be a representation of a Lie algebra `L` over a commutative ring `R`. Its trace form
`B = LieModule.traceForm R L M` is symmetric and invariant, `B ⁅a, b⁆ c = B a ⁅b, c⁆`. Together
with the Leibniz rule those two properties give an identity in four elements,

```text
B ⁅a, b⁆ ⁅c, d⁆ + B ⁅b, c⁆ ⁅a, d⁆ + B ⁅c, a⁆ ⁅b, d⁆ = 0,
```

which is the Jacobi identity rewritten so that each summand pairs two brackets against each other
rather than iterating them. No hypothesis at all is needed on the four elements: this is a
consequence of invariance and symmetry, and it holds in every Lie algebra.

Its purpose is downstream: when `a`, `b`, `c`, `d` are root vectors of a split semisimple Lie
algebra and `B` is the Killing form, each summand evaluates to a product of two structure
constants weighted by the Killing pairing of an opposite pair of root vectors, and the identity
becomes the four-term relation between the structure constants. Grouping the brackets in pairs is
exactly what makes that evaluation possible, since a summand with an iterated bracket would mix
root spaces of three different roots.

A second, unrelated identity is collected here: over a reduced ring the trace form kills a pair
that brackets to zero as soon as one of the two acts nilpotently, because the composite of the two
actions is then nilpotent and a nilpotent scalar in a reduced ring is zero. Specialized to the
adjoint representation this says that an ad-nilpotent element is Killing-orthogonal to its own
centraliser. Over a field of characteristic zero the same holds when `x` only kills `y` twice,
`⁅x, ⁅x, y⁆⁆ = 0`: then `x` acts by an endomorphism commuting with the commutator of the two
actions, and `LinearMap.trace_mul_eq_zero_of_isNilpotent_of_lie_lie_eq_zero` applies. Nor is any
bracket condition needed when `x` lies in an ideal acting nilpotently: such an ideal is orthogonal
to the whole Lie algebra.

A representation with a nonzero trace form has a finite basis, because on a module with no finite
basis every trace vanishes. This is what makes a Lie algebra with nondegenerate Killing form finite
and free over the base ring.

Finally, the trace of the action of a commutator vanishes on every representation, so every element
of a perfect Lie subalgebra `L` of `𝔤𝔩(V)` has trace zero on each `L`-submodule of `V`.

## Main results

* `TauCeti.traceForm_lie_lie_cyclic_eq_zero`: the four-element cyclic identity above.
* `TauCeti.exists_basis_of_traceForm_ne_zero`: a representation with a nonzero trace form has a
  finite basis.
* `TauCeti.traceForm_eq_zero_of_isNilpotent_of_lie_eq_zero`: elements bracketing to zero, one of
  them acting nilpotently, are orthogonal for the trace form.
* `TauCeti.traceForm_eq_zero_of_isNilpotent_of_lie_lie_eq_zero`: in characteristic zero, the same
  for `x` acting nilpotently and `⁅x, ⁅x, y⁆⁆ = 0`.
* `LieIdeal.traceForm_eq_zero_of_mem_of_isNilpotent`: an ideal acting nilpotently is orthogonal to
  the whole Lie algebra.
* `LieIdeal.traceForm_map_eq_zero_of_forall_isNilpotent`: the same for the images of an ideal and of
  the whole Lie algebra under a homomorphism, if the image of the ideal acts by nilpotent
  endomorphisms.
* `LieSubalgebra.trace_restrict_eq_zero_of_mem`: an element of a perfect Lie subalgebra of `𝔤𝔩(V)`
  has trace zero on each of its submodules.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §4.1.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §25.1.
-/

public section

namespace TauCeti

open LieModule

section Cyclic

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- **The four-element cyclic identity for an invariant trace form.** Pairing the three ways of
splitting `a`, `b`, `c`, `d` into two brackets, with `d` always in the second, gives zero. -/
theorem traceForm_lie_lie_cyclic_eq_zero (a b c d : L) :
    traceForm R L M ⁅a, b⁆ ⁅c, d⁆ + traceForm R L M ⁅b, c⁆ ⁅a, d⁆ +
      traceForm R L M ⁅c, a⁆ ⁅b, d⁆ = 0 := by
  have h₁ : traceForm R L M ⁅a, b⁆ ⁅c, d⁆ = traceForm R L M a ⁅b, ⁅c, d⁆⁆ :=
    traceForm_apply_lie_apply R L M a b ⁅c, d⁆
  have h₂ : traceForm R L M ⁅b, c⁆ ⁅a, d⁆ = traceForm R L M a ⁅d, ⁅b, c⁆⁆ := by
    rw [traceForm_comm R L M ⁅b, c⁆ ⁅a, d⁆, traceForm_apply_lie_apply]
  have h₃ : traceForm R L M ⁅c, a⁆ ⁅b, d⁆ = -traceForm R L M a ⁅c, ⁅b, d⁆⁆ := by
    rw [← lie_skew c a, map_neg, LinearMap.neg_apply, traceForm_apply_lie_apply]
  have hleib : ⁅b, ⁅c, d⁆⁆ + ⁅d, ⁅b, c⁆⁆ - ⁅c, ⁅b, d⁆⁆ = (0 : L) := by
    rw [leibniz_lie b c d, ← lie_skew d ⁅b, c⁆]
    abel
  have hmap := congrArg (traceForm R L M a) hleib
  rw [map_sub, map_add, map_zero] at hmap
  rw [h₁, h₂, h₃]
  linear_combination hmap

end Cyclic

/-- A representation whose trace form is not zero has a finite basis: without one every trace
vanishes, so the trace form would be zero. -/
theorem exists_basis_of_traceForm_ne_zero {R L M : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (h : traceForm R L M ≠ 0) : ∃ s : Finset M, Nonempty (Module.Basis s R M) := by
  by_contra hb
  exact h <| LinearMap.ext₂ fun x y ↦ by
    simp [traceForm_apply_apply, LinearMap.trace_eq_zero_of_not_exists_basis hb]

section Nilpotent

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L M : Type*} [CommRing R] [IsReduced R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- **An element acting nilpotently is orthogonal, for the trace form of any representation, to
everything it brackets to zero with.**  The trace form pairs `x` and `y` by the trace of the
composite of their actions; bracketing to zero in `L` makes those actions commute, since
`toEnd R L M` is a morphism of Lie rings, and the trace of a composite with a commuting nilpotent
factor vanishes over a reduced ring. -/
theorem traceForm_eq_zero_of_isNilpotent_of_lie_eq_zero {x y : L}
    (hx : IsNilpotent (toEnd R L M x)) (hxy : ⁅x, y⁆ = 0) :
    traceForm R L M x y = 0 := by
  have hcomm : Commute (toEnd R L M y) (toEnd R L M x) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, ← lie_skew y x, hxy, neg_zero, map_zero]
  rw [traceForm_comm, traceForm_apply_apply,
    LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent 0 hcomm (by simpa using hx), zero_mul]

/-- **An element acting nilpotently is orthogonal, for the trace form of any representation in
characteristic zero, to everything it brackets to zero twice.** If `⁅x, ⁅x, y⁆⁆ = 0`, the action
of `x` commutes with the commutator of the actions of `x` and `y`, so the trace of their composite
vanishes by `LinearMap.trace_mul_eq_zero_of_isNilpotent_of_lie_lie_eq_zero`. On a representation
that is not finite over `K` the trace is the junk value `0`. -/
theorem traceForm_eq_zero_of_isNilpotent_of_lie_lie_eq_zero {K : Type*} [Field K] [CharZero K]
    [LieAlgebra K L] [Module K M] [LieModule K L M] {x y : L}
    (hx : IsNilpotent (toEnd K L M x)) (hxy : ⁅x, ⁅x, y⁆⁆ = 0) :
    traceForm K L M x y = 0 := by
  rw [traceForm_apply_apply]
  by_cases hM : Module.Finite K M
  · exact LinearMap.trace_mul_eq_zero_of_isNilpotent_of_lie_lie_eq_zero hx <| by
      rw [← LieHom.map_lie, ← LieHom.map_lie, hxy, map_zero]
  · simp [LinearMap.trace_eq_zero_of_not_finite hM]

/-- **An ideal acting nilpotently on a representation is orthogonal, for its trace form, to the
whole Lie algebra.** The composite of the actions of `x ∈ I` and of any `y` lowers the lower
central series of `M` as an `I`-module, so it is nilpotent. Mathlib's
`LieModule.traceForm_eq_zero_of_isNilpotent` is the case `I = ⊤`. -/
theorem _root_.LieIdeal.traceForm_eq_zero_of_mem_of_isNilpotent (I : LieIdeal R L)
    [LieModule.IsNilpotent I M] {x : L} (hx : x ∈ I) (y : L) : traceForm R L M x y = 0 := by
  obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent R I M
  rw [traceForm_apply_apply, ← isNilpotent_iff_eq_zero]
  refine LinearMap.isNilpotent_trace_of_isNilpotent ⟨n, LinearMap.ext fun m ↦ ?_⟩
  have hm := I.pow_toEnd_mul_toEnd_apply_mem_lcs hx y n m
  rwa [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_lcs_eq, hn, LieSubmodule.bot_toSubmodule,
    Submodule.mem_bot] at hm

/-- **The image of an ideal acting by nilpotent endomorphisms is orthogonal to the image of the
whole Lie algebra.** Let `φ : L' → L` be a homomorphism of Lie algebras and `I` an ideal of `L'`
such that `φ z` acts nilpotently on the representation `M` of `L` for every `z ∈ I`. Then `φ x` and
`φ y` are orthogonal for the trace form of `M` for all `x ∈ I` and `y ∈ L'`, because `I` acts
nilpotently on `M` by Engel's theorem. -/
theorem _root_.LieIdeal.traceForm_map_eq_zero_of_forall_isNilpotent {L' : Type*} [LieRing L']
    [LieAlgebra R L'] [IsNoetherian R M] (I : LieIdeal R L') (φ : L' →ₗ⁅R⁆ L)
    (hI : ∀ z ∈ I, IsNilpotent (toEnd R L M (φ z))) {x : L'} (hx : x ∈ I) (y : L') :
    traceForm R L M (φ x) (φ y) = 0 := by
  let _ : LieRingModule L' M := LieRingModule.compLieHom M φ
  let _ : LieModule R L' M := LieModule.compLieHom M φ
  have htoEnd (z : L') : toEnd R L' M z = toEnd R L M (φ z) :=
    LinearMap.ext fun m ↦ by
      rw [toEnd_apply_apply, LieRingModule.compLieHom_apply, toEnd_apply_apply]
  have : LieModule.IsNilpotent I M := by
    rw [LieModule.isNilpotent_iff_forall' (R := R)]
    intro z
    have hz : toEnd R I M z = toEnd R L' M z :=
      LinearMap.ext fun m ↦ by
        rw [toEnd_apply_apply, LieIdeal.coe_bracket_of_module, toEnd_apply_apply]
    rw [hz, htoEnd]
    exact hI z z.property
  have h := I.traceForm_eq_zero_of_mem_of_isNilpotent (M := M) hx y
  rwa [traceForm_apply_apply, htoEnd, htoEnd, ← traceForm_apply_apply] at h

end Nilpotent

end TauCeti

section EndSubalgebra

open LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every element of a perfect Lie subalgebra `L` of `𝔤𝔩(V)` has trace zero on each `L`-submodule
of `V`. This applies in particular when `L` has nondegenerate Killing form, by
`TauCeti.derivedSeries_one_eq_top_of_isKilling`. -/
theorem LieSubalgebra.trace_restrict_eq_zero_of_mem {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (L : LieSubalgebra K (Module.End K V)) (hL : LieAlgebra.derivedSeries K L 1 = ⊤)
    {z : Module.End K V} (hz : z ∈ L) (W : LieSubmodule K L V) :
    LinearMap.trace K W (z.restrict (L.apply_mem_of_mem hz W)) = 0 := by
  -- The restriction of `z` to `W` is, by definition, the action of `z` on the Lie module `W`.
  have hzW : z.restrict (L.apply_mem_of_mem hz W) = toEnd K L W ⟨z, hz⟩ := rfl
  rw [hzW]
  refine trace_toEnd_eq_zero_of_mem_lcs K L W le_rfl
    (derivedSeries_le_lowerCentralSeries K L 1 ?_)
  rw [hL]
  exact LieSubmodule.mem_top _

end EndSubalgebra
