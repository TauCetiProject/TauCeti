/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.Algebra.Lie.Normalizer
public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.LinearAlgebra.Trace.Nilpotent
import Mathlib.Algebra.Lie.Engel
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Exchange

/-!
# The trace form and the trace character of a Lie module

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
actions, and `LinearMap.trace_mul_eq_zero_of_isNilpotent_of_lie_lie_eq_zero` applies.

Over a reduced ring, an ideal `I` of `L` for which `M` is a nilpotent `I`-module is orthogonal to
all of `L`: the composite of the actions of `x ∈ I` and `y ∈ L` moves each term of the chain
`M ⊇ I M ⊇ I (I M) ⊇ ⋯ ⊇ 0` of `L`-submodules into the next. If `M` is Noetherian then by Engel's
theorem it is enough that each element of `I` acts nilpotently.

A representation with a nonzero trace form has a finite basis, because on a module with no finite
basis every trace vanishes. This is what makes a Lie algebra with nondegenerate Killing form finite
and free over the base ring. Over a Noetherian ring, a Lie algebra with a nondegenerate trace form
is finite, because it acts faithfully on that representation.

If two elements of `L` act diagonally in a common basis, their trace form is the sum of the products
of the eigenvalues. For the Killing form this is the sum over a basis of weight vectors.

Finally, the trace of the action of a commutator vanishes on every representation, so every element
of a perfect Lie subalgebra `L` of `𝔤𝔩(V)` has trace zero on each `L`-submodule of `V`.
For the same reason `x ↦ tr (x | M)` is a character of `L`. In particular, the normalizer of a Lie
subalgebra `T` acts on `T` by the adjoint action, and `x ↦ tr (ad x | T)` is a character of it.

## Main definitions

* `LieModule.traceCharacter`: the character `x ↦ tr (x | M)` of `L`.
* `LieSubalgebra.normalizerTraceCharacter`: the character `x ↦ tr (ad x | T)` of the normalizer of
  `T`.

## Main results

* `TauCeti.traceForm_lie_lie_cyclic_eq_zero`: the four-element cyclic identity above.
* `TauCeti.traceForm_eq_sum_of_basis`: the trace form of two elements whose actions are diagonal in
  a common basis is the sum of the products of the eigenvalues.
* `TauCeti.exists_basis_of_traceForm_ne_zero`: a representation with a nonzero trace form has a
  finite basis.
* `TauCeti.finite_of_nondegenerate_traceForm`: over a Noetherian ring, a Lie algebra with a
  nondegenerate trace form is a finite module.
* `TauCeti.traceForm_eq_zero_of_isNilpotent_of_lie_eq_zero`: elements bracketing to zero, one of
  them acting nilpotently, are orthogonal for the trace form.
* `TauCeti.traceForm_eq_zero_of_isNilpotent_of_lie_lie_eq_zero`: in characteristic zero, the same
  for `x` acting nilpotently and `⁅x, ⁅x, y⁆⁆ = 0`.
* `TauCeti.isNilpotent_toEnd_of_mem_center_of_mem_derivedSeries`: in characteristic zero, a central
  element of `[L, L]` acts nilpotently on every finite-dimensional representation.
* `LinearMap.BilinForm.Nondegenerate.isFaithful_of_traceForm`: a representation with nondegenerate
  trace form is faithful.
* `LinearMap.BilinForm.Nondegenerate.subsingleton_of_traceForm_of_not_finite`: if that
  representation is not finitely generated, the Lie algebra is zero.
* `LinearEquiv.traceForm_apply_apply_of_forall_lie_eq`: transport of the trace form along a map of
  Lie algebras implemented by an isomorphism of the representations.
* `TauCeti.traceForm_eq_zero_of_mem_lieIdeal_of_isNilpotent`: over a reduced ring, an ideal `I` is
  orthogonal to the whole Lie algebra if the representation is a nilpotent `I`-module.
* `TauCeti.traceForm_eq_zero_of_forall_isNilpotent_of_mem_lieIdeal`: the same for an ideal whose
  elements act nilpotently on a Noetherian representation.
* `LieSubalgebra.trace_restrict_eq_zero_of_mem`: an element of a perfect Lie subalgebra of `𝔤𝔩(V)`
  has trace zero on each of its submodules.
* `LieSubalgebra.normalizerTraceCharacter_apply_lieEquiv`: the trace character of the normalizer is
  compatible with equivalences of Lie algebras.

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

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Over a Noetherian ring, a Lie algebra with a representation whose trace form is nondegenerate is
a finite module. -/
theorem finite_of_nondegenerate_traceForm {R L M : Type*} [CommRing R] [IsNoetherianRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (h : (traceForm R L M).Nondegenerate) : Module.Finite R L := by
  cases subsingleton_or_nontrivial L
  · infer_instance
  obtain ⟨s, ⟨b⟩⟩ := exists_basis_of_traceForm_ne_zero h.ne_zero
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  -- The Lie algebra acts faithfully.
  refine .of_injective (toEnd R L M).toLinearMap <|
    (injective_iff_map_eq_zero _).2 fun y hy ↦ h.1 y fun z ↦ ?_
  rw [LieHom.coe_toLinearMap] at hy
  rw [traceForm_apply_apply, hy, LinearMap.zero_comp, map_zero]

/-- If the actions of `x` and `y` on a representation are both diagonal in a basis `b`, with
eigenvalues `β k` and `γ k`, then the trace form of `x` and `y` is `∑ k, β k * γ k`. -/
theorem traceForm_eq_sum_of_basis {R L M κ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] [Fintype κ]
    (b : Module.Basis κ R M) {x y : L} {β γ : κ → R} (hx : ∀ k, ⁅x, b k⁆ = β k • b k)
    (hy : ∀ k, ⁅y, b k⁆ = γ k • b k) : traceForm R L M x y = ∑ k, β k * γ k := by
  classical
  rw [traceForm_apply_apply, LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [LinearMap.toMatrix_apply, hx, hy, mul_comm]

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
  have hcomm := (LieModule.commute_toEnd_of_lie_eq_zero (R := R) M hxy).symm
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

/-- Over a field of characteristic zero, a central element of the derived ideal acts nilpotently in
every finite-dimensional representation. -/
theorem isNilpotent_toEnd_of_mem_center_of_mem_derivedSeries {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [FiniteDimensional K V] {z : L} (hz : z ∈ LieAlgebra.center K L)
    (hzD : z ∈ LieAlgebra.derivedSeries K L 1) : IsNilpotent (toEnd K L V z) := by
  refine LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero.2 fun k hk ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  have hc (a : L) : Commute (toEnd K L V z ^ k) (toEnd K L V a) :=
    (commute_toEnd_of_mem_center_left V hz a).pow_left k
  -- `w ↦ tr(z ^ k w)` is a linear form which vanishes on brackets
  let f : L →ₗ[K] K := LinearMap.trace K V ∘ₗ LinearMap.mulLeft K (toEnd K L V z ^ k) ∘ₗ
    (toEnd K L V : L →ₗ[K] Module.End K V)
  have hf := LieAlgebra.derivedSeries_one_le_ker f fun a b ↦ by
    simp only [f, LinearMap.comp_apply, LieHom.coe_toLinearMap, LinearMap.mulLeft_apply,
      LieHom.map_lie]
    rw [LinearMap.trace_mul_comm, LinearMap.trace_lie_mul_eq,
      commute_iff_lie_eq.1 (hc b).symm, mul_zero, map_zero]
  simpa [f, pow_succ] using hf hzD

omit [IsReduced R] in
/-- A representation with nondegenerate trace form is faithful. -/
theorem _root_.LinearMap.BilinForm.Nondegenerate.isFaithful_of_traceForm
    (hB : (traceForm R L M).Nondegenerate) : IsFaithful R L M where
  injective_toEnd := (injective_iff_map_eq_zero _).mpr fun x hx ↦ hB.1 x fun y ↦ by
    rw [traceForm_apply_apply, hx, LinearMap.zero_comp, map_zero]

omit [IsReduced R] in
/-- If the trace form of a representation that is not finitely generated is nondegenerate, then the
Lie algebra is zero, because the traces are zero by convention. -/
theorem _root_.LinearMap.BilinForm.Nondegenerate.subsingleton_of_traceForm_of_not_finite
    (hB : (traceForm R L M).Nondegenerate) (hM : ¬ Module.Finite R M) : Subsingleton L :=
  subsingleton_of_forall_eq 0 fun x ↦ hB.1 x fun y ↦ by
    rw [traceForm_apply_apply, LinearMap.trace_eq_zero_of_not_finite hM, LinearMap.zero_apply]

omit [IsReduced R] in
/-- **Transport of the trace form.** Let `M` and `M'` be representations of `L` and `L'`. If a map
`φ : L → L'` and a linear equivalence `g : M ≃ M'` satisfy `⁅φ x, g m⁆ = g ⁅x, m⁆`, then `φ` takes
the trace form of `M` to that of `M'`. -/
theorem _root_.LinearEquiv.traceForm_apply_apply_of_forall_lie_eq {L' M' : Type*} [LieRing L']
    [LieAlgebra R L'] [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']
    {φ : L → L'} (g : M ≃ₗ[R] M') (hg : ∀ x m, ⁅φ x, g m⁆ = g ⁅x, m⁆) (x y : L) :
    traceForm R L' M' (φ x) (φ y) = traceForm R L M x y := by
  have hc (x : L) : toEnd R L' M' (φ x) = g.conj (toEnd R L M x) :=
    LinearMap.ext fun m ↦ by simpa using hg x (g.symm m)
  rw [traceForm_apply_apply, traceForm_apply_apply, hc, hc, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj']

/-- **An ideal acting nilpotently is orthogonal to the whole Lie algebra** for the trace form of a
representation `M` over a reduced commutative ring. Here `M` is assumed to be a nilpotent module
over the ideal. -/
theorem traceForm_eq_zero_of_mem_lieIdeal_of_isNilpotent {I : LieIdeal R L}
    [LieModule.IsNilpotent I M] {x : L} (hx : x ∈ I) (y : L) : traceForm R L M x y = 0 := by
  obtain ⟨n, hn⟩ := (LieModule.isNilpotent_iff R I M).mp inferInstance
  -- The composite of the two actions moves each term of the lower central series into the next.
  have key (i : ℕ) (m : M) : ((toEnd R L M x ∘ₗ toEnd R L M y) ^ i) m ∈ I.lcs M i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', LieIdeal.lcs_succ, mul_apply_eq_comp, LinearMap.comp_apply,
        toEnd_apply_apply, toEnd_apply_apply]
      exact LieSubmodule.lie_mem_lie hx (LieSubmodule.lie_mem _ ih)
  rw [traceForm_apply_apply]
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨n, LinearMap.ext fun m ↦ ?_⟩).eq_zero
  have := key n m
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_lcs_eq, hn, LieSubmodule.mem_toSubmodule,
    LieSubmodule.mem_bot] at this
  rw [this, LinearMap.zero_apply]

/-- An ideal whose elements act nilpotently on a Noetherian representation over a reduced
commutative ring is orthogonal to the whole Lie algebra for the trace form. -/
theorem traceForm_eq_zero_of_forall_isNilpotent_of_mem_lieIdeal [IsNoetherian R M]
    {I : LieIdeal R L} (hI : ∀ x ∈ I, IsNilpotent (toEnd R L M x)) {x : L} (hx : x ∈ I) (y : L) :
    traceForm R L M x y = 0 :=
  have : LieModule.IsNilpotent I M :=
    -- By definition, an element of `I` acts on `M` as the underlying element of `L`.
    (isNilpotent_iff_forall' (R := R)).mpr fun z ↦ hI z z.property
  traceForm_eq_zero_of_mem_lieIdeal_of_isNilpotent hx y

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

section TraceCharacter

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The character `x ↦ tr (x | M)` of a Lie algebra `L` defined by a representation `M`. -/
noncomputable def LieModule.traceCharacter (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    LieAlgebra.LieCharacter R L :=
  { LinearMap.trace R M ∘ₗ (toEnd R L M : L →ₗ[R] Module.End R M) with
    map_lie' := fun {x y} ↦ by
      rw [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.comp_apply,
        LieHom.coe_toLinearMap, LieHom.map_lie, LinearMap.trace_lie,
        LieRing.of_associative_ring_bracket, mul_comm, sub_self] }

@[simp]
theorem LieModule.traceCharacter_apply {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] (x : L) :
    traceCharacter R L M x = LinearMap.trace R M (toEnd R L M x) :=
  (rfl)

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The character `x ↦ tr (ad x | T)` of the normalizer of a Lie subalgebra `T`. -/
noncomputable def normalizerTraceCharacter (T : LieSubalgebra R L) :
    LieAlgebra.LieCharacter R T.normalizer :=
  let W : LieSubmodule R T.normalizer L :=
    { T.toSubmodule with lie_mem := fun {x _} hm ↦ ideal_in_normalizer x.property hm }
  LieModule.traceCharacter R T.normalizer W

@[simp]
theorem normalizerTraceCharacter_apply (T : LieSubalgebra R L) (x : T.normalizer) :
    T.normalizerTraceCharacter x = LinearMap.trace R T.toSubmodule
      ((LieModule.toEnd R L L x).restrict fun _ hu ↦ ideal_in_normalizer x.property hu) := by
  rw [normalizerTraceCharacter, LieModule.traceCharacter_apply]
  -- Both sides are traces on the same space: the module in the definition has the underlying
  -- submodule `T.toSubmodule` by construction. So it suffices to compare the endomorphisms.
  refine congrArg (LinearMap.trace R T.toSubmodule) (LinearMap.ext fun u ↦ Subtype.ext ?_)
  exact (LinearMap.coe_restrict_apply (f := LieModule.toEnd R L L x) _ u).symm

/-- Let `e` be an equivalence of Lie algebras which carries `T` onto `T'`. Then the character
`tr (ad · | T')` of the normalizer of `T'` takes the same value at `e x` as `tr (ad · | T)` at
`x`. -/
theorem normalizerTraceCharacter_apply_lieEquiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') {T : LieSubalgebra R L} {T' : LieSubalgebra R L'}
    (h : T.map (e : L →ₗ⁅R⁆ L') = T') (x : T.normalizer) (hx : e x ∈ T'.normalizer) :
    T'.normalizerTraceCharacter ⟨e x, hx⟩ = T.normalizerTraceCharacter x := by
  rw [normalizerTraceCharacter_apply, normalizerTraceCharacter_apply]
  exact LinearMap.trace_restrict_eq_of_linearEquiv e.toLinearEquiv
    (congrArg toSubmodule h) (fun u ↦ e.map_lie x u) _ _

end LieSubalgebra

end TraceCharacter
