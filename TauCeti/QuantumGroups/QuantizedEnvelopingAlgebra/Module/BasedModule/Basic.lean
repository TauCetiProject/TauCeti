/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Laurent.Regular
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BarBasis
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Operators
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic
import TauCeti.FieldTheory.RatFunc.Laurent.Regular.Infinity

/-!
# Based modules over a quantized enveloping algebra

Let `M` be a module over the quantized enveloping algebra `U` over a field `K`, integrable along a
set `J` of simple roots, with `qᵢ` generic for `i ∈ J`. Let `A` be a ring and `O` a local ring, both
with a map to `K`. A *based module* is a `K`-basis `b` of `M` with a semilinear map `ψ : M → M` such
that

* `b` with `ψ` is a bar-invariant integral basis over `A` (`IsBarBasis`): `b` consists of weight
  vectors, its `A`-span is stable under the divided powers of the `Eᵢ` and `Fᵢ`, and `ψ` fixes `b`
  and is compatible with the bar involution of `U`;
* the `O`-span of `b`, with the vectors of `b`, is a crystal basis for Lusztig's operators
  `lusztigF`, `lusztigE` at the `i ∈ J`. In particular `K` is the fraction field of `O`.

For `K = ℚ(v)`, `q = v`, `ψ` semilinear for `v ↦ v⁻¹`, `O` the ring of rational functions regular at
`v = ∞`, and `J` the set of all simple roots, these are conditions (a) to (d) of Lusztig, with
integrability in place of finite dimensionality, as in Bao and Wang. Lusztig and Bao and Wang take
`A = ℤ[v, v⁻¹]`; the ring `A = ℚ[v, v⁻¹]` gives based modules over `ℚ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule`: based modules.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.tower_top`: change of the ring `A`. A based
  module over `ℤ[v, v⁻¹]` is one over `ℚ[v, v⁻¹]`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.mono_index`: restriction to fewer simple roots.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.isCrystalBasis_univ`: the crystal basis of a
  module that is based for all simple roots, with operators indexed by the simple roots.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.eq_of_sub_mem_smul_integers_infty`: over
  `k(v)`, for `ψ` semilinear for `v ↦ v⁻¹` and a ring `A` of Laurent polynomials, the vector `b j`
  is the only `ψ`-invariant vector of the `A`-span of `b` that is congruent to `b j` modulo `v⁻¹`
  times the lattice at `v = ∞`.

That `ψ` is an involution and preserves the `A`-span is `IsBarBasis.involutive` and
`IsBarBasis.map_mem_span`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.2.
* H. Bao and W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  §2.1.
-/

public section

open Module Submodule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {M I : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- **Based modules.** Let `M` be integrable along `J`, with `qᵢ` generic for `i ∈ J`, and let `O`
be a local ring. The basis `b` with the semilinear map `ψ` makes `M` a based module if it is a
bar-invariant integral basis over `A`, and if the `O`-span of `b` with the vectors of `b` is a
crystal basis for Lusztig's operators at the `i ∈ J`; the last condition contains that `K` is the
fraction field of `O`.

Lusztig's definition is the case `K = ℚ(v)`, `q = v`, `σ : v ↦ v⁻¹`, `A = ℤ[v, v⁻¹]`, `O` the ring
of rational functions regular at `v = ∞` and `J = Set.univ`, for finite-dimensional `M`. Bao and
Wang allow all integrable `M`. -/
structure IsBasedModule {J : Set ι} (hM : IsIntegrableAlong D q M J)
    (hgen : ∀ i ∈ J, IsGenericQuantumParameter (q ^ D.symmetrizer i)) (A O : Type*)
    [CommSemiring A] [Algebra A K] [Module A M] [IsScalarTower A K M] [CommRing O] [IsLocalRing O]
    [Algebra O K] [Module O M] [IsScalarTower O K M] {σ : K →+* K} (ψ : M →ₛₗ[σ] M)
    (b : Basis I K M) : Prop extends IsBarBasis D q A ψ b where
  isCrystalBasis : IsCrystalBasis
    (fun i : J => lusztigF D q M i (hM.mono (Set.singleton_subset_iff.mpr i.property))
      (hgen i i.property))
    (fun i : J => lusztigE D q M i (hM.mono (Set.singleton_subset_iff.mpr i.property))
      (hgen i i.property))
    (weightSpace D q M) (span O (Set.range b)) (Set.range b)

namespace IsBasedModule

variable {J : Set ι} {hM : IsIntegrableAlong D q M J}
  {hgen : ∀ i ∈ J, IsGenericQuantumParameter (q ^ D.symmetrizer i)} {A O : Type*} [CommSemiring A]
  [Algebra A K] [Module A M] [IsScalarTower A K M] [CommRing O] [IsLocalRing O] [Algebra O K]
  [Module O M] [IsScalarTower O K M] {σ : K →+* K} {ψ : M →ₛₗ[σ] M} {b : Basis I K M}

/-- **Restriction to fewer simple roots.** Only the crystal basis depends on `J`. -/
theorem mono_index (h : IsBasedModule hM hgen A O ψ b) {J' : Set ι} (hJ : J' ⊆ J) :
    IsBasedModule (hM.mono hJ) (fun i hi => hgen i (hJ hi)) A O ψ b where
  __ := h.toIsBarBasis
  -- `Set.inclusion hJ i` is the same simple root as `i`, by definition.
  isCrystalBasis := h.isCrystalBasis.comp_index (Set.inclusion hJ)

/-- The crystal basis of a module that is based for all simple roots, for generic `q`, with
operators indexed by the simple roots. -/
theorem isCrystalBasis_univ (hM : IsIntegrable D q M) (hq : IsGenericQuantumParameter q)
    (h : IsBasedModule (hM.isIntegrableAlong Set.univ) (fun i _ => hq.pow (D.symmetrizer_pos i))
      A O ψ b) :
    IsCrystalBasis
      (fun i => lusztigF D q M i (hM.isIntegrableAlong {i}) (hq.pow (D.symmetrizer_pos i)))
      (fun i => lusztigE D q M i (hM.isIntegrableAlong {i}) (hq.pow (D.symmetrizer_pos i)))
      (weightSpace D q M) (span O (Set.range b)) (Set.range b) :=
  h.isCrystalBasis.comp_index fun i => ⟨i, Set.mem_univ i⟩

/-- **Change of rings.** The semiring `A` can be replaced by an `A`-algebra between `A` and `K`. For
example, a based module over `ℤ[v, v⁻¹]` is one over `ℚ[v, v⁻¹]`. -/
theorem tower_top (h : IsBasedModule hM hgen A O ψ b) (A' : Type*) [CommSemiring A'] [Algebra A A']
    [Algebra A' K] [IsScalarTower A A' K] [Module A' M] [IsScalarTower A' K M] :
    IsBasedModule hM hgen A' O ψ b where
  __ := h.toIsBarBasis.tower_top A'
  isCrystalBasis := h.isCrystalBasis

end IsBasedModule

/-! ### Uniqueness of invariant lifts over `k(v)` -/

section RatFunc

open scoped LaurentPolynomial

variable {k : Type*} [Field k] {q : RatFunc k} {M : Type*} [AddCommGroup M] [Module (RatFunc k) M]
  [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower (RatFunc k) (QuantizedEnvelopingAlgebra D q) M]

/-- **Uniqueness of invariant lifts over `k(v)`.** Let `σ : v ↦ v⁻¹`, let `A` be a ring whose image
in `k(v)` consists of Laurent polynomials, such as `ℤ[v, v⁻¹]` or `ℚ[v, v⁻¹]` for `k = ℚ`, and let
`O` be the ring of functions regular at `v = ∞`, with maximal ideal `𝔪 = v⁻¹ O`. If a vector `x` of
the `A`-span of a bar-invariant integral basis `b` is fixed by `ψ` and congruent to `b j` modulo `𝔪`
times the `O`-span of `b`, then `x = b j`. This applies to every based module over `A` and `O`.
It is a case of `Module.Basis.eq_of_map_eq_self_of_sub_mem_smul_integers_infty`, which needs only
that `ψ` fixes the basis. -/
theorem IsBarBasis.eq_of_sub_mem_smul_integers_infty {A : Type*} [CommRing A]
    [Algebra A (RatFunc k)] [Module A M] [IsScalarTower A (RatFunc k) M]
    [Module (Place.infty k).integers M] [IsScalarTower (Place.infty k).integers (RatFunc k) M]
    {ψ : M →ₛₗ[(RatFunc.branchPointAut k (Equiv.swap 0 2) : RatFunc k →+* RatFunc k)] M}
    {b : Basis I (RatFunc k) M} (h : IsBarBasis D q A ψ b)
    (hA : ∀ a : A, ∃ p : k[T;T⁻¹], laurentToRatFunc k p = algebraMap A (RatFunc k) a)
    {x : M} {j : I} (hx : x ∈ span A (Set.range b)) (hψ : ψ x = x)
    (hxj : x - b j ∈ IsLocalRing.maximalIdeal (Place.infty k).integers •
      span (Place.infty k).integers (Set.range b)) : x = b j :=
  b.eq_of_map_eq_self_of_sub_mem_smul_integers_infty h.map_basis hA hx hψ hxj

end RatFunc

end TauCeti.QuantizedEnvelopingAlgebra
