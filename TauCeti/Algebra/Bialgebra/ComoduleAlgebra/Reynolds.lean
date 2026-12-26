/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds

/-!
# The Reynolds operator of a comodule algebra

Let `H` be a linearly reductive bialgebra over a field `k` and let `A` be an `H`-comodule algebra:
for commutative `H` and `A`, an affine scheme `Spec A` with an action of the linearly reductive
group `Spec H`. The Reynolds operator `A → A` of
`TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds` projects `A` onto its subalgebra
of invariants `A^{co H}`.

It is linear over the invariants: `R(a b) = a R(b)` for an invariant `a`. This is the property
used to pass from `A` to its invariants, for instance in Hilbert's proof that the invariants are
finitely generated. It gives the Reynolds identity `R(R(a) b) = R(a) R(b)`.

It is not multiplicative. On the group algebra `k[G]` of a group with an element `g ≠ 1`, the
Reynolds operator takes the coefficient at the identity, so it sends `g · g⁻¹ = 1` to `1`, and the
product of the images of `g` and `g⁻¹` is `0`. For `G = ℤ` this is the multiplicative group acting
on `k[x, x⁻¹]` by weights.

## Main declarations

* `TauCeti.Coalgebra.IsLinearlyReductive.reynoldsCoinvariants`: the Reynolds operator as an
  `A^{co H}`-linear retraction of `A` onto `A^{co H}`.
* `TauCeti.Coalgebra.IsLinearlyReductive.reynolds_mul_of_mem_coinvariants`: the Reynolds operator
  of a comodule algebra is linear over the invariants.
* `TauCeti.Coalgebra.IsLinearlyReductive.reynolds_reynolds_mul`: the Reynolds identity.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_reynolds_mul_ne_monoidAlgebra`: the Reynolds
  operator of the group algebra of a nontrivial group is not multiplicative.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.l.
* S. Mukai, *An Introduction to Invariants and Moduli*, Cambridge University Press (2003), §4.3.
-/

public section

namespace TauCeti.Coalgebra.IsLinearlyReductive

open Comodule ComoduleAlgebra

universe u v w

section ComoduleAlgebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
  (hH : IsLinearlyReductive.{u, v, u} k H)
  {A : Type w} [Semiring A] [Algebra k A] [ComoduleAlgebra k H A]

/-- **The Reynolds operator is linear over the invariants**: `R(a b) = a R(b)` for an invariant
element `a` of a comodule algebra. -/
theorem reynolds_mul_of_mem_coinvariants {a : A} (ha : a ∈ coinvariants k H A) (b : A) :
    hH.reynolds A (a * b) = a * hH.reynolds A b := by
  simpa only [mulLeftHom_apply] using (hH.map_reynolds (mulLeftHom a ha) b).symm

/-- The Reynolds operator of a comodule algebra takes values in the invariants. -/
theorem reynolds_mem_coinvariants (a : A) : hH.reynolds A a ∈ coinvariants k H A :=
  mem_coinvariants.mpr (hH.coact_reynolds a)

/-- The Reynolds operator of a comodule algebra fixes the invariants. -/
theorem reynolds_apply_of_mem_coinvariants {a : A} (ha : a ∈ coinvariants k H A) :
    hH.reynolds A a = a :=
  hH.reynolds_apply_of_mem_fixedSubcomodule (mem_fixedSubcomodule.mpr (mem_coinvariants.mp ha))

/-- The Reynolds operator of a comodule algebra fixes the unit. -/
@[simp]
theorem reynolds_one : hH.reynolds A 1 = 1 :=
  hH.reynolds_apply_of_mem_coinvariants (one_mem _)

/-- **The Reynolds identity**: `R(R(a) b) = R(a) R(b)`. -/
@[simp]
theorem reynolds_reynolds_mul (a b : A) :
    hH.reynolds A (hH.reynolds A a * b) = hH.reynolds A a * hH.reynolds A b :=
  hH.reynolds_mul_of_mem_coinvariants (hH.reynolds_mem_coinvariants a) b

variable (A) in
/-- The **Reynolds retraction** of a comodule algebra `A` onto its invariants: the Reynolds operator
as a map `A → A^{co H}` that is linear over `A^{co H}`. -/
noncomputable def reynoldsCoinvariants : A →ₗ[coinvariants k H A] coinvariants k H A where
  toFun a := ⟨hH.reynolds A a, hH.reynolds_mem_coinvariants a⟩
  map_add' a b := Subtype.ext <| by simp only [AddMemClass.coe_add, map_add]
  map_smul' a b := Subtype.ext <| by
    simpa only [RingHom.id_apply, Subalgebra.smul_def, smul_eq_mul, MulMemClass.coe_mul] using
      hH.reynolds_mul_of_mem_coinvariants a.property b

/-- The Reynolds retraction has the values of the Reynolds operator. -/
@[simp]
theorem coe_reynoldsCoinvariants_apply (a : A) :
    (hH.reynoldsCoinvariants A a : A) = hH.reynolds A a := by
  simp only [reynoldsCoinvariants, LinearMap.coe_mk, AddHom.coe_mk]

/-- The Reynolds retraction is the identity on the invariants. -/
@[simp]
theorem reynoldsCoinvariants_apply_coe (a : coinvariants k H A) :
    hH.reynoldsCoinvariants A (a : A) = a :=
  Subtype.ext <| by
    rw [coe_reynoldsCoinvariants_apply, hH.reynolds_apply_of_mem_coinvariants a.property]

/-- The Reynolds retraction sends the unit to the unit. -/
@[simp]
theorem reynoldsCoinvariants_one : hH.reynoldsCoinvariants A 1 = 1 :=
  Subtype.ext <| by rw [coe_reynoldsCoinvariants_apply, reynolds_one, OneMemClass.coe_one]

end ComoduleAlgebra

/-- **The Reynolds operator is not multiplicative**: on the group algebra of a nontrivial group,
it sends `g · g⁻¹ = 1` to `1` for an element `g ≠ 1`, and the images of `g` and `g⁻¹` are zero. -/
theorem exists_reynolds_mul_ne_monoidAlgebra {k : Type u} [Field k] {G : Type v} [Group G]
    [Nontrivial G] (hG : IsLinearlyReductive.{u, max u v, u} k (MonoidAlgebra k G)) :
    ∃ a b : MonoidAlgebra k G, hG.reynolds (MonoidAlgebra k G) (a * b) ≠
      hG.reynolds (MonoidAlgebra k G) a * hG.reynolds (MonoidAlgebra k G) b := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine ⟨MonoidAlgebra.single g 1, MonoidAlgebra.single g⁻¹ 1, ?_⟩
  simp [reynolds_apply_monoidAlgebra, hg]

end TauCeti.Coalgebra.IsLinearlyReductive
