/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Fiber
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace

/-!
# Multiplication by an integer invertible on the base is an isogeny

Let `A` be a commutative abelian scheme over an arbitrary scheme `S` and `n` an integer. If at
every point `s` of `S` either `n` is nonzero in the residue field `κ(s)` or the fibre `A_s` has
dimension zero, then multiplication by `n` is an isogeny of abelian schemes: a finite, flat and
surjective homomorphism. In particular this holds when `n` is invertible on `S`.

The proof reduces to the fibres. Being an isogeny is tested on the base changes to the residue
fields of `S`
(`TauCeti.AlgebraicGeometry.AbelianScheme.isIsogeny_iff_forall_baseChange_fromSpecResidueField`),
and base change carries `[n]` to `[n]`. Over the field `κ(s)`, multiplication by `n` is an isogeny
of abelian varieties when `n` is nonzero in `κ(s)`, because its differential is injective
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy_of_ne_zero`), and it is the identity
on a fibre of dimension zero. No Noetherian, reducedness or connectedness hypothesis on `S` is
needed.

Multiplication by an integer divisible by a residue characteristic, on a positive-dimensional
fibre, is not covered here: over a field its proof goes through the theorem of the cube.

Commutativity of `A` is an explicit `IsCommMonObj` hypothesis, as in
`TauCeti.AlgebraicGeometry.AbelianScheme.mulBy`: the results are conditional on commutativity of
abelian schemes over a general base (roadmap item A1.2(2), the instance
`AbelianScheme.isCommMonObj`), and the binder is to be dropped once that instance is available.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.isIsogeny_mulBy`: `[n]` is an isogeny when `n` is
  nonzero in every residue field over which the fibre is positive-dimensional.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIsogeny_mulBy_of_isUnit`: `[n]` is an isogeny when
  `n` is invertible in the global sections of `S`.

## References

* J. S. Milne, *Abelian Varieties* (2022), Proposition 20.7.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver]

/-- **Multiplication by `n` is an isogeny away from the residue characteristics dividing `n`.**
If at every point `s` of `S` either `n` is nonzero in the residue field `κ(s)` or the fibre of `A`
over `s` has dimension zero, then `[n] : A ⟶ A` is finite, flat and surjective. -/
theorem isIsogeny_mulBy {n : ℤ}
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0) :
    IsIsogeny (A.mulBy n) := by
  rw [isIsogeny_iff_forall_baseChange_fromSpecResidueField]
  intro s
  rw [baseChangeFunctor_map_mulBy]
  rcases hn s with h | h
  · -- Over the field `κ(s)` this is multiplication by `n` on an abelian variety. The base
    -- `Spec κ(s)` is the `Spec (.of K)` of `toAbelianVarietyFunctor_map_mulBy`, with `K = κ(s)`,
    -- only up to unfolding `Scheme.residueField`, so `rw` cannot match that lemma here and the
    -- identification is applied as a term.
    exact (isIsogeny_toAbelianVarietyFunctor_map_iff _).mp <|
      (congrArg AbelianVariety.IsIsogeny (toAbelianVarietyFunctor_map_mulBy _ n)).mpr
        (AbelianVariety.isIsogeny_mulBy_of_ne_zero _ h)
  · -- The fibre over `s` has relative dimension zero, where `[n]` is the identity.
    rw [mulBy_eq_id_of_relativeDimension_eq_zero _ fun t ↦ by
      rw [relativeDimension_baseChange, S.fromSpecResidueField_apply, h]]
    exact isIsogeny_id _

/-- **Multiplication by an integer invertible on the base is an isogeny.** If `n` is a unit in
the ring of global functions of `S`, then `[n] : A ⟶ A` is finite, flat and surjective. -/
theorem isIsogeny_mulBy_of_isUnit {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    IsIsogeny (A.mulBy n) :=
  A.isIsogeny_mulBy fun s ↦ .inl <| by
    simpa only [map_intCast] using (hn.map (S.evaluation ⊤ s trivial).hom).ne_zero

end TauCeti.AlgebraicGeometry.AbelianScheme
