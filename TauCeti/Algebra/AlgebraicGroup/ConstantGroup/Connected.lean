/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Morphisms from connected affine groups to finite constant groups

Let `H` be the coordinate Hopf algebra of a connected affine group over a commutative ring
`k`, and let `G` be a finite group. Every group-scheme morphism from `Spec H` to the constant
group scheme attached to `G` is trivial. Contravariantly, every bialgebra morphism

```text
  k^G ⟶ H
```

is the composite of the counit of `k^G` and the unit of `H`.
The bialgebra statements also apply to finite monoids and affine monoid schemes.

The proof uses the characteristic functions of the elements of `G`. Their images are idempotents in
`H`, and the counit is zero on all of them except the image of the characteristic function of the
identity. If `Spec H` is connected, then `0` is the only idempotent with counit zero, so the
characteristic function of the identity maps to one, and all the others map to zero. This property
of `H` is enough for the result. The same computation shows that the induced map on points has
constant value the identity.

This is the connectedness input in the Lie--Kolchin induction. The derived subgroup first
produces finitely many weight spaces permuted by the ambient group; the result here makes the
resulting morphism to that finite permutation group trivial. In that application geometric
connectedness supplies connectedness of the coordinate ring after extension to an algebraic
closure.

## Main declarations

* `IsIdempotentElem.eq_zero_of_counit_eq_zero`: in a bialgebra with connected spectrum, `0` is the
  only idempotent with counit zero.
* `TauCeti.ConstantGroup.bialgHom_eq_unit_comp_counit`: if this holds in `H`, then every morphism
  from `Spec H` to a finite constant group is trivial.
* `TauCeti.ConstantGroup.bialgHom_eq_unit_comp_counit_of_connected`: a morphism from
  a connected affine group to a finite constant group is trivial in Hopf coordinates.
* `TauCeti.ConstantGroup.point_comp_eq_one_of_connected`: the induced map on
  algebra-valued points is constantly the identity.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.34 and Chapter 2.
* T. A. Springer, *Linear Algebraic Groups*, Theorem 6.3.1.
-/

public section

open WithConv

namespace TauCeti.ConstantGroup

universe u v w

noncomputable section

variable {k : Type u} [CommRing k]
variable {H : Type v} [CommRing H] [Bialgebra k H]
variable (G : Type w) [Monoid G] [Finite G]

/-- If the spectrum of a bialgebra is connected or empty, then `0` is its only idempotent with
counit `0`. -/
theorem _root_.IsIdempotentElem.eq_zero_of_counit_eq_zero [PreconnectedSpace (PrimeSpectrum H)]
    {e : H} (he : IsIdempotentElem e) (h0 : Coalgebra.counit (R := k) e = 0) : e = 0 := by
  rcases he.eq_zero_or_eq_one_of_preconnectedSpace with h | rfl
  · exact h
  · rw [← map_one (algebraMap k H), ← Bialgebra.counit_one (R := k) (A := H), h0, map_zero]

/-- **Homomorphisms to a finite constant group.** If `0` is the only idempotent of `H` with counit
`0`, then every homomorphism from `Spec H` to a finite constant group is trivial. This does not need
the spectrum of the base ring to be connected. -/
theorem bialgHom_eq_unit_comp_counit
    (hH : ∀ e : H, IsIdempotentElem e → Coalgebra.counit (R := k) e = 0 → e = 0)
    (f : coordinateRing k G →ₐc[k] H) :
    f = (Bialgebra.unitBialgHom k H).comp
      (Bialgebra.counitBialgHom k (coordinateRing k G)) := by
  classical
  have := Fintype.ofFinite G
  have h0 (g : G) (hg : g ≠ 1) : f (delta k G g) = 0 :=
    hH _ ((isIdempotentElem_delta k G g).map f) <| by
      rw [CoalgHomClass.counit_comp_apply, counit_apply, functionAlgEquiv_delta,
        Pi.single_eq_of_ne hg.symm]
  have h1 : f (delta k G 1) = 1 := by
    rw [← (completeOrthogonalIdempotents_map_delta k G (f : coordinateRing k G →+* H)).complete]
    exact (Finset.sum_eq_single 1 (fun g _ hg ↦ h0 g hg) (by simp)).symm
  ext x
  have h := DFunLike.congr_fun
    (ringHom_eq_of_map_delta_eq_one (ψ := (f : coordinateRing k G →+* H)) h1) x
  simpa [Bialgebra.unitBialgHom_apply, AlgHomClass.commutes f] using h

/-- **Every morphism from a connected affine group to a finite constant group is
trivial.**

In coordinate Hopf algebras, a morphism to the constant group attached to `G` is a bialgebra
homomorphism from its function algebra to `H`. It is necessarily the counit followed by the
unit. -/
theorem bialgHom_eq_unit_comp_counit_of_connected
    (_ : ConnectedSpace (PrimeSpectrum H))
    (f : coordinateRing k G →ₐc[k] H) :
    f = (Bialgebra.unitBialgHom k H).comp
      (Bialgebra.counitBialgHom k (coordinateRing k G)) :=
  bialgHom_eq_unit_comp_counit G (fun _ he ↦ he.eq_zero_of_counit_eq_zero) f

/-- A connected affine group's map to a finite constant group sends every
algebra-valued point to the identity. -/
theorem point_comp_eq_one_of_connected
    (hconnected : ConnectedSpace (PrimeSpectrum H))
    (f : coordinateRing k G →ₐc[k] H)
    {A : Type*} [CommSemiring A] [Algebra k A] (p : H →ₐ[k] A) :
    toConv (p.comp f.toAlgHom) = 1 := by
  rw [bialgHom_eq_unit_comp_counit_of_connected G hconnected f, ← ofConv_toConv p,
    ← BialgHom.mapDomain_apply, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]

end

end TauCeti.ConstantGroup
