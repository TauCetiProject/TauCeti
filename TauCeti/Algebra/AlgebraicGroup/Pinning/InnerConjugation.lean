/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex

/-!
# Pinned automorphisms composed with conjugation by points of the torus

Let `P` be a pinning of a split reductive group `G = Spec H` over a connected base. Conjugation by
a rational point `s` of the torus rescales `P` by the values of the characters at `s`
(`TauCeti.Pinning.comapOfIso_innerConjugationIso`). This file computes how the composite of a
pinned automorphism and such a conjugation transports `P`.

Say that `σ` has lattice action `φ` and multipliers `c` when
`P.comapOfIso σ = (P.reindex φ).rescale c`: then `σ` acts on the characters by `φ`, and it sends
the root vector at a simple root `α` to `c α` times the root vector at `φ.symm α`. The lattice
action and the multipliers of a composite are given by those of its factors
(`TauCeti.Pinning.comapOfIso_trans_eq_rescale_reindex`).

The main example is the Chevalley involution with its inner sign. Let `θ` be a pinned automorphism
with lattice action `φ`, that is, `P.comapOfIso θ = P.reindex φ`; for the Chevalley involution, `φ`
is `χ ↦ -w₀ χ`. Let `s` be a rational point of the torus with `α(s) = -1` for every simple root `α`.
Then the composite `Ad(s) ∘ θ` acts on the torus as `θ` does and preserves the Borel subgroup, and
it sends the simple root vector at `α` to the *negative* of the simple root vector at `φ.symm α`.

In general, the inner sign is conjugation by a point of the adjoint torus. Such a point need not
lift to a rational point of the torus of `G`. The results here cover only the case where it lifts.

Coordinate rings are contravariant: if automorphisms `δ` and `θ` of `G` have coordinate maps `δ#`
and `θ#`, then `δ ∘ θ` has coordinate map `δ# ≪≫ θ#`.

## Main results

* `TauCeti.Pinning.comapOfIso_innerConjugationIso_trans`: the pinning data of a pinned automorphism
  followed by conjugation by a torus point.
* `TauCeti.Pinning.comapOfIso_innerConjugationIso_trans_of_forall_eq`: the case of a torus point at
  which all simple roots have the same value.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition VI.12.1.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace Pinning

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)] {r : ℕ}

variable {P : Pinning R H r} {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} {θ : H ≅ H}

/-! ### Conjugation after a pinned automorphism -/

/-- **A pinned automorphism followed by conjugation by a torus point.** Let `θ` be pinned with
lattice action `φ`, and let `s` be a rational point of the torus. Then `Ad(s) ∘ θ` has lattice
action `φ`, and its multiplier at `α` is the value of the character `φ.symm α` at `s`. -/
theorem comapOfIso_innerConjugationIso_trans (hθ : P.comapOfIso θ = P.reindex φ)
    (s : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R)) :
    P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom s) ≪≫ θ) =
      (P.reindex φ).rescale fun α ↦
        DiagonalizableGroup.charOfPoint s.ofConv (Multiplicative.ofAdd (φ.symm α)) := by
  have hσ : P.comapOfIso θ = (P.reindex φ).rescale 1 := by rw [hθ, rescale_one]
  have hτ : P.comapOfIso (H.innerConjugationIso
      (BialgHom.mapDomain P.torus.coordinateMap.hom s)) =
        (P.reindex (AddEquiv.refl _)).rescale fun α ↦
          DiagonalizableGroup.charOfPoint s.ofConv (Multiplicative.ofAdd α) := by
    rw [comapOfIso_innerConjugationIso, reindex_refl]
  rw [comapOfIso_trans_eq_rescale_reindex hσ hτ, mul_one, ← reindex_reindex, reindex_refl,
    Function.comp_def]

/-- **The case of equal values at the simple roots.** Let `θ` be pinned with lattice action `φ`, and
let `s` be a rational point of the torus at which every simple root has the value `u`. Then
`Ad(s) ∘ θ` has lattice action `φ` and sends the simple root vector at `α` to `u` times the simple
root vector at `φ.symm α`. For `u = -1` and the Chevalley involution `θ`, this is the Chevalley
involution with its inner sign, in the case where the inner sign, a point of the adjoint torus,
lifts to a rational point `s` of the torus of `G`. -/
theorem comapOfIso_innerConjugationIso_trans_of_forall_eq (hθ : P.comapOfIso θ = P.reindex φ)
    (s : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R)) {u : Rˣ}
    (hs : ∀ α, P.torus.IsSimpleRoot P.borel α →
      DiagonalizableGroup.charOfPoint s.ofConv (Multiplicative.ofAdd α) = u) :
    P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom s) ≪≫ θ) =
      (P.reindex φ).rescale fun _ ↦ u := by
  rw [comapOfIso_innerConjugationIso_trans hθ, rescale_eq_rescale_iff]
  exact fun α hα ↦ hs _ ((P.isSimpleRoot_reindex_iff φ α).mp hα)

end Pinning

end TauCeti
