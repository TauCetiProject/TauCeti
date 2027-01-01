/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints

/-!
# Conjugating a pinning by a point of its torus

Let `P` be a pinning (`TauCeti.Pinning`) of a reductive group `G = Spec H` over a ring `R` with
connected spectrum, with torus `T`, Borel subgroup `B` and root vectors `X_α`. An `R`-point `t` of
`T` gives a point `g` of `G`, and the inner automorphism `c_g : x ↦ g x g⁻¹` transports `P` to
another pinning of `G`. This file computes it: `c_g` fixes `T` with its parametrization and fixes
`B`, and it multiplies the root vector `X_α` by the value `α(t)` of the simple root `α` at `t`. In
other words the transported pinning is the rescaling (`TauCeti.Pinning.rescale`) of `P` by the
family of units `χ ↦ χ(t)`:

`P.comapOfIso c_g = P.rescale (χ ↦ χ(t))`.

There is no inverse in the exponent. The transport `P.comapOfIso e` applies the differential of the
group morphism with coordinate map `e` to the root vectors; the coordinate map of `c_g` is
`CommHopfAlgCat.innerConjugationIso H g`, its differential is the adjoint action `Ad g`, and `Ad g`
is multiplication by `α(t)` on the root space of `α`.

Consequently `c_g` fixes `P` exactly when every simple root is trivial at `t`. Every pinning with
torus `T` and Borel subgroup `B` is a rescaling of `P` (`TauCeti.Pinning.exists_rescale_eq`), and it
is the transport of `P` along `c_g` exactly when its units at the simple roots are the values of the
simple roots at `t`.

The point `t` is an algebra map out of the coordinate ring of the split torus, `g` is
`BialgHom.mapDomain P.torus.coordinateMap.hom t`, and `χ(t)` is
`TauCeti.DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd χ)`.

### Composites with pinned automorphisms

The file also computes how the composite of a pinned automorphism and such a conjugation
transports `P`.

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

## Main declarations

* `TauCeti.Pinning.comapOfIso_innerConjugationIso_borel`: conjugation by a rational point of the
  group conjugates the Borel subgroup.
* `TauCeti.Pinning.comapOfIso_innerConjugationIso_mapDomain_borel`: conjugation by a point of the
  torus fixes the Borel subgroup. That it fixes the torus is
  `TauCeti.SplitMaximalTorus.comapOfIso_innerConjugationIso`.
* `TauCeti.Pinning.comapOfIso_innerConjugationIso`: conjugation by `t` is rescaling by `χ ↦ χ(t)`.
* `TauCeti.Pinning.comapOfIso_innerConjugationIso_eq_self_iff`: conjugation by `t` fixes the pinning
  exactly when `α(t) = 1` for every simple root `α`.
* `TauCeti.Pinning.rescale_eq_comapOfIso_innerConjugationIso_iff`: a rescaling by a family `c` is
  conjugation by `t` exactly when `α(t) = c α` for every simple root `α`.
* `TauCeti.Pinning.comapOfIso_innerConjugationIso_trans`: the pinning data of a pinned automorphism
  followed by conjugation by a torus point.
* `TauCeti.Pinning.comapOfIso_innerConjugationIso_trans_of_forall_eq`: the case of a torus point at
  which all simple roots have the same value.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition VI.12.1.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1, Remark 6.1.2 and §7.1.
* SGA 3, Exposé XXIII, 1.1 (épinglages).
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Pinning

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)] {r : ℕ} (P : Pinning R H r)
  (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R))

/-- Transport of a pinning along the inner automorphism of a rational point `g` of the group
conjugates its Borel subgroup by `g`. -/
@[simp↓]
theorem comapOfIso_innerConjugationIso_borel (g : WithConv (H →ₐ[R] R)) :
    (P.comapOfIso (H.innerConjugationIso g)).borel = P.borel.conjugate g := by
  simp only [comapOfIso_borel, CommHopfAlgCat.innerConjugationIso_hom_hom,
    ← HopfIdeal.conjugate_eq_comapOfSurjective]

/-- Conjugation by a point of the torus of a pinning fixes its Borel subgroup, which contains the
torus. -/
-- The priority puts this lemma before `comapOfIso_innerConjugationIso_borel`, which also applies.
@[simp↓ high]
theorem comapOfIso_innerConjugationIso_mapDomain_borel :
    (P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t))).borel =
      P.borel := by
  rw [comapOfIso_innerConjugationIso_borel]
  exact P.torus.conjugate_mapDomain_coordinateMap_eq_self_of_le_definingIdeal t
    P.borel_le_torus

/-- **Conjugation by a point of the torus rescales a pinning.** The transport of a pinning along
conjugation by a point `t` of its torus has the same torus and the same Borel subgroup, and its root
vector at a simple root `α` is `α(t) • X_α`: it is the rescaling by the family `χ ↦ χ(t)`. -/
@[simp↓]
theorem comapOfIso_innerConjugationIso :
    P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) =
      P.rescale fun χ ↦ DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd χ) := by
  refine ext_rootVector ?_ ?_ fun α _ _ ↦ ?_
  · rw [comapOfIso_torus, rescale_torus, SplitMaximalTorus.comapOfIso_innerConjugationIso]
  · rw [comapOfIso_innerConjugationIso_mapDomain_borel, rescale_borel]
  · rw [comapOfIso_rootVector, rescale_rootVector, CommHopfAlgCat.innerConjugationIso_hom_hom,
      Derivation.dualCotangentMap_pointConjugationBialgEquiv,
      Derivation.basePointsRepresentation_mapDomain_of_mem_adjointWeightSpace _ _
        (P.rootVector_mem _)]
    -- The two sides differ only in the presentation of the character group: as the bundled
    -- `SplitTorus.characterGroup` in `P.torus.coordinateMap`, and as `Multiplicative (_ →₀ ℤ)`
    -- in the statement.
    rfl

/-- **A rescaling of a pinning is conjugation by a point `t` of the torus exactly when its units at
the simple roots are the values of the simple roots at `t`.** By
`TauCeti.Pinning.exists_rescale_eq` every pinning with the torus and the Borel subgroup of `P` is a
rescaling of `P`. -/
theorem rescale_eq_comapOfIso_innerConjugationIso_iff (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    P.rescale c =
        P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) ↔
      ∀ α, P.torus.IsSimpleRoot P.borel α →
        DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd α) = c α := by
  rw [comapOfIso_innerConjugationIso, eq_comm, rescale_eq_rescale_iff]

/-- **Conjugation by a point `t` of the torus fixes a pinning exactly when every simple root is
trivial at `t`.** -/
theorem comapOfIso_innerConjugationIso_eq_self_iff :
    P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) = P ↔
      ∀ α, P.torus.IsSimpleRoot P.borel α →
        DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd α) = 1 := by
  simpa only [rescale_one, Pi.one_apply, eq_comm (a := P)] using
    P.rescale_eq_comapOfIso_innerConjugationIso_iff t 1

end TauCeti.Pinning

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
