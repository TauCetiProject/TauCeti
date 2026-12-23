/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Conjugation

/-!
# Pinnings and conjugation by points of the torus

Let `P` be a pinning of a split reductive group `G = Spec H` over a connected base. This file
computes how conjugation by a point of the torus, and its composite with a pinned automorphism,
transport `P`.

Conjugation by a rational point `s` of the torus fixes the torus pointwise, preserves the Borel
subgroup and multiplies the root vector at a simple root `α` by `α(s)`. In general, say that `σ`
has lattice action `φ` and multipliers `c` when `P.comapOfIso σ = (P.reindex φ).rescale c`: then
`σ` acts on the characters by `φ`, and it sends the root vector at a simple root `α` to `c α` times
the root vector at `φ.symm α`. The lattice action and the multipliers of a composite are given by
those of its factors
(`TauCeti.Pinning.comapOfIso_trans_eq_rescale_reindex` in
`TauCeti/Algebra/AlgebraicGroup/Pinning/Reindex.lean`).

The main example is the Chevalley involution with its inner sign. Let `θ` be a pinned automorphism
with lattice action `φ`, that is, `P.comapOfIso θ = P.reindex φ`; for the Chevalley involution, `φ`
is `χ ↦ -w₀ χ`. Let `s` be a rational point of the torus with `α(s) = -1` for every simple root `α`.
Then the composite `Ad(s) ∘ θ` acts on the torus and on the Borel subgroup as `θ` does, and it sends
the simple root vector at `α` to the *negative* of the simple root vector at `φ.symm α`.

In general, the inner sign is conjugation by a point of the adjoint torus. Such a point need not
lift to a rational point of the torus of `G`. The results here cover only the case where it lifts.

Coordinate rings are contravariant: for automorphisms `δ` and `θ` of `H`, the automorphism of `G`
with coordinate map `δ ≪≫ θ` is `δ ∘ θ`.

## Main results

* `TauCeti.Pinning.comapOfIso_innerConjugationIso`: conjugation by a torus point rescales a
  pinning by the values of the characters at that point.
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
  [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)] {r : ℕ} (P : Pinning R H r)

/-! ### Conjugation by points of the torus -/

/-- **Conjugation by a rational point `s` of the torus rescales a pinning** by the values `α(s)` of
the characters: the torus is fixed pointwise, the Borel subgroup is preserved, and the root vector
at a simple root `α` is multiplied by `α(s)`. -/
theorem comapOfIso_innerConjugationIso
    (s : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R)) :
    P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom s)) =
      P.rescale fun α ↦ DiagonalizableGroup.charOfPoint s.ofConv (Multiplicative.ofAdd α) := by
  refine ext_rootVector (SplitMaximalTorus.ext ?_) ?_ fun α _ hα ↦ ?_
  · rw [comapOfIso_torus, rescale_torus, SplitMaximalTorus.comapOfIso_coordinateMap]
    apply CommHopfAlgCat.hom_ext
    apply BialgHom.coe_toAlgHom_injective
    rw [CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom,
      CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
    exact BialgHom.comp_pointConjugationAlgHom_mapDomain_of_isCocomm _ s
  · rw [comapOfIso_borel, rescale_borel]
    refine Eq.trans ?_ (HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup
      P.borel (g := BialgHom.mapDomain P.torus.coordinateMap.hom s) ?_)
    · simp only [HopfIdeal.conjugate_eq_comapOfSurjective,
        CommHopfAlgCat.innerConjugationIso_hom_hom]
    · -- A function vanishing on the Borel subgroup vanishes on the torus, hence at `s`.
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      have hx' := (P.torus.mem_definingIdeal x).mp (P.borel_le_torus hx)
      rw [BialgHom.mapDomain_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
        BialgHom.coe_toAlgHom, hx', map_zero]
  · rw [comapOfIso_rootVector, rescale_rootVector, Units.smul_def,
      DiagonalizableGroup.charOfPoint_apply_coe,
      CommHopfAlgCat.innerConjugationIso_hom_hom]
    exact Derivation.dualCotangentMap_pointConjugationBialgEquiv_of_mem_adjointWeightSpace
      P.torus.coordinateMap.hom s
      (P.rootVector_mem ⟨α, (P.isSimpleRoot_rescale_iff _ α).mp hα⟩)

variable {P} {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} {θ : H ≅ H}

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
