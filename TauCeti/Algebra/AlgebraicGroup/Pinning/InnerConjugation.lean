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
computes how automorphisms of `G` which preserve the torus and the Borel subgroup transport `P`.

Conjugation by a rational point `s` of the torus fixes the torus pointwise, preserves the Borel
subgroup and multiplies the root vector at a simple root `α` by `α(s)`. In general, let `σ`
act on the characters by `φ` and multiply the root vectors by `c`, that is,
`P.comapOfIso σ = (P.reindex φ).rescale c`. Then the lattice action and the multipliers of a
composite are given by those of its factors.

The main example is the Chevalley involution with its inner sign. Let `θ` be a pinned automorphism
with lattice action `φ`, that is, `P.comapOfIso θ = P.reindex φ`; for the Chevalley involution, `φ`
is `χ ↦ -w₀ χ`. Let `s` be a rational point of the torus with `α(s) = -1` for every simple root `α`.
Then the composite `Ad(s) ∘ θ` acts on the torus and on the Borel subgroup as `θ` does, and it sends
each simple root vector to the *negative* of the simple root vector with the index given by `φ`.

Coordinate rings are contravariant: for automorphisms `δ` and `θ` of `H`, the automorphism of `G`
with coordinate map `δ ≪≫ θ` is `δ ∘ θ`.

## Main results

* `TauCeti.Pinning.comapOfIso_innerConjugationIso`: conjugation by a torus point rescales a
  pinning by the values of the characters at that point.
* `TauCeti.Pinning.comapOfIso_trans_eq_rescale_reindex`: the lattice action and the multipliers of
  a composite automorphism.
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
      rw [BialgHom.mapDomain_apply]
      exact (congrArg s.ofConv hx').trans (map_zero _)
  · rw [comapOfIso_rootVector, rescale_rootVector, Units.smul_def,
      DiagonalizableGroup.charOfPoint_apply_coe,
      CommHopfAlgCat.innerConjugationIso_hom_hom]
    exact Derivation.dualCotangentMap_pointConjugationBialgEquiv_of_mem_adjointWeightSpace
      P.torus.coordinateMap.hom s
      (P.rootVector_mem ⟨α, (P.isSimpleRoot_rescale_iff _ α).mp hα⟩)

variable {P} {φ ψ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} {σ τ θ : H ≅ H}

/-! ### Lattice action and multipliers of a composite -/

/-- **Composition of automorphisms which preserve the torus and the Borel subgroup.** If `σ` has
lattice action `φ` and multipliers `c`, and `τ` has lattice action `ψ` and multipliers `d`, then the
composite has lattice action `ψ.trans φ` and multipliers `(d ∘ φ.symm) * c`. -/
theorem comapOfIso_trans_eq_rescale_reindex {c d : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ}
    (hσ : P.comapOfIso σ = (P.reindex φ).rescale c)
    (hτ : P.comapOfIso τ = (P.reindex ψ).rescale d) :
    P.comapOfIso (τ ≪≫ σ) = (P.reindex (ψ.trans φ)).rescale (d ∘ φ.symm * c) := by
  -- Transport along `τ` commutes with reindexing and with rescaling.
  have h : ((P.reindex φ).rescale c).comapOfIso τ = ((P.comapOfIso τ).reindex φ).rescale c := by
    rw [comapOfIso_rescale, comapOfIso_reindex]
  rw [← comapOfIso_comapOfIso, hσ, h, hτ]
  rw [reindex_rescale, reindex_reindex, rescale_rescale]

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
`Ad(s) ∘ θ` has lattice action `φ` and multiplies every simple root vector by `u`. For `u = -1` and
the Chevalley involution `θ`, this is the Chevalley involution with its inner sign. -/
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
