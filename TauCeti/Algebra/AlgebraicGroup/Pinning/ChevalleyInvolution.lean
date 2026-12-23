/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Conjugation

/-!
# The Chevalley involution with its inner sign, recognized by its pinning data

Let `P` be a pinning of a split reductive group `G = Spec H` over a connected base. Let `θ` be a
pinned automorphism of `G` with lattice action `φ`, that is, `P.comapOfIso θ = P.reindex φ`. The
main example is the Chevalley involution, where `φ` is `χ ↦ -w₀ χ`. Let `δ` be the automorphism
`Ad(ρ̂(-1))`: it fixes the torus pointwise, preserves the Borel subgroup and negates every simple
root vector, that is, `P.comapOfIso δ = P.rescale (-1)`.

This file recognizes the composite `Ad(ρ̂(-1)) ∘ θ`. An automorphism `σ` is this composite exactly
when it acts on the torus and on the Borel subgroup as `θ` does and sends each simple root vector
to the *negative* of the simple root vector with the opposite index
(`TauCeti.Pinning.eq_trans_iff_comapOfIso_eq_rescale_neg_one`). If `φ` is an involution, then
`σ` is an involution. It commutes with each automorphism whose lattice action commutes with `φ` and
which multiplies all simple root vectors by the same unit. If `-1 = 1` in the base ring, then
`σ = θ`.

Here `ρ̂(-1)` is a point of the adjoint torus, and it need not lift to the torus of `G`. When it
lifts to a rational point `s`, so `α(s) = -1` for every simple root `α`, then `δ` is conjugation by
`s`. This follows from the general formula `TauCeti.Pinning.comapOfIso_innerConjugationIso`:
conjugation by a point `s` of the torus rescales the root vector at `α` by `α(s)`.

The results which compare automorphisms assume that `P` is *rigid*: only the identity automorphism
fixes `P`. This is the uniqueness part of the isomorphism theorem for pinned split reductive groups.
The computations of the transported pinnings do not need it.

Coordinate rings are contravariant: for automorphisms `δ` and `θ` of `H`, the automorphism of `G`
with coordinate map `δ ≪≫ θ` is `δ ∘ θ`.

## Main results

* `TauCeti.Pinning.comapOfIso_innerConjugationIso`: conjugation by a torus point rescales a
  pinning by the values of the characters at that point.
* `TauCeti.Pinning.comapOfIso_trans_eq_rescale_reindex`: the lattice action and the multipliers of
  a composite automorphism.
* `TauCeti.Pinning.eq_of_comapOfIso_eq`: automorphisms of a rigid pinned group are determined by
  the transported pinning.
* `TauCeti.Pinning.eq_trans_iff_comapOfIso_eq_rescale_neg_one`: the recognition theorem, and
  `TauCeti.Pinning.eq_innerConjugationIso_trans_of_comapOfIso_eq` for a sign which lifts to the
  torus.
* `TauCeti.Pinning.trans_self_eq_refl_of_comapOfIso_eq` and
  `TauCeti.Pinning.trans_comm_of_comapOfIso_eq`: involutivity and equivariance.
* `TauCeti.Pinning.eq_of_comapOfIso_eq_rescale_neg_one`: the sign disappears when `-1 = 1`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition VI.12.1.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Theorem 6.1.17.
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
    · ext x
      rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_conjugate,
        ← CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
      rfl
    · -- A function vanishing on the Borel subgroup vanishes on the torus, hence at `s`.
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      have hx' := (P.torus.mem_definingIdeal x).mp (P.borel_le_torus hx)
      rw [BialgHom.mapDomain_apply]
      exact (congrArg s.ofConv hx').trans (map_zero _)
  · rw [comapOfIso_rootVector, rescale_rootVector, Units.smul_def,
      DiagonalizableGroup.charOfPoint_apply_coe]
    have hconj (g : WithConv (H →ₐ[R] R)) : (H.innerConjugationIso g).hom.hom =
        (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom :=
      BialgHom.coe_toAlgHom_injective
        ((CommHopfAlgCat.innerConjugationIso_hom_toAlgHom H g).trans
          (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g).symm)
    rw [hconj]
    exact Derivation.dualCotangentMap_pointConjugationBialgEquiv_of_mem_adjointWeightSpace
      P.torus.coordinateMap.hom s
      (P.rootVector_mem ⟨α, (P.isSimpleRoot_rescale_iff _ α).mp hα⟩)

variable {P} {φ ψ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} {σ τ δ θ : H ≅ H}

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

/-! ### Rigidity -/

/-- **Automorphisms of a rigid pinned group are determined by the transported pinning**: if only
the identity fixes `P`, then two automorphisms which transport `P` to the same pinning are
equal. -/
theorem eq_of_comapOfIso_eq (hP : ∀ e : H ≅ H, P.comapOfIso e = P → e = Iso.refl H)
    (h : P.comapOfIso σ = P.comapOfIso τ) : σ = τ := by
  have hfix : P.comapOfIso (τ.symm ≪≫ σ) = P := by
    rw [← comapOfIso_comapOfIso, h, comapOfIso_comapOfIso, Iso.symm_self_id, comapOfIso_refl]
  rw [← Iso.refl_trans σ, ← Iso.self_symm_id τ, Iso.trans_assoc, hP _ hfix, Iso.trans_refl]

/-- **The Chevalley involution with its inner sign is recognized by its pinning data.** Let `P` be
rigid, let `θ` be pinned with lattice action `φ`, and let `δ` fix the torus and negate every simple
root vector, as `Ad(ρ̂(-1))` does. Then `σ` is `δ ∘ θ` if and only if `σ` preserves the torus with
lattice action `φ`, preserves the Borel subgroup and sends each simple root vector to the negative
of the simple root vector with the index given by `φ`. -/
theorem eq_trans_iff_comapOfIso_eq_rescale_neg_one
    (hP : ∀ e : H ≅ H, P.comapOfIso e = P → e = Iso.refl H)
    (hθ : P.comapOfIso θ = P.reindex φ) (hδ : P.comapOfIso δ = P.rescale fun _ ↦ -1) :
    σ = δ ≪≫ θ ↔ P.comapOfIso σ = (P.reindex φ).rescale fun _ ↦ -1 := by
  have h : P.comapOfIso (δ ≪≫ θ) = (P.reindex φ).rescale fun _ ↦ -1 := by
    rw [← comapOfIso_comapOfIso, hθ, comapOfIso_reindex, hδ, reindex_rescale]
    exact congrArg (P.reindex φ).rescale (funext fun _ ↦ Function.comp_apply)
  exact ⟨fun hσ ↦ hσ ▸ h, fun hσ ↦ eq_of_comapOfIso_eq hP (hσ.trans h.symm)⟩

/-- If a rational point `s` of the torus satisfies `α(s) = -1` for every simple root `α`, then the
Chevalley involution with its inner sign is `θ` followed by conjugation by `s`. -/
theorem eq_innerConjugationIso_trans_of_comapOfIso_eq
    (hP : ∀ e : H ≅ H, P.comapOfIso e = P → e = Iso.refl H)
    (hθ : P.comapOfIso θ = P.reindex φ)
    (hσ : P.comapOfIso σ = (P.reindex φ).rescale fun _ ↦ -1)
    (s : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R))
    (hs : ∀ α, P.torus.IsSimpleRoot P.borel α →
      DiagonalizableGroup.charOfPoint s.ofConv (Multiplicative.ofAdd α) = -1) :
    σ = H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom s) ≪≫ θ :=
  (eq_trans_iff_comapOfIso_eq_rescale_neg_one hP hθ
    ((P.comapOfIso_innerConjugationIso s).trans
      ((P.rescale_eq_rescale_iff _ _).mpr hs))).mpr hσ

/-- **Involutivity.** If the lattice action `φ` is an involution and `u * u = 1`, then an
automorphism of a rigid pinned group with lattice action `φ` and all multipliers equal to `u` is an
involution. The Chevalley involution is the case `u = 1`, and `u = -1` is the case with the inner
sign. -/
theorem trans_self_eq_refl_of_comapOfIso_eq
    (hP : ∀ e : H ≅ H, P.comapOfIso e = P → e = Iso.refl H) {u : Rˣ}
    (hφ : φ.trans φ = AddEquiv.refl _) (hu : u * u = 1)
    (hσ : P.comapOfIso σ = (P.reindex φ).rescale fun _ ↦ u) : σ ≪≫ σ = Iso.refl H := by
  refine hP _ ?_
  have hone : (fun _ ↦ u) ∘ φ.symm * (fun _ ↦ u) = (1 : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :=
    funext fun _ ↦ hu
  rw [comapOfIso_trans_eq_rescale_reindex hσ hσ, hφ, reindex_refl, hone, rescale_one]

/-- **Equivariance.** Two automorphisms of a rigid pinned group commute if their lattice actions
commute and each of them multiplies all simple root vectors by one unit. For example, the Chevalley
involution with its inner sign commutes with an action which permutes the simple root vectors,
compatibly with `φ`, and multiplies all of them by the same Tate character. -/
theorem trans_comm_of_comapOfIso_eq
    (hP : ∀ e : H ≅ H, P.comapOfIso e = P → e = Iso.refl H) {u v : Rˣ}
    (hφψ : φ.trans ψ = ψ.trans φ) (hσ : P.comapOfIso σ = (P.reindex φ).rescale fun _ ↦ u)
    (hτ : P.comapOfIso τ = (P.reindex ψ).rescale fun _ ↦ v) : σ ≪≫ τ = τ ≪≫ σ := by
  refine eq_of_comapOfIso_eq hP ?_
  rw [comapOfIso_trans_eq_rescale_reindex hτ hσ, comapOfIso_trans_eq_rescale_reindex hσ hτ, hφψ]
  exact congrArg _ (funext fun _ ↦ mul_comm u v)

/-- If `-1 = 1` in the base ring, for example in characteristic two, then the inner sign is trivial:
the automorphism `σ` with signed pinning data is the pinned automorphism `θ`. -/
theorem eq_of_comapOfIso_eq_rescale_neg_one
    (hP : ∀ e : H ≅ H, P.comapOfIso e = P → e = Iso.refl H) (hR : (-1 : Rˣ) = 1)
    (hθ : P.comapOfIso θ = P.reindex φ)
    (hσ : P.comapOfIso σ = (P.reindex φ).rescale fun _ ↦ -1) : σ = θ :=
  eq_of_comapOfIso_eq hP (by
    rw [hσ, hθ, hR]
    exact rescale_one _)

end Pinning

end TauCeti
