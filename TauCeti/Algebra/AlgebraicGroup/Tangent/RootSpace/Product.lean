/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.IteratedTensorProduct

/-!
# Adjoint weights of a finite product

Let an affine group `G = Spec A` over a commutative ring `R` be the product of affine groups
`G i = Spec (H i)`, for `i` in a finite type. Let `D(X) → G` be a homomorphism from a diagonalizable
group, with coordinate map `π : A → R[X]`. Assume that its projection to every factor is the
composite of a homomorphism `D(Y i) → G i`, with coordinate map `ρ i`, and the homomorphism
`D(X) → D(Y i)` given by an injective homomorphism `q i : Y i →* X`. The main example is a maximal
torus of `G`, which is a product of maximal tori of the factors. This file shows that the nontrivial
adjoint weights of `D(X)` in `G` are the images under the `q i` of those of `D(Y i)` in `G i`. The
Weyl groups are compared in `TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Product`.

The product decomposition is given by the coordinate maps `p i : H i → A` of the projections, which
need not be the standard ones. So the result applies to groups that become products only after an
extension of the base ring, such as Weil restrictions.

## Main results

* `TauCeti.CommHopfAlgCat.mem_nontrivialAdjointWeights_iff_exists_factor`: if every `q i` is
  injective, the nontrivial adjoint weights of a product are those of the factors, mapped to `X` by
  the `q i`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
-/

public section

open CategoryTheory
open CommHopfAlgCat (iteratedTensorProductDesc)

namespace TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] {H : ι → _root_.CommHopfAlgCat.{u} R}
  {G : _root_.CommHopfAlgCat.{u} R} (p : ∀ i, H i ⟶ G) [IsIso (iteratedTensorProductDesc R H p)]
  {X : Type*} {Y : ι → Type*} [CommGroup X] [∀ i, CommGroup (Y i)]
  {π : G →ₐc[R] MonoidAlgebra R X} {ρ : ∀ i, H i →ₐc[R] MonoidAlgebra R (Y i)}
  {q : ∀ i, Y i →* X}
  [Module.Finite R (Bialgebra.CotangentSpace R G)]
  [Module.Projective R (Bialgebra.CotangentSpace R G)]
  [∀ i, Module.Finite R (Bialgebra.CotangentSpace R (H i))]
  [∀ i, Module.Projective R (Bialgebra.CotangentSpace R (H i))]

/-- **The nontrivial adjoint weights of a product are those of the factors**, mapped to `X` by the
homomorphisms `q i : Y i →* X`, if every `q i` is injective. Here `G` is the product of the groups
`G i` through projections with coordinate maps `p i`, and `q i` is the character map of the
projection of `D(X)` to `D(Y i)`. -/
theorem mem_nontrivialAdjointWeights_iff_exists_factor
    (h : ∀ i, π.comp (p i).hom = (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i))
    (hq : ∀ i, Function.Injective (q i)) {χ : X} :
    χ ∈ Derivation.nontrivialAdjointWeights π ↔
      ∃ i, ∃ α ∈ Derivation.nontrivialAdjointWeights (ρ i), q i α = χ := by
  have hb := _root_.CommHopfAlgCat.bijective_dualCotangentMap_pi p
  simp only [Derivation.mem_nontrivialAdjointWeights]
  constructor
  · rintro ⟨hχ, hv⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hv
    obtain ⟨i, hi⟩ : ∃ i, Derivation.dualCotangentMap (p i).hom v ≠ 0 := by
      by_contra! hc
      exact hv0 (hb.injective (funext fun i ↦ by simpa using hc i))
    have hw := (p i).hom.dualCotangentMap_mem_adjointWeightSpace π χ hv
    rw [h, Derivation.adjointWeightSpace_mapDomainBialgHom_comp] at hw
    obtain ⟨m, hm, hm0⟩ : ∃ m ∈ q i ⁻¹' {χ}, Derivation.adjointWeightSpace (ρ i) m ≠ ⊥ := by
      by_contra! hc
      have h0 : ⨆ m ∈ q i ⁻¹' {χ}, Derivation.adjointWeightSpace (ρ i) m = ⊥ :=
        iSup₂_eq_bot.mpr hc
      exact hi (by rwa [h0, Submodule.mem_bot] at hw)
    exact ⟨i, m, ⟨fun h1 ↦ hχ (by rw [← hm, h1, map_one]), hm0⟩, hm⟩
  · rintro ⟨i, α, ⟨hα, hv⟩, rfl⟩
    refine ⟨(map_ne_one_iff _ (hq i)).mpr hα, fun h0 ↦ ?_⟩
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hv
    classical
    obtain ⟨v, hv⟩ := hb.surjective (Pi.single i y)
    have hv' : Derivation.dualCotangentMap (p i).hom v = y := by simpa using congrFun hv i
    have hy' : y ∈ Derivation.adjointWeightSpace (π.comp (p i).hom) (q i α) := by
      rw [h, Derivation.adjointWeightSpace_mapDomainBialgHom_comp]
      exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem rfl hy)
    have hz := (p i).hom.projection_dualCotangentMap π (q i α) v
    rw [hv', Submodule.projection_apply_of_mem_left _ hy'] at hz
    refine hy0 (hz.trans ?_)
    have h1 := Submodule.projection_apply_mem (π.isCompl_adjointWeightSpace (q i α)) v
    exact (congrArg _ ((Submodule.mem_bot R).mp (h0.le h1))).trans (map_zero _)

end TauCeti.CommHopfAlgCat
