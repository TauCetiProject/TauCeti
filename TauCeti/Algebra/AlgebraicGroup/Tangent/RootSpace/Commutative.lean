/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Cotangent

/-!
# A commutative group has no nontrivial adjoint weights

The adjoint action of a commutative affine group on its Lie algebra is trivial, so a diagonalizable
group mapping to it has only the trivial adjoint weight. In particular a torus has no roots.

More generally, let a diagonalizable group map to an affine group `G` through a commutative
group `A`. Suppose the cotangent space of `G` at the identity is finite projective. Then the image
of `Lie A` in `Lie G` has weight `1`. No such assumption is needed on `A`.

If `G` is an extension of a commutative group by `N` and the diagonalizable group maps to `N`, then
the weight spaces of the nontrivial characters on `Lie G` are those on `Lie N`.

## Main results

* `Derivation.adDerivation_mapDomain_derivationComp_of_isCocomm`: the points of a commutative group
  `A` act trivially on the image of `Lie A` under the differential of a homomorphism from `A`.
* `BialgHom.range_dualCotangentMap_le_adjointWeightSpace_one`: if a diagonalizable group maps to `G`
  through a commutative group `A` and the cotangent space of `G` at the identity is finite
  projective, then the image of `Lie A` in `Lie G` has weight `1`.
* `BialgHom.range_dualCotangentMap_self_le_adjointWeightSpace_one`: the case that `A` is the
  diagonalizable group itself.
* `Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm`: there are no nontrivial adjoint
  weights in a commutative group.
* `TauCeti.CommHopfAlgCat.IsShortExact.map_dualCotangentMap_adjointWeightSpace`: an extension of a
  commutative group by `N` has the same root spaces as `N`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

/-- Let `φ` be the comorphism of a homomorphism from a commutative group `A` to an affine group `G`.
Then the image in `G` of every point of `A` acts trivially on the image of `Lie A` in `Lie G`, with
values in every algebra `B`. -/
theorem Derivation.adDerivation_mapDomain_derivationComp_of_isCocomm {R H A B : Type*}
    [CommSemiring R] [CommSemiring H] [CommSemiring A] [HopfAlgebra R H] [HopfAlgebra R A]
    [Coalgebra.IsCocomm R A] [CommSemiring B] [Algebra R B] (φ : H →ₐc[R] A)
    (g : WithConv (A →ₐ[R] TauCeti.Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (TauCeti.Bialgebra.CounitAlgebra R A B)) :
    adDerivation B (φ.mapDomain (A := TauCeti.Bialgebra.CounitAlgebra R H B) g)
        (TauCeti.derivationComp φ d) =
      TauCeti.derivationComp φ d := by
  rw [← TauCeti.derivationComp_adDerivation, adDerivation_eq_self_of_isCocomm]

/-- Suppose the affine group `G` has finite projective cotangent space at the identity. If a
homomorphism from a diagonalizable group to `G` factors through a commutative group `A`,
then the image of `Lie A` in `Lie G` has weight `1`. In particular the Lie algebra of a split torus
of `G` has weight `1`. No assumption on the cotangent space of `A` is needed. -/
theorem BialgHom.range_dualCotangentMap_le_adjointWeightSpace_one {R H A M : Type*} [CommRing R]
    [CommRing H] [CommRing A] [HopfAlgebra R H] [HopfAlgebra R A] [Coalgebra.IsCocomm R A]
    [CommGroup M] [Module.Finite R (TauCeti.Bialgebra.CotangentSpace R H)]
    [Module.Projective R (TauCeti.Bialgebra.CotangentSpace R H)]
    (φ : H →ₐc[R] A) (π : A →ₐc[R] MonoidAlgebra R M) :
    LinearMap.range (Derivation.dualCotangentMap φ) ≤
      Derivation.adjointWeightSpace (π.comp φ) 1 := by
  rintro _ ⟨y, rfl⟩
  rw [(π.comp φ).mem_adjointWeightSpace_iff_adDerivation, ← MonoidAlgebra.one_def, one_smul,
    Derivation.cotangentLinearEquiv_dualCotangentMap, Derivation.mapValue_derivationComp]
  -- The universal point of the diagonalizable group acts trivially on `Lie A`, hence on its image.
  rw [BialgHom.comp_toAlgHom, Derivation.pointInCounitAlgebra_comp,
    Derivation.adDerivation_mapDomain_derivationComp_of_isCocomm]

/-- If the affine group `G` has finite projective cotangent space at the identity, then for every
homomorphism from a diagonalizable group to `G` the image of its differential has weight `1`. -/
theorem BialgHom.range_dualCotangentMap_self_le_adjointWeightSpace_one {R H M : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommGroup M]
    [Module.Finite R (TauCeti.Bialgebra.CotangentSpace R H)]
    [Module.Projective R (TauCeti.Bialgebra.CotangentSpace R H)]
    (π : H →ₐc[R] MonoidAlgebra R M) :
    LinearMap.range (Derivation.dualCotangentMap π) ≤ Derivation.adjointWeightSpace π 1 := by
  simpa only [BialgHom.id_comp] using
    π.range_dualCotangentMap_le_adjointWeightSpace_one (.id R _)

namespace Derivation

open TauCeti

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup M]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **A commutative group has no nontrivial adjoint weights.** -/
@[simp]
theorem nontrivialAdjointWeights_eq_empty_of_isCocomm [Coalgebra.IsCocomm R H]
    (π : H →ₐc[R] MonoidAlgebra R M) : nontrivialAdjointWeights π = ∅ := by
  refine (nontrivialAdjointWeights_eq_empty_iff π).mpr (top_unique ?_)
  simpa only [dualCotangentMap_id, LinearMap.range_id, BialgHom.comp_id] using
    (BialgHom.id R H).range_dualCotangentMap_le_adjointWeightSpace_one π

end Derivation

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u

variable {k : Type u} [Field k] {Q G N : _root_.CommHopfAlgCat.{u} k}
  [Module.Finite k (Bialgebra.CotangentSpace k Q)] [Module.Finite k (Bialgebra.CotangentSpace k G)]
  [Module.Finite k (Bialgebra.CotangentSpace k N)] {p : Q ⟶ G} {i : G ⟶ N} {M : Type u}
  [CommGroup M]

/-- **The root spaces of an extension of a commutative group.** Let `1 → N → G → Q → 1` be a short
exact sequence of affine groups over a field with `Q` commutative, and let a diagonalizable group
map to `N`. For a nontrivial character `α`, the weight space of `α` on `Lie G` is the image of the
weight space of `α` on `Lie N`. -/
theorem map_dualCotangentMap_adjointWeightSpace [Coalgebra.IsCocomm k Q] (h : IsShortExact p i)
    (π : N →ₐc[k] MonoidAlgebra k M) {α : M} (hα : α ≠ 1) :
    (Derivation.adjointWeightSpace π α).map (Derivation.dualCotangentMap i.hom) =
      Derivation.adjointWeightSpace (π.comp i.hom) α := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact (Derivation.dualCotangentMap_mem_adjointWeightSpace_iff i.hom h.surjective π α y).mpr hy
  · have h0 : Derivation.dualCotangentMap p.hom x = 0 := by
      by_contra h0
      have hw := BialgHom.dualCotangentMap_mem_adjointWeightSpace p.hom (π.comp i.hom) α hx
      have : α ∈ Derivation.nontrivialAdjointWeights ((π.comp i.hom).comp p.hom) :=
        Derivation.mem_nontrivialAdjointWeights.mpr ⟨hα, fun hb ↦ h0 (by rw [hb] at hw; exact hw)⟩
      rw [Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm] at this
      exact this
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (Derivation.dualCotangentMap i.hom) := by
      rw [Derivation.dualCotangentMap_eq_dualMap, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
        h.exact_cotangentSpaceMap.linearMap_ker_eq, Submodule.mem_dualAnnihilator]
      rintro _ ⟨y, rfl⟩
      rw [Derivation.dualCotangentMap_eq_dualMap] at h0
      exact LinearMap.congr_fun h0 y
    exact ⟨y, (Derivation.dualCotangentMap_mem_adjointWeightSpace_iff i.hom h.surjective π α y).mp
      hx, rfl⟩

end TauCeti.CommHopfAlgCat.IsShortExact
