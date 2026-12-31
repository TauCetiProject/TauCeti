/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Rank.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# The split rank of a Weil restriction

Let `L / k` be a finite extension of fields and let `G₀` be an affine group over `L` with coordinate
ring `H`. This file proves that the split rank of the Weil restriction `Res G₀` over `k` is the
split rank of `G₀` over `L`.

For a commutative group `X` let `D(X)` be the diagonalizable group with character group `X`. A
homomorphism `D(X) → Res G₀` over `k` is the same as a homomorphism `D(X)_L → G₀` over `L`. The main
point is that one of them is a closed immersion if and only if the other one is. Both kernels are
diagonalizable. If `Y` is the subgroup of `X` for which the first homomorphism factors through a
closed immersion of `D(Y)`, then the second homomorphism factors through `D(Y)_L`, and conversely.
So each of the two conditions says that `Y = X`. The same argument with submonoids `Y` proves the
statement for affine monoids, that is, for bialgebras `H` and commutative monoids `X`.

The statement fails for a finite étale algebra `L` that is not a field: for `L = k × k` and
`G₀ = (𝔾ₘ, 1)` the Weil restriction is `𝔾ₘ`, of split rank `1`, but `𝔾ₘ` over `L` is not a closed
subgroup of `G₀`.

## Main results

* `surjective_monoidAlgebraBaseChange_comp_universalPointBialgHom_iff` in the namespace
  `TauCeti.Algebra.WeilRestriction`: a homomorphism `D(X) → Res G₀` is a closed immersion if and
  only if the corresponding homomorphism `D(X)_L → G₀` is.
* `TauCeti.splitRank_weilRestriction`: the split rank of `Res G₀` over `k` is that of `G₀` over `L`.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §6.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Algebra.WeilRestriction

section CommRing

variable {k L H X : Type*} [CommRing k] [CommRing L] [Algebra k L] [Module.Finite k L]
  [Module.Projective k L] [CommRing H] [Bialgebra L H] [CommMonoid X]

/-- As an algebra homomorphism, the morphism `H → L[X]` that corresponds to `f : k[Res G₀] → k[X]`
is the one given by the universal property of the Weil restriction. -/
private theorem toAlgHom_monoidAlgebraBaseChange_comp_universalPointBialgHom
    (f : WeilRestriction k L H →ₐc[k] MonoidAlgebra k X) :
    (((f.monoidAlgebraBaseChange L).comp (universalPointBialgHom k L H) :
        H →ₐc[L] MonoidAlgebra L X) : H →ₐ[L] MonoidAlgebra L X) =
      ((MonoidAlgebra.scalarTensorBialgEquiv k L (G := X)).toBialgHom :
        L ⊗[k] MonoidAlgebra k X →ₐ[L] MonoidAlgebra L X).comp
        (homEquiv k L H _ (f : WeilRestriction k L H →ₐ[k] MonoidAlgebra k X)) := by
  rw [BialgHom.monoidAlgebraBaseChange_def, BialgHom.comp_toAlgHom, BialgHom.comp_toAlgHom,
    Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom, homEquiv_apply,
    universalPointBialgHom_toAlgHom, AlgHom.comp_assoc]

/-- A homomorphism `D(X) → Res G₀` is determined by the corresponding homomorphism `D(X)_L → G₀`. -/
private theorem injective_monoidAlgebraBaseChange_comp_universalPointBialgHom :
    Function.Injective fun f : WeilRestriction k L H →ₐc[k] MonoidAlgebra k X ↦
      (f.monoidAlgebraBaseChange L).comp (universalPointBialgHom k L H) := by
  refine fun f g h ↦ BialgHom.coe_toAlgHom_injective ((homEquiv k L H _).injective ?_)
  have h' := congrArg (fun u : H →ₐc[L] MonoidAlgebra L X ↦ (u : H →ₐ[L] MonoidAlgebra L X)) h
  simp only [toAlgHom_monoidAlgebraBaseChange_comp_universalPointBialgHom] at h'
  exact (AlgHom.cancel_left (MonoidAlgebra.scalarTensorBialgEquiv k L (G := X)).injective).1 h'

/-- Every homomorphism `D(X)_L → G₀` comes from a homomorphism `D(X) → Res G₀`. -/
private theorem exists_monoidAlgebraBaseChange_comp_universalPointBialgHom_eq
    (g : H →ₐc[L] MonoidAlgebra L X) :
    ∃ f : WeilRestriction k L H →ₐc[k] MonoidAlgebra k X,
      (f.monoidAlgebraBaseChange L).comp (universalPointBialgHom k L H) = g := by
  refine ⟨(diagonal k L (MonoidAlgebra k X)).comp (mapBialgHom k L
    ((MonoidAlgebra.scalarTensorBialgEquiv k L (G := X)).symm.toBialgHom.comp g)),
      BialgHom.coe_toAlgHom_injective ?_⟩
  rw [toAlgHom_monoidAlgebraBaseChange_comp_universalPointBialgHom, BialgHom.comp_toAlgHom,
    mapBialgHom_toAlgHom, homEquiv_comp_map, homEquiv_diagonal]
  ext
  simp

/-- The correspondence between homomorphisms `D(X) → Res G₀` and `D(X)_L → G₀` is natural in the
character group `X`. -/
private theorem monoidAlgebraBaseChange_mapDomainBialgHom_comp {Y : Type*} [CommMonoid Y]
    (u : Y →* X) (f : WeilRestriction k L H →ₐc[k] MonoidAlgebra k Y) :
    (((MonoidAlgebra.mapDomainBialgHom k u).comp f).monoidAlgebraBaseChange L).comp
        (universalPointBialgHom k L H) =
      (MonoidAlgebra.mapDomainBialgHom L u).comp
        ((f.monoidAlgebraBaseChange L).comp (universalPointBialgHom k L H)) := by
  rw [BialgHom.monoidAlgebraBaseChange_def, BialgHom.monoidAlgebraBaseChange_def,
    Bialgebra.TensorProduct.map_id_comp, ← BialgHom.comp_assoc, ← BialgHom.comp_assoc,
    ← BialgHom.comp_assoc, MonoidAlgebra.mapDomainBialgHom_comp_scalarTensorBialgEquiv]

end CommRing

variable {k L H X : Type*} [Field k] [Field L] [Algebra k L] [Module.Finite k L] [CommRing H]
  [Bialgebra L H] [CommMonoid X]

/-- **Closed diagonalizable subgroups of a Weil restriction.** For a finite extension `L / k` of
fields, a homomorphism `D(X) → Res G₀` over `k` is a closed immersion if and only if the
corresponding homomorphism `D(X)_L → G₀` over `L` is a closed immersion. In terms of coordinate
rings, the morphism `f : k[Res G₀] → k[X]` corresponds to `H → L ⊗[k] k[Res G₀] → L[X]`. -/
theorem surjective_monoidAlgebraBaseChange_comp_universalPointBialgHom_iff
    (f : WeilRestriction k L H →ₐc[k] MonoidAlgebra k X) :
    Function.Surjective ((f.monoidAlgebraBaseChange L).comp (universalPointBialgHom k L H)) ↔
      Function.Surjective f := by
  constructor <;> intro h
  · obtain ⟨Y, f', hf', rfl⟩ := f.exists_submonoid_surjective_mapDomainBialgHom_comp_eq
    rw [monoidAlgebraBaseChange_mapDomainBialgHom_comp, BialgHom.coe_comp] at h
    rw [BialgHom.coe_comp]
    exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
      (MonoidAlgebra.surjective_of_mapDomainBialgHom_surjective h.of_comp)).comp hf'
  · obtain ⟨Y, g, hg, hgf⟩ := ((f.monoidAlgebraBaseChange L).comp
      (universalPointBialgHom k L H)).exists_submonoid_surjective_mapDomainBialgHom_comp_eq
    obtain ⟨f', rfl⟩ :=
      exists_monoidAlgebraBaseChange_comp_universalPointBialgHom_eq (k := k) g
    rw [← monoidAlgebraBaseChange_mapDomainBialgHom_comp] at hgf
    obtain rfl := injective_monoidAlgebraBaseChange_comp_universalPointBialgHom hgf
    rw [BialgHom.coe_comp] at h
    rw [monoidAlgebraBaseChange_mapDomainBialgHom_comp, BialgHom.coe_comp]
    exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective L
      (MonoidAlgebra.surjective_of_mapDomainBialgHom_surjective h.of_comp)).comp hg

end Algebra.WeilRestriction

open Algebra.WeilRestriction in
/-- **The split rank of a Weil restriction.** For a finite extension `L / k` of fields and an affine
group `G₀` over `L`, the split rank of `Res G₀` over `k` is the split rank of `G₀` over `L`. -/
@[simp]
theorem splitRank_weilRestriction (k L H : Type*) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [CommRing H] [Bialgebra L H] :
    splitRank k (Algebra.WeilRestriction k L H) = splitRank L H := by
  rw [splitRank_def, splitRank_def]
  refine congrArg sSup (Set.ext fun r ↦ ⟨fun ⟨f, hf⟩ ↦ ⟨_,
    (surjective_monoidAlgebraBaseChange_comp_universalPointBialgHom_iff f).2 hf⟩, fun ⟨g, hg⟩ ↦ ?_⟩)
  obtain ⟨f, rfl⟩ := exists_monoidAlgebraBaseChange_comp_universalPointBialgHom_eq (k := k) g
  exact ⟨f, (surjective_monoidAlgebraBaseChange_comp_universalPointBialgHom_iff f).1 hg⟩

end TauCeti
