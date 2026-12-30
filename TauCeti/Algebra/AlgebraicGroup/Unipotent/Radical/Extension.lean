/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Image
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer

/-!
# Unipotent radicals of extensions

Let `1 → N → G → Q → 1` be an extension of affine groups of finite type over a field. If the
unipotent radicals of `Q` and of `N` are trivial, so is the unipotent radical of `G`. The image of
`R_u(G)` in `Q` is a connected normal smooth unipotent subgroup, hence trivial, so `R_u(G)` lies
in `N`. As a subgroup of `N` it is still connected, smooth, unipotent and normal, and therefore
trivial as well. The argument uses no smoothness, connectedness or reducedness of the three groups.

In coordinates, the extension is presented by a schematically dominant homomorphism `G → Q`,
whose coordinate map `f : O(Q) → O(G)` is injective, and `N` is cut out by the kernel Hopf ideal
of `f`. Subgroups of `N` correspond to Hopf ideals of `O(G)` containing that kernel ideal, through
the third isomorphism theorem `CommHopfAlgCat.Hom.quotientIsoQuotientQuotient`.

## Main declarations

* `TauCeti.HopfIdeal.isUnipotentRadicalCandidate_map_mkQuotient`: a connected smooth unipotent
  closed subgroup of `G` that is a normal subgroup of a closed subgroup `H` is a connected normal
  smooth unipotent subgroup of `H`.
* `TauCeti.HopfIdeal.IsUnipotentRadicalCandidate.map_mkQuotient`: a connected normal smooth
  unipotent subgroup of `G` contained in a closed subgroup `H` is such a subgroup of `H`.
* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel`:
  triviality of the unipotent radical is closed under extensions.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§6.45–6.46.
* A. Borel, *Linear Algebraic Groups*, §11.21.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace HopfIdeal

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I J : HopfIdeal k H}

/-- A connected smooth unipotent closed subgroup of an affine group that is contained in a closed
subgroup and normal in it is a connected normal smooth unipotent subgroup of that closed subgroup.
It need not be normal in the whole group.

The subgroups are cut out by Hopf ideals `I ≤ J`; the smaller subgroup is cut out in the quotient
`H ⧸ I` by the image of `J`. -/
theorem isUnipotentRadicalCandidate_map_mkQuotient (hIJ : I ≤ J)
    (hN : (J.map (CommHopfAlgCat.mkQuotient H.obj I).hom).IsNormal)
    (hc : geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J).obj)
    (hu : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) :
    IsUnipotentRadicalCandidate (FiniteTypeCommHopfAlgCat.quotient H I)
      (J.map (CommHopfAlgCat.mkQuotient H.obj I).hom) := by
  -- By the third isomorphism theorem, the image of `J` cuts the subgroup `Spec (H ⧸ J)` out of
  -- `Spec (H ⧸ I)`.
  let e := (CommHopfAlgCat.mkQuotient H.obj I).quotientIsoQuotientQuotient rfl hIJ
  exact .mk hN ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e hc)
    ((smoothUnipotentCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _ e) hu)

/-- A connected normal smooth unipotent subgroup of an affine group, contained in a closed
subgroup, is a connected normal smooth unipotent subgroup of that closed subgroup.

The subgroups are cut out by Hopf ideals `I ≤ J`; the smaller subgroup is cut out in the quotient
`H ⧸ I` by the image of `J`. -/
theorem IsUnipotentRadicalCandidate.map_mkQuotient (hJ : IsUnipotentRadicalCandidate H J)
    (hIJ : I ≤ J) :
    IsUnipotentRadicalCandidate (FiniteTypeCommHopfAlgCat.quotient H I)
      (J.map (CommHopfAlgCat.mkQuotient H.obj I).hom) :=
  isUnipotentRadicalCandidate_map_mkQuotient hIJ
    (isNormal_map_of_normalizer_le (hJ.isNormal.normalizer_eq_bot ▸ bot_le))
    hJ.geometricallyConnected hJ.smoothUnipotent

end HopfIdeal

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k]

/-- **Triviality of the unipotent radical is closed under extensions.** Let `f : O(D) → O(H)` be
the injective coordinate map of a schematically dominant homomorphism `H → D`. If the unipotent
radicals of `D` and of its scheme-theoretic kernel are trivial, then so is the unipotent radical
of `H`. No smoothness or connectedness of the three groups is required. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel
    (H D : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hD : unipotentRadicalDefiningIdeal D = HopfIdeal.augmentation k D)
    (f : D.obj ⟶ H.obj) (hf : Function.Injective f.hom)
    (hN : unipotentRadicalDefiningIdeal (quotient H (CommHopfAlgCat.kernelHopfIdeal f)) =
      HopfIdeal.augmentation k (quotient H (CommHopfAlgCat.kernelHopfIdeal f)).obj) :
    unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H := by
  -- The unipotent radical of `H` lies in the kernel, as its image in `D` is trivial.
  have hle := kernelHopfIdeal_le_unipotentRadicalDefiningIdeal_of_eq_augmentation H D hD f hf
  -- As a subgroup of the kernel it is a candidate there, hence trivial.
  have h := unipotentRadicalDefiningIdeal_le _ _
    ((isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal H).map_mkQuotient hle)
  rw [hN] at h
  -- Pull the containment back along the quotient map by the kernel.
  have hmono := HopfIdeal.comapOfSurjective_mono
    (Bialgebra.Quotient.mkBialgHom (CommHopfAlgCat.kernelHopfIdeal f).toIdeal)
    (Bialgebra.Quotient.mkBialgHom_surjective _) h
  rw [HopfIdeal.comapOfSurjective_augmentation] at hmono
  exact le_antisymm (HopfIdeal.le_augmentation _ _ _)
    (hmono.trans (HopfIdeal.comapOfSurjective_map_mkBialgHom hle).le)

end FiniteTypeCommHopfAlgCat

end TauCeti
