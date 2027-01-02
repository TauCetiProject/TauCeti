/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Image
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate

/-!
# Unipotent radicals of extensions

Let `1 → N → G → Q → 1` be an extension of affine groups of finite type over a field. If the
unipotent radicals of `Q` and of `N` are trivial, so is the unipotent radical of `G`. The image of
`R_u(G)` in `Q` is a connected normal smooth unipotent subgroup, hence trivial, so `R_u(G)` lies
in `N`. As a subgroup of `N` it is still connected, smooth, unipotent and normal, and therefore
trivial as well. The argument uses no smoothness, connectedness or reducedness of the three groups.

In particular the unipotent radical of `G` is trivial if that of its identity component is: a
connected subgroup lies in the identity component.

In coordinates, the extension is presented by a schematically dominant homomorphism `G → Q`,
whose coordinate map `f : O(Q) → O(G)` is injective, and `N` is cut out by the kernel Hopf ideal
of `f`. Subgroups of `N` correspond to Hopf ideals of `O(G)` containing that kernel ideal, through
the third isomorphism theorem `CommHopfAlgCat.Hom.quotientIsoQuotientQuotient`.

## Main declarations

* `TauCeti.HopfIdeal.IsUnipotentRadicalCandidate.map_mkQuotient`: a connected normal smooth
  unipotent subgroup of `G` contained in a closed subgroup `H` is such a subgroup of `H`.
* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_of_le`: the
  unipotent radical of `G` is trivial if it lies in a closed subgroup with trivial unipotent
  radical.
* `unipotentRadicalDefiningIdeal_eq_augmentation_of_identityComponent`, in the same namespace: the
  unipotent radical of `G` is trivial if that of its identity component is.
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

namespace HopfIdeal.IsUnipotentRadicalCandidate

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I J : HopfIdeal k H}

/-- A connected normal smooth unipotent subgroup of an affine group, contained in a closed
subgroup, is a connected normal smooth unipotent subgroup of that closed subgroup.

The subgroups are cut out by Hopf ideals `I ≤ J`; the smaller subgroup is cut out in the quotient
`H ⧸ I` by the image of `J`. -/
theorem map_mkQuotient (hJ : IsUnipotentRadicalCandidate H J) (hIJ : I ≤ J) :
    IsUnipotentRadicalCandidate (FiniteTypeCommHopfAlgCat.quotient H I)
      (J.map (CommHopfAlgCat.mkQuotient H.obj I).hom) :=
  .of_isNormal_map_mkQuotient hIJ
    (isNormal_map_of_normalizer_le (hJ.isNormal.normalizer_eq_bot ▸ bot_le))
    hJ.geometricallyConnected hJ.smoothUnipotent

end HopfIdeal.IsUnipotentRadicalCandidate

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k]

/-- If the unipotent radical of `H` lies in a closed subgroup, cut out by `I`, whose own unipotent
radical is trivial, then the unipotent radical of `H` is trivial. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation_of_le
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}
    (hle : I ≤ unipotentRadicalDefiningIdeal H)
    (hI : unipotentRadicalDefiningIdeal (quotient H I) = HopfIdeal.augmentation k (quotient H I)) :
    unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H := by
  -- As a subgroup of the closed subgroup, `R_u(H)` is a candidate there, hence trivial.
  have h := (unipotentRadicalDefiningIdeal_eq_augmentation_iff _).mp hI _
    ((isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal H).map_mkQuotient hle)
  -- Pull the equality back along the quotient map.
  rw [← HopfIdeal.comapOfSurjective_augmentation (CommHopfAlgCat.mkQuotient H.obj I).hom
    (CommHopfAlgCat.mkQuotient_surjective _ _), ← h]
  exact (HopfIdeal.comapOfSurjective_map_mkBialgHom hle).symm

/-- The unipotent radical of an affine group of finite type is trivial if that of its identity
component is, for instance because the identity component is reductive. No smoothness is
required. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation_of_identityComponent
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (h : unipotentRadicalDefiningIdeal (identityComponent H) =
      HopfIdeal.augmentation k (identityComponent H)) :
    unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H := by
  -- The unipotent radical is connected, so it lies in the identity component.
  have := (isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal H).connectedSpace
  refine unipotentRadicalDefiningIdeal_eq_augmentation_of_le (fun x hx ↦ ?_) h
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj _ x).mp <|
    HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker (CommHopfAlgCat.mkQuotient H.obj _).hom
      (HopfIdeal.mem_toIdeal.mpr hx)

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
    unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H :=
  -- The unipotent radical of `H` lies in the kernel, as its image in `D` is trivial.
  unipotentRadicalDefiningIdeal_eq_augmentation_of_le
    (kernelHopfIdeal_le_unipotentRadicalDefiningIdeal_of_eq_augmentation H D hD f hf) hN

end FiniteTypeCommHopfAlgCat

end TauCeti
