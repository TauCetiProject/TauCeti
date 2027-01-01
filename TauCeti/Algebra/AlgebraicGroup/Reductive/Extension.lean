/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Extension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Extension
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

/-!
# Extensions of reductive groups

An extension `1 → N → G → Q → 1` of reductive affine groups over a field is reductive. The three
conditions of reductivity are closed under extensions separately:

* smoothness, by faithfully flat descent of smoothness along `G → Q`
  (`CommHopfAlgCat.algebraSmooth_of_algebraSmooth_quotient_kernelHopfIdeal`);
* geometric connectedness (`geometricallyConnectedCommHopfAlgProperty.of_kernel`);
* triviality of the geometric unipotent radical
  (`FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel`), applied
  over an algebraic closure to the base-changed extension.

The extension is a short exact sequence in the sense of `CommHopfAlgCat.IsShortExact`. The proof
is valid over every field, in every characteristic.

If a normal subgroup `N` of `G` has a reductive complement `L`, then the quotient `G ⧸ N` is
reductive, since it is isomorphic to `L`.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.of_isShortExact`: extensions of reductive groups by
  reductive groups are reductive.
* `TauCeti.reductiveCommHopfAlgProperty.coinvariants_of_isComplement`: `G ⧸ N` is reductive if `N`
  has a reductive complement.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§6.45–6.46 and Section 19.b.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace reductiveCommHopfAlgProperty

variable {k : Type u} [Field k]

/-- **An extension of a reductive group by a reductive group is reductive.** Let
`1 → N → G → Q → 1` be a short exact sequence of affine groups of finite type over a field,
presented by coordinate maps `p : O(Q) → O(G)` and `i : O(G) → O(N)`. If `Q` and `N` are
reductive, so is `G`. -/
theorem of_isShortExact {Q G N : FiniteTypeCommHopfAlgCat.{u, u} k}
    {p : Q.obj ⟶ G.obj} {i : G.obj ⟶ N.obj} (h : CommHopfAlgCat.IsShortExact p i)
    (hQ : reductiveCommHopfAlgProperty k Q) (hN : reductiveCommHopfAlgProperty k N) :
    reductiveCommHopfAlgProperty k G := by
  let _ : Algebra.Smooth k Q := hQ.smooth
  have hker : Algebra.Smooth k
      (CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.kernelHopfIdeal p)) :=
    (smoothCommHopfAlgProperty_iff _).mp ((smoothCommHopfAlgProperty k).prop_of_iso
      h.kernelIso.symm ((smoothCommHopfAlgProperty_iff _).mpr hN.smooth))
  have hsmooth : Algebra.Smooth k G :=
    CommHopfAlgCat.algebraSmooth_of_algebraSmooth_quotient_kernelHopfIdeal p h.faithfullyFlat
      hker
  have hconnected : geometricallyConnectedCommHopfAlgProperty k G.obj :=
    geometricallyConnectedCommHopfAlgProperty.of_kernel hQ.geometricallyConnected p
      h.faithfullyFlat ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
        h.kernelIso.symm hN.geometricallyConnected)
  rw [reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation]
  refine ⟨hsmooth, hconnected, ?_⟩
  -- Over an algebraic closure, the unipotent radicals of `Q` and of the kernel are trivial.
  let K := AlgebraicClosure k
  have hK := h.baseChange K
  have hQK :=
    ((reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation
      k Q).mp hQ).2.2
  have hNK :=
    ((reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation
      k N).mp hN).2.2
  let e : FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) G)
      (CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.baseChangeMap (K := K) p)) ≅
        FiniteTypeCommHopfAlgCat.baseChange (K := K) N :=
    ObjectProperty.isoMk _ hK.kernelIso
  refine FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel _
    (FiniteTypeCommHopfAlgCat.baseChange (K := K) Q) hQK _ hK.faithfullyFlat.injective ?_
  rw [← FiniteTypeCommHopfAlgCat.comapOfSurjective_unipotentRadicalDefiningIdeal e, hNK,
    HopfIdeal.comapOfSurjective_augmentation]

/-- **The quotient by a normal subgroup with a reductive complement is reductive.** If `L` is a
complement of the normal subgroup `N` of `P` and `L` is reductive, then `P ⧸ N` is reductive, since
`L → P ⧸ N` is an isomorphism. -/
theorem coinvariants_of_isComplement {P : FiniteTypeCommHopfAlgCat.{u, u} k}
    {N L : HopfIdeal k P}
    (hL : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient P L))
    (hN : N.IsNormal) (hNL : N.IsComplement L) :
    reductiveCommHopfAlgProperty k ⟨CommHopfAlgCat.coinvariants hN,
      (finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩ :=
  have : IsIso (CommHopfAlgCat.coinvariantsι hN ≫ CommHopfAlgCat.mkQuotient P.obj L) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (HopfIdeal.isComplement_iff.mp hNL)
  (reductiveCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _
    (asIso (CommHopfAlgCat.coinvariantsι hN ≫ CommHopfAlgCat.mkQuotient P.obj L)).symm) hL

end reductiveCommHopfAlgProperty

end TauCeti
