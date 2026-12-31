/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.LinearAlgebra.TensorProduct.Quotient.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of normal affine quotients

For a normal closed subgroup `N` of an affine group `G` over a field, the algebra of
coinvariants is a Hopf algebra. Its scalar extension is canonically isomorphic, as a Hopf
algebra, to the coinvariants of the scalar-extended subgroup. The comparison commutes with
the coordinate inclusions defining the quotient projections.

The comparison is stated for a flat extension `k → K` of commutative rings, under the flatness
hypotheses that make the coinvariants over `k` a Hopf algebra
(`TauCeti.CommHopfAlgCat.coinvariants`). Over fields these hypotheses hold automatically. If the
sequence `1 → N → G → G ⧸ N → 1` is exact, the extension need not be flat
(`TauCeti.CommHopfAlgCat.IsShortExact.coinvariantsBaseChangeIso`).

Consequently, the assertion that the quotient projection has kernel exactly `N` is preserved
and reflected by every field extension. This allows the exact-kernel theorem for a normal
quotient to be proved over an algebraic closure and then descended, without assuming
smoothness, reducedness, or finite type.

The construction upgrades `coinvariantsBaseChangeEquiv` using the corestriction of the
scalar-extended Hopf inclusion; it does not construct a second coinvariant algebra.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§15.1 and 16.3.
* M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
  **7** (1972), 251–270.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w

noncomputable section

section Flat

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]
variable {H : _root_.CommHopfAlgCat.{v} k} {I : HopfIdeal k H}
variable [Module.Flat k H] [Module.Flat k (H ⧸ Subalgebra.toSubmodule I.coinvariants)]

private theorem baseChangeMap_coinvariantsι_apply (hI : I.IsNormal)
    (z : K ⊗[k] I.coinvariants) :
    (baseChangeMap (K := K) (coinvariantsι hI)).hom z =
      Algebra.TensorProduct.map (AlgHom.id K K) I.coinvariants.val z := by
  induction z with
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul s h =>
    rw [baseChangeMap_apply_tmul, coinvariantsι, hopfSubalgebraι_apply]
    rfl

variable [Module.Flat k K]

omit [Module.Flat k H] in
/-- If the functions on `G` modulo those invariant under `N` are flat over the base, then so are the
functions on `G_K` modulo those invariant under `N_K`, for a flat extension of scalars `k → K`. -/
instance flat_quotient_coinvariants_baseChangeHopfIdeal (I : HopfIdeal k H)
    [Module.Flat k (H ⧸ Subalgebra.toSubmodule I.coinvariants)] :
    Module.Flat K (baseChange (K := K) H ⧸
      Subalgebra.toSubmodule (baseChangeHopfIdeal (K := K) I).coinvariants) := by
  refine .of_linearEquiv ((Subalgebra.toSubmodule I.coinvariants).baseChangeQuotientEquiv
    (.refl K (K ⊗[k] H)) ?_).symm
  rw [coinvariants_baseChangeHopfIdeal, Subalgebra.toSubmodule_baseChange]
  simp

/-- The scalar-extended quotient inclusion, corestricted to the extended coinvariant Hopf
algebra. -/
private def coinvariantsBaseChangeHom (hI : I.IsNormal) :
    baseChange (K := K) (coinvariants hI) ⟶
      coinvariants (isNormal_baseChangeHopfIdeal (K := K) hI) :=
  liftHopfSubalgebra (isNormal_baseChangeHopfIdeal hI).isHopfSubalgebra_coinvariants
    (baseChangeMap (coinvariantsι hI)) fun z ↦ by
      have hz := (coinvariantsBaseChangeEquiv (S := K) I z).property
      rw [coe_coinvariantsBaseChangeEquiv] at hz
      rwa [baseChangeMap_coinvariantsι_apply]

private theorem coinvariantsBaseChangeHom_apply (hI : I.IsNormal)
    (z : K ⊗[k] I.coinvariants) :
    (coinvariantsBaseChangeHom (K := K) hI).hom z = coinvariantsBaseChangeEquiv I z := by
  apply Subtype.ext
  rw [coinvariantsBaseChangeHom, coe_liftHopfSubalgebra_apply,
    coe_coinvariantsBaseChangeEquiv]
  exact baseChangeMap_coinvariantsι_apply hI z

/-- Scalar extension of the normal affine quotient, as an isomorphism of coordinate Hopf
algebras. Contravariantly, this identifies `(G/N)_K` with the quotient by `N_K`. -/
def coinvariantsBaseChangeIso (hI : I.IsNormal) :
    baseChange (K := K) (coinvariants hI) ≅
      coinvariants (isNormal_baseChangeHopfIdeal (K := K) hI) := by
  let f := coinvariantsBaseChangeHom (K := K) hI
  have hf : Function.Bijective f.hom := by
    have he : ⇑f.hom = ⇑(coinvariantsBaseChangeEquiv (S := K) I) :=
      funext (coinvariantsBaseChangeHom_apply hI)
    rw [he]
    exact (coinvariantsBaseChangeEquiv I).bijective
  -- Keep the bundled Hopf structure visible when the carrier is a subalgebra. In particular,
  -- it is not an instance on the unbundled subtype independently of the normality proof.
  letI := (coinvariants (isNormal_baseChangeHopfIdeal (K := K) hI)).hopfAlgebra
  let e : baseChange (K := K) (coinvariants hI) ≃ₐc[K]
      coinvariants (isNormal_baseChangeHopfIdeal (K := K) hI) :=
    BialgEquiv.ofBijective f.hom hf
  exact _root_.CommHopfAlgCat.isoMk e

/-- The Hopf comparison is the canonical flat-base-change comparison of invariant algebras. -/
@[simp]
theorem coinvariantsBaseChangeIso_hom_apply (hI : I.IsNormal)
    (z : K ⊗[k] I.coinvariants) :
    (coinvariantsBaseChangeIso (K := K) hI).hom.hom z = coinvariantsBaseChangeEquiv I z := by
  exact coinvariantsBaseChangeHom_apply hI z

/-- The inverse Hopf comparison is the inverse comparison of invariant algebras. -/
@[simp]
theorem coinvariantsBaseChangeIso_inv_apply (hI : I.IsNormal)
    (z : (baseChangeHopfIdeal (K := K) I).coinvariants) :
    (coinvariantsBaseChangeIso (K := K) hI).inv.hom z =
      (coinvariantsBaseChangeEquiv I).symm z := by
  apply (coinvariantsBaseChangeEquiv I).injective
  rw [← coinvariantsBaseChangeIso_hom_apply hI, Iso.inv_hom_id_apply,
    AlgEquiv.apply_symm_apply]

/-- The quotient projection after scalar extension agrees with the projection for the
scalar-extended subgroup under the canonical comparison. -/
@[reassoc (attr := simp)]
theorem coinvariantsBaseChangeIso_hom_comp_coinvariantsι (hI : I.IsNormal) :
    (coinvariantsBaseChangeIso (K := K) hI).hom ≫
        coinvariantsι (isNormal_baseChangeHopfIdeal (K := K) hI) =
      baseChangeMap (K := K) (coinvariantsι hI) := by
  ext z
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    coinvariantsBaseChangeIso_hom_apply, coinvariantsι, hopfSubalgebraι_apply,
    coe_coinvariantsBaseChangeEquiv]
  exact (baseChangeMap_coinvariantsι_apply hI z).symm

/-- The inverse comparison also commutes with the quotient coordinate inclusion. -/
@[reassoc (attr := simp)]
theorem coinvariantsBaseChangeIso_inv_comp_baseChangeMap (hI : I.IsNormal) :
    (coinvariantsBaseChangeIso (K := K) hI).inv ≫
        baseChangeMap (K := K) (coinvariantsι hI) =
      coinvariantsι (isNormal_baseChangeHopfIdeal (K := K) hI) := by
  rw [← coinvariantsBaseChangeIso_hom_comp_coinvariantsι hI, Iso.inv_hom_id_assoc]

/-- Scalar extension of the normal affine quotient, for a normal subgroup after scalar extension
that is known only up to equality: if the base change of the normal Hopf ideal `I` is the Hopf
ideal `J` of `K ⊗[k] H`, the scalar extension of the coinvariants of `I` is canonically isomorphic
to the coinvariants of `J`. Contravariantly, this identifies `(G/N)_K` with `G_K/N'` when
`N_K = N'`, as happens for subgroups such as the radicals that are defined by a universal
property. -/
def coinvariantsBaseChangeIsoOfEq (hI : I.IsNormal) {J : HopfIdeal K (baseChange (K := K) H)}
    [Module.Flat K (baseChange (K := K) H ⧸ Subalgebra.toSubmodule J.coinvariants)]
    (hJ : J.IsNormal) (h : baseChangeHopfIdeal (K := K) I = J) :
    baseChange (K := K) (coinvariants hI) ≅ coinvariants hJ :=
  coinvariantsBaseChangeIso (K := K) hI ≪≫
    eqToIso (coinvariants_eq_of_eq (isNormal_baseChangeHopfIdeal (K := K) hI) hJ h)

/-- The comparison `coinvariantsBaseChangeIsoOfEq` commutes with the quotient coordinate
inclusions. -/
@[reassoc (attr := simp)]
theorem coinvariantsBaseChangeIsoOfEq_hom_comp_coinvariantsι (hI : I.IsNormal)
    {J : HopfIdeal K (baseChange (K := K) H)}
    [Module.Flat K (baseChange (K := K) H ⧸ Subalgebra.toSubmodule J.coinvariants)]
    (hJ : J.IsNormal) (h : baseChangeHopfIdeal (K := K) I = J) :
    (coinvariantsBaseChangeIsoOfEq hI hJ h).hom ≫ coinvariantsι hJ =
      baseChangeMap (K := K) (coinvariantsι hI) := by
  rw [coinvariantsBaseChangeIsoOfEq, Iso.trans_hom, eqToIso.hom, Category.assoc,
    eqToHom_comp_coinvariantsι _ hJ h, coinvariantsBaseChangeIso_hom_comp_coinvariantsι]

/-- The inverse of the comparison `coinvariantsBaseChangeIsoOfEq` commutes with the quotient
coordinate inclusions. -/
@[reassoc (attr := simp)]
theorem coinvariantsBaseChangeIsoOfEq_inv_comp_baseChangeMap (hI : I.IsNormal)
    {J : HopfIdeal K (baseChange (K := K) H)}
    [Module.Flat K (baseChange (K := K) H ⧸ Subalgebra.toSubmodule J.coinvariants)]
    (hJ : J.IsNormal) (h : baseChangeHopfIdeal (K := K) I = J) :
    (coinvariantsBaseChangeIsoOfEq hI hJ h).inv ≫ baseChangeMap (K := K) (coinvariantsι hI) =
      coinvariantsι hJ := by
  rw [← coinvariantsBaseChangeIsoOfEq_hom_comp_coinvariantsι hI hJ h, Iso.inv_hom_id_assoc]

end Flat

section Exact

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R H}
  [Module.Flat R H] [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)] {hI : I.IsNormal}

namespace IsShortExact

variable (h : IsShortExact (coinvariantsι hI) (mkQuotient H I)) (S : Type w) [CommRing S]
  [Algebra R S]

include h

/-- If `1 → N → G → G ⧸ N → 1` is exact, then the kernel of `G_S → (G ⧸ N)_S` is `N_S`. -/
theorem kernelHopfIdeal_baseChangeMap_coinvariantsι :
    kernelHopfIdeal (baseChangeMap (K := S) (coinvariantsι hI)) =
      baseChangeHopfIdeal (K := S) I := by
  rw [← baseChangeHopfIdeal_kernelHopfIdeal, ← h.kerOfSurjective_eq_kernelHopfIdeal]
  simp only [hom_mkQuotient, HopfIdeal.kerOfSurjective_mkBialgHom]

/-- If `1 → N → G → G ⧸ N → 1` is exact, then `G_S` is faithfully flat over `G_S ⧸ N_S`, for every
extension of scalars `R → S`. -/
theorem faithfullyFlat_coinvariants_baseChangeHopfIdeal :
    Module.FaithfullyFlat (baseChangeHopfIdeal (K := S) I).coinvariants
      (CommHopfAlgCat.baseChange (K := S) H) :=
  faithfullyFlat_coinvariants_of_kernelHopfIdeal_eq (baseChangeMap (K := S) (coinvariantsι hI))
    (h.baseChange S).faithfullyFlat (h.kernelHopfIdeal_baseChangeMap_coinvariantsι S)

/-- **An exact quotient commutes with every base change**: if `1 → N → G → G ⧸ N → 1` is exact, then
`(G ⧸ N)_S ≅ G_S ⧸ N_S` for every `R`-algebra `S`, flat or not. The sequence is exact for instance
if `N` is finite locally free (`isShortExact_coinvariantsι_mkQuotient_of_finite`). -/
def coinvariantsBaseChangeIso :
    haveI := h.faithfullyFlat_coinvariants_baseChangeHopfIdeal S
    CommHopfAlgCat.baseChange (K := S) (coinvariants hI) ≅
      coinvariants (isNormal_baseChangeHopfIdeal (K := S) hI) :=
  haveI := h.faithfullyFlat_coinvariants_baseChangeHopfIdeal S
  haveI hbij := bijective_liftCoinvariants_of_faithfullyFlat
    (isNormal_baseChangeHopfIdeal (K := S) hI) (baseChangeMap (K := S) (coinvariantsι hI))
    (h.baseChange S).faithfullyFlat (h.kernelHopfIdeal_baseChangeMap_coinvariantsι S)
  haveI := (isIsogeny_of_bijective _ hbij).isIso_iff_surjective.mpr hbij.surjective
  asIso (liftCoinvariants (isNormal_baseChangeHopfIdeal (K := S) hI)
    (baseChangeMap (K := S) (coinvariantsι hI))
    (h.kernelHopfIdeal_baseChangeMap_coinvariantsι S).le)

/-- The isomorphism `(G ⧸ N)_S ≅ G_S ⧸ N_S` is compatible with the projections from `G_S`. -/
@[reassoc (attr := simp)]
theorem coinvariantsBaseChangeIso_hom_comp_coinvariantsι :
    haveI := h.faithfullyFlat_coinvariants_baseChangeHopfIdeal S
    (h.coinvariantsBaseChangeIso S).hom ≫
        coinvariantsι (isNormal_baseChangeHopfIdeal (K := S) hI) =
      baseChangeMap (K := S) (coinvariantsι hI) :=
  haveI := h.faithfullyFlat_coinvariants_baseChangeHopfIdeal S
  liftCoinvariants_comp_coinvariantsι (isNormal_baseChangeHopfIdeal (K := S) hI) _ _

/-- The inverse of the isomorphism `(G ⧸ N)_S ≅ G_S ⧸ N_S` is compatible with the projections from
`G_S`. -/
@[reassoc (attr := simp)]
theorem coinvariantsBaseChangeIso_inv_comp_baseChangeMap :
    haveI := h.faithfullyFlat_coinvariants_baseChangeHopfIdeal S
    (h.coinvariantsBaseChangeIso S).inv ≫ baseChangeMap (K := S) (coinvariantsι hI) =
      coinvariantsι (isNormal_baseChangeHopfIdeal (K := S) hI) := by
  rw [Iso.inv_comp_eq, coinvariantsBaseChangeIso_hom_comp_coinvariantsι]

end IsShortExact

end Exact

section Field

variable {k : Type u} {K : Type w} [Field k] [Field K] [Algebra k K]
variable {H : _root_.CommHopfAlgCat.{v} k} {I : HopfIdeal k H}

/-- The scheme-theoretic kernel of the normal quotient projection commutes with every field
extension. This equality retains the full Hopf ideal, including infinitesimal structure. -/
@[simp]
theorem kernelHopfIdeal_baseChangeMap_coinvariantsι (hI : I.IsNormal) :
    kernelHopfIdeal (baseChangeMap (K := K) (coinvariantsι hI)) =
      kernelHopfIdeal (coinvariantsι (isNormal_baseChangeHopfIdeal (K := K) hI)) := by
  rw [← coinvariantsBaseChangeIso_hom_comp_coinvariantsι (K := K) hI]
  exact kernelHopfIdeal_comp_of_surjective _
    (ConcreteCategory.bijective_of_isIso _).2 _

/-- Exactness of the kernel of a normal quotient can be checked after any field extension.
In particular, an exact-kernel theorem over an algebraic closure descends to the base field. -/
@[simp]
theorem kernelHopfIdeal_coinvariantsι_baseChange_eq_iff (hI : I.IsNormal) :
    kernelHopfIdeal (coinvariantsι (isNormal_baseChangeHopfIdeal (K := K) hI)) =
        baseChangeHopfIdeal (K := K) I ↔
      kernelHopfIdeal (coinvariantsι hI) = I := by
  rw [← kernelHopfIdeal_baseChangeMap_coinvariantsι hI,
    ← baseChangeHopfIdeal_kernelHopfIdeal]
  exact (baseChangeHopfIdeal_injective (K := K)).eq_iff

end Field

end

end TauCeti.CommHopfAlgCat
