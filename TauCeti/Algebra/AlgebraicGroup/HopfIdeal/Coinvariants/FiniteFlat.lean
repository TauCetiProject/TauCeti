/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Galois
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Free
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Finiteness
import TauCeti.RingTheory.Finiteness.FiniteProjectiveDescent
import TauCeti.RingTheory.Flat.Tower

/-!
# The quotient of an affine group by a finite locally free normal subgroup

Let `G = Spec H` be a flat affine group scheme over a commutative ring `R`, and let `N` be a closed
subgroup, cut out by a Hopf ideal `I`, whose coordinate algebra `H ⧸ I` is a finitely generated
projective `R`-module. The functions on `G` invariant under right translation by `N` form the
algebra `I.coinvariants`. We prove that `G → G ⧸ N` has the expected properties over any base ring:

* `H` is a faithfully flat, finite and projective module over the invariants, and
  `G × N → G ×_{G ⧸ N} G`, `(g, n) ↦ (g, g n)`, is an isomorphism;
* the invariants are flat over `R`, and are of finite presentation when `H` is;
* if `N` is normal, then `G → G ⧸ N` is an isogeny with kernel exactly `N`, central when `N` is,
  and its formation commutes with every base change `R → S`, flat or not.

Over a field, Takeuchi's theorem shows for every normal closed subgroup `N`, finite or not, that
`G → G ⧸ N` is faithfully flat (`TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariantsι`) with kernel
`N` (`TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι`). It is an isogeny only when `N` is
finite. Here `N` is finite locally free and the base ring is arbitrary, so that the results apply to
flat group schemes over `ℤ`.

The proof is the Hopf--Galois criterion of
`TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Free`: for a finite projective Hopf algebra coacting on
`H`, surjectivity of the Galois map implies that `H` is faithfully flat over the invariants, and
that the Galois map is bijective. The Galois map of `N` acting on `G` is surjective because
`G × N → G × G`, `(g, n) ↦ (g, g n)`, is a closed immersion.

## Main declarations

* `TauCeti.HopfIdeal.faithfullyFlat_coinvariants_of_finite`,
  `TauCeti.HopfIdeal.moduleFinite_coinvariants`,
  `TauCeti.HopfIdeal.moduleProjective_coinvariants`: the module `H` over the invariants.
* `TauCeti.HopfIdeal.canonicalMap_bijective_of_finite`: `G → G ⧸ N` is a torsor under `N`.
* `TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_of_finite`: the kernel of `G → G ⧸ N` is
  `N`.
* `TauCeti.CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient_of_finite`,
  `TauCeti.CommHopfAlgCat.isIsogeny_coinvariantsι_of_finite`,
  `TauCeti.CommHopfAlgCat.isCentralIsogeny_coinvariantsι_of_finite`: the quotient is a short exact
  sequence, an isogeny, and a central isogeny when `N` is central.
* `TauCeti.CommHopfAlgCat.surjective_coinvariantsι_comp_iff_of_finite`: which closed subgroups of
  `G` embed in `G ⧸ N`.
* `TauCeti.CommHopfAlgCat.coinvariantsBaseChangeIsoOfFinite`: compatibility with base change.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé V, Théorème 4.1.
* H. F. Kreimer, M. Takeuchi, *Hopf algebras and Galois extensions of an algebra*, Indiana Univ.
  Math. J. **30** (1981), 675–692.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom
open scoped TensorProduct

namespace TauCeti

universe u v w

namespace HopfIdeal

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  (I : HopfIdeal R H) [Module.Finite R (H ⧸ I.toIdeal)] [Module.Projective R (H ⧸ I.toIdeal)]

/-- **`G` is faithfully flat over `G ⧸ N`** when `N` is finite locally free: `H` is a faithfully
flat module over the functions invariant under `N`. -/
instance faithfullyFlat_coinvariants_of_finite : Module.FaithfullyFlat I.coinvariants H := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  have h := ComoduleAlgebra.faithfullyFlat_coinvariants_of_surjective_galoisMap
    I.surjective_galoisMap_corestrict
  rwa [I.coinvariants_corestrict_regular] at h

/-- **`G → G ⧸ N` is a torsor under `N`** when `N` is finite locally free: the map
`H ⊗[B] H → H ⊗[R] (H ⧸ I)`, with `B` the invariant functions, which describes
`G × N → G ×_{G ⧸ N} G`, `(g, n) ↦ (g, g n)`, is bijective. -/
theorem canonicalMap_bijective_of_finite : Function.Bijective I.canonicalMap := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  -- The two coinvariant subalgebras agree; replace one by the other in the Galois map.
  have h (C : Subalgebra R H) (hC : C = ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H)
      (hmem : ∀ c : C, algebraMap C H c ∈ ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H) :
      Function.Bijective (ComoduleAlgebra.galoisMap C hmem) := by
    subst hC
    exact ComoduleAlgebra.bijective_galoisMap_coinvariants_of_surjective_galoisMap
      I.surjective_galoisMap_corestrict
  rw [← I.galoisMap_corestrict_eq_canonicalMap]
  exact h _ I.coinvariants_corestrict_regular.symm _

/-- `G` is finite over `G ⧸ N` when `N` is finite locally free. -/
instance moduleFinite_coinvariants : Module.Finite I.coinvariants H := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  refine ComoduleAlgebra.finite_of_bijective_galoisMap I.algebraMap_mem_coinvariants_corestrict ?_
  rw [I.galoisMap_corestrict_eq_canonicalMap]
  exact I.canonicalMap_bijective_of_finite

/-- `G` is of finite presentation over `G ⧸ N` when `N` is finite locally free. -/
instance finitePresentation_over_coinvariants : Algebra.FinitePresentation I.coinvariants H := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  have := Module.finitePresentation_of_projective R (H ⧸ I.toIdeal)
  refine ComoduleAlgebra.finitePresentation_of_bijective_galoisMap
    I.algebraMap_mem_coinvariants_corestrict ?_
  rw [I.galoisMap_corestrict_eq_canonicalMap]
  exact I.canonicalMap_bijective_of_finite

/-- `G` is finite locally free over `G ⧸ N` when `N` is finite locally free. -/
instance moduleProjective_coinvariants : Module.Projective I.coinvariants H := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation I.coinvariants H
  exact Module.Flat.projective_of_finitePresentation

/-- If `G` is of finite presentation over the base and `N` is finite locally free, then `G ⧸ N` is
of finite presentation over the base. -/
instance finitePresentation_coinvariants [Algebra.FinitePresentation R H] :
    Algebra.FinitePresentation R I.coinvariants :=
  .of_finite_projective_of_faithfullyFlat (B := H)

section Flat

variable [Module.Flat R H]

/-- If `G` is flat over the base and `N` is finite locally free, then `G ⧸ N` is flat over the
base. -/
instance flat_coinvariants : Module.Flat R I.coinvariants :=
  .of_faithfullyFlat_of_flat R I.coinvariants H

/-- The invariant functions are a pure submodule of the functions on `G`. If `N` is normal, then
this and `flat_coinvariants` make them a Hopf subalgebra
(`TauCeti.HopfIdeal.IsNormal.isHopfSubalgebra_coinvariants`). -/
instance flat_quotient_coinvariants :
    Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants) := by
  rw [← Submodule.isPure_subtype_iff_flat]
  have h : (algebraMap I.coinvariants H).IsPure :=
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).isPure
  exact (RingHom.isPure_algebraMap_iff.mp h).restrictScalars

end Flat

end HopfIdeal

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R H}
  [Module.Flat R H] [Module.Finite R (H ⧸ I.toIdeal)] [Module.Projective R (H ⧸ I.toIdeal)]

/-- The projection `G → G ⧸ N` by a finite locally free normal subgroup is faithfully flat. -/
theorem faithfullyFlat_coinvariantsι_of_finite (hI : I.IsNormal) :
    (coinvariantsι hI).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  rw [toRingHom_hopfSubalgebraι]
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr I.faithfullyFlat_coinvariants_of_finite

/-- The projection `G → G ⧸ N` by a finite locally free normal subgroup is of finite
presentation. -/
theorem finitePresentation_coinvariantsι_of_finite (hI : I.IsNormal) :
    (coinvariantsι hI).hom.toAlgHom.toRingHom.FinitePresentation := by
  rw [toRingHom_hopfSubalgebraι]
  exact RingHom.finitePresentation_algebraMap.mpr I.finitePresentation_over_coinvariants

/-- **The kernel of `G → G ⧸ N` is `N`**, for a finite locally free normal subgroup `N`. -/
theorem kernelHopfIdeal_coinvariantsι_of_finite (hI : I.IsNormal) :
    kernelHopfIdeal (coinvariantsι hI) = I := by
  refine le_antisymm (kernelHopfIdeal_coinvariantsι_le hI) fun x hx ↦ ?_
  rw [← HopfIdeal.mem_toIdeal,
    I.canonicalMap_injective_iff_toIdeal_eq_span_coinvariants_counit_eq_zero.mp
      I.canonicalMap_bijective_of_finite.injective] at hx
  rw [← HopfIdeal.mem_toIdeal]
  refine Ideal.span_le.mpr ?_ hx
  rintro y ⟨hy, hε⟩
  exact mem_kernelHopfIdeal_of_mem_augmentation (coinvariantsι hI) (x := ⟨y, hy⟩)
    ((CoalgHomClass.counit_comp_apply (coinvariantsι hI).hom ⟨y, hy⟩).symm.trans hε)

/-- **The sequence `1 → N → G → G ⧸ N → 1` is exact**, for a finite locally free normal subgroup
`N`. -/
theorem isShortExact_coinvariantsι_mkQuotient_of_finite (hI : I.IsNormal) :
    IsShortExact (coinvariantsι hI) (mkQuotient H I) := by
  have h := isShortExact_mkQuotient_kernelHopfIdeal (coinvariantsι hI)
    (faithfullyFlat_coinvariantsι_of_finite hI)
  rwa [kernelHopfIdeal_coinvariantsι_of_finite hI] at h

/-- The projection `G → G ⧸ N` by a finite locally free normal subgroup is an isogeny. -/
theorem isIsogeny_coinvariantsι_of_finite (hI : I.IsNormal) : IsIsogeny (coinvariantsι hI) :=
  (isShortExact_coinvariantsι_mkQuotient_of_finite hI).isIsogeny_iff_moduleFinite.mpr ‹_›

/-- The projection `G → G ⧸ N` by a finite locally free central subgroup is a central isogeny. -/
theorem isCentralIsogeny_coinvariantsι_of_finite (hI : I.IsCentral) :
    IsCentralIsogeny (coinvariantsι hI.isNormal) := by
  have h := isIsogeny_coinvariantsι_of_finite hI.isNormal
  rw [isCentralIsogeny_iff, kernelHopfIdeal_coinvariantsι_of_finite]
  exact ⟨h.finite, h.faithfullyFlat, hI⟩

/-- A closed subgroup `Spec K ⊆ G` embeds in the quotient of `G` by a finite locally free normal
subgroup exactly when it meets that subgroup trivially. -/
theorem surjective_coinvariantsι_comp_iff_of_finite (hI : I.IsNormal) (g : H ⟶ K)
    (hg : Function.Surjective g.hom) :
    Function.Surjective (coinvariantsι hI ≫ g).hom ↔ I.map g.hom = HopfIdeal.augmentation R K := by
  rw [_root_.CommHopfAlgCat.Hom.surjective_iff_kernelHopfIdeal_eq_augmentation_of_finite,
    kernelHopfIdeal_comp, kernelHopfIdeal_coinvariantsι_of_finite]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective g.hom.toAlgHom.toRingHom hg)
    (isIsogeny_coinvariantsι_of_finite hI).finite

section BaseChange

variable {S : Type w} [CommRing S] [Algebra R S]

/-- The base change of a finite closed subgroup is finite. -/
instance moduleFinite_quotient_baseChangeHopfIdeal :
    Module.Finite S (baseChange (K := S) H ⧸ (baseChangeHopfIdeal (K := S) I).toIdeal) :=
  .equiv (_root_.CommHopfAlgCat.ofIso
    (quotientBaseChangeIso (K := S) I)).toAlgEquiv.toLinearEquiv.symm

/-- The base change of a closed subgroup with projective coordinate algebra has projective
coordinate algebra. -/
instance moduleProjective_quotient_baseChangeHopfIdeal :
    Module.Projective S (baseChange (K := S) H ⧸ (baseChangeHopfIdeal (K := S) I).toIdeal) :=
  .of_equiv (_root_.CommHopfAlgCat.ofIso
    (quotientBaseChangeIso (K := S) I)).toAlgEquiv.toLinearEquiv.symm

/-- The kernel of the base change `G_S → (G ⧸ N)_S` is `N_S`. -/
theorem kernelHopfIdeal_baseChangeMap_coinvariantsι_of_finite (hI : I.IsNormal) :
    kernelHopfIdeal (baseChangeMap (K := S) (coinvariantsι hI)) =
      baseChangeHopfIdeal (K := S) I := by
  rw [← baseChangeHopfIdeal_kernelHopfIdeal, kernelHopfIdeal_coinvariantsι_of_finite]

/-- **The quotient by a finite locally free normal subgroup commutes with base change**:
`(G ⧸ N)_S ≅ G_S ⧸ N_S` for every `R`-algebra `S`. For normal subgroups that are not finite, the
isomorphism `coinvariantsBaseChangeIso` needs `S` to be flat. -/
noncomputable def coinvariantsBaseChangeIsoOfFinite (S : Type w) [CommRing S] [Algebra R S]
    (hI : I.IsNormal) :
    baseChange (K := S) (coinvariants hI) ≅
      coinvariants (isNormal_baseChangeHopfIdeal (K := S) hI) :=
  haveI hbij := bijective_liftCoinvariants_of_faithfullyFlat
    (isNormal_baseChangeHopfIdeal (K := S) hI) (baseChangeMap (K := S) (coinvariantsι hI))
    ((isShortExact_coinvariantsι_mkQuotient_of_finite hI).baseChange S).faithfullyFlat
    (kernelHopfIdeal_baseChangeMap_coinvariantsι_of_finite hI)
  haveI := (isIsogeny_of_bijective _ hbij).isIso_iff_surjective.mpr hbij.surjective
  asIso (liftCoinvariants (isNormal_baseChangeHopfIdeal (K := S) hI)
    (baseChangeMap (K := S) (coinvariantsι hI))
    (kernelHopfIdeal_baseChangeMap_coinvariantsι_of_finite hI).le)

/-- The isomorphism `(G ⧸ N)_S ≅ G_S ⧸ N_S` is compatible with the projections from `G_S`. -/
@[reassoc (attr := simp)]
theorem coinvariantsBaseChangeIsoOfFinite_hom_comp_coinvariantsι (hI : I.IsNormal) :
    (coinvariantsBaseChangeIsoOfFinite S hI).hom ≫
        coinvariantsι (isNormal_baseChangeHopfIdeal (K := S) hI) =
      baseChangeMap (K := S) (coinvariantsι hI) :=
  liftCoinvariants_comp_coinvariantsι (isNormal_baseChangeHopfIdeal (K := S) hI) _ _

/-- The inverse of the isomorphism `(G ⧸ N)_S ≅ G_S ⧸ N_S` is compatible with the projections from
`G_S`. -/
@[reassoc (attr := simp)]
theorem coinvariantsBaseChangeIsoOfFinite_inv_comp_baseChangeMap (hI : I.IsNormal) :
    (coinvariantsBaseChangeIsoOfFinite S hI).inv ≫ baseChangeMap (K := S) (coinvariantsι hI) =
      coinvariantsι (isNormal_baseChangeHopfIdeal (K := S) hI) := by
  rw [Iso.inv_comp_eq, coinvariantsBaseChangeIsoOfFinite_hom_comp_coinvariantsι]

end BaseChange

end CommHopfAlgCat

end TauCeti
