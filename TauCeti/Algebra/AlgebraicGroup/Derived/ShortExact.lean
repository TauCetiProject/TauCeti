/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Abelianization
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.Derived.Image
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage

/-!
# The exact sequence of the derived subgroup and the abelianization

For an affine group `G` of finite type over a field, this file packages the derived subgroup
`G_der` and the quotient `G^ab = G / G_der` as affine groups of finite type, together with the short
exact sequence `1 → G_der → G → G^ab → 1`. The group `G` need be neither smooth nor connected. The
derived subgroup and its inclusion are defined over any commutative ring.

## Main definitions

* `TauCeti.FiniteTypeCommHopfAlgCat.derived`, `TauCeti.FiniteTypeCommHopfAlgCat.derivedπ`: the
  coordinate Hopf algebra of `G_der`, and restriction of functions from `G` to `G_der`.
* `TauCeti.FiniteTypeCommHopfAlgCat.abelianization`,
  `TauCeti.FiniteTypeCommHopfAlgCat.abelianizationι`: the coordinate Hopf algebra of `G^ab`, and the
  coordinate map of the projection `G → G^ab`.

## Main results

* `TauCeti.FiniteTypeCommHopfAlgCat.isShortExact_abelianizationι_derivedπ`: the sequence
  `1 → G_der → G → G^ab → 1` is exact.
* `CommHopfAlgCat.Hom.isShortExact_abelianizationι_comp_mkQuotient`: for a schematically dominant
  homomorphism `G' → G` such that `G'_der → G` is a closed immersion, the sequence
  `1 → G'_der → G → G^ab → 1` is exact.
* `CommHopfAlgCat.Hom.existsUnique_comp_abelianizationι`: the universal property of `G^ab`.
* `FiniteTypeCommHopfAlgCat.augmentation_abelianization_eq_bot_of_derivedDefiningIdeal_eq_bot`: if
  `G` is its own derived subgroup, then `G^ab` is trivial.

## References

* J. S. Milne, *Algebraic Groups* (2017), §6.d.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

namespace FiniteTypeCommHopfAlgCat

section Derived

variable {R : Type u} [CommRing R] (H : FiniteTypeCommHopfAlgCat.{u, v} R)

/-- The coordinate Hopf algebra of the derived subgroup of an affine group of finite type. -/
noncomputable abbrev derived : FiniteTypeCommHopfAlgCat.{u, v} R :=
  quotient H (CommHopfAlgCat.derivedDefiningIdeal H.obj)

/-- Restriction of functions to the derived subgroup, the coordinate map of `G_der → G`. -/
noncomputable abbrev derivedπ : H.obj ⟶ H.derived.obj :=
  CommHopfAlgCat.mkQuotient H.obj (CommHopfAlgCat.derivedDefiningIdeal H.obj)

end Derived

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The coordinate Hopf algebra of the abelianization `G^ab = G / G_der` of an affine group of
finite type. It consists of the functions on `G` invariant under `G_der`. -/
noncomputable def abelianization : FiniteTypeCommHopfAlgCat.{u, u} k :=
  let hnormal := CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj
  ⟨CommHopfAlgCat.coinvariants hnormal, hnormal.finiteType_coinvariants⟩

/-- The coordinate Hopf algebra of `G^ab` consists of the coinvariants of `G_der`. -/
theorem abelianization_obj : H.abelianization.obj =
    CommHopfAlgCat.coinvariants (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj) :=
  (rfl)

/-- The inclusion of the functions invariant under `G_der`, the coordinate map of the projection
`G → G^ab`. -/
noncomputable def abelianizationι : H.abelianization.obj ⟶ H.obj :=
  CommHopfAlgCat.coinvariantsι (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj)

/-- The coordinate map of the projection `G → G^ab` is the inclusion of the coinvariants of `G_der`,
preceded by the presentation `abelianization_obj` of the coordinate Hopf algebra of `G^ab`. -/
theorem abelianizationι_def : H.abelianizationι =
    eqToHom H.abelianization_obj ≫
      CommHopfAlgCat.coinvariantsι (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj) := by
  -- `abelianization_obj` holds by definition, so the `eqToHom` is an identity morphism.
  exact (Category.id_comp _).symm

/-- Under the presentation `abelianization_obj` of the coordinate Hopf algebra of `G^ab`, the
coordinate map of the projection `G → G^ab` is the inclusion of the coinvariants of `G_der`. -/
@[reassoc (attr := simp)]
theorem eqToHom_comp_abelianizationι :
    eqToHom H.abelianization_obj.symm ≫ H.abelianizationι =
      CommHopfAlgCat.coinvariantsι (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj) := by
  simp [abelianizationι_def]

/-- The abelianization is commutative. -/
instance isCocomm_abelianization : Coalgebra.IsCocomm k H.abelianization.obj :=
  CommHopfAlgCat.isCocomm_coinvariants_derivedDefiningIdeal H.obj

/-- **The sequence `1 → G_der → G → G^ab → 1` is exact.** -/
theorem isShortExact_abelianizationι_derivedπ :
    CommHopfAlgCat.IsShortExact H.abelianizationι H.derivedπ :=
  CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient
    (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj)

variable {H} in
/-- Let `G' → G` be a schematically dominant homomorphism of affine groups, for example a quotient
map. If `G'_der → G` is a closed immersion, then it identifies `G'_der` with the derived subgroup of
`G`, so the sequence `1 → G'_der → G → G^ab → 1` is exact. -/
theorem _root_.CommHopfAlgCat.Hom.isShortExact_abelianizationι_comp_mkQuotient
    {K : _root_.CommHopfAlgCat.{u} k} (f : H.obj ⟶ K) (hf : Function.Injective f.hom)
    (hs : Function.Surjective
      (f ≫ CommHopfAlgCat.mkQuotient K (CommHopfAlgCat.derivedDefiningIdeal K)).hom) :
    CommHopfAlgCat.IsShortExact H.abelianizationι
      (f ≫ CommHopfAlgCat.mkQuotient K (CommHopfAlgCat.derivedDefiningIdeal K)) where
  faithfullyFlat := H.isShortExact_abelianizationι_derivedπ.faithfullyFlat
  surjective := hs
  ker_eq := by
    rw [← H.isShortExact_abelianizationι_derivedπ.ker_eq]
    ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem,
      ← f.hom.comap_derivedDefiningIdeal_of_injective hf]

variable {H} in
/-- **Universal property of `G^ab`.** Every homomorphism from `G` to a commutative affine group
factors uniquely through the projection `G → G^ab`: in coordinates, a morphism from a cocommutative
Hopf algebra factors uniquely through `abelianizationι`. -/
theorem _root_.CommHopfAlgCat.Hom.existsUnique_comp_abelianizationι
    {K : _root_.CommHopfAlgCat.{u} k} [Coalgebra.IsCocomm k K] (f : K ⟶ H.obj) :
    ∃! g : K ⟶ H.abelianization.obj, g ≫ H.abelianizationι = f := by
  obtain ⟨g, hg, huniq⟩ := f.existsUnique_comp_coinvariantsι_derivedDefiningIdeal
  refine ⟨g ≫ eqToHom H.abelianization_obj.symm, by simpa using hg, fun g' hg' ↦ ?_⟩
  simp [← huniq (g' ≫ eqToHom H.abelianization_obj) (by simpa [abelianizationι_def] using hg')]

/-- **If `G` is its own derived subgroup, then `G^ab` is the trivial group.** -/
theorem augmentation_abelianization_eq_bot_of_derivedDefiningIdeal_eq_bot
    (hH : CommHopfAlgCat.derivedDefiningIdeal (R := k) H.obj = ⊥) :
    HopfIdeal.augmentation k H.abelianization.obj = ⊥ := by
  refine CommHopfAlgCat.augmentation_eq_bot_of_kernelHopfIdeal_eq_bot H.abelianizationι
    H.isShortExact_abelianizationι_derivedπ.faithfullyFlat ?_
  rw [← H.isShortExact_abelianizationι_derivedπ.kerOfSurjective_eq_kernelHopfIdeal, ← hH]
  exact HopfIdeal.kerOfSurjective_mkBialgHom _

end FiniteTypeCommHopfAlgCat

end TauCeti
