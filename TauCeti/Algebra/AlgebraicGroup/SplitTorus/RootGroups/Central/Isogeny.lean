/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Hom
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.Cotangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Epi
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Finite
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Levi
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.Finite
import TauCeti.LinearAlgebra.Dual.Transpose
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Central isogenies and systems of root groups

Let `f : G → G'` be a central isogeny of affine group schemes of finite type over a commutative ring
`R`. Let `T` be a split maximal torus of `G` with root groups `x_i : 𝔾ₐ → G` for a root datum `P`.
Suppose that the cotangent space of `G` at the identity is projective, as for smooth `G`. Then the
fibres of `G` are smooth (`RootGroups.algebraSmooth_baseChange`); they need not be connected. Let
`T'` be a split maximal torus of `G'` such that `f` restricts to the homomorphism `T → T'` given by
the map of characters of a morphism `Q → P` of root data. We show that the composites `f ∘ x_i` are
a system of root groups for `T'` and `Q`.

So a split group with root datum `P` yields a split group with root datum `Q`. The base ring is
arbitrary and the kernel of `f` need not be smooth, so this covers `SLₙ → PGLₙ` over `ℤ`. Suppose
that `T` is its own centralizer on geometric points, for instance that the geometric fibres of `G`
are connected (`RootGroups.mem_range_mapDomain_of_forall_commute`). Then a split torus in `G'` to
which `f` restricts from `T` is maximal by `TauCeti.SplitMaximalTorus.ofIsogeny`.

For the Lie algebra, we reduce to fibres. There `f` can be inseparable, and then `Lie G → Lie G'` is
not surjective. But `Lie T'` and the `Lie (f ∘ x_i)` are independent, as they have different weights
(`BialgHom.cotangentSpaceFamilyMap_surjective_of_hasConjugationWeight`), and `f` preserves the
dimensions of the fibres, so that these subspaces span.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.ofCentralIsogeny`: the system of root groups of `G'`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.comp_rootHom_surjective`: a root group stays a closed
  immersion after a finite homomorphism with central kernel.
* `TauCeti.SplitMaximalTorus.RootGroups.ofCentralIsogeny_rootPoints`: the root groups on points.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and Theorem 6.1.16(1).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup TauCeti.CommHopfAlgCat WithConv
open scoped TensorProduct

universe u v w v' w'

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H K : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  {r : ℕ} {f : K ⟶ H} {T : SplitMaximalTorus R H r}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- **A root group stays a closed immersion after a finite homomorphism with central kernel.** If
`f : G → G'` is such a homomorphism, for instance a central isogeny, then `f ∘ x_i : 𝔾ₐ → G'` is a
closed immersion for every root group `x_i` of `G`: the corresponding homomorphism of coordinate
algebras is surjective. -/
theorem comp_rootHom_surjective (D : T.RootGroups P) (hfin : f.hom.toAlgHom.Finite)
    (hc : (kernelHopfIdeal f).IsCentral) (i : ι) :
    Function.Surjective (f ≫ D.rootHom i).hom := by
  let g := f ≫ D.rootHom i
  have hgfin : g.hom.toAlgHom.Finite :=
    AlgHom.Finite.comp (g := (D.rootHom i).hom.toAlgHom)
      (.of_surjective _ (D.rootHom_surjective i)) hfin
  rw [g.surjective_iff_kernelHopfIdeal_eq_augmentation_of_finite hgfin,
    ← g.forall_mapPointsFunctor_app_injective_iff_kernelHopfIdeal_eq_augmentation]
  intro A
  have hg (q) : (CommHopfAlgCat.Hom.mapPointsFunctor g).app A q = g.hom.mapDomain q :=
    (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply g A q).trans (BialgHom.mapDomain_apply _ q).symm
  suffices Function.Injective (g.hom.mapDomain (A := A)) from
    fun q₁ q₂ h ↦ this (by rw [← hg, ← hg, h])
  refine (injective_iff_map_eq_one _).mpr fun q hq ↦ ?_
  obtain ⟨a, rfl⟩ := (gaPointsMulEquiv (R := R) (A := A)).symm.surjective q
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  rw [CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← rootPoints_ofAdd]
    at hq
  -- The point `x_i(a)` of the kernel is central, so it centralizes the coroot `α_i^∨`. As
  -- `⟨α_i, α_i^∨⟩ = 2`, it follows that `a = 0`.
  have h := (T.cocharacter P (P.coroot i)).mem_levi_of_isCentralPoint
    (isCentralPoint_of_mapDomain_eq_one hc hq)
  rw [cocharacter_def, D.rootPoints_mem_levi_cocharacter_iff] at h
  have ha : a = 0 := h.resolve_left (by simp [← P.coweightCocharacter_eq_toLinearMap])
  rw [ha, ofAdd_zero, map_one]

variable [Algebra.FiniteType R K] {ι' : Type v'} {Y' : Type w'} [AddCommGroup Y']
  {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'} {T' : SplitMaximalTorus R K r}

/-- A root group of `G` followed by `f` is normalized by `T'` through the corresponding root. -/
private theorem hasConjugationWeight_comp_rootHom (D : T.RootGroups P)
    (hf : f.hom.toAlgHom.Finite)
    (φ : Q.Hom P)
    (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) (i : ι') :
    (f ≫ D.rootHom (φ.indexEquiv i)).hom.HasConjugationWeight T'.coordinateMap.hom
      (.ofAdd (Q.root i)) := by
  cases subsingleton_or_nontrivial R
  · refine BialgHom.hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
    have := Module.subsingleton R A
    exact WithConv.ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)
  have hr : φ.weightMap.toAddMonoidHom.toMultiplicative (.ofAdd (Q.root i)) =
      .ofAdd (P.root (φ.indexEquiv i)) := by
    rw [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
      φ.root_weightMap_apply Q P i]
  -- The homomorphism of tori is finite, as `f` is, so it is injective on characters.
  have hfin : (MonoidAlgebra.mapDomainBialgHom R
      φ.weightMap.toAddMonoidHom.toMultiplicative).toAlgHom.Finite := by
    refine .of_comp_finite (f := T'.coordinateMap.hom.toAlgHom) ?_
    rw [← BialgHom.comp_toAlgHom, h, BialgHom.comp_toAlgHom]
    exact .comp (.of_surjective _ T.surjective) hf
  have hp : Function.Injective φ.weightMap.toAddMonoidHom.toMultiplicative :=
    MonoidAlgebra.injective_of_mapDomainRingHom_finite R rfl
      (MonoidAlgebra.mapDomainBialgHom_toRingHom R
        φ.weightMap.toAddMonoidHom.toMultiplicative ▸ hfin)
  refine (BialgHom.hasConjugationWeight_mapDomainBialgHom_comp_iff hp).mp ?_
  rw [h, CommHopfAlgCat.hom_comp]
  exact (congrArg (BialgHom.HasConjugationWeight _ _) hr).mpr
    ((D.hasConjugationWeight (φ.indexEquiv i)).comp f.hom)

/-- The Lie algebra of `G'` is the sum of those of `T'` and of the images of the root groups of `G`.
The family is indexed by the roots of `G`. -/
private theorem range_sup_iSup_range_comp_rootHom_eq_top
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
    (hf : IsCentralIsogeny f)
    (φ : Q.Hom P)
    (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) :
    LinearMap.range (Derivation.dualCotangentMap T'.coordinateMap.hom) ⊔
      ⨆ i, LinearMap.range (Derivation.dualCotangentMap (f ≫ D.rootHom i).hom) = ⊤ := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (Module.Dual R (Bialgebra.CotangentSpace R K))
    exact Subsingleton.elim _ _
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have : Algebra.Smooth R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
    SplitTorus.algebraSmooth_coordinateRing R _
  refine Derivation.range_dualCotangentMap_sup_iSup_range_eq_top_of_bijective ?_
  have hH : Function.Bijective (T.coordinateMap.hom.cotangentSpaceFamilyMap
      fun i ↦ (D.rootHom i).hom) := by
    refine (LinearMap.bijective_iff_surjective_and_dualMap_surjective _).mpr
      ⟨BialgHom.cotangentSpaceFamilyMap_surjective_of_hasConjugationWeight
        (Bialgebra.cotangentSpaceMap_surjective T.surjective)
        (fun i ↦ Bialgebra.cotangentSpaceMap_surjective (D.rootHom_surjective i))
        D.hasConjugationWeight
        (Multiplicative.ofAdd.injective.comp P.root.injective)
        fun i hi ↦ P.ne_zero i (ofAdd_eq_one.mp hi), ?_⟩
    rw [← LinearMap.range_eq_top, BialgHom.range_dualMap_cotangentSpaceFamilyMap]
    exact D.range_sup_iSup_range_eq_top
  have hK : Function.Surjective (T'.coordinateMap.hom.cotangentSpaceFamilyMap
      fun i ↦ (f ≫ D.rootHom i).hom) := by
    refine BialgHom.cotangentSpaceFamilyMap_surjective_of_hasConjugationWeight
      (α := fun i ↦ .ofAdd (Q.root (φ.indexEquiv.symm i)))
      (Bialgebra.cotangentSpaceMap_surjective T'.surjective)
      (fun i ↦ Bialgebra.cotangentSpaceMap_surjective
        (D.comp_rootHom_surjective hf.finite hf.isCentral_kernelHopfIdeal i)) (fun i ↦ ?_)
      (Multiplicative.ofAdd.injective.comp (Q.root.injective.comp φ.indexEquiv.symm.injective))
      fun i hi ↦ Q.ne_zero _ (ofAdd_eq_one.mp hi)
    have := hasConjugationWeight_comp_rootHom D hf.finite φ h (φ.indexEquiv.symm i)
    rwa [Equiv.apply_symm_apply] at this
  refine LinearMap.bijective_of_surjective_of_forall_finrank_residueField_le _ hK fun p ↦ ?_
  let κ := p.asIdeal.ResidueField
  have := D.algebraSmooth_baseChange κ
  rw [hf.isIsogeny.finrank_tensorProduct_cotangentSpace_eq]
  exact (LinearEquiv.baseChange R κ _ _
    (LinearEquiv.ofBijective _ hH)).finrank_eq.le

/-- **The root groups of the target of a central isogeny.** Let `f : G → G'` be a central isogeny,
where the cotangent space of `G` at the identity is projective. Let `T` be a split maximal torus of
`G` with a system of root groups for the root datum `P`. Let `T'` be a split maximal torus of `G'`,
and let `f` restrict to the homomorphism `T → T'` given by the map of characters of a morphism `φ`
of root data from `Q` to `P`. Then the root groups of `G`, followed by `f`, are a system of root
groups of `G'` for `T'` and `Q`. -/
noncomputable def ofCentralIsogeny
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
    (hf : IsCentralIsogeny f)
    (φ : Q.Hom P)
    (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) :
    T'.RootGroups Q where
  rootHom i := f ≫ D.rootHom (φ.indexEquiv i)
  rootHom_surjective i := D.comp_rootHom_surjective hf.finite hf.isCentral_kernelHopfIdeal _
  hasConjugationWeight := hasConjugationWeight_comp_rootHom D hf.finite φ h
  range_sup_iSup_range_eq_top := by
    rw [φ.indexEquiv.iSup_comp (g := fun i ↦ LinearMap.range
      (Derivation.dualCotangentMap (f ≫ D.rootHom i).hom))]
    exact range_sup_iSup_range_comp_rootHom_eq_top D hf φ h
  mapDomain_mul_opposite i A _ _ a b c hc := by
    simp only [CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      RootPairing.Hom.indexEquiv_reflectionPerm, ← φ.mapDomain_corootPoints_of_comp_eq h,
      ← map_mul]
    exact congrArg _ (D.mapDomain_mul_opposite _ A a b c hc)

section API

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
  (hf : IsCentralIsogeny f)
  (φ : Q.Hom P)
  (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
    T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) (i : ι')

/-- The root groups of the target of a central isogeny are those of the source, followed by the
isogeny. -/
@[simp]
theorem ofCentralIsogeny_rootHom :
    (D.ofCentralIsogeny hf φ h).rootHom i = f ≫ D.rootHom (φ.indexEquiv i) :=
  (rfl)

/-- On points, the root groups of the target of a central isogeny are the images of those of the
source. -/
@[simp]
theorem ofCentralIsogeny_rootPoints {A : Type*} [CommRing A] [Algebra R A] (a : Multiplicative A) :
    (D.ofCentralIsogeny hf φ h).rootPoints i a =
      f.hom.mapDomain (D.rootPoints (φ.indexEquiv i) a) := by
  rw [← ofAdd_toAdd a, rootPoints_ofAdd, rootPoints_ofAdd, ofCentralIsogeny_rootHom,
    CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

end API

end TauCeti.SplitMaximalTorus.RootGroups
