/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.QuotientLattice
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Derived.Basic
import TauCeti.Algebra.AlgebraicGroup.Derived.Character
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Derived.Character
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Centralizer
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# The root datum of the derived subgroup

Let `G = Spec H` be an affine group of finite type over a commutative ring `R` with connected
geometric fibres, with a split maximal torus `T = D(X)` and a system of root groups `x_i` for a root
datum `P`. This file equips the derived subgroup `𝒟G` with a split maximal torus `T'` and with root
groups, and computes its root datum.

Let `f : X → X'` be a surjection onto a lattice with kernel `P.corootKer`, the characters of `T` on
which every coroot vanishes. Then `T' = D(X')`, and the root datum of `𝒟G` is
`P.mapWeight f`: its roots are the images `f(α_i)`, and its coroots are the coroots of `P`. No
nonzero character of `T'` is killed by all coroots (`RootPairing.corootKer_mapWeight`), as it must
be for a semisimple group.

The construction needs that every element of `P.corootKer` is the restriction of a character of `G`.
Over a field this is a theorem, `exists_groupLike_eq_single_iff_mem_corootKer`, and the result is
`TauCeti.SplitMaximalTorus.RootGroups.exists_rootGroups_derived`. Over a general base it is the
hypothesis `hχ`.

* The homomorphism `T' → T → G` factors through `𝒟G`, and so do the root groups, over every
  commutative ring.
* `T'` is its own centralizer in `𝒟G`. A suitable one-parameter subgroup of `T'` pairs to a nonzero
  number with every root, so its centralizer in `G` is `T`. A point of `T` that lies in `𝒟G` is
  killed by the characters of `G`, so it lies in `T'`.
* `Lie 𝒟G` is the sum of `Lie T'` and the root spaces. An element of `Lie G` is a sum of an element
  of `Lie T` and elements of the root spaces; if it lies in `Lie 𝒟G` then so does the first term,
  and the derivatives of the characters of `G` vanish on it.

## Main definitions

All names are in the namespace `TauCeti.SplitMaximalTorus.RootGroups`.

* `derivedCoordinateMap`, `derivedRootHom`: the homomorphisms `T' → 𝒟G` and `𝔾ₐ → 𝒟G`.
* `derivedTorus`: the split maximal torus `T'` of `𝒟G`.
* `derivedRootGroups`: the root groups of `𝒟G`, for the root datum `P.mapWeight f`.

## Main results

* `mapDomain_mkQuotient_corootPoints_derivedTorus`: the coroots of `𝒟G` are those of `G`.
* `exists_rootGroups_derived`: **the derived subgroup of a connected split group over a field is
  split, and its root datum is the quotient of that of `G` by `P.corootKer`.**

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 6.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat WithConv
  TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup TauCeti.Cocharacter
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r s : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] [Finite ι] {T : SplitMaximalTorus R H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {f : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin s) →₀ ℤ)}

omit [Algebra.FiniteType R H] in
/-- A character of `G` restricts to the trivial character of `𝒟G`. -/
private theorem mkQuotient_groupLike (χ : GroupLike R H) :
    (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom (χ : H) = 1 := by
  rw [← sub_eq_zero, ← map_one (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom, ← map_sub]
  exact (mkQuotient_eq_zero_iff ..).mpr (GroupLike.sub_one_mem_derivedDefiningIdeal χ)

/-- The homomorphism `T' → 𝒟G` induced by `T' → T → G`, where `T' = D(X')` and `f : X → X'` kills
the characters of `T` on which every coroot vanishes. -/
noncomputable def derivedCoordinateMap (hker : P.corootKer ≤ LinearMap.ker f) :
    quotient H (derivedDefiningIdeal (R := R) H) ⟶ (coordinateRing R
      (SplitTorus.characterGroup (ULift.{u} (Fin s)))).obj :=
  CommHopfAlgCat.ofHom (Bialgebra.Quotient.liftBialgHom _
    ((MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative f.toAddMonoidHom)).comp
      T.coordinateMap.hom)
    fun _ hh ↦ D.mapDomainBialgHom_coordinateMap_eq_zero_of_mem_derivedDefiningIdeal _
      (fun _ hx ↦ congrArg Multiplicative.ofAdd (LinearMap.mem_ker.mp (hker hx)))
      (HopfIdeal.mem_toIdeal.mp hh))

/-- The composite `T' → 𝒟G → G` is `T' → T → G`. -/
theorem hom_derivedCoordinateMap_comp (hker : P.corootKer ≤ LinearMap.ker f) :
    (D.derivedCoordinateMap hker).hom.comp (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom =
      (MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative f.toAddMonoidHom)).comp
        T.coordinateMap.hom :=
  Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..

/-- If `f` is surjective, then `T' → 𝒟G` is a closed immersion. -/
theorem derivedCoordinateMap_surjective (hker : P.corootKer ≤ LinearMap.ker f)
    (hf : Function.Surjective f) : Function.Surjective (D.derivedCoordinateMap hker).hom := by
  refine .of_comp (g := (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom) ?_
  rw [← BialgHom.coe_comp, hom_derivedCoordinateMap_comp, BialgHom.coe_comp]
  exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R hf).comp T.surjective

/-- The root group `x_i`, as a homomorphism to the derived subgroup. -/
noncomputable def derivedRootHom (i : ι) :
    quotient H (derivedDefiningIdeal (R := R) H) ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  liftQuotient _ (D.rootHom i) fun _ hh ↦
    D.rootHom_apply_eq_zero_of_mem_derivedDefiningIdeal i (HopfIdeal.mem_toIdeal.mp hh)

omit [Finite ι] in
/-- The composite `𝔾ₐ → 𝒟G → G` is the root group `x_i`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_derivedRootHom (i : ι) :
    mkQuotient H (derivedDefiningIdeal (R := R) H) ≫ D.derivedRootHom i = D.rootHom i :=
  mkQuotient_comp_liftQuotient ..

omit [Finite ι] in
/-- The composite `𝔾ₐ → 𝒟G → G` is the root group `x_i`, as an equality of bialgebra
homomorphisms. -/
theorem hom_derivedRootHom_comp (i : ι) :
    (D.derivedRootHom i).hom.comp (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom =
      (D.rootHom i).hom :=
  congrArg CommHopfAlgCat.Hom.hom (D.mkQuotient_comp_derivedRootHom i)

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
  (hχ : ∀ ν ∈ P.corootKer, ∃ χ : GroupLike R H,
    T.coordinateMap.hom χ = MonoidAlgebra.single (.ofAdd ν) 1)

include hconn hχ in
/-- **`T'` contains its centralizer in `𝒟G`**: a point of `𝒟G` over an infinite field that commutes
with the points of `T'` is a point of `T'`. -/
theorem mem_range_mapDomain_derivedCoordinateMap (hker : P.corootKer = LinearMap.ker f)
    (hf : Function.Surjective f) {k : Type u} [Field k] [Algebra R k] [Infinite k]
    {p : WithConv (quotient H (derivedDefiningIdeal (R := R) H) →ₐ[R] k)}
    (hp : ∀ t, Commute ((D.derivedCoordinateMap hker.le).hom.mapDomain t) p) :
    p ∈ ((D.derivedCoordinateMap hker.le).hom.mapDomain (A := k)).range := by
  let F := AddMonoidHom.toMultiplicative f.toAddMonoidHom
  let q := (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom
  -- a regular cocharacter
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Set.finite_range fun i ↦ Multiplicative.ofAdd (f (P.root i))) (by
      rintro ⟨i, hi⟩
      have h := hker.ge (LinearMap.mem_ker.mpr (ofAdd_eq_one.mp hi))
      simpa using RootPairing.mem_corootKer.mp h i)
  -- its centralizer in `G` is `T`, so the point comes from a point `t` of `T`
  have hlevi := D.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_connectedSpace
    (ψ := ψ.comp F) hconn fun i ↦ by
      simpa [pairing_def, F] using hψ _ ⟨i, rfl⟩
  have hcoch := BialgHom.cocharacter_comp_of_comp_eq _ (D.hom_derivedCoordinateMap_comp hker.le) ψ
  have hq : q.mapDomain p ∈ levi k (T.coordinateMap.hom.cocharacter (ψ.comp F)) := by
    refine BialgHom.mem_levi_of_infinite_commute_pointsHom _ (Set.infinite_univ.mono fun c _ ↦ ?_)
    rw [Set.mem_ofPred_eq, ← hcoch, pointsHom_apply, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply, ← pointsHom_apply, BialgHom.pointsHom_cocharacter]
    exact ((hp _).map q.mapDomain).symm
  rw [BialgHom.mem_levi_iff_toIdeal_le_ker, hlevi] at hq
  have hq' : q.mapDomain p ∈ quotientPointsSubgroup H T.definingIdeal (.of R k) :=
    (mem_quotientPointsSubgroup_iff_toIdeal_le_ker ..).mpr hq
  rw [T.definingIdeal_eq_kerOfSurjective,
    HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range] at hq'
  obtain ⟨t, ht⟩ := hq'
  -- the characters of `G` are trivial on `t`, so it comes from a point of `T'`
  have htF : t ∈ (pointsMap F).range := by
    refine (mem_range_pointsMap_iff hf).mpr fun ν hν ↦ ?_
    obtain ⟨ν, rfl⟩ := Multiplicative.ofAdd.surjective ν
    obtain ⟨χ, hχν⟩ := hχ ν (hker.ge (ofAdd_eq_one.mp hν))
    rw [MonoidHom.mem_ker, Units.ext_iff, charOfPoint_apply_coe]
    have hqχ : q χ = 1 := mkQuotient_groupLike χ
    have h1 := congrArg (fun x ↦ x.ofConv (χ : H)) ht
    simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
      BialgHom.coe_toAlgHom] at h1
    exact (congrArg t.ofConv hχν.symm).trans (by rw [h1, hqχ, map_one, Units.val_one])
  obtain ⟨t', rfl⟩ := htF
  refine ⟨t', BialgHom.mapDomain_injective_of_surjective q (mkQuotient_surjective _ _) ?_⟩
  rw [← ht, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, D.hom_derivedCoordinateMap_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, pointsMap]

/-- The split maximal torus `T' = D(X')` of `𝒟G`. -/
noncomputable def derivedTorus (hker : P.corootKer = LinearMap.ker f)
    (hf : Function.Surjective f) :
    SplitMaximalTorus R (quotient H (derivedDefiningIdeal (R := R) H)) s :=
  ofCentralizer (D.derivedCoordinateMap hker.le) (D.derivedCoordinateMap_surjective hker.le hf)
    fun k _ _ _ _ hp ↦
      have : Infinite k := IsAlgClosed.instInfinite
      D.mem_range_mapDomain_derivedCoordinateMap hconn hχ hker hf hp

/-- The coordinate map of `T'` is `derivedCoordinateMap`. -/
@[simp]
theorem derivedTorus_coordinateMap (hker : P.corootKer = LinearMap.ker f)
    (hf : Function.Surjective f) :
    (D.derivedTorus hconn hχ hker hf).coordinateMap = D.derivedCoordinateMap hker.le :=
  ofCentralizer_coordinateMap ..

/-- A cocharacter of `T'` is a cocharacter of `T`, through the transpose of `f`. -/
theorem cocharacter_derivedTorus_comp (hker : P.corootKer = LinearMap.ker f)
    (hf : Function.Surjective f) (y : Module.Dual ℤ (ULift.{u} (Fin s) →₀ ℤ)) :
    ((D.derivedTorus hconn hχ hker hf).cocharacter (P.mapWeight f hf hker.ge) y).comp
        (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom =
      T.cocharacter P ((P.mapWeightHom f hf hker.ge).coweightMap y) := by
  rw [cocharacter_def, derivedTorus_coordinateMap, cocharacter_def,
    BialgHom.cocharacter_comp_of_comp_eq _ (D.hom_derivedCoordinateMap_comp hker.le)]
  congr 1
  refine MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective ?_
  rw [MonoidHom.comp_apply, LinearMap.coweightCocharacter_apply,
    LinearMap.coweightCocharacter_apply]
  simp [AddMonoidHom.toMultiplicative]

/-- **The coroots of `𝒟G` are those of `G`**, on points. -/
theorem mapDomain_mkQuotient_corootPoints_derivedTorus (hker : P.corootKer = LinearMap.ker f)
    (hf : Function.Surjective f) {A : Type*} [CommRing A] [Algebra R A] (i : ι) (c : Aˣ) :
    (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom.mapDomain
        ((D.derivedTorus hconn hχ hker hf).corootPoints (P.mapWeight f hf hker.ge) i c) =
      T.corootPoints P i c := by
  have h := RootPairing.Hom.coroot_coweightMap_apply _ _ i (P.mapWeightHom f hf hker.ge)
  rw [corootPoints_def, corootPoints_def, pointsHom_apply, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp, cocharacter_derivedTorus_comp, h, pointsHom_apply,
    RootPairing.mapWeightHom_indexEquiv, Equiv.refl_symm, Equiv.refl_apply]

omit [Module.Projective R (Bialgebra.CotangentSpace R H)] in
include hχ in
/-- `Lie T ∩ Lie 𝒟G` is contained in `Lie T'`. -/
theorem mem_range_dualCotangentMap_derivedCoordinateMap (hker : P.corootKer = LinearMap.ker f)
    (hf : Function.Surjective f)
    {d : Module.Dual R (Bialgebra.CotangentSpace R (quotient H (derivedDefiningIdeal (R := R) H)))}
    (hd : Derivation.dualCotangentMap (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom d ∈
      LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom)) :
    d ∈ LinearMap.range (Derivation.dualCotangentMap (D.derivedCoordinateMap hker.le).hom) := by
  let q := (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom
  let π : H →ₐc[R] MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) := T.coordinateMap.hom
  let π' : quotient H (derivedDefiningIdeal (R := R) H) →ₐc[R]
    MonoidAlgebra R (Multiplicative (ULift.{u} (Fin s) →₀ ℤ)) :=
    (D.derivedCoordinateMap hker.le).hom
  have hπ' : π'.comp q = (MonoidAlgebra.mapDomainBialgHom R
      (AddMonoidHom.toMultiplicative f.toAddMonoidHom)).comp π := D.hom_derivedCoordinateMap_comp _
  -- The vector is the tangent vector of `T` for some derivatives `c` of the characters.
  obtain ⟨c, hc⟩ :
      Derivation.dualCotangentMap q d ∈ LinearMap.range (BialgHom.tangentVector π) := by
    obtain ⟨e, he⟩ := hd
    exact (BialgHom.mem_range_tangentVector_iff π).mpr ⟨Derivation.cotangentLinearEquiv e,
      (Derivation.cotangentLinearEquiv_dualCotangentMap ..).symm.trans (congrArg _ he)⟩
  have hcker : LinearMap.ker f ≤ LinearMap.ker c := fun ν hν ↦ by
    obtain ⟨χ, hχν⟩ := hχ ν (hker.ge hν)
    have hqχ : q χ = 1 := mkQuotient_groupLike χ
    have hπχ : π χ = MonoidAlgebra.single (.ofAdd ν) 1 := hχν
    have h := congrArg (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R H R
      (Derivation.cotangentLinearEquiv (B := R) x (χ : H))) hc
    simp only [BialgHom.cotangentLinearEquiv_tangentVector,
      Derivation.cotangentLinearEquiv_dualCotangentMap, algEquivSelf_derivationComp_apply] at h
    rw [BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom, hqχ, Derivation.map_one_eq_zero, map_zero,
      hπχ, algEquivSelf_tangentLinearEquiv_symm_single] at h
    exact h
  obtain ⟨c', rfl⟩ : ∃ c' : (ULift.{u} (Fin s) →₀ ℤ) →ₗ[ℤ] R, c' ∘ₗ f = c :=
    ⟨(LinearMap.ker f).liftQ c hcker ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap,
      LinearMap.ext fun x ↦ congrArg ((LinearMap.ker f).liftQ c hcker)
        (f.quotKerEquivOfSurjective_symm_apply hf x)⟩
  have hd' : d = BialgHom.tangentVector π' c' := by
    refine q.dualCotangentMap_injective_of_surjective (mkQuotient_surjective _ _) ?_
    rw [BialgHom.dualCotangentMap_tangentVector, hπ', BialgHom.tangentVector_mapDomainBialgHom_comp,
      ← hc]
    -- `f.toAddMonoidHom.toIntLinearMap` is `f`
    rfl
  refine ⟨BialgHom.tangentVector (.id R _) c', ?_⟩
  rw [hd']
  exact (BialgHom.dualCotangentMap_tangentVector ..).trans (by rw [BialgHom.id_comp])

/-- **The root groups of `𝒟G`.** They are the root groups `x_i` of `G`, and the root datum is
`P.mapWeight f`. -/
noncomputable def derivedRootGroups (hker : P.corootKer = LinearMap.ker f)
    (hf : Function.Surjective f) :
    (D.derivedTorus hconn hχ hker hf).RootGroups (P.mapWeight f hf hker.ge) where
  rootHom := D.derivedRootHom
  rootHom_surjective i := liftQuotient_surjective_of_surjective _ _ _ (D.rootHom_surjective i)
  hasConjugationWeight i := by
    refine .of_comp (mkQuotient_surjective H _) ?_
    rw [derivedTorus_coordinateMap, hom_derivedCoordinateMap_comp, hom_derivedRootHom_comp,
      RootPairing.mapWeight_root]
    exact (D.hasConjugationWeight i).mapDomainBialgHom_comp _
  range_sup_iSup_range_eq_top := by
    refine top_le_iff.mp fun d _ ↦ ?_
    -- Write the image of `d` in `Lie G` as `a + b`, with `a` in `Lie T` and `b` in the root spaces.
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (D.range_sup_iSup_range_eq_top.ge
      (Submodule.mem_top (x := Derivation.dualCotangentMap
        (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom d)))
    simp_rw [← D.hom_derivedRootHom_comp, Derivation.dualCotangentMap_comp, LinearMap.range_comp,
      ← Submodule.map_iSup] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    rw [← sub_add_cancel d b]
    refine Submodule.add_mem_sup ?_ hb
    rw [derivedTorus_coordinateMap]
    refine D.mem_range_dualCotangentMap_derivedCoordinateMap hχ hker hf ?_
    rwa [map_sub, ← hab, add_sub_cancel_right]
  mapDomain_mul_opposite i A _ _ a b c hc := by
    refine BialgHom.mapDomain_injective_of_surjective _ (mkQuotient_surjective H _) ?_
    have hq (j : ι) (x : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
        (mkQuotient H (derivedDefiningIdeal (R := R) H)).hom.mapDomain
            ((D.derivedRootHom j).hom.mapDomain x) = (D.rootHom j).hom.mapDomain x := by
      rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, hom_derivedRootHom_comp]
    simp only [map_mul, RootPairing.mapWeight_reflectionPerm, hq]
    rw [mapDomain_mkQuotient_corootPoints_derivedTorus]
    exact D.mapDomain_mul_opposite i A a b c hc

/-- The root groups of `𝒟G` are those of `G`. -/
@[simp]
theorem derivedRootGroups_rootHom (hker : P.corootKer = LinearMap.ker f)
    (hf : Function.Surjective f) (i : ι) :
    (D.derivedRootGroups hconn hχ hker hf).rootHom i = D.derivedRootHom i :=
  (rfl)

omit D hconn hχ in
/-- **The derived subgroup of a connected split group over a field is split.** Let `G` be connected
of finite type over a field `k` of any characteristic, with a split maximal torus `T = D(X)` and
root groups `x_i` for a reduced root datum `P`. There is a surjection `f : X → X'` of lattices with
kernel `P.corootKer` such that `D(X')` is a split maximal torus `T'` of `𝒟G`, included in `T`
through `f`, and such that the `x_i` are root groups of `𝒟G` for the root datum `P.mapWeight f`. -/
theorem exists_rootGroups_derived {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {T : SplitMaximalTorus k H r}
    [P.IsReduced] (D : T.RootGroups P) :
    ∃ (s : ℕ) (f : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin s) →₀ ℤ))
      (hf : Function.Surjective f) (hker : P.corootKer = LinearMap.ker f)
      (T' : SplitMaximalTorus k (quotient H (derivedDefiningIdeal (R := k) H)) s)
      (D' : T'.RootGroups (P.mapWeight f hf hker.ge)),
      T'.coordinateMap.hom.comp (mkQuotient H (derivedDefiningIdeal (R := k) H)).hom =
        (MonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.toMultiplicative f.toAddMonoidHom)).comp
          T.coordinateMap.hom ∧
      ∀ i, mkQuotient H (derivedDefiningIdeal (R := k) H) ≫ D'.rootHom i = D.rootHom i := by
  obtain ⟨s, f₀, hf₀, hker₀⟩ := P.exists_surjective_ker_eq_corootKer
  let e : (Fin s →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin s) →₀ ℤ) := Finsupp.domLCongr Equiv.ulift.symm
  let f := e.toLinearMap ∘ₗ f₀
  have hf : Function.Surjective f := e.surjective.comp hf₀
  have hker : P.corootKer = LinearMap.ker f := (e.ker_comp f₀ |>.trans hker₀).symm
  have hconn (E : Type u) [Field E] [IsAlgClosed E] [Algebra k E] :
      ConnectedSpace (PrimeSpectrum (E ⊗[k] H)) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k E H).mp
      (.of_connectedSpace k H)
  have hχ ν (hν : ν ∈ P.corootKer) := D.exists_groupLike_eq_single_iff_mem_corootKer.mpr hν
  exact ⟨s, f, hf, hker, D.derivedTorus hconn hχ hker hf,
    D.derivedRootGroups hconn hχ hker hf, by
      rw [derivedTorus_coordinateMap, hom_derivedCoordinateMap_comp], by simp⟩

end TauCeti.SplitMaximalTorus.RootGroups
