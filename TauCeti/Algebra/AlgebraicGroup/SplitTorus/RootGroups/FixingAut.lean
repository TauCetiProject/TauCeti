/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.SimpleRoots
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Conjugation
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PointsHom
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.BaseChange
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.LinearAlgebra.Basis.IntegralCharacter
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The adjoint torus and the automorphisms which are the identity on a maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a Noetherian ring `R`,
with a system of root groups `x_i : 𝔾ₐ → G` for a root datum `P` with set of roots `Φ`. Let `G` be
flat with projective cotangent space and connected geometric fibres, for instance reductive
(`TauCeti.reductiveCommHopfAlgPropertyOver.connectedSpace_baseChange`). Let `b` be a base of `P`.
This file determines the automorphisms of `G` which are the identity on `T`. There is no hypothesis
on the characteristic.

Let `X` be the character lattice of `T = D(X)` and `ℤΦ ⊆ X` the root lattice. The kernel `Z` of
`T → D(ℤΦ)` is the intersection of the kernels of the roots, and it is central in `G`. So the torus
`T / Z = D(ℤΦ)`, the *adjoint torus*, acts on `G` by conjugation. Its rational points are the
characters `χ : ℤΦ → Rˣ`, and they need not lift to rational points of `T`. An example is
conjugation by `diag(2, 1)` on `SL₂` over `ℤ[1/2]`. The action is defined for every flat affine
group of finite type in which `Z` is central.

The main result is that the action is an isomorphism from `(T / Z)(R)` to the group of automorphisms
of `G` which are the identity on `T`
(`TauCeti.SplitMaximalTorus.RootGroups.adjointTorusEquiv`). In other words, two isomorphisms from
`G` to an affine group of finite type which carry `T` to the same torus, and agree on `T`, differ by
a unique point of `(T / Z)(R)`
(`TauCeti.SplitMaximalTorus.RootGroups.comapOfIso_eq_comapOfIso_iff_existsUnique`). For split
reductive groups this is the uniqueness part of the isomorphism theorem: an isomorphism which
induces a given isomorphism of root data is unique up to the action of `(T / Z)(R)`.

Over a field of characteristic zero, `TauCeti.SplitMaximalTorus.RootModel.fixingAutEquiv` describes
the same group for a reductive group with a root model and a Borel subgroup containing `T`. It goes
in the opposite direction, from automorphisms to characters, and sends an automorphism to the
character by which it scales the root spaces. After the identification of the root lattices this is
the inverse of the character `χ` of this file (see the conventions below). Its proof uses that
homomorphisms are determined by their differentials, which fails in positive characteristic.

## Outline of the proof

An automorphism `σ` which is the identity on `T` preserves the root spaces. They are free of rank
one, so `σ` multiplies the root vector `X_i` by a unit `c_i`. The simple roots are a basis of `ℤΦ`,
so there is a unique character `χ` of `ℤΦ` with `χ(α_i) = c_i⁻¹` for `i ∈ b`. The automorphism given
by `χ` agrees with `σ` on `T` and at the `X_i` for `i ∈ b`. Since `n α_i` is not a root for `n ≥ 2`,
the two are equal by `TauCeti.SplitMaximalTorus.RootGroups.bialgHom_ext_of_rootVector`.

## Conventions

Automorphisms are written contravariantly on the coordinate Hopf algebra `H` of `G`, as elements of
`Aut H`. As for `CommHopfAlgCat.innerAut`, the automorphism of `H` given by a point `t` acts on the
points of `G` as `g ↦ t⁻¹ g t`. So the automorphism given by `χ` multiplies the parameter of `x_i`
and the root vector `X_i` by `χ(α_i)⁻¹`.

## Main definitions

* `TauCeti.SplitMaximalTorus.adjointTorusAut`: the action of the rational points of the
  adjoint torus on `G`.
* `TauCeti.SplitMaximalTorus.RootGroups.adjointTorusEquiv`: the isomorphism from the rational points
  of the adjoint torus to the automorphisms of `G` which are the identity on `T`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.isCentralPoint_mapDomain_of_forall_mem_support` and
  `TauCeti.SplitMaximalTorus.RootGroups.isCentral_diagonalizableKernel_rootSpan`: points of `T` at
  which the simple roots are trivial are central, and the kernel `Z` of `T → D(ℤΦ)` is central.
* `TauCeti.SplitMaximalTorus.mapValue_mapDomain_adjointTorusAut`: the action on points,
  in terms of a lift to `T` over an extension.
* `TauCeti.SplitMaximalTorus.adjointTorusAut_comp_subtype`: characters which extend to
  the character lattice of `T` act by inner automorphisms.
* `TauCeti.SplitMaximalTorus.RootGroups.mapDomain_adjointTorusAut_rootPoints` and
  `TauCeti.SplitMaximalTorus.RootGroups.dualCotangentMap_adjointTorusAut_rootVector`: the action on
  the root groups and on the root vectors.
* `TauCeti.SplitMaximalTorus.RootGroups.eq_adjointTorusAut_iff`: the character of an automorphism
  which is the identity on `T`.
* `TauCeti.SplitMaximalTorus.RootGroups.comapOfIso_eq_comapOfIso_iff_existsUnique`: isomorphisms
  which agree on `T` differ by a unique point of the adjoint torus.
* `TauCeti.SplitMaximalTorus.baseChangeAction_adjointTorusAut`: compatibility with base
  change.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §3.3 and Theorem 6.1.17.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, §5 and Exposé XXIV, §1.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  {T : SplitMaximalTorus R H r}

/-! ### The action of the rational points of the adjoint torus -/

section Action

variable (P) in
/-- The inclusion of the root lattice into the character lattice, in multiplicative notation. -/
private noncomputable abbrev rootLatticeHom : Multiplicative (P.rootSpan ℤ) →*
    Multiplicative (ULift.{u} (Fin r) →₀ ℤ) :=
  (P.rootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative

variable [Module.Flat R H] (hZ : (T.coordinateMap.hom.diagonalizableKernel T.surjective
    (P.rootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative).IsCentral)

include hZ in
/-- The sequence `1 → Z → G → G / Z → 1` is exact, for `Z` the kernel of `T → D(ℤΦ)`. -/
private theorem isShortExact_coinvariantsι_rootLatticeHom :
    IsShortExact (coinvariantsι hZ.isNormal) (_root_.CommHopfAlgCat.ofHom
      (T.coordinateMap.hom.diagonalizableKernelMap (rootLatticeHom P))) :=
  T.coordinateMap.hom.isShortExact_coinvariantsι_diagonalizableKernelMap T.surjective _ _

include hZ in
/-- The kernel of `G → G / Z` is central, for `Z` the kernel of `T → D(ℤΦ)`. -/
private theorem isCentral_kernelHopfIdeal_coinvariantsι_rootLatticeHom :
    (kernelHopfIdeal (coinvariantsι hZ.isNormal)).IsCentral := by
  rw [← (isShortExact_coinvariantsι_rootLatticeHom hZ).kerOfSurjective_eq_kernelHopfIdeal]
  rwa [BialgHom.diagonalizableKernel_def] at hZ

/-- The composites `T → D(ℤΦ) → G / Z` and `T → G → G / Z` are equal, for `Z` the kernel of
`T → D(ℤΦ)`. -/
private theorem mapDomainBialgHom_comp_quotientDiagonalizableMap :
    (MonoidAlgebra.mapDomainBialgHom R (rootLatticeHom P)).comp
        (T.coordinateMap.hom.quotientDiagonalizableMap T.surjective (rootLatticeHom P)
          (P.rootSpan ℤ).injective_subtype hZ.isNormal).hom =
      T.coordinateMap.hom.comp (coinvariantsι hZ.isNormal).hom := by
  have h := T.coordinateMap.hom.quotientDiagonalizableMap_comp_mapDomainBialgHom T.surjective
    (rootLatticeHom P) (P.rootSpan ℤ).injective_subtype hZ.isNormal
  rwa [_root_.CommHopfAlgCat.hom_ext_iff, _root_.CommHopfAlgCat.hom_comp,
    _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
    _root_.CommHopfAlgCat.hom_ofHom] at h

variable (T) in
/-- **The action of the adjoint torus.** Let `T` be a split maximal torus of a flat affine group `G`
of finite type over `R`, and `ℤΦ` the root lattice of a root datum on its character lattice. Suppose
that the kernel `Z` of `T → D(ℤΦ)` is central in `G`. Then the torus `D(ℤΦ) = T / Z` acts on `G` by
conjugation. This is the action of its rational points, the characters `χ : ℤΦ → Rˣ` of the root
lattice.

On the points of `G` the automorphism of `H` given by `χ` is `g ↦ t⁻¹ g t` for any point `t` of `T`
over an extension which lifts `χ`
(`TauCeti.SplitMaximalTorus.mapValue_mapDomain_adjointTorusAut`). If `T` has root groups, `R` is
Noetherian, and `G` has connected geometric fibres and projective cotangent space, then `Z` is
central (`TauCeti.SplitMaximalTorus.RootGroups.isCentral_diagonalizableKernel_rootSpan`). -/
noncomputable def adjointTorusAut : (Multiplicative (P.rootSpan ℤ) →* Rˣ) →* Aut H :=
  centralQuotientCharacterAut (isShortExact_coinvariantsι_rootLatticeHom hZ).faithfullyFlat
    (isCentral_kernelHopfIdeal_coinvariantsι_rootLatticeHom hZ)
    (T.coordinateMap.hom.quotientDiagonalizableMap T.surjective (rootLatticeHom P)
      (P.rootSpan ℤ).injective_subtype hZ.isNormal).hom

variable (χ : Multiplicative (P.rootSpan ℤ) →* Rˣ)

/-- **The action of the adjoint torus on points.** Let `t` be a point of `T` over an extension `B`
of `A` whose values at the roots are those of `χ`. Then the automorphism given by `χ` maps
`g ∈ G(A)` to `t⁻¹ g t`, as points over `B`. Such a `t` exists for a faithfully flat extension
(`TauCeti.DiagonalizableGroup.exists_faithfullyFlat_forall_ofConv_single_eq`). -/
theorem mapValue_mapDomain_adjointTorusAut {A B : Type*} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (i : A →ₐ[R] B)
    {t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] B)}
    (ht : ∀ x : P.rootSpan ℤ, t.ofConv (.single (.ofAdd x) 1) = algebraMap R B (χ (.ofAdd x)))
    (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue i (BialgHom.mapDomain (T.adjointTorusAut hZ χ).asIso.hom.hom g) =
      (T.coordinateMap.hom.mapDomain t)⁻¹ * AlgHom.mapValue i g *
        T.coordinateMap.hom.mapDomain t :=
  mapValue_mapDomain_centralQuotientCharacterAut _ _
    (mapDomainBialgHom_comp_quotientDiagonalizableMap hZ) i (fun y ↦ ht y.toAdd) g

/-- A point of `T(R)` acts through the adjoint torus by the inner automorphism which it defines: if
the character `χ` of the root lattice is the restriction of a character `ψ` of the character lattice
of `T`, then `χ` acts as conjugation by the point `ψ` of `T`. -/
@[simp]
theorem adjointTorusAut_comp_subtype (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Rˣ) :
    T.adjointTorusAut hZ (ψ.comp (P.rootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative) =
      H.innerAut (T.coordinateMap.hom.mapDomain ((pointsMulEquiv (R := R)).symm ψ)) :=
  centralQuotientCharacterAut_comp _ _
    (mapDomainBialgHom_comp_quotientDiagonalizableMap hZ) ψ

/-- The adjoint torus acts by automorphisms which are the identity on `T`. -/
theorem adjointTorusAut_mem_fixingAut : T.adjointTorusAut hZ χ ∈ T.fixingAut :=
  T.mem_fixingAut_iff_coordinateMap_comp_eq.mpr <| comp_centralQuotientCharacterAut _ _
    (mapDomainBialgHom_comp_quotientDiagonalizableMap hZ) (P.rootSpan ℤ).injective_subtype χ

variable (S : Type u) [CommRing S] [Algebra R S]

omit [Module.Flat R H] in
variable (T) in
/-- The kernel of a homomorphism from `T` to a diagonalizable group stays central after base
change. -/
theorem isCentral_diagonalizableKernel_baseChange {L : Type*} [CommGroup L]
    {p : L →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hp : (T.coordinateMap.hom.diagonalizableKernel T.surjective p).IsCentral) :
    ((T.baseChange S).coordinateMap.hom.diagonalizableKernel
      (T.baseChange S).surjective p).IsCentral := by
  have h := isCentral_baseChangeHopfIdeal (K := S) hp
  rw [BialgHom.baseChangeHopfIdeal_diagonalizableKernel] at h
  simpa only [hom_baseChange_coordinateMap] using h

/-- **The action of the adjoint torus commutes with base change**: for an `R`-algebra `S`, the base
change to `S` of the automorphism given by `χ : ℤΦ → Rˣ` is given by the composite
`ℤΦ → Rˣ → Sˣ`. -/
theorem baseChangeAction_adjointTorusAut :
    baseChangeAction S (T.adjointTorusAut hZ) χ =
      (T.baseChange S).adjointTorusAut (T.isCentral_diagonalizableKernel_baseChange S hZ)
        ((Units.map (algebraMap R S : R →* S)).comp χ) := by
  refine aut_ext_of_mapDomain fun A _ _ g ↦ ?_
  let _ : Algebra R A := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := .of_algebraMap_eq' rfl
  obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).surjective g
  -- Over an extension where `χ` lifts to a point `t` of the torus, both are conjugation by `t⁻¹`.
  obtain ⟨B, _, _, i, t, hi, ht⟩ :=
    exists_faithfullyFlat_forall_ofConv_single_eq (p := rootLatticeHom P)
      (P.rootSpan ℤ).injective_subtype χ A
  let _ : Algebra S B := Algebra.compHom B ((i : A →+* B).comp (algebraMap S A))
  have : IsScalarTower R S B := .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  let j : A →ₐ[S] B := { toRingHom := i, commutes' := fun _ ↦ rfl }
  have hj : j.restrictScalars R = i := AlgHom.ext fun _ ↦ rfl
  have hinj : Function.Injective j := by
    rw [← AlgHom.coe_restrictScalars' R, hj]
    exact hi.injective
  -- The point `t'` of the torus over `S` with the character of `t` lifts the character over `S`.
  let t' : WithConv (MonoidAlgebra S (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[S] B) :=
    (pointsMulEquiv (R := S)).symm (pointsMulEquiv (R := R) t)
  have ht' (x : P.rootSpan ℤ) : t'.ofConv (.single (.ofAdd x) 1) =
      algebraMap S B (((Units.map (algebraMap R S : R →* S)).comp χ) (.ofAdd x)) := by
    have hx := ht (.ofAdd x)
    rw [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
      Submodule.subtype_apply] at hx
    rw [show t' = _ from pointsMulEquiv_symm_apply _, ofConv_toConv, point_single_one,
      pointsMulEquiv_apply, charOfPoint_apply_coe, hx, IsScalarTower.algebraMap_apply R S B,
      MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass]
  have hπ : (T.baseChange S).coordinateMap.hom.mapDomain t' =
      AlgHom.baseChangePointsMulEquiv (T.coordinateMap.hom.mapDomain t) := by
    rw [hom_baseChange_coordinateMap, ← MulEquiv.symm_apply_eq, ← pointsHomOfBaseChange_toAlgHom,
      pointsHomOfBaseChange_monoidAlgebraBaseChange]
  apply AlgHom.mapValue_injective hinj
  rw [mapValue_mapDomain_adjointTorusAut _ _ j ht', hπ,
    baseChangeAction_asIso_hom, hom_baseChangeMap, ← BialgHom.baseChangePointsMulEquiv_mapDomain,
    AlgHom.mapValue_baseChangePointsMulEquiv, AlgHom.mapValue_baseChangePointsMulEquiv, hj,
    mapValue_mapDomain_adjointTorusAut hZ χ i fun x ↦ ht (.ofAdd x)]
  simp only [map_mul, map_inv]

end Action

namespace RootGroups

variable (D : T.RootGroups P)

/-! ### The kernel of the roots is central -/

section Central

include D in
/-- A point `t` of `T` is central in `G` if `α_i(t) = 1` for all `i` in a base of the root datum. -/
theorem isCentralPoint_mapDomain_of_forall_mem_support [IsNoetherianRing R]
    [Module.Flat R H] [Module.Projective R (Bialgebra.CotangentSpace R H)] (b : P.Base)
    (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
    {S : Type u} [CommRing S] [Algebra R S]
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] S))
    (h : ∀ i ∈ b.support, t.ofConv (.single (.ofAdd (P.root i)) 1) = 1) :
    HopfAlgebra.IsCentralPoint (T.coordinateMap.hom.mapDomain t) := by
  rw [← (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm_apply_apply
      (T.coordinateMap.hom.mapDomain t),
    HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff,
    ← _root_.CommHopfAlgCat.innerConjugationIso_eq_refl_iff
      (H := CommHopfAlgCat.baseChange (K := S) H)]
  refine Iso.ext (_root_.CommHopfAlgCat.hom_ext ?_)
  rw [_root_.CommHopfAlgCat.innerConjugationIso_hom_hom]
  refine D.bialgHom_ext_baseChange_of_base b hconn ?_ fun i hi ↦ ?_
  · refine ((BialgHom.map_comp_pointConjugationBialgEquiv_eq_iff _ _).mpr ?_).trans
      (BialgHom.comp_id _).symm
    rw [← BialgHom.mapDomain_mapValue_apply]
    exact (Commute.all (AlgHom.mapValue _ t) _).map T.coordinateMap.hom.mapDomain
  · refine ((BialgHom.map_comp_pointConjugationBialgEquiv_eq_iff _ _).mpr ?_).trans
      (BialgHom.comp_id _).symm
    obtain ⟨a, ha⟩ := (D.range_rootPoints i).ge
      ⟨toConv (Algebra.TensorProduct.includeRight : _ →ₐ[R] S ⊗[R] _), rfl⟩
    rw [← BialgHom.mapDomain_mapValue_apply, ← ha, ← ofAdd_toAdd a, commute_iff_eq,
      D.mapDomain_mul_rootPoints]
    simp [h i hi, ← Algebra.TensorProduct.one_def]

variable [IsNoetherianRing R] [Module.Flat R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (b : P.Base)
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))

include D b hconn in
/-- **The kernel of `T → D(ℤΦ)` is central in `G`**: the intersection of the kernels of the roots is
contained in the centre. -/
theorem isCentral_diagonalizableKernel_rootSpan :
    (T.coordinateMap.hom.diagonalizableKernel T.surjective
      (P.rootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative).IsCentral := by
  refine (isCentral_iff_forall_isCentralPoint H _).mpr fun A g hg ↦ ?_
  rw [BialgHom.quotientPointsSubgroup_diagonalizableKernel, BialgHom.diagonalizableKernelMap_def,
    BialgHom.mapDomain_comp] at hg
  obtain ⟨s, rfl⟩ := hg
  refine D.isCentralPoint_mapDomain_of_forall_mem_support b hconn _ fun i _ ↦ ?_
  have hi : QuotientGroup.mk' (rootLatticeHom P).range (.ofAdd (P.root i)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨.ofAdd (P.rootSpanMem ℤ i), rfl⟩
  simp [hi, ← MonoidAlgebra.one_def]

end Central

/-! ### Automorphisms which are the identity on the torus -/

section RootVector

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- An automorphism which is the identity on `T` multiplies the root vector `X_i` by a unit. -/
theorem exists_dualCotangentMap_rootVector_eq_smul {σ : Aut H} (hσ : σ ∈ T.fixingAut) (i : ι) :
    ∃ c : Rˣ, Derivation.dualCotangentMap σ.asIso.hom.hom
        (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
      c • Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  -- On the root space, which is free of rank one, the differential is an automorphism.
  let e : R ≃ₗ[R] R := D.rootSpaceEquiv i ≪≫ₗ
    Derivation.adjointWeightSpaceEquiv (_root_.CommHopfAlgCat.ofIso σ.asIso)
      T.coordinateMap.hom _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [CommHopfAlgCat.coe_ofIso,
      T.mem_fixingAut_iff_coordinateMap_comp_eq.mp hσ]) ≪≫ₗ (D.rootSpaceEquiv i).symm
  refine ⟨e.isUnit_apply_one.unit, ?_⟩
  rw [Units.smul_def, IsUnit.unit_spec, ← D.coe_rootSpaceEquiv_apply]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply]
  refine .trans ?_ (Derivation.coe_adjointWeightSpaceEquiv_apply _ _ _ _).symm
  rw [CommHopfAlgCat.coe_ofIso, D.coe_rootSpaceEquiv_apply, one_smul]

end RootVector

/-! ### The action of the adjoint torus on the root groups -/

section Action

variable [Module.Flat R H] (hZ : (T.coordinateMap.hom.diagonalizableKernel T.surjective
    (P.rootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative).IsCentral)
  (χ : Multiplicative (P.rootSpan ℤ) →* Rˣ)

-- The target of the coordinate map is given explicitly: `simp` rewrites the carrier of
-- `coordinateHopfAlgebra R` to `SymmetricAlgebra R R`, and only then matches this left side.
/-- The automorphism given by `χ` preserves the root group `x_i`, and scales its parameter by
`χ(α_i)⁻¹`. -/
@[simp]
theorem rootHom_comp_adjointTorusAut (i : ι) :
    BialgHom.comp (C := SymmetricAlgebra R R) (D.rootHom i).hom
        (T.adjointTorusAut hZ χ).asIso.hom.hom =
      (AdditiveGroup.scaleBialgHom (↑(χ (.ofAdd (P.rootSpanMem ℤ i)))⁻¹ : R)).comp
        (D.rootHom i).hom :=
  BialgHom.HasConjugationWeight.comp_centralQuotientCharacterAut _ _
    (mapDomainBialgHom_comp_quotientDiagonalizableMap hZ) (P.rootSpan ℤ).injective_subtype χ
      (β := .ofAdd (P.rootSpanMem ℤ i)) (D.hasConjugationWeight i)

/-- **The action of the adjoint torus on the root groups**: the automorphism given by `χ` maps
`x_i(a)` to `x_i(χ(α_i)⁻¹ a)`. The attribute is `simp↓` so that `simp` applies it before it expands
`BialgHom.mapDomain`. -/
@[simp↓]
theorem mapDomain_adjointTorusAut_rootPoints {A : Type*} [CommRing A] [Algebra R A] (i : ι)
    (a : A) :
    BialgHom.mapDomain (T.adjointTorusAut hZ χ).asIso.hom.hom (D.rootPoints i (.ofAdd a)) =
      D.rootPoints i (.ofAdd ((χ (.ofAdd (P.rootSpanMem ℤ i)))⁻¹ • a)) := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    rootHom_comp_adjointTorusAut, AdditiveGroup.mapDomain_scaleBialgHom_comp, Units.smul_def,
    Algebra.smul_def]

/-- **The action of the adjoint torus on the root vectors**: the differential of the automorphism
given by `χ` multiplies the root vector `X_i` by `χ(α_i)⁻¹`. -/
@[simp]
theorem dualCotangentMap_adjointTorusAut_rootVector (i : ι) :
    Derivation.dualCotangentMap (T.adjointTorusAut hZ χ).asIso.hom.hom
        (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
      (χ (.ofAdd (P.rootSpanMem ℤ i)))⁻¹ •
        Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective R H c
  have hx := DFunLike.congr_fun (D.rootHom_comp_adjointTorusAut hZ χ i) h
  rw [BialgHom.comp_apply, BialgHom.comp_apply] at hx
  rw [Derivation.dualCotangentMap_apply_cotangentMap,
    cotangentLinearEquiv_symm_rootVector_apply_cotangentMap, hx, Units.smul_def,
    LinearMap.smul_apply, cotangentLinearEquiv_symm_rootVector_apply_cotangentMap,
    AdditiveGroup.coeff_scaleBialgHom, pow_one, smul_eq_mul]

include D in
/-- The action of the rational points of the adjoint torus on `G` is faithful. -/
theorem adjointTorusAut_injective : Function.Injective (T.adjointTorusAut hZ) := by
  refine fun χ χ' h ↦ MonoidHom.ext fun x ↦ ?_
  have key (i : ι) : χ (.ofAdd (P.rootSpanMem ℤ i)) = χ' (.ofAdd (P.rootSpanMem ℤ i)) := by
    have h1 := D.mapDomain_adjointTorusAut_rootPoints hZ χ i (1 : R)
    rw [h, mapDomain_adjointTorusAut_rootPoints] at h1
    have h2 := congrArg Multiplicative.toAdd (D.rootPoints_injective _ h1)
    rw [← inv_inj]
    exact Units.ext (by simpa [Units.smul_def] using h2.symm)
  -- The roots generate the root lattice.
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact key i
  | zero => exact (map_one χ).trans (map_one χ').symm
  | add x y hx hy h h' =>
    exact (map_mul χ (.ofAdd ⟨x, hx⟩) (.ofAdd ⟨y, hy⟩)).trans <|
      (congrArg₂ (· * ·) h h').trans (map_mul χ' _ _).symm
  | smul n x hx h =>
    exact (map_zpow χ (.ofAdd ⟨x, hx⟩) n).trans <|
      (congrArg (· ^ n) h).trans (map_zpow χ' _ n).symm

end Action

/-! ### The automorphisms which are the identity on the torus -/

section Main

variable [IsNoetherianRing R] [Module.Flat R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (b : P.Base)
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))

variable (χ : Multiplicative (P.rootSpan ℤ) →* Rˣ)

/-- **The character of an automorphism which is the identity on `T`.** Such an automorphism is given
by `χ` if and only if its differential multiplies the root vector `X_i` by `χ(α_i)⁻¹` for every `i`
in a base of the root datum. -/
theorem eq_adjointTorusAut_iff {σ : Aut H} (hσ : σ ∈ T.fixingAut) :
    σ = T.adjointTorusAut (D.isCentral_diagonalizableKernel_rootSpan b hconn) χ ↔
      ∀ i ∈ b.support,
      Derivation.dualCotangentMap σ.asIso.hom.hom
          (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
        (χ (.ofAdd (P.rootSpanMem ℤ i)))⁻¹ •
          Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  refine ⟨fun h i _ ↦ h ▸ D.dualCotangentMap_adjointTorusAut_rootVector _ χ i, fun h ↦ ?_⟩
  refine Aut.ext (Iso.ext (_root_.CommHopfAlgCat.hom_ext ?_))
  cases subsingleton_or_nontrivial R with
  | inl _ =>
    have := Module.subsingleton R H
    exact BialgHom.ext fun _ ↦ Subsingleton.elim _ _
  | inr _ =>
    have := D.finite_index
    have := b.isReduced
    have hσT := T.mem_fixingAut_iff_coordinateMap_comp_eq.mp hσ
    refine D.bialgHom_ext_of_rootVector b hconn ?_ (fun i hi ↦ ?_) fun i _ n hn ↦ ?_
    · rw [hσT, T.mem_fixingAut_iff_coordinateMap_comp_eq.mp
        (T.adjointTorusAut_mem_fixingAut _ χ)]
    · rw [dualCotangentMap_adjointTorusAut_rootVector, h i hi]
    · rw [hσT]
      exact D.adjointWeightSpace_ofAdd_root_pow_eq_bot i hn

/-- Every automorphism which is the identity on `T` is given by a rational point of the adjoint
torus. -/
theorem exists_adjointTorusAut_eq {σ : Aut H} (hσ : σ ∈ T.fixingAut) :
    ∃ χ, T.adjointTorusAut (D.isCentral_diagonalizableKernel_rootSpan b hconn) χ = σ := by
  choose c hc using D.exists_dualCotangentMap_rootVector_eq_smul hσ
  refine ⟨(b.toWeightBasisInt.charEquiv Rˣ).symm fun i ↦ (c i)⁻¹,
    ((D.eq_adjointTorusAut_iff b hconn _ hσ).mpr fun i hi ↦ ?_).symm⟩
  have hi' : P.rootSpanMem ℤ i = b.toWeightBasisInt ⟨i, hi⟩ :=
    Subtype.ext (b.coe_toWeightBasisInt_apply ⟨i, hi⟩).symm
  rw [hc, hi', Module.Basis.charEquiv_symm_apply_ofAdd_self, inv_inv]

/-- **The automorphisms which are the identity on `T` are the rational points of the adjoint
torus.** Let `G` be a flat affine group of finite type over a Noetherian ring `R`, with projective
cotangent space and connected geometric fibres, with a split maximal torus `T` and root groups. The
action of the adjoint torus `D(ℤΦ)` is an isomorphism from the group of characters `ℤΦ → Rˣ` of the
root lattice to the group of automorphisms of `G` which are the identity on `T`. -/
noncomputable def adjointTorusEquiv : (Multiplicative (P.rootSpan ℤ) →* Rˣ) ≃* T.fixingAut :=
  .ofBijective ((T.adjointTorusAut (D.isCentral_diagonalizableKernel_rootSpan b hconn)).codRestrict
      _ (T.adjointTorusAut_mem_fixingAut _))
    ⟨fun _ _ h ↦ D.adjointTorusAut_injective _ (congrArg Subtype.val h),
      fun σ ↦ (D.exists_adjointTorusAut_eq b hconn σ.property).imp fun _ ↦ Subtype.ext⟩

@[simp]
theorem coe_adjointTorusEquiv_apply :
    (D.adjointTorusEquiv b hconn χ : Aut H) =
      T.adjointTorusAut (D.isCentral_diagonalizableKernel_rootSpan b hconn) χ :=
  (rfl)

/-- The character of an automorphism which is the identity on `T`, in terms of its action on the
root vectors of the simple roots. -/
theorem adjointTorusEquiv_symm_apply_eq_iff {σ : T.fixingAut} :
    (D.adjointTorusEquiv b hconn).symm σ = χ ↔ ∀ i ∈ b.support,
      Derivation.dualCotangentMap (σ : Aut H).asIso.hom.hom
          (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
        (χ (.ofAdd (P.rootSpanMem ℤ i)))⁻¹ •
          Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  rw [MulEquiv.symm_apply_eq, Subtype.ext_iff, coe_adjointTorusEquiv_apply,
    D.eq_adjointTorusAut_iff b hconn χ σ.property]

/-- **Isomorphisms which agree on a maximal torus are unique up to the adjoint torus.** Let `f` and
`g` be isomorphisms from `G` to an affine group `G'` of finite type, written on coordinate Hopf
algebras as `L ≅ H`. They carry `T` to the same split maximal torus of `G'`, with the same
identification of its character lattice, if and only if they differ by the action of a rational
point `χ` of the adjoint torus. This point is then unique. -/
theorem comapOfIso_eq_comapOfIso_iff_existsUnique {L : CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R L] {f g : L ≅ H} :
    T.comapOfIso f = T.comapOfIso g ↔ ∃! χ,
      f = g ≪≫ (T.adjointTorusAut (D.isCentral_diagonalizableKernel_rootSpan b hconn) χ).asIso := by
  rw [T.comapOfIso_eq_comapOfIso_iff]
  refine ⟨fun ⟨σ, hσ, hf⟩ ↦ ?_, fun ⟨χ, hχ, _⟩ ↦
    ⟨_, T.adjointTorusAut_mem_fixingAut _ χ, hχ⟩⟩
  obtain ⟨χ, rfl⟩ := D.exists_adjointTorusAut_eq b hconn hσ
  refine ⟨χ, hf, fun χ' hχ' ↦ D.adjointTorusAut_injective
    (D.isCentral_diagonalizableKernel_rootSpan b hconn) (Aut.ext ?_)⟩
  exact Iso.ext ((Iso.cancel_iso_hom_left g _ _).mp (congrArg Iso.hom (hχ'.symm.trans hf)))

end Main

end RootGroups

end TauCeti.SplitMaximalTorus
