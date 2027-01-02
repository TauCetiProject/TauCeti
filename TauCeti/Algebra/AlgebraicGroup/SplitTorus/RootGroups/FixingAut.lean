/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.SimpleRoots
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Quotient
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
conjugation by `diag(2, 1)` on `SL₂` over `ℤ[1/2]`.

The main result is that the action is an isomorphism from `(T / Z)(R)` to the group of automorphisms
of `G` which are the identity on `T`
(`TauCeti.SplitMaximalTorus.RootGroups.adjointTorusEquiv`). In other words, two isomorphisms from
`G` to an affine group of finite type which carry `T` to the same torus, and agree on `T`, differ by
a unique point of `(T / Z)(R)`
(`TauCeti.SplitMaximalTorus.RootGroups.comapOfIso_eq_comapOfIso_iff_existsUnique`). For split
reductive groups this is the uniqueness part of the isomorphism theorem: an isomorphism which
induces a given isomorphism of root data is unique up to the action of `(T / Z)(R)`.

Over a field of characteristic zero, `TauCeti.SplitMaximalTorus.RootModel.fixingAutEquiv` is the
inverse description for a reductive group with a root model. Its proof uses that homomorphisms are
determined by their differentials, which fails in positive characteristic.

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

* `TauCeti.SplitMaximalTorus.RootGroups.adjointTorusAut`: the action of the rational points of the
  adjoint torus on `G`.
* `TauCeti.SplitMaximalTorus.RootGroups.adjointTorusEquiv`: the isomorphism from the rational points
  of the adjoint torus to the automorphisms of `G` which are the identity on `T`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.mapValue_mapDomain_adjointTorusAut`: the action on points,
  in terms of a lift to `T` over an extension.
* `TauCeti.SplitMaximalTorus.RootGroups.adjointTorusAut_comp_subtype`: characters which extend to
  the character lattice of `T` act by inner automorphisms.
* `TauCeti.SplitMaximalTorus.RootGroups.mapDomain_adjointTorusAut_rootPoints` and
  `TauCeti.SplitMaximalTorus.RootGroups.dualCotangentMap_adjointTorusAut_rootVector`: the action on
  the root groups and on the root vectors.
* `TauCeti.SplitMaximalTorus.RootGroups.eq_adjointTorusAut_iff`: the character of an automorphism
  which is the identity on `T`.
* `TauCeti.SplitMaximalTorus.RootGroups.comapOfIso_eq_comapOfIso_iff_existsUnique`: isomorphisms
  which agree on `T` differ by a unique point of the adjoint torus.
* `TauCeti.SplitMaximalTorus.RootGroups.baseChangeAction_adjointTorusAut`: compatibility with base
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

namespace RootGroups

variable (D : T.RootGroups P)

/-! ### The kernel of the roots is central -/

section Central

omit [Algebra.FiniteType R H] in
/-- Let `z` be a point of `G` over `S` which commutes with the points of a homomorphism
`Spec K ⟶ G` over every `S`-algebra. Then conjugation by `z`, as an automorphism of `G_S`, restricts
to the identity on `Spec K` over `S`. -/
private theorem map_comp_pointConjugationBialgEquiv {K : Type u} [CommRing K] [HopfAlgebra R K]
    (φ : H →ₐc[R] K) {S : Type u} [CommRing S] [Algebra R S] (z : WithConv (H →ₐ[R] S))
    (hz : ∀ (A : Type u) [CommRing A] [Algebra R A] (i : S →ₐ[R] A) (y : WithConv (K →ₐ[R] A)),
      Commute (AlgHom.mapValue i z) (φ.mapDomain y)) :
    (Bialgebra.TensorProduct.map (.id S S) φ).comp (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) z)).toBialgHom =
      Bialgebra.TensorProduct.map (.id S S) φ := by
  -- Compare the images of the universal point of `Spec K` over `S`.
  obtain ⟨y, hy⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := K)).surjective
    (toConv (.id S (S ⊗[R] K)))
  have key : ((Bialgebra.TensorProduct.map (.id S S) φ).comp
        (HopfAlgebra.pointConjugationBialgEquiv
          (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) z)).toBialgHom).mapDomain
            (toConv (.id S (S ⊗[R] K))) =
      (Bialgebra.TensorProduct.map (.id S S) φ).mapDomain (toConv (.id S (S ⊗[R] K))) := by
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      HopfAlgebra.mapDomain_pointConjugationBialgEquiv, ← hy,
      ← BialgHom.baseChangePointsMulEquiv_mapDomain, AlgHom.mapValue_baseChangePointsMulEquiv,
      ← map_mul, ← map_inv, ← map_mul, (hz _ _ y).eq, mul_inv_cancel_right]
  apply BialgHom.coe_toAlgHom_injective
  simpa only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp] using congrArg ofConv key

include D in
/-- A point `t` of `T` is central in `G` if `α_i(t) = 1` for all `i` in a base of the root datum. -/
private theorem isCentralPoint_mapDomain_of_forall_mem_support [IsNoetherianRing R]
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
  · refine (map_comp_pointConjugationBialgEquiv _ _ fun A _ _ j y ↦ ?_).trans
      (BialgHom.comp_id _).symm
    rw [← BialgHom.mapDomain_mapValue_apply]
    exact (Commute.all (AlgHom.mapValue j t) y).map T.coordinateMap.hom.mapDomain
  · refine (map_comp_pointConjugationBialgEquiv _ _ fun A _ _ j y ↦ ?_).trans
      (BialgHom.comp_id _).symm
    obtain ⟨a, ha⟩ := (D.range_rootPoints (A := A) i).ge ⟨y, rfl⟩
    rw [← BialgHom.mapDomain_mapValue_apply, ← ha, ← ofAdd_toAdd a, commute_iff_eq,
      D.mapDomain_mul_rootPoints]
    simp [h i hi]

end Central

/-! ### Automorphisms which are the identity on the torus -/

section RootVector

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- An automorphism which is the identity on `T` multiplies the root vector `X_i` by a unit. -/
theorem exists_dualCotangentMap_rootVector_eq_smul {σ : Aut H} (hσ : σ ∈ T.fixingAut) (i : ι) :
    ∃ c : Rˣ, Derivation.dualCotangentMap σ.asIso.hom.hom
        (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
      c • Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  have key {τ : Aut H} (hτ : τ ∈ T.fixingAut) :
      ∃ c : R, Derivation.dualCotangentMap τ.asIso.hom.hom
        (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
          c • Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
    obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective
      ⟨_, dualCotangentMap_mem_adjointWeightSpace_of_mem_fixingAut hτ
        (D.cotangentLinearEquiv_symm_rootVector_mem i)⟩
    exact ⟨c, by rw [← D.coe_rootSpaceEquiv_apply, hc]⟩
  obtain ⟨c, hc⟩ := key hσ
  obtain ⟨d, hd⟩ := key (inv_mem hσ)
  have hcd : d * c = 1 := by
    have h := Derivation.dualCotangentMap_dualCotangentMap_of_comp_eq_id
      (φ := σ⁻¹.asIso.hom.hom) (ψ := σ.asIso.hom.hom)
      (congrArg (·.hom) σ.asIso.inv_hom_id) (Derivation.cotangentLinearEquiv.symm (D.rootVector i))
    rw [hc, map_smul, hd, smul_smul] at h
    apply (D.rootSpaceEquiv i).injective
    ext1
    rw [D.coe_rootSpaceEquiv_apply, D.coe_rootSpaceEquiv_apply, mul_comm, h, one_smul]
  exact ⟨.mkOfMulEqOne c d (by rw [mul_comm, hcd]), hc⟩

end RootVector

/-! ### The action of the rational points of the adjoint torus -/

section AdjointTorus

variable (P) in
/-- The inclusion of the root lattice into the character lattice, in multiplicative notation. -/
private noncomputable abbrev rootLatticeHom : Multiplicative (P.rootSpan ℤ) →*
    Multiplicative (ULift.{u} (Fin r) →₀ ℤ) :=
  (P.rootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative

variable [IsNoetherianRing R] [Module.Flat R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (b : P.Base)
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))

include D b hconn in
/-- The kernel of `T → D(ℤΦ)` is central in `G`. -/
private theorem isCentral_diagonalizableKernel_rootLatticeHom :
    (T.coordinateMap.hom.diagonalizableKernel T.surjective (rootLatticeHom P)).IsCentral := by
  refine (isCentral_iff_forall_isCentralPoint H _).mpr fun A g hg ↦ ?_
  rw [BialgHom.quotientPointsSubgroup_diagonalizableKernel, BialgHom.diagonalizableKernelMap_def,
    BialgHom.mapDomain_comp] at hg
  obtain ⟨s, rfl⟩ := hg
  refine D.isCentralPoint_mapDomain_of_forall_mem_support b hconn _ fun i _ ↦ ?_
  have hi : QuotientGroup.mk' (rootLatticeHom P).range (.ofAdd (P.root i)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨.ofAdd (P.rootSpanMem ℤ i), rfl⟩
  simp [hi, ← MonoidAlgebra.one_def]

include D b hconn in
/-- The sequence `1 → Z → G → G / Z → 1` is exact, for `Z` the kernel of `T → D(ℤΦ)`. -/
private theorem isShortExact_coinvariantsι_rootLatticeHom :
    IsShortExact (coinvariantsι
        (D.isCentral_diagonalizableKernel_rootLatticeHom b hconn).isNormal)
      (_root_.CommHopfAlgCat.ofHom
        (T.coordinateMap.hom.diagonalizableKernelMap (rootLatticeHom P))) :=
  T.coordinateMap.hom.isShortExact_coinvariantsι_diagonalizableKernelMap T.surjective _ _

include D b hconn in
/-- The kernel of `G → G / Z` is central, for `Z` the kernel of `T → D(ℤΦ)`. -/
private theorem isCentral_kernelHopfIdeal_coinvariantsι_rootLatticeHom :
    (kernelHopfIdeal (coinvariantsι
      (D.isCentral_diagonalizableKernel_rootLatticeHom b hconn).isNormal)).IsCentral := by
  rw [← (D.isShortExact_coinvariantsι_rootLatticeHom b hconn).kerOfSurjective_eq_kernelHopfIdeal]
  have h := D.isCentral_diagonalizableKernel_rootLatticeHom b hconn
  rwa [BialgHom.diagonalizableKernel_def] at h

/-- The composites `T → D(ℤΦ) → G / Z` and `T → G → G / Z` are equal, for `Z` the kernel of
`T → D(ℤΦ)`. -/
private theorem mapDomainBialgHom_comp_quotientDiagonalizableMap :
    (MonoidAlgebra.mapDomainBialgHom R (rootLatticeHom P)).comp
        (T.coordinateMap.hom.quotientDiagonalizableMap T.surjective (rootLatticeHom P)
          (P.rootSpan ℤ).injective_subtype
          (D.isCentral_diagonalizableKernel_rootLatticeHom b hconn).isNormal).hom =
      T.coordinateMap.hom.comp (coinvariantsι
        (D.isCentral_diagonalizableKernel_rootLatticeHom b hconn).isNormal).hom :=
  congrArg (fun f : _ ⟶ _root_.CommHopfAlgCat.of R
      (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) ↦ f.hom)
    (T.coordinateMap.hom.quotientDiagonalizableMap_comp_mapDomainBialgHom T.surjective
      (rootLatticeHom P) (P.rootSpan ℤ).injective_subtype
      (D.isCentral_diagonalizableKernel_rootLatticeHom b hconn).isNormal)

/-- **The action of the adjoint torus.** Let `G` be a flat affine group of finite type over a
Noetherian ring `R`, with projective cotangent space and connected geometric fibres, with a split
maximal torus `T` and root groups. The kernel `Z` of `T → D(ℤΦ)` is central in `G`, so the torus
`D(ℤΦ) = T / Z` acts on `G` by conjugation. This is the action of its rational points, the
characters `χ : ℤΦ → Rˣ` of the root lattice.

On the points of `G` the automorphism of `H` given by `χ` is `g ↦ t⁻¹ g t` for any point `t` of `T`
over an extension which lifts `χ`
(`TauCeti.SplitMaximalTorus.RootGroups.mapValue_mapDomain_adjointTorusAut`). The root groups and the
base are used only to prove that `Z` is central, and the action does not depend on them
(`TauCeti.SplitMaximalTorus.RootGroups.adjointTorusAut_eq_adjointTorusAut`). -/
noncomputable def adjointTorusAut : (Multiplicative (P.rootSpan ℤ) →* Rˣ) →* Aut H :=
  centralQuotientCharacterAut (D.isShortExact_coinvariantsι_rootLatticeHom b hconn).faithfullyFlat
    (D.isCentral_kernelHopfIdeal_coinvariantsι_rootLatticeHom b hconn)
    (T.coordinateMap.hom.quotientDiagonalizableMap T.surjective (rootLatticeHom P)
      (P.rootSpan ℤ).injective_subtype
      (D.isCentral_diagonalizableKernel_rootLatticeHom b hconn).isNormal).hom

/-- The action of the adjoint torus does not depend on the root groups or on the base. -/
theorem adjointTorusAut_eq_adjointTorusAut (D' : T.RootGroups P) (b' : P.Base) :
    D.adjointTorusAut b hconn = D'.adjointTorusAut b' hconn :=
  -- The root groups and the base occur only in the proofs that the kernel is central.
  (rfl)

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
    AlgHom.mapValue i (BialgHom.mapDomain (D.adjointTorusAut b hconn χ).asIso.hom.hom g) =
      (T.coordinateMap.hom.mapDomain t)⁻¹ * AlgHom.mapValue i g *
        T.coordinateMap.hom.mapDomain t :=
  mapValue_mapDomain_centralQuotientCharacterAut _ _
    (D.mapDomainBialgHom_comp_quotientDiagonalizableMap b hconn) i (fun y ↦ ht y.toAdd) g

/-- A point of `T(R)` acts through the adjoint torus by the inner automorphism which it defines: if
the character `χ` of the root lattice is the restriction of a character `ψ` of the character lattice
of `T`, then `χ` acts as conjugation by the point `ψ` of `T`. -/
@[simp]
theorem adjointTorusAut_comp_subtype (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Rˣ) :
    D.adjointTorusAut b hconn (ψ.comp (P.rootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative) =
      H.innerAut (T.coordinateMap.hom.mapDomain ((pointsMulEquiv (R := R)).symm ψ)) :=
  centralQuotientCharacterAut_comp _ _
    (D.mapDomainBialgHom_comp_quotientDiagonalizableMap b hconn) ψ

/-- The adjoint torus acts by automorphisms which are the identity on `T`. -/
theorem adjointTorusAut_mem_fixingAut : D.adjointTorusAut b hconn χ ∈ T.fixingAut :=
  T.mem_fixingAut_iff_coordinateMap_comp_eq.mpr <| comp_centralQuotientCharacterAut _ _
    (D.mapDomainBialgHom_comp_quotientDiagonalizableMap b hconn) (P.rootSpan ℤ).injective_subtype χ

/-- The automorphism given by `χ` preserves the root group `x_i`, and scales its parameter by
`χ(α_i)⁻¹`. -/
theorem rootHom_comp_adjointTorusAut (i : ι) :
    (D.rootHom i).hom.comp (D.adjointTorusAut b hconn χ).asIso.hom.hom =
      (AdditiveGroup.scaleBialgHom (↑(χ (.ofAdd (P.rootSpanMem ℤ i)))⁻¹ : R)).comp
        (D.rootHom i).hom :=
  BialgHom.HasConjugationWeight.comp_centralQuotientCharacterAut _ _
    (D.mapDomainBialgHom_comp_quotientDiagonalizableMap b hconn) (P.rootSpan ℤ).injective_subtype χ
      (β := .ofAdd (P.rootSpanMem ℤ i)) (D.hasConjugationWeight i)

/-- **The action of the adjoint torus on the root groups**: the automorphism given by `χ` maps
`x_i(a)` to `x_i(χ(α_i)⁻¹ a)`. -/
theorem mapDomain_adjointTorusAut_rootPoints {A : Type*} [CommRing A] [Algebra R A] (i : ι)
    (a : A) :
    BialgHom.mapDomain (D.adjointTorusAut b hconn χ).asIso.hom.hom (D.rootPoints i (.ofAdd a)) =
      D.rootPoints i (.ofAdd ((χ (.ofAdd (P.rootSpanMem ℤ i)))⁻¹ • a)) := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    rootHom_comp_adjointTorusAut, AdditiveGroup.mapDomain_scaleBialgHom_comp, Units.smul_def,
    Algebra.smul_def]

/-- **The action of the adjoint torus on the root vectors**: the differential of the automorphism
given by `χ` multiplies the root vector `X_i` by `χ(α_i)⁻¹`. -/
@[simp]
theorem dualCotangentMap_adjointTorusAut_rootVector (i : ι) :
    Derivation.dualCotangentMap (D.adjointTorusAut b hconn χ).asIso.hom.hom
        (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
      (χ (.ofAdd (P.rootSpanMem ℤ i)))⁻¹ •
        Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective R H c
  have hx := DFunLike.congr_fun (D.rootHom_comp_adjointTorusAut b hconn χ i) h
  rw [BialgHom.comp_apply, BialgHom.comp_apply] at hx
  rw [Derivation.dualCotangentMap_apply_cotangentMap,
    cotangentLinearEquiv_symm_rootVector_apply_cotangentMap, hx, Units.smul_def,
    LinearMap.smul_apply, cotangentLinearEquiv_symm_rootVector_apply_cotangentMap,
    AdditiveGroup.coeff_scaleBialgHom, pow_one, smul_eq_mul]

/-- The action of the rational points of the adjoint torus on `G` is faithful. -/
theorem adjointTorusAut_injective : Function.Injective (D.adjointTorusAut b hconn) := by
  refine fun χ χ' h ↦ (b.toWeightBasisInt.charEquiv Rˣ).injective (funext fun i ↦ ?_)
  have hi : b.toWeightBasisInt i = P.rootSpanMem ℤ i := Subtype.ext (b.coe_toWeightBasisInt_apply i)
  have h1 := D.mapDomain_adjointTorusAut_rootPoints b hconn χ i (1 : R)
  rw [h, mapDomain_adjointTorusAut_rootPoints] at h1
  have h2 := congrArg Multiplicative.toAdd (D.rootPoints_injective _ h1)
  rw [Module.Basis.charEquiv_apply, Module.Basis.charEquiv_apply, hi, ← inv_inj]
  exact Units.ext (by simpa [Units.smul_def] using h2.symm)

/-- **The character of an automorphism which is the identity on `T`.** Such an automorphism is given
by `χ` if and only if its differential multiplies the root vector `X_i` by `χ(α_i)⁻¹` for every `i`
in a base of the root datum. -/
theorem eq_adjointTorusAut_iff {σ : Aut H} (hσ : σ ∈ T.fixingAut) :
    σ = D.adjointTorusAut b hconn χ ↔ ∀ i ∈ b.support,
      Derivation.dualCotangentMap σ.asIso.hom.hom
          (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
        (χ (.ofAdd (P.rootSpanMem ℤ i)))⁻¹ •
          Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  refine ⟨fun h i _ ↦ h ▸ D.dualCotangentMap_adjointTorusAut_rootVector b hconn χ i, fun h ↦ ?_⟩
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
        (D.adjointTorusAut_mem_fixingAut b hconn χ)]
    · rw [dualCotangentMap_adjointTorusAut_rootVector, h i hi]
    · rw [hσT]
      exact D.adjointWeightSpace_ofAdd_root_pow_eq_bot i hn

/-- Every automorphism which is the identity on `T` is given by a rational point of the adjoint
torus. -/
theorem exists_adjointTorusAut_eq {σ : Aut H} (hσ : σ ∈ T.fixingAut) :
    ∃ χ, D.adjointTorusAut b hconn χ = σ := by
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
  .ofBijective ((D.adjointTorusAut b hconn).codRestrict _ (D.adjointTorusAut_mem_fixingAut b hconn))
    ⟨fun _ _ h ↦ D.adjointTorusAut_injective b hconn (congrArg Subtype.val h),
      fun σ ↦ (D.exists_adjointTorusAut_eq b hconn σ.property).imp fun _ ↦ Subtype.ext⟩

@[simp]
theorem coe_adjointTorusEquiv_apply :
    (D.adjointTorusEquiv b hconn χ : Aut H) = D.adjointTorusAut b hconn χ :=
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
    T.comapOfIso f = T.comapOfIso g ↔ ∃! χ, f = g ≪≫ (D.adjointTorusAut b hconn χ).asIso := by
  rw [T.comapOfIso_eq_comapOfIso_iff]
  refine ⟨fun ⟨σ, hσ, hf⟩ ↦ ?_, fun ⟨χ, hχ, _⟩ ↦ ⟨_, D.adjointTorusAut_mem_fixingAut b hconn χ, hχ⟩⟩
  obtain ⟨χ, rfl⟩ := D.exists_adjointTorusAut_eq b hconn hσ
  refine ⟨χ, hf, fun χ' hχ' ↦ D.adjointTorusAut_injective b hconn (Aut.ext ?_)⟩
  exact Iso.ext ((Iso.cancel_iso_hom_left g _ _).mp (congrArg Iso.hom (hχ'.symm.trans hf)))

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S] [IsNoetherianRing S]
  (hconn' : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra S E],
    ConnectedSpace (PrimeSpectrum (E ⊗[S] CommHopfAlgCat.baseChange (K := S) H)))

/-- **The action of the adjoint torus commutes with base change**: for a Noetherian `R`-algebra `S`,
the base change to `S` of the automorphism given by `χ : ℤΦ → Rˣ` is given by the composite
`ℤΦ → Rˣ → Sˣ`. The hypothesis `hconn'` only serves to state this; it follows from `hconn`, since
the geometric fibres of `G_S` are geometric fibres of `G`. -/
theorem baseChangeAction_adjointTorusAut :
    baseChangeAction S (D.adjointTorusAut b hconn) χ =
      (D.baseChange S).adjointTorusAut b hconn'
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
  obtain ⟨t', ht'⟩ := (MonoidAlgebra.scalarTensorBialgEquiv R S).mapDomainMulEquiv.surjective
    (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) t)
  rw [BialgEquiv.mapDomainMulEquiv_apply] at ht'
  have hπ : (T.baseChange S).coordinateMap.hom.mapDomain t' =
      AlgHom.baseChangePointsMulEquiv (T.coordinateMap.hom.mapDomain t) := by
    rw [hom_baseChange_coordinateMap, BialgHom.monoidAlgebraBaseChange_def,
      BialgHom.mapDomain_comp, MonoidHom.comp_apply, ht',
      BialgHom.baseChangePointsMulEquiv_mapDomain]
  apply AlgHom.mapValue_injective (show Function.Injective j from hi.injective)
  rw [baseChangeAction_asIso_hom, hom_baseChangeMap, ← BialgHom.baseChangePointsMulEquiv_mapDomain,
    (D.baseChange S).mapValue_mapDomain_adjointTorusAut b hconn' _ j (t := t') fun x ↦ ?_, hπ,
    AlgHom.mapValue_baseChangePointsMulEquiv, AlgHom.mapValue_baseChangePointsMulEquiv,
    hj, ← map_inv, ← map_mul, ← map_mul]
  · exact congrArg _ (D.mapValue_mapDomain_adjointTorusAut b hconn χ i (fun x ↦ ht (.ofAdd x)) g)
  · have h := congr(($ht').ofConv
      (1 ⊗ₜ MonoidAlgebra.single (.ofAdd (x : ULift.{u} (Fin r) →₀ ℤ)) 1))
    have hx := ht (.ofAdd x)
    simp only [BialgHom.mapDomain_apply, AlgHom.coe_comp, BialgHom.coe_toAlgHom,
      BialgEquiv.coe_toBialgHom, Function.comp_apply, MonoidAlgebra.scalarTensorBialgEquiv_tmul,
      MonoidAlgebra.mapAlgHom_single, map_one, one_smul,
      AlgHom.baseChangePointsMulEquiv_apply_ofConv, AlgHom.liftEquiv_tmul,
      AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
      Submodule.subtype_apply, MonoidHom.coe_comp, Units.coe_map, MonoidHom.coe_ofClass] at h hx ⊢
    rw [h, hx, IsScalarTower.algebraMap_apply R S B]

end BaseChange

end AdjointTorus

end RootGroups

end TauCeti.SplitMaximalTorus
