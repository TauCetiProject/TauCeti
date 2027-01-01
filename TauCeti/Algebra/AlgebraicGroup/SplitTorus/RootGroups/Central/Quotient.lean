/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteFlat
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Central.Isogeny
public import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.Centralizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Fiberwise
import TauCeti.Algebra.AlgebraicGroup.Isogeny.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Smooth
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Reductive
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.RingTheory.Idempotents.Connected.Geometric

/-!
# Central quotients of split groups

Let `G` be a smooth affine group scheme with connected geometric fibres over a commutative ring `R`,
for instance a reductive one. Let `T = D(X)` be a split maximal torus of `G` with a system of root
groups for a root datum `P`.

* For a homomorphism `p : Λ → X`, the kernel `D(X ⧸ p(Λ))` of `T → D(Λ)` is central in `G` exactly
  when `p(Λ)` contains the roots, if `R` is nonzero.
* Let `φ : Q → P` be a morphism of root data of the same rank, injective on characters. Then the
  kernel `Z` of the corresponding homomorphism of tori is finite and central, and `G ⧸ Z` is a
  smooth affine group scheme with connected geometric fibres. It has a split maximal torus and a
  system of root groups for the root datum `Q`, both images of those of `G`. If `P` is reduced, then
  `G ⧸ Z` is reductive.

Here `Q` and `φ` are given. For a sublattice of finite index in `X` that contains the roots they are
constructed in `TauCeti.LinearAlgebra.RootSystem.Sublattice` (`RootPairing.comapWeight`,
`RootPairing.comapWeightHom`). The group `Z` need not be smooth.

For the Chevalley groups over `ℤ`, the quotient, the image of the torus and the images of the root
groups as closed subgroups are constructed in
`TauCeti.Algebra.AlgebraicGroup.Chevalley.CentralQuotient`, and we follow that construction. We work
over any base ring, and we show in addition that the quotient is smooth, that its torus is maximal,
and that its root groups are a system of root groups for `Q`.

For centrality we show that the centralizer of `D(X ⧸ p(Λ))` is `G`. The centralizer is smooth, as
`D(X ⧸ p(Λ))` is diagonalizable, so by Nakayama's lemma this can be checked on the fibres. There it
says that `D(X ⧸ p(Λ))` acts trivially on the Lie algebra.

## Main definitions

* `TauCeti.SplitMaximalTorus.torusKernel`: the subgroup `Z`, also for root data of different ranks.
* `TauCeti.SplitMaximalTorus.RootGroups.centralQuotient`,
  `TauCeti.SplitMaximalTorus.RootGroups.centralQuotientι`: the group `G ⧸ Z` and the projection.
* `TauCeti.SplitMaximalTorus.RootGroups.centralQuotientTorus`,
  `TauCeti.SplitMaximalTorus.RootGroups.centralQuotientRootGroups`: its split maximal torus and its
  root groups.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.isCentral_diagonalizableKernel_iff`: when a subgroup of `T`
  is central.
* `TauCeti.SplitMaximalTorus.RootGroups.isCentralIsogeny_centralQuotientι`,
  `TauCeti.SplitMaximalTorus.RootGroups.isShortExact_centralQuotientι`: the projection is a central
  isogeny with kernel `Z`.
* `TauCeti.SplitMaximalTorus.RootGroups.reductiveCommHopfAlgPropertyOver_centralQuotient`: the
  quotient is reductive.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and Theorem 6.1.16(1).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

universe u v w v' w'

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}

variable [Algebra.FiniteType R H] {r : ℕ} {T : SplitMaximalTorus R H r}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-! ### Central subgroups of the torus -/

section Central

/-- The case of a field of `isCentral_diagonalizableKernel`: the subgroup `D(X ⧸ p(Λ))` acts
trivially on the Lie algebra, and so it is central. -/
private theorem isCentral_diagonalizableKernel_of_field {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    {T : SplitMaximalTorus k H r} (D : T.RootGroups P) {Λ : Type*} [CommGroup Λ]
    (p : Λ →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (hp : ∀ i, .ofAdd (P.root i) ∈ p.range) :
    (T.coordinateMap.hom.diagonalizableKernel T.surjective p).IsCentral := by
  rw [BialgHom.diagonalizableKernel_def, ← BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral,
    BialgHom.diagonalizableKernelMap_def]
  refine (BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff _ _).mpr ?_
  rw [QuotientGroup.ker_mk']
  refine D.nontrivialAdjointWeights_subset_range_root.trans ?_
  rintro _ ⟨i, rfl⟩
  exact hp i

variable [Algebra.Smooth R H] (D : T.RootGroups P)
  (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
  {Λ : Type*} [CommGroup Λ] (p : Λ →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ))

include D hconn in
/-- Let `G` be a smooth affine group scheme with connected geometric fibres, and let `T = D(X)` be a
split maximal torus with a system of root groups. If the image of `p : Λ → X` contains the roots,
then the kernel of `T → D(Λ)` is central in `G`. -/
theorem isCentral_diagonalizableKernel (hp : ∀ i, .ofAdd (P.root i) ∈ p.range) :
    (T.coordinateMap.hom.diagonalizableKernel T.surjective p).IsCentral := by
  let q := T.coordinateMap.hom.diagonalizableKernelMap p
  rw [BialgHom.diagonalizableKernel_def, ← BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral]
  have hs : Algebra.Smooth R (H ⧸ (BialgHom.centralizerHopfIdeal q).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal
        (H := FiniteTypeCommHopfAlgCat.of R H) _)
  -- The centralizer is flat, so its fibres decide whether it is `G`.
  refine HopfIdeal.eq_bot_of_forall_residueField _ (BialgHom.centralizerHopfIdeal_toIdeal_fg q)
    fun x ↦ ?_
  let k := x.asIdeal.ResidueField
  have := hconn (AlgebraicClosure k)
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := k) H)) :=
    connectedSpace_primeSpectrum_tensorProduct_of_tower R k (AlgebraicClosure k) H
  -- The fibre of `D(X ⧸ p(Λ))` is the corresponding subgroup of the fibre of `T`.
  have hk := (D.baseChange k).isCentral_diagonalizableKernel_of_field p hp
  simp only [hom_baseChange_coordinateMap] at hk
  rw [← BialgHom.baseChangeHopfIdeal_diagonalizableKernel _ T.surjective,
    BialgHom.diagonalizableKernel_def, baseChangeHopfIdeal_kerOfSurjective] at hk
  exact (BialgHom.baseChangeHopfIdeal_centralizerHopfIdeal q).trans
    ((BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral _ _).mpr hk)

include D hconn in
/-- **The central subgroups `D(X ⧸ p(Λ))` of a split maximal torus.** Let `G` be a smooth affine
group scheme with connected geometric fibres over a nonzero ring, and let `T = D(X)` be a split
maximal torus with a system of root groups. For a homomorphism `p : Λ → X`, the kernel of
`T → D(Λ)` is central in `G` exactly when `p(Λ)` contains the roots. -/
theorem isCentral_diagonalizableKernel_iff [Nontrivial R] :
    (T.coordinateMap.hom.diagonalizableKernel T.surjective p).IsCentral ↔
      ∀ i, .ofAdd (P.root i) ∈ p.range :=
  ⟨fun h i ↦ T.coordinateMap.hom.mem_range_of_isNormal_diagonalizableKernel T.surjective p
    (D.hasConjugationWeight i) (D.rootHom_surjective i) h.isNormal,
    D.isCentral_diagonalizableKernel hconn p⟩

end Central

/-! ### The kernel attached to a morphism of root data -/

section Kernel

variable {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum ι' X' Y'}

variable (T) in
/-- The kernel of the homomorphism from the split maximal torus `T` to the diagonalizable group with
the characters of `Q`, for a morphism `Q → P` of root data. -/
noncomputable abbrev _root_.TauCeti.SplitMaximalTorus.torusKernel (φ : Q.Hom P) : HopfIdeal R H :=
  T.coordinateMap.hom.diagonalizableKernel T.surjective
    φ.weightMap.toAddMonoidHom.toMultiplicative

/-- Let `G` be a smooth affine group scheme with connected geometric fibres, and let `T` be a split
maximal torus with a system of root groups for `P`. Then the kernel of the homomorphism from `T`
given by a morphism `Q → P` of root data is central in `G`. The root data can have different
ranks. -/
theorem isCentral_torusKernel [Algebra.Smooth R H] (D : T.RootGroups P)
    (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
      ConnectedSpace (PrimeSpectrum (E ⊗[R] H))) (φ : Q.Hom P) : (T.torusKernel φ).IsCentral :=
  D.isCentral_diagonalizableKernel hconn _ fun i ↦ ⟨.ofAdd (Q.root (φ.indexEquiv.symm i)), by
    rw [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
      φ.root_weightMap_apply Q P, Equiv.apply_symm_apply]⟩

end Kernel

/-! ### The quotient attached to a morphism of root data -/

section Quotient

variable {ι' : Type v'} {Y' : Type w'} [AddCommGroup Y']
  {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'}

/-- The homomorphism of characters is injective, written multiplicatively. -/
private theorem toMultiplicative_weightMap_injective {φ : Q.Hom P}
    (hφ : Function.Injective φ.weightMap) :
    Function.Injective φ.weightMap.toAddMonoidHom.toMultiplicative :=
  (AddMonoidHom.toMultiplicative_injective_iff _).mpr hφ

/-- The cokernel of the homomorphism of characters is finite, because the ranks are equal. -/
private theorem finite_quotient_range_weightMap {φ : Q.Hom P}
    (hφ : Function.Injective φ.weightMap) :
    Finite (Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ⧸
      φ.weightMap.toAddMonoidHom.toMultiplicative.range) :=
  LinearMap.finite_quotient_range_toMultiplicative_iff.mpr
    (LinearMap.finiteIndex_range_of_injective hφ rfl)

variable [Algebra.Smooth R H] (D : T.RootGroups P)
  (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
  (φ : Q.Hom P) (hφ : Function.Injective φ.weightMap)

/-- **The central quotient of a split group attached to a morphism of root data.** Let `G` be a
smooth affine group scheme over `R` with connected geometric fibres, and let `T` be a split maximal
torus with a system of root groups for `P`. Let `φ` be a morphism of root data from `Q` to `P` that
is injective on characters. Then `G' = G ⧸ Z`, for `Z` the kernel of the homomorphism of tori
given by `φ`. It is a split group with root datum `Q` (`centralQuotientTorus`,
`centralQuotientRootGroups`). -/
noncomputable def centralQuotient : FiniteTypeCommHopfAlgCat.{u, u} R :=
  ⟨coinvariants (D.isCentral_torusKernel hconn φ).isNormal,
    have := finite_quotient_range_weightMap hφ
    have : Algebra.FinitePresentation R (T.torusKernel φ).coinvariants := inferInstance
    inferInstanceAs (Algebra.FiniteType R (T.torusKernel φ).coinvariants)⟩

/-- The projection of `G` onto its central quotient, on coordinate algebras. -/
noncomputable def centralQuotientι : (D.centralQuotient hconn φ hφ).obj ⟶ H :=
  coinvariantsι (D.isCentral_torusKernel hconn φ).isNormal

/-- The coordinate algebra of the central quotient consists of the coinvariants of the kernel of the
homomorphism of tori. -/
theorem centralQuotient_obj : (D.centralQuotient hconn φ hφ).obj =
    coinvariants (D.isCentral_torusKernel hconn φ).isNormal :=
  (rfl)

/-- The projection onto the central quotient is the inclusion of the coinvariants. -/
theorem centralQuotientι_def : D.centralQuotientι hconn φ hφ =
    eqToHom (D.centralQuotient_obj hconn φ hφ) ≫
      coinvariantsι (D.isCentral_torusKernel hconn φ).isNormal :=
  -- The two objects are equal by definition, so `eqToHom` is the identity.
  (Category.id_comp _).symm

/-- **The projection onto the central quotient is a central isogeny.** -/
theorem isCentralIsogeny_centralQuotientι : IsCentralIsogeny (D.centralQuotientι hconn φ hφ) :=
  have := finite_quotient_range_weightMap hφ
  isCentralIsogeny_coinvariantsι_of_finite (D.isCentral_torusKernel hconn φ)

/-- The kernel of the projection onto the central quotient is the kernel of the homomorphism of
tori. -/
@[simp]
theorem kernelHopfIdeal_centralQuotientι :
    kernelHopfIdeal (D.centralQuotientι hconn φ hφ) = T.torusKernel φ :=
  have := finite_quotient_range_weightMap hφ
  kernelHopfIdeal_coinvariantsι_of_finite (D.isCentral_torusKernel hconn φ).isNormal

/-- **The sequence `1 → Z → G → G' → 1` is exact**, for the diagonalizable group `Z` with character
group the cokernel of `φ`. -/
theorem isShortExact_centralQuotientι :
    IsShortExact (D.centralQuotientι hconn φ hφ) (_root_.CommHopfAlgCat.ofHom
      (T.coordinateMap.hom.diagonalizableKernelMap
        φ.weightMap.toAddMonoidHom.toMultiplicative)) :=
  have := finite_quotient_range_weightMap hφ
  T.coordinateMap.hom.isShortExact_coinvariantsι_diagonalizableKernelMap T.surjective _
    (D.isCentral_torusKernel hconn φ).isNormal

/-- The central quotient of a smooth group is smooth, although the kernel need not be. -/
instance algebraSmooth_centralQuotient : Algebra.Smooth R (D.centralQuotient hconn φ hφ) :=
  (D.isCentralIsogeny_centralQuotientι hconn φ hφ).isIsogeny.algebraSmooth

/-- The fibres of the central quotient are connected. -/
theorem connectedSpace_tensorProduct_centralQuotient (E : Type u) [Field E] [Algebra R E] :
    ConnectedSpace (PrimeSpectrum (E ⊗[R] D.centralQuotient hconn φ hφ)) := by
  have := hconn (AlgebraicClosure E)
  have := connectedSpace_primeSpectrum_tensorProduct_of_tower R E (AlgebraicClosure E) H
  exact (D.isCentralIsogeny_centralQuotientι hconn φ hφ).isIsogeny.connectedSpace_tensorProduct E

/-- **The split maximal torus of the central quotient**: the image of `T`, with the characters of
`Q`. -/
noncomputable def centralQuotientTorus :
    SplitMaximalTorus R (D.centralQuotient hconn φ hφ).obj r :=
  have hφ' := toMultiplicative_weightMap_injective hφ
  have hn := (D.isCentral_torusKernel hconn φ).isNormal
  T.ofIsogeny (fun k _ _ _ _ hg ↦ have := hconn k; have := IsAlgClosed.instInfinite (K := k)
      D.mem_range_mapDomain_of_forall_commute hg)
    (D.isCentralIsogeny_centralQuotientι hconn φ hφ).isIsogeny
    (T.coordinateMap.hom.quotientDiagonalizableMap T.surjective _ hφ' hn)
    (T.coordinateMap.hom.quotientDiagonalizableMap_surjective T.surjective _ hφ' hn)
    φ.weightMap.toAddMonoidHom.toMultiplicative
    (congrArg (·.hom) <| T.coordinateMap.hom.quotientDiagonalizableMap_comp_mapDomainBialgHom
      T.surjective _ hφ' hn)

/-- The split maximal torus of the central quotient is the closed subgroup
`BialgHom.quotientDiagonalizableMap` of the quotient by the kernel of the homomorphism of tori. -/
theorem centralQuotientTorus_coordinateMap :
    (D.centralQuotientTorus hconn φ hφ).coordinateMap =
      eqToHom (D.centralQuotient_obj hconn φ hφ) ≫
        T.coordinateMap.hom.quotientDiagonalizableMap T.surjective
          φ.weightMap.toAddMonoidHom.toMultiplicative
          ((AddMonoidHom.toMultiplicative_injective_iff _).mpr hφ)
          (D.isCentral_torusKernel hconn φ).isNormal :=
  -- The two objects are equal by definition, so `eqToHom` is the identity.
  (ofIsogeny_coordinateMap _ _ _ _ _ _ _).trans (Category.id_comp _).symm

/-- The projection onto the central quotient restricts to the homomorphism of tori given by `φ`. -/
@[simp]
theorem mapDomainBialgHom_comp_centralQuotientTorus_coordinateMap :
    (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      (D.centralQuotientTorus hconn φ hφ).coordinateMap.hom =
        T.coordinateMap.hom.comp (D.centralQuotientι hconn φ hφ).hom := by
  have h : (D.centralQuotientTorus hconn φ hφ).coordinateMap ≫ _root_.CommHopfAlgCat.ofHom
      (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative) =
        D.centralQuotientι hconn φ hφ ≫ T.coordinateMap := by
    rw [centralQuotientTorus_coordinateMap, centralQuotientι_def, Category.assoc, Category.assoc]
    exact congrArg (eqToHom (D.centralQuotient_obj hconn φ hφ) ≫ ·) <|
      T.coordinateMap.hom.quotientDiagonalizableMap_comp_mapDomainBialgHom T.surjective _
        (toMultiplicative_weightMap_injective hφ) (D.isCentral_torusKernel hconn φ).isNormal
  simpa only [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom] using congrArg (·.hom) h

/-- On functions, the projection onto the central quotient restricts to the homomorphism of tori
given by `φ`. -/
@[simp]
theorem mapDomainBialgHom_centralQuotientTorus_coordinateMap_apply
    (x : D.centralQuotient hconn φ hφ) :
    MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative
        ((D.centralQuotientTorus hconn φ hφ).coordinateMap.hom x) =
      T.coordinateMap.hom ((D.centralQuotientι hconn φ hφ).hom x) :=
  DFunLike.congr_fun (D.mapDomainBialgHom_comp_centralQuotientTorus_coordinateMap hconn φ hφ) x

/-- **The root groups of the central quotient**, for the root datum `Q`: the images of those of
`G`. -/
noncomputable def centralQuotientRootGroups : (D.centralQuotientTorus hconn φ hφ).RootGroups Q :=
  D.ofCentralIsogeny (D.isCentralIsogeny_centralQuotientι hconn φ hφ) hconn φ
    (D.mapDomainBialgHom_comp_centralQuotientTorus_coordinateMap hconn φ hφ)

/-- The root groups of the central quotient are those of `G`, followed by the projection. -/
@[simp]
theorem centralQuotientRootGroups_rootHom (i : ι') :
    (D.centralQuotientRootGroups hconn φ hφ).rootHom i =
      D.centralQuotientι hconn φ hφ ≫ D.rootHom (φ.indexEquiv i) :=
  D.ofCentralIsogeny_rootHom _ hconn φ _ i

/-- On points, the root groups of the central quotient are the images of those of `G`. -/
@[simp]
theorem centralQuotientRootGroups_rootPoints {A : Type*} [CommRing A] [Algebra R A] (i : ι')
    (a : Multiplicative A) :
    (D.centralQuotientRootGroups hconn φ hφ).rootPoints i a =
      (D.centralQuotientι hconn φ hφ).hom.mapDomain (D.rootPoints (φ.indexEquiv i) a) :=
  D.ofCentralIsogeny_rootPoints _ hconn φ _ i a

/-- **The central quotient is reductive** if the root datum is reduced. -/
theorem reductiveCommHopfAlgPropertyOver_centralQuotient [P.IsReduced] :
    reductiveCommHopfAlgPropertyOver R (D.centralQuotient hconn φ hφ) := by
  have := φ.isReduced_source
  refine (D.centralQuotientRootGroups hconn φ hφ).reductiveCommHopfAlgPropertyOver_iff.mpr
    ⟨inferInstance, fun k _ _ _ ↦ ?_⟩
  have : ConnectedSpace (PrimeSpectrum
      (CommHopfAlgCat.baseChange (K := k) (D.centralQuotient hconn φ hφ).obj)) :=
    D.connectedSpace_tensorProduct_centralQuotient hconn φ hφ k
  exact .of_connectedSpace k _

end Quotient

end TauCeti.SplitMaximalTorus.RootGroups
