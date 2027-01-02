/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Homomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Reductive.Integration
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Surjectivity
import TauCeti.Algebra.Lie.Reductive.Pinning
import TauCeti.LinearAlgebra.Dual.FiniteIndex
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Isogeny.Basic

/-!
# The isogeny theorem for pinned reductive groups

Let `G` and `G'` be split reductive groups over a field of characteristic zero with pinnings, and
let their based root data `(P, b)` and `(P', b')` be realized on the tori of the pinnings by root
models (`TauCeti.SplitMaximalTorus.RootModel`). This file constructs the homomorphisms `G' → G`
which match the pinnings. Such a homomorphism is given by the map `u : X → X'` of character lattices
which it induces and by the simple root `σ j` of `G` to which each simple root `j` of `G'` belongs.
The only conditions are that `u` carries the root `σ j` to the root `j` and matches the
corresponding coroots. In particular every morphism of based root data is induced by exactly one
homomorphism of the pinned groups, and by a central isogeny if it is injective on both lattices.

Groups are written as coordinate Hopf algebras, so the homomorphism `G' → G` is a morphism
`φ : H ⟶ H'` from the coordinate ring of `G` to that of `G'`. The condition that it induces `u` on
the characters of the tori says that the restriction of `φ` to the tori is
`TauCeti.SplitMaximalTorus.RootModel.torusHom`.

The map `σ` need not be surjective, so the results apply to the inclusion of the Levi subgroup of a
set of simple roots, and `u` need not be injective, so they apply to homomorphisms which are not
surjective on the tori.

## Outline of the proof

The Lie algebras of `G` and `G'` are pinned
(`TauCeti.SplitMaximalTorus.RootModel.exists_isPinning`), and that of `G'` is presented by the Serre
relations. These hold for the simple root vectors `σ j` of `G`, so there is a homomorphism of Lie
algebras with the prescribed values
(`TauCeti.KacMoody.IsPinning.existsUnique_lieHom_of_finiteDimensional`). On the torus it is the
differential of the homomorphism given by `u`, so it integrates to a homomorphism of groups
(`TauCeti.SplitMaximalTorus.existsUnique_derivationCompLieHom_eq`). If `σ` is bijective and `u` is
injective with image of finite index, then the homomorphism of Lie algebras is bijective, and the
homomorphism of groups is a central isogeny.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_hom_of_lieHom`: a homomorphism of Lie algebras
  that is given on the torus by a map of character lattices integrates to a homomorphism of groups.
* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_hom`: the pinned homomorphism given by a map of
  character lattices which matches simple roots and simple coroots.
* `TauCeti.SplitMaximalTorus.RootModel.hom_mem_borel`: a pinned homomorphism maps the Borel subgroup
  of one pinning into that of the other, over any domain of characteristic zero.
* `TauCeti.SplitMaximalTorus.RootModel.exists_isCentralIsogeny`: it is a central isogeny if the
  simple roots correspond bijectively and the map of character lattices is injective with image of
  finite index.
* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_hom_of_rootPairingHom` and
  `TauCeti.SplitMaximalTorus.RootModel.exists_isCentralIsogeny_of_rootPairingHom`: the same results
  for a morphism of based root data. The second is the isogeny theorem.
* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_isPinnedHom`: the first result in terms of
  `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16 and Theorem 6.1.17.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {b : P.Base} {b' : P'.Base}
  {r r' : ℕ}

section Ring

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H H' : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.FiniteType R H']

/-- A homomorphism `θ` of Lie algebras which is given on the torus vectors by `u` restricts to the
Lie algebra of the torus as the differential of the homomorphism of tori given by `u`. -/
private theorem comp_derivationCompLieHom_coordinateMap
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H')] {T : SplitMaximalTorus R H r}
    {T' : SplitMaximalTorus R H' r'} {B : HopfIdeal R H} {B' : HopfIdeal R H'}
    (M : T.RootModel B b) (M' : T'.RootModel B' b')
    (θ : Dual R (Bialgebra.CotangentSpace R H') →ₗ⁅R⁆ Dual R (Bialgebra.CotangentSpace R H))
    (u : X →ₗ[ℤ] X') (hθ : ∀ v, θ (M'.torusVector v) = M.torusVector (v ∘ₗ u)) :
    (Derivation.cotangentDualLieEquiv.toLieHom.comp
        (θ.comp Derivation.cotangentDualLieEquiv.symm.toLieHom)).comp
          (derivationCompLieHom (B := R) T'.coordinateMap.hom) =
      derivationCompLieHom (B := R) (T.coordinateMap ≫ M.torusHom M' u).hom := by
  set f := (M'.characterEquiv.toLinearMap ∘ₗ u ∘ₗ M.characterEquiv.symm.toLinearMap).toAddMonoidHom
  refine LieHom.ext fun d ↦ ?_
  obtain ⟨c, rfl⟩ := (DiagonalizableGroup.tangentLinearEquiv R
    (ULift.{u} (Fin r') →₀ ℤ) R).symm.surjective d
  have h := congrArg (Derivation.cotangentLinearEquiv (B := R))
    (hθ (c ∘ₗ M'.characterEquiv.toLinearMap))
  have hc : ((c ∘ₗ M'.characterEquiv.toLinearMap) ∘ₗ u) ∘ₗ M.characterEquiv.symm.toLinearMap =
      c ∘ₗ f.toIntLinearMap := by ext; simp [f]
  have hc' : (c ∘ₗ M'.characterEquiv.toLinearMap) ∘ₗ M'.characterEquiv.symm.toLinearMap = c := by
    ext; simp
  rw [torusVector_apply, torusVector_apply, hc, hc',
    ← BialgHom.tangentVector_mapDomainBialgHom_comp,
    BialgHom.cotangentLinearEquiv_tangentVector] at h
  rw [LieHom.comp_apply, derivationCompLieHom_apply, derivationCompLieHom_apply,
    _root_.CommHopfAlgCat.hom_comp, hom_torusHom, ← h]
  have hd := (LinearEquiv.symm_apply_eq _).mpr
    (BialgHom.cotangentLinearEquiv_tangentVector (X := ULift.{u} (Fin r') →₀ ℤ)
      T'.coordinateMap.hom c).symm
  simp [hd]

variable [Algebra.Smooth R H] [Algebra.Smooth R H'] {p : Pinning R H r} {p' : Pinning R H' r'}
  (M : p.torus.RootModel p.borel b) (M' : p'.torus.RootModel p'.borel b')

/-- The condition on simple root vectors in terms of the bijection of all roots. -/
private theorem forall_supportEquiv_iff (f : P.Hom P')
    (hf : ∀ i ∈ b.support, f.indexEquiv i ∈ b'.support) {φ : H ⟶ H'} :
    (∀ j, Derivation.dualCotangentMap φ.hom (M'.simpleRootVector j) =
        M.simpleRootVector ((f.supportEquiv hf).symm j)) ↔
      ∀ (i : b.support) (j : b'.support), f.indexEquiv i = j →
        Derivation.dualCotangentMap φ.hom (M'.simpleRootVector j) = M.simpleRootVector i := by
  refine ⟨fun h i j hij ↦ ?_, fun h j ↦ h _ _ (by simp)⟩
  rw [h, show (f.supportEquiv hf).symm j = i from Subtype.ext (by simp [← hij])]

end Ring

section Domain

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H H' : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.FiniteType R H'] [Algebra.Smooth R H] [Algebra.Smooth R H']
  {p : Pinning R H r} {p' : Pinning R H' r'} {M : p.torus.RootModel p.borel b}
  {M' : p'.torus.RootModel p'.borel b'} {u : X →ₗ[ℤ] X'} {σ : b'.support → b.support} {φ : H ⟶ H'}

/-- **Pinned homomorphisms respect the Borel subgroups.** A homomorphism `G' → G` of pinned groups
over a domain of characteristic zero maps the Borel subgroup of `G'` into that of `G` if it
restricts to a homomorphism of the tori and carries simple root vectors to simple root vectors. -/
theorem hom_mem_borel
    (hφ : φ ≫ p'.torus.coordinateMap = p.torus.coordinateMap ≫ M.torusHom M' u)
    (hφ' : ∀ j, Derivation.dualCotangentMap φ.hom (M'.simpleRootVector j) =
      M.simpleRootVector (σ j)) {x : H} (hx : x ∈ p.borel) : φ.hom x ∈ p'.borel := by
  refine p'.torus.hom_mem_of_isSimpleRoot p'.reductive p'.isBorel p'.borel_le_torus
    (fun x hx ↦ ?_) (fun α hα y hy ↦ ?_) hx
  · rw [mem_definingIdeal, ← BialgHom.comp_apply, ← _root_.CommHopfAlgCat.hom_comp, hφ,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
      (p.torus.mem_definingIdeal x).mp (p.borel_le_torus hx), map_zero]
  · obtain ⟨c, hc⟩ := (p'.rootSpaceEquiv ⟨α, hα⟩).surjective ⟨y, hy⟩
    obtain rfl : c • p'.rootVector ⟨α, hα⟩ = y := by rw [← Pinning.coe_rootSpaceEquiv_apply, hc]
    obtain ⟨j, hj, rfl⟩ := (M'.isSimpleRoot_iff α).mp hα
    rw [← M'.simpleRootVector_eq_rootVector ⟨j, hj⟩, map_smul, hφ', map_smul]
    have hσ := ((M.isSimpleRoot_root_iff _).mpr (σ ⟨j, hj⟩).property).isPositiveRoot
    exact Submodule.smul_mem _ c <|
      ((p.torus.isPositiveRoot_iff p.borel _).mp hσ).2 _ (M.simpleRootVector_mem _)

end Domain

section Field

variable {k : Type u} [Field k] [CharZero k] {H H' : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k H']

/-- **Integrating a homomorphism of Lie algebras which comes from the tori.** Let `G` and `G'` be
groups over a field of characteristic zero with root models `M` and `M'` on split maximal tori, and
let `G'` be reductive. If a homomorphism `θ : Lie G' → Lie G` is given on the Lie algebras of the
tori by a homomorphism `u : X → X'` of the character lattices, then exactly one homomorphism
`G' → G` induces `u` on the characters and has the differential `θ`. -/
theorem existsUnique_hom_of_lieHom {T : SplitMaximalTorus k H r} {T' : SplitMaximalTorus k H' r'}
    {B : HopfIdeal k H} {B' : HopfIdeal k H'} (M : T.RootModel B b) (M' : T'.RootModel B' b')
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (θ : Dual k (Bialgebra.CotangentSpace k H') →ₗ⁅k⁆ Dual k (Bialgebra.CotangentSpace k H))
    (u : X →ₗ[ℤ] X') (hθ : ∀ v, θ (M'.torusVector v) = M.torusVector (v ∘ₗ u)) :
    ∃! φ : H ⟶ H', φ ≫ T'.coordinateMap = T.coordinateMap ≫ M.torusHom M' u ∧
      ∀ x, Derivation.dualCotangentMap φ.hom x = θ x := by
  obtain ⟨φ, hφ, huniq⟩ := T'.existsUnique_derivationCompLieHom_eq hH' _ _
    (comp_derivationCompLieHom_coordinateMap M M' θ u hθ)
  exact ⟨φ, ⟨hφ.2, (Derivation.derivationCompLieHom_eq_iff φ.hom θ).mp hφ.1⟩, fun ψ hψ ↦
    huniq ψ ⟨(Derivation.derivationCompLieHom_eq_iff ψ.hom θ).mpr hψ.2, hψ.1⟩⟩

variable [Algebra.Smooth k H] [Algebra.Smooth k H'] {p : Pinning k H r} {p' : Pinning k H' r'}
  (M : p.torus.RootModel p.borel b) (M' : p'.torus.RootModel p'.borel b')

/-- **Pinned homomorphisms from matching simple roots and coroots.** Let `G` and `G'` be reductive
groups over a field of characteristic zero with pinnings, let `u : X → X'` be a homomorphism of the
character lattices, and let `σ` map the simple roots of `G'` to simple roots of `G`. If `u` carries
the root `σ j` to the root `j` and matches the coroots of `σ j` and `j`, then exactly one
homomorphism `G' → G` induces `u` on the characters of the tori and carries the simple root vector
of `j` to that of `σ j`. -/
theorem existsUnique_hom (u : X →ₗ[ℤ] X') (σ : b'.support → b.support)
    (hroot : ∀ j : b'.support, u (P.root (σ j)) = P'.root j)
    (hcoroot : ∀ (j : b'.support) x, P'.coroot' j (u x) = P.coroot' (σ j) x) :
    ∃! φ : H ⟶ H', φ ≫ p'.torus.coordinateMap = p.torus.coordinateMap ≫ M.torusHom M' u ∧
      ∀ j, Derivation.dualCotangentMap φ.hom (M'.simpleRootVector j) =
        M.simpleRootVector (σ j) := by
  obtain ⟨F, hF⟩ := M.exists_isPinning
  obtain ⟨F', hF'⟩ := M'.exists_isPinning
  obtain ⟨θ, ⟨h, h', -⟩, -⟩ := hF'.existsUnique_lieHom_of_finiteDimensional hF.toSatisfiesRelations
    (by simp) (ψ := LinearMap.lcomp k k u) (σ := σ)
    (fun j ↦ by ext x; simp [LinearMap.lcomp_apply', hcoroot]) (fun j v ↦ by
      simp [LinearMap.lcomp_apply', hroot])
  obtain ⟨φ, ⟨hφ, hφ'⟩, -⟩ := M.existsUnique_hom_of_lieHom M'
    p'.reductive.reductiveCommHopfAlgProperty θ u
      fun v ↦ by simpa only [LinearMap.lcomp_apply'] using h v
  refine ⟨φ, ⟨hφ, fun j ↦ (hφ' _).trans (h' j)⟩, fun ψ ⟨hψ, hψ'⟩ ↦
    p'.hom_ext (hψ.trans hφ.symm) fun ⟨α, hα⟩ ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (M'.isSimpleRoot_iff α).mp hα
  rw [← M'.simpleRootVector_eq_rootVector ⟨j, hj⟩, hψ', hφ', h']

/-- **Pinned central isogenies from matching simple roots and coroots.** In the situation of
`TauCeti.SplitMaximalTorus.RootModel.existsUnique_hom`, suppose that the simple roots of the two
groups correspond bijectively and that `u` is injective with image of finite index. Then the
homomorphism `G' → G` is a central isogeny. -/
theorem exists_isCentralIsogeny (u : X →ₗ[ℤ] X') (σ : b'.support ≃ b.support)
    (hroot : ∀ j : b'.support, u (P.root (σ j)) = P'.root j)
    (hcoroot : ∀ (j : b'.support) x, P'.coroot' j (u x) = P.coroot' (σ j) x)
    (hu : Function.Injective u) [u.range.toAddSubgroup.FiniteIndex] :
    ∃ φ : H ⟶ H', CommHopfAlgCat.IsCentralIsogeny φ ∧
      φ ≫ p'.torus.coordinateMap = p.torus.coordinateMap ≫ M.torusHom M' u ∧
      ∀ j, Derivation.dualCotangentMap φ.hom (M'.simpleRootVector j) =
        M.simpleRootVector (σ j) := by
  let := DivisionRing.toRatAlgebra (R := k)
  obtain ⟨F, hF⟩ := M.exists_isPinning
  obtain ⟨F', hF'⟩ := M'.exists_isPinning
  let e : (b'.cartanRealization k).Iso (b.cartanRealization k) :=
    { indexEquiv := σ
      toLinearEquiv := .ofBijective _ (LinearMap.lcomp_bijective_of_finiteIndex (R := k) k hu)
      map_coroot j := by ext x; simp [LinearMap.lcomp_apply', hcoroot]
      root_map j v := by simp [LinearMap.lcomp_apply', hroot] }
  obtain ⟨θ, ⟨h, h'⟩, -⟩ := hF'.existsUnique_lieEquiv_of_finiteDimensional hF (by simp) e
  obtain ⟨φ, ⟨hφ, hφ'⟩, -⟩ := M.existsUnique_hom_of_lieHom M'
    p'.reductive.reductiveCommHopfAlgProperty θ.toLieHom u
      fun v ↦ by simpa [e, LinearMap.lcomp_apply'] using h v
  have hbij : Function.Bijective (derivationCompLieHom (B := k) φ.hom) := by
    rw [(Derivation.derivationCompLieHom_eq_iff φ.hom θ.toLieHom).mpr hφ']
    exact (LieEquiv.bijective _).comp (θ.bijective.comp (LieEquiv.bijective _))
  refine ⟨φ, ?_, hφ, fun j ↦ (hφ' _).trans (h' j)⟩
  exact (CommHopfAlgCat.isIsogeny_of_injective_of_derivationCompLieHom_injective
    (CommHopfAlgCat.injective_of_surjective_differential
      p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected _ hbij.surjective)
    hbij.injective).isCentralIsogeny_of_charZero
      p'.reductive.reductiveCommHopfAlgProperty.geometricallyConnected

section RootDatum

variable (f : P.Hom P') (hf : ∀ i ∈ b.support, f.indexEquiv i ∈ b'.support)

include hf in
/-- **Every morphism of based root data is induced by a unique homomorphism of pinned groups.** Let
`G` and `G'` be reductive groups over a field of characteristic zero with pinnings, and let `f` be a
morphism from the root datum of `G` to that of `G'` which maps simple roots to simple roots. Then
exactly one homomorphism `G' → G` induces `f` on the characters of the tori, maps the Borel subgroup
into the Borel subgroup, and matches the simple root vectors along `f`. The condition on the Borel
subgroups follows from the other two (`TauCeti.SplitMaximalTorus.RootModel.hom_mem_borel`). -/
theorem existsUnique_hom_of_rootPairingHom :
    ∃! φ : H ⟶ H', φ ≫ p'.torus.coordinateMap =
        p.torus.coordinateMap ≫ M.torusHom M' f.weightMap ∧
      (∀ x ∈ p.borel, φ.hom x ∈ p'.borel) ∧
      ∀ (i : b.support) (j : b'.support), f.indexEquiv i = j →
        Derivation.dualCotangentMap φ.hom (M'.simpleRootVector j) = M.simpleRootVector i := by
  simp only [← M.forall_supportEquiv_iff M' f hf]
  obtain ⟨φ, ⟨h, h'⟩, huniq⟩ := M.existsUnique_hom M' f.weightMap (f.supportEquiv hf).symm
    (by simp [RootPairing.Hom.root_weightMap_apply]) (by simp [← f.coroot'_weightMap])
  exact ⟨φ, ⟨h, fun _ ↦ hom_mem_borel h h', h'⟩, fun ψ hψ ↦ huniq ψ ⟨hψ.1, hψ.2.2⟩⟩

include hf in
/-- **Existence and uniqueness of pinned homomorphisms.** Over a field of characteristic zero,
exactly one homomorphism of pinned groups is pinned over a given morphism of root data which maps
simple roots to simple roots. -/
theorem existsUnique_isPinnedHom : ∃! φ : H ⟶ H', M.IsPinnedHom M' f φ := by
  obtain ⟨φ, ⟨h, h', h''⟩, -⟩ := M.existsUnique_hom_of_rootPairingHom M' f hf
  have hφ : M.IsPinnedHom M' f φ := ⟨f.mem_support_indexEquiv_iff hf, h, h', h''⟩
  exact ⟨φ, hφ, fun _ hψ ↦ hψ.eq hφ⟩

include hf in
/-- **The isogeny theorem for pinned reductive groups.** Let `G` and `G'` be reductive groups over a
field of characteristic zero with pinnings, and let `f` be a morphism from the root datum of `G` to
that of `G'` which maps simple roots to simple roots and is injective on weights and on coweights.
Then the homomorphism `G' → G` of pinned groups which induces `f` is a central isogeny. It is unique
by `TauCeti.SplitMaximalTorus.RootModel.existsUnique_hom_of_rootPairingHom`. -/
theorem exists_isCentralIsogeny_of_rootPairingHom (hw : Function.Injective f.weightMap)
    (hc : Function.Injective f.coweightMap) :
    ∃ φ : H ⟶ H', CommHopfAlgCat.IsCentralIsogeny φ ∧
      φ ≫ p'.torus.coordinateMap = p.torus.coordinateMap ≫ M.torusHom M' f.weightMap ∧
      (∀ x ∈ p.borel, φ.hom x ∈ p'.borel) ∧
      ∀ (i : b.support) (j : b'.support), f.indexEquiv i = j →
        Derivation.dualCotangentMap φ.hom (M'.simpleRootVector j) = M.simpleRootVector i := by
  have : Module.Finite ℤ X' := .equiv M'.characterEquiv.symm
  have := (RootPairingIsogeny.ofHom f hw hc).weightMap_finiteIndex
  rw [RootPairingIsogeny.ofHom_weightMap] at this
  obtain ⟨φ, hcentral, h, h'⟩ := M.exists_isCentralIsogeny M' f.weightMap (f.supportEquiv hf).symm
    (by simp [RootPairing.Hom.root_weightMap_apply]) (by simp [← f.coroot'_weightMap]) hw
  exact ⟨φ, hcentral, h, fun _ ↦ hom_mem_borel h h', (M.forall_supportEquiv_iff M' f hf).mp h'⟩

end RootDatum

end Field

end TauCeti.SplitMaximalTorus.RootModel
