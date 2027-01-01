/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central
import TauCeti.Algebra.AlgebraicGroup.Isogeny.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Subalgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Surjectivity
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Integrating Lie algebra homomorphisms from a reductive group

Let `G` be a split reductive group over a field of characteristic zero, with split maximal torus
`T`, and let `θ : Lie(G) → Lie(G')` be a homomorphism of Lie algebras, where `G'` is an affine group
of finite type. The map `θ` need not be the differential of a homomorphism `G → G'`: this already
fails for `SL₂` and `PGL₂`, which have the same Lie algebra, and for the multiplicative group, where
`θ` would have to be an integer. Both failures are visible on `T`. This file proves that `θ` is the
differential of a homomorphism `G → G'` as soon as its restriction to `Lie(T)` is the differential
of a homomorphism `T → G'`. Moreover, if `G'` is connected, then an isomorphism `Lie(G) ≃ Lie(G')`
that restricts to the differential of a closed immersion `T → G'`, for instance of an isomorphism of
split maximal tori, is the differential of an isomorphism `G ≅ G'`.

This reduces the construction of homomorphisms between reductive groups to linear algebra: a
character lattice carries the information that the Lie algebra loses.

The proof considers the graph of `θ`, a Lie subalgebra of `Lie(G × G')`. It is isomorphic to
`Lie(G)`, so it is reductive, and its centre is contained in the Lie algebra of the graph of
`T → G'`. Therefore it is the Lie algebra of a connected closed subgroup `M` of `G × G'`
(`TauCeti.HopfIdeal.lieSubalgebra_algebraicHullHopfIdeal_of_hasCentralRadical`). The projection
`M → G` induces an isomorphism of Lie algebras, so it is an isogeny, and `T` lifts to `M`, so it is
an isomorphism (`TauCeti.CommHopfAlgCat.IsIsogeny.isIso_of_comp_eq_coordinateMap`). Hence `M` is the
graph of a homomorphism `G → G'`. This follows the proof of Theorem 1.5 of Nahlus, where the ground
field is algebraically closed and `G` need not be reductive. There the radical of the graph is shown
to be algebraic, and here the graph itself, through the hull.

Homomorphisms of affine groups are written contravariantly, as morphisms of coordinate Hopf
algebras.

## Main declarations

* `TauCeti.SplitMaximalTorus.existsUnique_derivationCompLieHom_eq`: a homomorphism of Lie algebras
  from a split reductive group that integrates to a homomorphism `φ` on a split maximal torus
  integrates to a unique homomorphism of groups that extends `φ`.
* `TauCeti.SplitMaximalTorus.existsUnique_iso_derivationCompLieHom_eq`: the version for
  isomorphisms.
* `TauCeti.SplitMaximalTorus.existsUnique_iso_dualCotangentMap_eq`: the version for isomorphisms
  which match split maximal tori through an automorphism of the character lattice, on Lie algebras
  written as duals of cotangent spaces.

## References

* N. Nahlus, *Homomorphisms of Lie algebras of algebraic groups and analytic groups*, Canad. Math.
  Bull. 38 (1995), 352–359, Theorem 1.5, for the proof through the graph of `θ`.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§7.1–7.9.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 23, for homomorphisms of reductive groups that
  extend a given homomorphism of maximal tori.
-/

public section

open CategoryTheory Module TauCeti

open scoped TensorProduct

universe u

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {K H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k K] {r : ℕ}

/-- Let `γ` be an injective homomorphism of Lie algebras from `Lie(Spec K)` to `Lie(Spec P)` whose
restriction to a split maximal torus `T` is the differential of a homomorphism `T → Spec P`. Then
the image of `γ` is the Lie algebra of a connected closed subgroup of `Spec P` through which
`T → Spec P` factors. -/
private theorem exists_range_derivationCompLieHom_eq_range
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (T : SplitMaximalTorus k K r) {P : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k P]
    {γ : Derivation k K (Bialgebra.CounitAlgebra k K k) →ₗ⁅k⁆
      Derivation k P (Bialgebra.CounitAlgebra k P k)} (hγ : Function.Injective γ)
    {τ : P ⟶ (DiagonalizableGroup.coordinateRing k
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj}
    (hτ : derivationCompLieHom (B := k) τ.hom =
      γ.comp (derivationCompLieHom (B := k) T.coordinateMap.hom)) :
    ∃ I : HopfIdeal k P,
      geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient P I) ∧
      (derivationCompLieHom (B := k) (CommHopfAlgCat.mkQuotient P I).hom).range = γ.range ∧
      ∃ τ', CommHopfAlgCat.mkQuotient P I ≫ τ' = τ := by
  let e := γ.equivRangeOfInjective hγ
  have := hK.hasCentralRadical_lieAlgebra
  have : LieAlgebra.HasCentralRadical k γ.range := LieAlgebra.hasCentralRadical_of_equiv e
  have hle : (derivationCompLieHom (B := k) τ.hom).range ≤ γ.range := by
    rw [hτ, ← SetLike.coe_subset_coe, LieHom.coe_range, LieHom.coe_range, LieHom.coe_comp]
    exact Set.range_comp_subset_range _ _
  refine ⟨Set.algebraicHullHopfIdeal γ.range,
    Set.geometricallyConnected_quotient_algebraicHullHopfIdeal _, ?_,
    (HopfIdeal.exists_mkQuotient_comp_eq_iff_range_derivationCompLieHom_le
      (DiagonalizableGroup.geometricallyConnected_coordinateRing k _) _ τ).mpr
      (hle.trans (Set.subset_lieSubalgebra_algebraicHullHopfIdeal _))⟩
  rw [HopfIdeal.derivationCompLieHom_mkQuotient, ← HopfIdeal.lieSubalgebra_eq_range]
  refine HopfIdeal.lieSubalgebra_algebraicHullHopfIdeal_of_hasCentralRadical hle fun z hz ↦ ?_
  -- The centre of `Lie(Spec K)` is contained in the Lie algebra of `T`.
  obtain ⟨x, rfl⟩ := e.surjective z
  have hx := T.center_le_lieSubalgebra_definingIdeal hK (e.apply_mem_center_iff.mp hz)
  rw [T.lieSubalgebra_definingIdeal, LieHom.mem_range] at hx
  obtain ⟨t, rfl⟩ := hx
  have ht := DFunLike.congr_fun hτ t
  rw [LieHom.comp_apply] at ht
  exact (LieHom.mem_range _ _).mpr
    ⟨t, ht.trans (congrArg Subtype.val (LieHom.equivRangeOfInjective_apply ..)).symm⟩

/-- A homomorphism `γ` of Lie algebras from `Lie(Spec K)` that is a section of the differential of a
homomorphism onto `Spec K` integrates if its restriction to a split maximal torus does. -/
private theorem exists_derivationCompLieHom_eq_of_section
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (T : SplitMaximalTorus k K r) {P : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k P]
    (i : K ⟶ P)
    (γ : Derivation k K (Bialgebra.CounitAlgebra k K k) →ₗ⁅k⁆
      Derivation k P (Bialgebra.CounitAlgebra k P k))
    (hγ : ∀ x, derivationCompLieHom (B := k) i.hom (γ x) = x)
    (τ : P ⟶ (DiagonalizableGroup.coordinateRing k
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj)
    (hτ : derivationCompLieHom (B := k) τ.hom =
      γ.comp (derivationCompLieHom (B := k) T.coordinateMap.hom)) :
    ∃ g : P ⟶ K, derivationCompLieHom (B := k) g.hom = γ := by
  obtain ⟨I, hconn, hI, τ', hτ'⟩ := T.exists_range_derivationCompLieHom_eq_range hK
    (Function.LeftInverse.injective hγ) hτ
  let q := CommHopfAlgCat.mkQuotient P I
  have hq : Function.Injective (derivationCompLieHom (B := k) q.hom) := by
    rw [HopfIdeal.derivationCompLieHom_mkQuotient]
    exact HopfIdeal.quotientLieHom_injective I
  have hcomp {x y} (hy : derivationCompLieHom (B := k) q.hom y = γ x) :
      derivationCompLieHom (B := k) (i ≫ q).hom y = x := by
    rw [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, LieHom.comp_apply, hy, hγ]
  have hsurj (x) : ∃ y, derivationCompLieHom (B := k) q.hom y = γ x :=
    (LieHom.mem_range _ _).mp (hI.ge (LieHom.mem_range_self γ x))
  -- The closed subgroup with Lie algebra the image of `γ` maps isomorphically to `Spec K`.
  have hinj : Function.Injective (derivationCompLieHom (B := k) (i ≫ q).hom) := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
    obtain ⟨x, hx⟩ := (LieHom.mem_range _ _).mp (hI.le (LieHom.mem_range_self _ y))
    rw [hcomp hx.symm] at hy
    rw [hy, map_zero] at hx
    exact (map_eq_zero_iff _ hq).mp hx.symm
  have hiso : IsIso (i ≫ q) := by
    refine (CommHopfAlgCat.isIsogeny_of_injective_of_derivationCompLieHom_injective
      (CommHopfAlgCat.injective_of_surjective_differential hK.geometricallyConnected _
        fun x ↦ (hsurj x).imp fun _ ↦ hcomp) hinj).isIso_of_comp_eq_coordinateMap hK T hconn
      (τ := τ') ?_
    rw [Category.assoc, hτ']
    refine _root_.CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
      (DiagonalizableGroup.geometricallyConnected_coordinateRing k _) _ _ (LieHom.ext fun t ↦ ?_)
    rw [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, hτ, LieHom.comp_apply,
      LieHom.comp_apply, hγ]
  have hinv (y) : derivationCompLieHom (B := k) (inv (i ≫ q)).hom
      (derivationCompLieHom (B := k) (i ≫ q).hom y) = y := by
    have h : derivationCompLieHom (B := k) (inv (i ≫ q) ≫ i ≫ q).hom y = y := by
      rw [IsIso.inv_hom_id, CommHopfAlgCat.hom_id_eq_bialgHom_id, derivationCompLieHom_id,
        LieHom.id_apply]
    rwa [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, LieHom.comp_apply] at h
  refine ⟨q ≫ inv (i ≫ q), LieHom.ext fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hsurj x
  obtain rfl := hcomp hy
  rw [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, LieHom.comp_apply, hinv, hy]

/-- **Integration of Lie algebra homomorphisms from a reductive group.** Over a field of
characteristic zero, let `Spec K` be a reductive group with split maximal torus `T`, let `Spec H` be
an affine group of finite type, and let `θ : Lie(Spec K) → Lie(Spec H)` be a homomorphism of Lie
algebras. If the restriction of `θ` to `Lie(T)` is the differential of a homomorphism
`T → Spec H`, then there is a unique homomorphism `Spec K → Spec H` that has differential `θ` and
extends the given homomorphism on `T`. -/
theorem existsUnique_derivationCompLieHom_eq [Algebra.FiniteType k H]
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (T : SplitMaximalTorus k K r)
    (θ : Derivation k K (Bialgebra.CounitAlgebra k K k) →ₗ⁅k⁆
      Derivation k H (Bialgebra.CounitAlgebra k H k))
    (φ : H ⟶ (DiagonalizableGroup.coordinateRing k
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj)
    (hφ : θ.comp (derivationCompLieHom (B := k) T.coordinateMap.hom) =
      derivationCompLieHom (B := k) φ.hom) :
    ∃! f : H ⟶ K, derivationCompLieHom (B := k) f.hom = θ ∧ f ≫ T.coordinateMap = φ := by
  let E := Derivation.tensorProductLieEquiv (R := k) (B := k) (H₁ := K) (H₂ := H)
  -- Integrate the graph of `θ` in the product `Spec K × Spec H`.
  let γ := E.symm.toLieHom.comp (LieHom.id.prod θ)
  have hE (x) : E (γ x) = (x, θ x) := by
    rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, E.apply_symm_apply, LieHom.prod_apply,
      LieHom.id_apply]
  have hγ (x) :
      derivationCompLieHom (B := k) (_root_.CommHopfAlgCat.includeLeft K H).hom (γ x) = x ∧
        derivationCompLieHom (B := k) (_root_.CommHopfAlgCat.includeRight K H).hom (γ x) = θ x := by
    simpa only [E, Derivation.tensorProductLieEquiv_apply, Prod.mk.injEq,
      ← derivationCompLieHom_apply, _root_.CommHopfAlgCat.hom_ofHom] using hE x
  let τ := _root_.CommHopfAlgCat.tensorProductDesc T.coordinateMap φ
  have : Algebra.FiniteType k (_root_.CommHopfAlgCat.of k (K ⊗[k] H)) :=
    FiniteTypeCommHopfAlgCat.tensorProduct_finiteType (FiniteTypeCommHopfAlgCat.of k K)
      (FiniteTypeCommHopfAlgCat.of k H)
  have hτ : derivationCompLieHom (B := k) τ.hom =
      γ.comp (derivationCompLieHom (B := k) T.coordinateMap.hom) := by
    refine LieHom.ext fun t ↦ E.injective ?_
    rw [LieEquiv.coe_toLieHom, _root_.CommHopfAlgCat.tensorProductDesc_hom,
      BialgHom.tensorProductLieEquiv_derivationCompLieHom_mulBialgHom_comp_map, LieHom.comp_apply,
      hE, ← LieHom.comp_apply, hφ]
  obtain ⟨g, hg⟩ := exists_derivationCompLieHom_eq_of_section hK T
    (_root_.CommHopfAlgCat.includeLeft K H) γ (fun x ↦ (hγ x).1) τ hτ
  let f := _root_.CommHopfAlgCat.includeRight K H ≫ g
  have hf : derivationCompLieHom (B := k) f.hom = θ := LieHom.ext fun x ↦ by
    rw [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, LieHom.comp_apply, hg]
    exact (hγ x).2
  refine ⟨f, ⟨hf, ?_⟩, fun f' hf' ↦
    f'.eq_of_derivationCompLieHom_eq_of_geometricallyConnected hK.geometricallyConnected f
      (hf'.1.trans hf.symm)⟩
  refine _root_.CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
    (DiagonalizableGroup.geometricallyConnected_coordinateRing k _) _ _ ?_
  rw [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, hf, hφ]

/-- **Isomorphisms of reductive groups from isomorphisms of Lie algebras.** Over a field of
characteristic zero, let `Spec K` be a reductive group with split maximal torus `T`, let `Spec H` be
a connected affine group of finite type, and let `θ : Lie(Spec K) ≃ Lie(Spec H)` be an isomorphism
of Lie algebras. If the restriction of `θ` to `Lie(T)` is the differential of a closed immersion
`T → Spec H`, for instance of an isomorphism of `T` with a split maximal torus of `Spec H`, then
there is a unique isomorphism `Spec K ≅ Spec H` that has differential `θ` and extends the given
homomorphism on `T`. -/
theorem existsUnique_iso_derivationCompLieHom_eq [Algebra.FiniteType k H]
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (hH : geometricallyConnectedCommHopfAlgProperty k H)
    (T : SplitMaximalTorus k K r)
    (θ : Derivation k K (Bialgebra.CounitAlgebra k K k) ≃ₗ⁅k⁆
      Derivation k H (Bialgebra.CounitAlgebra k H k))
    (φ : H ⟶ (DiagonalizableGroup.coordinateRing k
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj)
    (hφs : Function.Surjective φ.hom)
    (hφ : θ.toLieHom.comp (derivationCompLieHom (B := k) T.coordinateMap.hom) =
      derivationCompLieHom (B := k) φ.hom) :
    ∃! e : H ≅ K, derivationCompLieHom (B := k) e.hom.hom = θ.toLieHom ∧
      e.hom ≫ T.coordinateMap = φ := by
  obtain ⟨f, ⟨hf, hfT⟩, huniq⟩ := T.existsUnique_derivationCompLieHom_eq hK θ.toLieHom φ hφ
  have hbij : Function.Bijective (derivationCompLieHom (B := k) f.hom) := hf ▸ θ.bijective
  have hiso := CommHopfAlgCat.isIsogeny_of_injective_of_derivationCompLieHom_injective
    (CommHopfAlgCat.injective_of_surjective_differential hH _ hbij.surjective) hbij.injective
  -- The kernel is central, so it is contained in `T`, on which the isogeny is a closed immersion.
  have hker := T.definingIdeal_le_of_isCentral hK
    (hiso.isCentralIsogeny_of_charZero hK.geometricallyConnected).isCentral_kernelHopfIdeal
  rw [T.definingIdeal_eq_kerOfSurjective] at hker
  have : IsIso f :=
    hiso.isIso_of_kerOfSurjective_le_kernelHopfIdeal T.surjective (hfT ▸ hφs) hker
  exact ⟨asIso f, ⟨hf, hfT⟩, fun e he ↦ Iso.ext (huniq e.hom he)⟩

/-- **Isomorphisms of split reductive groups from isomorphisms of Lie algebras.** Over a field of
characteristic zero, let `Spec K` be a reductive group with split maximal torus `T`, let `Spec H` be
a connected affine group of finite type with split maximal torus `T'`, and let `φ` be an
automorphism of the character lattice. Let `θ` be an isomorphism of the Lie algebras, as duals of
the cotangent spaces, which sends the tangent vector of `T` that differentiates the characters by
`c` to the tangent vector of `T'` that differentiates them by `c ∘ φ`. Then there is a unique
isomorphism `Spec K ≅ Spec H` that has differential `θ` and matches the tori through `φ`. -/
theorem existsUnique_iso_dualCotangentMap_eq [Algebra.FiniteType k H]
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (hH : geometricallyConnectedCommHopfAlgProperty k H)
    (T : SplitMaximalTorus k K r) (T' : SplitMaximalTorus k H r)
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))
    (θ : Dual k (Bialgebra.CotangentSpace k K) ≃ₗ⁅k⁆ Dual k (Bialgebra.CotangentSpace k H))
    (hθ : ∀ c, θ (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom c) =
      BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T'.coordinateMap.hom
        (c ∘ₗ φ.toIntLinearEquiv.toLinearMap)) :
    ∃! e : H ≅ K, T.comapOfIso e = T'.reindex φ ∧
      ∀ x, Derivation.dualCotangentMap e.hom.hom x = θ x := by
  let Θ := (Derivation.cotangentDualLieEquiv.symm.trans θ).trans Derivation.cotangentDualLieEquiv
  have hΘ (x) : Θ.toLieHom (Derivation.cotangentLinearEquiv (B := k) x) =
      Derivation.cotangentLinearEquiv (B := k) (θ x) := by
    simp [Θ]
  have hT : Θ.toLieHom.comp (derivationCompLieHom (B := k) T.coordinateMap.hom) =
      derivationCompLieHom (B := k) (T'.reindex φ).coordinateMap.hom := by
    refine LieHom.ext fun d ↦ ?_
    obtain ⟨c, rfl⟩ := (DiagonalizableGroup.tangentLinearEquiv k
      (ULift.{u} (Fin r) →₀ ℤ) k).symm.surjective d
    have hφ : (T'.reindex φ).coordinateMap.hom = (MonoidAlgebra.mapDomainBialgHom k
        (AddMonoidHom.toMultiplicative φ.toAddMonoidHom)).comp T'.coordinateMap.hom := by
      rw [reindex_coordinateMap, CommHopfAlgCat.hom_comp,
        SplitTorus.hom_characterCoordinateRingIso_hom, MonoidAlgebra.domCongrBialgEquiv_toBialgHom]
      -- Both sides are `mapDomainBialgHom` of the homomorphism underlying `φ`.
      rfl
    rw [LieHom.comp_apply, derivationCompLieHom_apply, derivationCompLieHom_apply, hφ,
      ← BialgHom.cotangentLinearEquiv_tangentVector, ← BialgHom.cotangentLinearEquiv_tangentVector,
      hΘ, hθ, BialgHom.tangentVector_mapDomainBialgHom_comp]
    -- Both sides compose `c` with the additive homomorphism underlying `φ`.
    rfl
  have hiff (e : H ≅ K) : (T.comapOfIso e = T'.reindex φ ∧
      ∀ x, Derivation.dualCotangentMap e.hom.hom x = θ x) ↔
      derivationCompLieHom (B := k) e.hom.hom = Θ.toLieHom ∧
        e.hom ≫ T.coordinateMap = (T'.reindex φ).coordinateMap := by
    rw [and_comm, ← comapOfIso_coordinateMap]
    refine and_congr ⟨fun h ↦ LieHom.ext fun d ↦ ?_, fun h x ↦ ?_⟩
      ⟨fun h ↦ h ▸ rfl, SplitMaximalTorus.ext⟩
    · obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (A := K) (B := k)).surjective d
      rw [hΘ, ← h, Derivation.cotangentLinearEquiv_dualCotangentMap, derivationCompLieHom_apply]
    · apply (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).injective
      rw [Derivation.cotangentLinearEquiv_dualCotangentMap, ← derivationCompLieHom_apply, h, hΘ]
  simpa only [hiff] using T.existsUnique_iso_derivationCompLieHom_eq hK hH Θ _
    (T'.reindex φ).surjective hT

end TauCeti.SplitMaximalTorus
