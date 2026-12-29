/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Isogeny.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Reductive.Isogeny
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
that restricts to the differential of an isomorphism of split maximal tori is the differential of an
isomorphism `G ≅ G'`.

This reduces the construction of homomorphisms between reductive groups to linear algebra: a
character lattice carries the information that the Lie algebra loses.

The proof considers the graph of `θ`, a Lie subalgebra of `Lie(G × G')`. It is isomorphic to
`Lie(G)`, so it is reductive, and its centre is contained in the Lie algebra of the graph of
`T → G'`. Therefore it is the Lie algebra of a connected closed subgroup `M` of `G × G'`
(`TauCeti.HopfIdeal.lieSubalgebra_lieHull_of_hasCentralRadical`). The projection `M → G` induces an
isomorphism of Lie algebras, so it is an isogeny, and `T` lifts to `M`, so it is an isomorphism
(`TauCeti.CommHopfAlgCat.IsIsogeny.isIso_of_comp_eq_coordinateMap`). Hence `M` is the graph of a
homomorphism `G → G'`.

Homomorphisms of affine groups are written contravariantly, as morphisms of coordinate Hopf
algebras.

## Main declarations

* `TauCeti.SplitMaximalTorus.existsUnique_derivationCompLieHom_eq`: a homomorphism of Lie algebras
  from a split reductive group that integrates to a homomorphism `φ` on a split maximal torus
  integrates to a unique homomorphism of groups that extends `φ`.
* `TauCeti.SplitMaximalTorus.existsUnique_iso_derivationCompLieHom_eq`: the version for
  isomorphisms.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§7.1–7.9.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 23, for homomorphisms of reductive groups that
  extend a given homomorphism of maximal tori.
-/

public section

open CategoryTheory TauCeti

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
    rw [hτ]
    rintro _ ⟨t, rfl⟩
    exact LieHom.mem_range_self γ _
  refine ⟨HopfIdeal.lieHull γ.range, HopfIdeal.geometricallyConnected_quotient_lieHull _, ?_,
    (HopfIdeal.exists_mkQuotient_comp_eq_iff_range_derivationCompLieHom_le
      (DiagonalizableGroup.geometricallyConnected_coordinateRing k _) _ τ).mpr
      (hle.trans (HopfIdeal.subset_lieSubalgebra_lieHull _))⟩
  refine (HopfIdeal.range_derivationCompLieHom_mkQuotient _).trans
    (HopfIdeal.lieSubalgebra_lieHull_of_hasCentralRadical hle fun z hz ↦ ?_)
  -- The centre of `Lie(Spec K)` is contained in the Lie algebra of `T`.
  obtain ⟨x, rfl⟩ := e.surjective z
  have hx := T.center_le_lieSubalgebra_definingIdeal hK (e.apply_mem_center_iff.mp hz)
  rw [T.lieSubalgebra_definingIdeal, LieHom.mem_range] at hx
  obtain ⟨t, rfl⟩ := hx
  exact ⟨t, DFunLike.congr_fun hτ t⟩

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
  have hq : Function.Injective (derivationCompLieHom (B := k) q.hom) :=
    derivationCompLieHom_injective_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective P I)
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
    rw [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, LieHom.comp_apply, hτ,
      LieHom.comp_apply, hγ]
  refine ⟨q ≫ inv (i ≫ q), LieHom.ext fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hsurj x
  rw [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, LieHom.comp_apply, ← hy]
  conv_lhs => rw [← hcomp hy]
  rw [← LieHom.comp_apply (derivationCompLieHom (B := k) (inv (i ≫ q)).hom),
    ← derivationCompLieHom_comp, ← _root_.CommHopfAlgCat.hom_comp, IsIso.inv_hom_id,
    CommHopfAlgCat.hom_id_eq_bialgHom_id, derivationCompLieHom_id, LieHom.id_apply]

open TauCeti.Bialgebra.TensorProduct in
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
  have hγ (x) : E (γ x) = (x, θ x) := E.apply_symm_apply _
  simp only [E, Derivation.tensorProductLieEquiv_apply, Prod.ext_iff,
    ← derivationCompLieHom_apply] at hγ
  let τ := _root_.CommHopfAlgCat.ofHom ((_root_.Bialgebra.mulBialgHom k _).comp
    (_root_.Bialgebra.TensorProduct.map T.coordinateMap.hom φ.hom))
  have : Algebra.FiniteType k (_root_.CommHopfAlgCat.of k (K ⊗[k] H)) :=
    FiniteTypeCommHopfAlgCat.tensorProduct_finiteType (FiniteTypeCommHopfAlgCat.of k K)
      (FiniteTypeCommHopfAlgCat.of k H)
  have hτ : derivationCompLieHom (B := k) τ.hom =
      γ.comp (derivationCompLieHom (B := k) T.coordinateMap.hom) := by
    refine LieHom.ext fun t ↦ E.injective ?_
    rw [LieEquiv.coe_toLieHom, Derivation.tensorProductLieEquiv_apply,
      Derivation.tensorProductLieEquiv_apply]
    simp only [← derivationCompLieHom_apply]
    rw [LieHom.comp_apply, (hγ _).1, (hγ _).2, ← LieHom.comp_apply, ← LieHom.comp_apply,
      ← LieHom.comp_apply, ← derivationCompLieHom_comp, ← derivationCompLieHom_comp, hφ,
      _root_.CommHopfAlgCat.hom_ofHom, mulBialgHom_comp_map_comp_includeLeft,
      mulBialgHom_comp_map_comp_includeRight]
  obtain ⟨g, hg⟩ := exists_derivationCompLieHom_eq_of_section hK T
    (_root_.CommHopfAlgCat.ofHom includeLeft) γ (fun x ↦ (hγ x).1) τ hτ
  let f := _root_.CommHopfAlgCat.ofHom (includeRight (R := k) (H₁ := K) (H₂ := H)) ≫ g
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
characteristic zero, let `Spec K` be a reductive group and `Spec H` a connected affine group of
finite type, with split maximal tori `T` and `T'`. Let `θ : Lie(Spec K) ≃ Lie(Spec H)` be an
isomorphism of Lie algebras whose restriction to `Lie(T)` is the differential of an isomorphism
`ψ : T ≅ T'`. Then there is a unique isomorphism `Spec K ≅ Spec H` that has differential `θ` and
extends `ψ`. -/
theorem existsUnique_iso_derivationCompLieHom_eq [Algebra.FiniteType k H] {r' : ℕ}
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (hH : geometricallyConnectedCommHopfAlgProperty k H)
    (T : SplitMaximalTorus k K r) (T' : SplitMaximalTorus k H r')
    (θ : Derivation k K (Bialgebra.CounitAlgebra k K k) ≃ₗ⁅k⁆
      Derivation k H (Bialgebra.CounitAlgebra k H k))
    (ψ : (DiagonalizableGroup.coordinateRing k
        (SplitTorus.characterGroup (ULift.{u} (Fin r')))).obj ≅
      (DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj)
    (hψ : θ.toLieHom.comp (derivationCompLieHom (B := k) T.coordinateMap.hom) =
      derivationCompLieHom (B := k) (T'.coordinateMap ≫ ψ.hom).hom) :
    ∃! e : H ≅ K, derivationCompLieHom (B := k) e.hom.hom = θ.toLieHom ∧
      e.hom ≫ T.coordinateMap = T'.coordinateMap ≫ ψ.hom := by
  obtain ⟨f, ⟨hf, hfT⟩, huniq⟩ := T.existsUnique_derivationCompLieHom_eq hK θ.toLieHom _ hψ
  have hbij : Function.Bijective (derivationCompLieHom (B := k) f.hom) := hf ▸ θ.bijective
  have hiso := CommHopfAlgCat.isIsogeny_of_injective_of_derivationCompLieHom_injective
    (CommHopfAlgCat.injective_of_surjective_differential hH _ hbij.surjective) hbij.injective
  have hHr : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H) :=
    (reductiveCommHopfAlgProperty_iff_of_isIsogeny (Q := FiniteTypeCommHopfAlgCat.of k H)
      (G := FiniteTypeCommHopfAlgCat.of k K) f hiso hK.geometricallyConnected).mpr hK
  have : IsIso f := hiso.isIso_of_comp_eq_coordinateMap hHr T' hK.geometricallyConnected
    (τ := T.coordinateMap ≫ ψ.inv) (by rw [← Category.assoc, hfT, Category.assoc, ψ.hom_inv_id,
      Category.comp_id])
  exact ⟨asIso f, ⟨hf, hfT⟩, fun e he ↦ Iso.ext (huniq e.hom he)⟩

end TauCeti.SplitMaximalTorus
