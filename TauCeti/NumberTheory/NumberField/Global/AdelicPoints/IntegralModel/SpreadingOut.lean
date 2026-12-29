/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GlobalPoints
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport
import TauCeti.RingTheory.Flat.Localization
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Uniqueness of integral models after enlarging the set of places

Let `R` be a Dedekind domain with fraction field `K`, and let `M` and `N` be integral models of
affine groups `G = Spec H` and `G' = Spec H'` over `K`, away from sets `S` and `S'` of places. A
homomorphism `G → G'` need not extend to the models, but it does so after enlarging `S` and `S'` by
finitely many places: there is a finite set `S₀` such that over the `T`-integers, for every `T`
containing `S₀`, `S` and `S'`, the homomorphism extends, uniquely, to a homomorphism between the
enlargements of `M` and `N` to `T`. If `G → G'` is a closed immersion, then so is the extension for
`T` large, and if it is an isomorphism, then so is the extension. In particular two integral models
of the same group become isomorphic, by a unique isomorphism compatible with the identifications of
the generic fibres, over the `T`-integers for `T` large. The sets `S` and `S'` may be infinite.

Consequently the integral points `M(𝒪_v)` and `N(𝒪_v)` of two models of the same group coincide in
`G(K_v)` for all `v` outside `S`, `S'` and a finite set, and their global points over the
`T`-integers coincide in `G(K)` for `T` large.

Two facts give the extension. First, a model need not be flat over the `S`-integers, but it becomes
flat after enlarging `S`, since a finitely generated algebra over a domain is flat after inverting
one nonzero element. The coordinate algebra of a flat model is a subalgebra of the coordinate
algebra of `G`, which makes extensions unique. Second, each function on `G` lies in this subalgebra
once `T` is large, and only the finitely many generators of the coordinate algebra of `N` have to be
considered.

As the extension is unique for `T` large, an identity between composites of homomorphisms of the
generic fibres then holds for their extensions too.

## Main declarations

* `TauCeti.IntegralModel.SIntegerModel.exists_finset_flat_enlarge`: a model becomes flat after
  enlarging `S`.
* `TauCeti.IntegralModel.SIntegerModel.existsUnique_bialgHom_of_adjoin_eq_top`: a homomorphism of
  generic fibres extends to a flat model as soon as it is integral on generators.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_existsUnique_bialgHom_enlarge`,
  `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_surjective_enlarge`: homomorphisms and
  closed immersions extend after enlarging the sets of places.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_existsUnique_bialgEquiv_enlarge_of_bialgEquiv`,
  `TauCeti.IntegralModel.SIntegerModel.exists_finset_existsUnique_bialgEquiv_enlarge`: isomorphisms
  extend, and two models of the same group become isomorphic.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_localPoints_eq`,
  `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_globalPoints_eq`: two models of the same
  group have the same integral points outside a finite set of places.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.4(2)–(3), pp. 5–6.
-/

public section

open IsDedekindDomain TensorProduct

namespace TauCeti.IntegralModel.SIntegerModel

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H H' : Type u} [CommRing H] [HopfAlgebra K H] [CommRing H']
  [HopfAlgebra K H'] {S S' : Set (HeightOneSpectrum R)}

section SamePlaces

variable (M : SIntegerModel R K H S) (N : SIntegerModel R K H' S)

/-- Let `M` and `N` be models of `G` and `G'` away from the same set of places, with `M` flat. A
homomorphism `G → G'` with coordinate map `φ` extends to a homomorphism from `M` to `N`, uniquely,
as soon as `φ` carries generators of the coordinate algebra of `N` into that of `M`. -/
theorem existsUnique_bialgHom_of_adjoin_eq_top [Module.Flat (S.integer K) M.coord]
    (φ : H' →ₐc[K] H) {s : Set N.coord} (hs : Algebra.adjoin (S.integer K) s = ⊤)
    (h : ∀ a ∈ s, ∃ b, M.genericFiberEquiv (1 ⊗ₜ b) = φ (N.genericFiberEquiv (1 ⊗ₜ a))) :
    ∃! F : N.coord →ₐc[S.integer K] M.coord,
      ∀ a, M.genericFiberEquiv (1 ⊗ₜ F a) = φ (N.genericFiberEquiv (1 ⊗ₜ a)) := by
  let ψ : K ⊗[S.integer K] N.coord →ₐc[K] K ⊗[S.integer K] M.coord :=
    (M.genericFiberEquiv.symm.toBialgHom.comp φ).comp N.genericFiberEquiv.toBialgHom
  have hψ (a : N.coord) (b : M.coord) :
      ψ (1 ⊗ₜ a) = 1 ⊗ₜ b ↔ M.genericFiberEquiv (1 ⊗ₜ b) = φ (N.genericFiberEquiv (1 ⊗ₜ a)) := by
    rw [← (EquivLike.injective M.genericFiberEquiv).eq_iff, eq_comm]
    simp [ψ]
  simpa only [hψ] using BialgHom.existsUnique_one_tmul_eq_of_adjoin_eq_top
    (FaithfulSMul.algebraMap_injective (S.integer K) K) hs ψ (by simpa only [hψ] using h)

/-- If `N` is flat, a map of coordinate algebras of models is injective when the map it induces on
the generic fibres is. -/
theorem injective_of_injective_genericFiber [Module.Flat (S.integer K) N.coord]
    {φ : H' →ₐc[K] H} (hφ : Function.Injective φ) {F : N.coord →ₐ[S.integer K] M.coord}
    (hF : ∀ a, M.genericFiberEquiv (1 ⊗ₜ F a) = φ (N.genericFiberEquiv (1 ⊗ₜ a))) :
    Function.Injective F := fun a b hab ↦
  N.genericFiberEquiv_one_tmul_injective <| hφ <| by simp only [← hF, hab]

end SamePlaces

section Enlarge

/-- Every function on `G` lies in the coordinate algebra of the enlargement of a model to `T`, for
all `T` containing a suitable finite set of places. -/
theorem exists_finset_forall_exists_enlarge_eq (M : SIntegerModel R K H S) (h : H) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K],
        ∃ a, (M.enlarge T).genericFiberEquiv (1 ⊗ₜ a) = h := by
  classical
  obtain ⟨y, rfl⟩ := EquivLike.surjective M.genericFiberEquiv h
  induction y using TensorProduct.inductionOn with
  | tmul k a =>
    obtain ⟨S₀, hS₀⟩ := Finset.exists_finset_forall_subset_integer (R := R) {k}
    exact ⟨S₀, fun T hT _ _ ↦ ⟨(⟨k, hS₀ T hT (by simp)⟩ : T.integer K) ⊗ₜ[S.integer K] a,
      M.enlarge_genericFiberEquiv_one_tmul_tmul T _ a⟩⟩
  | add y z hy hz =>
    obtain ⟨S₁, h₁⟩ := hy
    obtain ⟨S₂, h₂⟩ := hz
    refine ⟨S₁ ∪ S₂, fun T hT _ _ ↦ ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at hT
    obtain ⟨a, ha⟩ := h₁ T hT.1
    obtain ⟨b, hb⟩ := h₂ T hT.2
    exact ⟨a + b, by rw [TensorProduct.tmul_add, map_add, ha, hb, map_add]⟩

/-- **Integral models are generically flat.** The enlargement of an integral model to `T` is flat
over the `T`-integers for all `T` containing a suitable finite set of places. -/
theorem exists_finset_flat_enlarge (M : SIntegerModel R K H S) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K],
        Module.Flat (T.integer K) (M.enlarge T).coord := by
  obtain ⟨r, hr, _⟩ := Module.exists_flat_localizedModule_away_of_finiteType
    (A := S.integer K) (B := M.coord) M.coord
  obtain ⟨S₀, hS₀⟩ := Finset.exists_finset_forall_subset_integer (R := R) {(r : K)⁻¹}
  refine ⟨S₀, fun T hT _ _ ↦ .baseChange_of_isUnit_algebraMap r M.coord (T.integer K) ?_⟩
  -- `r` is a unit in the `T`-integers, as they contain `r⁻¹`.
  refine .of_mul_eq_one ⟨(r : K)⁻¹, hS₀ T hT (by simp)⟩ <|
    FaithfulSMul.algebraMap_injective (T.integer K) K ?_
  rw [map_mul, ← IsScalarTower.algebraMap_apply, map_one]
  exact mul_inv_cancel₀ (by simpa using hr)

/-- **Homomorphisms spread out.** Let `M` and `N` be integral models of `G` and `G'`. A homomorphism
`G → G'` with coordinate map `φ` extends uniquely to a homomorphism between the enlargements of `M`
and `N` to `T`, for all `T` containing a suitable finite set of places (Conrad, Theorem 3.4(2)). -/
theorem exists_finset_existsUnique_bialgHom_enlarge (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H' S') (φ : H' →ₐc[K] H) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K]
        [Algebra (S'.integer K) (T.integer K)] [IsScalarTower (S'.integer K) (T.integer K) K],
        ∃! F : (N.enlarge T).coord →ₐc[T.integer K] (M.enlarge T).coord, ∀ a,
          (M.enlarge T).genericFiberEquiv (1 ⊗ₜ F a) =
            φ ((N.enlarge T).genericFiberEquiv (1 ⊗ₜ a)) := by
  classical
  obtain ⟨S₁, hS₁⟩ := M.exists_finset_flat_enlarge
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (S'.integer K) N.coord).FG)
  choose S₂ hS₂ using M.exists_finset_forall_exists_enlarge_eq
  refine ⟨S₁ ∪ t.biUnion fun a ↦ S₂ (φ (N.genericFiberEquiv (1 ⊗ₜ a))), fun T hT _ _ _ _ ↦ ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at hT
  have := hS₁ T hT.1
  refine existsUnique_bialgHom_of_adjoin_eq_top _ _ φ (N.adjoin_one_tmul_image_enlarge T ht) ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [enlarge_genericFiberEquiv_one_tmul]
  exact hS₂ _ T ((Finset.coe_subset.2 (Finset.subset_biUnion_of_mem _ ha)).trans hT.2)

/-- **Closed immersions spread out.** Let `M` and `N` be integral models of `G` and `G'`, and let
`G → G'` be a closed immersion, that is, a homomorphism with surjective coordinate map `φ`. For all
`T` containing a suitable finite set of places, every extension of `G → G'` to the enlargements of
`M` and `N` to `T` is a closed immersion. -/
theorem exists_finset_forall_surjective_enlarge (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H' S') {φ : H' →ₐc[K] H} (hφ : Function.Surjective φ) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K]
        [Algebra (S'.integer K) (T.integer K)] [IsScalarTower (S'.integer K) (T.integer K) K]
        (F : (N.enlarge T).coord →ₐ[T.integer K] (M.enlarge T).coord),
        (∀ a, (M.enlarge T).genericFiberEquiv (1 ⊗ₜ F a) =
          φ ((N.enlarge T).genericFiberEquiv (1 ⊗ₜ a))) → Function.Surjective F := by
  classical
  obtain ⟨S₁, hS₁⟩ := M.exists_finset_flat_enlarge
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (S.integer K) M.coord).FG)
  choose ψ hψ using hφ
  choose S₂ hS₂ using N.exists_finset_forall_exists_enlarge_eq
  refine ⟨S₁ ∪ t.biUnion fun a ↦ S₂ (ψ (M.genericFiberEquiv (1 ⊗ₜ a))), fun T hT _ _ _ _ F hF ↦ ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at hT
  have := hS₁ T hT.1
  rw [← AlgHom.range_eq_top, eq_top_iff, ← M.adjoin_one_tmul_image_enlarge T ht,
    Algebra.adjoin_le_iff]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb⟩ := hS₂ (ψ (M.genericFiberEquiv (1 ⊗ₜ a))) T
    ((Finset.coe_subset.2 (Finset.subset_biUnion_of_mem _ ha)).trans hT.2)
  exact ⟨b, (M.enlarge T).genericFiberEquiv_one_tmul_injective (by simp [hF, hb, hψ])⟩

/-- **Isomorphisms spread out.** Let `M` and `N` be integral models of `G` and `G'`. An isomorphism
`G ≃ G'` with coordinate map `φ` extends uniquely to an isomorphism between the enlargements of `M`
and `N` to `T`, for all `T` containing a suitable finite set of places. -/
theorem exists_finset_existsUnique_bialgEquiv_enlarge_of_bialgEquiv (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H' S') (φ : H' ≃ₐc[K] H) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K]
        [Algebra (S'.integer K) (T.integer K)] [IsScalarTower (S'.integer K) (T.integer K) K],
        ∃! e : (N.enlarge T).coord ≃ₐc[T.integer K] (M.enlarge T).coord, ∀ a,
          (M.enlarge T).genericFiberEquiv (1 ⊗ₜ e a) =
            φ ((N.enlarge T).genericFiberEquiv (1 ⊗ₜ a)) := by
  classical
  obtain ⟨S₁, h₁⟩ := M.exists_finset_existsUnique_bialgHom_enlarge N φ.toBialgHom
  obtain ⟨S₂, h₂⟩ := M.exists_finset_forall_surjective_enlarge N
    (φ := φ.toBialgHom) (EquivLike.surjective φ)
  obtain ⟨S₃, h₃⟩ := N.exists_finset_flat_enlarge
  obtain ⟨S₄, h₄⟩ := M.exists_finset_flat_enlarge
  refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄, fun T hT _ _ _ _ ↦ ?_⟩
  simp only [Finset.coe_union, Set.union_subset_iff] at hT
  have := h₃ T hT.1.2
  have := h₄ T hT.2
  obtain ⟨F, hF, -⟩ := h₁ T hT.1.1.1
  have hbij : Function.Bijective F :=
    ⟨injective_of_injective_genericFiber _ _ (φ := φ.toBialgHom) (EquivLike.injective φ)
      (F := F.toAlgHom) hF, h₂ T hT.1.1.2 F.toAlgHom hF⟩
  exact ⟨.ofBijective F hbij, hF, fun e he ↦ BialgEquiv.ext fun a ↦
    (M.enlarge T).genericFiberEquiv_one_tmul_injective ((he a).trans (hF a).symm)⟩

/-- **Uniqueness of integral models up to enlarging `S`.** Two integral models of the same affine
group become isomorphic over the `T`-integers, by a unique isomorphism compatible with the
identifications of the generic fibres, for all `T` containing a suitable finite set of places
(Conrad, Theorem 3.4(3)). -/
theorem exists_finset_existsUnique_bialgEquiv_enlarge (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H S') :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K]
        [Algebra (S'.integer K) (T.integer K)] [IsScalarTower (S'.integer K) (T.integer K) K],
        ∃! e : (N.enlarge T).coord ≃ₐc[T.integer K] (M.enlarge T).coord, ∀ a,
          (M.enlarge T).genericFiberEquiv (1 ⊗ₜ e a) =
            (N.enlarge T).genericFiberEquiv (1 ⊗ₜ a) := by
  simpa using M.exists_finset_existsUnique_bialgEquiv_enlarge_of_bialgEquiv N (.refl K H)

end Enlarge

section Points

/-- Let `M` and `N` be integral models of `G` and `G'`. A homomorphism `G → G'` with coordinate map
`φ` carries the integral points of `M` to integral points of `N` at all places outside `S`, `S'` and
a finite set. -/
theorem exists_finset_forall_localPoints_le_comap (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H' S') (φ : H' →ₐc[K] H) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ (hv : v ∉ S) (hv' : v ∉ S'),
      M.localPoints v hv ≤ (N.localPoints v hv').comap (BialgHom.mapDomain φ) := by
  obtain ⟨S₀, h⟩ := M.exists_finset_existsUnique_bialgHom_enlarge N φ
  refine ⟨S₀, fun v hv₀ hv hv' ↦ ?_⟩
  let T : Set (HeightOneSpectrum R) := S₀ ∪ (S ∪ S')
  have hT : v ∉ T := by simp [T, hv₀, hv, hv']
  have hS : S ⊆ T := Set.subset_union_left.trans Set.subset_union_right
  have hS' : S' ⊆ T := Set.subset_union_right.trans Set.subset_union_right
  let := (Subalgebra.inclusion (Set.integer_mono K hS)).toAlgebra
  let := (Subalgebra.inclusion (Set.integer_mono K hS')).toAlgebra
  have : IsScalarTower (S.integer K) (T.integer K) K :=
    .of_algebraMap_eq fun x ↦ (Subalgebra.coe_inclusion (Set.integer_mono K hS) x).symm
  have : IsScalarTower (S'.integer K) (T.integer K) K :=
    .of_algebraMap_eq fun x ↦ (Subalgebra.coe_inclusion (Set.integer_mono K hS') x).symm
  obtain ⟨F, hF, -⟩ := h T Set.subset_union_left
  rw [← M.localPoints_enlarge T v hT hv, ← N.localPoints_enlarge T v hT hv']
  exact localPoints_le_comap (F := F.toAlgHom) _ _ hF v hT

/-- For two integral models of the same affine group, the integral points of the first are contained
in those of the second at all places outside `S`, `S'` and a finite set. -/
theorem exists_finset_forall_localPoints_le (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H S') :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ (hv : v ∉ S) (hv' : v ∉ S'),
      M.localPoints v hv ≤ N.localPoints v hv' := by
  simpa [IsMemLE.le_iff_mem_imp_mem] using
    M.exists_finset_forall_localPoints_le_comap N (.id K H)

/-- **Two integral models of the same affine group have the same integral points** at all places
outside `S`, `S'` and a finite set (Conrad, Theorem 3.4(3)). -/
theorem exists_finset_forall_localPoints_eq (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H S') :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ (hv : v ∉ S) (hv' : v ∉ S'),
      M.localPoints v hv = N.localPoints v hv' := by
  classical
  obtain ⟨S₁, h₁⟩ := M.exists_finset_forall_localPoints_le N
  obtain ⟨S₂, h₂⟩ := N.exists_finset_forall_localPoints_le M
  refine ⟨S₁ ∪ S₂, fun v hv₀ hv hv' ↦ ?_⟩
  rw [Finset.notMem_union] at hv₀
  exact (h₁ v hv₀.1 hv hv').antisymm (h₂ v hv₀.2 hv' hv)

/-- Two integral models of the same affine group have the same global points over the `T`-integers,
for all `T` containing `S`, `S'` and a suitable finite set of places. -/
theorem exists_finset_forall_globalPoints_eq (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H S') :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ (h : S ⊆ T) (h' : S' ⊆ T), M.globalPoints T h = N.globalPoints T h' := by
  obtain ⟨S₀, hS₀⟩ := M.exists_finset_forall_localPoints_eq N
  refine ⟨S₀, fun T hT h h' ↦ Subgroup.ext fun g ↦ ?_⟩
  simp only [mem_globalPoints_iff_forall_mem_localPoints]
  exact forall₂_congr fun v hv ↦ by
    rw [hS₀ v (fun hv₀ ↦ hv (hT hv₀)) (fun hs ↦ hv (h hs)) (fun hs ↦ hv (h' hs))]

end Points

end TauCeti.IntegralModel.SIntegerModel
