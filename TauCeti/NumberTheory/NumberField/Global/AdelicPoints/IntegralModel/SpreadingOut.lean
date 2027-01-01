/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GlobalPoints
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.GenericFiber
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
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_existsUnique_bialgHom_enlarge`,
  `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_surjective_enlarge`: homomorphisms and
  closed immersions extend after enlarging the sets of places.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_existsUnique_bialgEquiv_enlarge_of_bialgEquiv`,
  `TauCeti.IntegralModel.SIntegerModel.exists_finset_existsUnique_bialgEquiv_enlarge`: isomorphisms
  extend, and two models of the same group become isomorphic.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_exists_baseChangeCocharacter_enlarge`:
  cocharacters extend to an enlargement of a model.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_localPoints_of_enlarge`: a property of
  the integral points at almost all places may be checked on enlargements of the model.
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

section Enlarge

/-- For each function `h` on `G` there is a finite set `S₀` of places such that, for every `T`
containing `S₀`, `h` is the image of `1 ⊗ a` for some `a` in the coordinate algebra of the
enlargement of the model to `T`. -/
private theorem exists_finset_forall_exists_enlarge_genericFiberEquiv_eq
    (M : SIntegerModel R K H S) (h : H) :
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

/-- For finitely many functions on `G` there is a single finite set `S₀` of places such that, for
every `T` containing `S₀`, each of these functions is the image of `1 ⊗ a` for some `a` in the
coordinate algebra of the enlargement of the model to `T`. -/
theorem exists_finset_forall_mem_exists_enlarge_genericFiberEquiv_eq (M : SIntegerModel R K H S)
    (t : Finset H) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K],
        ∀ h ∈ t, ∃ a, (M.enlarge T).genericFiberEquiv (1 ⊗ₜ a) = h := by
  classical
  choose S₀ hS₀ using M.exists_finset_forall_exists_enlarge_genericFiberEquiv_eq
  exact ⟨t.biUnion S₀, fun T hT _ _ h hh ↦
    hS₀ h T ((Finset.coe_subset.2 (Finset.subset_biUnion_of_mem S₀ hh)).trans hT)⟩

/-- **Integral models are generically flat.** The enlargement of an integral model to `T` is flat
over the `T`-integers for all `T` containing a suitable finite set of places. -/
theorem exists_finset_flat_enlarge (M : SIntegerModel R K H S) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K],
        Module.Flat (T.integer K) (M.enlarge T).coord := by
  obtain ⟨r, hr, _⟩ := Module.exists_flat_localizedModule_away_of_finiteType
    (A := S.integer K) (B := M.coord) M.coord
  obtain ⟨S₀, hS₀⟩ := exists_finset_forall_isUnit_algebraMap_integer (R := R) (K := K) (a := r)
    (by simpa using hr)
  -- By `enlarge_coord`, the coordinate algebra is the base change `𝒪_{K,T} ⊗ M.coord`.
  refine ⟨S₀, fun T hT _ _ ↦ .baseChange_of_isUnit_algebraMap (.powers r) (Localization.Away r)
    (LocalizedModule.mkLinearMap (.powers r) M.coord) (T.integer K) ?_⟩
  rintro ⟨_, n, rfl⟩
  simpa using (hS₀ T hT).pow n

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
  obtain ⟨S₂, hS₂⟩ := M.exists_finset_forall_mem_exists_enlarge_genericFiberEquiv_eq
    (t.image fun a ↦ φ (N.genericFiberEquiv (1 ⊗ₜ a)))
  refine ⟨S₁ ∪ S₂, fun T hT _ _ _ _ ↦ ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at hT
  have := hS₁ T hT.1
  refine existsUnique_bialgHom_of_adjoin_eq_top _ _ φ
    (N.adjoin_one_tmul_image_enlarge_eq_top T ht) ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [enlarge_genericFiberEquiv_one_tmul]
  exact hS₂ T hT.2 _ (Finset.mem_image_of_mem _ ha)

/-- **Closed immersions spread out.** Let `M` and `N` be integral models of `G` and `G'`, and let
`G → G'` be a closed immersion, that is, a homomorphism with surjective coordinate map `φ`. For all
`T` containing a suitable finite set of places, every extension of `G → G'` to the enlargements of
`M` and `N` to `T` is a closed immersion. Only the surjectivity of `φ` is used, so `φ` is an
arbitrary function here. -/
theorem exists_finset_forall_surjective_enlarge (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H' S') {φ : H' → H} (hφ : Function.Surjective φ) :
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
  obtain ⟨S₂, hS₂⟩ := N.exists_finset_forall_mem_exists_enlarge_genericFiberEquiv_eq
    (t.image fun a ↦ ψ (M.genericFiberEquiv (1 ⊗ₜ a)))
  refine ⟨S₁ ∪ S₂, fun T hT _ _ _ _ F hF ↦ ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at hT
  have := hS₁ T hT.1
  rw [← AlgHom.range_eq_top, eq_top_iff, ← M.adjoin_one_tmul_image_enlarge_eq_top T ht,
    Algebra.adjoin_le_iff]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb⟩ := hS₂ T hT.2 _ (Finset.mem_image_of_mem _ ha)
  exact ⟨b, apply_one_tmul_injective (M.enlarge T).genericFiberEquiv (by simp [hF, hb, hψ])⟩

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
  obtain ⟨S₂, h₂⟩ := M.exists_finset_forall_surjective_enlarge N (EquivLike.surjective φ)
  obtain ⟨S₃, h₃⟩ := N.exists_finset_flat_enlarge
  refine ⟨S₁ ∪ S₂ ∪ S₃, fun T hT _ _ _ _ ↦ ?_⟩
  simp only [Finset.coe_union, Set.union_subset_iff] at hT
  have := h₃ T hT.2
  obtain ⟨F, hF, huniq⟩ := h₁ T hT.1.1
  have hbij : Function.Bijective F :=
    ⟨injective_of_injective_genericFiber _ _ (EquivLike.injective φ) hF,
      h₂ T hT.1.2 F.toAlgHom hF⟩
  exact ⟨.ofBijective F hbij, hF, fun e he ↦ BialgEquiv.ext fun a ↦
    DFunLike.congr_fun (huniq e.toBialgHom he) a⟩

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

/-- **Cocharacters extend to integral models.** For all `T` containing a suitable finite set of
places, a cocharacter `l` of `G` is induced by a cocharacter over the `T`-integers of the
enlargement of a given model to `T`. -/
theorem exists_finset_exists_baseChangeCocharacter_enlarge (M : SIntegerModel R K H S)
    (l : H →ₐc[K] LaurentPolynomial K) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K],
        ∃ m : (M.enlarge T).coord →ₐc[T.integer K] LaurentPolynomial (T.integer K),
          m.baseChangeCocharacter K = l.comp (M.enlarge T).genericFiberEquiv.toBialgHom := by
  classical
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (S.integer K) M.coord).FG)
  let P : M.coord →ₐ[S.integer K] LaurentPolynomial K :=
    (((l : H →ₐ[K] LaurentPolynomial K).comp
      (M.genericFiberEquiv : K ⊗[S.integer K] M.coord →ₐ[K] H)).restrictScalars _).comp
      Algebra.TensorProduct.includeRight
  -- The finitely many coefficients of `l` on generators of the model are integral at almost all
  -- places.
  obtain ⟨S₀, hS₀⟩ := Finset.exists_finset_forall_subset_integer (R := R)
    (t.biUnion fun a ↦ (P a).coeff.support.image (P a).coeff)
  refine ⟨S₀, fun T hT _ _ ↦ ?_⟩
  let φ : LaurentPolynomial (T.integer K) →ₐ[S.integer K] LaurentPolynomial K :=
    (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId (T.integer K) K)).restrictScalars _
  have hφ : Function.Injective φ :=
    AddMonoidAlgebra.map_injective _ (FaithfulSMul.algebraMap_injective (T.integer K) K)
  have hP (a : M.coord) : P a ∈ φ.range := by
    have : (⊤ : Subalgebra (S.integer K) M.coord) ≤ φ.range.comap P := by
      rw [← ht, Algebra.adjoin_le_iff]
      intro a ha
      rw [Subalgebra.coe_comap, Set.mem_preimage, ← AddMonoidAlgebra.sum_coeff_single (P a)]
      refine Subalgebra.sum_mem _ fun n hn ↦ ?_
      exact ⟨.single n ⟨(P a).coeff n, hS₀ T hT (Finset.mem_biUnion.mpr
        ⟨a, ha, Finset.mem_image_of_mem _ hn⟩)⟩, by simp [φ]⟩
    exact this trivial
  let f : M.coord →ₐ[S.integer K] LaurentPolynomial (T.integer K) :=
    (AlgEquiv.ofInjective φ hφ).symm.toAlgHom.comp (P.codRestrict _ hP)
  have hf (a : M.coord) : φ (f a) = P a :=
    congrArg Subtype.val ((AlgEquiv.ofInjective φ hφ).apply_symm_apply ⟨P a, hP a⟩)
  obtain ⟨m, hm⟩ := BialgHom.exists_baseChangeCocharacter_comp_eq (K := T.integer K)
    (FaithfulSMul.algebraMap_injective (T.integer K) K)
    (l.comp M.genericFiberEquiv.toBialgHom) f hf
  refine ⟨m, ?_⟩
  let E := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv (S.integer K) (T.integer K) M.coord K
  have key (x : K ⊗[T.integer K] (T.integer K ⊗[S.integer K] M.coord)) :
      m.baseChangeCocharacter K x = l (M.genericFiberEquiv (E x)) := by
    have h := DFunLike.congr_fun hm (E x)
    rwa [BialgHom.comp_apply, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
      BialgEquiv.coe_toBialgHom, BialgEquiv.symm_apply_apply] at h
  rw [enlarge_genericFiberEquiv]
  exact DFunLike.ext _ _ key

end Enlarge

section Points

/-- **Passing to an enlargement.** A property of the integral points `M(𝒪_v)` holds at all places
`v ∉ S` outside a finite set if, for all `T` containing a given finite set of places, it holds for
the enlargement of `M` to `T` at all places `v ∉ T` outside a finite set. -/
theorem exists_finset_forall_localPoints_of_enlarge (M : SIntegerModel R K H S)
    {P : ∀ v, Subgroup (AdelicPoints.LocalPoints R K H v) → Prop}
    (S₀ : Finset (HeightOneSpectrum R))
    (h : ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K],
        ∃ S₁ : Finset (HeightOneSpectrum R), ∀ v ∉ S₁, ∀ hv : v ∉ T,
          P v ((M.enlarge T).localPoints v hv)) :
    ∃ S₁ : Finset (HeightOneSpectrum R), ∀ v ∉ S₁, ∀ hv : v ∉ S, P v (M.localPoints v hv) := by
  classical
  let T : Set (HeightOneSpectrum R) := ↑S₀ ∪ S
  have hST : S ⊆ T := Set.subset_union_right
  let := (Subalgebra.inclusion (Set.integer_mono K hST)).toAlgebra
  have : IsScalarTower (S.integer K) (T.integer K) K :=
    Subalgebra.inclusion.isScalarTower_right (Set.integer_mono K hST) K
  obtain ⟨S₁, hS₁⟩ := h T Set.subset_union_left
  refine ⟨S₀ ∪ S₁, fun v hv₀ hv ↦ ?_⟩
  rw [Finset.notMem_union] at hv₀
  have hvT : v ∉ T := by simp [T, hv₀.1, hv]
  exact M.localPoints_enlarge T v hvT hv ▸ hS₁ v hv₀.2 hvT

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
    Subalgebra.inclusion.isScalarTower_right (Set.integer_mono K hS) K
  have : IsScalarTower (S'.integer K) (T.integer K) K :=
    Subalgebra.inclusion.isScalarTower_right (Set.integer_mono K hS') K
  obtain ⟨F, hF, -⟩ := h T Set.subset_union_left
  rw [← M.localPoints_enlarge T v hT hv, ← N.localPoints_enlarge T v hT hv']
  exact localPoints_le_comap _ _ hF v hT hT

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
