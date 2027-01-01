/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel
import TauCeti.Algebra.AlgebraicGroup.Connected.SpreadingOut
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.AdicComplete
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.GenericFiber
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.SpreadingOut
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel.SpreadingOut
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport

/-!
# Integral points of quotients by smooth connected subgroups

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a number
field, and let `1 → G'' → G → G' → 1` be a short exact sequence of affine groups over `K` with `G''`
smooth and connected. Choose integral models of `G` and `G'` away from sets `S` and `S'` of places.
Then `G → G'` maps the integral points `G(𝒪_v)` *onto* `G'(𝒪_v)` for all places `v` outside `S`,
`S'` and a finite set, when the residue fields of `R` are finite. On rational points `G(K) → G'(K)`
need not be surjective, and neither need `G(K_v) → G'(K_v)` be, for a given `v`.

Over the `T`-integers, for `T` large, the homomorphism extends to the models, the extension is a
quotient map, and its kernel is smooth with connected fibres, since these properties hold on the
generic fibre. Let `v ∉ T`. By Lang's theorem a point of `G'` over the finite residue field of `v`
lifts to `G`, and as the extension is smooth and `𝒪_v` is complete, so does a point over `𝒪_v`.

## Main results

* `TauCeti.CommHopfAlgCat.IsShortExact.mapDomain_surjective_adicCompletionIntegersSubalgebra`:
  surjectivity on `𝒪_v`-points, for a short exact sequence over the `S`-integers with smooth kernel
  and connected fibres of the kernel, at every place `v ∉ S`.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_isShortExact_enlarge`: a homomorphism of
  integral models that is a quotient map with smooth connected kernel on the generic fibre is one,
  with smooth kernel and connected fibres of the kernel, after enlarging `S`.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_map_localPoints_eq`: for integral models
  of `G` and `G'`, the image of `G(𝒪_v)` is `G'(𝒪_v)` at almost all places.

## References

* J. S. Milne, *Introduction to Shimura varieties*, Lemma 5.21(b), p. 61.
* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.4.
-/

public section

open CategoryTheory IsDedekindDomain IsLocalRing TensorProduct WithConv

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Lifting integral points at a place of good reduction.** Let `1 → N → G → Q → 1` be a short
exact sequence of affine group schemes over the `S`-integers, with `N` smooth and with connected
fibres. Then `G(𝒪_v) → Q(𝒪_v)` is surjective for every place `v ∉ S` with finite residue field. -/
theorem CommHopfAlgCat.IsShortExact.mapDomain_surjective_adicCompletionIntegersSubalgebra
    {S : Set (HeightOneSpectrum R)} {Q G N : CommHopfAlgCat.{u} (S.integer K)} {p : Q ⟶ G}
    {i : G ⟶ N} (h : CommHopfAlgCat.IsShortExact p i) [Algebra.Smooth (S.integer K) N]
    (hN : ∀ (k : Type u) [Field k] [Algebra (S.integer K) k],
      geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.baseChange (K := k) N))
    (v : HeightOneSpectrum R) (hv : v ∉ S) [Finite (ResidueField (v.adicCompletionIntegers K))] :
    Function.Surjective
      (BialgHom.mapDomain (A := v.adicCompletionIntegersSubalgebra K hv) p.hom) := by
  intro x
  let e := v.adicCompletionIntegersSubalgebraEquiv K hv
  let : Algebra (S.integer K) (v.adicCompletionIntegers K) :=
    (e.toRingHom.comp (algebraMap _ _)).toAlgebra
  let e' : v.adicCompletionIntegersSubalgebra K hv ≃ₐ[S.integer K] v.adicCompletionIntegers K :=
    .ofCommutes e fun _ ↦ rfl
  obtain ⟨y, hy⟩ := h.mapDomain_surjective_of_finite_residueField (v.adicCompletionIntegers K)
    (hN _) (toConv (e'.toAlgHom.comp x.ofConv))
  refine ⟨toConv (e'.symm.toAlgHom.comp y.ofConv), ofConv_injective <| AlgHom.ext fun q ↦ ?_⟩
  have hq : y.ofConv (p.hom q) = e' (x.ofConv q) := by simpa using congr(($hy).ofConv q)
  simp [hq]

namespace IntegralModel.SIntegerModel

variable {H H' : Type u} [CommRing H] [HopfAlgebra K H] [CommRing H']
  [HopfAlgebra K H'] {S S' : Set (HeightOneSpectrum R)}

/-- Let `F` be the coordinate map of a homomorphism of integral models of `G` and `G'` away from
`S`, extending the homomorphism `G → G'` with coordinate map `φ`. If it is surjective on
`𝒪_v`-points for a place `v ∉ S`, then `G → G'` maps the subgroup of integral points of `G(K_v)`
onto that of `G'(K_v)`. -/
theorem map_localPoints_eq_of_surjective (M : SIntegerModel R K H S) (N : SIntegerModel R K H' S)
    {φ : H' →ₐc[K] H} {F : N.coord →ₐc[S.integer K] M.coord}
    (hF : ∀ a, M.genericFiberEquiv (1 ⊗ₜ F a) = φ (N.genericFiberEquiv (1 ⊗ₜ a)))
    (v : HeightOneSpectrum R) (hv : v ∉ S)
    (h : Function.Surjective
      (BialgHom.mapDomain (A := v.adicCompletionIntegersSubalgebra K hv) F)) :
    (M.localPoints v hv).map (BialgHom.mapDomain φ) = N.localPoints v hv := by
  refine (Subgroup.map_le_iff_le_comap.2 (localPoints_le_comap M N hF v hv hv)).antisymm ?_
  rw [localPoints_def, localPoints_def]
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := h y
  exact ⟨_, ⟨x, rfl⟩, mapDomain_pointsMap _ _ _ hF x⟩

/-- If a homomorphism of integral models away from `S` extends the homomorphism `G → G'` with
coordinate map `φ`, then so does its base change to the `T`-integers, as a homomorphism of the
enlarged models. -/
theorem enlarge_genericFiberEquiv_one_tmul_baseChangeMap (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H' S) {φ : H' →ₐc[K] H} {F : N.coord ⟶ M.coord}
    (hF : ∀ a, M.genericFiberEquiv (1 ⊗ₜ F.hom a) = φ (N.genericFiberEquiv (1 ⊗ₜ a)))
    (T : Set (HeightOneSpectrum R)) [Algebra (S.integer K) (T.integer K)]
    [IsScalarTower (S.integer K) (T.integer K) K] (a : (N.enlarge T).coord) :
    (M.enlarge T).genericFiberEquiv
        (1 ⊗ₜ (CommHopfAlgCat.baseChangeMap (K := T.integer K) F).hom a) =
      φ ((N.enlarge T).genericFiberEquiv (1 ⊗ₜ a)) := by
  -- `(N.enlarge T).coord` is the tensor product `𝒪_{K,T} ⊗ N.coord` by `enlarge_coord`.
  refine TensorProduct.inductionOn a (fun t b ↦ ?_) fun b c hb hc ↦ ?_
  · rw [CommHopfAlgCat.baseChangeMap_apply_tmul, enlarge_genericFiberEquiv_one_tmul_tmul,
      enlarge_genericFiberEquiv_one_tmul_tmul,
      ← apply_map_id_eq_of_forall_one_tmul M.genericFiberEquiv N.genericFiberEquiv hF]
    simp
  · have hadd {G : Type u} [CommRing G] [HopfAlgebra K G] (P : SIntegerModel R K G T)
        (x y : P.coord) : P.genericFiberEquiv (1 ⊗ₜ (x + y)) =
          P.genericFiberEquiv (1 ⊗ₜ x) + P.genericFiberEquiv (1 ⊗ₜ y) := by
      rw [TensorProduct.tmul_add, map_add]
    rw [map_add]
    exact (hadd _ _ _).trans <| (congrArg₂ _ hb hc).trans <| (map_add φ _ _).symm.trans <|
      congrArg φ (hadd _ _ _).symm

/-- **Quotient maps with smooth connected kernel spread out.** Let `M` and `N` be integral models of
`G` and `G'` away from `S`, and let `F` be the coordinate map of a homomorphism `M → N` extending a
quotient map `G → G'` with smooth connected kernel. For all `T` containing a suitable finite set of
places, the base change of `M → N` to the `T`-integers is a quotient map whose kernel, with
coordinate algebra `C'`, is smooth and has connected fibres. -/
theorem exists_finset_forall_isShortExact_enlarge (M : SIntegerModel R K H S)
    (N : SIntegerModel R K H' S) {φ : H' →ₐc[K] H} {F : N.coord ⟶ M.coord}
    (hF : ∀ a, M.genericFiberEquiv (1 ⊗ₜ F.hom a) = φ (N.genericFiberEquiv (1 ⊗ₜ a)))
    {C : CommHopfAlgCat.{u} K} {i : CommHopfAlgCat.of K H ⟶ C}
    (h : CommHopfAlgCat.IsShortExact (CommHopfAlgCat.ofHom φ) i) [Algebra.Smooth K C]
    (hC : geometricallyConnectedCommHopfAlgProperty K C) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ T →
      ∀ [Algebra (S.integer K) (T.integer K)] [IsScalarTower (S.integer K) (T.integer K) K],
        ∃ (C' : CommHopfAlgCat.{u} (T.integer K)) (i' : (M.enlarge T).coord ⟶ C'),
          CommHopfAlgCat.IsShortExact (CommHopfAlgCat.baseChangeMap (K := T.integer K) F) i' ∧
          Algebra.Smooth (T.integer K) C' ∧
          ∀ (k : Type u) [Field k] [Algebra (T.integer K) k],
            geometricallyConnectedCommHopfAlgProperty k
              (CommHopfAlgCat.baseChange (K := k) C') := by
  let N₀ := CommHopfAlgCat.quotient M.coord (CommHopfAlgCat.kernelHopfIdeal F)
  let q : M.coord ⟶ N₀ := CommHopfAlgCat.mkQuotient M.coord (CommHopfAlgCat.kernelHopfIdeal F)
  have hq := CommHopfAlgCat.mkQuotient_surjective M.coord (CommHopfAlgCat.kernelHopfIdeal F)
  have hker := CommHopfAlgCat.mkQuotient_ker M.coord (CommHopfAlgCat.kernelHopfIdeal F)
  let eM : CommHopfAlgCat.baseChange (K := K) M.coord ≅ .of K H :=
    CommHopfAlgCat.isoMk M.genericFiberEquiv
  let eN : CommHopfAlgCat.baseChange (K := K) N.coord ≅ .of K H' :=
    CommHopfAlgCat.isoMk N.genericFiberEquiv
  have hFK : CommHopfAlgCat.baseChangeMap (K := K) F =
      eN.hom ≫ CommHopfAlgCat.ofHom φ ≫ eM.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact CommHopfAlgCat.hom_ext (BialgHom.ext
      (apply_map_id_eq_of_forall_one_tmul M.genericFiberEquiv N.genericFiberEquiv hF))
  have hK : CommHopfAlgCat.IsShortExact (CommHopfAlgCat.baseChangeMap (K := K) F) (eM.hom ≫ i) := by
    rw [hFK]
    simpa using h.of_iso eN.symm eM.symm (Iso.refl C)
  have hK' := CommHopfAlgCat.isShortExact_baseChangeMap_of_faithfullyFlat hq hker hK.faithfullyFlat
  let eC : C ≅ CommHopfAlgCat.baseChange (K := K) N₀ := hK.kernelIso.symm ≪≫ hK'.kernelIso
  have : Algebra.Smooth K (K ⊗[S.integer K] N₀) := .of_equiv (CommHopfAlgCat.ofIso eC).toAlgEquiv
  have hN₀ := (geometricallyConnectedCommHopfAlgProperty K).prop_of_iso eC hC
  have : Algebra.FiniteType (S.integer K) N₀ := .of_surjective q.hom.toAlgHom hq
  obtain ⟨a, ha, hsh⟩ := CommHopfAlgCat.exists_ne_zero_forall_isShortExact_baseChangeMap.{u} K
    hq hker hK.faithfullyFlat
  obtain ⟨b, hb, hconn⟩ := hN₀.exists_ne_zero_forall_baseChange.{u}
  obtain ⟨S₀, hS₀⟩ := exists_finset_forall_isUnit_algebraMap_integer (R := R) (K := K)
    (mul_ne_zero ha hb)
  refine ⟨S₀, fun T hT _ _ ↦ ?_⟩
  have hu := hS₀ T hT
  rw [map_mul, IsUnit.mul_iff] at hu
  obtain ⟨h₁, h₂⟩ := hsh (T.integer K) hu.1
  refine ⟨_, _, h₁, h₂, fun k _ _ ↦ ?_⟩
  let : Algebra (S.integer K) k := ((algebraMap (T.integer K) k).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower (S.integer K) (T.integer K) k := .of_algebraMap_eq fun _ ↦ rfl
  refine (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
    (CommHopfAlgCat.baseChangeTowerIso (E := T.integer K) (S.integer K) k N₀).symm (hconn k ?_)
  rw [IsScalarTower.algebraMap_apply (S.integer K) (T.integer K) k]
  exact (hu.2.map _).ne_zero

/-- **Integral points of a quotient by a smooth connected subgroup.** Let `G → G'` be a quotient map
of affine groups over `K` with smooth connected kernel, and let `M` and `N` be integral models of
`G` and `G'`. If the residue fields at all places are finite, then `G → G'` maps the integral points
`M(𝒪_v)` onto `N(𝒪_v)` at all places `v` outside `S`, `S'` and a finite set. -/
theorem exists_finset_forall_map_localPoints_eq
    [∀ v : HeightOneSpectrum R, Finite (ResidueField (v.adicCompletionIntegers K))]
    (M : SIntegerModel R K H S) (N : SIntegerModel R K H' S') {φ : H' →ₐc[K] H}
    {C : CommHopfAlgCat.{u} K} {i : CommHopfAlgCat.of K H ⟶ C}
    (h : CommHopfAlgCat.IsShortExact (CommHopfAlgCat.ofHom φ) i) [Algebra.Smooth K C]
    (hC : geometricallyConnectedCommHopfAlgProperty K C) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ (hv : v ∉ S) (hv' : v ∉ S'),
      (M.localPoints v hv).map (BialgHom.mapDomain φ) = N.localPoints v hv' := by
  classical
  obtain ⟨S₁, h₁⟩ := M.exists_finset_existsUnique_bialgHom_enlarge N φ
  let T₁ : Set (HeightOneSpectrum R) := S₁ ∪ (S ∪ S')
  have hS : S ⊆ T₁ := Set.subset_union_left.trans Set.subset_union_right
  have hS' : S' ⊆ T₁ := Set.subset_union_right.trans Set.subset_union_right
  let := (Subalgebra.inclusion (Set.integer_mono K hS)).toAlgebra
  let := (Subalgebra.inclusion (Set.integer_mono K hS')).toAlgebra
  have : IsScalarTower (S.integer K) (T₁.integer K) K :=
    Subalgebra.inclusion.isScalarTower_right (Set.integer_mono K hS) K
  have : IsScalarTower (S'.integer K) (T₁.integer K) K :=
    Subalgebra.inclusion.isScalarTower_right (Set.integer_mono K hS') K
  obtain ⟨F, hF, -⟩ := h₁ T₁ Set.subset_union_left
  obtain ⟨S₂, h₂⟩ := (M.enlarge T₁).exists_finset_forall_isShortExact_enlarge (N.enlarge T₁)
    (F := CommHopfAlgCat.ofHom F) hF h hC
  refine ⟨S₁ ∪ S₂, fun v hv₀ hv hv' ↦ ?_⟩
  rw [Finset.notMem_union] at hv₀
  let T : Set (HeightOneSpectrum R) := S₂ ∪ T₁
  have hv₁ : v ∉ T₁ := by simp [T₁, hv₀.1, hv, hv']
  have hvT : v ∉ T := by simp [T, hv₀.2, hv₁]
  have hT : T₁ ⊆ T := Set.subset_union_right
  let := (Subalgebra.inclusion (Set.integer_mono K hT)).toAlgebra
  have : IsScalarTower (T₁.integer K) (T.integer K) K :=
    Subalgebra.inclusion.isScalarTower_right (Set.integer_mono K hT) K
  obtain ⟨C', i', hi', _, hC'⟩ := h₂ T Set.subset_union_left
  rw [← M.localPoints_enlarge T₁ v hv₁ hv, ← N.localPoints_enlarge T₁ v hv₁ hv',
    ← (M.enlarge T₁).localPoints_enlarge T v hvT, ← (N.enlarge T₁).localPoints_enlarge T v hvT]
  exact map_localPoints_eq_of_surjective _ _
    (enlarge_genericFiberEquiv_one_tmul_baseChangeMap _ _ hF T) v hvT
    (hi'.mapDomain_surjective_adicCompletionIntegersSubalgebra hC' v hvT)

end IntegralModel.SIntegerModel

end TauCeti
