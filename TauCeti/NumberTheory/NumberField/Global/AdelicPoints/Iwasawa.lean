/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Iwasawa.SpreadingOut
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Parabolic.FieldExtension
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel.SpreadingOut
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport
import TauCeti.RingTheory.Smooth.Generic

/-!
# The Iwasawa decomposition at almost all places

Let `R` be a Dedekind domain with finite residue fields and fraction field `K`, for instance the
ring of integers of a number field. Let `G = Spec H` be a smooth connected affine group over `K`,
and let `λ` be a cocharacter of `G` such that the dynamic subgroup `P(λ) = U(λ) ⋊ Z(λ)` is a
parabolic subgroup of `G`. The group `G` need not be split or quasi-split at any place.

Let `M` be an integral model of `G` away from a set `S` of places. At almost all `v ∉ S` the group
`M(𝒪_v)` of integral points satisfies the **Iwasawa decomposition** `G(K_v) = M(𝒪_v) P(λ)(K_v)`
(`SIntegerModel.exists_finset_forall_localPoints_mul_parabolic_eq_univ`). It is also in good
position with respect to `P(λ)`: for `u ∈ U(λ)(K_v)` and `z ∈ Z(λ)(K_v)`, the product `u z` is
integral if and only if `u` and `z` are
(`SIntegerModel.exists_finset_forall_mul_mem_localPoints_iff`). In other words
`M(𝒪_v) ∩ P(λ)(K_v) = (M(𝒪_v) ∩ U(λ)(K_v)) (M(𝒪_v) ∩ Z(λ)(K_v))`.

These integrality statements allow one to assemble local decompositions into an adelic one. If
subgroups `U_v ≤ G(K_v)` contain the integral points at almost all `v`, and if
`G(K_v) = U_v P(λ)(K_v)` at every `v`, then `G(𝔸_{K,f}) = (∏_v U_v) P(λ)(𝔸_{K,f})`
(`SIntegerModel.productLevel_mul_parabolic_eq_univ`). By the local result only finitely many of the
hypotheses on the `U_v` have to be checked
(`SIntegerModel.exists_finset_forall_productLevel_mul_parabolic_eq_univ`).

For the local result, the model becomes smooth and `λ` extends to it after a finite enlargement of
`S`, and the Iwasawa decomposition over discrete valuation rings spreads out from `K`
(`TauCeti.Cocharacter.exists_ne_zero_forall_exists_mapValue_mul_eq`).

## Main results

* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_localPoints_mul_parabolic_eq_univ`,
  `TauCeti.IntegralModel.SIntegerModel.eventually_level_mul_parabolic_eq_univ`: the Iwasawa
  decomposition at almost all places.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_mul_mem_localPoints_iff`,
  `TauCeti.IntegralModel.SIntegerModel.eventually_mul_mem_level_iff`: integrality of the factors of
  a point of the parabolic subgroup.
* `TauCeti.AdelicPoints.mem_parabolic_iff_forall_finiteLocalProjection`: a finite adelic point lies
  in `P(λ)` exactly when all its local components do.
* `TauCeti.IntegralModel.SIntegerModel.productLevel_mul_parabolic_eq_univ`,
  `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_productLevel_mul_parabolic_eq_univ`:
  the Iwasawa decomposition of the finite adelic points.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, pp. 23–24.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §3.3 and §3.9.
-/

public section

open scoped Pointwise RestrictedProduct TensorProduct
open Filter IsDedekindDomain WithConv TauCeti.AdelicPoints TauCeti.Cocharacter

universe u

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} {l : H →ₐc[K] LaurentPolynomial K}

/-- A finite adelic point lies in the dynamic parabolic subgroup `P(l)` exactly when all its local
components do. -/
theorem AdelicPoints.mem_parabolic_iff_forall_finiteLocalProjection {x : FiniteAdelicPoints R K H} :
    x ∈ parabolic (FiniteAdeleRing R K) l ↔
      ∀ v, finiteLocalProjection R K H v x ∈ parabolic (v.adicCompletion K) l := by
  simp only [l.mem_parabolic_iff_toIdeal_le_ker, IsMemLE.le_iff_mem_imp_mem, RingHom.mem_ker]
  refine ⟨fun h v a ha ↦ ?_, fun h a ha ↦ FiniteAdeleRing.ext K fun v ↦ ?_⟩
  · simpa using congrArg (· v) (h ha)
  · simpa using h v ha

namespace IntegralModel.SIntegerModel

variable (M : SIntegerModel R K H S)

/-- **Assembling local Iwasawa decompositions.** Let `U_v ≤ G(K_v)` be subgroups which contain the
restricting subgroups of an integral model at almost all `v`. If `G(K_v) = U_v P(l)(K_v)` for all
`v`, then `G(𝔸_{K,f}) = (∏_v U_v) P(l)(𝔸_{K,f})`. -/
theorem productLevel_mul_parabolic_eq_univ {U : ∀ v, Subgroup (LocalPoints R K H v)}
    (hUM : ∀ᶠ v in cofinite, M.level v ≤ U v)
    (hU : ∀ v, (U v : Set (LocalPoints R K H v)) *
      (parabolic (v.adicCompletion K) l : Set (LocalPoints R K H v)) = Set.univ) :
    (productLevel U : Set (FiniteAdelicPoints R K H)) *
      (parabolic (FiniteAdeleRing R K) l : Set (FiniteAdelicPoints R K H)) = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  -- At the places where `g` already lies in `U_v` the parabolic factor is chosen to be `1`.
  have h (v : HeightOneSpectrum R) : ∃ p ∈ parabolic (v.adicCompletion K) l,
      finiteLocalProjection R K H v g * p⁻¹ ∈ U v ∧
        (finiteLocalProjection R K H v g ∈ U v → p = 1) := by
    by_cases hg : finiteLocalProjection R K H v g ∈ U v
    · exact ⟨1, one_mem _, by simpa using hg, fun _ ↦ rfl⟩
    · obtain ⟨k, hk, p, hp, hkp⟩ := (hU v).ge (Set.mem_univ (finiteLocalProjection R K H v g))
      exact ⟨p, hp, by simpa [← hkp] using hk, fun h ↦ absurd h hg⟩
  choose p hp hpU hp1 using h
  -- Hence these factors are the components of an adelic point.
  have : Algebra.FiniteType K H :=
    .equiv inferInstance (M.genericFiberEquiv : K ⊗[S.integer K] M.coord ≃ₐ[K] H)
  obtain ⟨N⟩ := nonempty (K := K) (H := H) (∅ : Set (HeightOneSpectrum R))
  let y : Πʳ v, [LocalPoints R K H v, N.level v] := ⟨p, by
    filter_upwards [hUM, M.eventually_finiteLocalProjection_mem_level g] with v hv hg
    rw [hp1 v (hv hg)]
    exact one_mem _⟩
  have hy (v : HeightOneSpectrum R) :
      finiteLocalProjection R K H v
        ((N.restrictedProductContinuousMulEquiv Set.finite_empty).symm y) = p v :=
    N.finiteLocalProjection_restrictedProductContinuousMulEquiv_symm Set.finite_empty y v
  refine ⟨g * ((N.restrictedProductContinuousMulEquiv Set.finite_empty).symm y)⁻¹,
    mem_productLevel.mpr fun v ↦ ?_, _,
    mem_parabolic_iff_forall_finiteLocalProjection.mpr fun v ↦ ?_, inv_mul_cancel_right _ _⟩
  · rw [map_mul, map_inv, hy]
    exact hpU v
  · rw [hy]
    exact hp v

/-- **Integral points are in good position with respect to `P(l)` at almost all places.** For any
integral model `M` of `G` away from `S` and all `v ∉ S` outside a finite set, the product `u z` of
`u ∈ U(l)(K_v)` and `z ∈ Z(l)(K_v)` lies in `M(𝒪_v)` if and only if both `u` and `z` do. -/
theorem exists_finset_forall_mul_mem_localPoints_iff (l : H →ₐc[K] LaurentPolynomial K) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ hv : v ∉ S, ∀ {u z : LocalPoints R K H v},
      u ∈ unipotent (v.adicCompletion K) l → z ∈ levi (v.adicCompletion K) l →
        (u * z ∈ M.localPoints v hv ↔ u ∈ M.localPoints v hv ∧ z ∈ M.localPoints v hv) := by
  obtain ⟨S₀, hS₀⟩ := M.exists_finset_exists_baseChangeCocharacter_enlarge l
  let T : Set (HeightOneSpectrum R) := ↑S₀ ∪ S
  have hST : S ⊆ T := Set.subset_union_right
  let _ := (Subalgebra.inclusion (Set.integer_mono K hST)).toAlgebra
  have : IsScalarTower (S.integer K) (T.integer K) K :=
    Subalgebra.inclusion.isScalarTower_right (Set.integer_mono K hST) K
  obtain ⟨m, hm⟩ := hS₀ T Set.subset_union_left
  refine ⟨S₀, fun v hv₀ hv u z hu hz ↦ ?_⟩
  have hvT : v ∉ T := by
    rintro (h | h)
    exacts [hv₀ h, hv h]
  let e := (M.enlarge T).genericFiberEquiv
  let O := v.adicCompletionIntegersSubalgebra K hvT
  have hmem (g : LocalPoints R K H v) : g ∈ M.localPoints v hv ↔
      e.restrictPointsMulEquiv (v.adicCompletion K) g ∈
        (AlgHom.mapValue (H := (M.enlarge T).coord) O.val).range := by
    rw [← M.localPoints_enlarge T v hvT hv, mem_localPoints_iff, MonoidHom.mem_range,
      ← MonoidHom.mem_mrange, AlgHom.mem_mrange_mapValue_iff Subtype.val_injective]
    simp [e, O]
  rw [hmem, hmem, hmem, map_mul]
  exact mul_mem_range_mapValue_iff Subtype.val_injective
    ((e.restrictPointsMulEquiv_mem_unipotent_iff hm).mpr hu)
    ((e.restrictPointsMulEquiv_mem_levi_iff hm).mpr hz)

/-- **Integral points are in good position with respect to `P(l)` at almost all places**, for the
restricting subgroups of an integral model. -/
theorem eventually_mul_mem_level_iff (l : H →ₐc[K] LaurentPolynomial K) :
    ∀ᶠ v in cofinite, ∀ {u z : LocalPoints R K H v}, u ∈ unipotent (v.adicCompletion K) l →
      z ∈ levi (v.adicCompletion K) l → (u * z ∈ M.level v ↔ u ∈ M.level v ∧ z ∈ M.level v) := by
  obtain ⟨S₀, h⟩ := M.exists_finset_forall_mul_mem_localPoints_iff l
  filter_upwards [S₀.finite_toSet.eventually_cofinite_notMem] with v hv₀ u z hu hz
  by_cases hv : v ∈ S
  · simp [hv]
  · simpa only [M.level_of_notMem hv] using h v hv₀ hv hu hz

section Iwasawa

variable [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]

/-- The Iwasawa decomposition at almost all places for a smooth model over which the cocharacter is
defined. -/
private theorem exists_finset_forall_localPoints_mul_parabolic_eq_univ_aux
    [Algebra.FiniteType K H] [Algebra.Smooth (S.integer K) M.coord]
    [ConnectedSpace (PrimeSpectrum H)]
    (hl : HopfIdeal.IsParabolic K (.of K H) (parabolicDefiningHopfIdeal l))
    {m : M.coord →ₐc[S.integer K] LaurentPolynomial (S.integer K)}
    (hm : m.baseChangeCocharacter K = l.comp M.genericFiberEquiv.toBialgHom) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ hv : v ∉ S,
      (M.localPoints v hv : Set (LocalPoints R K H v)) *
        (parabolic (v.adicCompletion K) l : Set (LocalPoints R K H v)) = Set.univ := by
  let e := M.genericFiberEquiv
  have hl' : HopfIdeal.IsParabolic K (.of K (K ⊗[S.integer K] M.coord))
      (parabolicDefiningHopfIdeal (m.baseChangeCocharacter K)) := by
    have he : Function.Surjective e.toBialgHom := e.surjective
    have hP : parabolicDefiningHopfIdeal (l.comp e.toBialgHom) =
        (parabolicDefiningHopfIdeal l).comapOfSurjective e.toBialgHom he := by
      rw [BialgHom.comapOfSurjective_parabolicDefiningHopfIdeal,
        (HopfIdeal.kerOfSurjective_eq_bot_iff _ he).mpr e.injective, sup_bot_eq]
    rw [hm, hP]
    exact (hl.isParabolicOver.comapOfIso (_root_.CommHopfAlgCat.isoMk e)).isParabolic
  have : ConnectedSpace (PrimeSpectrum (K ⊗[S.integer K] M.coord)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv
      (e : K ⊗[S.integer K] M.coord ≃ₐ[K] H).toRingEquiv).connectedSpace_iff.mpr inferInstance
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_exists_mapValue_mul_eq K hl'
  obtain ⟨S₀, hS₀⟩ := Finset.exists_finset_forall_subset_integer (R := R) {(a : K)⁻¹}
  refine ⟨S₀, fun v hv₀ hv ↦ Set.eq_univ_of_forall fun g ↦ ?_⟩
  let O := v.adicCompletionIntegers K
  let _ : Algebra (S.integer K) O := ((algebraMap (S.integer K) (v.adicCompletion K)).codRestrict O
    fun x ↦ (v.mem_adicCompletionIntegersSubalgebra K hv).mp
      (Subalgebra.algebraMap_mem _ x)).toAlgebra
  have : IsScalarTower (S.integer K) O (v.adicCompletion K) := .of_algebraMap_eq fun _ ↦ rfl
  have hu : IsUnit (algebraMap (S.integer K) O a) := by
    have hv' : algebraMap K (v.adicCompletion K) (a : K)⁻¹ ∈ v.adicCompletionIntegers K :=
      (v.algebraMap_mem_adicCompletionIntegers_iff _).mpr
        (hS₀ {v}ᶜ (by simpa using hv₀) (by simp) v (by simp))
    refine .of_mul_eq_one ⟨_, hv'⟩ (Subtype.ext ?_)
    have hcoe : (algebraMap (S.integer K) O a : v.adicCompletion K) =
        algebraMap K (v.adicCompletion K) a :=
      (IsScalarTower.algebraMap_apply (S.integer K) O (v.adicCompletion K) a).symm
    rw [MulMemClass.coe_mul, hcoe, OneMemClass.coe_one, ← map_mul,
      mul_inv_cancel₀ (by simpa using ha), map_one]
  obtain ⟨w, q, hq, hwq⟩ := h O (v.adicCompletion K) hu (e.restrictPointsMulEquiv _ g)
  refine ⟨(e.restrictPointsMulEquiv _).symm (AlgHom.mapValue (IsScalarTower.toAlgHom _ O _) w), ?_,
    (e.restrictPointsMulEquiv _).symm q, ?_, ?_⟩
  · refine (M.mem_localPoints_iff v hv).mpr fun a ↦ ?_
    have := e.restrictPointsMulEquiv_apply ((e.restrictPointsMulEquiv _).symm
      (AlgHom.mapValue (IsScalarTower.toAlgHom _ O (v.adicCompletion K)) w)) a
    rw [MulEquiv.apply_symm_apply] at this
    rw [← this, AlgHom.mapValue_apply]
    exact (w.ofConv a).property
  · refine (e.restrictPointsMulEquiv_mem_parabolic_iff hm).mp ?_
    simpa using hq
  · exact (e.restrictPointsMulEquiv _).injective (by simpa using hwq)

/-- **The Iwasawa decomposition at almost all places.** Let `G` be a smooth connected affine group
over `K` and `l` a cocharacter such that `P(l)` is a parabolic subgroup of `G`. For any integral
model `M` of `G` away from `S`, the decomposition `G(K_v) = M(𝒪_v) P(l)(K_v)` holds at all places
`v ∉ S` outside a finite set. -/
theorem exists_finset_forall_localPoints_mul_parabolic_eq_univ [Algebra.Smooth K H]
    [ConnectedSpace (PrimeSpectrum H)]
    (hl : HopfIdeal.IsParabolic K (.of K H) (parabolicDefiningHopfIdeal l)) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ hv : v ∉ S,
      (M.localPoints v hv : Set (LocalPoints R K H v)) *
        (parabolic (v.adicCompletion K) l : Set (LocalPoints R K H v)) = Set.univ := by
  classical
  have : Algebra.Smooth K (K ⊗[S.integer K] M.coord) :=
    .of_equiv (M.genericFiberEquiv : K ⊗[S.integer K] M.coord ≃ₐ[K] H).symm
  obtain ⟨r, hr, hsm⟩ := exists_ne_zero_forall_smooth_tensorProduct (S.integer K) M.coord K
  obtain ⟨S₁, hS₁⟩ := M.exists_finset_exists_baseChangeCocharacter_enlarge l
  obtain ⟨S₂, hS₂⟩ := Finset.exists_finset_forall_subset_integer (R := R) {(r : K)⁻¹}
  let T : Set (HeightOneSpectrum R) := ↑(S₁ ∪ S₂) ∪ S
  have hST : S ⊆ T := Set.subset_union_right
  have h₁ : (S₁ : Set (HeightOneSpectrum R)) ⊆ T :=
    (Finset.coe_subset.mpr Finset.subset_union_left).trans Set.subset_union_left
  have h₂ : (S₂ : Set (HeightOneSpectrum R)) ⊆ T :=
    (Finset.coe_subset.mpr Finset.subset_union_right).trans Set.subset_union_left
  let _ := (Subalgebra.inclusion (Set.integer_mono K hST)).toAlgebra
  have : IsScalarTower (S.integer K) (T.integer K) K :=
    Subalgebra.inclusion.isScalarTower_right (Set.integer_mono K hST) K
  obtain ⟨m, hm⟩ := hS₁ T h₁
  have : Algebra.Smooth (T.integer K) (M.enlarge T).coord := by
    refine hsm (T.integer K) ?_
    refine .of_mul_eq_one ⟨(r : K)⁻¹, hS₂ T h₂ (by simp)⟩ (Subtype.ext ?_)
    have hcoe : (algebraMap (S.integer K) (T.integer K) r : K) = r :=
      (IsScalarTower.algebraMap_apply (S.integer K) (T.integer K) K r).symm
    rw [MulMemClass.coe_mul, hcoe, OneMemClass.coe_one]
    exact mul_inv_cancel₀ (by simpa using hr)
  obtain ⟨S₃, hS₃⟩ := (M.enlarge T).exists_finset_forall_localPoints_mul_parabolic_eq_univ_aux hl hm
  refine ⟨S₁ ∪ S₂ ∪ S₃, fun v hv₀ hv ↦ ?_⟩
  rw [Finset.notMem_union] at hv₀
  have hvT : v ∉ T := by
    rintro (h | h)
    exacts [hv₀.1 h, hv h]
  rw [← M.localPoints_enlarge T v hvT hv]
  exact hS₃ v hv₀.2 hvT

/-- **The Iwasawa decomposition at almost all places**, for the restricting subgroups of an integral
model: `G(K_v) = M.level v * P(l)(K_v)` for almost all `v`. -/
theorem eventually_level_mul_parabolic_eq_univ [Algebra.Smooth K H]
    [ConnectedSpace (PrimeSpectrum H)]
    (hl : HopfIdeal.IsParabolic K (.of K H) (parabolicDefiningHopfIdeal l)) :
    ∀ᶠ v in cofinite, (M.level v : Set (LocalPoints R K H v)) *
      (parabolic (v.adicCompletion K) l : Set (LocalPoints R K H v)) = Set.univ := by
  obtain ⟨S₀, h⟩ := M.exists_finset_forall_localPoints_mul_parabolic_eq_univ hl
  filter_upwards [S₀.finite_toSet.eventually_cofinite_notMem] with v hv₀
  by_cases hv : v ∈ S
  · rw [M.level_of_mem hv, Subgroup.coe_top, Set.univ_mul_of_one_mem (one_mem _)]
  · exact M.level_of_notMem hv ▸ h v hv₀ hv

/-- **The Iwasawa decomposition of the finite adelic points.** Let `G` be a smooth connected affine
group over `K`, let `l` be a cocharacter such that `P(l)` is a parabolic subgroup of `G`, and let
`M` be an integral model of `G`. There is a finite set `S₀` of places such that
`G(𝔸_{K,f}) = (∏_v U_v) P(l)(𝔸_{K,f})` for all subgroups `U_v ≤ G(K_v)` which contain `M.level v`
for `v ∉ S₀` and satisfy `G(K_v) = U_v P(l)(K_v)` for `v ∈ S₀`. -/
theorem exists_finset_forall_productLevel_mul_parabolic_eq_univ [Algebra.Smooth K H]
    [ConnectedSpace (PrimeSpectrum H)]
    (hl : HopfIdeal.IsParabolic K (.of K H) (parabolicDefiningHopfIdeal l)) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ U : ∀ v, Subgroup (LocalPoints R K H v),
      (∀ v ∉ S₀, M.level v ≤ U v) →
      (∀ v ∈ S₀, (U v : Set (LocalPoints R K H v)) *
        (parabolic (v.adicCompletion K) l : Set (LocalPoints R K H v)) = Set.univ) →
      (productLevel U : Set (FiniteAdelicPoints R K H)) *
        (parabolic (FiniteAdeleRing R K) l : Set (FiniteAdelicPoints R K H)) = Set.univ := by
  have h := eventually_cofinite.mp (M.eventually_level_mul_parabolic_eq_univ hl)
  refine ⟨h.toFinset, fun U hUM hU ↦ M.productLevel_mul_parabolic_eq_univ
    (h.subset fun v hv ↦ by_contra fun hv' ↦ hv (hUM v (by simpa using hv'))) fun v ↦ ?_⟩
  by_cases hv : v ∈ h.toFinset
  · exact hU v hv
  · refine Set.univ_subset_iff.mp (Eq.trans_subset ?_ (Set.mul_subset_mul_right (hUM v hv)))
    simpa using Eq.symm (by simpa using hv)

end Iwasawa

end IntegralModel.SIntegerModel

end TauCeti
