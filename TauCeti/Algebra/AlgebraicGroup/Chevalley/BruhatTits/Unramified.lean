/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Cartan
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.GraphAutomorphism
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.FixedSubgroup.Lang
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.Decomposition
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.GraphField
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Lang
import TauCeti.Algebra.AlgebraicGroup.Chevalley.IntegralBorel
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Points
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.GraphAutomorphism
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Word
import TauCeti.Algebra.Algebra.Operations
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.FixedSubgroup.Torus
import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism.Based
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.FixedWeylGroup

/-!
# Iwasawa and Cartan decompositions for the fixed points of a graph–Frobenius map

Let `𝒢` be the split simply connected Chevalley group of Dynkin type `t`, let `O` be a valuation
ring with fraction field `K`, and let `φ` be an endomorphism of `O` that extends to `K`. A diagram
symmetry `σ` of `t` gives the endomorphisms `F = γ_σ ∘ 𝒢(φ)` of `𝒢(O)` and of `𝒢(K)`, where `γ_σ` is
the graph automorphism. This file proves the Iwasawa and Cartan decompositions of the group
`𝒢(K)^F` of fixed points with respect to `𝒢(O)^F`.

The motivating case is that of the ring of integers `O` of the completed maximal unramified
extension of a local field `E`, with its Frobenius `φ`. Then `𝒢(K)^F` is the group of `E`-points of
the unramified group with Dynkin type `t` on whose diagram the Frobenius acts by `σ`, and `𝒢(O)^F`
is a hyperspecial subgroup. See `TauCeti.NumberTheory.LocalField.Unramified.Cartan` for this case.

The hypotheses on `φ` are that, for some `n` with `σ ^ n = 1`, every element of `O` has the form
`x - φⁿ x` and every unit has the form `x / φⁿ x` for a unit `x`. They imply Lang's theorem for the
Borel subgroup `B(O)`: every element of `B(O)` has the form `b / F b`.

*Iwasawa decomposition.* Let `g = b k` be fixed by `F`, with `b ∈ B(K)` and `k ∈ 𝒢(O)`. Then
`b⁻¹ F(b) = k F(k)⁻¹` lies in `B(O)`, so by Lang's theorem `b` and `k` can be changed by an element
of `B(O)` to be fixed. For the opposite unipotent subgroup, conjugate by a representative over `O`
of the longest element of the Weyl group which is fixed by `F`.

*Cartan decomposition.* By the Iwasawa decompositions, a fixed point is a product `k T(s) k'` with
`k`, `k'` in `𝒢(O)^F` and `T(s)` a fixed torus point. If `O` is a discrete valuation ring with a
uniformizer `p` fixed by `φ`, then `T(s)` is `T(p^m)` up to `T(O)^F`, for a cocharacter `m`
invariant under `σ`. An element of the Weyl group that commutes with `σ` makes `m` dominant, and it
has a representative in `𝒢(O)^F`. The dominant cocharacter is unique because it is unique for
`𝒢(K)`.

## Main definitions

* `TauCeti.DynkinType.fixedDominantCocharactersEquivDoubleCosetQuotient`: the bijection of the
  `σ`-invariant dominant cocharacters with `𝒢(O)^F \ 𝒢(K)^F / 𝒢(O)^F`.

## Main results

* `TauCeti.DynkinType.exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_map_eq`: the Iwasawa
  decomposition `𝒢(K)^F ⊆ B(K) 𝒢(O)^F`.
* `TauCeti.DynkinType.exists_mem_negativePoints_mul_torusPoints_mul_map_eq_of_chevalleyGraphAut_map_eq`:
  its form `𝒢(K)^F ⊆ U⁻(K) T(K) 𝒢(O)^F` for the opposite unipotent subgroup.
* `TauCeti.DynkinType.chevalleyGraphAut_map_torusPoints_zpow_eq_iff`: `F` fixes `T(p^l)` exactly
  when `l` is invariant under `σ`.
* `TauCeti.DynkinType.exists_eq_map_mul_torusPoints_zpow_mul_map_of_chevalleyGraphAut_map_eq`: the
  Cartan decomposition `g = k T(p^l) k'` of a fixed point, with `k` and `k'` in `𝒢(O)^F` and `l`
  dominant and invariant under `σ`.
* `TauCeti.DynkinType.existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_eq`:
  every fixed point lies in the double coset of exactly one such `l`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.3, p. 80.
* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.3.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 8 and 10.
-/

public section

namespace TauCeti.DynkinType

universe v w

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)

/-- The graph–field map `F = γ_σ ∘ 𝒢(φ)` on the points over `A`. -/
local notation "Φ[" A ", " φ "]" => MonoidHom.comp
  (MulEquiv.toMonoidHom (chevalleyGraphAut ht hσ A))
  (GeneralLinear.IntegralPointsPresentation.map (ChevalleyDatum.pointsPresentation
    (scChevalleyDatum t ht) A) (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) A) φ)

/-! ### Subgroups preserved by a graph–Frobenius map -/

section Stable

variable {A : Type v} [CommRing A] (φ : A →+* A)

/-- The map `F = γ_σ ∘ 𝒢(φ)` carries `U(A)` into itself. -/
theorem positivePoints_le_comap_chevalleyGraphAut_comp_map :
    (t.scChevalleyDatum ht).positivePoints A ≤
      ((t.scChevalleyDatum ht).positivePoints A).comap Φ[A, φ] := by
  rw [ChevalleyDatum.positivePoints_def]
  exact t.subsystemPoints_le_comap_chevalleyGraphAut_comp_map ht hσ φ fun γ hγ ↦
    (diagramRootPerm_mem_posRoots_iff ht hσ).mpr hγ

/-- The map `F = γ_σ ∘ 𝒢(φ)` carries `U⁻(A)` into itself. -/
theorem negativePoints_le_comap_chevalleyGraphAut_comp_map :
    (t.scChevalleyDatum ht).negativePoints A ≤
      ((t.scChevalleyDatum ht).negativePoints A).comap Φ[A, φ] := by
  rw [ChevalleyDatum.negativePoints_def]
  refine t.subsystemPoints_le_comap_chevalleyGraphAut_comp_map ht hσ φ fun γ hγ ↦ ?_
  rw [← not_mem_posRoots_iff_mem_negRoots] at hγ ⊢
  rwa [diagramRootPerm_mem_posRoots_iff ht hσ]

/-- The map `F = γ_σ ∘ 𝒢(φ)` carries `B(A)` into itself. -/
theorem borelSubgroup_le_comap_chevalleyGraphAut_comp_map :
    (t.scChevalleyDatum ht).borelSubgroup A ≤
      ((t.scChevalleyDatum ht).borelSubgroup A).comap Φ[A, φ] := by
  conv_lhs => rw [ChevalleyDatum.borelSubgroup_def]
  refine sup_le ((t.positivePoints_le_comap_chevalleyGraphAut_comp_map ht hσ φ).trans
    (Subgroup.comap_mono (ChevalleyDatum.positivePoints_le_borelSubgroup _ A))) ?_
  rintro _ ⟨s, rfl⟩
  rw [Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    chevalleyGraphAut_map_torusPoints]
  exact ChevalleyDatum.range_torusPoints_le_borelSubgroup _ A ⟨_, rfl⟩

/-- If `F = γ_σ ∘ 𝒢(φ)` fixes a point `v T(s) u` of the big cell over a field, with `v ∈ U⁻(K)` and
`u ∈ U(K)`, then it fixes `v` and `u`. -/
theorem mem_fixedSubgroup_of_negativePoints_mul_torusPoints_mul_positivePoints_mem
    {K : Type v} [Field K] (φ : K →+* K) {v u : (t.scChevalleyDatum ht).points K}
    {s : Fin t.rank → Kˣ} (hv : v ∈ (t.scChevalleyDatum ht).negativePoints K)
    (hu : u ∈ (t.scChevalleyDatum ht).positivePoints K)
    (h : v * (t.scChevalleyDatum ht).torusPoints K s * u ∈ fixedSubgroup Φ[K, φ]) :
    v ∈ fixedSubgroup Φ[K, φ] ∧ u ∈ fixedSubgroup Φ[K, φ] := by
  rw [mem_fixedSubgroup, map_mul, map_mul] at h
  obtain ⟨s', hs'⟩ : ∃ s', (t.scChevalleyDatum ht).torusPoints K s' =
      Φ[K, φ] ((t.scChevalleyDatum ht).torusPoints K s) :=
    ⟨_, (t.chevalleyGraphAut_map_torusPoints ht hσ φ s).symm⟩
  rw [← hs'] at h
  have h' := (t.scChevalleyDatum ht).eq_of_negativePoints_mul_torusPoints_mul_positivePoints_eq
    (t.negativePoints_le_comap_chevalleyGraphAut_comp_map ht hσ φ hv) hv
    (t.positivePoints_le_comap_chevalleyGraphAut_comp_map ht hσ φ hu) hu h
  exact ⟨h'.1, h'.2.2⟩

end Stable

variable {O : Type w} {K : Type v} [CommRing O] [Field K] [Algebra O K]

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "ι" => GeneralLinear.IntegralPointsPresentation.map
  (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) O)
  (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) K) (algebraMap O K)

variable {φ : O →+* O} {φK : K →+* K} (hφ : ∀ x, φK (algebraMap O K x) = algebraMap O K (φ x))
include hφ

/-- The map `𝒢(O) → 𝒢(K)` intertwines the maps `F = γ_σ ∘ 𝒢(φ)` on both sides. -/
theorem chevalleyGraphAut_comp_map_algebraMap (g : (t.scChevalleyDatum ht).points O) :
    ι (Φ[O, φ] g) = Φ[K, φK] (ι g) := by
  have h : (algebraMap O K).comp φ = φK.comp (algebraMap O K) := RingHom.ext fun x ↦ (hφ x).symm
  refine (t.map_chevalleyGraphAut ht hσ _ _).trans (congrArg (t.chevalleyGraphAut ht hσ K) ?_)
  rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
    ← GeneralLinear.IntegralPointsPresentation.map_comp,
    ← GeneralLinear.IntegralPointsPresentation.map_comp, h]

/-- The map `𝒢(O) → 𝒢(K)` carries `𝒢(O)^F` into `𝒢(K)^F`. -/
theorem map_fixedSubgroup_chevalleyGraphAut_comp_map_le :
    (fixedSubgroup Φ[O, φ]).map ι ≤ fixedSubgroup Φ[K, φK] := by
  rintro _ ⟨k, hk, rfl⟩
  rw [mem_fixedSubgroup, ← t.chevalleyGraphAut_comp_map_algebraMap ht hσ hφ]
  exact congrArg _ hk

/-! ### The Iwasawa decomposition -/

section Iwasawa

variable [IsDomain O] [ValuationRing O] [IsFractionRing O K] {n : ℕ} (hn : σ ^ n = 1)
  (hadd : Function.Surjective fun x : O ↦ x - φ^[n] x)
  (hmul : Function.Surjective (MonoidHom.commutatorMap (Units.map (φ : O →* O))^[n]))
include hn hadd hmul

/-- **The Iwasawa decomposition of the fixed points of a graph–Frobenius map.** Let `O` be a
valuation ring with fraction field `K`, let `σ ^ n = 1`, and suppose that `x ↦ x - φⁿ x` is
surjective on `O` and `x ↦ x / φⁿ x` on the units of `O`. Then every point of `𝒢(K)^F` is a product
`b k` with `b ∈ B(K)` and `k ∈ 𝒢(O)^F`. Hence `b` is fixed by `F` too. -/
theorem exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_map_eq
    {g : (t.scChevalleyDatum ht).points K} (hg : Φ[K, φK] g = g) :
    ∃ b ∈ (t.scChevalleyDatum ht).borelSubgroup K, ∃ k : (t.scChevalleyDatum ht).points O,
      Φ[O, φ] k = k ∧ b * ι k = g := by
  obtain ⟨b, hb, k, -, rfl⟩ := (t.scChevalleyDatum ht).exists_mem_borelSubgroup_mul_map_eq O g
  have hinj := GeneralLinear.IntegralPointsPresentation.map_injective
    ((t.scChevalleyDatum ht).pointsPresentation O) ((t.scChevalleyDatum ht).pointsPresentation K)
    (IsFractionRing.injective O K)
  have hB := t.surjOn_commutatorMap_borelSubgroup ht hσ hn hadd hmul
  have hcomap : ((t.scChevalleyDatum ht).borelSubgroup K).comap ι =
      (t.scChevalleyDatum ht).borelSubgroup O :=
    Subgroup.map_injective hinj <| by
      rw [Subgroup.map_comap_eq, inf_comm,
        ChevalleyDatum.borelSubgroup_inf_range_map _ (IsFractionRing.injective O K)]
  rw [← hcomap] at hB
  exact MonoidHom.exists_fixed_mul_map_eq_of_surjOn_commutatorMap ι Φ[O, φ] Φ[K, φK]
    (t.chevalleyGraphAut_comp_map_algebraMap ht hσ hφ)
    (t.borelSubgroup_le_comap_chevalleyGraphAut_comp_map ht hσ φK) hB hb hg

/-- **The Iwasawa decomposition of the fixed points for the opposite unipotent subgroup.** Under
the hypotheses of `exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_map_eq`, every point of
`𝒢(K)^F` is a product `v T(s) k` with `v ∈ U⁻(K)` and `k ∈ 𝒢(O)^F`. -/
theorem exists_mem_negativePoints_mul_torusPoints_mul_map_eq_of_chevalleyGraphAut_map_eq
    {g : (t.scChevalleyDatum ht).points K} (hg : Φ[K, φK] g = g) :
    ∃ v ∈ (t.scChevalleyDatum ht).negativePoints K, ∃ s : Fin t.rank → Kˣ,
      ∃ k : (t.scChevalleyDatum ht).points O, Φ[O, φ] k = k ∧
        v * (t.scChevalleyDatum ht).torusPoints K s * ι k = g := by
  have := t.isReduced_simplyConnectedRootDatum ht
  -- Conjugate the decomposition of `n⁻¹ g` by a fixed lift `n` of the longest Weyl element.
  obtain ⟨n, hnF, hnw⟩ :=
    (t.exists_chevalleyGraphAut_map_eq_and_weylSubgroupQuotientMulEquiv_eq_iff ht hσ φ
      (MonoidHom.surjective_commutatorMap_compLeft_comp_arrowCongr σ _ hn hmul)
      (w := longestElement (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht))).mpr
      (RootPairing.mem_fixedWeylGroup_iff_weylGroupEquiv_eq.mp <|
        RootPairing.mem_fixedWeylGroup_iff.mpr <|
          RootPairing.commute_longestElement_of_mem_basedAut (diagramAut_mem_basedAut ht hσ))
  let m := (t.scChevalleyDatum ht).weylSubgroupMap O (algebraMap O K) n
  have hm : (m : (t.scChevalleyDatum ht).points K) = ι n :=
    ChevalleyDatum.coe_weylSubgroupMap _ O _ n
  have hmw : (t.scChevalleyDatum ht).weylProjection K m =
      longestElement (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) := by
    rw [← ChevalleyDatum.weylSubgroupQuotientMulEquiv_mk,
      ChevalleyDatum.weylSubgroupQuotientMulEquiv_mk_weylSubgroupMap, hnw]
  have hconj := (t.scChevalleyDatum ht).map_positivePoints_conj_eq_negativePoints K m (by
    rw [hmw, inversions_longestElement])
  have hmF : Φ[K, φK] (ι n) = ι n := by
    rw [← t.chevalleyGraphAut_comp_map_algebraMap ht hσ hφ]
    exact congrArg _ hnF
  obtain ⟨b, hb, k, hk, h⟩ := t.exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_map_eq ht
    hσ hφ hn hadd hmul (g := (ι n)⁻¹ * g) (by rw [map_mul, map_inv, hmF, hg])
  obtain ⟨u, hu, s, rfl⟩ := ((t.scChevalleyDatum ht).mem_borelSubgroup_iff K).mp hb
  obtain ⟨s', hs'⟩ := (Subgroup.mem_normalizer_iff.mp
    ((t.scChevalleyDatum ht).weylSubgroup_le_normalizer_range_torusPoints K m.property) _).mp
      ⟨s, rfl⟩
  have hnk : Φ[O, φ] (n * k) = n * k := by
    rw [map_mul, hk]
    exact congrArg (· * k) hnF
  refine ⟨_, hconj.le ⟨u, hu, rfl⟩, s', n * k, hnk, ?_⟩
  rw [hs', map_mul, ← mul_inv_cancel_left (ι n) g, ← h, ← hm]
  simp [mul_assoc]

end Iwasawa

/-! ### Fixed torus points -/

section Torus

omit [Algebra O K] hφ in
/-- The map `F = γ_σ ∘ 𝒢(φ)` fixes `T(s)` exactly when `φ (s i) = s (σ i)` for every node `i`. -/
theorem chevalleyGraphAut_map_torusPoints_eq_iff {A : Type*} [CommRing A] (φ : A →+* A)
    (s : Fin t.rank → Aˣ) :
    Φ[A, φ] ((t.scChevalleyDatum ht).torusPoints A s) = (t.scChevalleyDatum ht).torusPoints A s ↔
      ∀ i, Units.map (φ : A →* A) (s i) = s (σ i) := by
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, chevalleyGraphAut_map_torusPoints,
    (ChevalleyDatum.torusPoints_injective _ A).eq_iff, funext_iff, ← σ.forall_congr_right]
  simp

variable [IsFractionRing O K] {p : O} (hp : p ≠ 0) (hpu : ¬IsUnit p) (hφp : φ p = p)
  {π : Kˣ} (hπ : (π : K) = algebraMap O K p)

omit hφ in
include hp hpu hπ in
/-- A product of a power of `π` and a unit of `O` determines the exponent and the unit. -/
private theorem zpow_mul_map_eq_zpow_mul_map_iff {a b : ℤ} {u v : Oˣ} :
    π ^ a * Units.map (algebraMap O K : O →* K) u = π ^ b * Units.map (algebraMap O K : O →* K) v ↔
      a = b ∧ u = v := by
  have hinj := Units.map_injective (f := (algebraMap O K : O →* K)) (IsFractionRing.injective O K)
  have key {a b : ℤ} {u v : Oˣ} (h : π ^ a * Units.map (algebraMap O K : O →* K) u =
      π ^ b * Units.map (algebraMap O K : O →* K) v) : b ≤ a := by
    rw [← sub_nonneg, ← Submodule.algebraMap_zpow_mem_one_iff (E := K) hp hpu, ← hπ,
      Submodule.mem_one]
    refine ⟨(v * u⁻¹ : Oˣ), ?_⟩
    have h' : π ^ (a - b) = Units.map (algebraMap O K : O →* K) (v * u⁻¹) := by
      rw [zpow_sub, map_mul, map_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul,
        h, mul_comm]
    rw [← Units.val_zpow_eq_zpow_val, h']
    rfl
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain rfl := le_antisymm (key h.symm) (key h)
  exact ⟨rfl, hinj (mul_left_cancel h)⟩

omit [IsFractionRing O K] in
include hφp hπ in
/-- The extension of `φ` to `K` fixes the image `π` of an element of `O` fixed by `φ`. -/
private theorem map_uniformizer : Units.map (φK : K →* K) π = π :=
  Units.ext <| by simp [hπ, hφ, hφp]

include hp hpu hφp hπ in
/-- Let `p` be a nonzero nonunit of `O` fixed by `φ`, with image `π` in `K`. The map
`F = γ_σ ∘ 𝒢(φ)` fixes `T(π^l)` exactly when the cocharacter `l` is invariant under `σ`. -/
theorem chevalleyGraphAut_map_torusPoints_zpow_eq_iff (l : Fin t.rank → ℤ) :
    Φ[K, φK] ((t.scChevalleyDatum ht).torusPoints K fun i ↦ π ^ l i) =
        (t.scChevalleyDatum ht).torusPoints K (fun i ↦ π ^ l i) ↔
      ∀ i, l (σ i) = l i := by
  rw [chevalleyGraphAut_map_torusPoints_eq_iff]
  refine forall_congr' fun i ↦ ?_
  have h := zpow_mul_map_eq_zpow_mul_map_iff (K := K) hp hpu hπ (a := l i) (b := l (σ i))
    (u := 1) (v := 1)
  simp only [map_one, mul_one, and_true] at h
  rw [map_zpow, map_uniformizer hφ hφp hπ, h, eq_comm]

end Torus

/-! ### Dominant cocharacters -/

section Dominant

omit hφ

/-- Conjugation of `T(c^m)` by a representative `k` over `O` of the element `w` of the Weyl group
gives `T(c^l)`, where `l` pairs with a root `α` as `m` does with `w α`. -/
private theorem exists_conj_torusPoints_zpow_eq_of_weylSubgroup [Nontrivial O]
    (k : (t.scChevalleyDatum ht).weylSubgroup O) (c : Kˣ) (m : Fin t.rank → ℤ) :
    ∃ l : Fin t.rank → ℤ,
      (ι k)⁻¹ * (t.scChevalleyDatum ht).torusPoints K (fun i ↦ c ^ m i) * ι k =
        (t.scChevalleyDatum ht).torusPoints K (fun i ↦ c ^ l i) ∧
      ∀ γ, l ⬝ᵥ (t.scChevalleyDatum ht).coordinateRoot γ =
        m ⬝ᵥ ((t.scChevalleyDatum ht).weylSubgroupQuotientMulEquiv O (QuotientGroup.mk k) •
          (t.simplyConnectedRootDatum ht).root γ) := by
  obtain ⟨a, ha⟩ := t.simplyConnectedWeylWordProd_surjective ht
    ((t.scChevalleyDatum ht).weylSubgroupQuotientMulEquiv O (QuotientGroup.mk k))
  -- `k` is the pinned representative of the word `a` up to the torus.
  obtain ⟨r, hr⟩ : ∃ r, (k : (t.scChevalleyDatum ht).points O) =
      (a.map fun i ↦ (t.scChevalleyDatum ht).weylElement (t.simpleIndex ht i) O 1).prod *
        (t.scChevalleyDatum ht).torusPoints O r := by
    have h := ha
    rw [← ChevalleyDatum.weylSubgroupQuotientMulEquiv_mk_list_prod_simpleWeylLift_mul_torusPoints
      _ O a 1, EmbeddingLike.apply_eq_iff_eq, QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by rw [hr, ← ChevalleyDatum.coe_list_prod_simpleWeylLift]; simp⟩
  let X := (a.map (t.scChevalleyDatum ht).simpleReflectionCharacterMap).prod
  have hX (γ : Fin t.numRoots) : X ((t.scChevalleyDatum ht).coordinateRoot γ) =
      t.simplyConnectedWeylWordProd ht a • (t.simplyConnectedRootDatum ht).root γ := by
    have hE : (t.scChevalleyDatum ht).weightLatticeEmbedding = LinearMap.id :=
      LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring <| by simp
    simpa [hE] using ChevalleyDatum.weightLatticeEmbedding_list_prod_simpleReflectionCharacterMap
      (t.scChevalleyDatum ht) a ((t.scChevalleyDatum ht).coordinateRoot γ)
  refine ⟨fun i ↦ m ⬝ᵥ X (Pi.single i 1), ?_, fun γ ↦ ?_⟩
  · have h := (t.scChevalleyDatum ht).isCharacterMap_conj_inv_weylWord a K |>.map_apply
      (fun i ↦ c ^ m i)
    have hT : torusPointMap X (fun i ↦ c ^ m i) = fun i ↦ c ^ (m ⬝ᵥ X (Pi.single i 1)) :=
      funext fun i ↦ by rw [torusPointMap_apply, torusCharacter_zpow, dotProduct]
    rw [hT, MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv, mul_assoc] at h
    rw [hr, map_mul, ChevalleyDatum.map_list_prod_weylElement, ChevalleyDatum.map_torusPoints,
      mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc _ _ ((t.scChevalleyDatum ht).torusPoints K _),
      ← mul_assoc _ _ ((t.scChevalleyDatum ht).torusPoints K _), h, ← map_mul, ← map_inv, ← map_mul]
    simp [mul_comm]
  · rw [← ha, ← hX]
    have h := LinearMap.pi_apply_eq_sum_univ (dotProductEquiv ℤ (Fin t.rank) m ∘ₗ X)
      ((t.scChevalleyDatum ht).coordinateRoot γ)
    have he (i : Fin t.rank) : (Pi.single i 1 : Fin t.rank → ℤ) = fun j ↦ if i = j then 1 else 0 :=
      funext fun j ↦ by simp [Pi.single_apply, eq_comm]
    simp only [he]
    simpa [dotProduct, mul_comm] using h.symm

/-- A `σ`-invariant cocharacter becomes dominant under conjugation by a fixed representative over
`O` of an element of the Weyl group. -/
private theorem exists_conj_torusPoints_zpow_eq [Nontrivial O] {n : ℕ} (hn : σ ^ n = 1)
    (hmul : Function.Surjective (MonoidHom.commutatorMap (Units.map (φ : O →* O))^[n]))
    (c : Kˣ) {m : Fin t.rank → ℤ} (hm : ∀ i, m (σ i) = m i) :
    ∃ l ∈ (t.scChevalleyDatum ht).dominantCocharacters, ∃ k, Φ[O, φ] k = k ∧
      (ι k)⁻¹ * (t.scChevalleyDatum ht).torusPoints K (fun i ↦ c ^ m i) * ι k =
        (t.scChevalleyDatum ht).torusPoints K (fun i ↦ c ^ l i) := by
  obtain ⟨w, hw, hdom⟩ := RootPairing.exists_forall_commute_and_map_smul_root_nonneg
    (t.simplyConnectedBase ht) (dotProductEquiv ℤ (Fin t.rank) m).toAddMonoidHom
  have hw' := hw _ (diagramAut_mem_basedAut ht hσ) fun x ↦ by
    rw [← RootPairing.Equiv.weightHom_apply_eq_smul, RootPairing.Equiv.weightHom_apply]
    simp only [LinearMap.toAddMonoidHom_coe, dotProductEquiv_apply_apply,
      LinearEquiv.coe_toLinearMap, RootPairing.Equiv.weightEquiv_apply, diagramAut_weightMap,
      dotProduct]
    rw [← _root_.Equiv.sum_comp σ]
    simp [hm]
  obtain ⟨k, hk, rfl⟩ :=
    (t.exists_chevalleyGraphAut_map_eq_and_weylSubgroupQuotientMulEquiv_eq_iff ht hσ φ
      (MonoidHom.surjective_commutatorMap_compLeft_comp_arrowCongr σ _ hn hmul) (w := w)).mpr
      (RootPairing.mem_fixedWeylGroup_iff_weylGroupEquiv_eq.mp <|
        RootPairing.mem_fixedWeylGroup_iff.mpr hw')
  obtain ⟨l, hl, hlm⟩ := exists_conj_torusPoints_zpow_eq_of_weylSubgroup ht k c m
  refine ⟨l, ChevalleyDatum.mem_dominantCocharacters_iff _ |>.mpr fun i ↦ ?_, k, hk, hl⟩
  rw [hlm]
  exact hdom _ ((t.mem_support_simplyConnectedBase ht).mpr (by simp))

end Dominant

/-! ### The Cartan decomposition -/

section Cartan

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {p : O}
  (hp : Irreducible p) (hφp : φ p = p) {π : Kˣ} (hπ : (π : K) = algebraMap O K p)

include hp hφp hπ in
/-- A fixed torus point over `K` is a product `T(π^m) T(r)` with `m` invariant under `σ` and `T(r)`
a fixed torus point over `O`. -/
private theorem exists_eq_zpow_mul_of_chevalleyGraphAut_map_torusPoints_eq {s : Fin t.rank → Kˣ}
    (hs : Φ[K, φK] ((t.scChevalleyDatum ht).torusPoints K s) =
      (t.scChevalleyDatum ht).torusPoints K s) :
    ∃ m : Fin t.rank → ℤ, (∀ i, m (σ i) = m i) ∧ ∃ k, Φ[O, φ] k = k ∧
      (t.scChevalleyDatum ht).torusPoints K s =
        (t.scChevalleyDatum ht).torusPoints K (fun i ↦ π ^ m i) * ι k := by
  have hs' (i : Fin t.rank) : ∃ (n : ℤ) (u : Oˣ),
      s i = π ^ n * Units.map (algebraMap O K : O →* K) u := by
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hp
      (s i).ne_zero
    exact ⟨n, u, Units.ext (by simp [hu, hπ, Units.smul_def, Algebra.smul_def, mul_comm])⟩
  choose m r hr using hs'
  have h (i : Fin t.rank) : m i = m (σ i) ∧ Units.map (φ : O →* O) (r i) = r (σ i) := by
    rw [← zpow_mul_map_eq_zpow_mul_map_iff (K := K) hp.ne_zero hp.not_isUnit hπ, ← hr (σ i),
      ← (chevalleyGraphAut_map_torusPoints_eq_iff ht hσ φK s).mp hs i, hr i, map_mul, map_zpow,
      map_uniformizer hφ hφp hπ]
    congr 1
    exact Units.ext (by simp [hφ])
  refine ⟨m, fun i ↦ (h i).1.symm, (t.scChevalleyDatum ht).torusPoints O r,
    (chevalleyGraphAut_map_torusPoints_eq_iff ht hσ φ r).mpr fun i ↦ (h i).2, ?_⟩
  rw [ChevalleyDatum.map_torusPoints, ← map_mul]
  exact congrArg _ (funext hr)

variable {n : ℕ} (hn : σ ^ n = 1) (hadd : Function.Surjective fun x ↦ x - φ^[n] x)
  (hmul : Function.Surjective (MonoidHom.commutatorMap (Units.map (φ : O →* O))^[n]))
include hp hφp hπ hn hadd hmul

/-- **The Cartan decomposition of the fixed points of a graph–Frobenius map: existence.** Let `O` be
a discrete valuation ring with fraction field `K`, and let `p` be a uniformizer of `O` fixed by `φ`,
with image `π` in `K`. Let `σ ^ n = 1`, and suppose that `x ↦ x - φⁿ x` is surjective on `O` and
`x ↦ x / φⁿ x` on the units of `O`. Then every point of `𝒢(K)^F` is a product `k T(π^l) k'` with `k`
and `k'` in `𝒢(O)^F` and `l` a dominant cocharacter invariant under `σ`. -/
theorem exists_eq_map_mul_torusPoints_zpow_mul_map_of_chevalleyGraphAut_map_eq
    {g : (t.scChevalleyDatum ht).points K} (hg : Φ[K, φK] g = g) :
    ∃ l ∈ (t.scChevalleyDatum ht).dominantCocharacters, (∀ i, l (σ i) = l i) ∧
      ∃ k k', Φ[O, φ] k = k ∧ Φ[O, φ] k' = k' ∧
        g = ι k * (t.scChevalleyDatum ht).torusPoints K (fun i ↦ π ^ l i) * ι k' := by
  have hinj := GeneralLinear.IntegralPointsPresentation.map_injective
    ((t.scChevalleyDatum ht).pointsPresentation O) ((t.scChevalleyDatum ht).pointsPresentation K)
    (IsFractionRing.injective O K)
  have hι (k : (t.scChevalleyDatum ht).points O) :
      ι k ∈ fixedSubgroup Φ[K, φK] ↔ Φ[O, φ] k = k := by
    rw [mem_fixedSubgroup, ← t.chevalleyGraphAut_comp_map_algebraMap ht hσ hφ,
      hinj.eq_iff]
  -- Over a subgroup with Iwasawa decompositions, the Cartan decomposition holds up to the torus.
  obtain ⟨s, k, k', hk, hk', rfl⟩ :=
    (t.scChevalleyDatum ht).exists_eq_map_mul_torusPoints_mul_map_of_mem (O := O)
      (H := fixedSubgroup Φ[K, φK])
      (fun _ hv _ _ hu ↦
        t.mem_fixedSubgroup_of_negativePoints_mul_torusPoints_mul_positivePoints_mem ht hσ φK hv hu)
      (fun g hg ↦
        have ⟨b, hb, k, hk, h⟩ := t.exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_map_eq
          ht hσ hφ hn hadd hmul hg
        ⟨b, hb, k, (hι k).mpr hk, h⟩)
      (fun g hg ↦
        have ⟨v, hv, s, k, hk, h⟩ :=
          t.exists_mem_negativePoints_mul_torusPoints_mul_map_eq_of_chevalleyGraphAut_map_eq
            ht hσ hφ hn hadd hmul hg
        ⟨v, hv, s, k, (hι k).mpr hk, h⟩) hg
  have hs : (t.scChevalleyDatum ht).torusPoints K s ∈ fixedSubgroup Φ[K, φK] := by
    rwa [← Subgroup.mul_mem_cancel_left _ hk, ← Subgroup.mul_mem_cancel_right _ hk']
  obtain ⟨m, hm, r, hr, hsm⟩ :=
    t.exists_eq_zpow_mul_of_chevalleyGraphAut_map_torusPoints_eq ht hσ hφ hp hφp hπ hs
  obtain ⟨l, hl, e, he, hle⟩ := t.exists_conj_torusPoints_zpow_eq ht hσ hn hmul π hm
  refine ⟨l, hl, ?_, k * e, e⁻¹ * r * k', ?_, ?_, ?_⟩
  · rw [← t.chevalleyGraphAut_map_torusPoints_zpow_eq_iff ht hσ hφ hp.ne_zero hp.not_isUnit hφp hπ,
      ← hle, ← mem_fixedSubgroup]
    exact mul_mem (mul_mem (inv_mem ((hι e).mpr he))
      ((t.chevalleyGraphAut_map_torusPoints_zpow_eq_iff ht hσ hφ hp.ne_zero hp.not_isUnit hφp
        hπ m).mpr hm)) ((hι e).mpr he)
  · rw [map_mul, (hι k).mp hk, he]
  · rw [map_mul, map_mul, map_inv, (hι k').mp hk', he, hr]
  · rw [hsm, ← hle]
    simp [mul_assoc]

/-- **The Cartan decomposition of the fixed points of a graph–Frobenius map.** Under the hypotheses
of `exists_eq_map_mul_torusPoints_zpow_mul_map_of_chevalleyGraphAut_map_eq`, every point of `𝒢(K)^F`
lies in the double coset `𝒢(O)^F T(π^l) 𝒢(O)^F` of exactly one dominant cocharacter `l` invariant
under `σ`. -/
theorem existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_eq
    {g : (t.scChevalleyDatum ht).points K} (hg : Φ[K, φK] g = g) :
    ∃! l : {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧ ∀ i, l (σ i) = l i},
      g ∈ DoubleCoset.doubleCoset
        ((t.scChevalleyDatum ht).torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i)
        ((fixedSubgroup Φ[O, φ]).map ι) ((fixedSubgroup Φ[O, φ]).map ι) := by
  obtain ⟨l, hl, hlσ, k, k', hk, hk', h⟩ :=
    t.exists_eq_map_mul_torusPoints_zpow_mul_map_of_chevalleyGraphAut_map_eq ht hσ hφ hp hφp hπ
      hn hadd hmul hg
  have hmem : g ∈ DoubleCoset.doubleCoset ((t.scChevalleyDatum ht).torusPoints K fun i ↦ π ^ l i)
      ((fixedSubgroup Φ[O, φ]).map ι) ((fixedSubgroup Φ[O, φ]).map ι) :=
    DoubleCoset.mem_doubleCoset.mpr ⟨_, ⟨k, hk, rfl⟩, _, ⟨k', hk', rfl⟩, h⟩
  refine ⟨⟨l, hl, hlσ⟩, hmem, fun l' h' ↦ Subtype.ext ?_⟩
  have hu := ((t.scChevalleyDatum ht).existsUnique_dominantCocharacters_mem_doubleCoset hp hπ
    g).unique (y₁ := ⟨l', l'.property.1⟩) (y₂ := ⟨l, hl⟩)
  have hle : (fixedSubgroup Φ[O, φ]).map ι ≤ (ι).range := Subgroup.map_le_range _ _
  exact congrArg (fun x : (t.scChevalleyDatum ht).dominantCocharacters ↦ (x : Fin t.rank → ℤ))
    (hu (Set.mul_subset_mul (Set.mul_subset_mul_right hle) hle h')
      (Set.mul_subset_mul (Set.mul_subset_mul_right hle) hle hmem))

/-- **The Cartan decomposition of the fixed points as a bijection** of the `σ`-invariant dominant
cocharacters with `𝒢(O)^F \ 𝒢(K)^F / 𝒢(O)^F`, sending `l` to the double coset of `T(π^l)`. -/
noncomputable def fixedDominantCocharactersEquivDoubleCosetQuotient :
    {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧ ∀ i, l (σ i) = l i} ≃
      DoubleCoset.Quotient
        (((fixedSubgroup Φ[O, φ]).map ι).subgroupOf (fixedSubgroup Φ[K, φK]) :
          Set (fixedSubgroup Φ[K, φK]))
        (((fixedSubgroup Φ[O, φ]).map ι).subgroupOf (fixedSubgroup Φ[K, φK]) :
          Set (fixedSubgroup Φ[K, φK])) :=
  .ofBijective
    (fun l ↦ DoubleCoset.mk _ _
      ⟨(t.scChevalleyDatum ht).torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i,
        (t.chevalleyGraphAut_map_torusPoints_zpow_eq_iff ht hσ hφ hp.ne_zero hp.not_isUnit hφp hπ
          l).mpr l.property.2⟩) <| by
    have hle := t.map_fixedSubgroup_chevalleyGraphAut_comp_map_le ht hσ hφ
    refine Function.bijective_iff_existsUnique _ |>.mpr fun q ↦ ?_
    obtain ⟨g, rfl⟩ : ∃ g, DoubleCoset.mk _ _ g = q := ⟨q.out, DoubleCoset.out_eq' q⟩
    refine (existsUnique_congr fun l ↦ ?_).mp
      (t.existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_eq ht hσ hφ hp
        hφp hπ hn hadd hmul g.property)
    rw [eq_comm, doubleCosetMk_eq_mk_iff_mem, Subgroup.mem_doubleCoset_subgroupOf_iff hle]

/-- The bijection of the Cartan decomposition of `𝒢(K)^F` sends `l` to the double coset of
`T(π^l)`. -/
theorem fixedDominantCocharactersEquivDoubleCosetQuotient_apply
    (l : {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧ ∀ i, l (σ i) = l i}) :
    t.fixedDominantCocharactersEquivDoubleCosetQuotient ht hσ hφ hp hφp hπ hn hadd hmul l =
      DoubleCoset.mk _ _
        ⟨(t.scChevalleyDatum ht).torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i,
          (t.chevalleyGraphAut_map_torusPoints_zpow_eq_iff ht hσ hφ hp.ne_zero hp.not_isUnit hφp
            hπ l).mpr l.property.2⟩ :=
  (rfl)

/-- The inverse of the bijection of the Cartan decomposition of `𝒢(K)^F` sends the double coset of
`g` to the cocharacter `l` with `g ∈ 𝒢(O)^F T(π^l) 𝒢(O)^F`. -/
theorem fixedDominantCocharactersEquivDoubleCosetQuotient_symm_mk_eq_iff
    {g : fixedSubgroup Φ[K, φK]}
    {l : {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧ ∀ i, l (σ i) = l i}} :
    (t.fixedDominantCocharactersEquivDoubleCosetQuotient ht hσ hφ hp hφp hπ hn hadd hmul).symm
        (DoubleCoset.mk _ _ g) = l ↔
      (g : (t.scChevalleyDatum ht).points K) ∈ DoubleCoset.doubleCoset
        ((t.scChevalleyDatum ht).torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i)
        ((fixedSubgroup Φ[O, φ]).map ι) ((fixedSubgroup Φ[O, φ]).map ι) := by
  have hle := t.map_fixedSubgroup_chevalleyGraphAut_comp_map_le ht hσ hφ
  rw [_root_.Equiv.symm_apply_eq, fixedDominantCocharactersEquivDoubleCosetQuotient_apply,
    doubleCosetMk_eq_mk_iff_mem, Subgroup.mem_doubleCoset_subgroupOf_iff hle]

end Cartan

end TauCeti.DynkinType
