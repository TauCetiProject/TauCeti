/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Dominance
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Minor
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.PrincipalMinor
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Points
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Word
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Double cosets of a Chevalley group and the dominance order on cocharacters

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ`, torus `T` and positive unipotent
subgroup `U`. Let `O → K` be a homomorphism of commutative rings, and `π` a unit of `K` that comes
from `O` while `π⁻¹` does not, for instance a uniformizer of a discrete valuation ring with fraction
field `K`. This file compares the translates `π^l U(K)` with the double cosets of `𝒢(O)`: if

`π^l u ∈ 𝒢(O) π^l' 𝒢(O)`, with `u ∈ U(K)` and `l'` a dominant cocharacter,

then `⟨l, χ⟩ ≤ ⟨l', χ⟩` for every dominant character `χ` of the torus, that is, `l` is below `l'` in
the dominance order `TauCeti.DynkinType.ChevalleyDatum.DominanceLE`. If `l = l'` and `O` is local,
this happens only if `π^l u π^{-l}` lies in `𝒢(O)`. These are the two facts on which the
triangularity of the Satake transform rests.

For the inequality, some multiple of `χ` is `∑ j, η (ω j) • ω j`, where the `ω j` are the weights of
the representation of `D`, with multiplicity, and `η` is a dominant cocharacter. This is a sum of
the weights `μ_c = ∑ ω j`, over the `j` with `η (ω j) ≥ c`, of the minors of a matrix of `𝒢` on the
weight vectors with `η (ω j) ≥ c`. These minors are invariant under `U⁻` on the left and under `U`
on the right. Localize, so that `O` is local. A Weyl translate of the big cell of `𝒢(O)` contains
the right factor of `π^l u` in `𝒢(O) π^l' 𝒢(O)`, and comparing the values of the minors gives
`⟨l, μ_c⟩ ≤ ⟨l', w μ_c⟩` for an element `w` of the Weyl group that does not depend on `c`. Hence
`⟨l, χ⟩ ≤ ⟨l', w χ⟩ ≤ ⟨l', χ⟩`.

The case `u = 1` gives the uniqueness of the Cartan decomposition, in
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Cartan.Basic`. Minors for arbitrary dominant
degrees `η` are needed because the weights of the leading weight-block minors of
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Minor` need not span the cone of dominant
characters.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.dominanceLE_of_torusPoints_zpow_mul_mem_doubleCoset`: the
  inequality.
* `TauCeti.DynkinType.ChevalleyDatum.torusPoints_zpow_mul_mem_doubleCoset_self_iff`: the case
  `l = l'`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.4.
* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
-/

public section

open scoped Matrix
open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

variable {O : Type w} {K : Type v} [CommRing O] [CommRing K] {f : O →+* K}

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "ψ" => GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation O)
  (D.pointsPresentation K) f

/-- Let `O` be local. If `g = k π^l' k'` with `l'` dominant, then `π^m y = z g` for a cocharacter
`m` below `l'`, a point `y` of the big cell of `𝒢(O)` and a point `z` of `𝒢(O)`. -/
private theorem exists_torusPoints_zpow_mul_map_eq [IsLocalRing O] {π : Kˣ} {l' : Fin t.rank → ℤ}
    (hl' : l' ∈ D.dominantCocharacters) {g : D.points K}
    (h : g ∈ DoubleCoset.doubleCoset (D.torusPoints K fun i ↦ π ^ l' i) (ψ).range (ψ).range) :
    ∃ m, D.DominanceLE m l' ∧ ∃ y ∈ Set.range (D.bigCellMul O), ∃ z,
      D.torusPoints K (fun i ↦ π ^ m i) * ψ y = ψ z * g := by
  obtain ⟨_, ⟨k, rfl⟩, _, ⟨k', rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
  -- Write `k' = n y` with `y` in the big cell and `n` a word in the simple Weyl representatives.
  choose r hr using t.simplyConnectedWeylWordProd_surjective ht
  obtain ⟨w, hw⟩ := D.exists_inv_mul_mem_range_bigCellMul O
    (fun w ↦ ((r w).map (D.simpleWeylLift O)).prod) (fun w ↦ by
      rw [D.list_prod_map_simpleWeylLift, ← D.weylQuotientLift_simplyConnectedWeylWordProd, hr,
        weylSubgroupQuotientMulEquiv_weylQuotientLift]) k'
  rw [coe_list_prod_simpleWeylLift] at hw
  generalize r w = w at hw
  set n := (w.map fun i ↦ D.weylElement (t.simpleIndex ht i) O 1).prod
  have hn : ψ n = (w.map fun i ↦ D.weylElement (t.simpleIndex ht i) K 1).prod :=
    D.map_list_prod_weylElement f w
  have hconj := (D.isCharacterMap_conj_inv_weylWord w K).map_apply fun i ↦ π ^ l' i
  rw [← hn] at hconj
  let W := (w.map D.simpleReflectionCharacterMap).prod
  have hm (χ : Fin t.rank → ℤ) : (fun i ↦ l' ⬝ᵥ W (Pi.single i 1)) ⬝ᵥ χ = l' ⬝ᵥ W χ := by
    conv_rhs => rw [pi_eq_sum_univ' χ]
    simp only [map_sum, map_zsmul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  -- Take for `m` the translate of `l'` by the Weyl-group element of `w`.
  refine ⟨fun i ↦ l' ⬝ᵥ W (Pi.single i 1), dominanceLE_iff.mpr fun χ hχ ↦ ?_, n⁻¹ * k', hw,
    n⁻¹ * k⁻¹, ?_⟩
  · rw [hm]
    exact D.dotProduct_list_prod_simpleReflectionCharacterMap_le_of_mem_dominantCocharacters
      hl' hχ w
  · have hT : (fun i ↦ π ^ (l' ⬝ᵥ W (Pi.single i 1))) = torusPointMap W fun i ↦ π ^ l' i :=
      funext fun i ↦ by rw [torusPointMap_apply, torusCharacter_zpow, dotProduct]
    rw [hT, ← hconj]
    simp [mul_assoc]

/-- Let `π` come from `O`, while `π⁻¹` does not. If `π^m y = z π^l u`, for a point `y` of the big
cell of `𝒢(O)`, a point `z` of `𝒢(O)` and `u ∈ U(K)`, then `l` is below `m` in the dominance order.
-/
private theorem dominanceLE_of_torusPoints_zpow_mul_map_eq {p : O} {π : Kˣ} (hπ : (π : K) = f p)
    (hπ' : (↑π⁻¹ : K) ∉ Set.range f) {l m : Fin t.rank → ℤ}
    {u : D.points K} (hu : u ∈ D.positivePoints K) {y z : D.points O}
    (hy : y ∈ Set.range (D.bigCellMul O))
    (h : D.torusPoints K (fun i ↦ π ^ m i) * ψ y = ψ z * (D.torusPoints K (fun i ↦ π ^ l i) * u)) :
    D.DominanceLE l m := by
  refine dominanceLE_iff.mpr fun χ hχ ↦ ?_
  obtain ⟨n, η, hn, hη, hsum⟩ := D.exists_nsmul_eq_sum_zsmul_coordinateWeight hχ
  -- Compare the minors of the two sides on the weight vectors of degree at least `c`.
  have key (c : ℤ) : l ⬝ᵥ ∑ j with c ≤ η (D.weight j), D.coordinateWeight j ≤
      m ⬝ᵥ ∑ j with c ≤ η (D.weight j), D.coordinateWeight j := by
    refine le_of_val_zpow_mul_map_eq hπ.symm hπ' (D.isUnit_principalMinor_filter_le_degree hη c hy)
      (b := D.principalMinor {j | c ≤ η (D.weight j)} z) (.all _ _) ?_
    rw [← principalMinor_map, ← principalMinor_map]
    simpa only [← mul_assoc, D.principalMinor_filter_le_degree_mul_of_mem_positivePoints hη c _ hu,
      principalMinor_torusPoints_mul, principalMinor_mul_torusPoints,
      torusCharacter_zpow, dotProduct] using
        congrArg (D.principalMinor {j | c ≤ η (D.weight j)}) h
  -- Sum over all `c`.
  have hcake := (AddSubmonoid.nonneg ℤ).sum_zsmul_mem_of_forall_sum_filter_le_mem Finset.univ
    (d := fun j ↦ (m - l) ⬝ᵥ D.coordinateWeight j) (w := fun j ↦ η (D.weight j))
    (fun c ↦ by
      rw [← dotProduct_sum, AddSubmonoid.mem_nonneg, sub_dotProduct, sub_nonneg]
      exact key c)
    (by simp [← dotProduct_sum])
  simp only [← dotProduct_smul] at hcake
  rw [← dotProduct_sum, ← hsum, AddSubmonoid.mem_nonneg, dotProduct_smul, sub_dotProduct,
    nsmul_eq_mul] at hcake
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hcake (by positivity))

/-- **Double cosets and the dominance order.** Let `f : O →+* K` be a homomorphism of commutative
rings and `π` a unit of `K` that lies in the range of `f`, while `π⁻¹` does not. If `f` is
injective, this says that `π` is the image of a nonunit
(`Function.Injective.val_inv_notMem_range`). If `l'` is a dominant cocharacter and `π^l u`, with
`u ∈ U(K)`, lies in the double coset of `π^l'` for the image of `𝒢(O)`, then `l` is below `l'` in
the dominance order. -/
theorem dominanceLE_of_torusPoints_zpow_mul_mem_doubleCoset {p : O} {π : Kˣ} (hπ : (π : K) = f p)
    (hπ' : (↑π⁻¹ : K) ∉ Set.range f) {l l' : Fin t.rank → ℤ}
    (hl' : l' ∈ D.dominantCocharacters) {u : D.points K} (hu : u ∈ D.positivePoints K)
    (h : D.torusPoints K (fun i ↦ π ^ l i) * u ∈
      DoubleCoset.doubleCoset (D.torusPoints K fun i ↦ π ^ l' i) (ψ).range (ψ).range) :
    D.DominanceLE l l' := by
  -- As `π⁻¹` is not in the range of `f`, some maximal ideal of `O` contains `p` and the kernel.
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {p} ⊔ RingHom.ker f) fun htop ↦ by
    obtain ⟨q, k, hk, hq⟩ := Ideal.mem_span_singleton_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
    refine hπ' ⟨q, Units.eq_inv_of_mul_eq_one_right ?_⟩
    rw [hπ, ← map_mul, ← map_one f, ← hq, map_add, RingHom.mem_ker.mp hk, add_zero]
  obtain ⟨hpm, hker⟩ := sup_le_iff.mp hle
  rw [Ideal.span_singleton_le_iff_mem] at hpm
  -- Localize `O` and `K` at this ideal.
  let e := algebraMap O (Localization.AtPrime m)
  let e' := algebraMap K (Localization (m.primeCompl.map f))
  let F : Localization.AtPrime m →+* Localization (m.primeCompl.map f) :=
    IsLocalization.map _ f m.primeCompl.le_comap_map
  have hF : F.comp e = e'.comp f := IsLocalization.map_comp _
  have : Nontrivial (Localization (m.primeCompl.map f)) :=
    not_subsingleton_iff_nontrivial.mp fun h ↦ by
      obtain ⟨x, hx, hx0⟩ := (IsLocalization.subsingleton_iff (M := m.primeCompl.map f)).mp h
      exact hx (hker hx0)
  have hpe : ¬IsUnit (e p) := by
    rwa [IsLocalization.AtPrime.isUnit_to_map_iff _ m, Ideal.mem_primeCompl_iff, not_not]
  have hπe : (Units.map (e' : K →* Localization (m.primeCompl.map f)) π).val = F (e p) := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, hπ, ← RingHom.comp_apply, ← RingHom.comp_apply, hF]
  let κ := (D.pointsPresentation K).map (D.pointsPresentation _) e'
  let ε := (D.pointsPresentation O).map (D.pointsPresentation _) e
  let Φ := (D.pointsPresentation _).map (D.pointsPresentation _) F
  have hcomp (g : D.points O) : κ (ψ g) = Φ (ε g) := by
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
      ← (D.pointsPresentation O).map_comp (D.pointsPresentation _),
      ← (D.pointsPresentation O).map_comp (D.pointsPresentation _), hF]
  have hT (l : Fin t.rank → ℤ) : κ (D.torusPoints K fun i ↦ π ^ l i) =
      D.torusPoints _ fun i ↦ Units.map (e' : K →* _) π ^ l i := by
    rw [map_torusPoints]
    simp only [RingHom.toMonoidHom_eq_coe, map_zpow]
  have hκ : κ (D.torusPoints K (fun i ↦ π ^ l i) * u) ∈ DoubleCoset.doubleCoset
      (D.torusPoints _ fun i ↦ Units.map (e' : K →* _) π ^ l' i) Φ.range Φ.range := by
    obtain ⟨_, ⟨k, rfl⟩, _, ⟨k', rfl⟩, h⟩ := DoubleCoset.mem_doubleCoset.mp h
    refine DoubleCoset.mem_doubleCoset.mpr ⟨_, ⟨ε k, rfl⟩, _, ⟨ε k', rfl⟩, ?_⟩
    simpa only [map_mul, hT, hcomp] using congrArg κ h
  obtain ⟨m, hm, y, hy, z, hyz⟩ := D.exists_torusPoints_zpow_mul_map_eq hl' hκ
  rw [map_mul, hT] at hyz
  exact (D.dominanceLE_of_torusPoints_zpow_mul_map_eq hπe (F.val_inv_notMem_range hpe hπe.symm)
    (D.map_positivePoints_le e' ⟨u, hu, rfl⟩) hy hyz).trans hm

/-- Conjugation by `π^l`, for a dominant cocharacter `l`, maps the integral points of `U` to
integral points. -/
theorem torusPoints_zpow_mul_map_mul_inv_mem_range {p : O} {π : Kˣ} (hπ : (π : K) = f p)
    {l : Fin t.rank → ℤ} (hl : l ∈ D.dominantCocharacters) {u : D.points O}
    (hu : u ∈ D.positivePoints O) :
    D.torusPoints K (fun i ↦ π ^ l i) * ψ u * (D.torusPoints K fun i ↦ π ^ l i)⁻¹ ∈ (ψ).range := by
  have hle : D.positivePoints O ≤ (ψ).range.comap
      ((MulAut.conj (D.torusPoints K fun i ↦ π ^ l i)).toMonoidHom.comp ψ) := by
    refine D.positivePoints_le_iff.mpr fun γ hγ v ↦ ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
      (D.dotProduct_nonneg_of_mem_dominantCocharacters hl (χ := D.coordinateRoot γ) (by
        rw [weightLatticeEmbedding_coordinateRoot]
        exact root_mem_posRootCone_of_mem_posRoots _ _ (t.posRoots_rationalRootSystem ht ▸ hγ)))
    have hchar : (torusCharacter (fun i ↦ π ^ l i) (D.coordinateRoot γ) : K) = f (p ^ n) := by
      rw [torusCharacter_zpow, ← dotProduct, hn, zpow_natCast, Units.val_pow_eq_pow_val, hπ,
        map_pow]
    refine ⟨D.rootSubgroupPoints γ O (.ofAdd (p ^ n * v.toAdd)), ?_⟩
    rw [MonoidHom.comp_apply, map_rootSubgroupPoints, map_rootSubgroupPoints]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, torusPoints_conj_rootSubgroupPoints,
      hchar, toAdd_ofAdd, map_mul]
  simpa only [Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply] using hle hu

/-- Let `l` be a dominant cocharacter, `y` and `z` points of the big cell of `𝒢(O)` and `u ∈ U(K)`.
If `π^l y = z π^l u`, then `π^l u π^{-l}` comes from a point of `𝒢(O)`. -/
private theorem torusPoints_zpow_mul_mul_inv_mem_range {p : O} {π : Kˣ} (hπ : (π : K) = f p)
    {l : Fin t.rank → ℤ} (hl : l ∈ D.dominantCocharacters) {u : D.points K}
    (hu : u ∈ D.positivePoints K) {y z : D.points O} (hy : y ∈ Set.range (D.bigCellMul O))
    (hz : z ∈ Set.range (D.bigCellMul O))
    (hyz : D.torusPoints K (fun i ↦ π ^ l i) * ψ y =
      ψ z * (D.torusPoints K (fun i ↦ π ^ l i) * u)) :
    D.torusPoints K (fun i ↦ π ^ l i) * u * (D.torusPoints K fun i ↦ π ^ l i)⁻¹ ∈ (ψ).range := by
  obtain ⟨v₁, hv₁, s₁, u₁, hu₁, rfl⟩ := D.mem_range_bigCellMul_iff.mp hy
  obtain ⟨v₂, hv₂, s₂, u₂, hu₂, rfl⟩ := D.mem_range_bigCellMul_iff.mp hz
  -- Compare the factors of the two sides in `U⁻ T U`.
  obtain ⟨v, hv, hTv⟩ := D.exists_mem_subsystemPoints_torusPoints_mul_eq
    ((D.negativePoints_def K).le (D.map_negativePoints_le f ⟨v₁, hv₁, rfl⟩)) fun i ↦ π ^ l i
  obtain ⟨u', hu', hTu⟩ := D.exists_mem_subsystemPoints_mul_torusPoints_eq
    ((D.positivePoints_def K).le (D.map_positivePoints_le f ⟨u₂, hu₂, rfl⟩)) fun i ↦ π ^ l i
  rw [← negativePoints_def] at hv
  rw [← positivePoints_def] at hu'
  obtain ⟨r₁, hr₁⟩ : ∃ r, ψ (D.torusPoints O s₁) = D.torusPoints K r := ⟨_, D.map_torusPoints f s₁⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, ψ (D.torusPoints O s₂) = D.torusPoints K r := ⟨_, D.map_torusPoints f s₂⟩
  replace hyz : v * D.torusPoints K ((fun i ↦ π ^ l i) * r₁) * ψ u₁ =
      ψ v₂ * D.torusPoints K (r₂ * fun i ↦ π ^ l i) * (u' * u) := by
    simp only [map_mul ψ, hr₁, hr₂, ← mul_assoc, hTv] at hyz
    rw [mul_assoc _ (ψ u₂), hTu] at hyz
    simpa only [map_mul, mul_assoc] using hyz
  obtain ⟨-, -, hu₁u⟩ := D.eq_of_negativePoints_mul_torusPoints_mul_positivePoints_eq hv
    (D.map_negativePoints_le f ⟨v₂, hv₂, rfl⟩) (D.map_positivePoints_le f ⟨u₁, hu₁, rfl⟩)
    (mul_mem hu' hu) hyz
  obtain ⟨k, hk⟩ := D.torusPoints_zpow_mul_map_mul_inv_mem_range hπ hl hu₁
  refine ⟨u₂⁻¹ * k, ?_⟩
  rw [map_mul, hk, hu₁u, map_inv, inv_mul_eq_iff_eq_mul]
  simp only [← mul_assoc, hTu]

/-- **The double coset of `π^l` meets `π^l U(K)` only in points `π^l u` with `π^l u π^{-l}`
integral.** Let `O` be a local ring, and `l` a dominant cocharacter. For `u ∈ U(K)`, the point
`π^l u` lies in the double coset of `π^l` for the image of `𝒢(O)` exactly when `π^l u π^{-l}` comes
from a point of `𝒢(O)`, that is, when `π^l u` lies in the coset `𝒢(O) π^l`. -/
theorem torusPoints_zpow_mul_mem_doubleCoset_self_iff [IsLocalRing O] {p : O} {π : Kˣ}
    (hπ : (π : K) = f p) {l : Fin t.rank → ℤ} (hl : l ∈ D.dominantCocharacters) {u : D.points K}
    (hu : u ∈ D.positivePoints K) :
    D.torusPoints K (fun i ↦ π ^ l i) * u ∈
        DoubleCoset.doubleCoset (D.torusPoints K fun i ↦ π ^ l i) (ψ).range (ψ).range ↔
      D.torusPoints K (fun i ↦ π ^ l i) * u * (D.torusPoints K fun i ↦ π ^ l i)⁻¹ ∈ (ψ).range := by
  constructor
  swap
  · exact fun ⟨k, hk⟩ ↦ DoubleCoset.mem_doubleCoset.mpr ⟨_, ⟨k, rfl⟩, 1, one_mem _, by simp [hk]⟩
  intro h
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact ⟨1, Subsingleton.elim _ _⟩
  by_cases hp : IsUnit p
  · -- If `p` is a unit, then `π^l` is integral.
    obtain ⟨q, rfl⟩ := hp
    have hT : D.torusPoints K (fun i ↦ π ^ l i) ∈ (ψ).range := by
      obtain rfl : Units.map f.toMonoidHom q = π := Units.ext (by simp [hπ])
      exact ⟨D.torusPoints O fun i ↦ q ^ l i, by rw [map_torusPoints]; simp only [map_zpow]⟩
    obtain ⟨k, hk, k', hk', h⟩ := DoubleCoset.mem_doubleCoset.mp h
    exact mul_mem (h ▸ mul_mem (mul_mem hk hT) hk') (inv_mem hT)
  obtain ⟨m, hm, y, hy, z, hyz⟩ := D.exists_torusPoints_zpow_mul_map_eq hl h
  obtain rfl : m = l := hm.antisymm (D.dominanceLE_of_torusPoints_zpow_mul_map_eq hπ
    (f.val_inv_notMem_range hp hπ.symm) hu hy hyz)
  refine D.torusPoints_zpow_mul_mul_inv_mem_range hπ hl hu hy
    (D.mem_range_bigCellMul_iff_forall_isUnit_leadingBlockMinor.mpr fun a ↦ ?_) hyz
  -- The leading weight-block minors of `y` and `z` have the same image in `K`.
  have key := congrArg (D.leadingBlockMinor a) hyz
  simp only [← mul_assoc, D.leadingBlockMinor_mul_of_mem_positivePoints a _ hu,
    leadingBlockMinor_torusPoints_mul, leadingBlockMinor_mul_torusPoints] at key
  rw [mul_comm, Units.mul_left_inj, leadingBlockMinor_map, leadingBlockMinor_map] at key
  exact f.isUnit_of_map_eq_map
    (D.mem_range_bigCellMul_iff_forall_isUnit_leadingBlockMinor.mp hy a) key

end TauCeti.DynkinType.ChevalleyDatum
