/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Standard
import TauCeti.Algebra.AlgebraicGroup.Chevalley.HomExt
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.Basic

/-!
# Rigidity and torus conjugacy of standard endomorphisms

Over an infinite field `K` with divisible units (in particular an algebraically closed field),
two standard endomorphisms `F` and `F'` of the points of a Chevalley datum `D` that share the
same character map `φ` agree on `D.rootTorusSubgroup K` up to left-composition with
conjugation by a torus point, i.e., `F = Int(s) ∘ F'` on `D.rootTorusSubgroup K`
(`ChevalleyDatum.IsStandard.exists_torusPoints_eq_conj_comp_on_rootTorusSubgroup`).

The proof combines three ingredients:
* the root permutation and field endomorphisms on root subgroups extracted from `hF` in
  `TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Standard`, together with linear
  independence of the simple coordinate roots
  (`ChevalleyDatum.linearIndependent_coordinateRoot_simpleIndex`), which provides a torus point `s`
  matching the scalar ratios on the positive simple roots;
* the rank-one normalizer lemma over any infinite field
  (`ChevalleyDatum.mul_eq_one_of_rootSubgroupPoints_mul_opposite_mul_mem_normalizer`), forcing the
  product of opposite simple root scalars to be `1`;
* determination of homomorphisms on `D.rootTorusSubgroup K` by the positive and negative simple
  root subgroups (`ChevalleyDatum.rootTorusSubgroup_hom_ext_of_rootable`).

When in addition `1 - φ` is injective, Lang's equation on the torus
(`TauCeti.IsCharacterMap.exists_eq_mul_inv`) promotes left-composition by `Int(s)` to actual
conjugacy `F = Int(u) ∘ F' ∘ Int(u)⁻¹` on `D.rootTorusSubgroup K`
(`ChevalleyDatum.IsStandard.exists_torusPoints_conjugate_on_rootTorusSubgroup`), specializing to
endomorphisms with `φ ^ n = m • 1` (`m ≠ 0, 1`), and in particular to `φ ^ n = (p ^ r) • 1`
(`r > 0`) in positive characteristic `p`.

## Main results

* `IsStandard.exists_torusPoints_eq_conj_comp_on_rootTorusSubgroup`:
  rigidity up to left-composition with conjugation by a torus point (`F = Int(s) ∘ F'` on
  `D.rootTorusSubgroup K`) for standard endomorphisms with equal character maps.
* `TauCeti.DynkinType.ChevalleyDatum.IsStandard.exists_torusPoints_conjugate_on_rootTorusSubgroup`:
  conjugacy `F = Int(u) ∘ F' ∘ Int(u)⁻¹` on `D.rootTorusSubgroup K` by a torus point when
  `1 - hF.characterMap` is injective.
* `IsStandard.exists_torusPoints_conjugate_on_rootTorusSubgroup_of_pow_eq_smul_one` and
  `IsStandard.exists_torusPoints_conjugate_on_rootTorusSubgroup_of_charP`:
  torus conjugacy when a power of `φ` is a nonzero scalar other than `1`, in particular a positive
  power of a prime characteristic.

## References

* R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. **80** (1968),
  Theorem 10.1 and §11.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 3 and 10.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

open Multiplicative

universe v

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht}

/-! ## Rigidity up to the torus and torus conjugacy -/

private theorem opposite_simple_rootUnit_mul_eq_one {K : Type v} [Field K] [Infinite K]
    [RootableBy Kˣ ℕ] {G : D.points K →* D.points K} (hG : D.IsStandard G) (i : Fin t.rank) :
    hG.rootUnit (t.simpleIndex ht i) *
      hG.rootUnit ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
        (t.simpleIndex ht i)) = 1 := by
  let α := t.simpleIndex ht i
  let α' := (t.simplyConnectedRootDatum ht).reflectionPerm α α
  let w := D.weylElement α K 1
  have hGw_norm : G w ∈ Subgroup.normalizer (D.torusPoints K).range := by
    rw [← hG.map_range_torusPoints_eq]
    exact Subgroup.le_normalizer_map G
      ⟨w, D.weylElement_mem_normalizer_range_torusPoints i K, rfl⟩
  have hGw_eq : G w =
      D.rootSubgroupPoints (hG.rootPerm α) K (ofAdd (hG.rootUnit α : K)) *
        D.rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).reflectionPerm (hG.rootPerm α) (hG.rootPerm α)) K
          (ofAdd (-(hG.rootUnit α' : K))) *
        D.rootSubgroupPoints (hG.rootPerm α) K (ofAdd (hG.rootUnit α : K)) := by
    simp only [w, weylElement_def, inv_one, Units.val_one, map_mul, hG.map_rootSubgroupPoints,
      hG.rootPerm_reflectionPerm_self, map_one, map_neg, mul_one, mul_neg, α']
  exact Units.ext <| by
    simpa only [Units.val_mul, Units.val_one] using
      D.mul_eq_one_of_rootSubgroupPoints_mul_opposite_mul_mem_normalizer (hG.rootPerm α)
        (hG.rootUnit α : K) (hG.rootUnit α') (hGw_eq ▸ hGw_norm)

/-- **Rigidity of standard endomorphisms up to the torus.** Over an infinite field with divisible
units (in particular an algebraically closed field), two standard endomorphisms `F` and `F'`
with equal character maps satisfy `F = Int(s) ∘ F'` on `D.rootTorusSubgroup K` for some torus
point `D.torusPoints K s`. -/
theorem IsStandard.exists_torusPoints_eq_conj_comp_on_rootTorusSubgroup {K : Type v} [Field K]
    [Infinite K] [RootableBy Kˣ ℕ] {F F' : D.points K →* D.points K}
    (hF : D.IsStandard F) (hF' : D.IsStandard F') (hφ : hF.characterMap = hF'.characterMap) :
    ∃ s : Fin t.rank → Kˣ, ∀ x ∈ D.rootTorusSubgroup K,
      F x = D.torusPoints K s * F' x * (D.torusPoints K s)⁻¹ := by
  -- Step 1: match the root permutation and field endomorphisms of `F` and `F'`.
  have hπ : hF.rootPerm = hF'.rootPerm := hF.rootPerm_eq_of_characterMap_eq hF' hφ
  have hg : ∀ α, hF.fieldEnd α = hF'.fieldEnd α := hF.fieldEnd_eq_of_characterMap_eq hF' hφ
  -- Step 2: match scalar ratios `rootUnit / rootUnit'` on positive simple roots via a torus `s`.
  have hlin_π : LinearIndependent ℤ
      (fun i : Fin t.rank => D.coordinateRoot (hF.rootPerm (t.simpleIndex ht i))) := by
    have hprop (i : Fin t.rank) :=
      hF.exists_pos_nsmul_characterMap_coordinateRoot (t.simpleIndex ht i)
    choose d m _ hm hrel using hprop
    refine (D.linearIndependent_coordinateRoot_simpleIndex.of_smul_eq_smul
      (n := fun i => (d i : ℤ))
      (fun i => Int.natCast_ne_zero.mpr (hm i).ne') fun i => ?_).of_comp hF.characterMap
    simpa only [Function.comp_def, map_zsmul, natCast_zsmul] using hrel i
  let ψ := Fintype.linearCombination ℤ
    (fun i : Fin t.rank => D.coordinateRoot (hF.rootPerm (t.simpleIndex ht i)))
  have hψ_single (i : Fin t.rank) :
      ψ (Pi.single i 1) = D.coordinateRoot (hF.rootPerm (t.simpleIndex ht i)) := by
    simp [ψ, Fintype.linearCombination_apply_single]
  obtain ⟨s, hs⟩ := torusPointMap_surjective_of_injective (R := K)
    hlin_π.fintypeLinearCombination_injective
    (fun i => hF.rootUnit (t.simpleIndex ht i) / hF'.rootUnit (t.simpleIndex ht i))
  have hs_pos (i : Fin t.rank) :
      torusCharacter s (D.coordinateRoot (hF.rootPerm (t.simpleIndex ht i))) =
        hF.rootUnit (t.simpleIndex ht i) / hF'.rootUnit (t.simpleIndex ht i) := by
    have hsi := congrFun hs i
    rw [torusPointMap_apply, hψ_single] at hsi
    exact hsi
  -- Step 3: infer agreement on opposite simple roots via rank-1 normalizers, then extend.
  have hroot (α : Fin t.numRoots)
      (hs_α : torusCharacter s (D.coordinateRoot (hF.rootPerm α)) =
        hF.rootUnit α / hF'.rootUnit α)
      (u : Multiplicative K) :
      F (D.rootSubgroupPoints α K u) =
        D.torusPoints K s * F' (D.rootSubgroupPoints α K u) * (D.torusPoints K s)⁻¹ := by
    rw [← ofAdd_toAdd u, hF.map_rootSubgroupPoints, hF'.map_rootSubgroupPoints, ← hπ, ← hg,
      D.torusPoints_conj_rootSubgroupPoints, hs_α]
    congr 2
    simp only [Units.val_div_eq_div_val, ← mul_assoc, div_mul_cancel₀ _ (Units.ne_zero _)]
  refine ⟨s, fun x hx => ?_⟩
  let f₁ : D.rootTorusSubgroup K →* D.points K := F.comp (D.rootTorusSubgroup K).subtype
  let f₂ : D.rootTorusSubgroup K →* D.points K :=
    ((MulAut.conj (D.torusPoints K s)).toMonoidHom.comp F').comp (D.rootTorusSubgroup K).subtype
  have hhom : f₁ = f₂ := D.rootTorusSubgroup_hom_ext_of_rootable f₁ f₂
    (fun i u => by
      simp only [f₁, f₂, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      exact hroot (t.simpleIndex ht i) (hs_pos i) u)
    (fun i u => by
      let α := t.simpleIndex ht i
      let α' := (t.simplyConnectedRootDatum ht).reflectionPerm α α
      simp only [f₁, f₂, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      refine hroot α' ?_ u
      have h1 : hF.rootUnit α' = (hF.rootUnit α)⁻¹ :=
        eq_inv_of_mul_eq_one_right (opposite_simple_rootUnit_mul_eq_one hF i)
      have h2 : hF'.rootUnit α' = (hF'.rootUnit α)⁻¹ :=
        eq_inv_of_mul_eq_one_right (opposite_simple_rootUnit_mul_eq_one hF' i)
      rw [hF.rootPerm_reflectionPerm_self α, D.coordinateRoot_reflectionPerm_self,
        torusCharacter_neg, hs_pos i, inv_div, h1, h2, div_inv_eq_mul, div_eq_mul_inv, mul_comm])
  simpa only [f₁, f₂, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply] using DFunLike.congr_fun hhom ⟨x, hx⟩

/-- **Rigidity of standard endomorphisms up to the torus** (character-map form). -/
theorem exists_torusPoints_eq_conj_comp_on_rootTorusSubgroup (D : ChevalleyDatum t ht)
    {K : Type v} [Field K] [Infinite K] [RootableBy Kˣ ℕ]
    {F F' : D.points K →* D.points K} {φ : Module.End ℤ (Fin t.rank → ℤ)}
    (hF : D.IsStandard F) (hF' : D.IsStandard F')
    (hFφ : IsCharacterMap (D.torusPoints K) F φ) (hF'φ : IsCharacterMap (D.torusPoints K) F' φ) :
    ∃ s : Fin t.rank → Kˣ, ∀ x ∈ D.rootTorusSubgroup K,
      F x = D.torusPoints K s * F' x * (D.torusPoints K s)⁻¹ :=
  hF.exists_torusPoints_eq_conj_comp_on_rootTorusSubgroup hF'
    ((hF.characterMap_eq_of_isCharacterMap hFφ).trans
      (hF'.characterMap_eq_of_isCharacterMap hF'φ).symm)

/-- **Torus conjugacy of standard endomorphisms with the same character map.** If `F` and `F'` are
standard endomorphisms with equal character map `φ` over an infinite field with divisible units,
and `1 - φ` is injective, then `F` and `F'` are conjugate on `D.rootTorusSubgroup K` by a torus
point `D.torusPoints K u`. -/
theorem IsStandard.exists_torusPoints_conjugate_on_rootTorusSubgroup {K : Type v} [Field K]
    [Infinite K] [RootableBy Kˣ ℕ] {F F' : D.points K →* D.points K}
    (hF : D.IsStandard F) (hF' : D.IsStandard F') (hφ : hF.characterMap = hF'.characterMap)
    (h1φ : Function.Injective ⇑(1 - hF.characterMap)) :
    ∃ u : Fin t.rank → Kˣ, ∀ x ∈ D.rootTorusSubgroup K,
      F x = D.torusPoints K u * F' ((D.torusPoints K u)⁻¹ * x * D.torusPoints K u) *
        (D.torusPoints K u)⁻¹ := by
  obtain ⟨s, hs⟩ := hF.exists_torusPoints_eq_conj_comp_on_rootTorusSubgroup hF' hφ
  obtain ⟨u, hu⟩ := hF'.isCharacterMap.exists_eq_mul_inv (hφ ▸ h1φ) s
  exact ⟨u, fun x hx => by rw [hs x hx, hu, map_mul, map_mul, map_inv]; group⟩

/-- **Torus conjugacy of standard endomorphisms with a common character map.** -/
theorem exists_torusPoints_conjugate_on_rootTorusSubgroup (D : ChevalleyDatum t ht)
    {K : Type v} [Field K] [Infinite K] [RootableBy Kˣ ℕ]
    {F F' : D.points K →* D.points K} {φ : Module.End ℤ (Fin t.rank → ℤ)}
    (hF : D.IsStandard F) (hF' : D.IsStandard F')
    (hFφ : IsCharacterMap (D.torusPoints K) F φ) (hF'φ : IsCharacterMap (D.torusPoints K) F' φ)
    (h1φ : Function.Injective ⇑(1 - φ)) :
    ∃ u : Fin t.rank → Kˣ, ∀ x ∈ D.rootTorusSubgroup K,
      F x = D.torusPoints K u * F' ((D.torusPoints K u)⁻¹ * x * D.torusPoints K u) *
        (D.torusPoints K u)⁻¹ := by
  have heq : hF.characterMap = hF'.characterMap :=
    (hF.characterMap_eq_of_isCharacterMap hFφ).trans
      (hF'.characterMap_eq_of_isCharacterMap hF'φ).symm
  exact hF.exists_torusPoints_conjugate_on_rootTorusSubgroup hF' heq
    (by rwa [hF.characterMap_eq_of_isCharacterMap hFφ])

/-- **Torus conjugacy when a power of the character map is a scalar other than `1`.**
Covers both Frobenius-type Steinberg character maps (`m = q > 1`) and negative scalings
(`m = -q`). Injectivity of `1 - φ` follows from `φ ^ n = m • 1` with `m ≠ 1`. -/
theorem IsStandard.exists_torusPoints_conjugate_on_rootTorusSubgroup_of_pow_eq_smul_one
    {K : Type v} [Field K] [Infinite K] [RootableBy Kˣ ℕ] {F F' : D.points K →* D.points K}
    (hF : D.IsStandard F) (hF' : D.IsStandard F') (hφ : hF.characterMap = hF'.characterMap)
    {n : ℕ} {m : ℤ} (hm1 : m ≠ 1) (hpow : hF.characterMap ^ n = m • 1) :
    ∃ u : Fin t.rank → Kˣ, ∀ x ∈ D.rootTorusSubgroup K,
      F x = D.torusPoints K u * F' ((D.torusPoints K u)⁻¹ * x * D.torusPoints K u) *
        (D.torusPoints K u)⁻¹ :=
  hF.exists_torusPoints_conjugate_on_rootTorusSubgroup hF' hφ
    (injective_one_sub_of_pow_eq_smul_one hpow hm1)

/-- **Torus conjugacy when a power of a common character map is a scalar other than `1`.** -/
theorem exists_torusPoints_conjugate_on_rootTorusSubgroup_of_pow_eq_smul_one
    (D : ChevalleyDatum t ht) {K : Type v} [Field K] [Infinite K] [RootableBy Kˣ ℕ]
    {F F' : D.points K →* D.points K} {φ : Module.End ℤ (Fin t.rank → ℤ)}
    (hF : D.IsStandard F) (hF' : D.IsStandard F')
    (hFφ : IsCharacterMap (D.torusPoints K) F φ) (hF'φ : IsCharacterMap (D.torusPoints K) F' φ)
    {n : ℕ} {m : ℤ} (hm1 : m ≠ 1) (hpow : φ ^ n = m • 1) :
    ∃ u : Fin t.rank → Kˣ, ∀ x ∈ D.rootTorusSubgroup K,
      F x = D.torusPoints K u * F' ((D.torusPoints K u)⁻¹ * x * D.torusPoints K u) *
        (D.torusPoints K u)⁻¹ :=
  D.exists_torusPoints_conjugate_on_rootTorusSubgroup hF hF' hFφ hF'φ
    (injective_one_sub_of_pow_eq_smul_one hpow hm1)

/-- **Torus conjugacy in positive characteristic `p` when `φ ^ n = (p ^ r) • 1` with `r > 0`.**
Applies to Frobenius-type and twisted Steinberg endomorphisms over algebraically closed fields of
prime characteristic once shown to be standard with `φ ^ n = (p ^ r) • 1`. -/
theorem IsStandard.exists_torusPoints_conjugate_on_rootTorusSubgroup_of_charP {K : Type v}
    [Field K] [Infinite K] [RootableBy Kˣ ℕ] (p : ℕ) [CharP K p]
    {F F' : D.points K →* D.points K}
    (hF : D.IsStandard F) (hF' : D.IsStandard F') (hφ : hF.characterMap = hF'.characterMap)
    {n r : ℕ} (hr : 0 < r) (hpow : hF.characterMap ^ n = (p ^ r : ℕ) • 1) :
    ∃ u : Fin t.rank → Kˣ, ∀ x ∈ D.rootTorusSubgroup K,
      F x = D.torusPoints K u * F' ((D.torusPoints K u)⁻¹ * x * D.torusPoints K u) *
        (D.torusPoints K u)⁻¹ :=
  hF.exists_torusPoints_conjugate_on_rootTorusSubgroup_of_pow_eq_smul_one hF' hφ
    (Nat.cast_ne_one.mpr (pow_ne_one_of_charP K p hr)) (by rwa [Nat.cast_smul_eq_nsmul])

/-- **Torus conjugacy in positive characteristic `p` (common character map form).** -/
theorem exists_torusPoints_conjugate_on_rootTorusSubgroup_of_charP (D : ChevalleyDatum t ht)
    {K : Type v} [Field K] [Infinite K] [RootableBy Kˣ ℕ] (p : ℕ) [CharP K p]
    {F F' : D.points K →* D.points K} {φ : Module.End ℤ (Fin t.rank → ℤ)}
    (hF : D.IsStandard F) (hF' : D.IsStandard F')
    (hFφ : IsCharacterMap (D.torusPoints K) F φ) (hF'φ : IsCharacterMap (D.torusPoints K) F' φ)
    {n r : ℕ} (hr : 0 < r) (hpow : φ ^ n = (p ^ r : ℕ) • 1) :
    ∃ u : Fin t.rank → Kˣ, ∀ x ∈ D.rootTorusSubgroup K,
      F x = D.torusPoints K u * F' ((D.torusPoints K u)⁻¹ * x * D.torusPoints K u) *
        (D.torusPoints K u)⁻¹ :=
  D.exists_torusPoints_conjugate_on_rootTorusSubgroup_of_pow_eq_smul_one hF hF' hFφ hF'φ
    (Nat.cast_ne_one.mpr (pow_ne_one_of_charP K p hr)) (by rwa [Nat.cast_smul_eq_nsmul])

end TauCeti.DynkinType.ChevalleyDatum
