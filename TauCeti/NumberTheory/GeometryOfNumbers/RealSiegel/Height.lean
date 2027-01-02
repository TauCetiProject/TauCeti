/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Domain
public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Height
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Compact.Powers

/-!
# Points of a Siegel domain have least height in their rational orbits

Let `𝔸` be the ring of adeles of `ℚ` and `‖·‖` the dual-augmented height on `GLₙ(𝔸)`. Let `Ω` be a
set in `GLₙ(𝔸)` such that the real components of its elements lie in finitely many translates
`c Σₙ(u, t) a` of a standard Siegel domain with `t > 0`, for `c ∈ GLₙ(ℚ)` and a fixed
`a ∈ GLₙ(ℝ)`, and such that their finite components lie in a compact set. This file proves that
`‖x‖ ≤ C ‖γ x‖` for all `x ∈ Ω` and all `γ ∈ GLₙ(ℚ)`, with a constant `C` that depends only on `Ω`.

So reduction to a Siegel domain does not increase the height by more than a bounded factor. This is
what is needed to compare the growth of a function on `G(ℚ)\G(𝔸)` with its growth on a fundamental
set, for a subgroup `G` of `GLₙ`: a rational matrix that moves a point of `G(𝔸)` into `Ω` need not
be found by minimizing the height.

## Main results

* `TauCeti.RealSiegel.exists_forall_dualAugmentedHeight_le_map_mul`: the bound `‖x‖ ≤ C ‖γ x‖`.

## References

* A. Borel, *Introduction aux groupes arithmétiques*, Hermann, 1969, Section 1, for
  Siegel domains of `GLₙ`.
-/

public section

open IsDedekindDomain Matrix Matrix.GeneralLinearGroup NumberField Set
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.RealSiegel

variable {n : ℕ} {t : ℝ}

/-- The real component of the adelic matrix `diag(2_∞ ^ k i)` is `diag(2 ^ k i)`. -/
private theorem map_ratRealComponent_diagonal_twoInf_zpow (k : Fin n → ℤ) :
    GeneralLinearGroup.map AdeleRing.ratRealComponent
        (GeneralLinearGroup.diagonal fun i ↦ twoInf ℚ ^ k i) =
      GeneralLinearGroup.diagonal fun i ↦ Units.mk0 (2 : ℝ) two_ne_zero ^ k i := by
  ext i j
  obtain rfl | h := eq_or_ne i j
  · have h2 : AdeleRing.ratRealComponent (twoInf ℚ : 𝔸[ℚ]) = 2 := by
      rw [coe_twoInf, ← AdeleRing.ratEquiv_fst, AdeleRing.coe_ratEquiv, Prod.map_fst, map_ofNat]
    simp [-coe_twoInf, h2]
  · simp [h]

/-- On a Siegel domain every matrix is a diagonal matrix with entries powers of `2` times an element
of a fixed compact set. -/
private theorem exists_isCompact_map_diagonal_two_zpow_mul (n : ℕ) (u : ℝ) (ht : 0 < t) :
    ∃ W : Set (GL (Fin n) ℝ), IsCompact W ∧ ∀ x ∈ standardDomain n u t, ∃ k : Fin n → ℤ, ∃ w ∈ W,
      x = GeneralLinearGroup.diagonal (fun i ↦ Units.mk0 (2 : ℝ) two_ne_zero ^ k i) * w := by
  obtain ⟨W, M, hW, h⟩ := exists_isCompact_diagonal_mul n u ht
  refine ⟨_, (isCompact_setOf_abs_apply_le_and_le_abs_det (ι := Fin n) 2 one_pos).mul hW,
    fun x hx ↦ ?_⟩
  obtain ⟨a, w, hw, rfl, -, ha, -⟩ := h x hx
  choose k hk using fun i ↦ exists_mem_Ico_zpow (ha i) one_lt_two
  have h2 (i) : (0 : ℝ) < 2 ^ k i := by positivity
  let r : Fin n → ℝˣ := fun i ↦ (Units.mk0 (2 : ℝ) two_ne_zero ^ k i)⁻¹ * a i
  have hr (i) : (r i : ℝ) = a i / 2 ^ k i := by simp [r, div_eq_inv_mul]
  have hr₁ (i) : 1 ≤ (r i : ℝ) := by rw [hr, one_le_div (h2 i)]; exact (hk i).1
  have hr₂ (i) : (r i : ℝ) ≤ 2 := by
    rw [hr, div_le_iff₀ (h2 i), ← zpow_one_add₀ two_ne_zero, add_comm]; exact (hk i).2.le
  refine ⟨k, _, mul_mem_mul (a := GeneralLinearGroup.diagonal r) ⟨fun i j ↦ ?_, ?_⟩ hw, ?_⟩
  · rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_apply]
    split_ifs
    · rw [abs_of_pos (one_pos.trans_le (hr₁ i))]; exact hr₂ i
    · simp
  · rw [GeneralLinearGroup.coe_diagonal_apply, det_diagonal]
    exact (Finset.one_le_prod₀ fun i _ ↦ hr₁ i).trans (le_abs_self _)
  · rw [← mul_assoc, ← map_mul]
    congr 2
    ext i
    simp [r]

/-- A matrix over `𝔸` with real component in `c Σₙ(u, t) a`, for some `c` in a finite set `F`, and
with finite component in a compact set `T` is a product `c D m`, where `D` is a dyadic diagonal
matrix and the height of `m` is bounded. -/
private theorem exists_forall_eq_map_mul_diagonal_twoInf_zpow_mul (u : ℝ) (ht : 0 < t)
    (a : GL (Fin n) ℝ) {F : Set (GL (Fin n) ℚ)} (hF : F.Finite) {T : Set (GL (Fin n) 𝔸ᶠ[ℚ])}
    (hT : IsCompact T) :
    ∃ B : ℝ, ∀ x : GL (Fin n) 𝔸[ℚ], ∀ c ∈ F, GeneralLinearGroup.map AdeleRing.ratRealComponent x ∈
        GeneralLinearGroup.map (Rat.castHom ℝ) c • MulOpposite.op a • standardDomain n u t →
      GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]) x ∈ T →
        ∃ (k : Fin n → ℤ) (m : GL (Fin n) 𝔸[ℚ]), dualAugmentedHeight m ≤ B ∧
          x = GeneralLinearGroup.map (algebraMap ℚ 𝔸[ℚ]) c *
            ((GeneralLinearGroup.diagonal fun i ↦ twoInf ℚ ^ k i) * m) := by
  obtain ⟨W, hW, hWD⟩ := exists_isCompact_map_diagonal_two_zpow_mul n u ht
  let q : GL (Fin n) ℚ →* GL (Fin n) 𝔸[ℚ] := GeneralLinearGroup.map (algebraMap ℚ 𝔸[ℚ])
  let D (k : Fin n → ℤ) : GL (Fin n) 𝔸[ℚ] := GeneralLinearGroup.diagonal fun i ↦ twoInf ℚ ^ k i
  -- The matrices with components in `W a` and in the union of the sets `c⁻¹ T` have bounded height.
  let f (p : GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℚ]) : GL (Fin n) 𝔸[ℚ] :=
    GeneralLinearGroup.map (AdeleRing.ratEquiv (R := 𝓞 ℚ)).symm.toRingHom
      ((GeneralLinearGroup.prodEquiv (Fin n) ℝ 𝔸ᶠ[ℚ]).symm p)
  have hf : Continuous f :=
    (Continuous.generalLinearGroup_map AdeleRing.continuous_ratEquiv_symm).comp
      GeneralLinearGroup.continuous_prodEquiv_symm
  have hM := (hW.smul (MulOpposite.op a)).prod (hF.isCompact_biUnion fun c _ ↦
    hT.smul (GeneralLinearGroup.map (algebraMap ℚ 𝔸ᶠ[ℚ]) c⁻¹))
  obtain ⟨B, hB⟩ := hM.bddAbove_image (continuous_dualAugmentedHeight.comp hf).continuousOn
  refine ⟨B, fun x c hc hxc hxT ↦ ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := hxc
  obtain ⟨k, w, hw, rfl⟩ := hWD y hy
  set m : GL (Fin n) 𝔸[ℚ] := (D k)⁻¹ * (q c⁻¹ * x) with hm
  have hx : x = q c * (D k * m) := by rw [hm, map_inv]; group
  refine ⟨k, m, ?_, hx⟩
  have hfm : f (GeneralLinearGroup.map AdeleRing.ratRealComponent m,
      GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]) m) = m := by
    ext i j
    simp [f, ← AdeleRing.ratEquiv_fst, ← AdeleRing.ratEquiv_snd]
  rw [← hfm]
  refine hB (mem_image_of_mem _ (mk_mem_prod ?_ ?_))
  · refine ⟨w, hw, ?_⟩
    have hy : GeneralLinearGroup.map AdeleRing.ratRealComponent x =
        GeneralLinearGroup.map (Rat.castHom ℝ) c *
          (GeneralLinearGroup.diagonal (fun i ↦ Units.mk0 (2 : ℝ) two_ne_zero ^ k i) * w * a) :=
      hyx.symm
    rw [hm, map_mul, map_mul, map_inv, map_ratRealComponent_diagonal_twoInf_zpow, hy, map_inv,
      map_inv, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
      Subsingleton.elim (RingHom.comp _ _) (Rat.castHom ℝ)]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    group
  · refine mem_iUnion₂.2 ⟨c, hc, _, hxT, ?_⟩
    rw [hm, map_mul, map_mul, map_inv _ (D k), map_snd_diagonal_twoInf_zpow, inv_one, one_mul,
      ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
      Subsingleton.elim (RingHom.comp _ _) (algebraMap ℚ 𝔸ᶠ[ℚ])]
    exact smul_eq_mul _ _

/-- **Points of a Siegel domain have least height in their rational orbits, up to a factor.** Let
`F` be a finite subset of `GLₙ(ℚ)`, let `a ∈ GLₙ(ℝ)` and `t > 0`, and let `T` be a compact set of
finite adelic matrices. There is a constant `C` such that `‖x‖ ≤ C ‖γ x‖` for every `γ` in `GLₙ(ℚ)`
and every `x` in `GLₙ(𝔸)` whose real component lies in `c Σₙ(u, t) a` for some `c` in `F` and whose
finite component lies in `T`. -/
theorem exists_forall_dualAugmentedHeight_le_map_mul (u : ℝ) (ht : 0 < t) (a : GL (Fin n) ℝ)
    {F : Set (GL (Fin n) ℚ)} (hF : F.Finite) {T : Set (GL (Fin n) 𝔸ᶠ[ℚ])} (hT : IsCompact T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : GL (Fin n) 𝔸[ℚ],
      (∃ c ∈ F, map AdeleRing.ratRealComponent x ∈
        map (Rat.castHom ℝ) c • MulOpposite.op a • standardDomain n u t) →
      map (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]) x ∈ T → ∀ γ : GL (Fin n) ℚ,
        dualAugmentedHeight x ≤ C * dualAugmentedHeight (map (algebraMap ℚ 𝔸[ℚ]) γ * x) := by
  obtain ⟨B, hB⟩ := exists_forall_eq_map_mul_diagonal_twoInf_zpow_mul u ht a hF hT
  let q : GL (Fin n) ℚ →* GL (Fin n) 𝔸[ℚ] := GeneralLinearGroup.map (algebraMap ℚ 𝔸[ℚ])
  obtain ⟨A, hA⟩ := (hF.image fun c ↦ dualAugmentedHeight (q c)).bddAbove
  obtain ⟨C, hC, h⟩ := exists_forall_dualAugmentedHeight_diagonal_twoInf_zpow_mul_le
    (K := ℚ) (ι := Fin n)
  refine ⟨|A| * (C * |B| ^ 2), by positivity, fun x ⟨c, hc, hxc⟩ hxT γ ↦ ?_⟩
  obtain ⟨k, m, hm, hx⟩ := hB x c hc hxc hxT
  set D : GL (Fin n) 𝔸[ℚ] := GeneralLinearGroup.diagonal fun i ↦ twoInf ℚ ^ k i
  have hcA : dualAugmentedHeight (q c) ≤ |A| :=
    (hA (mem_image_of_mem _ hc)).trans (le_abs_self A)
  have hγ : q (γ * c) * (D * m) = q γ * x := by rw [hx, map_mul, mul_assoc]
  have h₀ (g : GL (Fin n) 𝔸[ℚ]) := (dualAugmentedHeight_pos g).le
  calc dualAugmentedHeight x ≤ dualAugmentedHeight (q c) * dualAugmentedHeight (D * m) := by
        rw [hx]; exact dualAugmentedHeight_mul_le _ _
    _ ≤ |A| * (C * |B| ^ 2 * dualAugmentedHeight (q (γ * c) * (D * m))) := by
        refine mul_le_mul hcA ((h k m (γ * c)).trans ?_) (h₀ _) (abs_nonneg A)
        have := h₀ m
        gcongr
        · exact h₀ _
        · exact hm.trans (le_abs_self B)
    _ = _ := by rw [hγ, ← mul_assoc]

end TauCeti.RealSiegel
