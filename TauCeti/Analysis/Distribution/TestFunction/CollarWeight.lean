/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.FaceFlat

/-!
# Collar weights of face-flat carriers

Gluing estimates near the true faces of a moduli space with corners come with weights `G ≥ 1`
that are only defined, and only locally bounded, on a collar of the faces: on `0 < x < 2 x₀` for
a collar coordinate `x`, or on a product collar at a corner. To use them as weights of the
face-flat carrier `TauCeti.FaceFlatCarrier`, whose weights are functions on the whole space
bounded on the compact subsets of the free interior `U`, they are extended by a cut-off. For a
cut-off `ϑ` valued in `[0, 1]`, equal to `1` on the closed outer subcollar `0 < x ≤ x₀` and
supported in the larger collar, the **global extension** of `G`
(`TauCeti.collarWeightExtension`) is

`G' = 1 + ϑ (G - 1) = (1 - ϑ) + ϑ G`.

It equals `G` where `ϑ = 1` (`TauCeti.collarWeightExtension_of_eq_one`) and `1` where `ϑ = 0`
(`TauCeti.collarWeightExtension_of_eq_zero`), in particular off the support of `ϑ`. It is at
least `1` wherever `G` is (`TauCeti.one_le_collarWeightExtension`), and at most `max 1 G`
(`TauCeti.collarWeightExtension_le_max`). So it is bounded on every compact subset of the free
interior `U` as soon as `G` is bounded on the compact subsets of an open collar `V` containing the
part of the support of `ϑ` in `U` (`IsCompact.exists_collarWeightExtension_le`); `G` may blow up
at the faces, where `ϑ = 1`. The truncation `ϑ G` would not do: it vanishes off
the support of `ϑ`, where the weighted expression would then control nothing.

The **collar weight** (`TauCeti.collarWeight`) is `G' ρ⁻ᵐ`, for a function `ρ` measuring the
distance to the faces, such as the distance `infEDist x Uᶜ` to the complement of the free
interior or a product of collar coordinates. It is bounded on the compact subsets of `U` where
`ρ⁻¹` is (`IsCompact.exists_collarWeight_le`), so it is an admissible weight of the face-flat
carrier, and it dominates `ρ⁻ᵐ` (`TauCeti.inv_pow_le_collarWeight`), so the elements of the
carrier are `O(ρᵐ)` at the faces (`TauCeti.exists_eNorm_iteratedFDeriv_faceFlatCarrierMap_le`).
On the closed outer subcollar it is `G ρ⁻ᵐ`, and the elements `f` of the carrier satisfy the
collar estimate `G ρ⁻ᵐ |∇ʲ f| ≤ C ‖f‖` there
(`TauCeti.exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le_of_eq_collarWeight`), a case of
the pointwise weighted bound `TauCeti.exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le`. A
function such as `exp (-1 / x)`, flat at the face `x = 0`, has finite collar suprema for every `G`
of polynomial growth at the face (`expNegInvGlue.biSup_mul_inv_pow_mul_eNorm_iteratedDeriv_ne_top`).

## Main definitions

* `TauCeti.collarWeightExtension ϑ G`: the global extension `1 + ϑ (G - 1)` of a collar weight.
* `TauCeti.collarWeight ϑ G ρ m`: the weight `G' ρ⁻ᵐ` in `ℝ≥0∞`.

## Main results

* `IsCompact.exists_collarWeightExtension_le`, `IsCompact.exists_collarWeight_le`: the global
  extension and the collar weight are bounded on compact subsets of the free interior.
* `TauCeti.exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le_of_eq_collarWeight`: the collar
  estimate on the closed outer subcollar for the elements of the face-flat carrier.

## References

* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775–813, Section 5 (the space `C_ε` of smooth perturbations).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.2.
-/

public section

open Set TopologicalSpace
open scoped Distributions NNReal ENNReal

namespace TauCeti

section Extension

variable {X : Type*} {ϑ G : X → ℝ} {x : X}

/-- The **global extension** `G' = 1 + ϑ (G - 1)` of a weight `G` defined on a collar, for a cut-off
`ϑ`: it equals `G` where `ϑ = 1` and `1` where `ϑ = 0`. -/
noncomputable def collarWeightExtension (ϑ G : X → ℝ) (x : X) : ℝ :=
  1 + ϑ x * (G x - 1)

theorem collarWeightExtension_apply (ϑ G : X → ℝ) (x : X) :
    collarWeightExtension ϑ G x = 1 + ϑ x * (G x - 1) := (rfl)

/-- The global extension is the combination `(1 - ϑ) + ϑ G`, a convex combination of `1` and `G`
when `ϑ` is valued in `[0, 1]`. -/
theorem collarWeightExtension_eq_sub_add_mul (ϑ G : X → ℝ) (x : X) :
    collarWeightExtension ϑ G x = 1 - ϑ x + ϑ x * G x := by
  rw [collarWeightExtension_apply]
  ring

/-- Where the cut-off is `1`, the global extension is the collar weight. -/
@[simp]
theorem collarWeightExtension_of_eq_one (h : ϑ x = 1) : collarWeightExtension ϑ G x = G x := by
  simp [collarWeightExtension_apply, h]

/-- Where the cut-off vanishes, in particular off its support, the global extension is `1`. -/
@[simp]
theorem collarWeightExtension_of_eq_zero (h : ϑ x = 0) : collarWeightExtension ϑ G x = 1 := by
  simp [collarWeightExtension_apply, h]

/-- The global extension is at least `1` wherever the cut-off is nonnegative and the collar weight
is at least `1`. -/
theorem one_le_collarWeightExtension (hϑ : 0 ≤ ϑ x) (hG : 1 ≤ G x) :
    1 ≤ collarWeightExtension ϑ G x := by
  rw [collarWeightExtension_apply]
  nlinarith

/-- For a cut-off valued in `[0, 1]`, the global extension is at most `max 1 G`. -/
theorem collarWeightExtension_le_max (hϑ₀ : 0 ≤ ϑ x) (hϑ₁ : ϑ x ≤ 1) :
    collarWeightExtension ϑ G x ≤ max 1 (G x) := by
  rw [collarWeightExtension_eq_sub_add_mul]
  nlinarith [le_max_left 1 (G x), le_max_right 1 (G x)]

end Extension

/-- **The global extension is bounded on compact subsets of the free interior.** Let `ϑ` be a
cut-off valued in `[0, 1]` whose support meets the free interior `U` inside a set `V`, such as an
open collar of the faces, and `G` a weight bounded on the compact subsets of `V`. Then the global
extension `1 + ϑ (G - 1)` is bounded on every compact subset of `U`. The cut-off may equal `1` up
to the faces, outside `U`, where `G` need not be bounded. -/
theorem _root_.IsCompact.exists_collarWeightExtension_le {X : Type*} [TopologicalSpace X]
    {ϑ G : X → ℝ} {L U V : Set X} (hL : IsCompact L) (hLU : L ⊆ U) (hϑ₀ : ∀ x, 0 ≤ ϑ x)
    (hϑ₁ : ∀ x, ϑ x ≤ 1) (hϑV : tsupport ϑ ∩ U ⊆ V)
    (hG : ∀ L', IsCompact L' → L' ⊆ V → ∃ C, ∀ x ∈ L', G x ≤ C) :
    ∃ C, ∀ x ∈ L, TauCeti.collarWeightExtension ϑ G x ≤ C := by
  obtain ⟨C, hC⟩ := hG _ (hL.inter_right (isClosed_tsupport ϑ))
    (fun x hx ↦ hϑV ⟨hx.2, hLU hx.1⟩)
  refine ⟨max 1 C, fun x hx ↦ ?_⟩
  by_cases hxϑ : x ∈ tsupport ϑ
  · exact (TauCeti.collarWeightExtension_le_max (hϑ₀ x) (hϑ₁ x)).trans
      (max_le_max le_rfl (hC x ⟨hx, hxϑ⟩))
  · rw [TauCeti.collarWeightExtension_of_eq_zero (image_eq_zero_of_notMem_tsupport hxϑ)]
    exact le_max_left _ _

section Weight

variable {X : Type*} {ϑ G : X → ℝ} {ρ : X → ℝ≥0∞} {m : ℕ} {x : X}

/-- The **collar weight** `G' ρ⁻ᵐ` in `ℝ≥0∞`, for the global extension `G' = 1 + ϑ (G - 1)` of a
weight `G` defined on a collar (`TauCeti.collarWeightExtension`) and a function `ρ` measuring the
distance to the faces. It is infinite where `ρ` vanishes, `G'` is positive and `m ≥ 1`. -/
noncomputable def collarWeight (ϑ G : X → ℝ) (ρ : X → ℝ≥0∞) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (collarWeightExtension ϑ G x) * (ρ x)⁻¹ ^ m

theorem collarWeight_apply (ϑ G : X → ℝ) (ρ : X → ℝ≥0∞) (m : ℕ) (x : X) :
    collarWeight ϑ G ρ m x = ENNReal.ofReal (collarWeightExtension ϑ G x) * (ρ x)⁻¹ ^ m := (rfl)

/-- Where the cut-off is `1`, on the closed outer subcollar, the collar weight is `G ρ⁻ᵐ`. -/
@[simp]
theorem collarWeight_of_eq_one (h : ϑ x = 1) :
    collarWeight ϑ G ρ m x = ENNReal.ofReal (G x) * (ρ x)⁻¹ ^ m := by
  rw [collarWeight_apply, collarWeightExtension_of_eq_one h]

/-- Where the cut-off vanishes, in particular off its support, the collar weight is `ρ⁻ᵐ`. -/
@[simp]
theorem collarWeight_of_eq_zero (h : ϑ x = 0) : collarWeight ϑ G ρ m x = (ρ x)⁻¹ ^ m := by
  rw [collarWeight_apply, collarWeightExtension_of_eq_zero h, ENNReal.ofReal_one, one_mul]

/-- The collar weight dominates `ρ⁻ᵐ` wherever the cut-off is nonnegative and `G ≥ 1`. -/
theorem inv_pow_le_collarWeight (hϑ : 0 ≤ ϑ x) (hG : 1 ≤ G x) :
    (ρ x)⁻¹ ^ m ≤ collarWeight ϑ G ρ m x := by
  rw [collarWeight_apply]
  exact le_mul_of_one_le_left zero_le
    (ENNReal.one_le_ofReal.2 (one_le_collarWeightExtension hϑ hG))

end Weight

/-- **The collar weight is bounded on compact subsets of the free interior.** Let `ϑ` be a cut-off
valued in `[0, 1]` whose support meets the free interior `U` inside `V`, `G` a weight bounded on
the compact subsets of `V`, and `L ⊆ U` a compact set on which `ρ⁻¹` is bounded, as it is for the
distance `ρ = infEDist · Uᶜ` to the faces (`IsCompact.exists_forall_inv_infEDist_le`). Then the
collar weight `G' ρ⁻ᵐ` is bounded on `L`. -/
theorem _root_.IsCompact.exists_collarWeight_le {X : Type*} [TopologicalSpace X] {ϑ G : X → ℝ}
    {ρ : X → ℝ≥0∞} {L U V : Set X} (hL : IsCompact L) (hLU : L ⊆ U) (hϑ₀ : ∀ x, 0 ≤ ϑ x)
    (hϑ₁ : ∀ x, ϑ x ≤ 1) (hϑV : tsupport ϑ ∩ U ⊆ V)
    (hG : ∀ L', IsCompact L' → L' ⊆ V → ∃ C, ∀ x ∈ L', G x ≤ C)
    (hρ : ∃ C : ℝ≥0, ∀ x ∈ L, (ρ x)⁻¹ ≤ C) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x ∈ L, TauCeti.collarWeight ϑ G ρ m x ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hL.exists_collarWeightExtension_le hLU hϑ₀ hϑ₁ hϑV hG
  obtain ⟨C₂, hC₂⟩ := hρ
  refine ⟨C₁.toNNReal * C₂ ^ m, fun x hx ↦ ?_⟩
  rw [TauCeti.collarWeight_apply, ENNReal.coe_mul, ENNReal.coe_pow]
  gcongr
  · exact ENNReal.ofReal_le_ofReal (hC₁ x hx)
  · exact hC₂ x hx

section Carrier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F] {n : ℕ∞} {K : Compacts E}
  {U V : Set E} {W : ℕ → E → ℝ≥0∞} {ϑ G : E → ℝ} {ρ : E → ℝ≥0∞} {i j m : ℕ}

/-- **The collar estimate on the face-flat carrier.** Suppose that one of the weights of the
face-flat carrier is the collar weight `G' ρ⁻ᵐ` (`TauCeti.collarWeight`) of a cut-off `ϑ` valued in
`[0, 1]` whose support meets the free interior `U` inside `V`, of a weight `G` bounded on the
compact subsets of `V`, and of a function `ρ` whose inverse is bounded on the compact subsets of
`U`. The cut-off may equal `1` up to the faces, where `G` may blow up. Then for
every order `j ≤ n`, on the closed outer subcollar `{ϑ = 1}` the elements `f` of the carrier
satisfy `G ρ⁻ᵐ |∇ʲ f| ≤ C ‖f‖ₑ`, with `C` independent of `f`. -/
theorem exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le_of_eq_collarWeight
    (hWi : W i = collarWeight ϑ G ρ m) (hϑ₀ : ∀ x, 0 ≤ ϑ x) (hϑ₁ : ∀ x, ϑ x ≤ 1)
    (hϑV : tsupport ϑ ∩ U ⊆ V) (hG : ∀ L, IsCompact L → L ⊆ V → ∃ C, ∀ x ∈ L, G x ≤ C)
    (hρ : ∀ L, IsCompact L → L ⊆ U → ∃ C : ℝ≥0, ∀ x ∈ L, (ρ x)⁻¹ ≤ C) (hj : j ≤ n) :
    ∃ C : ℝ≥0, ∀ (f : FaceFlatCarrier E F n K U W) (y : E), ϑ y = 1 →
      ENNReal.ofReal (G y) * (ρ y)⁻¹ ^ m *
        ‖iteratedFDeriv ℝ j (faceFlatCarrierMap E F n K U W f) y‖ₑ ≤ C * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ := exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le (F := F) (K := K)
    (W := W) (i := i) (fun L hL hLU ↦ hWi ▸
      hL.exists_collarWeight_le hLU hϑ₀ hϑ₁ hϑV hG (hρ L hL hLU) m) hj
  refine ⟨C, fun f y hy ↦ ?_⟩
  rw [← collarWeight_of_eq_one hy, ← hWi]
  exact hC f y

end Carrier

end TauCeti
