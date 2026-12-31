/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice.HermitianForm
public import TauCeti.NumberTheory.NumberField.CMType.Basic

/-!
# The symmetric space of the quasi-split unitary similitude group

Let `F` be a CM field with maximal totally real subfield `F⁺`, let `n` be a natural number, and let
`G` be the quasi-split unitary similitude group of the skew-hermitian form
`⟨x, y⟩ = ∑ᵢ (x_i star y_(2n-1-i) - x_(2n-1-i) star y_i)` on `V = F^(2n)`, for the complex
conjugation `x ↦ star x` of `F`. This file defines its symmetric space

`X = ∏_τ X_(τ,+) ⊔ ∏_τ X_(τ,-)`,

where `τ` runs over the embeddings of `F⁺` in `ℝ` and `X_(τ,±)` is the set of positive, respectively
negative, definite complex subspaces of dimension `n` of `V ⊗_(F⁺,τ) ℝ ≅ ℂ^(2n)`, and the action
of `G(ℝ)` on it.

The identification of `V ⊗_(F⁺,τ) ℝ` with `ℂ^(2n)` depends on the choice of one of the two
embeddings of `F` in `ℂ` over `τ`. These choices form a CM type `Φ` of `F`, and the factors of `X`
are indexed by the elements of `Φ`. Positivity refers to the hermitian form `-i ⟨x, y⟩`, whose
quadratic form is `TauCeti.quasiSplitHermitianForm n`. For `n = 1`, the positive line at each
element of `Φ` is spanned by `(z, 1)` for a point `z` of the upper half plane, so that `X` is the
union of a product of upper half planes and a product of lower half planes.

A real similitude with multiplier `c` scales the hermitian form by `c`. It therefore permutes the
definite subspaces, preserving the two halves of `X` if `c > 0` and exchanging them if `c < 0`.

## Main definitions

* `TauCeti.QuasiSplitSymmetricSpace Φ n`: the space `X`.
* `TauCeti.QuasiSplitSymmetricSpace.positive`, `TauCeti.QuasiSplitSymmetricSpace.negative`: the
  halves `X⁰ = ∏_τ X_(τ,+)` and `∏_τ X_(τ,-)`.
* `TauCeti.QuasiSplitSymmetricSpace.instMulActionMatrices`: the action on `X` of `G(ℝ)`, as the
  matrix group `TauCeti.quasiSplitUnitarySimilitudeMatrices F n ℝ`.
* `TauCeti.QuasiSplitSymmetricSpace.instMulActionSimilitudePoints`: the same action, for the group
  of similitudes of `ℝ ⊗ L`, for the lattice `L` of a unitary similitude datum.
* `TauCeti.QuasiSplitSymmetricSpace.base`: a base point of `X⁰`.

## Main results

* `TauCeti.QuasiSplitSymmetricSpace.isCompl_positive_negative`: `X` is the disjoint union of its
  two halves, for `n ≥ 1`.
* `TauCeti.QuasiSplitSymmetricSpace.smul_mem_positive_iff_of_pos`,
  `TauCeti.QuasiSplitSymmetricSpace.smul_mem_positive_iff_of_neg`: a real similitude preserves the
  two halves when its multiplier is positive, and exchanges them when it is negative.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
-/

public section

noncomputable section

open Matrix NumberField Module
open scoped TensorProduct ComplexConjugate

namespace TauCeti

variable {F : Type*} [Field F]

/-- **The symmetric space `X = ∏_τ X_(τ,+) ⊔ ∏_τ X_(τ,-)`** of the quasi-split unitary similitude
group of size `2n` over a CM field `F`. The CM type `Φ` chooses an embedding of `F` in `ℂ` over
every real embedding `τ` of the maximal totally real subfield. A point is a family of
`n`-dimensional subspaces of `ℂ^(2n)`, indexed by `Φ`, which are either all positive definite or
all negative definite for the hermitian form `-i xᵀ J (star y)`. -/
@[ext]
structure QuasiSplitSymmetricSpace (Φ : CMType F) (n : ℕ) where
  /-- The subspace of `ℂ^(2n)` at an element of the CM type. -/
  subspace : Φ → Submodule ℂ (Fin (n + n) → ℂ)
  /-- The subspaces have dimension `n`. -/
  finrank_subspace : ∀ φ, finrank ℂ (subspace φ) = n
  /-- The subspaces are all positive definite or all negative definite. -/
  definite : (∀ φ, ∀ x ∈ subspace φ, x ≠ 0 → 0 < quasiSplitHermitianForm n x) ∨
    ∀ φ, ∀ x ∈ subspace φ, x ≠ 0 → quasiSplitHermitianForm n x < 0

namespace QuasiSplitSymmetricSpace

variable {Φ : CMType F} {n : ℕ}

attribute [simp] finrank_subspace

/-! ### The two halves -/

variable (Φ n) in
/-- **The half `X⁰ = ∏_τ X_(τ,+)`** of the symmetric space: the families of positive definite
subspaces. -/
def positive : Set (QuasiSplitSymmetricSpace Φ n) :=
  {W | ∀ φ, ∀ x ∈ W.subspace φ, x ≠ 0 → 0 < quasiSplitHermitianForm n x}

variable (Φ n) in
/-- The half `∏_τ X_(τ,-)` of the symmetric space: the families of negative definite subspaces. -/
def negative : Set (QuasiSplitSymmetricSpace Φ n) :=
  {W | ∀ φ, ∀ x ∈ W.subspace φ, x ≠ 0 → quasiSplitHermitianForm n x < 0}

theorem mem_positive_iff {W : QuasiSplitSymmetricSpace Φ n} :
    W ∈ positive Φ n ↔ ∀ φ, ∀ x ∈ W.subspace φ, x ≠ 0 → 0 < quasiSplitHermitianForm n x :=
  Iff.rfl

theorem mem_negative_iff {W : QuasiSplitSymmetricSpace Φ n} :
    W ∈ negative Φ n ↔ ∀ φ, ∀ x ∈ W.subspace φ, x ≠ 0 → quasiSplitHermitianForm n x < 0 :=
  Iff.rfl

variable (Φ n) in
/-- The symmetric space is the union of its two halves. -/
theorem positive_union_negative : positive Φ n ∪ negative Φ n = Set.univ :=
  Set.eq_univ_of_forall definite

variable (Φ n) in
/-- **The symmetric space is the disjoint union of its two halves**, for `n ≥ 1` and a field with
a complex embedding, such as a number field. -/
theorem isCompl_positive_negative [Nonempty (F →+* ℂ)] [NeZero n] :
    IsCompl (positive Φ n) (negative Φ n) := by
  refine ⟨Set.disjoint_left.mpr fun W hp hn ↦ ?_,
    codisjoint_iff.mpr (positive_union_negative Φ n)⟩
  obtain ⟨φ, hφ⟩ := Set.ne_empty_iff_nonempty.mp Φ.coe_ne_empty
  have hW : W.subspace ⟨φ, hφ⟩ ≠ ⊥ := fun h ↦ NeZero.ne n <| by
    rw [← W.finrank_subspace ⟨φ, hφ⟩, h, finrank_bot]
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  exact lt_asymm (hp _ x hx hx₀) (hn _ x hx hx₀)

/-! ### The action of the real points -/

section Action

variable [NumberField F] [IsCMField F]

/-- A sign condition `P` holds for the hermitian form on the translates of the subspaces of a point
by a similitude `p` when it holds on the subspaces after scaling by the multiplier of `p`. -/
private theorem forall_mem_map_iff (W : QuasiSplitSymmetricSpace Φ n) {P Q : ℝ → Prop}
    (p : quasiSplitUnitarySimilitudeMatrices F n ℝ)
    (h : ∀ t, P (((p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).2 : ℝ) • t) ↔ Q t) :
    (∀ φ : Φ, ∀ x ∈ (W.subspace φ).map (quasiSplitUnitarySimilitudeMatricesAt n φ.val p :
        GL (Fin (n + n)) ℂ × ℝˣ).1.val.mulVecLin, x ≠ 0 → P (quasiSplitHermitianForm n x)) ↔
      ∀ φ, ∀ x ∈ W.subspace φ, x ≠ 0 → Q (quasiSplitHermitianForm n x) := by
  refine forall_congr' fun φ ↦ ?_
  have hinj := mulVec_injective_of_isUnit
    (quasiSplitUnitarySimilitudeMatricesAt n φ.val p : GL (Fin (n + n)) ℂ × ℝˣ).1.isUnit
  simp only [Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    mulVecLin_apply, quasiSplitHermitianForm_mulVec, hinj.ne_iff' (mulVec_zero _), ← h,
    smul_eq_mul]
  simp only [coe_quasiSplitUnitarySimilitudeMatricesAt]

/-- **The action of `G(ℝ)` on the symmetric space**: `(g, c)` sends the subspace `W_φ` to
`g_φ W_φ`, where `g_φ` is the component of `g` at `φ`. -/
instance instSMulMatrices :
    SMul (quasiSplitUnitarySimilitudeMatrices F n ℝ) (QuasiSplitSymmetricSpace Φ n) where
  smul p W :=
    { subspace := fun φ ↦ (W.subspace φ).map
        (quasiSplitUnitarySimilitudeMatricesAt n φ.val p : GL (Fin (n + n)) ℂ × ℝˣ).1.val.mulVecLin
      finrank_subspace := fun φ ↦ (Submodule.equivMapOfInjective _
        (mulVec_injective_of_isUnit (Units.isUnit _)) _).finrank_eq.symm.trans
          (W.finrank_subspace φ)
      definite := by
        rcases lt_or_gt_of_ne (p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).2.ne_zero with h | h
        · rw [W.forall_mem_map_iff (P := (0 < ·)) p fun _ ↦ smul_pos_iff_of_neg_left h,
            W.forall_mem_map_iff (P := (· < 0)) p fun _ ↦ smul_neg_iff_of_neg_left h]
          exact W.definite.symm
        · rw [W.forall_mem_map_iff (P := (0 < ·)) p fun _ ↦ smul_pos_iff_of_pos_left h,
            W.forall_mem_map_iff (P := (· < 0)) p fun _ ↦ smul_neg_iff_of_pos_left h]
          exact W.definite }

@[simp]
theorem subspace_smul (p : quasiSplitUnitarySimilitudeMatrices F n ℝ)
    (W : QuasiSplitSymmetricSpace Φ n) (φ : Φ) :
    (p • W).subspace φ = (W.subspace φ).map (quasiSplitUnitarySimilitudeMatricesAt n φ.val p :
      GL (Fin (n + n)) ℂ × ℝˣ).1.val.mulVecLin :=
  (rfl)

instance instMulActionMatrices :
    MulAction (quasiSplitUnitarySimilitudeMatrices F n ℝ) (QuasiSplitSymmetricSpace Φ n) where
  one_smul W := by
    ext φ : 2
    rw [subspace_smul, map_one, OneMemClass.coe_one, Prod.fst_one, Units.val_one, mulVecLin_one,
      Submodule.map_id]
  mul_smul p q W := by
    ext φ : 2
    rw [subspace_smul, subspace_smul, subspace_smul, map_mul, Subgroup.coe_mul, Prod.fst_mul,
      Units.val_mul, mulVecLin_mul, Submodule.map_comp]

section Halves

variable {p : quasiSplitUnitarySimilitudeMatrices F n ℝ} {W : QuasiSplitSymmetricSpace Φ n}

/-- A real similitude with positive multiplier preserves the half `X⁰`. -/
theorem smul_mem_positive_iff_of_pos
    (hp : 0 < ((p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).2 : ℝ)) :
    p • W ∈ positive Φ n ↔ W ∈ positive Φ n :=
  W.forall_mem_map_iff (P := (0 < ·)) p fun _ ↦ smul_pos_iff_of_pos_left hp

/-- A real similitude with positive multiplier preserves the half of negative definite subspaces. -/
theorem smul_mem_negative_iff_of_pos
    (hp : 0 < ((p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).2 : ℝ)) :
    p • W ∈ negative Φ n ↔ W ∈ negative Φ n :=
  W.forall_mem_map_iff (P := (· < 0)) p fun _ ↦ smul_neg_iff_of_pos_left hp

/-- **A real similitude with negative multiplier exchanges the two halves** of the symmetric
space. -/
theorem smul_mem_positive_iff_of_neg
    (hp : ((p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).2 : ℝ) < 0) :
    p • W ∈ positive Φ n ↔ W ∈ negative Φ n :=
  W.forall_mem_map_iff (P := (0 < ·)) p fun _ ↦ smul_pos_iff_of_neg_left hp

/-- A real similitude with negative multiplier exchanges the two halves of the symmetric space. -/
theorem smul_mem_negative_iff_of_neg
    (hp : ((p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).2 : ℝ) < 0) :
    p • W ∈ negative Φ n ↔ W ∈ positive Φ n :=
  W.forall_mem_map_iff (P := (· < 0)) p fun _ ↦ smul_neg_iff_of_neg_left hp

end Halves

/-- **The action of `G(ℝ)` as the group of similitudes of `ℝ ⊗ L`**, for the lattice `L` of a
unitary similitude datum: a similitude acts through its matrix. -/
instance instMulActionSimilitudePoints [NeZero n] (D : UnitarySimilitudeDatum F n) :
    MulAction (D.similitudePoints ℝ) (QuasiSplitSymmetricSpace Φ n) :=
  .compHom _ (D.similitudePointsEquivUnitarySimilitudeMatrices ℝ).toMonoidHom

theorem similitudePoints_smul_def [NeZero n] (D : UnitarySimilitudeDatum F n)
    (p : D.similitudePoints ℝ) (W : QuasiSplitSymmetricSpace Φ n) :
    p • W = D.similitudePointsEquivUnitarySimilitudeMatrices ℝ p • W :=
  (rfl)

end Action

/-! ### A base point -/

variable (n) in
/-- The parametrization `z ↦ (i z, z)` of a positive definite subspace, with the last `n`
coordinates in reverse order. -/
private def baseMap : (Fin n → ℂ) →ₗ[ℂ] Fin (n + n) → ℂ :=
  LinearMap.funLeft ℂ ℂ (antidiagEquiv n).symm ∘ₗ
    LinearMap.pi (Sum.elim (fun i ↦ Complex.I • LinearMap.proj i) LinearMap.proj)

private theorem baseMap_castAdd (z : Fin n → ℂ) (i : Fin n) :
    baseMap n z (i.castAdd n) = Complex.I * z i := by
  simp [baseMap]

private theorem baseMap_rev_addNat (z : Fin n → ℂ) (i : Fin n) :
    baseMap n z (i.rev.addNat n) = z i := by
  simp [baseMap]

private theorem mem_range_baseMap {x : Fin (n + n) → ℂ} :
    x ∈ (baseMap n).range ↔ ∀ i : Fin n, x (i.castAdd n) = Complex.I * x (i.rev.addNat n) := by
  refine ⟨?_, fun h ↦ ⟨fun i ↦ x (i.rev.addNat n), ?_⟩⟩
  · rintro ⟨z, rfl⟩ i
    rw [baseMap_castAdd, baseMap_rev_addNat]
  · ext k
    obtain ⟨i | i, rfl⟩ := (antidiagEquiv n).surjective k
    · rw [antidiagEquiv_inl, baseMap_castAdd, h]
    · rw [antidiagEquiv_inr, baseMap_rev_addNat]

private theorem quasiSplitHermitianForm_baseMap_pos {z : Fin n → ℂ} (hz : baseMap n z ≠ 0) :
    0 < quasiSplitHermitianForm n (baseMap n z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hz (by rw [h, map_zero]) : z ≠ 0)
  have h (i) : (baseMap n z (i.castAdd n) * conj (baseMap n z (i.rev.addNat n))).im =
      ‖z i‖ ^ 2 := by
    rw [baseMap_castAdd, baseMap_rev_addNat, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.I_mul_im, Complex.ofReal_re]
  simp only [quasiSplitHermitianForm_apply_eq_sum, h]
  exact mul_pos two_pos <| Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩

variable (Φ n) in
/-- **A base point of the symmetric space**: at every element of the CM type, the positive definite
subspace of the vectors with `x_i = i x_(2n-1-i)` for `0 ≤ i < n`
(`TauCeti.QuasiSplitSymmetricSpace.mem_subspace_base`). For `n = 1` it is the line spanned by
`(i, 1)`, which corresponds to the point `i` of the upper half plane. -/
def base : QuasiSplitSymmetricSpace Φ n where
  subspace _ := (baseMap n).range
  finrank_subspace _ := by
    rw [LinearMap.finrank_range_of_inj, finrank_fin_fun]
    exact fun z w h ↦ funext fun i ↦ by rw [← baseMap_rev_addNat z i, h, baseMap_rev_addNat]
  definite := .inl fun _ ↦ by
    rintro _ ⟨z, rfl⟩
    exact quasiSplitHermitianForm_baseMap_pos

/-- The subspaces of the base point consist of the vectors with `x_i = i x_(2n-1-i)` for
`0 ≤ i < n`. -/
@[simp]
theorem mem_subspace_base {φ : Φ} {x : Fin (n + n) → ℂ} :
    x ∈ (base Φ n).subspace φ ↔
      ∀ i : Fin n, x (i.castAdd n) = Complex.I * x (i.rev.addNat n) :=
  mem_range_baseMap

/-- The base point lies in the half `X⁰`. -/
theorem base_mem_positive : base Φ n ∈ positive Φ n := by
  rintro _ _ ⟨z, rfl⟩
  exact quasiSplitHermitianForm_baseMap_pos

instance instInhabited : Inhabited (QuasiSplitSymmetricSpace Φ n) := ⟨base Φ n⟩

end QuasiSplitSymmetricSpace

end TauCeti
