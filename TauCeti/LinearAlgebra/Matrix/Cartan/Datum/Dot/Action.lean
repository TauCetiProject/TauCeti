/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Matrix

/-!
# The dot action of the Weyl group of a Cartan datum

Let `D` be a symmetrizable Cartan datum with weight lattice `X`, and let `W` be its Weyl group. The
**dot action** of `W` on `X` is the action by affine maps for which the simple reflection `sᵢ` acts
by `sᵢ ∘ μ = sᵢ μ - αᵢ = μ - (⟨μ, hᵢ⟩ + 1) αᵢ`. If `X` contains a weight `ρ` with `⟨ρ, hᵢ⟩ = 1` for
every `i`, then `w ∘ μ = w (μ + ρ) - ρ`, but no such weight is assumed: the dot action is the action
of `W` by linear reflections of `X × ℤ`, with `hᵢ` extended by `(μ, n) ↦ ⟨μ, hᵢ⟩ + n`, restricted
to `X × {1}`.

For a dominant weight `λ` and `w ∈ W`, the weight `w ∘ λ` is `λ` minus a sum of at least `ℓ(w)`
simple roots. So the dot action on dominant weights is free. Conversely, if the whole orbit of `μ`
lies below some weight, then it contains a point `ν` with `⟨ν, hᵢ⟩ ≥ -1` for every `i`. The proof of
the Weyl–Kac character formula uses these facts on weights. The type of the Cartan matrix is
arbitrary.

## Main definitions

* `TauCeti.CartanDatum.dotReflection`: the affine reflection `μ ↦ sᵢ μ - αᵢ` of `X`.
* `TauCeti.CartanDatum.dotAction`: the dot action, a homomorphism from the Weyl group to the
  permutations of `X`.

## Main results

* `TauCeti.CartanDatum.dotAction_sub_dotAction`: `w ∘ μ - w ∘ ν = w (μ - ν)`.
* `TauCeti.CartanDatum.dotAction_add`: `w ∘ (μ + ν) = w ∘ μ + w ν`.
* `TauCeti.CartanDatum.dotAction_eq_weightAction_add_sub`: `w ∘ μ = w (μ + ρ) - ρ`.
* `TauCeti.CartanDatum.IsDominant.coweight_dotAction_nonneg`: if `λ` is dominant and
  `ℓ(sᵢ w) > ℓ(w)`, then `⟨w ∘ λ, hᵢ⟩ ≥ 0`.
* `TauCeti.CartanDatum.IsDominant.coweight_weightAction_nonneg`: the same for the linear action,
  `⟨w λ, hᵢ⟩ ≥ 0`.
* `TauCeti.CartanDatum.IsDominant.exists_dotAction_add_eq`: `λ - w ∘ λ` is a sum of at least `ℓ(w)`
  simple roots for `λ` dominant.
* `TauCeti.CartanDatum.IsDominant.dotAction_left_injective`: `w ↦ w ∘ λ` is injective for `λ`
  dominant.
* `TauCeti.CartanDatum.exists_forall_neg_one_le_coweight_dotAction`: an orbit bounded above contains
  a point `ν` with `⟨ν, hᵢ⟩ ≥ -1` for every `i`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §3.12 and §10.4.
-/

public section

open Module

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-! ### The affine reflections -/

/-- The affine reflection `μ ↦ sᵢ μ - αᵢ = μ - (⟨μ, hᵢ⟩ + 1) αᵢ` of the weight lattice. -/
def dotReflection (i : ι) : Equiv.Perm X :=
  Function.Involutive.toPerm (fun μ => D.reflection i μ - D.root i) fun μ => by
    simp only [map_sub, reflection_reflection, reflection_root_self]
    abel

theorem dotReflection_apply_eq_reflection_sub (i : ι) (μ : X) :
    D.dotReflection i μ = D.reflection i μ - D.root i := (rfl)

theorem dotReflection_apply (i : ι) (μ : X) :
    D.dotReflection i μ = μ - (D.coweight μ i + 1) • D.root i := by
  rw [dotReflection_apply_eq_reflection_sub, reflection_apply, coweight_def]
  module

@[simp]
theorem dotReflection_dotReflection (i : ι) (μ : X) :
    D.dotReflection i (D.dotReflection i μ) = μ :=
  Function.Involutive.toPerm_involutive _ μ

/-- `⟨sᵢ ∘ μ, hᵢ⟩ + 1 = -(⟨μ, hᵢ⟩ + 1)`. -/
@[simp]
theorem coweight_dotReflection_self (i : ι) (μ : X) :
    D.coweight (D.dotReflection i μ) i = -D.coweight μ i - 2 := by
  rw [dotReflection_apply, coweight_sub, coweight_zsmul, coweight_root, cartan_apply_self]
  simp only [smul_eq_mul]
  ring

/-- `sᵢ ∘ μ = μ` exactly when `⟨μ, hᵢ⟩ = -1`. -/
@[simp]
theorem dotReflection_eq_self_iff {i : ι} {μ : X} :
    D.dotReflection i μ = μ ↔ D.coweight μ i = -1 := by
  refine ⟨fun h => ?_, fun h => by
    rw [dotReflection_apply, h, neg_add_cancel, zero_smul, sub_zero]⟩
  have h' := D.coweight_dotReflection_self i μ
  rw [h] at h'
  omega

/-- The functional `(μ, n) ↦ ⟨μ, hᵢ⟩ + n` on `X × ℤ`. -/
private def extCoroot (i : ι) : Dual ℤ (X × ℤ) :=
  (D.pairing.flip (D.coroot i)).coprod LinearMap.id

private theorem extCoroot_apply (i : ι) (p : X × ℤ) :
    D.extCoroot i p = D.coweight p.1 i + p.2 := by
  simp [extCoroot, coweight_def]

private theorem extCoroot_root (i j : ι) : D.extCoroot i (D.root j, 0) = D.cartan i j := by
  simp [extCoroot_apply]

/-- The linear reflection of `X × ℤ` that restricts to `dotReflection` on `X × {1}`. -/
private noncomputable def extReflection (i : ι) : (X × ℤ) ≃ₗ[ℤ] (X × ℤ) :=
  Module.reflection (f := D.extCoroot i) (x := (D.root i, 0))
    ((D.extCoroot_root i i).trans (D.cartan_apply_self i))

private theorem extReflection_apply_one (i : ι) (μ : X) :
    D.extReflection i (μ, 1) = (D.dotReflection i μ, 1) := by
  rw [extReflection, Module.reflection_apply, extCoroot_apply, dotReflection_apply]
  ext <;> simp

variable [DecidableEq ι]

/-- The affine reflections satisfy the Coxeter relations. -/
theorem isLiftable_dotReflection : D.coxeterMatrix.IsLiftable D.dotReflection := fun i j => by
  rcases eq_or_ne i j with rfl | hij
  · ext μ
    simp
  have h : (D.extReflection i * D.extReflection j) ^ D.coxeterMatrix i j = 1 :=
    reflection_mul_reflection_pow_coxeterMatrixOfGeneralizedCartanMatrix _ hij
      (D.cartan_eq_zero_iff i j) _ _ ((D.extCoroot_root i j).trans Int.cast_id.symm)
      ((D.extCoroot_root j i).trans Int.cast_id.symm)
  have key (n : ℕ) (μ : X) : ((D.extReflection i * D.extReflection j) ^ n) (μ, 1) =
      (((D.dotReflection i * D.dotReflection j) ^ n) μ, 1) := by
    induction n generalizing μ with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_apply_eq_comp, Equiv.Perm.mul_apply, mul_apply_eq_comp,
        extReflection_apply_one, extReflection_apply_one, ih, Equiv.Perm.mul_apply]
  ext μ
  have h1 := key (D.coxeterMatrix i j) μ
  rw [h, one_apply_eq_self] at h1
  exact (Prod.mk_inj.mp h1).1.symm

/-! ### The dot action -/

/-- The **dot action** of the Weyl group on the weight lattice: the simple reflection `sᵢ` acts by
`μ ↦ sᵢ μ - αᵢ`. When `⟨ρ, hᵢ⟩ = 1` for every `i`, it is `w ∘ μ = w (μ + ρ) - ρ`
(`dotAction_eq_weightAction_add_sub`). -/
noncomputable def dotAction : D.weylGroup →* Equiv.Perm X :=
  D.weylCoxeterSystem.lift ⟨D.dotReflection, D.isLiftable_dotReflection⟩

theorem dotAction_weylCoxeterSystem_simple (i : ι) :
    D.dotAction (D.weylCoxeterSystem.simple i) = D.dotReflection i :=
  D.weylCoxeterSystem.lift_apply_simple _ i

@[simp]
theorem dotAction_mk_coreflection (i : ι) (h : D.coreflection i ∈ D.weylGroup) :
    D.dotAction ⟨D.coreflection i, h⟩ = D.dotReflection i := by
  rw [← D.dotAction_weylCoxeterSystem_simple i, weylCoxeterSystem_simple]

/-- The dot action is affine: `w ∘ μ - w ∘ ν = w (μ - ν)`. -/
theorem dotAction_sub_dotAction (w : D.weylGroup) (μ ν : X) :
    D.dotAction w μ - D.dotAction w ν = D.weightAction w (μ - ν) := by
  induction w using D.weylCoxeterSystem.simple_induction generalizing μ ν with
  | simple i =>
    rw [dotAction_weylCoxeterSystem_simple, weightAction_weylCoxeterSystem_simple,
      dotReflection_apply_eq_reflection_sub, dotReflection_apply_eq_reflection_sub, map_sub]
    abel
  | one => simp
  | mul u v hu hv =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hu, hv, mul_apply_eq_comp]

/-- The dot action on a sum of weights: `w ∘ (μ + ν) = w ∘ μ + w ν`. -/
theorem dotAction_add (w : D.weylGroup) (μ ν : X) :
    D.dotAction w (μ + ν) = D.dotAction w μ + D.weightAction w ν := by
  rw [← sub_eq_iff_eq_add', dotAction_sub_dotAction, add_sub_cancel_left]

/-- If `⟨ρ, hᵢ⟩ = 1` for every `i`, then `w ∘ μ = w (μ + ρ) - ρ`. -/
theorem dotAction_eq_weightAction_add_sub {ρ : X} (hρ : ∀ i, D.coweight ρ i = 1)
    (w : D.weylGroup) (μ : X) : D.dotAction w μ = D.weightAction w (μ + ρ) - ρ := by
  have h : D.dotAction w (-ρ) = -ρ := by
    induction w using D.weylCoxeterSystem.simple_induction with
    | simple i =>
      rw [dotAction_weylCoxeterSystem_simple,
        D.dotReflection_eq_self_iff.mpr (by rw [coweight_neg, hρ])]
    | one => simp
    | mul u v hu hv => rw [map_mul, Equiv.Perm.mul_apply, hv, hu]
  rw [← sub_neg_eq_add μ ρ, ← dotAction_sub_dotAction, h]
  abel

/-! ### Dominant weights -/

omit [DecidableEq ι] in
/-- `∑ₖ cₖ dₖ (⟨μ, hₖ⟩ + 1)`: the value at `μ + ρ` of the coweight attached to `∑ₖ cₖ αₖ`. -/
private noncomputable def dotForm (μ : X) : (ι →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun k => (D.symmetrizer k : ℤ) * (D.coweight μ k + 1)

omit [DecidableEq ι] in
private theorem dotForm_single (μ : X) (k : ι) :
    D.dotForm μ (Finsupp.single k 1) = D.symmetrizer k * (D.coweight μ k + 1) := by
  simp [dotForm]

omit [DecidableEq ι] in
/-- The simple reflections of the root lattice and of the dot action are adjoint for `dotForm`. -/
private theorem dotForm_dotReflection (i : ι) (μ : X) (c : ι →₀ ℤ) :
    D.dotForm (D.dotReflection i μ) c = D.dotForm μ (D.rootLatticeReflection i c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single k n =>
    have h : D.dotForm (D.dotReflection i μ) (Finsupp.single k 1) =
        D.dotForm μ (D.rootLatticeReflection i (Finsupp.single k 1)) := by
      rw [rootLatticeReflection_single, map_sub, map_smul, dotForm_single, dotForm_single,
        dotForm_single, dotReflection_apply, coweight_sub, coweight_zsmul, coweight_root]
      simp only [smul_eq_mul]
      linear_combination (-(D.coweight μ i + 1)) * D.symmetrizer_mul_cartan k i
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, h]

/-- An element of the Coxeter group acts on the root lattice of a realization by an integral matrix
that moves `dotForm` along the dot action. -/
private theorem exists_coxeterHom_linearCombination_eq {K H : Type*} [Field K]
    [AddCommGroup H] [Module K H] (R : CartanRealization (D.cartan.map (Int.cast : ℤ → K)) H)
    (w : D.coxeterMatrix.Group) (c : ι →₀ ℤ) :
    ∃ c' : ι →₀ ℤ, R.coxeterHom (CartanRealization.diag_map_intCast D.cartan_apply_self)
        D.cartan_eq_zero_iff w (Finsupp.linearCombination ℤ R.root c) =
          Finsupp.linearCombination ℤ R.root c' ∧
      ∀ μ, D.dotForm (D.dotAction (D.weylCoxeterEquiv w) μ) c' = D.dotForm μ c := by
  induction w using D.coxeterMatrix.toCoxeterSystem.simple_induction generalizing c with
  | simple i =>
    refine ⟨D.rootLatticeReflection i c, ?_, fun μ => ?_⟩
    · rw [CoxeterMatrix.toCoxeterSystem_simple]
      exact D.coxeterHom_simple_linearCombination_root R i c
    · rw [CoxeterMatrix.toCoxeterSystem_simple, weylCoxeterEquiv_simple,
        dotAction_weylCoxeterSystem_simple, dotForm_dotReflection,
        rootLatticeReflection_rootLatticeReflection]
  | one => exact ⟨c, by simp, by simp⟩
  | mul u v hu hv =>
    obtain ⟨c₁, hR₁, hF₁⟩ := hv c
    obtain ⟨c₂, hR₂, hF₂⟩ := hu c₁
    exact ⟨c₂, by rw [map_mul, mul_apply_eq_comp, hR₁, hR₂], fun μ => by
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, hF₂, hF₁]⟩

variable {D} {lam : X}

/-- If `λ` is dominant and `ℓ(sᵢ w) > ℓ(w)`, then `⟨w ∘ λ, hᵢ⟩ ≥ 0`. -/
theorem IsDominant.coweight_dotAction_nonneg (hlam : D.IsDominant lam) {w : D.weylGroup} {i : ι}
    (hw : ¬D.weylCoxeterSystem.IsLeftDescent w i) : 0 ≤ D.coweight (D.dotAction w lam) i := by
  obtain ⟨u, hu⟩ := D.weylCoxeterEquiv.surjective w⁻¹
  have hui : ¬D.coxeterMatrix.toCoxeterSystem.IsRightDescent u i := by
    rwa [← D.weylCoxeterSystem.isRightDescent_inv_iff, ← hu,
      isRightDescent_weylCoxeterEquiv] at hw
  let R := CartanRealization.ofFinsupp (D.cartan.map (Int.cast : ℤ → ℚ))
  have hpos := R.coxeterHom_apply_root_mem_posRootCone
    (CartanRealization.diag_map_intCast D.cartan_apply_self) D.cartan_eq_zero_iff
    (fun _ _ => D.cartan_nonpos) hui
  obtain ⟨c, hR, hF⟩ := D.exists_coxeterHom_linearCombination_eq R u (Finsupp.single i 1)
  rw [Finsupp.linearCombination_single, one_smul] at hR
  rw [hR] at hpos
  have hlin : LinearIndependent ℤ R.root := R.root_linearIndependent.restrict_scalars' ℤ
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, LinearEquiv.map_eq_zero_iff] at hR
    exact R.root_linearIndependent.ne_zero i hR
  obtain ⟨b, hb⟩ : ∃ b : ι →₀ ℕ, Finsupp.linearCombination ℤ R.root
      (b.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) = Finsupp.linearCombination ℤ R.root c := by
    rw [R.posRootCone_def] at hpos
    exact Finsupp.exists_linearCombination_mapRange_algebraMap_eq hpos
  obtain rfl := hlin.finsuppLinearCombination_injective hb
  have h := hF (D.dotAction w lam)
  rw [hu, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply,
    dotForm_single] at h
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hc0
  have hterm (j : ι) : 0 ≤ (b j : ℤ) * (D.symmetrizer j * (D.coweight lam j + 1)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by
      have := D.isDominant_iff.mp hlam j
      omega))
  have hsum : 0 < D.dotForm lam (b.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
    rw [dotForm, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun j _ => by simpa using hterm j)
      ⟨k, Finsupp.mem_support_iff.mpr hk, ?_⟩
    have hbk : 0 < b k := Nat.pos_of_ne_zero (by simpa using hk)
    have hsk := D.symmetrizer_pos k
    have hlk := D.isDominant_iff.mp hlam k
    simp only [Finsupp.mapRange_apply, smul_eq_mul]
    positivity
  rw [h] at hsum
  have := pos_of_mul_pos_right hsum (Nat.cast_nonneg _)
  omega

/-- If `λ` is dominant and `ℓ(sᵢ w) > ℓ(w)`, then `⟨w λ, hᵢ⟩ ≥ 0`. -/
theorem IsDominant.coweight_weightAction_nonneg (hlam : D.IsDominant lam) {w : D.weylGroup} {i : ι}
    (hw : ¬D.weylCoxeterSystem.IsLeftDescent w i) : 0 ≤ D.coweight (D.weightAction w lam) i := by
  -- `⟨w ∘ nλ, hᵢ⟩ = n ⟨w λ, hᵢ⟩ + ⟨w ∘ 0, hᵢ⟩` is nonnegative for every `n`.
  have h (n : ℕ) :
      0 ≤ n * D.coweight (D.weightAction w lam) i + D.coweight (D.dotAction w 0) i := by
    have h1 := (hlam.nsmul n).coweight_dotAction_nonneg hw
    rwa [← sub_add_cancel (D.dotAction w (n • lam)) (D.dotAction w 0), dotAction_sub_dotAction,
      sub_zero, map_nsmul, coweight_add, coweight_nsmul, nsmul_eq_mul] at h1
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by simpa using h 0)
  have h1 := h (d + 1)
  rw [hd] at h1
  push_cast at h1
  by_contra! hc
  nlinarith

/-- For `λ` dominant, `λ - w ∘ λ` is a sum of at least `ℓ(w)` simple roots. -/
theorem IsDominant.exists_dotAction_add_eq (hlam : D.IsDominant lam) (w : D.weylGroup) :
    ∃ c : ι →₀ ℕ, D.weylCoxeterSystem.length w ≤ c.degree ∧
      D.dotAction w lam + Finsupp.linearCombination ℕ D.root c = lam := by
  induction hn : D.weylCoxeterSystem.length w generalizing w with
  | zero =>
    obtain rfl := D.weylCoxeterSystem.length_eq_zero_iff.mp hn
    exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := D.weylCoxeterSystem.exists_leftDescent_of_ne_one (w := w) (by
      rintro rfl
      simp at hn)
    have hlen := D.weylCoxeterSystem.isLeftDescent_iff.mp hi
    obtain ⟨c, hc, hcw⟩ := ih (D.weylCoxeterSystem.simple i * w) (by omega)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hlam.coweight_dotAction_nonneg
      (D.weylCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.mp hi))
    refine ⟨c + Finsupp.single i (m + 1), ?_, ?_⟩
    · rw [map_add, Finsupp.degree_single]
      omega
    · have hw : D.dotAction w lam = D.dotReflection i
          (D.dotAction (D.weylCoxeterSystem.simple i * w) lam) := by
        rw [map_mul, dotAction_weylCoxeterSystem_simple, Equiv.Perm.mul_apply,
          dotReflection_dotReflection]
      have hsw : D.dotAction w lam + (m + 1) • D.root i =
          D.dotAction (D.weylCoxeterSystem.simple i * w) lam := by
        rw [hw, dotReflection_apply, hm]
        module
      calc D.dotAction w lam + Finsupp.linearCombination ℕ D.root (c + Finsupp.single i (m + 1))
          = D.dotAction w lam + (m + 1) • D.root i + Finsupp.linearCombination ℕ D.root c := by
            simp only [map_add, Finsupp.linearCombination_single]
            abel
        _ = lam := by rw [hsw, hcw]

/-- The dot action of the Weyl group on dominant weights is free. -/
theorem IsDominant.dotAction_left_injective (hlam : D.IsDominant lam) :
    Function.Injective fun w => D.dotAction w lam := by
  intro w w' h
  beta_reduce at h
  obtain ⟨c, hc, hcw⟩ := hlam.exists_dotAction_add_eq (w'⁻¹ * w)
  have h1 : D.dotAction (w'⁻¹ * w) lam = lam := by
    rw [map_mul, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Equiv.Perm.one_apply]
  rw [h1, add_eq_left] at hcw
  have hc0 : c = 0 :=
    (D.linearIndependent_root.restrict_scalars' ℕ).finsuppLinearCombination_injective
      (hcw.trans (map_zero _).symm)
  rw [hc0, map_zero, Nat.le_zero, D.weylCoxeterSystem.length_eq_zero_iff] at hc
  exact (inv_mul_eq_one.mp hc).symm

variable (D) in
/-- If every point of the dot orbit of `μ` is `λ` minus a sum of simple roots, then the orbit
contains a point `ν` with `⟨ν, hᵢ⟩ ≥ -1` for every `i`. -/
theorem exists_forall_neg_one_le_coweight_dotAction {μ : X}
    (h : ∀ w, ∃ c : ι →₀ ℕ, D.dotAction w μ + Finsupp.linearCombination ℕ D.root c = lam) :
    ∃ w, ∀ i, -1 ≤ D.coweight (D.dotAction w μ) i := by
  choose c hc using h
  obtain ⟨w, -, hw⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True)
    (fun w => (c w).degree) ⟨1, trivial⟩
  refine ⟨w, fun i => ?_⟩
  by_contra hlt
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -(D.coweight (D.dotAction w μ) i + 1) :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hs : D.dotAction (D.weylCoxeterSystem.simple i * w) μ =
      D.dotAction w μ + m • D.root i := by
    rw [map_mul, dotAction_weylCoxeterSystem_simple, Equiv.Perm.mul_apply, dotReflection_apply,
      ← natCast_zsmul, hm]
    module
  have hcs := hc (D.weylCoxeterSystem.simple i * w)
  rw [hs, add_assoc, ← Finsupp.linearCombination_single, ← map_add, ← hc w, add_right_inj] at hcs
  have heq := congrArg Finsupp.degree
    ((D.linearIndependent_root.restrict_scalars' ℕ).finsuppLinearCombination_injective hcs)
  rw [map_add, Finsupp.degree_single] at heq
  have hmin := hw (j := D.weylCoxeterSystem.simple i * w) trivial
  beta_reduce at hmin
  omega

end TauCeti.CartanDatum
