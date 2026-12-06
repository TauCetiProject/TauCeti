/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.CompactOpen
public import TauCeti.Topology.Algebra.Projectivization.ProjectiveLine

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Prescribed infinity germs and the compact-open mapping space

Following Browning–Sawin (*A geometric version of the circle method*, §7), we study continuous maps
`F : ℙ¹(ℂ) → Y ⊂ ℙⁿ(ℂ)` whose finite points `ProjectiveLine.affineParam 1 T = [T : 1]` land in the
affine chart `x₀ ≠ 0` and whose germ at `ProjectiveLine.affineParam 0 0 = [1 : 0]` admits a local
homogeneous lift of the form `(z ^ d + O(z ^ (d + 1)), x + O(z))` in the coordinate `z = 1 / T`.

The space `Hco Y d x` is the subtype of `C(ℙ¹(ℂ), Y)` cut out by `PrescribedGerm Y d x`, equipped
with the subspace compact-open topology.

## Main definitions

* `TauCeti.PrescribedGerm`: the pointwise asymptotic infinity-germ condition on
  `F : C(ℙ¹(ℂ), Y)`.
* `TauCeti.Hco`: the subtype of `C(ℙ¹(ℂ), Y)` satisfying `PrescribedGerm`, with its subspace
  compact-open topology.
* `TauCeti.fixedLeadingPolyEval`, `TauCeti.fixedLeadingProjMap`: the projective extension of a
  polynomial tuple with fixed leading vector `x`, together with its continuous inclusion into
  `Hco`.

## References

* T. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. **191**
  (2020), 893–948, §7.
-/

public section

open Asymptotics Filter Set Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti

/-! ### The prescribed-germ condition and `Hco` -/

/-- The prescribed-germ condition (BS20 (7.1)) on a continuous map `F` from the complex projective
line to a subset `Y` of `ℙⁿ(ℂ)` whose homogeneous coordinate `0` is the homogenizing one: every
finite point goes to the affine chart `x₀ ≠ 0`, and in the coordinate `z = 1 / T` at infinity `F`
has a homogeneous lift `(z^d + O(z^(d+1)), x + O(z))`. -/
def PrescribedGerm {n : ℕ} (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) (d : ℕ)
    (x : Fin n → ℂ) (F : C(Projectivization ℂ (Fin 2 → ℂ), Y)) : Prop :=
  (∀ T : ℂ, (F (ProjectiveLine.affineParam 1 T)).val.rep 0 ≠ 0) ∧
    ∃ w : ℂ → Fin (n + 1) → ℂ,
      (∀ᶠ z in 𝓝[≠] 0, ∃ hw : w z ≠ 0,
        Projectivization.mk ℂ (w z) hw = (F (ProjectiveLine.affineParam 0 z)).val) ∧
      (∀ i : Fin n, (fun z ↦ w z i.succ - x i) =O[𝓝[≠] 0] fun z ↦ z) ∧
      (fun z ↦ w z 0 - z ^ d) =O[𝓝[≠] 0] fun z ↦ z ^ (d + 1)

theorem prescribedGerm_iff {n : ℕ} (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) (d : ℕ)
    (x : Fin n → ℂ) (F : C(Projectivization ℂ (Fin 2 → ℂ), Y)) :
    PrescribedGerm Y d x F ↔
      (∀ T : ℂ, (F (ProjectiveLine.affineParam 1 T)).val ∈ Projectivization.affineOpen 0) ∧
        ∃ w : ℂ → Fin (n + 1) → ℂ,
          (∀ᶠ z in 𝓝[≠] 0, ∃ hw : w z ≠ 0,
            Projectivization.mk ℂ (w z) hw = (F (ProjectiveLine.affineParam 0 z)).val) ∧
          (∀ i : Fin n, (fun z ↦ w z i.succ - x i) =O[𝓝[≠] 0] fun z ↦ z) ∧
          (fun z ↦ w z 0 - z ^ d) =O[𝓝[≠] 0] fun z ↦ z ^ (d + 1) := by
  simp only [PrescribedGerm, Projectivization.mem_affineOpen_iff]

theorem PrescribedGerm.affineParam_one_mem_affineOpen {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}
    {F : C(Projectivization ℂ (Fin 2 → ℂ), Y)}
    (hF : PrescribedGerm Y d x F) (T : ℂ) :
    (F (ProjectiveLine.affineParam 1 T)).val ∈ Projectivization.affineOpen 0 :=
  (Projectivization.mem_affineOpen_iff 0 _).2 (hF.1 T)

private lemma PrescribedGerm.tendsto_lift_at_zero {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}
    {F : C(Projectivization ℂ (Fin 2 → ℂ), Y)}
    (hF : PrescribedGerm Y d x F) :
    ∃ w : ℂ → Fin (n + 1) → ℂ,
      (∀ᶠ z in 𝓝[≠] 0, ∃ hw : w z ≠ 0,
        Projectivization.mk ℂ (w z) hw = (F (ProjectiveLine.affineParam 0 z)).val) ∧
      Tendsto w (𝓝[≠] (0 : ℂ)) (𝓝 (Fin.cons (if d = 0 then 1 else 0) x)) := by
  obtain ⟨w, hmk, hxi, hw0⟩ := hF.2
  refine ⟨w, hmk, ?_⟩
  have hlim_z : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := continuousWithinAt_id
  have hlim_zd : Tendsto (fun z : ℂ ↦ z ^ d) (𝓝[≠] (0 : ℂ)) (𝓝 (if d = 0 then 1 else 0)) := by
    simpa [zero_pow_eq] using ((continuous_pow d).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hlim_zd1 : Tendsto (fun z : ℂ ↦ z ^ (d + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero d)] using
      ((continuous_pow (d + 1)).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hw0_lim : Tendsto (fun z ↦ w z 0) (𝓝[≠] (0 : ℂ)) (𝓝 (if d = 0 then 1 else 0)) := by
    simpa using (hw0.trans_tendsto hlim_zd1).add hlim_zd
  have hwi_lim (i : Fin n) : Tendsto (fun z ↦ w z i.succ) (𝓝[≠] (0 : ℂ)) (𝓝 (x i)) := by
    simpa using ((hxi i).trans_tendsto hlim_z).add (tendsto_const_nhds (x := x i))
  rw [tendsto_pi_nhds]
  refine Fin.cases ?_ ?_
  · simpa using hw0_lim
  · intro i
    simpa using hwi_lim i

/-- When `1 ≤ d` and `x ≠ 0`, continuity of `F` and the prescribed germ at infinity force
`F(∞) = [0 : x]`. -/
theorem PrescribedGerm.apply_affineParam_zero_zero {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}
    {F : C(Projectivization ℂ (Fin 2 → ℂ), Y)}
    (hF : PrescribedGerm Y d x F) (hd : 1 ≤ d) (hx : x ≠ 0) :
    (F (ProjectiveLine.affineParam 0 0)).val =
      Projectivization.mk ℂ (Fin.cons (α := fun _ ↦ ℂ) 0 x)
        (by simpa [Matrix.vecCons] using Matrix.cons_ne_zero_iff.2 (Or.inr hx)) := by
  obtain ⟨w, hmk, hw_lim⟩ := hF.tendsto_lift_at_zero
  have hd0 : d ≠ 0 := by omega
  simp only [hd0, ite_false] at hw_lim
  have hF_lim : Tendsto (fun z ↦ (F (ProjectiveLine.affineParam 0 z)).val) (𝓝[≠] (0 : ℂ))
      (𝓝 (F (ProjectiveLine.affineParam 0 0)).val) :=
    (continuous_subtypeVal.comp
      (F.continuous.comp (ProjectiveLine.continuous_affineParam 0))).continuousWithinAt
  have hlim_mk := Projectivization.tendsto_of_eventually_eq_mk
    (Matrix.cons_ne_zero_iff.2 (Or.inr hx)) hw_lim hmk
  exact tendsto_nhds_unique hF_lim hlim_mk

/-- If `x i₀ ≠ 0`, every prescribed-germ map sends `∞` into the standard affine open
`affineOpen i₀.succ`. -/
theorem PrescribedGerm.affineParam_zero_zero_mem_affineOpen_succ {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}
    {F : C(Projectivization ℂ (Fin 2 → ℂ), Y)}
    (hF : PrescribedGerm Y d x F) {i₀ : Fin n} (hi₀ : x i₀ ≠ 0) :
    (F (ProjectiveLine.affineParam 0 0)).val ∈ Projectivization.affineOpen i₀.succ := by
  obtain ⟨w, hmk, hw_lim⟩ := hF.tendsto_lift_at_zero
  have hx : x ≠ 0 := fun h ↦ hi₀ (by simp [h])
  have hv₀ : Fin.cons (α := fun _ ↦ ℂ) (if d = 0 then 1 else 0) x ≠ 0 :=
    Matrix.cons_ne_zero_iff.2 (Or.inr hx)
  have hF_lim : Tendsto (fun z ↦ (F (ProjectiveLine.affineParam 0 z)).val) (𝓝[≠] (0 : ℂ))
      (𝓝 (F (ProjectiveLine.affineParam 0 0)).val) :=
    (continuous_subtypeVal.comp
      (F.continuous.comp (ProjectiveLine.continuous_affineParam 0))).continuousWithinAt
  have hlim_mk := Projectivization.tendsto_of_eventually_eq_mk hv₀ hw_lim hmk
  rw [tendsto_nhds_unique hF_lim hlim_mk, Projectivization.mk_mem_affineOpen_iff]
  simpa using hi₀

/-- The compact-open prescribed-germ space `Hco`: maps satisfying `PrescribedGerm` with the
subspace topology of the compact-open topology on `C(ℙ¹(ℂ), Y)`. -/
abbrev Hco {n : ℕ} (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) (d : ℕ)
    (x : Fin n → ℂ) : Type :=
  {F : C(Projectivization ℂ (Fin 2 → ℂ), Y) // PrescribedGerm Y d x F}

namespace Hco

variable {n d : ℕ} {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}

@[fun_prop]
theorem continuous_coe :
    Continuous (Subtype.val : Hco Y d x → C(Projectivization ℂ (Fin 2 → ℂ), Y)) :=
  continuous_subtypeVal

@[fun_prop]
theorem continuous_eval :
    Continuous fun p : Hco Y d x × Projectivization ℂ (Fin 2 → ℂ) ↦ p.1.val p.2 :=
  ContinuousEval.continuous_eval.comp (continuous_coe.prodMap continuous_id)

@[fun_prop]
theorem continuous_eval_val :
    Continuous fun p : Hco Y d x × Projectivization ℂ (Fin 2 → ℂ) ↦
      (p.1.val p.2 : Projectivization ℂ (Fin (n + 1) → ℂ)) :=
  continuous_subtypeVal.comp continuous_eval

/-- A family `K → Hco Y d x` is continuous iff its evaluation map on `K × ℙ¹(ℂ)` is jointly
continuous. -/
theorem continuous_iff {K : Type*} [TopologicalSpace K] {γ : K → Hco Y d x} :
    Continuous γ ↔
      Continuous fun q : K × Projectivization ℂ (Fin 2 → ℂ) ↦ (γ q.1).val q.2 := by
  rw [continuous_induced_rng]
  constructor
  · intro h
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨Subtype.val ∘ γ, h⟩
  · intro h
    exact ContinuousMap.continuous_of_continuous_uncurry _ h

/-- Curry a jointly continuous family `K × ℙ¹(ℂ) → Y` whose slices satisfy `PrescribedGerm` into
a continuous map `K → Hco Y d x`. -/
def continuousMapOfCurry {K : Type*} [TopologicalSpace K]
    (f : K → Projectivization ℂ (Fin 2 → ℂ) → Y)
    (hf : Continuous (Function.uncurry f))
    (hg : ∀ k : K, PrescribedGerm Y d x
      ⟨f k, hf.comp (Continuous.prodMk continuous_const continuous_id)⟩) :
    C(K, Hco Y d x) where
  toFun k := ⟨⟨f k, hf.comp (Continuous.prodMk continuous_const continuous_id)⟩, hg k⟩
  continuous_toFun := continuous_iff.2 hf

@[simp]
theorem continuousMapOfCurry_apply {K : Type*} [TopologicalSpace K]
    (f : K → Projectivization ℂ (Fin 2 → ℂ) → Y)
    (hf : Continuous (Function.uncurry f))
    (hg : ∀ k : K, PrescribedGerm Y d x
      ⟨f k, hf.comp (Continuous.prodMk continuous_const continuous_id)⟩)
    (k : K) (p : Projectivization ℂ (Fin 2 → ℂ)) :
    ((continuousMapOfCurry f hf hg k).val p : Y) = f k p :=
  (rfl)

end Hco

/-! ### Polynomial maps with fixed leading vector -/

/-- Evaluation of a polynomial tuple `x_j T^d + ∑_{i < d} a_{i,j} T^i` with fixed leading
vector `x`. -/
def fixedLeadingPolyEval {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (T : ℂ) (j : Fin n) : ℂ :=
  x j * T ^ d + ∑ i : Fin d, a (i, j) * T ^ i.val

/-- The homogenized vector `(u₁^d, (x_j u₀^d + ∑_{i < d} a_{i,j} u₀^i u₁^(d - i))_j)` on
`Fin 2 → ℂ`. -/
def fixedLeadingProjVector {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (u : Fin 2 → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons (u 1 ^ d)
    fun j ↦ x j * u 0 ^ d + ∑ i : Fin d, a (i, j) * u 0 ^ i.val * u 1 ^ (d - i.val)

@[simp]
theorem fixedLeadingProjVector_zero {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (u : Fin 2 → ℂ) :
    fixedLeadingProjVector d x a u 0 = u 1 ^ d :=
  (rfl)

@[simp]
theorem fixedLeadingProjVector_succ {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (u : Fin 2 → ℂ) (j : Fin n) :
    fixedLeadingProjVector d x a u j.succ =
      x j * u 0 ^ d + ∑ i : Fin d, a (i, j) * u 0 ^ i.val * u 1 ^ (d - i.val) :=
  (rfl)

theorem fixedLeadingProjVector_ne_zero {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    fixedLeadingProjVector d x a u ≠ 0 := by
  intro hzero
  have hu1 : u 1 = 0 := by
    have h0 := congrFun hzero 0
    simp only [fixedLeadingProjVector, Fin.cons_zero, Pi.zero_apply] at h0
    by_contra h
    exact pow_ne_zero d h h0
  have hu0 : u 0 ≠ 0 := by
    intro h
    apply hu
    ext k
    fin_cases k <;> simp [h, hu1]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hx
  have hj := congrFun hzero j₀.succ
  simp only [fixedLeadingProjVector, Fin.cons_succ, Pi.zero_apply] at hj
  have hsum : ∑ i : Fin d, a (i, j₀) * u 0 ^ i.val * u 1 ^ (d - i.val) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpos : d - i.val ≠ 0 := by omega
    simp [hu1, zero_pow hpos]
  rw [hsum, add_zero] at hj
  exact mul_ne_zero hj₀ (pow_ne_zero d hu0) hj

theorem fixedLeadingProjVector_smul {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (c : ℂ) (u : Fin 2 → ℂ) :
    fixedLeadingProjVector d x a (c • u) = c ^ d • fixedLeadingProjVector d x a u := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [fixedLeadingProjVector, mul_pow]
  · intro j
    simp only [fixedLeadingProjVector, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [mul_pow]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, mul_pow]
      have hexp : c ^ i.val * c ^ (d - i.val) = c ^ d := by
        rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
      calc a (i, j) * (c ^ i.val * u 0 ^ i.val) * (c ^ (d - i.val) * u 1 ^ (d - i.val))
          = (c ^ i.val * c ^ (d - i.val)) * (a (i, j) * u 0 ^ i.val * u 1 ^ (d - i.val)) := by ring
        _ = c ^ d * (a (i, j) * u 0 ^ i.val * u 1 ^ (d - i.val)) := by rw [hexp]

/-- The projective extension `ℙ¹(ℂ) → ℙⁿ(ℂ)` of a polynomial tuple with fixed leading vector
`x` (`x ≠ 0`). -/
noncomputable def fixedLeadingProjMap {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) :
    Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin (n + 1) → ℂ) :=
  Projectivization.lift
    (fun u ↦ Projectivization.mk ℂ (fixedLeadingProjVector d x a u.val)
      (fixedLeadingProjVector_ne_zero d hx a u.property))
    (fun u v c h ↦ by
      have hvec : fixedLeadingProjVector d x a u.val =
          c ^ d • fixedLeadingProjVector d x a v.val := by
        rw [h, fixedLeadingProjVector_smul]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c ^ d, hvec.symm⟩)

@[simp]
theorem fixedLeadingProjMap_mk {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    fixedLeadingProjMap d hx a (Projectivization.mk ℂ u hu) =
      Projectivization.mk ℂ (fixedLeadingProjVector d x a u)
        (fixedLeadingProjVector_ne_zero d hx a hu) :=
  (rfl)

theorem fixedLeadingProjMap_affineParam_one {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) (T : ℂ) :
    fixedLeadingProjMap d hx a (ProjectiveLine.affineParam 1 T) =
      Projectivization.mk ℂ (Fin.cons (α := fun _ ↦ ℂ) 1 (fixedLeadingPolyEval d x a T))
        (by simpa [Matrix.vecCons] using Matrix.cons_ne_zero_iff.2 (Or.inl one_ne_zero)) := by
  rw [ProjectiveLine.affineParam_eq, fixedLeadingProjMap_mk]
  refine Projectivization.mk_eq_mk_of_eq ?_
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [fixedLeadingProjVector]
  · intro j
    simp [fixedLeadingProjVector, fixedLeadingPolyEval]

/-- The local homogeneous lift of `fixedLeadingProjMap` in the coordinate `z = 1 / T` near
infinity. -/
def fixedLeadingNearInfVec {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (z : ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons (z ^ d) fun j ↦ x j + ∑ i : Fin d, a (i, j) * z ^ (d - i.val)

theorem fixedLeadingNearInfVec_zero {n d : ℕ} (hd : 1 ≤ d) (x : Fin n → ℂ)
    (a : Fin d × Fin n → ℂ) :
    fixedLeadingNearInfVec d x a 0 = Fin.cons 0 x := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [fixedLeadingNearInfVec, zero_pow (by omega : d ≠ 0)]
  · intro j
    have hsum : ∑ i : Fin d, a (i, j) * (0 : ℂ) ^ (d - i.val) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [zero_pow (by omega : d - i.val ≠ 0)]
    simp [fixedLeadingNearInfVec, hsum]

theorem fixedLeadingNearInfVec_ne_zero {n : ℕ} (d : ℕ) {x : Fin n → ℂ}
    (hx : x ≠ 0) (a : Fin d × Fin n → ℂ) (z : ℂ) :
    fixedLeadingNearInfVec d x a z ≠ 0 := by
  by_cases hz : z = 0
  · subst hz
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Matrix.cons_ne_zero_iff.2 (Or.inl (by simp))
    · rw [fixedLeadingNearInfVec_zero hd]
      exact Matrix.cons_ne_zero_iff.2 (Or.inr hx)
  · exact Matrix.cons_ne_zero_iff.2 (Or.inl (pow_ne_zero d hz))

theorem fixedLeadingProjMap_affineParam_zero {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) (z : ℂ) :
    fixedLeadingProjMap d hx a (ProjectiveLine.affineParam 0 z) =
      Projectivization.mk ℂ (fixedLeadingNearInfVec d x a z)
        (fixedLeadingNearInfVec_ne_zero d hx a z) := by
  rw [ProjectiveLine.affineParam_eq, fixedLeadingProjMap_mk]
  refine Projectivization.mk_eq_mk_of_eq ?_
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [fixedLeadingProjVector, fixedLeadingNearInfVec]
  · intro j
    simp [fixedLeadingProjVector, fixedLeadingNearInfVec]

@[simp]
theorem fixedLeadingProjMap_affineParam_zero_zero {n d : ℕ} (hd : 1 ≤ d) {x : Fin n → ℂ}
    (hx : x ≠ 0) (a : Fin d × Fin n → ℂ) :
    fixedLeadingProjMap d hx a (ProjectiveLine.affineParam 0 0) =
      Projectivization.mk ℂ (Fin.cons (α := fun _ ↦ ℂ) 0 x)
        (by simpa [Matrix.vecCons] using Matrix.cons_ne_zero_iff.2 (Or.inr hx)) := by
  rw [fixedLeadingProjMap_affineParam_zero]
  exact Projectivization.mk_eq_mk_of_eq (fixedLeadingNearInfVec_zero hd x a)

/-- Joint continuity of `fixedLeadingProjMap` in the coefficients `a` and projective point `p`. -/
@[fun_prop]
theorem continuous_fixedLeadingProjMap {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0) :
    Continuous fun q : (Fin d × Fin n → ℂ) × Projectivization ℂ (Fin 2 → ℂ) ↦
      fixedLeadingProjMap d hx q.1 q.2 := by
  have hq : IsOpenQuotientMap
      (Prod.map id (Projectivization.mk' ℂ) :
        (Fin d × Fin n → ℂ) × {u : Fin 2 → ℂ // u ≠ 0} →
          (Fin d × Fin n → ℂ) × Projectivization ℂ (Fin 2 → ℂ)) :=
    IsOpenQuotientMap.id.prodMap Projectivization.isOpenQuotientMap_mk'
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have hvec : Continuous fun p : (Fin d × Fin n → ℂ) × {u : Fin 2 → ℂ // u ≠ 0} ↦
      fixedLeadingProjVector d x p.1 p.2.val := by
    refine continuous_pi fun k ↦ ?_
    refine Fin.cases ?_ ?_ k
    · exact (((continuous_apply 1).comp continuous_subtypeVal).comp continuous_snd).pow d
    · intro j
      simp only [fixedLeadingProjVector, Fin.cons_succ]
      refine Continuous.add ?_ ?_
      · exact continuous_const.mul
          ((((continuous_apply 0).comp continuous_subtypeVal).comp continuous_snd).pow d)
      · refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
        refine Continuous.mul ?_ ?_
        · refine Continuous.mul ?_ ?_
          · exact (continuous_apply (i, j)).comp continuous_fst
          · exact (((continuous_apply 0).comp continuous_subtypeVal).comp continuous_snd).pow
              i.val
        · exact (((continuous_apply 1).comp continuous_subtypeVal).comp continuous_snd).pow
            (d - i.val)
  refine (Projectivization.continuous_mk hvec fun p ↦
    fixedLeadingProjVector_ne_zero d hx p.1 p.2.property).congr fun p ↦ ?_
  simp [Projectivization.mk'_eq_mk]

/-- Every polynomial map with fixed leading vector satisfies `PrescribedGerm`. -/
theorem prescribedGerm_fixedLeadingProjMap {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) (a : Fin d × Fin n → ℂ)
    (hY : ∀ p, fixedLeadingProjMap d hx a p ∈ Y) :
    PrescribedGerm Y d x
      ⟨fun p ↦ ⟨fixedLeadingProjMap d hx a p, hY p⟩,
        ((continuous_fixedLeadingProjMap d hx).comp
          (Continuous.prodMk continuous_const continuous_id)).subtype_mk hY⟩ := by
  refine ⟨fun T ↦ ?_, ?_⟩
  · have hmem : fixedLeadingProjMap d hx a (ProjectiveLine.affineParam 1 T) ∈
        Projectivization.affineOpen 0 := by
      rw [fixedLeadingProjMap_affineParam_one, Projectivization.mk_mem_affineOpen_iff]
      simp
    exact (Projectivization.mem_affineOpen_iff 0 _).1 hmem
  · refine ⟨fixedLeadingNearInfVec d x a, ?_, ?_, ?_⟩
    · refine Eventually.of_forall fun z ↦
        ⟨fixedLeadingNearInfVec_ne_zero d hx a z,
          (fixedLeadingProjMap_affineParam_zero d hx a z).symm⟩
    · intro j
      simp only [fixedLeadingNearInfVec, Fin.cons_succ, add_sub_cancel_left]
      refine IsBigO.fun_sum fun i _ ↦ ?_
      have hk : (fun z : ℂ ↦ ‖z‖ ^ (d - i.val)) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 1 :=
        Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℂ) (by omega : 1 ≤ d - i.val)
      have hpow : (fun z : ℂ ↦ z ^ (d - i.val)) =O[𝓝[≠] (0 : ℂ)] fun z ↦ z := by
        have hk' := hk.mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
        simp only [← norm_pow, pow_one] at hk'
        exact Asymptotics.isBigO_norm_right.1 (Asymptotics.isBigO_norm_left.1 hk')
      simpa [mul_assoc] using (Asymptotics.isBigO_const_mul_self (a (i, j))
        (fun z : ℂ ↦ z ^ (d - i.val)) (𝓝[≠] (0 : ℂ))).trans hpow
    · simpa [fixedLeadingNearInfVec] using
        (Asymptotics.isBigO_zero (fun z : ℂ ↦ z ^ (d + 1)) (𝓝[≠] (0 : ℂ)))

/-- The continuous polynomial-map inclusion into `Hco Y d x` on the locus of coefficient tuples
whose projective map lands in `Y`. -/
noncomputable def fixedLeadingPolyInclusion {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) :
    C({a : Fin d × Fin n → ℂ // ∀ p, fixedLeadingProjMap d hx a p ∈ Y}, Hco Y d x) :=
  Hco.continuousMapOfCurry
    (fun a p ↦ ⟨fixedLeadingProjMap d hx a.val p, a.property p⟩)
    (((continuous_fixedLeadingProjMap d hx).comp
      (continuous_subtypeVal.prodMap continuous_id)).subtype_mk
        fun (q : {a : Fin d × Fin n → ℂ // ∀ p, fixedLeadingProjMap d hx a p ∈ Y} ×
          Projectivization ℂ (Fin 2 → ℂ)) ↦ q.1.property q.2)
    (fun a ↦ prescribedGerm_fixedLeadingProjMap d hx Y a.val a.property)

@[simp]
theorem fixedLeadingPolyInclusion_apply {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))
    (a : {a : Fin d × Fin n → ℂ // ∀ p, fixedLeadingProjMap d hx a p ∈ Y})
    (p : Projectivization ℂ (Fin 2 → ℂ)) :
    ((fixedLeadingPolyInclusion d hx Y a).val p : Projectivization ℂ (Fin (n + 1) → ℂ)) =
      fixedLeadingProjMap d hx a.val p :=
  (rfl)

end TauCeti
