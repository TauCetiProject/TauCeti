/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
-- Non-public: pointwise translates of submodules by groups, orbit-stabilizer finiteness, and
-- membership rules for products of fractional ideals with `1`.
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Commensurability of the component groups `Γ₀(𝔫, 𝔞)`

Let `A` be a domain with fraction field `K` in which every nonzero ideal has finite index, such as
the ring of integers of a number field. For a nonzero fractional ideal `𝔞`, the column submodule
`A ⊕ 𝔞` of `K²` (`TauCeti.Gamma0Component.lattice 𝔞`) lies between `t (A ⊕ A)` and
`t⁻¹ (A ⊕ A)` for a nonzero `t ∈ A`. Any two such submodules `L` and `L'` have commensurable
stabilizers in `GL₂(K)`: the stabilizer of `L` carries `L'` to submodules lying between
`t³ (A ⊕ A)` and `t⁻³ (A ⊕ A)`, and there are only finitely many of these, since they correspond to
submodules of the finite module `(A ⧸ t⁶)²`. So the orbit of `L'` is finite, and the stabilizer of
`L'` has finite index in the stabilizer of `L`.

The stabilizer of `A ⊕ A` is the image of `GL₂(A)`
(`TauCeti.Gamma0Component.stabilizer_lattice_one`), and the component group `Γ₀(𝔫, 𝔞)` meets that
image in the stabilizer of the pair `A ⊕ 𝔞 ⊇ A ⊕ 𝔞𝔫`
(`TauCeti.Gamma0Component.stabilizer_lattice_inf_stabilizer_lattice_inf_range`). Hence for nonzero
`𝔫` and `𝔞` the group `Γ₀(𝔫, 𝔞)` is commensurable with the image of `GL₂(A)`, and any two
component groups are commensurable with each other. For an imaginary quadratic field this lets
properties of the Bianchi group `GL₂(𝓞_K)` that pass to commensurable groups, such as having
finitely many cusps (`TauCeti.Gamma0Component.finite_orbitRel_quotient`), hold for every component
group.

## Main results

* `TauCeti.Gamma0Component.commensurable_stabilizer_lattice`: for nonzero fractional ideals `𝔞`
  and `𝔟`, the stabilizers of `A ⊕ 𝔞` and `A ⊕ 𝔟` in `GL₂(K)` are commensurable.
* `TauCeti.Gamma0Component.commensurable_range_map`: for `𝔫 ≠ 0` and `𝔞 ≠ 0`, the component group
  `Γ₀(𝔫, 𝔞)` is commensurable with the image of `GL₂(A)` in `GL₂(K)`.
* `TauCeti.Gamma0Component.commensurable`: any two component groups `Γ₀(𝔫, 𝔞)` and `Γ₀(𝔪, 𝔟)`
  with nonzero levels and nonzero components are commensurable.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups acting on hyperbolic space*, Springer, 1998,
  Chapter 7, §2.
* J. Bygott, *Modular forms and modular symbols over imaginary quadratic fields*, PhD thesis,
  University of Exeter, 1998.
-/

public section

open Matrix FractionalIdeal MulAction
open scoped Pointwise nonZeroDivisors

namespace TauCeti.Gamma0Component

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsDomain A] [IsFractionRing A K]

/-! ### Submodules of `K²` near `A ⊕ A` -/

omit [IsDomain A] [IsFractionRing A K] in
/-- A vector of `A ⊕ A` is the image of a vector of `A²`. -/
private theorem exists_map_eq_of_mem_lattice_one {v : Fin 2 → K}
    (hv : v ∈ lattice (1 : FractionalIdeal A⁰ K)) : ∃ w : Fin 2 → A, (algebraMap A K ∘ w) = v := by
  rw [mem_lattice, mem_one_iff, mem_one_iff] at hv
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hv
  exact ⟨![a, b], funext fun i ↦ by fin_cases i <;> simp [ha, hb]⟩

/-- For `t = s ∈ A`, a vector `t w` with `w ∈ A²` lies in `t • (A ⊕ A)`. -/
private theorem algebraMap_comp_mem_smul_lattice_one {s : A} {t : Kˣ}
    (ht : (t : K) = algebraMap A K s) (w : Fin 2 → A) :
    algebraMap A K ∘ (s • w) ∈ t • lattice (1 : FractionalIdeal A⁰ K) := by
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨algebraMap A K ∘ w, ?_, ?_⟩
  · simp [mem_lattice, mem_one_iff]
  · ext i
    simp [Units.smul_def, ht]

/-- A nonzero fractional ideal `𝔞` contains a nonzero element `s` of `A` with `s 𝔞 ⊆ A`. -/
private theorem exists_algebraMap_mem_inv {𝔞 : FractionalIdeal A⁰ K} (h𝔞 : 𝔞 ≠ 0) :
    ∃ s : A, s ≠ 0 ∧ algebraMap A K s ∈ 𝔞 ∧ algebraMap A K s ∈ 𝔞⁻¹ := by
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_mem_isInteger h𝔞
  obtain ⟨d, hd, hdint⟩ := 𝔞.isFractional
  refine ⟨d * a, mul_ne_zero (nonZeroDivisors.ne_zero hd) ha0, ?_, (mem_inv_iff h𝔞).mpr ?_⟩
  · rw [map_mul]
    exact mul_mem_of_mem_one_left (coe_mem_one _ _) ha
  · intro y hy
    obtain ⟨b, hb⟩ := hdint y hy
    rw [map_mul, mul_right_comm, ← Algebra.smul_def, ← hb, ← map_mul]
    exact coe_mem_one _ _

omit [IsDomain A] [IsFractionRing A K] in
/-- For `t = s ∈ A` with `s ∈ 𝔞`, the translate `t (A ⊕ A)` lies in `A ⊕ 𝔞`. -/
private theorem smul_lattice_one_le {𝔞 : FractionalIdeal A⁰ K} {s : A} {t : Kˣ}
    (ht : (t : K) = algebraMap A K s) (hs : algebraMap A K s ∈ 𝔞) : t • lattice 1 ≤ lattice 𝔞 := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  rw [mem_lattice] at hw ⊢
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, ht]
  exact ⟨mul_mem_of_mem_one_left (coe_mem_one _ _) hw.1, mul_mem_of_mem_one_right hs hw.2⟩

/-- For `t = s ∈ A` with `s 𝔞 ⊆ A`, the translate `t (A ⊕ 𝔞)` lies in `A ⊕ A`. -/
private theorem smul_lattice_le_lattice_one {𝔞 : FractionalIdeal A⁰ K} (h𝔞 : 𝔞 ≠ 0) {s : A}
    {t : Kˣ} (ht : (t : K) = algebraMap A K s) (hs : algebraMap A K s ∈ 𝔞⁻¹) :
    t • lattice 𝔞 ≤ lattice 1 := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  rw [mem_lattice] at hw ⊢
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, ht]
  exact ⟨mul_mem_of_mem_one_left (coe_mem_one _ _) hw.1, (mem_inv_iff h𝔞).mp hs _ hw.2⟩

variable [Ring.HasFiniteQuotients A]

/-- Over a ring with finite quotients, only finitely many `A`-submodules of `K²` lie between
`s (A ⊕ A)` and `A ⊕ A`, for `s ≠ 0`. -/
private theorem finite_Icc_smul_lattice_one {s : A} (hs : s ≠ 0) {t : Kˣ}
    (ht : (t : K) = algebraMap A K s) :
    (Set.Icc (t • lattice (1 : FractionalIdeal A⁰ K)) (lattice 1)).Finite := by
  have : Finite (A ⧸ Ideal.span {s}) := Ring.HasFiniteQuotients.finiteQuotient (by simpa using hs)
  -- A submodule `P` in the interval is recovered from the reduction modulo `s` of its
  -- integral vectors.
  set f : Submodule A (Fin 2 → K) → Set (Fin 2 → A ⧸ Ideal.span {s}) :=
    fun P ↦ (fun w i ↦ Ideal.Quotient.mk _ (w i)) '' ((algebraMap A K ∘ ·) ⁻¹' P)
  have hle {P Q : Submodule A (Fin 2 → K)} (hP : P ∈ Set.Icc (t • lattice 1) (lattice 1))
      (hQ : Q ∈ Set.Icc (t • lattice 1) (lattice 1)) (h : f P ⊆ f Q) : P ≤ Q := by
    intro v hv
    obtain ⟨w, rfl⟩ := exists_map_eq_of_mem_lattice_one (hP.2 hv)
    obtain ⟨w', hw'Q, hw'⟩ := h ⟨w, hv, rfl⟩
    -- `w - w'` is divisible by `s`.
    have hdiv : ∀ i, ∃ c : A, w i - w' i = s * c := fun i ↦ by
      have := congrFun hw' i
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp this)
      exact ⟨-c, by linear_combination hc⟩
    choose c hc using hdiv
    have hsub : algebraMap A K ∘ w = algebraMap A K ∘ w' + algebraMap A K ∘ (s • c) := by
      ext i
      simp [← hc]
    rw [hsub]
    exact add_mem hw'Q (hQ.1 (algebraMap_comp_mem_smul_lattice_one ht c))
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) fun P hP Q hQ h ↦ ?_
  exact le_antisymm (hle hP hQ h.le) (hle hQ hP h.ge)

/-- **Finiteness of orbits.** If `L` and `L'` both lie between `t (A ⊕ A)` and `t⁻¹ (A ⊕ A)` for
`t = s ∈ A` nonzero, the stabilizer of `L` moves `L'` to only finitely many submodules. -/
private theorem finite_orbit_stabilizer {L L' : Submodule A (Fin 2 → K)} {s : A} (hs : s ≠ 0)
    {t : Kˣ} (ht : (t : K) = algebraMap A K s) (h₁ : t • lattice 1 ≤ L) (h₂ : t • L ≤ lattice 1)
    (h₃ : t • lattice 1 ≤ L') (h₄ : t • L' ≤ lattice 1) :
    (orbit (stabilizer (GL (Fin 2) K) L) L').Finite := by
  -- `N ↦ t³ N` embeds the orbit into the finite interval `[t⁶ (A ⊕ A), A ⊕ A]`.
  refine Set.Finite.of_finite_image (f := (t ^ 3 • ·))
    ((finite_Icc_smul_lattice_one (pow_ne_zero 6 hs) (t := t ^ 6) (by simp [ht])).subset ?_)
    (MulAction.injective (t ^ 3)).injOn
  rintro _ ⟨_, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
  have hg : g • L = L := hg
  have hL : t ^ 2 • L ≤ L' := by
    rw [pow_two, mul_smul]
    exact (Submodule.pointwise_smul_le_pointwise_smul_iff.mpr h₂).trans h₃
  have hL' : t ^ 2 • L' ≤ L := by
    rw [pow_two, mul_smul]
    exact (Submodule.pointwise_smul_le_pointwise_smul_iff.mpr h₄).trans h₁
  simp only [Subgroup.mk_smul]
  constructor
  · -- `t⁶ (A ⊕ A) = t³ t² t (A ⊕ A) ≤ t³ t² L = t³ g t² L ≤ t³ g L'`
    rw [show t ^ 6 = t ^ 3 * t ^ 3 by rw [← pow_add], mul_smul]
    refine Submodule.pointwise_smul_le_pointwise_smul_iff.mpr ?_
    rw [pow_succ, mul_smul]
    refine (Submodule.pointwise_smul_le_pointwise_smul_iff.mpr h₁).trans ?_
    rw [← hg, smul_comm]
    exact Submodule.pointwise_smul_le_pointwise_smul_iff.mpr hL
  · -- `t³ g L' = t g t² L' ≤ t g L = t L ≤ A ⊕ A`
    rw [pow_succ', mul_smul, smul_comm (t ^ 2)]
    refine (Submodule.pointwise_smul_le_pointwise_smul_iff.mpr ?_).trans h₂
    exact hg ▸ Submodule.pointwise_smul_le_pointwise_smul_iff.mpr hL'

/-- If `L` and `L'` lie between `t (A ⊕ A)` and `t⁻¹ (A ⊕ A)` for `t = s ∈ A` nonzero, the
stabilizer of `L'` has finite index in the stabilizer of `L`. -/
private theorem isFiniteRelIndex_stabilizer {L L' : Submodule A (Fin 2 → K)} {s : A} (hs : s ≠ 0)
    {t : Kˣ} (ht : (t : K) = algebraMap A K s) (h₁ : t • lattice 1 ≤ L) (h₂ : t • L ≤ lattice 1)
    (h₃ : t • lattice 1 ≤ L') (h₄ : t • L' ≤ lattice 1) :
    (stabilizer (GL (Fin 2) K) L').IsFiniteRelIndex (stabilizer (GL (Fin 2) K) L) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, stabilizer_subgroupOf]
  exact (finite_orbit_iff_finiteIndex_stabilizer L').mp (finite_orbit_stabilizer hs ht h₁ h₂ h₃ h₄)

/-! ### Commensurability -/

/-- **Stabilizers of the column submodules are commensurable**: for nonzero fractional ideals
`𝔞` and `𝔟`, the stabilizers of `A ⊕ 𝔞` and `A ⊕ 𝔟` in `GL₂(K)` are commensurable. -/
theorem commensurable_stabilizer_lattice {𝔞 𝔟 : FractionalIdeal A⁰ K} (h𝔞 : 𝔞 ≠ 0)
    (h𝔟 : 𝔟 ≠ 0) :
    (stabilizer (GL (Fin 2) K) (lattice 𝔞)).Commensurable
      (stabilizer (GL (Fin 2) K) (lattice 𝔟)) := by
  obtain ⟨a, ha0, ha, ha'⟩ := exists_algebraMap_mem_inv h𝔞
  obtain ⟨b, hb0, hb, hb'⟩ := exists_algebraMap_mem_inv h𝔟
  -- A single scalar `t = a b` brings both submodules close to `A ⊕ A`.
  have hab : algebraMap A K (a * b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mul_ne_zero ha0 hb0)
  set t : Kˣ := Units.mk0 _ hab
  have ht : (t : K) = algebraMap A K (a * b) := rfl
  have hmem {𝔠 : FractionalIdeal A⁰ K} {x y : A} (hx : algebraMap A K x ∈ 𝔠) :
      algebraMap A K (x * y) ∈ 𝔠 ∧ algebraMap A K (y * x) ∈ 𝔠 := by
    rw [map_mul, map_mul]
    exact ⟨mul_mem_of_mem_one_right hx (coe_mem_one _ _),
      mul_mem_of_mem_one_left (coe_mem_one _ _) hx⟩
  have h𝔞₁ := smul_lattice_one_le ht (hmem ha).1
  have h𝔞₂ := smul_lattice_le_lattice_one h𝔞 ht (hmem ha').1
  have h𝔟₁ := smul_lattice_one_le ht (hmem hb).2
  have h𝔟₂ := smul_lattice_le_lattice_one h𝔟 ht (hmem hb').2
  have hs := mul_ne_zero ha0 hb0
  exact ⟨isFiniteRelIndex_stabilizer hs ht h𝔟₁ h𝔟₂ h𝔞₁ h𝔞₂,
    isFiniteRelIndex_stabilizer hs ht h𝔞₁ h𝔞₂ h𝔟₁ h𝔟₂⟩

/-- **`Γ₀(𝔫, 𝔞)` is commensurable with `GL₂(A)`**: for a nonzero level `𝔫` and a nonzero
fractional ideal `𝔞`, the component group `Γ₀(𝔫, 𝔞)` meets the image of `GL₂(A)` in `GL₂(K)` in a
subgroup of finite index in both. -/
theorem commensurable_range_map {𝔫 : Ideal A} (h𝔫 : 𝔫 ≠ ⊥) {𝔞 : FractionalIdeal A⁰ K}
    (h𝔞 : 𝔞 ≠ 0) :
    (Gamma0Component 𝔫 𝔞).Commensurable (GeneralLinearGroup.map (algebraMap A K)).range := by
  have h𝔞𝔫 : (𝔞 * 𝔫 : FractionalIdeal A⁰ K) ≠ 0 := mul_ne_zero h𝔞 (coeIdeal_ne_zero.mpr h𝔫)
  have hL := commensurable_stabilizer_lattice h𝔞 (one_ne_zero (α := FractionalIdeal A⁰ K))
  have hM := commensurable_stabilizer_lattice h𝔞𝔫 (one_ne_zero (α := FractionalIdeal A⁰ K))
  rw [stabilizer_lattice_one] at hL hM
  have hLM := (hL.inf_left hM).1
  refine ⟨?_, ?_⟩
  · -- `Γ₀(𝔫, 𝔞) ∩ GL₂(A)` is the stabilizer of the pair inside `GL₂(A)`.
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, ← Subgroup.inf_relIndex_right,
      ← stabilizer_lattice_inf_stabilizer_lattice_inf_range 𝔫 h𝔞, Subgroup.inf_relIndex_right]
    exact Subgroup.relIndex_ne_zero
  · -- `Γ₀(𝔫, 𝔞)` lies in the stabilizer of `A ⊕ 𝔞`.
    have := hL.2
    exact Subgroup.isFiniteRelIndex_of_le_right _ (L := stabilizer (GL (Fin 2) K) (lattice 𝔞))
      fun γ hγ ↦ MulAction.mem_stabilizer_iff.mpr (smul_lattice hγ)

/-- **Any two component groups are commensurable**: `Γ₀(𝔫, 𝔞)` and `Γ₀(𝔪, 𝔟)` are commensurable
in `GL₂(K)` for nonzero levels `𝔫`, `𝔪` and nonzero fractional ideals `𝔞`, `𝔟`. -/
theorem commensurable {𝔫 𝔪 : Ideal A} (h𝔫 : 𝔫 ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥) {𝔞 𝔟 : FractionalIdeal A⁰ K}
    (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) :
    (Gamma0Component 𝔫 𝔞).Commensurable (Gamma0Component 𝔪 𝔟) :=
  (commensurable_range_map h𝔫 h𝔞).trans (commensurable_range_map h𝔪 h𝔟).symm

end TauCeti.Gamma0Component
