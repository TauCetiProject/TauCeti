/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Product
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence
public import TauCeti.LinearAlgebra.Matrix.ScalarFactorLift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Divided lattices at split places

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`), `w : σ → HeightOneSpectrum (𝓞 E)` a family of finite places
and `ϖ i` an integral element of the completion `E_{wᵢ}`, typically a uniformiser. A point
`γ ∈ G_f` is a **divided lattice** for `ϖ` at the places `w`
(`TauCeti.finiteAdelicUnitaryGroup.IsDividedLattice`) when it is supported on the places
`wᵢ` and their conjugates, and at each `wᵢ` both `γ_{wᵢ}` and
`ϖ i • γ_{wᵢ}⁻¹` are integral. Equivalently, the lattice `γ_{wᵢ} 𝒪_{wᵢ}ⁿ` lies between
`ϖ i • 𝒪_{wᵢ}ⁿ` and `𝒪_{wᵢ}ⁿ`.

Conjugation by a divided lattice divides congruences by `ϖ`: if `k ∈ K₀` and `k_{wᵢ} ≡ 1` modulo
`ϖ i ^ 2` at each `wᵢ`, then `γ⁻¹ k γ ∈ K₀` and `(γ⁻¹ k γ)_{wᵢ} ≡ 1` modulo `ϖ i`. At the places
pairwise distinct and pairwise non-conjugate, every family of integral matrices `Cᵢ` with
`Cᵢ Gᵢ = ϖ i • 1` for integral `Gᵢ` and `ϖ i ≠ 0` gives a divided lattice with
`ϖ i • γ_{wᵢ}⁻¹ = Gᵢ`, the point of `G_f` with components `Cᵢ` at the `wᵢ`
(`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces`). Since `𝒪_{wᵢ}` is local, it is enough that
`Cᵢ Gᵢ ≡ ϖ i • 1` modulo `ϖ i ^ 2` (`Matrix.exists_mul_eq_smul_one_and_map_eq`): then
`ϖ i • γ_{wᵢ}⁻¹ ≡ Gᵢ` modulo `ϖ i ^ 2`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.IsDividedLattice w ϖ γ`: `γ` is supported on the places `wᵢ`
  and their conjugates, and `γ_{wᵢ}` and `ϖ i • γ_{wᵢ}⁻¹` are integral.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.isDividedLattice_ofSplitPlaces_iff`: the point with components
  `gᵢ` at pairwise distinct, pairwise non-conjugate places `wᵢ` is a divided lattice exactly when
  every `gᵢ` and every `ϖ i • gᵢ⁻¹` is integral.
* `TauCeti.finiteAdelicUnitaryGroup.exists_isDividedLattice_smul_proj_inv_eq`: integral `Cᵢ`, `Gᵢ`
  with `Cᵢ Gᵢ = ϖ i • 1` and `ϖ i ≠ 0` give a divided lattice `γ` with `ϖ i • γ_{wᵢ}⁻¹ = Gᵢ`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_isDividedLattice_smul_proj_inv_map_eq`: the same from
  `cᵢ gᵢ = ϖ i • 1` modulo `ϖ i ^ 2`, with `ϖ i • γ_{wᵢ}⁻¹ ≡ gᵢ` modulo `ϖ i ^ 2`.
* `TauCeti.finiteAdelicUnitaryGroup.IsDividedLattice.proj_conj_mem_subringCongruenceSubgroup`:
  if `k_{wᵢ} ≡ 1` modulo `ϖ i ^ 2` then `(γ⁻¹ k γ)_{wᵢ} ≡ 1` modulo `ϖ i`, in the sense of
  `TauCeti.subringCongruenceSubgroup`.
* `TauCeti.finiteAdelicUnitaryGroup.IsDividedLattice.conj_mem_integralAdelicUnitaryGroup`: for
  `k ∈ K₀` with `k_{wᵢ} ≡ 1` modulo `ϖ i ^ 2` at every `wᵢ`, `γ⁻¹ k γ ∈ K₀`.

## Attribution

Adapted from `New.Rows.DividedLattice`, `New.Rows.DividedLattice.reduceAt_conj_eq_one`,
`New.Rows.DividedLattice.exists_reducedInverse_eq` and
`New.Rows.DividedLattice.isIntMatrix_star_genIdele_smul_point` in
`src/New/OneLift/ComparisonOperator/GluedLattices.lean` of the community Riemann hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`,
Apache 2.0, descending from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There `ϖ` is one idele generating the product of the chosen places of a descent pair and the
lattice is read through `ϖ γ⁻¹` over the integral finite adeles; here `ϖ` is any family of integral
local elements, and the conditions are stated place by place.
-/


public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
  (ϖ : ∀ i, (w i).adicCompletionIntegers E)

/-- A **divided lattice** for `ϖ` at the places `w`: a point `γ` of `G_f` supported on the places
`wᵢ` and their conjugates such that, at each `wᵢ`, the component `γ_{wᵢ}` and the matrix
`ϖ i • γ_{wᵢ}⁻¹` are integral. Equivalently `ϖ i • 𝒪ⁿ ⊆ γ_{wᵢ} 𝒪ⁿ ⊆ 𝒪ⁿ` at each `wᵢ`. -/
structure IsDividedLattice (γ : finiteAdelicUnitaryGroup E ι) : Prop where
  /-- `γ` is supported on the places `wᵢ` and their conjugates. -/
  mem_supportedOn : γ ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace})
  /-- The component `γ_{wᵢ}` is integral. -/
  proj_mem (i : σ) : (proj E ι (w i) γ : Matrix ι ι ((w i).adicCompletion E)) ∈
    ((w i).adicCompletionIntegers E).toSubring.matrix
  /-- The matrix `ϖ i • γ_{wᵢ}⁻¹` is integral. -/
  smul_proj_inv_mem (i : σ) : (ϖ i : (w i).adicCompletion E) •
    (((proj E ι (w i) γ)⁻¹ : GL ι ((w i).adicCompletion E)) : Matrix ι ι _) ∈
      ((w i).adicCompletionIntegers E).toSubring.matrix

variable {w ϖ}

section SplitPlaces

variable (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)
include hw hconj

/-- At pairwise distinct, pairwise non-conjugate places `wᵢ`, the point of `G_f` with components
`gᵢ` at the `wᵢ` is a divided lattice for `ϖ` exactly when every `gᵢ` and every `ϖ i • gᵢ⁻¹` is
integral. -/
theorem isDividedLattice_ofSplitPlaces_iff [Fintype σ] {g : ∀ i, GL ι ((w i).adicCompletion E)} :
    IsDividedLattice w ϖ (ofSplitPlaces E ι hw hconj g) ↔ ∀ i,
      (g i : Matrix ι ι _) ∈ ((w i).adicCompletionIntegers E).toSubring.matrix ∧
        (ϖ i : (w i).adicCompletion E) • (((g i)⁻¹ : GL ι _) : Matrix ι ι _) ∈
          ((w i).adicCompletionIntegers E).toSubring.matrix := by
  refine ⟨fun h i ↦ by simpa using And.intro (h.proj_mem i) (h.smul_proj_inv_mem i), fun h ↦
    ⟨ofSplitPlaces_mem_supportedOn hw hconj g, fun i ↦ by simpa using (h i).1,
      fun i ↦ by simpa using (h i).2⟩⟩

/-- **Existence of divided lattices.** At pairwise distinct, pairwise non-conjugate places `wᵢ`,
let `ϖ i ≠ 0` and let `Cᵢ`, `Gᵢ` be integral matrices with `Cᵢ Gᵢ = ϖ i • 1`. Then some divided
lattice `γ` for `ϖ` at the `wᵢ` has `ϖ i • γ_{wᵢ}⁻¹ = Gᵢ` at every `wᵢ`. -/
theorem exists_isDividedLattice_smul_proj_inv_eq [Finite σ] (hϖ : ∀ i, ϖ i ≠ 0)
    (C G : ∀ i, Matrix ι ι ((w i).adicCompletionIntegers E)) (hCG : ∀ i, C i * G i = ϖ i • 1) :
    ∃ γ : finiteAdelicUnitaryGroup E ι, IsDividedLattice w ϖ γ ∧ ∀ i,
      (ϖ i : (w i).adicCompletion E) •
          (((proj E ι (w i) γ)⁻¹ : GL ι ((w i).adicCompletion E)) : Matrix ι ι _) =
        (G i).map ((w i).adicCompletionIntegers E).subtype := by
  have := Fintype.ofFinite σ
  have hϖ' (i : σ) : (ϖ i : (w i).adicCompletion E) ≠ 0 := by exact_mod_cast hϖ i
  -- The component at `wᵢ` is `Cᵢ`, with inverse `(ϖ i)⁻¹ • Gᵢ`.
  have h_inv (i : σ) : (C i).map ((w i).adicCompletionIntegers E).subtype *
      ((ϖ i : (w i).adicCompletion E)⁻¹ • (G i).map ((w i).adicCompletionIntegers E).subtype) =
        1 := by
    rw [Matrix.mul_smul, ← Matrix.map_mul, hCG i, Matrix.map_smul' _ _ _ (map_mul _),
      Matrix.map_one _ (map_zero _) (map_one _), smul_smul, ValuationSubring.coe_subtype,
      inv_mul_cancel₀ (hϖ' i), one_smul]
  let g (i : σ) : GL ι ((w i).adicCompletion E) :=
    ⟨_, _, h_inv i, mul_eq_one_comm.1 (h_inv i)⟩
  have h_smul_inv (i : σ) : (ϖ i : (w i).adicCompletion E) •
      (((g i)⁻¹ : GL ι ((w i).adicCompletion E)) : Matrix ι ι _) =
        (G i).map ((w i).adicCompletionIntegers E).subtype := by
    simp only [g, Units.inv_mk, smul_smul, mul_inv_cancel₀ (hϖ' i), one_smul]
  refine ⟨ofSplitPlaces E ι hw hconj g, (isDividedLattice_ofSplitPlaces_iff hw hconj).2 fun i ↦
    ⟨Subring.mem_matrix.2 fun a b ↦ by simp [g], ?_⟩,
      fun i ↦ by rw [proj_ofSplitPlaces, h_smul_inv]⟩
  rw [h_smul_inv]
  exact Subring.mem_matrix.2 fun a b ↦ (G i a b).property

/-- **Divided lattices from residues modulo `ϖ ^ 2`.** At pairwise distinct, pairwise
non-conjugate places `wᵢ`, let `ϖ i ≠ 0` and let `cᵢ`, `gᵢ` be matrices over `𝒪_{wᵢ} ⧸ (ϖ i ^ 2)`
with `cᵢ gᵢ = ϖ i • 1`. Then some divided lattice `γ` for `ϖ` at the `wᵢ` has `ϖ i • γ_{wᵢ}⁻¹ ≡ gᵢ`
modulo `ϖ i ^ 2` at every `wᵢ`. -/
theorem exists_isDividedLattice_smul_proj_inv_map_eq [Finite σ] (hϖ : ∀ i, ϖ i ≠ 0)
    (c g : ∀ i, Matrix ι ι ((w i).adicCompletionIntegers E ⧸ Ideal.span {ϖ i ^ 2}))
    (hcg : ∀ i, c i * g i = Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2}) (ϖ i) • 1) :
    ∃ γ : finiteAdelicUnitaryGroup E ι, IsDividedLattice w ϖ γ ∧ ∀ i,
      ∃ G : Matrix ι ι ((w i).adicCompletionIntegers E),
        G.map ((w i).adicCompletionIntegers E).subtype = (ϖ i : (w i).adicCompletion E) •
          (((proj E ι (w i) γ)⁻¹ : GL ι ((w i).adicCompletion E)) : Matrix ι ι _) ∧
        G.map (Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2})) = g i := by
  -- Lift each `cᵢ gᵢ = ϖ i • 1` to an exact factorization over `𝒪_{wᵢ}`.
  choose C G hCG hG using fun i ↦ Matrix.exists_mul_eq_smul_one_and_map_eq (hcg i)
  obtain ⟨γ, hγ, hγG⟩ := exists_isDividedLattice_smul_proj_inv_eq hw hconj hϖ C G hCG
  exact ⟨γ, hγ, fun i ↦ ⟨G i, (hγG i).symm, hG i⟩⟩

end SplitPlaces

namespace IsDividedLattice

variable {γ : finiteAdelicUnitaryGroup E ι}

/-- **Conjugation by a divided lattice at a place.** If `γ` is a divided lattice for `ϖ`, with
`ϖ i ≠ 0`, and `k` is a point of `G_f` with `k_{wᵢ} ≡ 1` modulo `ϖ i ^ 2`, then
`(γ⁻¹ k γ)_{wᵢ} ≡ 1` modulo `ϖ i`. -/
theorem proj_conj_mem_subringCongruenceSubgroup (hγ : IsDividedLattice w ϖ γ) {i : σ}
    (hϖ : ϖ i ≠ 0) {k : finiteAdelicUnitaryGroup E ι}
    (hk : proj E ι (w i) k ∈ subringCongruenceSubgroup ι
      ((w i).adicCompletionIntegers E).toSubring ((ϖ i : (w i).adicCompletion E)⁻¹ ^ 2)) :
    proj E ι (w i) (γ⁻¹ * k * γ) ∈ subringCongruenceSubgroup ι
      ((w i).adicCompletionIntegers E).toSubring (ϖ i : (w i).adicCompletion E)⁻¹ := by
  have hϖ' : (ϖ i : (w i).adicCompletion E) ≠ 0 := by exact_mod_cast hϖ
  rw [map_mul, map_mul, map_inv]
  simpa using inv_mul_mul_mem_subringCongruenceSubgroup (u := Units.mk0 _ hϖ') (hγ.proj_mem i)
    (hγ.smul_proj_inv_mem i) (x := proj E ι (w i) k) (by simpa using hk)

/-- **Conjugation by a divided lattice keeps `K₀` on deep congruences.** If `γ` is a divided
lattice for `ϖ`, with every `ϖ i ≠ 0`, and `k ∈ K₀` satisfies `k_{wᵢ} ≡ 1` modulo `ϖ i ^ 2` at
every `wᵢ`, then `γ⁻¹ k γ ∈ K₀`. -/
theorem conj_mem_integralAdelicUnitaryGroup (hγ : IsDividedLattice w ϖ γ) (hϖ : ∀ i, ϖ i ≠ 0)
    {k : finiteAdelicUnitaryGroup E ι} (hk₀ : k ∈ integralAdelicUnitaryGroup E ι)
    (hk : ∀ i, proj E ι (w i) k ∈ subringCongruenceSubgroup ι
      ((w i).adicCompletionIntegers E).toSubring ((ϖ i : (w i).adicCompletion E)⁻¹ ^ 2)) :
    γ⁻¹ * k * γ ∈ integralAdelicUnitaryGroup E ι := by
  rw [mem_integralAdelicUnitaryGroup_iff_forall_place] at hk₀ ⊢
  -- At `wᵢ`, the component of `γ⁻¹ k γ` lies in a congruence subgroup, so it is integral with
  -- integral inverse.
  have h_self (i : σ) : proj E ι (w i) (γ⁻¹ * k * γ) ∈
      (GeneralLinearGroup.map (n := ι) ((w i).adicCompletionIntegers E).subtype).range := by
    obtain ⟨h₁, h₂, -⟩ :=
      mem_subringCongruenceSubgroup.1 (hγ.proj_conj_mem_subringCongruenceSubgroup (hϖ i) (hk i))
    exact (GeneralLinearGroup.mem_range_map_subtype_iff _).2
      ⟨Subring.mem_matrix.1 h₁, Subring.mem_matrix.1 h₂⟩
  intro u
  by_cases hu : u ∈ ⋃ i, ({w i, (w i).conjPlace} : Set (HeightOneSpectrum (𝓞 E)))
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu
    rcases hi with rfl | rfl
    · exact h_self i
    · exact (proj_conjPlace_mem_range_iff _ _).2 (h_self i)
  · -- Away from the `wᵢ` and their conjugates, `γ_u = 1`.
    have hγu := mem_supportedOn_iff.1 hγ.mem_supportedOn u hu
    simpa [hγu] using hk₀ u

end IsDividedLattice

end TauCeti.finiteAdelicUnitaryGroup
