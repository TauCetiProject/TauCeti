/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PadicComponents
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Product
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence
public import TauCeti.LinearAlgebra.Matrix.ScalarFactorLift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Ultrametric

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

Conjugation by a divided lattice divides congruences by `ϖ`: with every `ϖ i ≠ 0`, if `k ∈ K₀` and
`k_{wᵢ} ≡ 1` modulo `ϖ i ^ 2` at each `wᵢ`, then `γ⁻¹ k γ ∈ K₀` and `(γ⁻¹ k γ)_{wᵢ} ≡ 1` modulo
`ϖ i`. At finitely many places, pairwise distinct and pairwise non-conjugate, every family of
integral matrices `Cᵢ` with `Cᵢ Gᵢ = ϖ i • 1` for integral `Gᵢ` and `ϖ i ≠ 0` gives a divided
lattice with `ϖ i • γ_{wᵢ}⁻¹ = Gᵢ`, the point of `G_f` with components `Cᵢ` at the `wᵢ`
(`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces`). Since `𝒪_{wᵢ}` is local, it is enough that
`Cᵢ Gᵢ ≡ ϖ i • 1` modulo `ϖ i ^ 2` (`Matrix.exists_mul_eq_smul_one_and_map_eq`): then
`ϖ i • γ_{wᵢ}⁻¹ ≡ Gᵢ` modulo `ϖ i ^ 2`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.IsDividedLattice w ϖ γ`: `γ` is supported on the places `wᵢ`
  and their conjugates, and `γ_{wᵢ}` and `ϖ i • γ_{wᵢ}⁻¹` are integral.
* `TauCeti.finiteAdelicUnitaryGroup.IsDividedLattice.scaledProjInv`: the integral matrix
  `ϖ i • γ_{wᵢ}⁻¹` over `𝒪_{wᵢ}` at `wᵢ`.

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
* `TauCeti.finiteAdelicUnitaryGroup.IsDividedLattice.norm_prodSchurMatrix_inv_submatrix_le_weylGauge`:
  the one-block `p`-adic Schur norm bound for a divided lattice whose `f`-columns outside `S` are
  killed by `ϖ i` modulo `ϖ i ^ 2` after an invertible change of columns.

## Attribution

Adapted from `New.Rows.DividedLattice`, `New.Rows.DividedLattice.reduceAt_conj_eq_one`,
`New.Rows.DividedLattice.exists_reducedInverse_eq`, and
`New.Rows.DividedLattice.isIntMatrix_star_genIdele_smul_point` in
`src/New/OneLift/ComparisonOperator/GluedLattices.lean`, and
`New.Rows.DividedSplitting.norm_schur_inv_cols_le_weylGauge` in
`src/New/OneLift/ComparisonOperator/GluedForms.lean`, of the community Riemann hypothesis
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
    rw [Matrix.mul_smul, Matrix.map_mul_eq_smul_one _ (hCG i), smul_smul]
    simp [hϖ' i]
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

/-- The integral matrix `ϖ i • γ_{wᵢ}⁻¹` over `𝒪_{wᵢ}` at the place `wᵢ`. -/
def scaledProjInv (hγ : IsDividedLattice w ϖ γ) (i : σ) :
    Matrix ι ι ((w i).adicCompletionIntegers E) :=
  Matrix.of fun a b ↦
    ⟨((ϖ i : (w i).adicCompletion E) • ((proj E ι (w i) γ)⁻¹).val) a b,
      Subring.mem_matrix.1 (hγ.smul_proj_inv_mem i) a b⟩

/-- Entrywise coercion of `scaledProjInv` recovers `ϖ i • γ_{wᵢ}⁻¹`. -/
@[simp]
theorem scaledProjInv_map (hγ : IsDividedLattice w ϖ γ) (i : σ) :
    (hγ.scaledProjInv i).map Subtype.val =
      (ϖ i : (w i).adicCompletion E) • ((proj E ι (w i) γ)⁻¹).val := by
  ext a b
  rfl

omit [IsCMField E] [Fintype ι] [DecidableEq ι] in
/-- Lift an invertible matrix modulo `ϖ i ^ 2` to `GL_l(𝒪_{wᵢ})`. -/
private theorem exists_lift_gl_mod_sq {l : ℕ} (i : σ)
    (K : GL (Fin l) ((w i).adicCompletionIntegers E ⧸ Ideal.span {ϖ i ^ 2})) :
    ∃ U : GL (Fin l) ((w i).adicCompletionIntegers E),
      GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2})) U = K := by
  by_cases htop : Ideal.span ({ϖ i ^ 2} : Set ((w i).adicCompletionIntegers E)) = ⊤
  · have : Subsingleton ((w i).adicCompletionIntegers E ⧸ Ideal.span {ϖ i ^ 2}) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact ⟨1, Subsingleton.elim _ _⟩
  · have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2})) := by
      refine ⟨fun x hx ↦ ?_⟩
      by_contra hnu
      obtain ⟨y, hy⟩ := hx.exists_right_inv
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 : 1 - x * y ∈ Ideal.span ({ϖ i ^ 2} : Set ((w i).adicCompletionIntegers E)) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hy, sub_self]
      have hm : 1 - x * y ∈ IsLocalRing.maximalIdeal ((w i).adicCompletionIntegers E) :=
        IsLocalRing.le_maximalIdeal htop h1
      have hxm : x * y ∈ IsLocalRing.maximalIdeal ((w i).adicCompletionIntegers E) :=
        Ideal.mul_mem_right y _ ((IsLocalRing.mem_maximalIdeal _).2 hnu)
      have h1m : (1 : (w i).adicCompletionIntegers E) ∈
          IsLocalRing.maximalIdeal ((w i).adicCompletionIntegers E) := by
        simpa using Ideal.add_mem _ hm hxm
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
    exact GeneralLinearGroup.map_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective K

/-- At `w i`, scaling the `S`-columns of `(γ⁻¹|_f * U i)` by `M ∈ (ϖ i)` yields an integral matrix
when `ϖ i` kills the columns outside `S` of `scaledProjInv i |_f * U i` modulo `ϖ i ^ 2`. -/
private theorem scaledCols_mem_at_place {n l : ℕ} {γ : finiteAdelicUnitaryGroup E (Fin n)}
    (hγ : IsDividedLattice w ϖ γ) (i : σ) (hϖ : ϖ i ≠ 0) {M : ℕ}
    (hM : (M : (w i).adicCompletionIntegers E) ∈ Ideal.span {ϖ i})
    {f : Fin l → Fin n} {S : Finset (Fin l)}
    {U : GL (Fin l) ((w i).adicCompletionIntegers E)}
    (hU : ∀ (a : Fin n) (b : Fin l), b ∉ S →
      Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2}) (ϖ i) *
        ((((hγ.scaledProjInv i).submatrix id f).map
          (Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2})) *
          (GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2})) U).val :
            Matrix (Fin n) (Fin l) _) a b) = 0)
    (a : Fin n) (b : Fin l) :
    (((proj E (Fin n) (w i) γ⁻¹).val.submatrix id f *
        (GeneralLinearGroup.map ((w i).adicCompletionIntegers E).subtype U).val :
          Matrix (Fin n) (Fin l) _) a b) *
        (if b ∈ S then (M : (w i).adicCompletion E) else 1) ∈ (w i).adicCompletionIntegers E := by
  have hGmul : (((hγ.scaledProjInv i).submatrix id f * U.val).map
        ((w i).adicCompletionIntegers E).subtype) a b =
      (ϖ i : (w i).adicCompletion E) *
        (((proj E (Fin n) (w i) γ⁻¹).val.submatrix id f *
          (GeneralLinearGroup.map ((w i).adicCompletionIntegers E).subtype U).val :
            Matrix (Fin n) (Fin l) _) a b) := by
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, map_sum,
      map_mul, scaledProjInv, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_inv,
      GeneralLinearGroup.val_map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  by_cases hb : b ∈ S
  · simp only [hb, ↓reduceIte]
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hM
    have hr' : (M : (w i).adicCompletion E) = (ϖ i : (w i).adicCompletion E) * r := by
      exact_mod_cast hr
    rw [hr', ← mul_assoc, mul_comm _ (ϖ i : (w i).adicCompletion E), ← hGmul]
    exact Subring.mul_mem _
      (((hγ.scaledProjInv i).submatrix id f * U.val) a b).property r.property
  · simp only [hb, ↓reduceIte, mul_one]
    have h0 := hU a b hb
    rw [GeneralLinearGroup.val_map_apply, ← Matrix.map_mul, Matrix.map_apply, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    obtain ⟨r, hr⟩ := h0
    have hdiv : ((hγ.scaledProjInv i).submatrix id f * U.val) a b = ϖ i * r :=
      mul_left_cancel₀ hϖ (by simpa only [sq, mul_assoc, mul_comm (ϖ i) r] using hr)
    have hvarpi' : (ϖ i : (w i).adicCompletion E) ≠ 0 := by exact_mod_cast hϖ
    have heq : (((proj E (Fin n) (w i) γ⁻¹).val.submatrix id f *
        (GeneralLinearGroup.map ((w i).adicCompletionIntegers E).subtype U).val :
          Matrix (Fin n) (Fin l) _) a b) = r :=
      mul_left_cancel₀ hvarpi' (by rw [← hGmul, Matrix.map_apply, hdiv]; simp)
    rw [heq]
    exact r.property

/-- At every finite place, scaling the `S`-columns of `γ⁻¹|_f * k` by `M` is integral. -/
private theorem scaledCols_mem_integralAdeles [Fintype σ]
    (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (hϖ : ∀ i, ϖ i ≠ 0) {n l : ℕ} {γ : finiteAdelicUnitaryGroup E (Fin n)}
    (hγ : IsDividedLattice w ϖ γ) {M : ℕ}
    (hM : ∀ i, (M : (w i).adicCompletionIntegers E) ∈ Ideal.span {ϖ i})
    {f : Fin l → Fin n} {S : Finset (Fin l)}
    {U : ∀ i, GL (Fin l) ((w i).adicCompletionIntegers E)}
    (hU : ∀ i (a : Fin n) (b : Fin l), b ∉ S →
      Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2}) (ϖ i) *
        ((((hγ.scaledProjInv i).submatrix id f).map
          (Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2})) *
          (GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2})) (U i)).val :
            Matrix (Fin n) (Fin l) _) a b) = 0)
    (a : Fin n) (b : Fin l) :
    let k : finiteAdelicUnitaryGroup E (Fin l) :=
      ofSplitPlaces E (Fin l) hw hconj fun i ↦
        GeneralLinearGroup.map ((w i).adicCompletionIntegers E).subtype (U i)
    ((γ⁻¹.val.val.submatrix id f * k.val.val : Matrix (Fin n) (Fin l) _) a b) *
      (if b ∈ S then (M : FiniteAdeleRing (𝓞 E) E) else 1) ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  intro k
  have hk_int : k ∈ integralAdelicUnitaryGroup E (Fin l) :=
    (ofSplitPlaces_mem_integralAdelicUnitaryGroup_iff hw hconj).2 fun i ↦ ⟨U i, rfl⟩
  rw [FiniteAdeleRing.mem_integralAdeles]
  intro u
  have hentry :
      (((γ⁻¹.val.val.submatrix id f * k.val.val : Matrix (Fin n) (Fin l) _) a b) *
        if b ∈ S then (M : FiniteAdeleRing (𝓞 E) E) else 1) u =
      (((proj E (Fin n) u γ⁻¹).val.submatrix id f * (proj E (Fin l) u k).val :
          Matrix (Fin n) (Fin l) _) a b) *
        if b ∈ S then (M : u.adicCompletion E) else 1 := by
    rw [proj_eq_map, proj_eq_map, GeneralLinearGroup.val_map_apply,
      GeneralLinearGroup.val_map_apply, Matrix.submatrix_map, ← Matrix.map_mul,
      Matrix.map_apply]
    simp only [← FiniteAdeleRing.proj_apply, map_mul]
    split_ifs <;> simp
  rw [hentry]
  by_cases hu : u ∈ ⋃ i, ({w i, (w i).conjPlace} : Set (HeightOneSpectrum (𝓞 E)))
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu
    rcases hi with rfl | rfl
    · simpa [k] using hγ.scaledCols_mem_at_place i (hϖ i) (hM i) (hU i) a b
    · have hγconj : (proj E (Fin n) (w i).conjPlace γ⁻¹).val ∈
          ((w i).conjPlace.adicCompletionIntegers E).toSubring.matrix := by
        rw [proj_conjPlace, GeneralLinearGroup.coe_inverseTranspose, map_inv, map_inv, inv_inv]
        refine Subring.mem_matrix.2 fun r c ↦ ?_
        rw [Matrix.transpose_apply, GeneralLinearGroup.val_map_apply, Matrix.map_apply]
        change _ ∈ (w i).conjPlace.adicCompletionIntegers E
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, RingHom.coe_coe,
          HeightOneSpectrum.valued_adicCompletionCongr]
        exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 E) E (w i)).1
          (Subring.mem_matrix.1 (hγ.proj_mem i) c r)
      obtain ⟨Uk, hUk⟩ := (mem_integralAdelicUnitaryGroup_iff_forall_place.1 hk_int) (w i).conjPlace
      refine Subring.mul_mem _ (Subring.sum_mem _ fun c _ ↦
        Subring.mul_mem _ (Subring.mem_matrix.1 hγconj a (f c)) ?_)
        (by split_ifs <;> simp [natCast_mem])
      rw [← hUk, GeneralLinearGroup.val_map_apply]
      exact (Uk.val c b).property
  · have hγu : proj E (Fin n) u γ = 1 := mem_supportedOn_iff.1 hγ.mem_supportedOn u hu
    have hku : proj E (Fin l) u k = 1 :=
      mem_supportedOn_iff.1 (ofSplitPlaces_mem_supportedOn hw hconj _) u hu
    rw [map_inv, hγu, inv_one, hku]
    simp only [Units.val_one, Matrix.mul_one, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    split_ifs <;> simp [natCast_mem]

/-- Factorization of the `f`-columns of `(g * γ)⁻¹` at an embedding `σ_emb τ` as `A * Δ * h'⁻¹`,
where `A` scales the `S`-columns of `γ⁻¹|_f * k` by `M`, `Δ` is diagonal (`M⁻¹` on `S`, `1`
elsewhere), and `h' = h * k`. -/
private theorem padicComponents_inv_submatrix_factor {n l : ℕ}
    {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {T : Type*} (σ_emb : T → E →+* F) (τ : T) {M : ℕ} [NeZero M]
    {g γ : finiteAdelicUnitaryGroup E (Fin n)} {h k : finiteAdelicUnitaryGroup E (Fin l)}
    {f : Fin l → Fin n} (S : Finset (Fin l))
    (h_cols : g⁻¹.val.val.submatrix id f =
      (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)).submatrix id f * h⁻¹.val.val) :
    ((padicComponents p σ_emb (g * γ)⁻¹ τ).val).submatrix id f =
      (Matrix.of fun a b ↦ (γ⁻¹.val.val.submatrix id f * k.val.val) a b *
          if b ∈ S then (M : FiniteAdeleRing (𝓞 E) E) else 1).map
        ((σ_emb τ).finiteAdeleRingExtension p) *
        diagonal (S.piecewise (fun _ ↦ (M : F)⁻¹) 1) *
        (padicComponents p σ_emb (h * k)⁻¹ τ).val := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  have hMne : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hh : h⁻¹.val = k.val * (h * k)⁻¹.val := by
    simp [_root_.mul_inv_rev, ← mul_assoc]
  have hinv_cols : (g * γ)⁻¹.val.val.submatrix id f =
      (γ⁻¹.val.val.submatrix id f * k.val.val) * (h * k)⁻¹.val.val := by
    have hsub : (γ⁻¹.val.val * g⁻¹.val.val).submatrix id f =
        γ⁻¹.val.val * g⁻¹.val.val.submatrix id f := rfl
    have hsub1 : γ⁻¹.val.val *
        (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)).submatrix id f =
        γ⁻¹.val.val.submatrix id f := by
      ext a b
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [_root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, hsub, h_cols,
      ← Matrix.mul_assoc, hsub1, hh, Units.val_mul, ← Matrix.mul_assoc]
  have hAD : (Matrix.of fun a b ↦ (γ⁻¹.val.val.submatrix id f * k.val.val) a b *
        if b ∈ S then (M : FiniteAdeleRing (𝓞 E) E) else 1).map
      ((σ_emb τ).finiteAdeleRingExtension p) *
      diagonal (S.piecewise (fun _ ↦ (M : F)⁻¹) 1) =
      (γ⁻¹.val.val.submatrix id f * k.val.val).map ((σ_emb τ).finiteAdeleRingExtension p) := by
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, map_mul,
      Finset.piecewise, Pi.one_apply]
    split_ifs with hb
    · simp [map_natCast, mul_assoc, mul_inv_cancel₀ hMne]
    · simp
  rw [padicComponents_apply, GeneralLinearGroup.val_map_apply, Matrix.submatrix_map,
    hinv_cols, Matrix.map_mul, ← hAD, padicComponents_apply, GeneralLinearGroup.val_map_apply]

/-- **One-block `p`-adic Schur bound for a divided lattice.** Let `γ` be a divided lattice for `ϖ`
at pairwise distinct, pairwise non-conjugate places `wᵢ` with `ϖ i ≠ 0`, and let `M ≠ 0` lie in
`(ϖ i)` at every `wᵢ`. Suppose that, at each `wᵢ`, after an invertible change of columns modulo
`ϖ i ^ 2`, the `f`-columns of `ϖ i • γ_{wᵢ}⁻¹` outside `S` are killed by `ϖ i` modulo `ϖ i ^ 2`.
If the `f`-columns of `g⁻¹` are those of `h⁻¹` placed along `f`, then the multi-place Schur matrix
of the `f`-columns of `(g * γ)⁻¹` scales the `p`-adic sup norm of `j ∘ v` by at most
`‖M‖⁻¹ ^ (∑ τ, #S * (μ τ).rowLen 0)` times the Weyl gauge of `v` at `h`. -/
theorem norm_prodSchurMatrix_inv_submatrix_le_weylGauge [Finite σ]
    (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (hϖ : ∀ i, ϖ i ≠ 0) {n l : ℕ} {γ : finiteAdelicUnitaryGroup E (Fin n)}
    (hγ : IsDividedLattice w ϖ γ)
    {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {T : Type*} [Fintype T] [DecidableEq T] (σ_emb : T → E →+* F)
    {S_ring : Type*} [CommRing S_ring] (j : S_ring →+* F)
    {μ : T → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT l (μ τ))]
    {M : ℕ} [NeZero M] (hM : ∀ i, (M : (w i).adicCompletionIntegers E) ∈ Ideal.span {ϖ i})
    {g : finiteAdelicUnitaryGroup E (Fin n)} {h : finiteAdelicUnitaryGroup E (Fin l)}
    {f : Fin l → Fin n} {S : Finset (Fin l)}
    (hS : ∀ i, ∃ K : GL (Fin l) ((w i).adicCompletionIntegers E ⧸ Ideal.span {ϖ i ^ 2}),
      ∀ (a : Fin n) (b : Fin l), b ∉ S →
        Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2}) (ϖ i) *
          ((((hγ.scaledProjInv i).submatrix id f).map
            (Ideal.Quotient.mk (Ideal.span {ϖ i ^ 2})) * K.val :
              Matrix (Fin n) (Fin l) _) a b) = 0)
    (h_cols : g⁻¹.val.val.submatrix id f =
      (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)).submatrix id f * h⁻¹.val.val)
    (v : (∀ τ, BoundedSSYT l (μ τ)) → S_ring) :
    ‖TauCeti.DualWeylModule.prodSchurMatrix μ (fun τ ↦
        (padicComponents p σ_emb (g * γ)⁻¹ τ).val.submatrix id f) *ᵥ (j ∘ v)‖ ≤
      ‖(M : F)‖⁻¹ ^ (∑ τ : T, S.card * (μ τ).rowLen 0) *
        TauCeti.DualWeylModule.weylGauge (N := fun _ ↦ l) j μ 0 (padicComponents p σ_emb) h v := by
  classical
  have := Fintype.ofFinite σ
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  choose K hK using hS
  choose U hU_eq using fun i ↦ exists_lift_gl_mod_sq (w := w) (ϖ := ϖ) i (K i)
  have hU (i : σ) (a : Fin n) (b : Fin l) (hb : b ∉ S) := hU_eq i ▸ hK i a b hb
  let k : finiteAdelicUnitaryGroup E (Fin l) :=
    ofSplitPlaces E (Fin l) hw hconj fun i ↦
      GeneralLinearGroup.map ((w i).adicCompletionIntegers E).subtype (U i)
  have hk_int : k ∈ integralAdelicUnitaryGroup E (Fin l) :=
    (ofSplitPlaces_mem_integralAdelicUnitaryGroup_iff hw hconj).2 fun i ↦ ⟨U i, rfl⟩
  let A : Matrix (Fin n) (Fin l) (FiniteAdeleRing (𝓞 E) E) := Matrix.of fun a b ↦
    (γ⁻¹.val.val.submatrix id f * k.val.val) a b *
      if b ∈ S then (M : FiniteAdeleRing (𝓞 E) E) else 1
  let Δ : Matrix (Fin l) (Fin l) F := diagonal (S.piecewise (fun _ ↦ (M : F)⁻¹) 1)
  let w_vec : (∀ τ, BoundedSSYT l (μ τ)) → F :=
    (TauCeti.DualWeylModule.prodSchurRep (N := fun _ ↦ l) μ 0
      (padicComponents p σ_emb (h * k)⁻¹)).val *ᵥ (j ∘ v)
  have hMle : 1 ≤ ‖(M : F)⁻¹‖ := by
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero (R := F).mpr (NeZero.ne M)))).2
      (IsUltrametricDist.norm_natCast_le_one F M)
  have hprod_eq : TauCeti.DualWeylModule.prodSchurMatrix μ (fun τ ↦
        (padicComponents p σ_emb (g * γ)⁻¹ τ).val.submatrix id f) *ᵥ (j ∘ v) =
      TauCeti.DualWeylModule.prodSchurMatrix μ
        (fun τ ↦ A.map ((σ_emb τ).finiteAdeleRingExtension p)) *ᵥ
        (TauCeti.DualWeylModule.prodSchurMatrix μ (fun _ ↦ Δ) *ᵥ w_vec) := by
    simp only [w_vec, Matrix.mulVec_mulVec, TauCeti.DualWeylModule.coe_prodSchurRep_eq_kroneckerPi,
      TauCeti.DualWeylModule.prodSchurMatrix_def, ← Matrix.kroneckerPi_mul]
    congr 1
    refine congrArg Matrix.kroneckerPi (funext fun τ ↦ ?_)
    have hfac := padicComponents_inv_submatrix_factor (γ := γ) (k := k) p σ_emb τ (M := M) S h_cols
    simp only [TauCeti.DualWeylModule.coe_schurRep_apply, Pi.zero_apply, zpow_zero, Units.val_one,
      one_smul, ← TauCeti.DualWeylModule.schurMatrix_mul, ← Matrix.mul_assoc]
    exact congrArg (TauCeti.DualWeylModule.schurMatrix (μ τ)) hfac
  have hgauge := DFunLike.congr_fun
    (weylGauge_padicComponents_mul p σ_emb (j := j) (μ := μ) (e := 0) h
      (integralAdelicUnitaryGroup_le_integralOn _ hk_int)).symm v
  rw [hprod_eq, hgauge]
  calc ‖TauCeti.DualWeylModule.prodSchurMatrix μ
          (fun τ ↦ A.map ((σ_emb τ).finiteAdeleRingExtension p)) *ᵥ
          (TauCeti.DualWeylModule.prodSchurMatrix μ (fun _ ↦ Δ) *ᵥ w_vec)‖
    _ ≤ ‖TauCeti.DualWeylModule.prodSchurMatrix μ (fun _ ↦ Δ) *ᵥ w_vec‖ := by
      rw [TauCeti.DualWeylModule.prodSchurMatrix_def]
      exact TauCeti.DualWeylModule.norm_kroneckerPi_schurMatrix_mulVec_le
        (fun τ a b ↦ (σ_emb τ).norm_finiteAdeleRingExtension_le_one_of_mem_integralAdeles p
          (hγ.scaledCols_mem_integralAdeles hw hconj hϖ hM hU a b)) _
    _ ≤ ‖(M : F)⁻¹‖ ^ (∑ τ : T, S.card * (μ τ).rowLen 0) * ‖w_vec‖ :=
      TauCeti.DualWeylModule.norm_prodSchurMatrix_diagonal_piecewise_mulVec_le
        (fun _ ↦ S) hMle w_vec
    _ = ‖(M : F)‖⁻¹ ^ (∑ τ : T, S.card * (μ τ).rowLen 0) *
          TauCeti.DualWeylModule.weylGauge (N := fun _ ↦ l) j μ 0
            (padicComponents p σ_emb) (h * k) v := by
      rw [norm_inv, TauCeti.DualWeylModule.weylGauge_apply]

end IsDividedLattice

end TauCeti.finiteAdelicUnitaryGroup
