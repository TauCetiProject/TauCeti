/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Enumeration.Hunter.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Projection
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.RingTheory.Trace.RingHom

/-!
# Martinet's relative Hunter theorem

Let `F ⊆ K` be number fields, with `m = [F : ℚ]`, `m' = [K : F]` and `n = [K : ℚ] = m m'`.
**Martinet's relative form of Hunter's theorem** (`TauCeti.NumberField.hunter_relative`) bounds
the smallest `T₂` of an algebraic integer of `K` outside `F`. Let `Γ` be admissible in rank
`n - m`: every positive definite real symmetric matrix `A` of size `n - m` has a nonzero integer
vector `x` with `xᵀ A x ≤ Γ (det A) ^ (1/(n-m))`. Let `R ⊆ 𝓞 F` contain a representative of every
class of `𝓞 F / m' 𝓞 F`. Then `K` has an algebraic integer `θ ∉ F` with `Tr_{K/F} θ ∈ R` and
`T₂(θ) ≤ T₂(Tr_{K/F} θ) / m' + Γ (|discr K| / (m' ^ m |discr F|)) ^ (1/(n-m))`, where `T₂` of an
element of `F` is taken over the embeddings of `F`. For `F = ℚ` this is Hunter's theorem
`TauCeti.NumberField.hunter`, with the trace reduced modulo `n` instead of into `[0, n/2]`.
When `F` is a maximal proper subfield of `K`, every element of `K` outside `F` generates `K` over
`F`, so the theorem bounds the `T₂` of a generator of `K / F`; this is the input to enumerating
the extensions of `F` of degree `m'`.

The proof is the one of Hunter's theorem, in the lattice `𝓞 K / 𝓞 F` of rank `n - m` instead of
`𝓞 K / ℤ`. The `T₂` form of `K` restricted to `F` is `m'` times the `T₂` form of `F`
(`TauCeti.NumberField.inner_t2Vector_algebraMap_algebraMap`): grouping the complex embeddings of
`K` by their restriction to `F`, the embeddings above `τ` sum `x` to `τ (Tr_{K/F} x)`
(`TauCeti.NumberField.inner_t2Vector_algebraMap`). So the orthogonal projection of the `T₂`
vector of `x` to the real span `W` of the `T₂` vectors of `F` is the `T₂` vector of
`Tr_{K/F} x / m'`, and the form `Q(x) = T₂(x) - T₂(Tr_{K/F} x) / m'` is the squared norm of the
projection of `x` to `Wᗮ`; it vanishes on `F`. Since `𝓞 K ∩ F = 𝓞 F`, a `ℤ`-basis of `𝓞 F`
extends to a `ℤ`-basis of `𝓞 K`. The Gram determinant of the `T₂` vectors of the first block is
`m' ^ m |discr F|`, so by `Matrix.det_gram_sumElim_eq_mul_det_gram_starProjection` the Gram
matrix of `Q` in the second block has determinant `|discr K| / (m' ^ m |discr F|)`. Admissibility
gives a lattice vector with small `Q`. Finally `θ ↦ θ - a` with `a ∈ 𝓞 F` changes `Tr_{K/F} θ` by
`m' a` and leaves `Q` unchanged, which puts the trace in `R`.

## Main results

* `TauCeti.NumberField.inner_t2Vector_algebraMap`: for `y ∈ F` and `x ∈ K`, the `T₂` form of `K`
  pairs `y` with `x` as the `T₂` form of `F` pairs `y` with `Tr_{K/F} x`.
* `TauCeti.NumberField.inner_t2Vector_algebraMap_algebraMap`: on `F`, the `T₂` form of `K` is
  `[K : F]` times the `T₂` form of `F`.
* `TauCeti.NumberField.hunter_relative`: Martinet's relative Hunter theorem.

## References

* J. Martinet, *Méthodes géométriques dans la recherche des petits discriminants*, Séminaire de
  Théorie des Nombres, Paris 1983–84, Progr. Math. 59, Birkhäuser 1985, 147–179; corrected author
  version, Proposition 2.3, Theorem 2.6 and Theorem 2.8, and the residue reduction on p. 9.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer 1993, §6.4.1.
-/

public section

open Module Matrix NumberField
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.NumberField

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- For `y ∈ F` and `x ∈ K`, the `T₂` form of `K` pairs `y` with `x` as the `T₂` form of `F` pairs
`y` with the relative trace `Tr_{K/F} x`: the complex embeddings of `K` restricting to an embedding
`τ` of `F` sum `x` to `τ (Tr_{K/F} x)`. -/
theorem inner_t2Vector_algebraMap (y : F) (x : K) :
    ⟪t2Vector K (algebraMap F K y), t2Vector K x⟫_ℝ =
      ⟪t2Vector F y, t2Vector F (Algebra.trace F K x)⟫_ℝ := by
  classical
  apply Complex.ofReal_injective
  rw [ofReal_inner_t2Vector, ofReal_inner_t2Vector,
    ← Finset.sum_fiberwise Finset.univ (fun σ : K →+* ℂ ↦ σ.comp (algebraMap F K))]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [RingHom.apply_trace_eq_finsum τ x, finsum_mem_eq_toFinset_sum, Set.toFinset_ofPred,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← (Finset.mem_filter.1 hσ).2, RingHom.comp_apply]

/-- On `F`, the `T₂` form of `K` is `[K : F]` times the `T₂` form of `F`. -/
theorem inner_t2Vector_algebraMap_algebraMap (y y' : F) :
    ⟪t2Vector K (algebraMap F K y), t2Vector K (algebraMap F K y')⟫_ℝ =
      finrank F K * ⟪t2Vector F y, t2Vector F y'⟫_ℝ := by
  rw [inner_t2Vector_algebraMap, Algebra.trace_algebraMap, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  exact real_inner_smul_right _ _ _

/-- For `y ∈ F`, `T₂` of `y` in `K` is `[K : F]` times `T₂` of `y` in `F`. -/
theorem norm_t2Vector_algebraMap_sq (y : F) :
    ‖t2Vector K (algebraMap F K y)‖ ^ 2 = finrank F K * ‖t2Vector F y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_t2Vector_algebraMap_algebraMap,
    real_inner_self_eq_norm_sq]

variable (F K) in
/-- The projection `t2Vector K x - [K : F]⁻¹ • t2Vector K (Tr_{K/F} x)` of the `T₂` vector of `x`
away from the `T₂` vectors of `F`. -/
private noncomputable def relProjT2 : K →+ EuclideanSpace ℂ (K →+* ℂ) :=
  AddMonoidHom.mk' (fun x ↦ t2Vector K x -
      (finrank F K : ℝ)⁻¹ • t2Vector K (algebraMap F K (Algebra.trace F K x)))
    fun x y ↦ by simp only [map_add, smul_add]; abel

private theorem relProjT2_apply (x : K) : relProjT2 F K x =
    t2Vector K x - (finrank F K : ℝ)⁻¹ • t2Vector K (algebraMap F K (Algebra.trace F K x)) :=
  (rfl)

private theorem inner_relProjT2 (v : EuclideanSpace ℂ (K →+* ℂ)) (x : K) :
    ⟪v, relProjT2 F K x⟫_ℝ = ⟪v, t2Vector K x⟫_ℝ -
      (finrank F K : ℝ)⁻¹ * ⟪v, t2Vector K (algebraMap F K (Algebra.trace F K x))⟫_ℝ := by
  -- The scalar action on the Euclidean space is `WithLp`'s, which `rw` does not identify with
  -- the inner-product-space action reducibly; the term `real_inner_smul_right` unifies them.
  rw [relProjT2_apply, inner_sub_right]
  exact congrArg _
    (real_inner_smul_right v (t2Vector K (algebraMap F K (Algebra.trace F K x))) _)

/-- The relative projection is orthogonal to the `T₂` vectors of `F`. -/
private theorem inner_t2Vector_algebraMap_relProjT2 (y : F) (x : K) :
    ⟪t2Vector K (algebraMap F K y), relProjT2 F K x⟫_ℝ = 0 := by
  have hm : (finrank F K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [inner_relProjT2, inner_t2Vector_algebraMap, inner_t2Vector_algebraMap_algebraMap]
  field_simp
  ring

/-- The relative projection vanishes on `F`. -/
private theorem relProjT2_algebraMap (a : F) : relProjT2 F K (algebraMap F K a) = 0 := by
  have hm : (finrank F K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [relProjT2_apply, Algebra.trace_algebraMap, map_nsmul, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm, one_smul, sub_self]

/-- `T₂(x) = Q(x) + T₂(Tr_{K/F} x) / [K : F]`, where `Q(x) = ‖relProjT2 F K x‖ ^ 2`. -/
private theorem sum_norm_sq_eq_norm_relProjT2_sq_add (x : K) :
    ∑ σ : K →+* ℂ, ‖σ x‖ ^ 2 = ‖relProjT2 F K x‖ ^ 2 +
      (∑ τ : F →+* ℂ, ‖τ (Algebra.trace F K x)‖ ^ 2) / finrank F K := by
  have hm : (finrank F K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  have hinner : ⟪t2Vector K x, (finrank F K : ℝ)⁻¹ •
      t2Vector K (algebraMap F K (Algebra.trace F K x))⟫_ℝ =
      (finrank F K : ℝ)⁻¹ * ‖t2Vector F (Algebra.trace F K x)‖ ^ 2 :=
    -- As in `inner_relProjT2`, the term `real_inner_smul_right` unifies the two scalar actions.
    (real_inner_smul_right (t2Vector K x)
      (t2Vector K (algebraMap F K (Algebra.trace F K x))) _).trans (by
      rw [real_inner_comm, inner_t2Vector_algebraMap, real_inner_self_eq_norm_sq])
  rw [relProjT2_apply, norm_sub_sq_real, norm_smul, mul_pow, norm_t2Vector_algebraMap_sq, hinner,
    ← norm_t2Vector_sq, ← norm_t2Vector_sq, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The `ℤ`-linear inclusion `𝓞 F → 𝓞 K`. -/
private noncomputable abbrev intInclusion : 𝓞 F →ₗ[ℤ] 𝓞 K :=
  (algebraMap (𝓞 F) (𝓞 K)).toIntAlgHom.toLinearMap

omit [NumberField F] [NumberField K] in
private theorem coe_intInclusion (a : 𝓞 F) :
    ((intInclusion a : 𝓞 K) : K) = algebraMap F K a :=
  RingOfIntegers.coe_algebraMap a

/-- `𝓞 K / 𝓞 F` is torsion-free: if `k • x` lies in `𝓞 F` for a nonzero integer `k`, then
`x ∈ F ∩ 𝓞 K = 𝓞 F`. -/
private instance : Module.IsTorsionFree ℤ (𝓞 K ⧸ LinearMap.range (intInclusion (F := F))) := by
  refine .of_smul_eq_zero fun k q hkq ↦ or_iff_not_imp_left.2 fun hk ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  rw [← Submodule.Quotient.mk_smul] at hkq
  rw [Submodule.Quotient.mk_eq_zero] at hkq ⊢
  obtain ⟨a, ha⟩ := hkq
  obtain ⟨b, hb⟩ := (RingOfIntegers.mem_range_algebraMap_iff_coe_mem_range (K := F) x).2
    ⟨(k : F)⁻¹ * a, by
      have h := congrArg ((↑) : 𝓞 K → K) ha
      rw [coe_intInclusion] at h
      have hk' : (k : K) ≠ 0 := by exact_mod_cast hk
      rw [map_mul, h, map_inv₀, map_intCast]
      simp [hk']⟩
  exact ⟨b, hb⟩

/-- **An adapted basis.** A `ℤ`-basis `c` of `𝓞 F` extends to a `ℤ`-basis of `𝓞 K`, indexed by
`Fin m ⊕ Fin (n - m)` where `m = [F : ℚ]` and `n = [K : ℚ]`. -/
private theorem exists_basis_sum_inl_eq (c : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) :
    ∃ b : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ K - finrank ℚ F)) ℤ (𝓞 K),
      ∀ i, b (.inl i) = algebraMap (𝓞 F) (𝓞 K) (c i) := by
  have hinj : Function.Injective (intInclusion (F := F) (K := K)) :=
    RingOfIntegers.algebraMap.injective F K
  let cN := c.map (LinearEquiv.ofInjective _ hinj)
  let b₀ := cN.sumQuot (Module.finBasis ℤ (𝓞 K ⧸ LinearMap.range (intInclusion (F := F))))
  have hq : finrank ℤ (𝓞 K ⧸ LinearMap.range (intInclusion (F := F))) =
      finrank ℚ K - finrank ℚ F := by
    have := finrank_eq_card_basis b₀
    rw [RingOfIntegers.rank, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  exact ⟨cN.sumQuot (Module.finBasisOfFinrankEq ℤ _ hq), fun i ↦ by simp [cN]⟩

/-- The relative trace of an algebraic integer is an algebraic integer. -/
private theorem exists_coe_eq_trace (x : 𝓞 K) : ∃ t : 𝓞 F, (t : F) = Algebra.trace F K x :=
  ⟨⟨_, Algebra.isIntegral_trace (R := ℤ) x.isIntegral_coe⟩, rfl⟩

/-- The `T₂` Gram determinant of the image of a `ℤ`-basis of `𝓞 F` in `K` is
`[K : F] ^ [F : ℚ] * |discr F|`. -/
private theorem det_gram_t2Vector_algebraMap (c : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) :
    (gram ℝ fun i ↦ t2Vector K (algebraMap F K (c i))).det =
      (finrank F K : ℝ) ^ finrank ℚ F * |(discr F : ℝ)| := by
  have hg : (gram ℝ fun i ↦ t2Vector K (algebraMap F K (c i))) =
      (finrank F K : ℝ) • gram ℝ fun i ↦ t2Vector F (c i : F) := by
    ext i j
    simp only [gram_apply, inner_t2Vector_algebraMap_algebraMap, Matrix.smul_apply, smul_eq_mul]
  rw [hg, det_smul, Fintype.card_fin, det_gram_t2Vector]

/-- Let `b` be a `ℤ`-basis of `𝓞 K` whose first block is the image of a `ℤ`-basis `c` of `𝓞 F`.
The Gram matrix of the relative projected form in the second block of `b` has determinant
`|discr K| / ([K : F] ^ [F : ℚ] * |discr F|)`. -/
private theorem det_gram_relProjT2 (c : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
    (b : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ K - finrank ℚ F)) ℤ (𝓞 K))
    (hb : ∀ i, b (.inl i) = algebraMap (𝓞 F) (𝓞 K) (c i)) :
    (gram ℝ fun j ↦ relProjT2 F K (b (.inr j) : K)).det =
      |(discr K : ℝ)| / ((finrank F K : ℝ) ^ finrank ℚ F * |(discr F : ℝ)|) := by
  set u := fun i ↦ t2Vector K (algebraMap F K (c i))
  set W := Submodule.span ℝ (Set.range u)
  -- The projected form is orthogonal to `W`, and its complement lies in `W`.
  have horth (x : K) : relProjT2 F K x ∈ Wᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact inner_t2Vector_algebraMap_relProjT2 _ x
    | zero => exact inner_zero_left _
    | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
    | smul a _ _ h => rw [real_inner_smul_left, h, mul_zero]
  have hmem (t : 𝓞 F) : t2Vector K (algebraMap F K t) ∈ W := by
    rw [← c.sum_repr t, RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, map_zsmul]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have hproj (x : 𝓞 K) : Wᗮ.starProjection (t2Vector K x) = relProjT2 F K x := by
    obtain ⟨t, ht⟩ := exists_coe_eq_trace (F := F) x
    refine Submodule.eq_starProjection_of_mem_orthogonal' (horth x)
      (W.le_orthogonal_orthogonal (W.smul_mem (finrank F K : ℝ)⁻¹ (ht ▸ hmem t))) ?_
    rw [relProjT2_apply, sub_add_cancel]
  have hfam : (fun i ↦ t2Vector K (b i : K)) =
      Sum.elim u fun j ↦ t2Vector K (b (.inr j) : K) := by
    funext i
    rcases i with i | j
    · simp [u, hb, RingOfIntegers.coe_algebraMap]
    · rfl
  have hdet := det_gram_t2Vector b
  rw [hfam, det_gram_sumElim_eq_mul_det_gram_starProjection u _ (W := W) rfl,
    det_gram_t2Vector_algebraMap] at hdet
  simp only [hproj] at hdet
  have hm : (0 : ℝ) < (finrank F K : ℝ) ^ finrank ℚ F * |(discr F : ℝ)| := by
    have := discr_ne_zero F
    have : 0 < finrank F K := finrank_pos
    positivity
  rw [← hdet, mul_div_cancel_left₀ _ hm.ne']

/-- **The residue reduction.** Shifting `θ₀` by an element of `𝓞 F` moves its relative trace into
a set `R` of representatives of `𝓞 F / [K : F] 𝓞 F`, and changes neither the relative projected
form nor whether it lies in `F`. -/
private theorem exists_trace_mem_and_relProjT2_eq {R : Set (𝓞 F)}
    (hR : ∀ a : 𝓞 F, ∃ r ∈ R, (finrank F K : 𝓞 F) ∣ a - r) (θ₀ : 𝓞 K) :
    ∃ θ : 𝓞 K, (∃ r ∈ R, Algebra.trace F K (θ : K) = r) ∧
      relProjT2 F K θ = relProjT2 F K θ₀ ∧
      ((θ : K) ∈ Set.range (algebraMap F K) → (θ₀ : K) ∈ Set.range (algebraMap F K)) := by
  obtain ⟨t, ht⟩ := exists_coe_eq_trace (F := F) θ₀
  obtain ⟨r, hr, d, hd⟩ := hR t
  have hcoe : ((θ₀ - algebraMap (𝓞 F) (𝓞 K) d : 𝓞 K) : K) = θ₀ - algebraMap F K d := by
    simp
  refine ⟨θ₀ - algebraMap (𝓞 F) (𝓞 K) d, ⟨r, hr, ?_⟩, ?_, ?_⟩
  · have h := congrArg ((↑) : 𝓞 F → F) hd
    push_cast at h
    rw [hcoe, map_sub, Algebra.trace_algebraMap, ← ht, nsmul_eq_mul]
    linear_combination h
  · rw [hcoe, map_sub, relProjT2_algebraMap, sub_zero]
  · rintro ⟨y, hy⟩
    refine ⟨y + d, ?_⟩
    rw [map_add, hy, hcoe, sub_add_cancel]

variable (F K) in
/-- **Martinet's relative Hunter theorem.** Let `F ⊆ K` be number fields, `m = [F : ℚ]`,
`n = [K : ℚ]`, and let `Γ` be admissible in rank `n - m`: every positive definite real symmetric
matrix `A` of size `n - m` has a nonzero integer vector `x` with
`xᵀ A x ≤ Γ (det A) ^ (1/(n-m))`. Let `R ⊆ 𝓞 F` contain a representative of every class of
`𝓞 F / [K : F] 𝓞 F`. Then `K` has an algebraic integer `θ ∉ F` whose relative trace
`Tr_{K/F} θ` lies in `R` and with
`∑_σ ‖σ θ‖ ^ 2 ≤ (∑_τ ‖τ (Tr_{K/F} θ)‖ ^ 2) / [K : F] + Γ Δ ^ (1/(n-m))`, where
`Δ = |discr K| / ([K : F] ^ m |discr F|)` and the sums run over the complex embeddings `σ` of `K`
and `τ` of `F`.

When `F = K` the hypothesis on `Γ` fails (the empty matrix is positive definite and has no
nonzero integer vector), so the statement needs no hypothesis `2 ≤ [K : F]`. -/
theorem hunter_relative {Γ : ℝ}
    (hΓ : ∀ A : Matrix (Fin (finrank ℚ K - finrank ℚ F)) (Fin (finrank ℚ K - finrank ℚ F)) ℝ,
      A.PosDef → ∃ x : Fin (finrank ℚ K - finrank ℚ F) → ℤ, x ≠ 0 ∧
        (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (x i : ℝ)) ≤
          Γ * A.det ^ (1 / ((finrank ℚ K : ℝ) - finrank ℚ F)))
    {R : Set (𝓞 F)} (hR : ∀ a : 𝓞 F, ∃ r ∈ R, (finrank F K : 𝓞 F) ∣ a - r) :
    ∃ θ : 𝓞 K, (θ : K) ∉ Set.range (algebraMap F K) ∧
      (∃ r ∈ R, Algebra.trace F K (θ : K) = r) ∧
      ∑ σ : K →+* ℂ, ‖σ θ‖ ^ 2 ≤
        (∑ τ : F →+* ℂ, ‖τ (Algebra.trace F K (θ : K))‖ ^ 2) / finrank F K +
          Γ * (|(discr K : ℝ)| / ((finrank F K : ℝ) ^ finrank ℚ F * |(discr F : ℝ)|)) ^
            (1 / ((finrank ℚ K : ℝ) - finrank ℚ F)) := by
  -- Extend a basis `c` of `𝓞 F` to a basis `b` of `𝓞 K`; the `b (inr j)` form a basis of
  -- `𝓞 K / 𝓞 F`, in which the relative projected form has a positive definite Gram matrix `A`.
  let c := Module.finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨b, hb⟩ := exists_basis_sum_inl_eq (K := K) c
  set A := gram ℝ fun j ↦ relProjT2 F K (b (.inr j) : K)
  have hA := det_gram_relProjT2 c b hb
  have hApos : A.PosDef := by
    rw [(posSemidef_gram ℝ _).posDef_iff_det_ne_zero, hA]
    have := discr_ne_zero K
    have := discr_ne_zero F
    have : 0 < finrank F K := finrank_pos
    positivity
  obtain ⟨x, hx0, hxA⟩ := hΓ A hApos
  -- The lattice vector `θ₀ = ∑ x j • b (inr j)` has projected form `xᵀ A x`.
  set θ₀ : 𝓞 K := ∑ j, x j • b (.inr j)
  have hQ : ‖relProjT2 F K (θ₀ : K)‖ ^ 2 =
      (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (x i : ℝ)) := by
    have h := star_dotProduct_gram_mulVec (𝕜 := ℝ) (fun j ↦ relProjT2 F K (b (.inr j) : K))
      (fun i ↦ (x i : ℝ)) (fun i ↦ (x i : ℝ))
    rw [star_trivial, real_inner_self_eq_norm_sq] at h
    rw [h]
    simp only [θ₀, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  -- Move the relative trace into `R`.
  obtain ⟨θ, hθR, hproj, hF⟩ := exists_trace_mem_and_relProjT2_eq (K := K) hR θ₀
  refine ⟨θ, fun hθ ↦ ?_, hθR, ?_⟩
  · -- `θ₀ ∉ F`, since its coordinates `x` in the second block of `b` do not vanish.
    obtain ⟨a, ha⟩ := (RingOfIntegers.mem_range_algebraMap_iff_coe_mem_range θ₀).2 (hF hθ)
    refine hx0 (funext fun j ↦ ?_)
    have h1 : b.repr θ₀ (.inr j) = x j := by
      simp only [θ₀, map_sum, map_zsmul, Basis.repr_self]
      simp [Finsupp.single_apply]
    rw [← ha, ← c.sum_repr a, map_sum, map_sum] at h1
    simp only [map_zsmul, ← hb, Basis.repr_self] at h1
    simpa using h1.symm
  · rw [sum_norm_sq_eq_norm_relProjT2_sq_add (F := F), hproj, hQ, ← hA]
    linarith

end TauCeti.NumberField
