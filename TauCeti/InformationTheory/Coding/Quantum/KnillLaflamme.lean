/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Detectable errors, correctable error families and the Knill–Laflamme theorem

A quantum code is a complex subspace `Q` of the state space `ι → ℂ` of a finite quantum system,
with the inner product `⟨ψ, φ⟩ = star ψ ⬝ᵥ φ`, and an error is an operator `E : Matrix ι ι ℂ`,
acting by `Matrix.mulVec`. Writing `P` for the orthogonal projection onto `Q`:

* `E` is **detectable** by `Q` when `P E P = c P` for a scalar `c`, that is, when
  `⟨ψ, E φ⟩ = c ⟨ψ, φ⟩` for all `ψ, φ ∈ Q`: the component of `E φ` in the code is `c φ`. When `E`
  preserves norms on `Q`, as a unitary error does, measuring whether the state lies in the code
  after the error therefore reveals nothing about the encoded state.
* A family of errors `E k` is **correctable** by `Q` when there is a recovery channel, given by
  finitely many Kraus operators `R r` with `∑ r, (R r)ᴴ * R r = 1`, such that every `R r (E k ψ)`
  is a scalar multiple `l r k • ψ` of `ψ`, with a scalar independent of `ψ ∈ Q`. Then the channel
  `ρ ↦ ∑ r, R r ρ (R r)ᴴ` sends the state `ψ ψᴴ` of the code, corrupted by `E k`, to the scalar
  multiple `(∑ r, |l r k|²) ψ ψᴴ` of itself, so it recovers `ψ ψᴴ` after normalization whenever
  `E k ψ ≠ 0`.

The Knill–Laflamme theorem (`Submodule.isCorrectable_iff`) characterizes correctability by
inner products alone: the family `E` is correctable if and only if there are scalars `c k l` with
`⟨E k ψ, E l φ⟩ = c k l ⟨ψ, φ⟩` for all `ψ, φ ∈ Q`, that is, if and only if every product
`(E k)ᴴ * E l` is detectable (`Submodule.isCorrectable_iff_isDetectable`).

## Implementation notes

For the converse direction we choose errors `F i` in the span of the family that are orthonormal
for the form `(F, G) ↦ ⟨F ψ₀, G ψ₀⟩`, for a unit vector `ψ₀` of the code. Each `F i` maps `Q`
isometrically onto a subspace `F i Q`, these subspaces are mutually orthogonal, and every error
of the family acts on `Q` as a combination of the `F i`. The Kraus operators are `P (F i)ᴴ`,
which undo `F i` and annihilate the other `F j Q`, together with `1 - Π`, where
`Π = ∑ i, F i P (F i)ᴴ` is the orthogonal projection onto the sum of the `F i Q`.

## Main definitions

* `Submodule.IsDetectable Q E`: the code `Q` detects the error `E`.
* `Submodule.detectableOperators Q`: the subspace of the errors detected by `Q`.
* `Submodule.IsCorrectable Q E`: the code `Q` corrects the family of errors `E`.

## Main results

* `Submodule.isCorrectable_iff_isDetectable`, `Submodule.isCorrectable_iff`: the Knill–Laflamme
  theorem.
* `Submodule.isCorrectable_span_iff`: a family is correctable exactly when its span is.
* `Submodule.isDetectable_of_finrank_le_one`, `Submodule.isCorrectable_of_finrank_le_one`: a code
  of dimension at most one detects every error and corrects every family.

## References

* E. Knill and R. Laflamme, *A theory of quantum error-correcting codes*, Physical Review A 55
  (1997), §3, Theorems 3.1 and 3.2; arXiv:quant-ph/9604034.
* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), §2, Theorem 3;
  arXiv:0904.2557.
-/

public section

open Matrix Module

open scoped ComplexOrder

namespace Submodule

variable {ι κ : Type*} [Fintype ι] (Q : Submodule ℂ (ι → ℂ))

/-- The code `Q` **detects** the error `E` when there is a scalar `c` with
`⟨ψ, E φ⟩ = c ⟨ψ, φ⟩` for all `ψ, φ ∈ Q`; for the orthogonal projection `P` onto `Q` this says
`P E P = c P`. -/
def IsDetectable (E : Matrix ι ι ℂ) : Prop :=
  ∃ c : ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q, star ψ ⬝ᵥ (E *ᵥ φ) = c * (star ψ ⬝ᵥ φ)

/-- The subspace of the errors detected by the code `Q`. -/
def detectableOperators : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {E | Q.IsDetectable E}
  add_mem' := by
    rintro E F ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, fun ψ hψ φ hφ ↦ by
      rw [add_mulVec, dotProduct_add, hc ψ hψ φ hφ, hd ψ hψ φ hφ, add_mul]⟩
  zero_mem' := ⟨0, fun ψ _ φ _ ↦ by simp⟩
  smul_mem' := by
    rintro a E ⟨c, hc⟩
    exact ⟨a * c, fun ψ hψ φ hφ ↦ by
      rw [smul_mulVec, dotProduct_smul, hc ψ hψ φ hφ, smul_eq_mul, mul_assoc]⟩

variable {Q}

theorem isDetectable_iff {E : Matrix ι ι ℂ} :
    Q.IsDetectable E ↔ ∃ c : ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q, star ψ ⬝ᵥ (E *ᵥ φ) = c * (star ψ ⬝ᵥ φ) :=
  Iff.rfl

@[simp]
theorem mem_detectableOperators {E : Matrix ι ι ℂ} :
    E ∈ Q.detectableOperators ↔ Q.IsDetectable E :=
  Iff.rfl

@[simp]
theorem isDetectable_zero : Q.IsDetectable 0 :=
  Q.detectableOperators.zero_mem

/-- Every code detects the identity. -/
@[simp]
theorem isDetectable_one [DecidableEq ι] : Q.IsDetectable 1 :=
  ⟨1, fun ψ _ φ _ ↦ by simp⟩

theorem IsDetectable.add {E F : Matrix ι ι ℂ} (hE : Q.IsDetectable E) (hF : Q.IsDetectable F) :
    Q.IsDetectable (E + F) :=
  Q.detectableOperators.add_mem hE hF

theorem IsDetectable.smul {E : Matrix ι ι ℂ} (hE : Q.IsDetectable E) (a : ℂ) :
    Q.IsDetectable (a • E) :=
  Q.detectableOperators.smul_mem a hE

/-- Multiplication by a nonzero scalar does not change whether an error is detectable. -/
theorem isDetectable_smul_iff {E : Matrix ι ι ℂ} {c : ℂ} (hc : c ≠ 0) :
    Q.IsDetectable (c • E) ↔ Q.IsDetectable E :=
  (Q.detectableOperators.smul_mem_iff (x := E) hc).trans (by simp)

/-- The adjoint of a detectable error is detectable. -/
theorem IsDetectable.conjTranspose {E : Matrix ι ι ℂ} (hE : Q.IsDetectable E) :
    Q.IsDetectable Eᴴ := by
  obtain ⟨c, hc⟩ := hE
  refine ⟨star c, fun ψ hψ φ hφ ↦ ?_⟩
  rw [star_dotProduct, star_mulVec_dotProduct, conjTranspose_conjTranspose, hc φ hφ ψ hψ,
    star_mul', ← star_dotProduct]

@[simp]
theorem isDetectable_conjTranspose {E : Matrix ι ι ℂ} : Q.IsDetectable Eᴴ ↔ Q.IsDetectable E :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsDetectable.conjTranspose⟩

/-- The scalar of a detectable error is read off from any unit vector `ψ₀` of the code. -/
theorem IsDetectable.dotProduct_mulVec_eq {E : Matrix ι ι ℂ} (hE : Q.IsDetectable E)
    {ψ₀ : ι → ℂ} (hψ₀ : ψ₀ ∈ Q) (hψ₀1 : star ψ₀ ⬝ᵥ ψ₀ = 1) {ψ φ : ι → ℂ} (hψ : ψ ∈ Q)
    (hφ : φ ∈ Q) : star ψ ⬝ᵥ (E *ᵥ φ) = (star ψ₀ ⬝ᵥ (E *ᵥ ψ₀)) * (star ψ ⬝ᵥ φ) := by
  obtain ⟨c, hc⟩ := hE
  rw [hc ψ hψ φ hφ, hc ψ₀ hψ₀ ψ₀ hψ₀, hψ₀1, mul_one]

/-- A code of dimension at most one detects every error. -/
theorem isDetectable_of_finrank_le_one (hQ : finrank ℂ Q ≤ 1) (E : Matrix ι ι ℂ) :
    Q.IsDetectable E := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hQ
  refine ⟨(star (v : ι → ℂ) ⬝ᵥ (E *ᵥ v)) / (star (v : ι → ℂ) ⬝ᵥ v), fun ψ hψ φ hφ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hv ⟨ψ, hψ⟩
  obtain ⟨b, hb⟩ := hv ⟨φ, hφ⟩
  obtain rfl : a • (v : ι → ℂ) = ψ := by rw [← Submodule.coe_smul]; exact congrArg Subtype.val ha
  obtain rfl : b • (v : ι → ℂ) = φ := by rw [← Submodule.coe_smul]; exact congrArg Subtype.val hb
  by_cases hv0 : star (v : ι → ℂ) ⬝ᵥ v = 0
  · simp [dotProduct_star_self_eq_zero.mp hv0]
  · simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp

/-- Reindexing along an equivalence `e : β ≃ α` preserves `Submodule.IsDetectable`. -/
theorem isDetectable_submatrix_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (Q : Submodule ℂ (α → ℂ)) (E : Matrix α α ℂ) :
    (Q.map (LinearEquiv.funCongrLeft ℂ ℂ e).toLinearMap).IsDetectable (E.submatrix e e) ↔
      Q.IsDetectable E := by
  have hfun (ψ : α → ℂ) : LinearEquiv.funCongrLeft ℂ ℂ e ψ = ψ ∘ e := by
    rw [LinearEquiv.funCongrLeft_apply]
    exact funext (LinearMap.funLeft_apply ℂ ℂ e ψ)
  have hdot (ψ φ : α → ℂ) :
      star (ψ ∘ e) ⬝ᵥ ((E.submatrix e e) *ᵥ (φ ∘ e)) = star ψ ⬝ᵥ (E *ᵥ φ) :=
    Matrix.comp_equiv_symm_dotProduct_reindex_mulVec e.symm e.symm E (star ψ) φ
  have hdot₀ (ψ φ : α → ℂ) : star (ψ ∘ e) ⬝ᵥ (φ ∘ e) = star ψ ⬝ᵥ φ :=
    comp_equiv_dotProduct_comp_equiv (star ψ) φ e
  simp only [isDetectable_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap, hfun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun ψ hψ φ hφ => by
      have := hc (ψ ∘ e) ⟨ψ, hψ, rfl⟩ (φ ∘ e) ⟨φ, hφ, rfl⟩
      rwa [hdot, hdot₀] at this⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩
    rw [hdot, hdot₀]
    exact hc ψ hψ φ hφ

/-- On a subspace spanned by a set `S`, `E` is detectable with scalar `c` if
`⟨u, E w⟩ = c ⟨u, w⟩` for all `u, w ∈ S`. -/
theorem isDetectable_span_of_forall {α : Type*} [Fintype α] {S : Set (α → ℂ)}
    {E : Matrix α α ℂ} {c : ℂ}
    (h : ∀ u ∈ S, ∀ w ∈ S, star u ⬝ᵥ (E *ᵥ w) = c * (star u ⬝ᵥ w)) :
    (Submodule.span ℂ S).IsDetectable E := by
  classical
  let J : Matrix α α ℂ := E - c • 1
  refine isDetectable_iff.2 ⟨c, fun ψ hψ φ hφ => ?_⟩
  have h0 : star ψ ⬝ᵥ (J *ᵥ φ) = 0 :=
    Matrix.star_dotProduct_eq_zero_of_mem_span (fun u hu =>
      Matrix.dotProduct_mulVec_eq_zero_of_mem_span (fun w hw => by
        simp [J, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, h u hu w hw]) hφ) hψ
  simpa [J, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, sub_eq_zero] using h0

/-- On the range of a star projection `P`, detectability of `E` is equivalent to
`P * E * P = c • P`. -/
theorem _root_.IsStarProjection.isDetectable_range_iff {α : Type*} [Fintype α]
    {P : Matrix α α ℂ} (hP : IsStarProjection P) (E : Matrix α α ℂ) :
    (LinearMap.range (Matrix.mulVecLin P)).IsDetectable E ↔ ∃ c : ℂ, P * E * P = c • P := by
  have hPh : Pᴴ = P := hP.isSelfAdjoint.star_eq
  rw [isDetectable_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, Matrix.ext_iff_mulVec.2 fun v => ?_⟩
    have hdot (u : α → ℂ) : star u ⬝ᵥ ((P * E * P - c • P) *ᵥ v) = 0 := by
      have h1 := hc (P *ᵥ u) ⟨u, rfl⟩ (P *ᵥ v) ⟨v, rfl⟩
      have hPu : star (P *ᵥ u) ⬝ᵥ (E *ᵥ (P *ᵥ v)) = star u ⬝ᵥ ((P * E * P) *ᵥ v) := by
        rw [Matrix.star_mulVec_dotProduct, hPh, mulVec_mulVec, mulVec_mulVec]
      have hP0 : star (P *ᵥ u) ⬝ᵥ (P *ᵥ v) = star u ⬝ᵥ (P *ᵥ v) := by
        rw [Matrix.star_mulVec_dotProduct, hPh, mulVec_mulVec, hP.isIdempotentElem.eq]
      rw [hPu, hP0] at h1
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, h1, sub_self]
    exact sub_eq_zero.1 (by rw [← sub_mulVec]; exact dotProduct_star_self_eq_zero.1 (hdot _))
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    calc star (P *ᵥ u) ⬝ᵥ (E *ᵥ (P *ᵥ v))
        = star u ⬝ᵥ ((P * E * P) *ᵥ v) := by
            rw [Matrix.star_mulVec_dotProduct, hPh, mulVec_mulVec, mulVec_mulVec]
      _ = star u ⬝ᵥ ((c • P) *ᵥ v) := by rw [hc]
      _ = c * (star (P *ᵥ u) ⬝ᵥ (P *ᵥ v)) := by
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.star_mulVec_dotProduct, hPh,
              mulVec_mulVec, hP.isIdempotentElem.eq]

/-! ### Auxiliary constructions for the Knill–Laflamme theorem -/

section Auxiliary

/-- Every subspace `W` of `ι → ℂ` has a family of `finrank ℂ W` vectors, orthonormal for
`(x, y) ↦ star x ⬝ᵥ y`, in which each vector of `W` expands. -/
theorem exists_orthonormal_expansion (W : Submodule ℂ (ι → ℂ)) :
    ∃ w : Fin (finrank ℂ W) → ι → ℂ, (∀ i, w i ∈ W) ∧
      (∀ i j, star (w i) ⬝ᵥ w j = if i = j then 1 else 0) ∧
      ∀ x ∈ W, ∑ i, (star (w i) ⬝ᵥ x) • w i = x := by
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let W' : Submodule ℂ (EuclideanSpace ℂ ι) := W.comap e.toLinearMap
  have hdim : finrank ℂ W' = finrank ℂ W := by
    rw [← e.finrank_map_eq W', show W'.map e.toLinearMap = W from
      Submodule.map_comap_eq_of_surjective e.surjective W]
  let b := (stdOrthonormalBasis ℂ W').reindex (finCongr hdim)
  refine ⟨fun i ↦ ((b i : W') : EuclideanSpace ℂ ι).ofLp,
    fun i ↦ by simpa [e, WithLp.coe_linearEquiv] using Submodule.mem_comap.mp (b i).property,
    fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · have := congrArg (fun y : W' ↦ (y : EuclideanSpace ℂ ι).ofLp)
      (b.sum_repr' ⟨WithLp.toLp 2 x, by simpa [W', e] using hx⟩)
    simpa [dotProduct_comm, EuclideanSpace.inner_eq_star_dotProduct] using this

variable {K : ℕ} {q : Fin K → ι → ℂ}

/-- The matrix `∑ a, q a (q a)ᴴ` of an orthonormal family `q`; when `q` spans `Q` it is the
orthogonal projection onto `Q`. -/
private noncomputable def projOf (q : Fin K → ι → ℂ) : Matrix ι ι ℂ :=
  ∑ a, vecMulVec (q a) (star (q a))

private theorem projOf_mulVec (x : ι → ℂ) :
    projOf q *ᵥ x = ∑ a, (star (q a) ⬝ᵥ x) • q a := by
  simp [projOf, sum_mulVec, vecMulVec_mulVec]

omit [Fintype ι] in
private theorem conjTranspose_projOf : (projOf q)ᴴ = projOf q := by
  simp [projOf, conjTranspose_sum]

/-- If `q` is an orthonormal family of `Q` in which the vectors of `Q` expand, `P = projOf q`
and `M` acts on `Q` as `c`, then `P (M y) = c • y` for `y ∈ Q`. -/
private theorem projOf_mulVec_mulVec (hq : ∀ a, q a ∈ Q)
    (hqe : ∀ x ∈ Q, ∑ a, (star (q a) ⬝ᵥ x) • q a = x) {M : Matrix ι ι ℂ} {c : ℂ}
    (hM : ∀ ψ ∈ Q, ∀ φ ∈ Q, star ψ ⬝ᵥ (M *ᵥ φ) = c * (star ψ ⬝ᵥ φ)) {y : ι → ℂ} (hy : y ∈ Q) :
    projOf q *ᵥ (M *ᵥ y) = c • y := by
  rw [projOf_mulVec]
  simp_rw [hM _ (hq _) y hy, mul_smul, ← Finset.smul_sum, hqe y hy]

private theorem projOf_mulVec_mem (hq : ∀ a, q a ∈ Q) (x : ι → ℂ) : projOf q *ᵥ x ∈ Q := by
  rw [projOf_mulVec]
  exact Q.sum_mem fun a _ ↦ Q.smul_mem _ (hq a)

private theorem projOf_mulVec_of_mem (hqe : ∀ x ∈ Q, ∑ a, (star (q a) ⬝ᵥ x) • q a = x)
    {y : ι → ℂ} (hy : y ∈ Q) : projOf q *ᵥ y = y := by
  rw [projOf_mulVec, hqe y hy]

private theorem projOf_mul_projOf (hq : ∀ a, q a ∈ Q)
    (hqe : ∀ x ∈ Q, ∑ a, (star (q a) ⬝ᵥ x) • q a = x) : projOf q * projOf q = projOf q :=
  ext_iff_mulVec.mpr fun x ↦ by
    rw [← mulVec_mulVec, projOf_mulVec_of_mem hqe (projOf_mulVec_mem hq x)]

/-- If every `(E k)ᴴ * E l` is detectable, so is `Fᴴ * G` for `F, G` in the span of the family:
the condition is conjugate-linear in `F` and linear in `G`. -/
private theorem isDetectable_conjTranspose_mul_of_mem_span {E : κ → Matrix ι ι ℂ}
    (hD : ∀ k l, Q.IsDetectable ((E k)ᴴ * E l)) {F G : Matrix ι ι ℂ}
    (hF : F ∈ span ℂ (Set.range E)) (hG : G ∈ span ℂ (Set.range E)) :
    Q.IsDetectable (Fᴴ * G) := by
  have h₁ (k : κ) : Q.IsDetectable ((E k)ᴴ * G) := by
    have : span ℂ (Set.range E) ≤ Q.detectableOperators.comap (LinearMap.mulLeft ℂ (E k)ᴴ) :=
      span_le.mpr (Set.range_subset_iff.mpr fun l ↦ by simpa using hD k l)
    simpa using this hG
  have h₂ : span ℂ (Set.range E) ≤ Q.detectableOperators.comap (LinearMap.mulLeft ℂ Gᴴ) :=
    span_le.mpr (Set.range_subset_iff.mpr fun k ↦ by simpa using (h₁ k).conjTranspose)
  have h₃ : Q.IsDetectable (Gᴴ * F) := by simpa using h₂ hF
  simpa using h₃.conjTranspose

end Auxiliary

variable [DecidableEq ι]

variable (Q) in
/-- The code `Q` **corrects** the family of errors `E` when there are finitely many Kraus
operators `R r` of a recovery channel, `∑ r, (R r)ᴴ * R r = 1`, and scalars `l r k` with
`R r (E k ψ) = l r k • ψ` for every `ψ ∈ Q`. -/
def IsCorrectable (E : κ → Matrix ι ι ℂ) : Prop :=
  ∃ (m : ℕ) (R : Fin m → Matrix ι ι ℂ) (l : Fin m → κ → ℂ),
    ∑ r, (R r)ᴴ * R r = 1 ∧ ∀ r k, ∀ ψ ∈ Q, R r *ᵥ (E k *ᵥ ψ) = l r k • ψ

/-- A recovery channel with Kraus operators indexed by any finite type shows correctability. -/
theorem IsCorrectable.of_kraus {E : κ → Matrix ι ι ℂ} {ρ : Type*} [Fintype ρ]
    (R : ρ → Matrix ι ι ℂ) (l : ρ → κ → ℂ) (hR : ∑ r, (R r)ᴴ * R r = 1)
    (h : ∀ r k, ∀ ψ ∈ Q, R r *ᵥ (E k *ᵥ ψ) = l r k • ψ) : Q.IsCorrectable E := by
  let e := Fintype.equivFin ρ
  refine ⟨Fintype.card ρ, fun r ↦ R (e.symm r), fun r ↦ l (e.symm r), ?_,
    fun r k ↦ h (e.symm r) k⟩
  rw [← hR]
  exact e.symm.sum_comp fun r ↦ (R r)ᴴ * R r

/-- A correctable family comes with the Kraus operators `R r` of a recovery channel and the
scalars `l r k` with `R r (E k ψ) = l r k • ψ` for `ψ ∈ Q`. -/
theorem IsCorrectable.exists_kraus {E : κ → Matrix ι ι ℂ} (hE : Q.IsCorrectable E) :
    ∃ (m : ℕ) (R : Fin m → Matrix ι ι ℂ) (l : Fin m → κ → ℂ),
      ∑ r, (R r)ᴴ * R r = 1 ∧ ∀ r k, ∀ ψ ∈ Q, R r *ᵥ (E k *ᵥ ψ) = l r k • ψ :=
  hE

/-- A subfamily of a correctable family is correctable. -/
theorem IsCorrectable.comp {κ' : Type*} {E : κ → Matrix ι ι ℂ} (hE : Q.IsCorrectable E)
    (f : κ' → κ) : Q.IsCorrectable (E ∘ f) := by
  obtain ⟨m, R, l, hR, h⟩ := hE
  exact ⟨m, R, fun r k ↦ l r (f k), hR, fun r k ↦ h r (f k)⟩

/-- The easy direction of the Knill–Laflamme theorem: inserting `1 = ∑ r, (R r)ᴴ * R r` between
`(E k)ᴴ` and `E l` shows that `(E k)ᴴ * E l` acts on the code as `∑ r, star (l r k) * l r l`. -/
theorem IsCorrectable.isDetectable_conjTranspose_mul {E : κ → Matrix ι ι ℂ}
    (hE : Q.IsCorrectable E) (k l : κ) : Q.IsDetectable ((E k)ᴴ * E l) := by
  obtain ⟨m, R, c, hR, h⟩ := hE
  refine ⟨∑ r, star (c r k) * c r l, fun ψ hψ φ hφ ↦ ?_⟩
  calc star ψ ⬝ᵥ ((E k)ᴴ * E l) *ᵥ φ
      = star (E k *ᵥ ψ) ⬝ᵥ ((∑ r, (R r)ᴴ * R r) *ᵥ (E l *ᵥ φ)) := by
        rw [hR, one_mulVec, star_mulVec_dotProduct, mulVec_mulVec]
    _ = ∑ r, star (R r *ᵥ (E k *ᵥ ψ)) ⬝ᵥ (R r *ᵥ (E l *ᵥ φ)) := by
        simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, star_mulVec_dotProduct]
    _ = (∑ r, star (c r k) * c r l) * (star ψ ⬝ᵥ φ) := by
        simp only [h _ _ _ hψ, h _ _ _ hφ, star_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### The converse direction -/

section Converse

variable {K : ℕ} {q : Fin K → ι → ℂ}

/-- The recovery construction of the Knill–Laflamme theorem. Let `q` be an orthonormal family
of `Q` in which the vectors of `Q` expand, and let `F i` be errors that map `Q` isometrically onto
mutually orthogonal subspaces, `⟨F i ψ, F j φ⟩ = δ i j ⟨ψ, φ⟩`. If each error `E k` acts on `Q`
as `∑ i, c i k • F i`, with `⟨F i ψ, E k φ⟩ = c i k ⟨ψ, φ⟩`, then the Kraus operators
`P (F i)ᴴ` and `1 - ∑ i, F i P (F i)ᴴ`, for `P = projOf q`, correct the family `E`. -/
private theorem isCorrectable_of_orthonormal (hq : ∀ a, q a ∈ Q)
    (hqe : ∀ x ∈ Q, ∑ a, (star (q a) ⬝ᵥ x) • q a = x) {m : ℕ} {F : Fin m → Matrix ι ι ℂ}
    (hFF : ∀ i j, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star ψ ⬝ᵥ (((F i)ᴴ * F j) *ᵥ φ) = (if i = j then 1 else 0) * (star ψ ⬝ᵥ φ))
    {E : κ → Matrix ι ι ℂ} (c : Fin m → κ → ℂ)
    (hFE : ∀ i k, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star ψ ⬝ᵥ (((F i)ᴴ * E k) *ᵥ φ) = c i k * (star ψ ⬝ᵥ φ))
    (hEF : ∀ k, ∀ ψ ∈ Q, E k *ᵥ ψ = ∑ i, c i k • (F i *ᵥ ψ)) : Q.IsCorrectable E := by
  set S := ∑ i, F i * projOf q * (F i)ᴴ with hS
  have hSv (x : ι → ℂ) : S *ᵥ x = ∑ i, F i *ᵥ (projOf q *ᵥ ((F i)ᴴ *ᵥ x)) := by
    simp only [S, sum_mulVec, ← mulVec_mulVec]
  -- `S` is a Hermitian idempotent: the projection onto the sum of the subspaces `F i Q`.
  have hSH : Sᴴ = S := by
    simp [S, conjTranspose_sum, conjTranspose_projOf, Matrix.mul_assoc]
  have hSS : S * S = S := by
    refine ext_iff_mulVec.mpr fun x ↦ ?_
    rw [← mulVec_mulVec, hSv (S *ᵥ x), hSv x]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    have hij (j : Fin m) : projOf q *ᵥ ((F i)ᴴ *ᵥ (F j *ᵥ (projOf q *ᵥ ((F j)ᴴ *ᵥ x)))) =
        if i = j then projOf q *ᵥ ((F j)ᴴ *ᵥ x) else 0 := by
      rw [mulVec_mulVec _ (F i)ᴴ (F j),
        projOf_mulVec_mulVec hq hqe (hFF i j) (projOf_mulVec_mem hq _)]
      split_ifs <;> simp only [one_smul, zero_smul]
    simp only [mulVec_sum, hij, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine IsCorrectable.of_kraus (ρ := Option (Fin m))
    (fun r ↦ r.elim (1 - S) fun i ↦ projOf q * (F i)ᴴ) (fun r k ↦ r.elim 0 fun i ↦ c i k) ?_ ?_
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, conjTranspose_sub, conjTranspose_one, hSH,
      conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_projOf]
    have hsum : ∑ i, F i * projOf q * (projOf q * (F i)ᴴ) = S := by
      simp only [hS, ← Matrix.mul_assoc, Matrix.mul_assoc _ (projOf q) (projOf q),
        projOf_mul_projOf hq hqe]
    rw [hsum]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hSS]
    abel
  · rintro (_ | i) k ψ hψ
    · rw [Option.elim_none, Option.elim_none, sub_mulVec, one_mulVec, hSv, zero_smul,
        sub_eq_zero]
      conv_lhs => rw [hEF k ψ hψ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVec_mulVec _ (F i)ᴴ (E k), projOf_mulVec_mulVec hq hqe (hFE i k) hψ, mulVec_smul]
    · simpa [mulVec_mulVec, Matrix.mul_assoc] using projOf_mulVec_mulVec hq hqe (hFE i k) hψ

/-- The converse direction of the Knill–Laflamme theorem for a nonzero code. For a unit vector
`ψ₀` of the code, every `Fᴴ * G` with `F, G` in the span `V` of the family acts on the code as
the scalar `⟨F ψ₀, G ψ₀⟩`. An orthonormal basis `u i` of the subspace `V ψ₀` lifts to errors `F i`
in `V` with `F i ψ₀ = u i`, and these satisfy the hypotheses of the recovery construction. -/
private theorem isCorrectable_of_isDetectable_of_ne_bot (hQ : Q ≠ ⊥) {E : κ → Matrix ι ι ℂ}
    (hD : ∀ k l, Q.IsDetectable ((E k)ᴴ * E l)) : Q.IsCorrectable E := by
  obtain ⟨q, hq, hqo, hqe⟩ := exists_orthonormal_expansion Q
  obtain ⟨a⟩ : Nonempty (Fin (finrank ℂ Q)) := by
    by_contra h
    obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero_of_ne_bot hQ
    exact hx0 (by simpa [not_nonempty_iff.mp h] using (hqe x hx).symm)
  have hψ₀1 : star (q a) ⬝ᵥ q a = 1 := by simpa using hqo a a
  set V := span ℂ (Set.range E)
  have hEV (k : κ) : E k ∈ V := subset_span ⟨k, rfl⟩
  have hB {F G : Matrix ι ι ℂ} (hF : F ∈ V) (hG : G ∈ V) {ψ φ : ι → ℂ} (hψ : ψ ∈ Q)
      (hφ : φ ∈ Q) :
      star ψ ⬝ᵥ ((Fᴴ * G) *ᵥ φ) = (star (F *ᵥ q a) ⬝ᵥ (G *ᵥ q a)) * (star ψ ⬝ᵥ φ) := by
    rw [(isDetectable_conjTranspose_mul_of_mem_span hD hF hG).dotProduct_mulVec_eq (hq a)
      hψ₀1 hψ hφ, star_mulVec_dotProduct, mulVec_mulVec]
  -- evaluation at `ψ₀ = q a`
  let L : Matrix ι ι ℂ →ₗ[ℂ] ι → ℂ :=
    { toFun M := M *ᵥ q a
      map_add' M N := add_mulVec M N (q a)
      map_smul' c M := smul_mulVec c M (q a) }
  have hL (M : Matrix ι ι ℂ) : L M = M *ᵥ q a := rfl
  obtain ⟨u, hu, huo, hue⟩ := exists_orthonormal_expansion (V.map L)
  choose F hFV hFu using fun i ↦ mem_map.mp (hu i)
  simp only [hL] at hFu
  refine isCorrectable_of_orthonormal hq hqe (F := F) (fun i j ψ hψ φ hφ ↦ ?_)
    (fun i k ↦ star (u i) ⬝ᵥ (E k *ᵥ q a)) (fun i k ψ hψ φ hφ ↦ ?_) (fun k ψ hψ ↦ ?_)
  · rw [hB (hFV i) (hFV j) hψ hφ, hFu i, hFu j, huo i j]
  · rw [hB (hFV i) (hEV k) hψ hφ, hFu i]
  -- `E k` and its expansion in the `F i` agree at `ψ₀`, hence on the whole code
  set H := E k - ∑ i, (star (u i) ⬝ᵥ (E k *ᵥ q a)) • F i
  have hHV : H ∈ V := V.sub_mem (hEV k) (V.sum_mem fun i _ ↦ V.smul_mem _ (hFV i))
  have hH0 : H *ᵥ q a = 0 := by
    simp only [H, sub_mulVec, sum_mulVec, smul_mulVec, hFu, sub_eq_zero]
    simpa [hL] using (hue _ (mem_map_of_mem (f := L) (hEV k))).symm
  -- `‖H ψ‖² = ⟨H ψ₀, H ψ₀⟩ ⟨ψ, ψ⟩ = 0`, so `H ψ = 0`
  have hHψ : star (H *ᵥ ψ) ⬝ᵥ (H *ᵥ ψ) = 0 := by
    simp [star_mulVec_dotProduct, mulVec_mulVec, hB hHV hHV hψ hψ, hH0]
  simpa [H, sub_mulVec, sum_mulVec, smul_mulVec, sub_eq_zero] using
    dotProduct_star_self_eq_zero.mp hHψ

end Converse

/-- **The Knill–Laflamme theorem**: a code corrects a family of errors if and only if every
product `(E k)ᴴ * E l` is detectable. -/
theorem isCorrectable_iff_isDetectable {E : κ → Matrix ι ι ℂ} :
    Q.IsCorrectable E ↔ ∀ k l, Q.IsDetectable ((E k)ᴴ * E l) := by
  refine ⟨IsCorrectable.isDetectable_conjTranspose_mul, fun hD ↦ ?_⟩
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · refine IsCorrectable.of_kraus (ρ := Unit) (fun _ ↦ 1) (fun _ _ ↦ 0) (by simp) ?_
    rintro - k ψ hψ
    simp [(mem_bot ℂ).mp hψ]
  · exact isCorrectable_of_isDetectable_of_ne_bot hQ hD

/-- **The Knill–Laflamme theorem**: a code `Q` corrects a family of errors `E` if and only if
there are scalars `c k l` with `⟨E k ψ, E l φ⟩ = c k l ⟨ψ, φ⟩` for all `ψ, φ ∈ Q`. -/
theorem isCorrectable_iff {E : κ → Matrix ι ι ℂ} :
    Q.IsCorrectable E ↔ ∃ c : κ → κ → ℂ, ∀ k l, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E k *ᵥ ψ) ⬝ᵥ (E l *ᵥ φ) = c k l * (star ψ ⬝ᵥ φ) := by
  simp only [isCorrectable_iff_isDetectable, isDetectable_iff, star_mulVec_dotProduct,
    mulVec_mulVec, Classical.skolem]

/-- A family of errors is correctable exactly when its linear span is. -/
theorem isCorrectable_span_iff {E : κ → Matrix ι ι ℂ} :
    Q.IsCorrectable (fun F : span ℂ (Set.range E) ↦ (F : Matrix ι ι ℂ)) ↔ Q.IsCorrectable E := by
  simp only [isCorrectable_iff_isDetectable]
  exact ⟨fun h k l ↦ h ⟨E k, subset_span ⟨k, rfl⟩⟩ ⟨E l, subset_span ⟨l, rfl⟩⟩,
    fun h F G ↦ isDetectable_conjTranspose_mul_of_mem_span h F.property G.property⟩

/-- A code of dimension at most one corrects every family of errors. -/
theorem isCorrectable_of_finrank_le_one (hQ : finrank ℂ Q ≤ 1) (E : κ → Matrix ι ι ℂ) :
    Q.IsCorrectable E :=
  isCorrectable_iff_isDetectable.mpr fun _ _ ↦ isDetectable_of_finrank_le_one hQ _

end Submodule
