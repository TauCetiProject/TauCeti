/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
public import TauCeti.LinearAlgebra.Projectivization.Coprime
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Scalar
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# When two cusps of `K₀(𝔫)` are equivalent

Let `A` be a commutative ring and `𝔫` an ideal of `A`. The congruence level
`K₀(𝔫) = {(α β; c d) ∈ GL₂(A) : c ∈ 𝔫}` acts on column vectors. This file decides when it carries
one coprime pair `v = (a, b)` to another `w = (a', b')`. Two invariants are attached to `v`:

* the ideal `𝔡 = (b) + 𝔫`, which every element of `K₀(𝔫)` preserves, and
* the product `a b` modulo `𝔡² + 𝔫`, which an element `γ` multiplies by `det γ`.

Indeed `(γ v)₀ (γ v)₁ - det γ · a b = α c a² + 2 β c a b + β d b²`, and here `c ∈ 𝔫` and
`b² ∈ 𝔡²`. Conversely, if `v` and `w` have the same ideal `𝔡` and `a b ≡ u a' b'` modulo
`𝔡² + 𝔫` for a unit `u`, then `γ = g' (α β; 0 δ) g⁻¹` does it for suitable `α, β, δ`, where `g`
and `g'` are matrices of determinant one with first columns `v` and `w`. Its lower-left entry is
`α b' x - δ b x' - β b b'`, for `x a + y b = 1` and `x' a' + y' b' = 1`. Multiplied by `a a'` this
is `α a' b' - δ a b` modulo `b b'`, and `a a'` is invertible modulo `(b b') + 𝔫 = 𝔡² + 𝔫`.

So `K₀(𝔫) v = w` for some element exactly when the two invariants agree up to a unit
(`TauCeti.GL2K0.exists_smul_eq_iff`). For the determinant-one part `K₀(𝔫) ∩ SL₂(A)`, which
carries `v` to `w` only up to a scalar `t`, the unit must be a square, since rescaling by `t`
multiplies `a' b'` by `t²` (`TauCeti.GL2K0.exists_toGL_smul_eq_units_smul_iff`). Everything here
holds over an arbitrary commutative ring.

For a subring `A` of a field `K`, coprime pairs are the coprime representatives of points of
`ℙ¹(K)`, unique up to a unit of `A`. So the same invariants decide when two points of `ℙ¹(K)`
are in one orbit of the image of `K₀(𝔫)` in `GL₂(K)`, or of its determinant-one part: when they
are the same *cusp*. For the ring of integers of an imaginary quadratic field of class number
one, every point has such a representative, and these are the cusps of the Bianchi congruence
subgroups `Γ₀(𝔫)` and `Γ₀(𝔫) ∩ SL₂`.

## Main results

* `TauCeti.GL2K0.span_smul_apply_one_sup`: `K₀(𝔫)` preserves the ideal `(b) + 𝔫`.
* `TauCeti.GL2K0.smul_mul_smul_sub_det_mem`: `γ ∈ K₀(𝔫)` multiplies `a b` by `det γ` modulo
  `𝔡² + 𝔫`.
* `TauCeti.GL2K0.exists_smul_eq_iff`: the criterion for `K₀(𝔫)`.
* `TauCeti.GL2K0.exists_toGL_smul_eq_units_smul_iff`: the criterion for `K₀(𝔫) ∩ SL₂(A)`.
* `TauCeti.GL2K0.orbitRel_map_mk_iff`, `TauCeti.GL2K0.orbitRel_map_comap_toGL_mk_iff`: the
  criteria for points of `ℙ¹(K)` with coprime representatives.

## References

* J. Cremona, *Hyperbolic tessellations, modular symbols, and elliptic curves over complex
  quadratic fields*, Compositio Math. 51 (1984), §2.1, Lemma 2.1.5, in the rational case.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, §3.8.
-/

public section

open Matrix Ideal MulAction Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace TauCeti

variable {A : Type*} [CommRing A] {𝔫 : Ideal A}

namespace GL2K0

/-- **`K₀(𝔫)` preserves the ideal `(b) + 𝔫`** of a vector `(a, b)`: the second coordinate of
`γ (a, b)` is `c a + d b` with `c ∈ 𝔫`, and the same holds for `γ⁻¹`. -/
theorem span_smul_apply_one_sup {γ : GL (Fin 2) A} (hγ : γ ∈ GL2K0 𝔫) (v : Fin 2 → A) :
    span {(γ • v) 1} ⊔ 𝔫 = span {v 1} ⊔ 𝔫 := by
  suffices h : ∀ γ ∈ GL2K0 𝔫, ∀ v : Fin 2 → A, span {(γ • v) 1} ⊔ 𝔫 ≤ span {v 1} ⊔ 𝔫 from
    le_antisymm (h γ hγ v) (by simpa using h γ⁻¹ (inv_mem hγ) (γ • v))
  intro γ hγ v
  rw [sup_le_iff, span_le, Set.singleton_subset_iff, GeneralLinearGroup.smul_fin_two_apply]
  exact ⟨add_mem (mem_sup_right (mul_mem_right _ _ (mem_iff.mp hγ)))
    (mem_sup_left (mul_mem_left _ _ (mem_span_singleton_self _))), le_sup_right⟩

/-- **`K₀(𝔫)` multiplies `a b` by the determinant.** An element `γ` of `K₀(𝔫)` multiplies the
product of the coordinates of `v` by `det γ`, modulo `𝔡² + 𝔫` for the ideal `𝔡 = (v₁) + 𝔫`. -/
theorem smul_mul_smul_sub_det_mem {γ : GL (Fin 2) A} (hγ : γ ∈ GL2K0 𝔫)
    (v : Fin 2 → A) :
    (γ • v) 0 * (γ • v) 1 - (γ : Matrix (Fin 2) (Fin 2) A).det * (v 0 * v 1) ∈
      (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  have hc := mem_iff.mp hγ
  have hb : v 1 * v 1 ∈ (span {v 1} ⊔ 𝔫) ^ 2 := by
    rw [sq]
    exact mul_mem_mul (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_left (mem_span_singleton_self _))
  have key : (γ • v) 0 * (γ • v) 1 - (γ : Matrix (Fin 2) (Fin 2) A).det * (v 0 * v 1) =
      (γ 0 0 * v 0 * v 0 + 2 * γ 0 1 * v 0 * v 1) * γ 1 0 + γ 0 1 * γ 1 1 * (v 1 * v 1) := by
    rw [GeneralLinearGroup.smul_fin_two_apply, GeneralLinearGroup.smul_fin_two_apply, det_fin_two]
    ring
  rw [key]
  exact add_mem (mem_sup_right (mul_mem_left _ _ hc)) (mem_sup_left (mul_mem_left _ _ hb))

/-- **The matrix realising the criterion.** If `v = (a, b)` and `w = (a', b')` are coprime pairs
with `(b) + 𝔫 = (b') + 𝔫 = 𝔡` and `δ a b - α a' b' ∈ 𝔡² + 𝔫`, then some matrix of determinant
`α δ` with lower-left entry in `𝔫` carries `v` to `α w`. It is `g' (α β; 0 δ) g⁻¹`, where `g` and
`g'` have determinant one and first columns `v` and `w`. -/
private theorem exists_matrix_mulVec_eq {v w : Fin 2 → A} (hv : IsCoprime (v 0) (v 1))
    (hw : IsCoprime (w 0) (w 1)) (h𝔡 : span {v 1} ⊔ 𝔫 = span {w 1} ⊔ 𝔫) (α δ : A)
    (h : δ * (v 0 * v 1) - α * (w 0 * w 1) ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫) :
    ∃ M : Matrix (Fin 2) (Fin 2) A, M.det = α * δ ∧ M 1 0 ∈ 𝔫 ∧ M *ᵥ v = α • w := by
  obtain ⟨x, y, hxy⟩ := id hv
  obtain ⟨x', y', hxy'⟩ := id hw
  set J := span {v 1 * w 1} ⊔ 𝔫
  have hvJ : v 1 ∈ span {w 1} ⊔ 𝔫 := h𝔡 ▸ mem_sup_left (mem_span_singleton_self _)
  have hwJ : w 1 ∈ span {v 1} ⊔ 𝔫 := h𝔡.symm ▸ mem_sup_left (mem_span_singleton_self _)
  -- `J = (b b') + 𝔫` contains `((b) + 𝔫) ((b') + 𝔫) = 𝔡² + 𝔫`, and in particular `b²` and `b'²`.
  have hle : (span {v 1} ⊔ 𝔫) * (span {w 1} ⊔ 𝔫) ≤ J := by
    simpa only [span_singleton_mul_span_singleton] using sup_mul_sup_le (span {v 1}) (span {w 1}) 𝔫
  have hbb : v 1 * v 1 ∈ J := hle (mul_mem_mul (mem_sup_left (mem_span_singleton_self _)) hvJ)
  have hbb' : w 1 * w 1 ∈ J := hle (mul_mem_mul hwJ (mem_sup_left (mem_span_singleton_self _)))
  have hJ : (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 ≤ J := by
    refine sup_le ?_ le_sup_right
    rw [sq]
    nth_rw 2 [h𝔡]
    exact hle
  -- The lower-left entry of `g' (α β; 0 δ) g⁻¹` is `X - β b b'`, and `X ∈ J`, since `a a'` is
  -- coprime to `b² ∈ J` and `b'² ∈ J`.
  set X := α * w 1 * x - δ * v 1 * x'
  have hX : X ∈ J := by
    refine mem_of_mul_mem_of_isCoprime (hw.mul_right hw) hbb'
      (mem_of_mul_mem_of_isCoprime (hv.mul_right hv) hbb ?_)
    have : v 0 * (w 0 * X) = -(δ * (v 0 * v 1) - α * (w 0 * w 1)) +
        (δ * v 0 * y' - α * w 0 * y) * (v 1 * w 1) := by
      simp only [X]
      linear_combination (α * w 0 * w 1) * hxy - (δ * v 0 * v 1) * hxy'
    exact this ▸ add_mem (neg_mem (hJ h))
      (mul_mem_left _ _ (mem_sup_left (mem_span_singleton_self _)))
  obtain ⟨β, n, hn, hβ⟩ := mem_span_singleton_sup.mp hX
  refine ⟨!![w 0 * α * x - (w 0 * β - y' * δ) * v 1, w 0 * α * y + (w 0 * β - y' * δ) * v 0;
      w 1 * α * x - (w 1 * β + x' * δ) * v 1, w 1 * α * y + (w 1 * β + x' * δ) * v 0], ?_, ?_, ?_⟩
  · rw [det_fin_two_of]
    linear_combination (α * δ * (x' * w 0 + y' * w 1)) * hxy + (α * δ) * hxy'
  · simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    convert hn using 1
    linear_combination -hβ
  · ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (α * w 0) * hxy
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (α * w 1) * hxy

/-- **When `K₀(𝔫)` carries one coprime pair to another.** For coprime pairs `v = (a, b)` and
`w = (a', b')`, some `γ ∈ K₀(𝔫)` satisfies `γ v = w` exactly when `(b) + 𝔫 = (b') + 𝔫 = 𝔡` and
`a b ≡ u a' b'` modulo `𝔡² + 𝔫` for some unit `u`. -/
theorem exists_smul_eq_iff {v w : Fin 2 → A} (hv : IsCoprime (v 0) (v 1))
    (hw : IsCoprime (w 0) (w 1)) :
    (∃ γ ∈ GL2K0 𝔫, γ • v = w) ↔ span {v 1} ⊔ 𝔫 = span {w 1} ⊔ 𝔫 ∧
      ∃ u : Aˣ, v 0 * v 1 - u * (w 0 * w 1) ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨(span_smul_apply_one_sup hγ v).symm, (GeneralLinearGroup.det γ)⁻¹, ?_⟩
    have hdet : ((GeneralLinearGroup.det γ)⁻¹ : Aˣ) * (γ : Matrix (Fin 2) (Fin 2) A).det = 1 := by
      rw [← GeneralLinearGroup.val_det_apply, Units.inv_mul]
    have := mul_mem_left _ (-((GeneralLinearGroup.det γ)⁻¹ : Aˣ) : A)
      (smul_mul_smul_sub_det_mem hγ v)
    convert this using 1
    linear_combination (-(v 0 * v 1)) * hdet
  · rintro ⟨h𝔡, u, hu⟩
    obtain ⟨M, hdet, hM, hMv⟩ := exists_matrix_mulVec_eq hv hw h𝔡 1 (u⁻¹ : Aˣ)
      (by convert mul_mem_left _ ((u⁻¹ : Aˣ) : A) hu using 1; simp [mul_sub, ← mul_assoc])
    refine ⟨GeneralLinearGroup.mk'' M (by simp [hdet]), mem_iff.mpr hM, ?_⟩
    simpa [Units.smul_def, smul_eq_mulVec] using hMv

/-- **When `K₀(𝔫) ∩ SL₂(A)` carries one coprime pair to a multiple of another.** For coprime pairs
`v = (a, b)` and `w = (a', b')`, some `γ ∈ SL₂(A)` with lower-left entry in `𝔫` satisfies
`γ v = t w` for a unit `t` exactly when `(b) + 𝔫 = (b') + 𝔫 = 𝔡` and `a b ≡ u² a' b'` modulo
`𝔡² + 𝔫` for some unit `u`. -/
theorem exists_toGL_smul_eq_units_smul_iff {v w : Fin 2 → A} (hv : IsCoprime (v 0) (v 1))
    (hw : IsCoprime (w 0) (w 1)) :
    (∃ γ : SL(2, A), γ.toGL ∈ GL2K0 𝔫 ∧ ∃ t : Aˣ, γ.toGL • v = t • w) ↔
      span {v 1} ⊔ 𝔫 = span {w 1} ⊔ 𝔫 ∧
        ∃ u : Aˣ, v 0 * v 1 - (u : A) ^ 2 * (w 0 * w 1) ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  constructor
  · rintro ⟨γ, hγ, t, ht⟩
    have h0 : (γ.toGL • v) 0 = t * w 0 := by rw [ht]; simp [Units.smul_def]
    have h1 : (γ.toGL • v) 1 = t * w 1 := by rw [ht]; simp [Units.smul_def]
    refine ⟨?_, t, ?_⟩
    · rw [← span_smul_apply_one_sup hγ v, h1, span_singleton_mul_left_unit t.isUnit]
    · have := neg_mem (smul_mul_smul_sub_det_mem hγ v)
      have hdet : ((γ.toGL : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).det = 1 := by simp
      rw [h0, h1, hdet] at this
      convert this using 1
      ring
  · rintro ⟨h𝔡, u, hu⟩
    obtain ⟨M, hdet, hM, hMv⟩ := exists_matrix_mulVec_eq hv hw h𝔡 u (u⁻¹ : Aˣ)
      (by convert mul_mem_left _ ((u⁻¹ : Aˣ) : A) hu using 1; simp [mul_sub, ← mul_assoc, sq])
    obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, A), (γ : Matrix (Fin 2) (Fin 2) A) = M :=
      ⟨⟨M, by simp [hdet]⟩, rfl⟩
    refine ⟨γ, mem_iff.mpr ?_, u, ?_⟩
    · rwa [SpecialLinearGroup.coe_GL_coe_matrix, hγ]
    · rw [Units.smul_def, SpecialLinearGroup.coe_GL_coe_matrix, hγ, smul_eq_mulVec, Units.smul_def]
      exact hMv

variable {K : Type*} [Field K] [Algebra A K] [FaithfulSMul A K]

/-- Two points `[v]` and `[w]` of `ℙ¹(K)` with coprime representatives lie in one orbit of the
image of a subgroup `Γ` of `GL₂(A)` exactly when some `γ ∈ Γ` carries `v` to a unit multiple of
`w`, since coprime representatives are unique up to a unit. -/
private theorem orbitRel_map_mk_iff_exists_smul_eq_units_smul (Γ : Subgroup (GL (Fin 2) A))
    {v w : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)) :
    orbitRel (Γ.map (GeneralLinearGroup.map (algebraMap A K))) (ℙ K (Fin 2 → K))
        (mk K (algebraMap A K ∘ w) hw.algebraMap_comp_ne_zero)
        (mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero) ↔
      ∃ γ ∈ Γ, ∃ t : Aˣ, γ • v = t • w := by
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨γ, hγ, hg⟩ := Subgroup.mem_map.mp g.property
    rw [Subgroup.smul_def, ← hg, smul_mk] at h
    simp only [← GeneralLinearGroup.comp_smul_eq_map_smul] at h
    obtain ⟨u, hu⟩ :=
      (mk_algebraMap_comp_eq_mk_iff_of_isCoprime (GeneralLinearGroup.isCoprime_smul γ hv) hw).1 h
    exact ⟨γ, hγ, u, hu.symm⟩
  · rintro ⟨γ, hγ, t, ht⟩
    refine ⟨⟨_, Subgroup.mem_map_of_mem _ hγ⟩, ?_⟩
    rw [Subgroup.mk_smul, smul_mk]
    simp only [← GeneralLinearGroup.comp_smul_eq_map_smul]
    exact (mk_algebraMap_comp_eq_mk_iff_of_isCoprime
      (GeneralLinearGroup.isCoprime_smul γ hv) hw).2 ⟨t, ht.symm⟩

/-- **When two points of `ℙ¹(K)` are equivalent under `K₀(𝔫)`.** For coprime pairs `v = (a, b)` and
`w = (a', b')` over a subring `A` of a field `K`, the points `[v]` and `[w]` of `ℙ¹(K)` lie
in one orbit of the image of `K₀(𝔫)` in `GL₂(K)` exactly when `(b) + 𝔫 = (b') + 𝔫 = 𝔡` and
`a b ≡ u a' b'` modulo `𝔡² + 𝔫` for some unit `u`. -/
theorem orbitRel_map_mk_iff {v w : Fin 2 → A} (hv : IsCoprime (v 0) (v 1))
    (hw : IsCoprime (w 0) (w 1)) :
    orbitRel ((GL2K0 𝔫).map (GeneralLinearGroup.map (algebraMap A K))) (ℙ K (Fin 2 → K))
        (mk K (algebraMap A K ∘ w) hw.algebraMap_comp_ne_zero)
        (mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero) ↔
      span {v 1} ⊔ 𝔫 = span {w 1} ⊔ 𝔫 ∧
        ∃ u : Aˣ, v 0 * v 1 - u * (w 0 * w 1) ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  rw [← exists_smul_eq_iff hv hw, orbitRel_map_mk_iff_exists_smul_eq_units_smul _ hv hw]
  constructor
  · -- The unit multiple is absorbed by a scalar matrix, which lies in `K₀(𝔫)`.
    rintro ⟨γ, hγ, u, hu⟩
    refine ⟨GeneralLinearGroup.scalar (Fin 2) u⁻¹ * γ, mul_mem (scalar_mem 𝔫 u⁻¹) hγ, ?_⟩
    rw [mul_smul, hu]
    ext i
    simp [GeneralLinearGroup.scalar, Units.smul_def, smul_eq_mulVec]
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, 1, (one_smul _ _).symm⟩

/-- **When two points of `ℙ¹(K)` are equivalent under `K₀(𝔫) ∩ SL₂(A)`.** For coprime pairs
`v = (a, b)` and `w = (a', b')` over a subring `A` of a field `K`, the points `[v]` and
`[w]` of `ℙ¹(K)` lie in one orbit of the image in `GL₂(K)` of the matrices of `SL₂(A)` with
lower-left entry in `𝔫` exactly when `(b) + 𝔫 = (b') + 𝔫 = 𝔡` and `a b ≡ u² a' b'` modulo
`𝔡² + 𝔫` for some unit `u`. -/
theorem orbitRel_map_comap_toGL_mk_iff {v w : Fin 2 → A} (hv : IsCoprime (v 0) (v 1))
    (hw : IsCoprime (w 0) (w 1)) :
    orbitRel (((GL2K0 𝔫).comap SpecialLinearGroup.toGL).map
          ((GeneralLinearGroup.map (algebraMap A K)).comp SpecialLinearGroup.toGL))
        (ℙ K (Fin 2 → K)) (mk K (algebraMap A K ∘ w) hw.algebraMap_comp_ne_zero)
        (mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero) ↔
      span {v 1} ⊔ 𝔫 = span {w 1} ⊔ 𝔫 ∧
        ∃ u : Aˣ, v 0 * v 1 - (u : A) ^ 2 * (w 0 * w 1) ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  rw [← exists_toGL_smul_eq_units_smul_iff hv hw, ← Subgroup.map_map,
    orbitRel_map_mk_iff_exists_smul_eq_units_smul _ hv hw]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, h⟩
    exact ⟨γ, hγ, h⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, h⟩

end GL2K0

end TauCeti
