/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
-- Non-public, used only in the proofs: products of similitudes acting on vectors, the entries of
-- `J`, and the Levi embedding, which gives similitudes permuting the basis vectors.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# The Klingen cocharacters of the symplectic similitude group

For an index `a : l ⊕ l` let `μ_a(c)` be the diagonal similitude of `GSp(l ⊕ l)` with entry `c²` at
`a`, entry `1` at the paired index `a.swap`, and entry `c` at all the other indices. Its multiplier
is `c²`. For `a = inl i` the parabolic subgroup attached to the cocharacter `μ_a` is the Klingen
parabolic subgroup, the stabiliser of the line of `e_a`. In `GSp₄`, in the order `e₀, e₁, f₁, f₀` of
the basis, `μ_{inl 0}(p) = diag(p², p, p, 1)`; its double coset is the Hecke operator at `p` at
Klingen level. The Weyl group permutes the cocharacters `μ_a`: a similitude that maps the lines of
`e_a` and `e_{a.swap}` to those of `e_b` and `e_{b.swap}` conjugates `μ_a` to `μ_b`
(`TauCeti.GSp.map_mul_klingenCocharacter_eq`).

Let `R → K` be an injective homomorphism of commutative rings, and let `ϖ : R` have invertible image
`π` in `K`, for instance a uniformizer of a discrete valuation ring with field of fractions `K`. For
`h ∈ GSp(R)`, the conjugate `μ_a(π)⁻¹ h μ_a(π)` has entries in `R` exactly when the entries of the
`a.swap`-th column of `h` are divisible by `ϖ²` at `a` and by `ϖ` at the indices different from `a`
and `a.swap` (`TauCeti.GSp.exists_klingenCocharacter_mul_map_eq_iff`). A condition on the `a`-th row
of `h` is not needed, because `h` preserves orthogonality.

## Main definitions

* `TauCeti.GSp.klingenWeight`: the exponent `2`, `1` or `0` of `c` in the diagonal entries of
  `μ_a(c)`.
* `TauCeti.GSp.klingenCocharacter`: the cocharacter `μ_a : Rˣ →* GSp(l ⊕ l, R)`.

## Main results

* `TauCeti.GSp.map_mul_klingenCocharacter_eq`: similitudes that conjugate `μ_a` to `μ_b`, and
  `TauCeti.GSp.exists_mulVec_single_eq_single_and_swap`: they exist for `a = inl i` and every `b`.
* `TauCeti.GSp.exists_klingenCocharacter_mul_map_eq_iff`,
  `TauCeti.GSp.exists_map_mul_klingenCocharacter_eq_iff`: the similitudes over `R` whose conjugates
  by `μ_a(π)⁻¹` and by `μ_a(π)` have entries in `R`.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, §5.1.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

variable {l : Type*} [DecidableEq l]

/-! ### The weights -/

/-- The **weights of the Klingen cocharacter** `μ_a`: the exponent of `c` in the `b`-th diagonal
entry of `μ_a(c)`, which is `2` for `b = a`, `0` for `b = a.swap` and `1` otherwise. -/
def klingenWeight (a b : l ⊕ l) : ℕ :=
  if b = a then 2 else if b = a.swap then 0 else 1

/-- The definition of the weights of `μ_a`. -/
theorem klingenWeight_def (a b : l ⊕ l) :
    klingenWeight a b = if b = a then 2 else if b = a.swap then 0 else 1 :=
  (rfl)

/-- The weight of `μ_a` at `a` is `2`. -/
@[simp]
theorem klingenWeight_self (a : l ⊕ l) : klingenWeight a a = 2 := by simp [klingenWeight]

/-- The weight of `μ_a` at `b` is `0` exactly for `b = a.swap`. -/
@[simp]
theorem klingenWeight_eq_zero_iff {a b : l ⊕ l} : klingenWeight a b = 0 ↔ b = a.swap := by
  rcases a with a | a <;> rcases b with b | b <;> simp [klingenWeight, ite_eq_iff]

/-- The weight of `μ_a` at `a.swap` is `0`. -/
@[simp]
theorem klingenWeight_swap_right (a : l ⊕ l) : klingenWeight a a.swap = 0 :=
  klingenWeight_eq_zero_iff.2 rfl

/-- The weight of `μ_a` at the indices different from `a` and `a.swap` is `1`. -/
theorem klingenWeight_of_ne {a b : l ⊕ l} (h : b ≠ a) (h' : b ≠ a.swap) :
    klingenWeight a b = 1 := by
  simp [klingenWeight, h, h']

/-- The weights of `μ_a` are at most `2`. -/
theorem klingenWeight_le_two (a b : l ⊕ l) : klingenWeight a b ≤ 2 := by
  rw [klingenWeight_def]
  split_ifs <;> simp

/-- The weights of `μ_a` at the indices different from `a` are at most `1`. -/
theorem klingenWeight_le_one_of_ne {a b : l ⊕ l} (h : b ≠ a) : klingenWeight a b ≤ 1 := by
  rw [klingenWeight_def, ite_eq_right h]
  split_ifs <;> simp

/-- The weights of `μ_a` at paired indices add up to `2`. -/
theorem klingenWeight_add_swap (a b : l ⊕ l) : klingenWeight a b + klingenWeight a b.swap = 2 := by
  rcases a with a | a <;> rcases b with b | b <;> by_cases h : b = a <;> simp [klingenWeight, h]

/-- The weights of `μ_{a.swap}` are those of `μ_a` at the paired indices. -/
theorem klingenWeight_swap_left (a b : l ⊕ l) :
    klingenWeight a.swap b = klingenWeight a b.swap := by
  rcases a with a | a <;> rcases b with b | b <;> simp [klingenWeight]

variable [Fintype l]

/-- The weights of `μ_a` add up to `2g`, where `g` is the number of elements of `l`. -/
theorem sum_klingenWeight (a : l ⊕ l) : ∑ b, klingenWeight a b = 2 * Fintype.card l := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact (Fintype.sum_congr _ _ fun b ↦ klingenWeight_add_swap a (Sum.inl b)).trans
    (by simp [mul_comm])

/-! ### The cocharacters -/

variable {R : Type*} [CommRing R]

variable (l R) in
/-- The **Klingen cocharacter** `μ_a : Rˣ →* GSp(l ⊕ l, R)`: the similitude `μ_a(c)` is diagonal
with entry `c²` at `a`, `1` at `a.swap` and `c` at the other indices. -/
noncomputable def klingenCocharacter (a : l ⊕ l) : Rˣ →* GSp l R where
  toFun c := ofMatrix (diagonal fun b ↦ (c : R) ^ klingenWeight a b) (c ^ 2) <| by
    ext b d
    rw [diagonal_transpose, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    obtain rfl | h := eq_or_ne d b.swap
    · rw [mul_right_comm, ← pow_add, klingenWeight_add_swap, Units.val_pow_eq_pow_val]
    · rw [J_apply_eq_zero_of_ne_swap l R h, mul_zero, zero_mul, mul_zero]
  map_one' := Subtype.ext <| Units.ext <| by simp
  map_mul' c d := Subtype.ext <| Units.ext <| by simp [mul_pow]

/-- The matrix of `μ_a(c)`. -/
@[simp]
theorem coe_klingenCocharacter (a : l ⊕ l) (c : Rˣ) :
    ((klingenCocharacter l R a c : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      diagonal fun b ↦ (c : R) ^ klingenWeight a b :=
  coe_ofMatrix _ _ _

/-- The multiplier of `μ_a(c)` is `c²`. -/
@[simp]
theorem multiplier_klingenCocharacter [Nonempty l] (a : l ⊕ l) (c : Rˣ) :
    multiplier l R (klingenCocharacter l R a c) = c ^ 2 :=
  multiplier_ofMatrix _ _ _

/-- The product of `μ_a(c)` and `μ_{a.swap}(c)` is the scalar matrix `c²`. -/
theorem klingenCocharacter_mul_klingenCocharacter_swap (a : l ⊕ l) (c : Rˣ) :
    klingenCocharacter l R a c * klingenCocharacter l R a.swap c = scalar (c ^ 2) := by
  refine Subtype.ext (Units.ext ?_)
  rw [Subgroup.coe_mul, Units.val_mul, coe_klingenCocharacter, coe_klingenCocharacter,
    diagonal_mul_diagonal]
  simp [← pow_add, klingenWeight_swap_left, klingenWeight_add_swap, diagonal_pow, Pi.pow_def]

/-- The Klingen cocharacters commute with change of value ring. -/
@[simp]
theorem map_klingenCocharacter {S : Type*} [CommRing S] (f : R →+* S) (a : l ⊕ l) (c : Rˣ) :
    map l f (klingenCocharacter l R a c) = klingenCocharacter l S a (Units.map f c) := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  obtain rfl | h := eq_or_ne i j <;> simp [*]

/-- **Conjugation of the Klingen cocharacters.** If a similitude `M` over `R` maps the lines of
`e_a` and `e_{a.swap}` to those of `e_b` and `e_{b.swap}`, then it conjugates `μ_a` to `μ_b`, over
every ring to which `R` maps. -/
theorem map_mul_klingenCocharacter_eq {S : Type*} [CommRing S] (f : R →+* S) {M : GSp l R}
    {a b : l ⊕ l} {u v : R}
    (hM : ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single a 1 = Pi.single b u)
    (hM' : ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single a.swap 1 =
      Pi.single b.swap v) (c : Sˣ) :
    map l f M * klingenCocharacter l S a c = klingenCocharacter l S b c * map l f M := by
  rw [mulVec_single_one] at hM hM'
  have hMb (k) (hk : k ≠ b) : (M : GL (l ⊕ l) R).val k a = 0 := by simpa [hk] using congrFun hM k
  have hMb' (k) (hk : k ≠ b.swap) : (M : GL (l ⊕ l) R).val k a.swap = 0 := by
    simpa [hk] using congrFun hM' k
  -- The entry of `M` at `(d, e)` vanishes unless `μ_b` has the same weight at `d` as `μ_a` at `e`.
  have h (d e : l ⊕ l) (hde : klingenWeight b d ≠ klingenWeight a e) :
      (M : GL (l ⊕ l) R).val d e = 0 := by
    by_cases hd : d = b
    · subst hd
      simpa using apply_swap_eq_zero_of_forall_apply_eq_zero hMb' (e := e) fun he ↦ hde <| by
        simp [he]
    by_cases hd' : d = b.swap
    · subst hd'
      exact apply_swap_eq_zero_of_forall_apply_eq_zero hMb fun he ↦ hde <| by simp [he]
    by_cases he : e = a
    · exact he ▸ hMb d hd
    by_cases he' : e = a.swap
    · exact he' ▸ hMb' d hd'
    exact absurd ((klingenWeight_of_ne hd hd').trans (klingenWeight_of_ne he he').symm) hde
  refine Subtype.ext (Units.ext ?_)
  ext d e
  suffices f ((M : GL (l ⊕ l) R).val d e) * (c : S) ^ klingenWeight a e =
      (c : S) ^ klingenWeight b d * f ((M : GL (l ⊕ l) R).val d e) by
    simpa [mul_diagonal, diagonal_mul] using this
  by_cases hde : klingenWeight b d = klingenWeight a e
  · rw [hde, mul_comm]
  · rw [h d e hde, map_zero, zero_mul, mul_zero]

variable (R) in
/-- **The Weyl group permutes the pairs of basis vectors.** For every index `j` there is a
similitude over `R` that maps `e_{inl i}` to `e_j`, as in
`TauCeti.GLSymplectic.exists_mulVec_single_eq_single`, and `e_{inr i}` to a multiple of
`e_{j.swap}`. By `TauCeti.GSp.map_mul_klingenCocharacter_eq` it conjugates `μ_{inl i}` to `μ_j`. -/
theorem exists_mulVec_single_eq_single_and_swap (i : l) (j : l ⊕ l) :
    ∃ w : GSp l R,
      ((w : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
        Pi.single j 1 ∧
      ∃ u : R, ((w : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inr i) 1 =
        Pi.single j.swap u := by
  have hr (b : l) : (GLSymplectic.leviHom (GeneralLinearGroup.swap R i b)).val.val *ᵥ
      Pi.single (Sum.inr i) 1 = Pi.single (Sum.inr b) 1 := by
    rw [mulVec_single_one]
    ext (k | k)
    · simp
    · simp [GeneralLinearGroup.swap, Matrix.swap, Pi.single_apply, Equiv.swap_apply_eq_iff]
  rcases j with b | b
  · exact ⟨Subgroup.inclusion (GLSymplectic_le_GSp l R) _,
      GLSymplectic.leviHom_swap_mulVec_single_inl i b, 1, hr b⟩
  · refine ⟨Subgroup.inclusion (GLSymplectic_le_GSp l R)
      (GLSymplectic.symJ l R * GLSymplectic.leviHom (GeneralLinearGroup.swap R i b)), ?_, -1, ?_⟩
    · rw [Subgroup.coe_inclusion, GeneralLinearGroup.coe_subgroup_mul_mulVec,
        GLSymplectic.leviHom_swap_mulVec_single_inl, GLSymplectic.coe_symJ, J_mulVec_single_inl]
    · rw [Subgroup.coe_inclusion, GeneralLinearGroup.coe_subgroup_mul_mulVec, hr,
        GLSymplectic.coe_symJ, J_mulVec_single_inr]
      simp [Pi.single_neg]

/-! ### Conjugation by the cocharacters and integrality -/

section Integral

variable {K : Type*} [CommRing K] [Algebra R K] {ϖ : R} {π : Kˣ} {a : l ⊕ l} {g h : GSp l R}

/-- The entries of the products `M μ_a(π) N` for similitudes `M` and `N` over `R`. -/
theorem map_mul_klingenCocharacter_mul_map_apply (hπ : algebraMap R K ϖ = π) (a : l ⊕ l)
    (M N : GSp l R) (d e : l ⊕ l) :
    ((map l (algebraMap R K) M * klingenCocharacter l K a π * map l (algebraMap R K) N :
        GSp l K) : GL (l ⊕ l) K).val d e =
      algebraMap R K (∑ c, ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) d c *
        ϖ ^ klingenWeight a c * ((N : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) c e) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_diagonal, hπ]

/-- If `μ_a(π) g = h μ_a(π)` for similitudes `g` and `h` over `R`, then the entries of `g` and `h`
at `(d, e)` differ by `ϖ` to the power of the difference of the weights at `d` and `e`. -/
theorem pow_klingenWeight_mul_apply_eq (hinj : Function.Injective (algebraMap R K))
    (hπ : algebraMap R K ϖ = π)
    (hg : klingenCocharacter l K a π * map l (algebraMap R K) g =
      map l (algebraMap R K) h * klingenCocharacter l K a π) (d e : l ⊕ l) :
    ϖ ^ klingenWeight a d * ((g : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) d e =
      ((h : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) d e * ϖ ^ klingenWeight a e := by
  have h := congrArg (fun M : GSp l K ↦ (M : GL (l ⊕ l) K).val d e) hg
  refine hinj ?_
  simpa [diagonal_mul, mul_diagonal, hπ] using h

/-- If `μ_a(π) g = h μ_a(π)` for similitudes `g` and `h` over `R`, then the entries of the `a`-th
column of `g` are those of `h` multiplied by powers of `ϖ`. -/
theorem apply_eq_mul_pow_klingenWeight (hinj : Function.Injective (algebraMap R K))
    (hπ : algebraMap R K ϖ = π)
    (hg : klingenCocharacter l K a π * map l (algebraMap R K) g =
      map l (algebraMap R K) h * klingenCocharacter l K a π) (d : l ⊕ l) :
    ((g : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) d a =
      ((h : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) d a * ϖ ^ klingenWeight a d.swap := by
  have h₁ := pow_klingenWeight_mul_apply_eq hinj hπ hg d a
  rw [klingenWeight_self, ← klingenWeight_add_swap a d, pow_add, mul_left_comm] at h₁
  exact hinj ((π ^ klingenWeight a d).isUnit.mul_left_cancel <| by
    simpa [hπ] using congrArg (algebraMap R K) h₁)

/-- **Conjugation by `μ_a(π)⁻¹` and integrality.** Let `R → K` be injective and let `ϖ : R` have
invertible image `π` in `K`. For a similitude `h` over `R`, the conjugate `μ_a(π)⁻¹ h μ_a(π)` comes
from a similitude over `R` exactly when the `a.swap`-th column of `h` is divisible by `ϖ²` at `a`
and by `ϖ` at the indices different from `a` and `a.swap`. -/
theorem exists_klingenCocharacter_mul_map_eq_iff (hinj : Function.Injective (algebraMap R K))
    (hπ : algebraMap R K ϖ = π) :
    (∃ g : GSp l R, klingenCocharacter l K a π * map l (algebraMap R K) g =
      map l (algebraMap R K) h * klingenCocharacter l K a π) ↔
      ∀ d, ϖ ^ klingenWeight a d ∣
        ((h : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) d a.swap := by
  refine ⟨fun ⟨g, hg⟩ d ↦ ⟨_, by simpa using (pow_klingenWeight_mul_apply_eq hinj hπ hg d
    a.swap).symm⟩, fun hh ↦ ?_⟩
  -- Modulo `ϖ`, `h` stabilises the line of `e_{a.swap}`, so its `a`-th row vanishes outside `a`.
  have hrow {e : l ⊕ l} (he : e ≠ a) : ϖ ∣ (h : GL (l ⊕ l) R).val a e := by
    simpa [Ideal.mem_span_singleton] using
      apply_swap_mem_of_forall_apply_mem (I := Ideal.span {ϖ}) (M := h) (a := a.swap) (b := a.swap)
        (fun k hk ↦ Ideal.mem_span_singleton.2 <|
          (dvd_pow_self ϖ (klingenWeight_eq_zero_iff.not.2 hk)).trans (hh k)) (e := e) (by simpa)
  -- So `h μ_a(ϖ) = μ_a(ϖ) A` for a matrix `A` over `R`.
  have hdvd (d e : l ⊕ l) :
      ϖ ^ klingenWeight a d ∣ (h : GL (l ⊕ l) R).val d e * ϖ ^ klingenWeight a e := by
    by_cases he : e = a
    · rw [he, klingenWeight_self]
      exact (pow_dvd_pow ϖ (klingenWeight_le_two a d)).mul_left _
    by_cases he' : e = a.swap
    · simpa [he'] using hh d
    rw [klingenWeight_of_ne he he']
    by_cases hd : d = a
    · simpa [hd, pow_two] using mul_dvd_mul_right (hrow he) ϖ
    · exact (pow_dvd_pow ϖ (klingenWeight_le_one_of_ne hd)).mul_left _
  choose A hA using hdvd
  have hAK : (klingenCocharacter l K a π).val.val * (Matrix.of A).map (algebraMap R K) =
      (map l (algebraMap R K) h).val.val * (klingenCocharacter l K a π).val.val := by
    ext d e
    simpa [diagonal_mul, mul_diagonal, hπ] using (congrArg (algebraMap R K) (hA d e)).symm
  -- The matrix `A` has the determinant of `h`, and it is a similitude because it is one over `K`.
  have hdet : IsUnit (Matrix.of A).det := by
    have h₁ := congrArg Matrix.det hAK
    rw [det_mul, det_mul, mul_comm (det _) (det (klingenCocharacter l K a π).val.val)] at h₁
    have h₂ : (Matrix.of A).det = (h : GL (l ⊕ l) R).val.det := hinj <| by
      simpa [RingHom.map_det] using
        ((klingenCocharacter l K a π).val.isUnit.map detMonoidHom).mul_left_cancel h₁
    exact h₂ ▸ (h : GL (l ⊕ l) R).isUnit.map detMonoidHom
  have hG : GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.mk'' _ hdet) =
      ((klingenCocharacter l K a π)⁻¹ * (map l (algebraMap R K) h * klingenCocharacter l K a π) :
        GSp l K) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, eq_inv_mul_iff_mul_eq]
    exact Units.ext hAK
  refine ⟨⟨_, (map_mem_iff hinj).1 (hG ▸ SetLike.coe_mem _)⟩, Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, coe_map, hG, ← Subgroup.coe_mul, mul_inv_cancel_left]

/-- **Conjugation by `μ_a(π)` and integrality.** Let `R → K` be injective and let `ϖ : R` have
invertible image `π` in `K`. For a similitude `h` over `R`, the conjugate `μ_a(π) h μ_a(π)⁻¹` comes
from a similitude over `R` exactly when the `a`-th column of `h` is divisible by `ϖ²` at `a.swap`
and by `ϖ` at the indices different from `a` and `a.swap`. -/
theorem exists_map_mul_klingenCocharacter_eq_iff (hinj : Function.Injective (algebraMap R K))
    (hπ : algebraMap R K ϖ = π) :
    (∃ g : GSp l R, map l (algebraMap R K) g * klingenCocharacter l K a π =
      klingenCocharacter l K a π * map l (algebraMap R K) h) ↔
      ∀ d, ϖ ^ klingenWeight a d.swap ∣
        ((h : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) d a := by
  have h₁ := exists_klingenCocharacter_mul_map_eq_iff (a := a.swap) (h := h) hinj hπ
  simp only [Sum.swap_swap, klingenWeight_swap_left] at h₁
  rw [← h₁]
  -- The product of `μ_a(π)` and `μ_{a.swap}(π)` is central.
  have hs := klingenCocharacter_mul_klingenCocharacter_swap (l := l) a π
  refine exists_congr fun g ↦ ⟨fun h₂ ↦ ?_, fun h₂ ↦ ?_⟩
  · refine mul_left_cancel (a := klingenCocharacter l K a π) ?_
    rw [← mul_assoc, ← mul_assoc, ← h₂, hs, mul_assoc, hs, scalar_commute]
  · refine mul_right_cancel (b := klingenCocharacter l K a.swap π) ?_
    rw [mul_assoc, hs, mul_assoc, ← h₂, ← mul_assoc, hs, scalar_commute]

end Integral

end GSp

end TauCeti
