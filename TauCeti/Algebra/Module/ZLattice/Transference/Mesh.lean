/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.House
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.ZLattice.Transference.Euclidean
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.Trace.EmbeddingsMatrix

/-!
# Mesh separation

Let `S ⊆ T` be complex subspaces of `ℂ^I`, `Y ∈ ℝ^I`, `D` and `Q` positive integers and `H > 0`.
The *mesh* is the additive subgroup of `ℝ^I` of the vectors `z / D + Q d` with `z` an integer point
of `S` and `d` an integer point of `T`. If `Y` lies at sup-distance more than `|I|² / H` from the
mesh, transference in sup norms (`ZLattice.exists_mem_forall_abs_sub_le_of_forall_dual`) gives a
dual vector `y` of the mesh with `|y i| ≤ H` whose pairing with `Y` is not within `1 / 8` of an
integer. The form `g = Q y` then has `|g i| ≤ Q H` and `g ⬝ Y ≠ 0`. It takes integer values on the
integer points of `T`, since they lie in the mesh after multiplication by `Q`. As these points form
a saturated subgroup of `ℤ^I`, `g` agrees on them with an integral form `f` on `ℤ^I`. On the integer
points `z` of `S` the value `f ⬝ z = g ⬝ z` is moreover divisible by `Q D`, as `z / D` lies in the
mesh.

Such an `f` vanishes at every *algebraic point* `x` of `S` of size `B` with `|I| Q H B < Q D`:
a vector of algebraic integers of a number field `F` all of whose conjugates `σ ∘ x` lie in `S` and
have coordinates of absolute value at most `B`. Indeed the coordinate vectors `c_k` of `x` in an
integral basis `ω_k` of `F` are integer points of `S`, because they are combinations of the
conjugates of `x` (`Module.Basis.algebraMap_repr_mem_of_forall_algHom_mem`). So
`f ⬝ x = ∑ k, (f ⬝ c_k) ω_k` lies in `Q D 𝓞_F`, while its conjugates `σ (f ⬝ x) = g ⬝ σ (x)` have
absolute value at most `|I| Q H B < Q D`. A nonzero algebraic integer has a conjugate of absolute
value at least `1` (`NumberField.exists_conjugate_one_le_norm`), so `f ⬝ x = 0`
(`NumberField.sum_smul_eq_zero_of_forall_dvd_of_forall_norm_lt`).

Requiring the bounds at all embeddings of a number field `F` containing the coordinates of `x` is
the same as requiring them at all embeddings of the field the coordinates generate, since the
embeddings of a subfield are the restrictions of those of `F`.

## Main results

* `NumberField.sum_smul_eq_zero_of_forall_dvd_of_forall_norm_lt`: an integral form that agrees with
  a complex form `g` on the integer points of `V` and is divisible by `N` there vanishes at every
  vector of algebraic integers whose conjugates lie in `V` and have `|g ⬝ σ (x)| < |N|`.
* `ZLattice.exists_sum_smul_eq_zero_of_forall_exists_lt_abs_sub`: mesh separation.
* `ZLattice.exists_int_sum_smul_eq_zero_of_forall_exists_lt_abs_sub`: for `T = ℂ^I` the forms `f`
  and `g` agree, so the separating form is itself integral.

## References

* OpenAI, *Arithmetic tensor geometry*, 2026, Section 16, pp. 75–85, where a tensor power is
  multiplied by an element of the field and traced down to `ℚ` (Section 16.3, p. 80); the
  statement here is a dual form of that trace argument. Not peer reviewed.
-/

public section

universe u

open Module Submodule NumberField
open scoped RealInnerProductSpace

variable {I : Type*} [Fintype I]

namespace NumberField

/-- **Algebraic points on which an integral form vanishes.** Let `V` be a complex subspace of
`ℂ^I`, and `f : I → ℤ` and `g : I → ℂ` forms with `f ⬝ c = g ⬝ c` and `N ∣ f ⬝ c` for every
integer point `c` of `V`. If `x` is a vector of algebraic integers of a number field `F` such that
every conjugate `σ ∘ x` lies in `V` and has `|g ⬝ σ (x)| < |N|`, then `f ⬝ x = 0`. -/
theorem sum_smul_eq_zero_of_forall_dvd_of_forall_norm_lt {F : Type*} [Field F] [NumberField F]
    {V : Submodule ℂ (I → ℂ)} {N : ℤ} {f : I → ℤ} {g : I → ℂ}
    (hfg : ∀ c : I → ℤ, (fun i ↦ (c i : ℂ)) ∈ V → ∑ i, (f i : ℂ) * c i = ∑ i, g i * c i)
    (hN : ∀ c : I → ℤ, (fun i ↦ (c i : ℂ)) ∈ V → N ∣ ∑ i, f i * c i)
    {x : I → 𝓞 F} (hxV : ∀ σ : F →+* ℂ, (fun i ↦ σ (x i)) ∈ V)
    (hxN : ∀ σ : F →+* ℂ, ‖∑ i, g i * σ (x i)‖ < |N|) :
    ∑ i, f i • x i = 0 := by
  set b := RingOfIntegers.basis F
  -- The coordinate vectors `c k` of `x` in the integral basis are integer points of `V`.
  set c : Free.ChooseBasisIndex ℤ (𝓞 F) → I → ℤ := fun k i ↦ b.repr (x i) k
  have hcV (k) : (fun i ↦ (c k i : ℂ)) ∈ V := by
    have h := (integralBasis F).algebraMap_repr_mem_of_forall_algHom_mem (C := ℂ) (V := V)
      (x := fun i ↦ (x i : F)) (fun σ ↦ hxV σ.toRingHom) k
    convert h using 2 with i
    rw [RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
    simp [c, b]
  choose m hm using fun k ↦ hN (c k) (hcV k)
  have hx (i : I) : x i = ∑ k, c k i • b k := (b.sum_repr (x i)).symm
  -- `f ⬝ x = ∑ k, (f ⬝ c k) ω_k = N β`.
  have hfx : ∑ i, f i • x i = ∑ k, (∑ i, f i * c k i) • b k := by
    simp_rw [hx, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  set β := ∑ k, m k • b k
  have hβ : ∑ i, f i • x i = N • β := by
    simp_rw [hfx, hm, β, Finset.smul_sum, smul_smul]
  -- Every conjugate of `f ⬝ x` is `g ⬝ σ (x)`, of absolute value less than `|N|`.
  have hσ (σ : F →+* ℂ) :
      σ.comp (algebraMap (𝓞 F) F) (∑ i, f i • x i) = ∑ i, g i * σ (x i) := by
    have hσx (i : I) : σ (x i) = ∑ k, (c k i : ℂ) * σ.comp (algebraMap (𝓞 F) F) (b k) := by
      rw [RingOfIntegers.coe_eq_algebraMap, ← RingHom.comp_apply, hx i]
      simp
    rw [hfx]
    simp_rw [hσx, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    push_cast
    rw [hfg (c k) (hcV k)]
  -- So every conjugate of `β` has absolute value less than `1`, and `β = 0`.
  rw [hβ]
  by_contra hne
  obtain ⟨σ, hσβ⟩ := exists_conjugate_one_le_norm (right_ne_zero_of_smul hne)
  have h := hxN σ
  rw [← hσ, hβ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, Int.cast_abs] at h
  have := mul_le_mul_of_nonneg_left hσβ (abs_nonneg (N : ℝ))
  rw [RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap] at h
  linarith

end NumberField

namespace ZLattice

/-- The integer points of a complex subspace `V` of `ℂ^I`, as a subgroup of `ℤ^I`. Their
quotient is torsion-free (`Submodule.isTorsionFree_quotient_comap_restrictScalars`). -/
private abbrev intPoints (V : Submodule ℂ (I → ℂ)) : Submodule ℤ (I → ℤ) :=
  (V.restrictScalars ℤ).comap (LinearMap.compLeft (Algebra.linearMap ℤ ℂ) I)

omit [Fintype I] in
private theorem mem_intPoints {V : Submodule ℂ (I → ℂ)} {c : I → ℤ} :
    c ∈ intPoints V ↔ (fun i ↦ (c i : ℂ)) ∈ V := by
  simp [intPoints, LinearMap.compLeft, Function.comp_def]

/-- The vectors `z / D + Q d` of the mesh, as a `ℤ`-linear map of the pair `(z, d)`. -/
private noncomputable def meshMap (D Q : ℕ) : (I → ℤ) × (I → ℤ) →ₗ[ℤ] EuclideanSpace ℝ I :=
  (WithLp.linearEquiv 2 ℤ (I → ℝ)).symm.toLinearMap ∘ₗ
    (((D : ℝ)⁻¹ • LinearMap.compLeft (Algebra.linearMap ℤ ℝ) I).coprod
      ((Q : ℝ) • LinearMap.compLeft (Algebra.linearMap ℤ ℝ) I))

omit [Fintype I] in
private theorem meshMap_apply (D Q : ℕ) (p : (I → ℤ) × (I → ℤ)) (i : I) :
    meshMap D Q p i = p.1 i / D + Q * p.2 i := by
  simp [meshMap, div_eq_inv_mul]

/-- **A short dual vector of the mesh.** If `Y` lies at sup-distance more than `|I|² / H` from
every vector `z / D + Q d` with `z` an integer point of `S` and `d` one of `T`, then some `y` with
`|y i| ≤ H` takes integer values on all these vectors, while `y ⬝ Y` is more than `1 / 8` away from
every integer. -/
private theorem exists_forall_abs_le_forall_lt_abs_sub {S T : Submodule ℂ (I → ℂ)} {Y : I → ℝ}
    {D Q : ℕ} {H : ℝ} (hH : 0 < H)
    (hfar : ∀ z d : I → ℤ, (fun i ↦ (z i : ℂ)) ∈ S → (fun i ↦ (d i : ℂ)) ∈ T →
      ∃ i, (Fintype.card I : ℝ) ^ 2 / H < |Y i - z i / D - Q * d i|) :
    ∃ y : I → ℝ, (∀ i, |y i| ≤ H) ∧ (∀ k : ℤ, 1 / 8 < |∑ i, y i * Y i - k|) ∧
      ∀ z d : I → ℤ, (fun i ↦ (z i : ℂ)) ∈ S → (fun i ↦ (d i : ℂ)) ∈ T →
        ∃ m : ℤ, ∑ i, y i * (z i / D + Q * d i) = m := by
  set Γ := ((intPoints S).prod (intPoints T)).map (meshMap (I := I) D Q)
  -- Transference in sup norms, applied to the mesh `Γ`, gives the dual vector `y`.
  obtain ⟨y, hyΓ, hyH, hyY⟩ : ∃ y ∈ dual Γ, (∀ i, |y i| ≤ H) ∧
      ∀ k : ℤ, 1 / 8 < |⟪y, WithLp.toLp 2 Y⟫ - k| := by
    by_contra! h
    obtain ⟨v, hv, hvY⟩ := exists_mem_forall_abs_sub_le_of_forall_dual Γ (WithLp.toLp 2 Y) hH h
    obtain ⟨⟨z, d⟩, ⟨hz, hd⟩, rfl⟩ := Submodule.mem_map.1 hv
    obtain ⟨i, hi⟩ := hfar z d (mem_intPoints.1 hz) (mem_intPoints.1 hd)
    refine (hvY i).not_gt ?_
    rwa [meshMap_apply, sub_add_eq_sub_sub]
  refine ⟨y, hyH, fun k ↦ by simpa [PiLp.inner_apply, mul_comm] using hyY k, fun z d hz hd ↦ ?_⟩
  have hzd : (z, d) ∈ (intPoints S).prod (intPoints T) := ⟨mem_intPoints.2 hz, mem_intPoints.2 hd⟩
  obtain ⟨m, hm⟩ := mem_dual.1 hyΓ _ (Submodule.mem_map_of_mem hzd)
  refine ⟨m, Eq.trans ?_ hm⟩
  simp [PiLp.inner_apply, meshMap_apply, mul_comm]

/-- **Integral forms on integer points.** A real form `g` that takes integer values on the integer
points of a complex subspace `T` of `ℂ^I` agrees there with an integral form on `ℤ^I`, since these
points form a saturated subgroup of `ℤ^I`. -/
private theorem exists_int_forall_sum_mul_eq {T : Submodule ℂ (I → ℂ)} {g : I → ℝ}
    (hg : ∀ d : I → ℤ, (fun i ↦ (d i : ℂ)) ∈ T → ∃ m : ℤ, ∑ i, g i * d i = m) :
    ∃ f : I → ℤ, ∀ d : I → ℤ, (fun i ↦ (d i : ℂ)) ∈ T →
      ∑ i, (f i : ℝ) * d i = ∑ i, g i * d i := by
  classical
  choose! φ hφ using fun d (hd : d ∈ intPoints T) ↦ hg d (mem_intPoints.1 hd)
  -- `φ` is the integer-valued form `d ↦ g ⬝ d` on the integer points of `T`.
  let φl : intPoints T →ₗ[ℤ] ℤ :=
    { toFun d := φ d
      map_add' a b := Int.cast_injective (α := ℝ) <| by
        rw [Int.cast_add, ← hφ _ a.property, ← hφ _ b.property, ← hφ _ (a + b).property,
          ← Finset.sum_add_distrib]
        simp [mul_add]
      map_smul' k a := Int.cast_injective (α := ℝ) <| by
        rw [RingHom.id_apply, smul_eq_mul, Int.cast_mul, ← hφ _ a.property,
          ← hφ _ (k • a).property, Finset.mul_sum]
        simp [mul_left_comm] }
  -- The quotient by the integer points of `T` is torsion-free, hence free and projective, so `φ`
  -- extends to an integral form `ψ` on `ℤ^I`.
  obtain ⟨ψ, hψ⟩ := Submodule.dualRestrict_surjective_of_projective_quotient
    (W := intPoints T) φl
  refine ⟨fun i ↦ ψ fun j ↦ if i = j then 1 else 0, fun d hd ↦ ?_⟩
  have hψd : ψ d = φ d := LinearMap.congr_fun hψ ⟨d, mem_intPoints.2 hd⟩
  rw [hφ d (mem_intPoints.2 hd), ← hψd, LinearMap.pi_apply_eq_sum_univ ψ d]
  push_cast
  simp [mul_comm]

/-- **Mesh separation.** Let `S ≤ T` be complex subspaces of `ℂ^I`, `Y ∈ ℝ^I`, `D` and `Q`
natural numbers with `Q > 0`, and `H > 0` and `B` reals with `|I| H B < D`. Suppose that no
integer point `z` of `S` and integer point `d` of `T` have `|Y i - z i / D - Q d i| ≤ |I|² / H` for
all `i`. Then there are a real form `g` with `|g i| ≤ Q H` for all `i` and `g ⬝ Y ≠ 0`, and an
integral form `f` that agrees with `g` on the integer points of `T` and vanishes at every algebraic
point of `S` of size `B`: every vector `x` of algebraic integers of a number field `F` such that,
for every embedding `σ : F → ℂ`, the conjugate `σ ∘ x` lies in `S` and has coordinates of absolute
value at most `B`. -/
theorem exists_sum_smul_eq_zero_of_forall_exists_lt_abs_sub {S T : Submodule ℂ (I → ℂ)}
    (hST : S ≤ T) {Y : I → ℝ} {D Q : ℕ} (hQ : 0 < Q) {H B : ℝ} (hH : 0 < H)
    (hHB : Fintype.card I * H * B < D)
    (hfar : ∀ z d : I → ℤ, (fun i ↦ (z i : ℂ)) ∈ S → (fun i ↦ (d i : ℂ)) ∈ T →
      ∃ i, (Fintype.card I : ℝ) ^ 2 / H < |Y i - z i / D - Q * d i|) :
    ∃ g : I → ℝ, (∀ i, |g i| ≤ Q * H) ∧ ∑ i, g i * Y i ≠ 0 ∧
      ∃ f : I → ℤ, (∀ d : I → ℤ, (fun i ↦ (d i : ℂ)) ∈ T →
          ∑ i, (f i : ℝ) * d i = ∑ i, g i * d i) ∧
        ∀ (F : Type u) [Field F] [NumberField F] (x : I → 𝓞 F),
          (∀ σ : F →+* ℂ, (fun i ↦ σ (x i)) ∈ S ∧ ∀ i, ‖σ (x i)‖ ≤ B) →
            ∑ i, f i • x i = 0 := by
  obtain ⟨y, hyH, hyY, hyΓ⟩ := exists_forall_abs_le_forall_lt_abs_sub hH hfar
  -- The form `g = Q y` takes integer values on the integer points of `T`, as `Q d` is in the mesh.
  obtain ⟨f, hfg⟩ := exists_int_forall_sum_mul_eq (T := T) (g := fun i ↦ Q * y i) fun d hd ↦ by
    obtain ⟨m, hm⟩ := hyΓ 0 d (by simp only [Pi.zero_apply, Int.cast_zero]; exact S.zero_mem) hd
    exact ⟨m, by simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hm⟩
  have hgH (i : I) : |(Q : ℝ) * y i| ≤ Q * H := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hyH i) (Nat.cast_nonneg Q)
  refine ⟨fun i ↦ Q * y i, hgH, ?_, f, hfg, fun F _ _ x hx ↦ ?_⟩
  · -- `g ⬝ Y = Q (y ⬝ Y)`, and `y ⬝ Y` is more than `1 / 8` away from `0`.
    have h0 := hyY 0
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hQ.ne') fun h ↦ by norm_num [h] at h0
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · simp
  -- `B ≥ 0` bounds `‖σ (x i₀)‖`, hence `D > 0`.
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hB : 0 ≤ B := (norm_nonneg _).trans ((hx σ₀).2 i₀)
  have hD : (0 : ℝ) < D := hHB.trans_le' (by positivity)
  have hfS (c : I → ℤ) (hc : (fun i ↦ (c i : ℂ)) ∈ S) :
      ∑ i, (f i : ℝ) * c i = ∑ i, Q * y i * c i :=
    hfg c (hST hc)
  -- The algebraic step with `N = Q D`, since `|g ⬝ σ (x)| ≤ |I| Q H B < Q D`.
  refine NumberField.sum_smul_eq_zero_of_forall_dvd_of_forall_norm_lt (V := S) (N := Q * D)
    (g := fun i ↦ ((Q * y i : ℝ) : ℂ)) (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun σ ↦ (hx σ).1) fun σ ↦ ?_
  · exact_mod_cast congrArg Complex.ofReal (hfS c hc)
  · -- `g ⬝ c = Q D (y ⬝ (c / D))`, and `c / D` is in the mesh.
    obtain ⟨m, hm⟩ := hyΓ c 0 hc (by simp only [Pi.zero_apply, Int.cast_zero]; exact T.zero_mem)
    refine ⟨m, Int.cast_injective (α := ℝ) ?_⟩
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at hm
    push_cast
    rw [hfS c hc, ← hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  · calc ‖∑ i, ((Q * y i : ℝ) : ℂ) * σ (x i)‖ ≤ ∑ _i : I, Q * H * B :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hgH i) ((hx σ).2 i) (norm_nonneg _) (by positivity)
      _ = Q * (Fintype.card I * H * B) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ < Q * D := mul_lt_mul_of_pos_left hHB (by exact_mod_cast hQ)
      _ = |((Q * D : ℕ) : ℤ)| := by push_cast; rw [abs_of_nonneg (by positivity)]

/-- **Mesh separation for `T = ℂ^I`.** Let `S` be a complex subspace of `ℂ^I`, `Y ∈ ℝ^I`, `D` and
`Q` natural numbers with `Q > 0`, and `H > 0` and `B` reals with `|I| H B < D`. Suppose that no
integer point `z` of `S` and integer vector `d` have `|Y i - z i / D - Q d i| ≤ |I|² / H` for all
`i`. Then some integral form `f` with `|f i| ≤ Q H` for all `i` and `f ⬝ Y ≠ 0` vanishes at every
algebraic point of `S` of size `B`. -/
theorem exists_int_sum_smul_eq_zero_of_forall_exists_lt_abs_sub {S : Submodule ℂ (I → ℂ)}
    {Y : I → ℝ} {D Q : ℕ} (hQ : 0 < Q) {H B : ℝ} (hH : 0 < H)
    (hHB : Fintype.card I * H * B < D)
    (hfar : ∀ z d : I → ℤ, (fun i ↦ (z i : ℂ)) ∈ S →
      ∃ i, (Fintype.card I : ℝ) ^ 2 / H < |Y i - z i / D - Q * d i|) :
    ∃ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ Q * H) ∧ ∑ i, (f i : ℝ) * Y i ≠ 0 ∧
      ∀ (F : Type u) [Field F] [NumberField F] (x : I → 𝓞 F),
        (∀ σ : F →+* ℂ, (fun i ↦ σ (x i)) ∈ S ∧ ∀ i, ‖σ (x i)‖ ≤ B) →
          ∑ i, f i • x i = 0 := by
  classical
  obtain ⟨g, hgH, hgY, f, hfg, hf⟩ := exists_sum_smul_eq_zero_of_forall_exists_lt_abs_sub
    le_top hQ hH hHB fun z d hz _ ↦ hfar z d hz
  -- Testing the agreement of `f` and `g` on the unit vectors gives `f = g`.
  obtain rfl : (fun i ↦ (f i : ℝ)) = g := funext fun i ↦ by
    simpa [Pi.single_apply] using hfg (Pi.single i 1) mem_top
  exact ⟨f, hgH, hgY, hf⟩

end ZLattice
