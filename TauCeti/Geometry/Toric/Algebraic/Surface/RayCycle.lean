/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.ClassGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Ray cycles and divisor intersection theory on smooth complete toric surfaces

A smooth complete split toric surface `Y` has a fan whose primitive ray generators
`u_0, …, u_{n-1}` in a rank-two lattice `N` may be numbered cyclically in counterclockwise order
for a chosen orientation `ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ` so that `ω(u_j, u_{j+1}) = 1` for all
`j : ZMod n`. This file develops the intersection theory of such a *ray cycle*:

* the wall relations `u_{j-1} + u_{j+1} = c_j u_j` with `c_j = ω(u_{j-1}, u_{j+1})`;
* the fan class group `ClassGroup`, the intersection-degree map `classDegree`, the symmetric
  intersection pairing `classPairing`, and the integral lattice `classGroupLattice`;
* the exact degree sequence `0 → ClassGroup → ℤ^n → N → 0` and identification with
  `TauCeti.Toric.Fan.ClassGroup`;
* the area identity `∑_{p < q} s_{k₀+p} s_{k₀+q} ω(u_{k₀+p}, u_{k₀+q}) = H · H` for any cut
  `k₀`, its cut invariance when `∑ s_j u_j = 0`, and its sign reversal in clockwise order;
* concrete checks for `ℙ²` and Hirzebruch surfaces `F_k`.

## References

* W. Fulton, *Introduction to Toric Varieties*, §2.5.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §10.4.
* M. Gross, P. Hacking and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Compositio Math. 151 (2015), §1–2.
* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties via toric geometry*,
  Selecta Math. (N.S.) 30 (2024), Proposition 3.8.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.Toric

/-- A cyclic sequence of vectors `u_j` (`j : ZMod n`) in a lattice `N` equipped with an alternating
integer 2-form `ω`, satisfying `ω(u_j, u_{j+1}) = 1` for every `j`. -/
@[ext]
structure RayCycle {N : Type*} [AddCommGroup N]
    (ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ) (n : ℕ) [NeZero n] where
  /-- The primitive ray generators in counterclockwise cyclic order. -/
  ray : ZMod n → N
  /-- Consecutive rays have unit determinant `ω(u_j, u_{j+1}) = 1`. -/
  det_succ : ∀ j : ZMod n, ω ![ray j, ray (j + 1)] = 1

namespace RayCycle

section Basic

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n]

instance : CoeFun (RayCycle ω n) (fun _ ↦ ZMod n → N) := ⟨RayCycle.ray⟩

private theorem det_self (x : N) : ω ![x, x] = 0 :=
  (MultilinearMap.toBilinMap_apply _ x x).symm.trans (ω.isAlt_toBilinMap.self_eq_zero x)

private theorem det_swap (x y : N) : ω ![x, y] = -ω ![y, x] := by
  have hB (a b : N) : ω.toMultilinearMap.toBilinMap a b = ω ![a, b] :=
    MultilinearMap.toBilinMap_apply _ a b
  simp only [← hB]; exact (ω.isAlt_toBilinMap.neg y x).symm

private theorem det_sub_left (x y z : N) : ω ![x - y, z] = ω ![x, z] - ω ![y, z] := by
  have hB (a b : N) : ω.toMultilinearMap.toBilinMap a b = ω ![a, b] :=
    MultilinearMap.toBilinMap_apply _ a b
  simp only [← hB, map_sub, LinearMap.sub_apply]

private theorem det_add_right (x y z : N) : ω ![x, y + z] = ω ![x, y] + ω ![x, z] := by
  have hB (a b : N) : ω.toMultilinearMap.toBilinMap a b = ω ![a, b] :=
    MultilinearMap.toBilinMap_apply _ a b
  simp only [← hB, map_add]

private theorem det_smul_right (c : ℤ) (x y : N) : ω ![x, c • y] = c * ω ![x, y] := by
  have hB (a b : N) : ω.toMultilinearMap.toBilinMap a b = ω ![a, b] :=
    MultilinearMap.toBilinMap_apply _ a b
  simp only [← hB, map_smul, smul_eq_mul]

private theorem det_sum_right {ι : Type*} (x : N) (s : Finset ι) (f : ι → N) :
    ω ![x, ∑ i ∈ s, f i] = ∑ i ∈ s, ω ![x, f i] := by
  have hB (a b : N) : ω.toMultilinearMap.toBilinMap a b = ω ![a, b] :=
    MultilinearMap.toBilinMap_apply _ a b
  simp only [← hB, map_sum]

private theorem det_sum_left {ι : Type*} (s : Finset ι) (f : ι → N) (y : N) :
    ω ![∑ i ∈ s, f i, y] = ∑ i ∈ s, ω ![f i, y] := by
  simp only [det_swap (ω := ω) _ y, det_sum_right, Finset.sum_neg_distrib]

/-- Every ray cycle has at least three rays. -/
theorem three_le (u : RayCycle ω n) : 3 ≤ n := by
  have h0 : n ≠ 0 := NeZero.ne n
  have h1 : n ≠ 1 := by
    rintro rfl
    have h := u.det_succ 0
    rw [(by decide : ((0 : ZMod 1) + 1) = 0), det_self (ω := ω)] at h
    norm_num at h
  have h2 : n ≠ 2 := by
    rintro rfl
    have h01 := u.det_succ 0
    have h10 := u.det_succ 1
    rw [(by decide : ((0 : ZMod 2) + 1) = 1)] at h01
    rw [(by decide : ((1 : ZMod 2) + 1) = 0), det_swap (ω := ω), h01] at h10
    norm_num at h10
  omega

/-- Consecutive rays with predecessor index satisfy `ω(u_{j-1}, u_j) = 1`. -/
theorem det_pred (u : RayCycle ω n) (j : ZMod n) : ω ![u (j - 1), u j] = 1 := by
  simpa [sub_add_cancel] using u.det_succ (j - 1)

/-- Every ray generator in a ray cycle is nonzero. -/
theorem ray_ne_zero (u : RayCycle ω n) (j : ZMod n) : u j ≠ 0 := by
  intro hj
  have h := u.det_succ j
  rw [hj, ω.map_coord_zero (0 : Fin 2) rfl] at h
  norm_num at h

/-- Adjacent indices `j + 1` and `j` are distinct. -/
theorem succ_ne_self (u : RayCycle ω n) (j : ZMod n) : j + 1 ≠ j := by
  intro h
  have : Fact (1 < n) := ⟨by have := u.three_le; omega⟩
  exact one_ne_zero (by linear_combination h : (1 : ZMod n) = 0)

/-- Adjacent indices `j - 1` and `j` are distinct. -/
theorem pred_ne_self (u : RayCycle ω n) (j : ZMod n) : j - 1 ≠ j := fun h ↦
  u.succ_ne_self (j - 1) (by rw [sub_add_cancel, h])

/-- The two neighbours `j + 1` and `j - 1` of a ray are distinct. -/
theorem succ_ne_pred (u : RayCycle ω n) (j : ZMod n) : j + 1 ≠ j - 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have hsub : (j + 1) - (j - 1) = ((2 : ℕ) : ZMod n) := by push_cast; ring
    have hz : (j + 1) - (j - 1) = 0 := sub_eq_zero.mpr h
    exact hsub.symm.trans hz
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := u.three_le; omega), ZMod.val_zero] at hv
  omega

/-- The wall coefficient `c_j = ω(u_{j-1}, u_{j+1})`, matching `-D_j²` on the toric surface. -/
def wallCoeff (u : RayCycle ω n) (j : ZMod n) : ℤ := ω ![u (j - 1), u (j + 1)]

theorem wallCoeff_def (u : RayCycle ω n) (j : ZMod n) :
    u.wallCoeff j = ω ![u (j - 1), u (j + 1)] := (rfl)

/-- The wall coefficient is uniquely determined by `u_{j-1} + u_{j+1} = c u_j`. -/
theorem wallCoeff_unique (u : RayCycle ω n) (j : ZMod n) {c : ℤ}
    (hc : u (j - 1) + u (j + 1) = c • u j) : c = u.wallCoeff j := by
  have h := congrArg (fun x ↦ ω ![u (j - 1), x]) hc
  simp only [det_add_right, det_smul_right, det_self, zero_add, u.det_pred j, mul_one] at h
  exact h.symm

end Basic

section RankTwo

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n]
  [Module.Free ℤ N]

/-- Any vector in a rank-two lattice expands uniquely in the basis `(u_j, u_{j+1})` via `ω`. -/
theorem eq_det_smul_add_det_smul (u : RayCycle ω n) (hN : Module.finrank ℤ N = 2)
    (j : ZMod n) (z : N) :
    z = ω ![z, u (j + 1)] • u j + ω ![u j, z] • u (j + 1) := by
  have := Module.finite_of_finrank_eq_succ hN
  let b : Module.Basis (Fin 2) ℤ N := Module.finBasisOfFinrankEq ℤ N hN
  have hexp (x y : N) :
      ω ![x, y] = (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) * ω ![b 0, b 1] := by
    have hx : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
      rw [← Fin.sum_univ_two (fun i ↦ b.repr x i • b i), b.sum_repr]
    have hy : y = b.repr y 0 • b 0 + b.repr y 1 • b 1 := by
      rw [← Fin.sum_univ_two (fun i ↦ b.repr y i • b i), b.sum_repr]
    conv_lhs => rw [hx, hy]
    simp only [ω.map_vecCons_add, det_add_right, ω.map_vecCons_smul, smul_eq_mul, det_smul_right,
      det_self, det_swap (ω := ω) (b 1) (b 0)]
    ring
  have hd : (b.repr (u j) 0 * b.repr (u (j + 1)) 1 -
      b.repr (u j) 1 * b.repr (u (j + 1)) 0) * ω ![b 0, b 1] = 1 := by
    rw [← hexp (u j) (u (j + 1)), u.det_succ j]
  apply b.repr.injective
  ext k
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [hexp z (u (j + 1)), hexp (u j) z]
  fin_cases k
  · dsimp; linear_combination -(b.repr z 0) * hd
  · dsimp; linear_combination -(b.repr z 1) * hd

/-- The alternating form `ω` of a ray cycle on a rank-two lattice is nondegenerate. -/
theorem alternating_nondegenerate (u : RayCycle ω n) (hN : Module.finrank ℤ N = 2) {z : N}
    (hz : ∀ w, ω ![z, w] = 0) : z = 0 := by
  have h := u.eq_det_smul_add_det_smul hN 0 z
  rw [hz (u (0 + 1)), det_swap (ω := ω), hz (u 0)] at h
  simpa using h

/-- The wall relation `u_{j-1} + u_{j+1} = c_j u_j` between consecutive ray generators. -/
theorem add_ray_eq_wallCoeff_smul (u : RayCycle ω n) (hN : Module.finrank ℤ N = 2) (j : ZMod n) :
    u (j - 1) + u (j + 1) = u.wallCoeff j • u j := by
  have h := u.eq_det_smul_add_det_smul hN (j - 1) (u (j + 1))
  rw [sub_add_cancel, det_swap (ω := ω) (u (j + 1)) (u j), u.det_succ j, ← wallCoeff_def] at h
  rw [h]
  module

end RankTwo

section Divisors

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n]

/-- The divisor of a character `ℓ : N →ₗ[ℤ] ℤ` along the rays of `u`. -/
def characterDivisor (u : RayCycle ω n) : (N →ₗ[ℤ] ℤ) →ₗ[ℤ] (ZMod n → ℤ) where
  toFun ℓ j := ℓ (u j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem characterDivisor_apply (u : RayCycle ω n) (ℓ : N →ₗ[ℤ] ℤ) (j : ZMod n) :
    u.characterDivisor ℓ j = ℓ (u j) := (rfl)

/-- The divisor class group of a ray cycle: integer ray coefficients modulo character divisors. -/
abbrev ClassGroup (u : RayCycle ω n) : Type :=
  (ZMod n → ℤ) ⧸ LinearMap.range u.characterDivisor

/-- The quotient map sending an invariant divisor `∑ a_j D_j` to its class in `u.ClassGroup`. -/
def divisorClass (u : RayCycle ω n) : (ZMod n → ℤ) →ₗ[ℤ] u.ClassGroup := Submodule.mkQ _

/-- The class `[D_j]` of the `j`-th boundary component. -/
def rayDivisorClass (u : RayCycle ω n) (j : ZMod n) : u.ClassGroup :=
  u.divisorClass (Pi.single j 1)

/-- The anticanonical class `∑_j [D_j]`. -/
def anticanonicalClass (u : RayCycle ω n) : u.ClassGroup := ∑ j : ZMod n, u.rayDivisorClass j

theorem divisorClass_surjective (u : RayCycle ω n) : Function.Surjective u.divisorClass :=
  Submodule.mkQ_surjective _

theorem divisorClass_eq_zero_iff (u : RayCycle ω n) {a : ZMod n → ℤ} :
    u.divisorClass a = 0 ↔ ∃ ℓ : N →ₗ[ℤ] ℤ, u.characterDivisor ℓ = a := by
  rw [divisorClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

@[simp]
theorem divisorClass_characterDivisor (u : RayCycle ω n) (ℓ : N →ₗ[ℤ] ℤ) :
    u.divisorClass (u.characterDivisor ℓ) = 0 :=
  u.divisorClass_eq_zero_iff.2 ⟨ℓ, rfl⟩

/-- The intersection-degree vector `(H · D_j)_j` of an invariant divisor `a : ZMod n → ℤ`, given
at `j` by `a_{j-1} + a_{j+1} - c_j a_j`. -/
def divisorDegree (u : RayCycle ω n) : (ZMod n → ℤ) →ₗ[ℤ] (ZMod n → ℤ) where
  toFun a j := a (j - 1) + a (j + 1) - u.wallCoeff j * a j
  map_add' _ _ := by ext j; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem divisorDegree_apply (u : RayCycle ω n) (a : ZMod n → ℤ) (j : ZMod n) :
    u.divisorDegree a j = a (j - 1) + a (j + 1) - u.wallCoeff j * a j := (rfl)

/-- The intersection pairing on invariant divisors `a, b : ZMod n → ℤ`. -/
def divisorPairing (u : RayCycle ω n) : LinearMap.BilinForm ℤ (ZMod n → ℤ) :=
  LinearMap.mk₂ ℤ (fun a b ↦ ∑ j : ZMod n, a j * u.divisorDegree b j)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      ← Finset.mul_sum])

theorem divisorPairing_apply (u : RayCycle ω n) (a b : ZMod n → ℤ) :
    u.divisorPairing a b = ∑ j : ZMod n, a j * u.divisorDegree b j := (rfl)

/-- The divisor intersection pairing is symmetric. -/
theorem isSymm_divisorPairing (u : RayCycle ω n) : u.divisorPairing.IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun a b ↦ ?_
  simp only [divisorPairing_apply, divisorDegree_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have h1 : ∑ j : ZMod n, a j * b (j - 1) = ∑ j : ZMod n, b j * a (j + 1) :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun j ↦ by simp [mul_comm]
  have h2 : ∑ j : ZMod n, a j * b (j + 1) = ∑ j : ZMod n, b j * a (j - 1) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun j ↦ by simp [mul_comm]
  have h3 : ∑ j : ZMod n, a j * (u.wallCoeff j * b j) =
      ∑ j : ZMod n, b j * (u.wallCoeff j * a j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

theorem divisorPairing_single_right (u : RayCycle ω n) (a : ZMod n → ℤ) (j : ZMod n) :
    u.divisorPairing a (Pi.single j 1) = u.divisorDegree a j := by
  rw [u.isSymm_divisorPairing.eq, divisorPairing_apply]
  simp [Pi.single_apply]

@[simp]
theorem divisorPairing_single_self (u : RayCycle ω n) (j : ZMod n) :
    u.divisorPairing (Pi.single j 1) (Pi.single j 1) = -u.wallCoeff j := by
  rw [divisorPairing_single_right, divisorDegree_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (u.pred_ne_self j), Pi.single_eq_of_ne (u.succ_ne_self j)]
  ring

@[simp]
theorem divisorPairing_single_succ (u : RayCycle ω n) (j : ZMod n) :
    u.divisorPairing (Pi.single j 1) (Pi.single (j + 1) 1) = 1 := by
  have hne : j + 1 + 1 ≠ j := fun h ↦ u.succ_ne_pred j (eq_sub_of_add_eq h)
  rw [divisorPairing_single_right, divisorDegree_apply, add_sub_cancel_right, Pi.single_eq_same,
    Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (u.succ_ne_self j)]
  ring

@[simp]
theorem divisorPairing_single_pred (u : RayCycle ω n) (j : ZMod n) :
    u.divisorPairing (Pi.single j 1) (Pi.single (j - 1) 1) = 1 := by
  rw [u.isSymm_divisorPairing.eq]
  simpa [sub_add_cancel] using u.divisorPairing_single_succ (j - 1)

theorem divisorPairing_single_of_ne (u : RayCycle ω n) {i j : ZMod n}
    (h0 : j ≠ i) (h1 : j ≠ i + 1) (h2 : j ≠ i - 1) :
    u.divisorPairing (Pi.single i 1) (Pi.single j 1) = 0 := by
  rw [divisorPairing_single_right, divisorDegree_apply,
    Pi.single_eq_of_ne (fun h ↦ h1 (sub_eq_iff_eq_add.1 h)),
    Pi.single_eq_of_ne (fun h ↦ h2 (eq_sub_of_add_eq h)), Pi.single_eq_of_ne h0]
  simp

/-- Character divisors have zero degree on every boundary component. -/
theorem divisorDegree_characterDivisor (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (ℓ : N →ₗ[ℤ] ℤ) :
    u.divisorDegree (u.characterDivisor ℓ) = 0 := by
  ext j
  simp only [divisorDegree_apply, characterDivisor_apply, Pi.zero_apply]
  have h := congrArg ℓ (u.add_ray_eq_wallCoeff_smul hN j)
  rw [map_add, map_smul, smul_eq_mul] at h
  linarith

/-- The intersection-degree map `H ↦ (H · D_j)_j` on `u.ClassGroup`. -/
def classDegree (u : RayCycle ω n) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    u.ClassGroup →ₗ[ℤ] (ZMod n → ℤ) :=
  Submodule.liftQ _ u.divisorDegree <| by
    rintro _ ⟨ℓ, rfl⟩; exact u.divisorDegree_characterDivisor hN ℓ

@[simp]
theorem classDegree_divisorClass (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ZMod n → ℤ) :
    u.classDegree hN (u.divisorClass a) = u.divisorDegree a := (rfl)

/-- The intersection pairing on `u.ClassGroup`. -/
def classPairing (u : RayCycle ω n) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    LinearMap.BilinForm ℤ u.ClassGroup :=
  let rightLift : (ZMod n → ℤ) →ₗ[ℤ] u.ClassGroup →ₗ[ℤ] ℤ :=
    LinearMap.flip <| Submodule.liftQ _ u.divisorPairing.flip <| by
      rintro _ ⟨ℓ, rfl⟩
      refine LinearMap.ext fun a ↦ ?_
      have hflip : u.divisorPairing.flip (u.characterDivisor ℓ) a =
          u.divisorPairing a (u.characterDivisor ℓ) := rfl
      rw [LinearMap.zero_apply, hflip, divisorPairing_apply,
        u.divisorDegree_characterDivisor hN ℓ]
      simp
  Submodule.liftQ _ rightLift <| by
    rintro _ ⟨ℓ, rfl⟩
    refine LinearMap.ext fun H ↦ ?_
    obtain ⟨b, rfl⟩ := u.divisorClass_surjective H
    dsimp only [rightLift, divisorClass]
    rw [LinearMap.flip_apply, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
    have hflip : u.divisorPairing.flip b (u.characterDivisor ℓ) =
        u.divisorPairing (u.characterDivisor ℓ) b := rfl
    rw [hflip, u.isSymm_divisorPairing.eq, divisorPairing_apply,
      u.divisorDegree_characterDivisor hN ℓ]
    simp

@[simp]
theorem classPairing_divisorClass (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a b : ZMod n → ℤ) :
    u.classPairing hN (u.divisorClass a) (u.divisorClass b) = u.divisorPairing a b := (rfl)

theorem isSymm_classPairing (u : RayCycle ω n) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    (u.classPairing hN).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun H₁ H₂ ↦ ?_
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H₁
  obtain ⟨b, rfl⟩ := u.divisorClass_surjective H₂
  simpa only [classPairing_divisorClass] using u.isSymm_divisorPairing.eq a b

theorem classPairing_rayDivisorClass_right (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (H : u.ClassGroup) (j : ZMod n) :
    u.classPairing hN H (u.rayDivisorClass j) = u.classDegree hN H j := by
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H
  rw [rayDivisorClass, classPairing_divisorClass, divisorPairing_single_right,
    classDegree_divisorClass]

@[simp]
theorem classPairing_rayDivisorClass_self (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (j : ZMod n) :
    u.classPairing hN (u.rayDivisorClass j) (u.rayDivisorClass j) = -u.wallCoeff j := by
  rw [rayDivisorClass, classPairing_divisorClass, divisorPairing_single_self]

@[simp]
theorem classPairing_rayDivisorClass_succ (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (j : ZMod n) :
    u.classPairing hN (u.rayDivisorClass j) (u.rayDivisorClass (j + 1)) = 1 := by
  rw [rayDivisorClass, rayDivisorClass, classPairing_divisorClass, divisorPairing_single_succ]

theorem classPairing_rayDivisorClass_of_ne (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) {i j : ZMod n} (h0 : j ≠ i) (h1 : j ≠ i + 1) (h2 : j ≠ i - 1) :
    u.classPairing hN (u.rayDivisorClass i) (u.rayDivisorClass j) = 0 :=
  u.divisorPairing_single_of_ne h0 h1 h2

end Divisors

section ExactSequence

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n]

/-- The degree-sequence map `s ↦ ∑_j s_j u_j` from `ZMod n → ℤ` to `N`. -/
def raySum (u : RayCycle ω n) : (ZMod n → ℤ) →ₗ[ℤ] N where
  toFun s := ∑ j : ZMod n, s j • u j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem raySum_apply (u : RayCycle ω n) (s : ZMod n → ℤ) :
    u.raySum s = ∑ j : ZMod n, s j • u j := (rfl)

/-- The vector `z_j = a_{j+1} u_j - a_j u_{j+1}` used to invert `divisorDegree` on `ker raySum`
and to prove the area identity. -/
private def cyclePotential (u : RayCycle ω n) (a : ZMod n → ℤ) (j : ZMod n) : N :=
  a (j + 1) • u j - a j • u (j + 1)

private theorem cyclePotential_sub_pred (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ZMod n → ℤ) (j : ZMod n) :
    cyclePotential u a j - cyclePotential u a (j - 1) = u.divisorDegree a j • u j := by
  simp only [cyclePotential, sub_add_cancel, divisorDegree_apply]
  have hw := u.add_ray_eq_wallCoeff_smul hN j
  have h1 : a j • u (j - 1) + a j • u (j + 1) = (u.wallCoeff j * a j) • u j := by
    rw [← smul_add, hw, smul_smul, mul_comm]
  calc
    a (j + 1) • u j - a j • u (j + 1) - (a j • u (j - 1) - a (j - 1) • u j)
        = (a (j - 1) + a (j + 1)) • u j - (a j • u (j - 1) + a j • u (j + 1)) := by module
    _ = (a (j - 1) + a (j + 1) - u.wallCoeff j * a j) • u j := by rw [h1, sub_smul]

private theorem det_cyclePotential_pred (u : RayCycle ω n) (a : ZMod n → ℤ) (j : ZMod n) :
    ω ![cyclePotential u a (j - 1), u j] = a j := by
  rw [cyclePotential, sub_add_cancel, det_sub_left, ω.map_vecCons_smul, ω.map_vecCons_smul,
    smul_eq_mul, smul_eq_mul, det_self (ω := ω), u.det_pred j]
  ring

/-- Partial sum of `u.divisorDegree a` from cut `k₀` telescopes to `cyclePotential`. -/
private theorem sum_range_divisorDegree_smul (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ZMod n → ℤ) (k₀ : ZMod n) :
    ∀ m : ℕ, (∑ p ∈ Finset.range m, u.divisorDegree a (k₀ + (p : ℕ)) • u (k₀ + (p : ℕ))) =
      cyclePotential u a (k₀ + (m : ℕ) - 1) - cyclePotential u a (k₀ - 1)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_divisorDegree_smul u hN a k₀ m,
      ← cyclePotential_sub_pred u hN a (k₀ + (m : ℕ))]
    have hidx : k₀ + ((m + 1 : ℕ) : ZMod n) - 1 = k₀ + (m : ℕ) := by push_cast; ring
    rw [hidx]
    abel

/-- Reindex a sum over `ZMod n` starting at `k₀` as a range sum. -/
private theorem sum_zmod_eq_sum_range_of_ray (_u : RayCycle ω n) {A : Type*} [AddCommMonoid A]
    (k₀ : ZMod n) (f : ZMod n → A) :
    ∑ j : ZMod n, f j = ∑ p ∈ Finset.range n, f (k₀ + (p : ℕ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h1 : (∑ j : ZMod (m + 1), f j) = ∑ j : ZMod (m + 1), f (k₀ + j) :=
    (Fintype.sum_equiv (Equiv.addLeft k₀) (fun j ↦ f (k₀ + j)) f fun _ ↦ rfl).symm
  have h2 : (∑ j : ZMod (m + 1), f (k₀ + j)) = ∑ p : Fin (m + 1), f (k₀ + (p : ℕ)) :=
    Finset.sum_congr rfl fun p _ ↦
      congrArg (fun x ↦ f (k₀ + x)) (ZMod.natCast_zmod_val p).symm
  rw [h1, h2, Fin.sum_univ_eq_sum_range (fun p : ℕ ↦ f (k₀ + (p : ℕ)))]

/-- The map `s ↦ ∑_j s_j u_j` is surjective because `u_0` and `u_1` form a `ℤ`-basis of `N`. -/
theorem raySum_surjective (u : RayCycle ω n) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    Function.Surjective u.raySum := by
  intro y
  refine ⟨fun j ↦ (if j = 0 then ω ![y, u 1] else 0) + (if j = 1 then ω ![u 0, y] else 0), ?_⟩
  have h01 : (0 : ZMod n) ≠ 1 := by simpa using (u.succ_ne_self 0).symm
  rw [raySum_apply]
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simpa [h01] using (u.eq_det_smul_add_det_smul hN 0 y).symm

/-- Every divisor class satisfies `∑_j (H · D_j) u_j = 0`. -/
@[simp]
theorem raySum_classDegree (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (H : u.ClassGroup) :
    u.raySum (u.classDegree hN H) = 0 := by
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H
  rw [classDegree_divisorClass, raySum_apply, u.sum_zmod_eq_sum_range_of_ray 0,
    sum_range_divisorDegree_smul u hN a 0 n]
  simp

theorem raySum_comp_classDegree (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    u.raySum.comp (u.classDegree hN) = 0 :=
  LinearMap.ext fun H ↦ u.raySum_classDegree hN H

/-- A divisor class is uniquely determined by its intersection degrees with the boundary rays. -/
theorem classDegree_injective (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    Function.Injective (u.classDegree hN) := by
  rw [injective_iff_map_eq_zero]
  intro H hH
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H
  rw [classDegree_divisorClass] at hH
  have hconst : ∀ m : ℕ, cyclePotential u a (m : ZMod n) = cyclePotential u a 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := u.cyclePotential_sub_pred hN a ((m + 1 : ℕ) : ZMod n)
      have hm1 : (((m + 1 : ℕ) : ZMod n) - 1) = (m : ZMod n) := by push_cast; ring
      rw [hm1, congrFun hH ((m + 1 : ℕ) : ZMod n), Pi.zero_apply, zero_smul, sub_eq_zero] at hs
      exact hs.trans ih
  refine u.divisorClass_eq_zero_iff.2 ⟨ω.toMultilinearMap.toBilinMap (cyclePotential u a 0), ?_⟩
  ext j
  have hj : cyclePotential u a (j - 1) = cyclePotential u a 0 := by
    rw [← ZMod.natCast_zmod_val (j - 1)]
    exact hconst (j - 1).val
  have hdet : ω ![cyclePotential u a 0, u j] = a j := by
    rw [← hj]
    exact u.det_cyclePotential_pred a j
  rw [characterDivisor_apply]
  exact (MultilinearMap.toBilinMap_apply _ _ _).trans hdet

/-- Partial sums of `s_j u_j` when `∑ s_j u_j = 0`, indexed over `ZMod n`. -/
private theorem exists_cycleStep_of_raySum_eq_zero (u : RayCycle ω n) {s : ZMod n → ℤ}
    (hs : u.raySum s = 0) :
    ∃ z' : ZMod n → N, ∀ j : ZMod n, z' (j + 1) = z' j + s j • u j := by
  let z : ℕ → N := Nat.rec 0 (fun k acc ↦ acc + s (k : ZMod n) • u (k : ZMod n))
  have hzn : z n = 0 := by
    have hzsum : ∀ m : ℕ, z m = ∑ k ∈ Finset.range m, s (k : ZMod n) • u (k : ZMod n) := by
      intro m; induction m with | zero => rfl | succ m ih => simp [z, Finset.sum_range_succ, ih]
    rw [hzsum n]
    simpa [raySum_apply, u.sum_zmod_eq_sum_range_of_ray 0 (fun j ↦ s j • u j)] using hs
  refine ⟨fun j ↦ z j.val, fun j ↦ ?_⟩
  have : Fact (1 < n) := ⟨by have := u.three_le; omega⟩
  by_cases hlt : j.val + 1 < n
  · have hv' : (j + 1).val = j.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one n, Nat.mod_eq_of_lt hlt]
    simp [hv', z]
  · have heq : j.val + 1 = n := by have := j.val_lt; omega
    have hv' : (j + 1).val = 0 := by rw [ZMod.val_add, ZMod.val_one n, heq, Nat.mod_self]
    have hzstep : z (j.val + 1) = z j.val + s j • u j := by simp [z]
    rw [heq, hzn] at hzstep; dsimp only; rw [hv', ← hzstep]; rfl

/-- The image of `classDegree` is the kernel of `raySum`. -/
theorem range_classDegree_eq_ker_raySum (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    LinearMap.range (u.classDegree hN) = LinearMap.ker u.raySum := by
  refine le_antisymm (LinearMap.range_le_ker_iff.2 (u.raySum_comp_classDegree hN)) ?_
  intro s hs
  rw [LinearMap.mem_ker] at hs
  obtain ⟨z', hz'_succ⟩ := u.exists_cycleStep_of_raySum_eq_zero hs
  let a : ZMod n → ℤ := fun j ↦ ω ![z' j, u j]
  have hcp (k : ZMod n) : cyclePotential u a k = z' (k + 1) := by
    have hexp := u.eq_det_smul_add_det_smul hN k (z' (k + 1))
    have hdet2 : ω ![u k, z' (k + 1)] = -a k := by
      rw [hz'_succ k, det_add_right, det_smul_right, det_self (ω := ω), mul_zero, add_zero,
        det_swap (ω := ω)]
    rw [hdet2] at hexp
    simpa [cyclePotential, a, sub_eq_add_neg, neg_smul] using hexp.symm
  refine ⟨u.divisorClass a, ?_⟩
  rw [classDegree_divisorClass]
  ext j
  have hdiff := u.cyclePotential_sub_pred hN a j
  rw [hcp j, hcp (j - 1), sub_add_cancel, hz'_succ j, add_sub_cancel_left] at hdiff
  have hsmul : (u.divisorDegree a j - s j) • u j = 0 := by rw [sub_smul, hdiff, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 hsmul).resolve_right (u.ray_ne_zero j))

/-- The degree sequence `0 → ClassGroup → ℤ^n → N → 0` is exact at `ℤ^n`. -/
theorem exact_classDegree_raySum (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    Function.Exact (u.classDegree hN) u.raySum :=
  LinearMap.exact_iff.2 (u.range_classDegree_eq_ker_raySum hN).symm

/-- The isomorphism `ClassGroup ≃ₗ[ℤ] ker raySum`. -/
noncomputable def classDegreeEquivKerRaySum (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    u.ClassGroup ≃ₗ[ℤ] LinearMap.ker u.raySum :=
  (LinearEquiv.ofInjective (u.classDegree hN) (u.classDegree_injective hN)).trans
    (LinearEquiv.ofEq _ _ (u.range_classDegree_eq_ker_raySum hN))

@[simp]
theorem coe_classDegreeEquivKerRaySum_apply (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (H : u.ClassGroup) :
    (u.classDegreeEquivKerRaySum hN H : ZMod n → ℤ) = u.classDegree hN H := (rfl)

/-- The class group of a ray cycle is torsion-free. -/
theorem isTorsionFree_classGroup (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    Module.IsTorsionFree ℤ u.ClassGroup :=
  (u.classDegree_injective hN).moduleIsTorsionFree _ (map_smul _)

/-- The class group of a ray cycle is finite and free abelian of rank `n - 2`. -/
theorem finite_classGroup (u : RayCycle ω n) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    Module.Finite ℤ u.ClassGroup :=
  Module.Finite.of_injective (u.classDegree hN) (u.classDegree_injective hN)

theorem free_classGroup (u : RayCycle ω n) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    Module.Free ℤ u.ClassGroup :=
  have := u.isTorsionFree_classGroup hN
  have := u.finite_classGroup hN
  inferInstance

theorem finrank_classGroup (u : RayCycle ω n) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    Module.finrank ℤ u.ClassGroup + 2 = n := by
  have := Module.finite_of_finrank_eq_succ hN
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker u.raySum)
  rw [(u.raySum.quotKerEquivOfSurjective (u.raySum_surjective hN)).finrank_eq, hN,
    ← (u.classDegreeEquivKerRaySum hN).finrank_eq, Module.finrank_pi, ZMod.card] at h1
  omega

/-- The intersection lattice on `ℚ ⊗[ℤ] u.ClassGroup` induced by `u.classPairing`. -/
noncomputable def classGroupLattice (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    IntegralLattice (ℚ ⊗[ℤ] u.ClassGroup) :=
  letI := u.free_classGroup hN
  letI := u.finite_classGroup hN
  IntegralLattice.ofIntegralForm (u.classPairing hN) (u.isSymm_classPairing hN)

@[simp]
theorem classGroupLattice_form (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    (u.classGroupLattice hN).form = (u.classPairing hN).baseChange ℚ := by
  let _ := u.free_classGroup hN
  let _ := u.finite_classGroup hN
  exact IntegralLattice.ofIntegralForm_form _ _

/-- Identification of `u.ClassGroup` with `TauCeti.Toric.Fan.ClassGroup Φ` when `u` enumerates
the primitive ray generators of `Φ`. -/
noncomputable def classGroupEquivFanClassGroup (u : RayCycle ω n)
    {V : Type*} [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)
    (e : ZMod n ≃ Φ.Ray) (he : ∀ j, u j = (e j).primitiveGenerator) :
    u.ClassGroup ≃ₗ[ℤ] Φ.ClassGroup :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) e) <| by
    ext a
    simp only [Submodule.mem_map, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
      refine ⟨ℓ.toAddMonoidHom, ?_⟩
      ext rho
      obtain ⟨j, rfl⟩ := e.surjective rho
      simp [he, LinearEquiv.piCongrLeft'_apply, e.symm_apply_apply]
    · rintro ⟨m, hm⟩
      refine ⟨u.characterDivisor m.toIntLinearMap, ⟨m.toIntLinearMap, rfl⟩, ?_⟩
      ext rho
      obtain ⟨j, rfl⟩ := e.surjective rho
      have hmj := congrFun hm (e j)
      simpa [he, LinearEquiv.piCongrLeft'_apply, e.symm_apply_apply] using hmj

@[simp]
theorem classGroupEquivFanClassGroup_divisorClass (u : RayCycle ω n)
    {V : Type*} [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)
    (e : ZMod n ≃ Φ.Ray) (he : ∀ j, u j = (e j).primitiveGenerator) (a : ZMod n → ℤ) :
    u.classGroupEquivFanClassGroup Φ e he (u.divisorClass a) =
      Φ.divisorClass (a ∘ e.symm) := by
  rw [Fan.divisorClass_apply]
  rfl

end ExactSequence

section AreaIdentity

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n]

/-- The counterclockwise area sum `∑_{p < q} s_{k₀+p} s_{k₀+q} ω(u_{k₀+p}, u_{k₀+q})` along the
linear order obtained by cutting the cycle at `k₀`. -/
def cutAreaSum (u : RayCycle ω n) (k₀ : ZMod n) (s : ZMod n → ℤ) : ℤ :=
  ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ p < q),
    s (k₀ + (p : ℕ)) * s (k₀ + (q : ℕ)) * ω ![u (k₀ + (p : ℕ)), u (k₀ + (q : ℕ))]

/-- The clockwise area sum `∑_{p < q} s_{k₀-p} s_{k₀-q} ω(u_{k₀-p}, u_{k₀-q})`. -/
def clockwiseAreaSum (u : RayCycle ω n) (k₀ : ZMod n) (s : ZMod n → ℤ) : ℤ :=
  ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ p < q),
    s (k₀ - (p : ℕ)) * s (k₀ - (q : ℕ)) * ω ![u (k₀ - (p : ℕ)), u (k₀ - (q : ℕ))]

private theorem cutAreaSum_split_succ {m : ℕ} (u : RayCycle ω (m + 1)) (k₀ : ZMod (m + 1))
    (s : ZMod (m + 1) → ℤ) :
    u.cutAreaSum (k₀ + 1) s =
      (∑ p : Fin m, ∑ q : Fin m, if p < q then s (k₀ + 1 + (p : ℕ)) *
        s (k₀ + 1 + (q : ℕ)) * ω ![u (k₀ + 1 + (p : ℕ)), u (k₀ + 1 + (q : ℕ))] else 0) +
      ∑ p : Fin m, s (k₀ + 1 + (p : ℕ)) * s k₀ * ω ![u (k₀ + 1 + (p : ℕ)), u k₀] := by
  have hlast : k₀ + 1 + (m : ℕ) = k₀ := by
    have hm : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self (m + 1)
    push_cast at hm; linear_combination hm
  simp only [cutAreaSum, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [not_lt_of_ge (Fin.le_last _), ↓reduceIte, Finset.sum_const_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.castSucc_lt_last, ↓reduceIte, hlast,
    Fin.castSucc_lt_castSucc_iff]

private theorem cutAreaSum_split_zero {m : ℕ} (u : RayCycle ω (m + 1)) (k₀ : ZMod (m + 1))
    (s : ZMod (m + 1) → ℤ) :
    u.cutAreaSum k₀ s =
      (∑ q : Fin m, s k₀ * s (k₀ + 1 + (q : ℕ)) * ω ![u k₀, u (k₀ + 1 + (q : ℕ))]) +
      ∑ p : Fin m, ∑ q : Fin m, if p < q then s (k₀ + 1 + (p : ℕ)) *
        s (k₀ + 1 + (q : ℕ)) * ω ![u (k₀ + 1 + (p : ℕ)), u (k₀ + 1 + (q : ℕ))] else 0 := by
  have hsucc (x : Fin m) : ((x.succ : ℕ) : ZMod (m + 1)) = 1 + (x : ℕ) := by
    rw [Fin.val_succ]; push_cast; ring
  simp only [cutAreaSum, Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun p _ ↦ ?_)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, lt_self_iff_false, ↓reduceIte,
      Fin.succ_pos, zero_add, hsucc, ← add_assoc]
  · rw [Fin.sum_univ_succ]
    simp only [not_lt_of_gt (Fin.succ_pos p), ↓reduceIte, zero_add, Fin.succ_lt_succ_iff,
      hsucc, ← add_assoc]

/-- Shift identity on `n = m + 1` rays: moving the cut from `k₀` to `k₀ + 1` changes `cutAreaSum`
by `-2 s_{k₀} ∑ s_j ω(u_{k₀}, u_j)`. -/
private theorem cutAreaSum_shift_succ {m : ℕ} (u : RayCycle ω (m + 1)) (k₀ : ZMod (m + 1))
    (s : ZMod (m + 1) → ℤ) :
    u.cutAreaSum (k₀ + 1) s - u.cutAreaSum k₀ s =
      -2 * s k₀ * ∑ j : ZMod (m + 1), s j * ω ![u k₀, u j] := by
  have hsucc (x : Fin m) : ((x.succ : ℕ) : ZMod (m + 1)) = 1 + (x : ℕ) := by
    rw [Fin.val_succ]; push_cast; ring
  have hsum : (∑ j : ZMod (m + 1), s k₀ * s j * ω ![u k₀, u j]) =
      ∑ q : Fin m, s k₀ * s (k₀ + 1 + (q : ℕ)) * ω ![u k₀, u (k₀ + 1 + (q : ℕ))] := by
    rw [u.sum_zmod_eq_sum_range_of_ray k₀, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ,
      Fin.val_zero, Nat.cast_zero, add_zero, det_self (ω := ω), mul_zero, zero_add]
    exact Finset.sum_congr rfl fun x _ ↦ congrArg (fun idx ↦ s k₀ * s idx * ω ![u k₀, u idx])
      (by rw [hsucc, add_assoc])
  have hneg :
      (∑ p : Fin m, s (k₀ + 1 + (p : ℕ)) * s k₀ * ω ![u (k₀ + 1 + (p : ℕ)), u k₀]) =
      -∑ q : Fin m, s k₀ * s (k₀ + 1 + (q : ℕ)) * ω ![u k₀, u (k₀ + 1 + (q : ℕ))] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [det_swap (ω := ω) (u (k₀ + 1 + (p : ℕ))) (u k₀)]
    ring
  rw [u.cutAreaSum_split_succ k₀ s, u.cutAreaSum_split_zero k₀ s, hneg, ← hsum]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- Moving the cut from `k₀` to `k₀ + 1` changes `cutAreaSum` by
`-2 s_{k₀} ω(u_{k₀}, ∑ s_j u_j)`. -/
theorem cutAreaSum_shift (u : RayCycle ω n) (k₀ : ZMod n) (s : ZMod n → ℤ) :
    u.cutAreaSum (k₀ + 1) s - u.cutAreaSum k₀ s = -2 * s k₀ * ω ![u k₀, u.raySum s] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hlin : (∑ j : ZMod (m + 1), s j * ω ![u k₀, u j]) = ω ![u k₀, u.raySum s] := by
    simp only [raySum_apply, det_sum_right, det_smul_right]
  rw [u.cutAreaSum_shift_succ k₀ s, hlin]

/-- When `∑ s_j u_j = 0`, `cutAreaSum` does not depend on the choice of cut `k₀`. -/
theorem cutAreaSum_eq_of_raySum_eq_zero (u : RayCycle ω n) {s : ZMod n → ℤ}
    (hs : u.raySum s = 0) (k₀ k₁ : ZMod n) :
    u.cutAreaSum k₁ s = u.cutAreaSum k₀ s := by
  have hstep (k : ZMod n) : u.cutAreaSum (k + 1) s = u.cutAreaSum k s := by
    have h := u.cutAreaSum_shift k s
    rw [hs, ω.map_coord_zero (1 : Fin 2) rfl, mul_zero] at h
    linarith
  have hnat (k : ZMod n) (m : ℕ) : u.cutAreaSum (k + (m : ℕ)) s = u.cutAreaSum k s := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hstep, ih]
  have hk : k₁ = k₀ + ((k₁ - k₀).val : ℕ) := by simp
  rw [hk, hnat]

/-- Reversing the cyclic order negates the area sum. -/
theorem clockwiseAreaSum_eq_neg_cutAreaSum (u : RayCycle ω n) (k₀ : ZMod n) (s : ZMod n → ℤ) :
    u.clockwiseAreaSum k₀ s = -u.cutAreaSum (k₀ + 1) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let f : ZMod (m + 1) → ZMod (m + 1) → ℤ := fun i j ↦ s i * s j * ω ![u i, u j]
  have hrev (p : Fin (m + 1)) : k₀ - ((Fin.rev p : Fin (m + 1)) : ℕ) = k₀ + 1 + (p : ℕ) := by
    have hsub : m + 1 - (p.val + 1) = m - p.val := by omega
    rw [Fin.val_rev, hsub, Nat.cast_sub (Nat.le_of_lt_succ p.isLt)]
    have hm : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self (m + 1)
    push_cast at hm; linear_combination -hm
  have hrev' (r : Fin (m + 1)) : k₀ + 1 + ((Fin.rev r : Fin (m + 1)) : ℕ) = k₀ - (r : ℕ) := by
    rw [← hrev (Fin.rev r), Fin.rev_rev]
  calc
    u.clockwiseAreaSum k₀ s = ∑ q : Fin (m + 1), ∑ p : Fin (m + 1),
        if p < q then f (k₀ - (p : ℕ)) (k₀ - (q : ℕ)) else 0 := by
      simp only [clockwiseAreaSum, f, Finset.sum_filter]; exact Finset.sum_comm
    _ = ∑ q : Fin (m + 1), ∑ p : Fin (m + 1),
        if q < p then f (k₀ + 1 + (p : ℕ)) (k₀ + 1 + (q : ℕ)) else 0 := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun q ↦
        Fintype.sum_equiv Fin.revPerm _ _ fun p ↦ ?_
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev]; rw [hrev' p, hrev' q]
    _ = -∑ q : Fin (m + 1), ∑ p : Fin (m + 1),
        if q < p then f (k₀ + 1 + (q : ℕ)) (k₀ + 1 + (p : ℕ)) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs
      · simp only [f, det_swap (ω := ω) (u (k₀ + 1 + (p : ℕ))) (u (k₀ + 1 + (q : ℕ)))]; ring
      · simp
    _ = -u.cutAreaSum (k₀ + 1) s := by simp only [cutAreaSum, f, Finset.sum_filter]

/-- Telescoping partial sum over `{p < q}` for `u.divisorDegree a`. -/
private theorem sum_filter_lt_divisorDegree_smul (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ZMod n → ℤ) (k₀ : ZMod n) (q : Fin n) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
      u.divisorDegree a (k₀ + (p : ℕ)) • u (k₀ + (p : ℕ))) =
    cyclePotential u a (k₀ + (q : ℕ) - 1) - cyclePotential u a (k₀ - 1) := by
  have hbij : (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
      u.divisorDegree a (k₀ + (p : ℕ)) • u (k₀ + (p : ℕ))) =
      ∑ p ∈ Finset.range q.val, u.divisorDegree a (k₀ + (p : ℕ)) • u (k₀ + (p : ℕ)) := by
    refine Finset.sum_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp; exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
    · intro p₁ _ p₂ _ h; exact Fin.ext h
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨⟨r, hr.trans q.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩
  rw [hbij, sum_range_divisorDegree_smul u hN a k₀ q.val]

/-- Inner sum for `cutAreaSum_classDegree` evaluated via `cyclePotential`. -/
private theorem cutAreaSum_inner_divisorDegree (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ZMod n → ℤ) (k₀ : ZMod n) (q : Fin n) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
      u.divisorDegree a (k₀ + (p : ℕ)) * u.divisorDegree a (k₀ + (q : ℕ)) *
        ω ![u (k₀ + (p : ℕ)), u (k₀ + (q : ℕ))]) =
    u.divisorDegree a (k₀ + (q : ℕ)) *
      (a (k₀ + (q : ℕ)) - ω ![cyclePotential u a (k₀ - 1), u (k₀ + (q : ℕ))]) := by
  have hsum_det : (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
      u.divisorDegree a (k₀ + (p : ℕ)) * ω ![u (k₀ + (p : ℕ)), u (k₀ + (q : ℕ))]) =
      ω ![∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
        u.divisorDegree a (k₀ + (p : ℕ)) • u (k₀ + (p : ℕ)), u (k₀ + (q : ℕ))] := by
    rw [det_sum_left]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [ω.map_vecCons_smul, smul_eq_mul]
  have hcalc : (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
      u.divisorDegree a (k₀ + (p : ℕ)) * u.divisorDegree a (k₀ + (q : ℕ)) *
        ω ![u (k₀ + (p : ℕ)), u (k₀ + (q : ℕ))]) =
      u.divisorDegree a (k₀ + (q : ℕ)) * ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
        u.divisorDegree a (k₀ + (p : ℕ)) * ω ![u (k₀ + (p : ℕ)), u (k₀ + (q : ℕ))] := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hcalc, hsum_det, u.sum_filter_lt_divisorDegree_smul hN a k₀ q, det_sub_left,
    det_cyclePotential_pred]

/-- **Area identity** (counterclockwise order): for any class `H` and any cut `k₀`,
`∑_{p < q} (H · D_{k₀+p})(H · D_{k₀+q}) ω(u_{k₀+p}, u_{k₀+q}) = H · H`. -/
theorem cutAreaSum_classDegree (u : RayCycle ω n) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2)
    (k₀ : ZMod n) (H : u.ClassGroup) :
    u.cutAreaSum k₀ (u.classDegree hN H) = u.classPairing hN H H := by
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H
  have hray : (∑ q : Fin n, u.divisorDegree a (k₀ + (q : ℕ)) *
      ω ![cyclePotential u a (k₀ - 1), u (k₀ + (q : ℕ))]) = 0 := by
    have hrs : u.raySum (u.divisorDegree a) = 0 := by
      simpa using u.raySum_classDegree hN (u.divisorClass a)
    have h0 : ω ![cyclePotential u a (k₀ - 1), u.raySum (u.divisorDegree a)] = 0 := by
      rw [hrs, ω.map_coord_zero (1 : Fin 2) rfl]
    rw [raySum_apply, u.sum_zmod_eq_sum_range_of_ray k₀, ← Fin.sum_univ_eq_sum_range,
      det_sum_right] at h0
    simpa only [det_smul_right] using h0
  calc
    u.cutAreaSum k₀ (u.classDegree hN (u.divisorClass a)) =
        ∑ q : Fin n, ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
          u.divisorDegree a (k₀ + (p : ℕ)) * u.divisorDegree a (k₀ + (q : ℕ)) *
            ω ![u (k₀ + (p : ℕ)), u (k₀ + (q : ℕ))] := by
      rw [classDegree_divisorClass, cutAreaSum]; simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = (∑ q : Fin n, a (k₀ + (q : ℕ)) * u.divisorDegree a (k₀ + (q : ℕ))) -
        ∑ q : Fin n, u.divisorDegree a (k₀ + (q : ℕ)) *
          ω ![cyclePotential u a (k₀ - 1), u (k₀ + (q : ℕ))] := by
      simp_rw [u.cutAreaSum_inner_divisorDegree hN a k₀, mul_sub, Finset.sum_sub_distrib,
        mul_comm (u.divisorDegree a _)]
    _ = u.classPairing hN (u.divisorClass a) (u.divisorClass a) := by
      rw [hray, sub_zero, classPairing_divisorClass, divisorPairing_apply,
        u.sum_zmod_eq_sum_range_of_ray k₀, ← Fin.sum_univ_eq_sum_range]

/-- **Area identity** (clockwise order): listing the boundary components in clockwise order
reverses the sign of the area sum to `-H · H`. -/
theorem clockwiseAreaSum_classDegree (u : RayCycle ω n) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (k₀ : ZMod n) (H : u.ClassGroup) :
    u.clockwiseAreaSum k₀ (u.classDegree hN H) = -u.classPairing hN H H := by
  rw [clockwiseAreaSum_eq_neg_cutAreaSum, cutAreaSum_classDegree]

end AreaIdentity

section Examples

/-- The ray cycle of `ℙ²`, with primitive rays `(1, 0), (0, 1), (-1, -1)`. -/
def projectivePlane :
    RayCycle (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ) 3 where
  ray j := match j.val with | 0 => ![1, 0] | 1 => ![0, 1] | _ => ![-1, -1]
  det_succ j := by fin_cases j <;> decide

@[simp]
theorem projectivePlane_wallCoeff (j : ZMod 3) : projectivePlane.wallCoeff j = -1 := by
  fin_cases j <;> decide

/-- On `ℙ²`, a line `D₀` has degrees `(1, 1, 1)`, self-intersection `1`, and clockwise area
sum `-1`. -/
theorem projectivePlane_line_checks :
    let H := projectivePlane.rayDivisorClass 0
    let hN : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by simp
    (projectivePlane.classDegree hN H = fun _ ↦ 1) ∧
      projectivePlane.cutAreaSum 0 (projectivePlane.classDegree hN H) = 1 ∧
      projectivePlane.clockwiseAreaSum 0 (projectivePlane.classDegree hN H) = -1 := by
  intro H hN
  have hdeg : projectivePlane.classDegree hN H = fun _ ↦ 1 := by ext j; fin_cases j <;> decide
  refine ⟨hdeg, ?_, ?_⟩
  · rw [cutAreaSum_classDegree, classPairing_rayDivisorClass_self, projectivePlane_wallCoeff]; ring
  · rw [clockwiseAreaSum_classDegree, classPairing_rayDivisorClass_self,
      projectivePlane_wallCoeff]; ring

/-- Changing the cut moves `cutAreaSum` when `∑ s_j u_j ≠ 0`, illustrated on `ℙ²` with
`s = (1, 1, 0)`. -/
theorem projectivePlane_cut_dependence :
    let s : ZMod 3 → ℤ := fun j ↦ match j.val with | 0 => 1 | 1 => 1 | _ => 0
    projectivePlane.cutAreaSum 0 s = 1 ∧ projectivePlane.cutAreaSum 1 s = -1 := by
  decide

private theorem zmod4_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private theorem zmod4_vals :
    (0 + 1 : ZMod 4) = 1 ∧ (1 + 1 : ZMod 4) = 2 ∧ (2 + 1 : ZMod 4) = 3 ∧
      (3 + 1 : ZMod 4) = 0 ∧
      ((1 : ZMod 4) = 0 ↔ False) ∧ ((2 : ZMod 4) = 0 ↔ False) ∧
      ((2 : ZMod 4) = 1 ↔ False) ∧ ((3 : ZMod 4) = 0 ↔ False) ∧
      ((3 : ZMod 4) = 1 ↔ False) ∧ ((3 : ZMod 4) = 2 ↔ False) := by
  decide

private theorem zmod4_sub_vals :
    ((-1 : ZMod 4) = 0 ↔ False) ∧ ((-1 : ZMod 4) = 1 ↔ False) ∧ ((-1 : ZMod 4) = 2 ↔ False) ∧
      (1 - 1 : ZMod 4) = 0 ∧ (2 - 1 : ZMod 4) = 1 ∧ (3 - 1 : ZMod 4) = 2 := by
  decide

/-- The ray cycle of the Hirzebruch surface `F_k`, with primitive rays
`(1, 0), (0, 1), (-1, -k), (0, -1)`. -/
def hirzebruch (k : ℤ) :
    RayCycle (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ) 4 where
  ray j :=
    if j = 0 then ![1, 0] else if j = 1 then ![0, 1] else if j = 2 then ![-1, -k] else ![0, -1]
  det_succ j := by
    have hdet (a b : Fin 2 → ℤ) : Matrix.detRowAlternating ![a, b] = a 0 * b 1 - a 1 * b 0 :=
      Matrix.det_fin_two ![a, b]
    rcases zmod4_cases j with rfl | rfl | rfl | rfl <;> simp [hdet, zmod4_vals]

@[simp]
theorem hirzebruch_wallCoeff (k : ℤ) (j : ZMod 4) :
    (hirzebruch k).wallCoeff j =
      if j = 0 then 0 else if j = 1 then -k else if j = 2 then 0 else k := by
  have hdet (a b : Fin 2 → ℤ) : Matrix.detRowAlternating ![a, b] = a 0 * b 1 - a 1 * b 0 :=
    Matrix.det_fin_two ![a, b]
  rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
    simp [wallCoeff, hirzebruch, zmod4_vals, zmod4_sub_vals, hdet]

/-- On `F_0 = ℙ¹ × ℙ¹`, the class `H = a D₀ + b D₁` has degrees `(b, a, b, a)` and
`H · H = 2 a b`. -/
theorem hirzebruch_zero_area (a b : ℤ) :
    let H := a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1
    let hN : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by simp
    ((hirzebruch 0).classDegree hN H =
        fun j ↦ match j.val with | 0 => b | 1 => a | 2 => b | _ => a) ∧
      (hirzebruch 0).classPairing hN H H = 2 * a * b := by
  intro H hN
  have hd0 : (hirzebruch 0).divisorDegree (Pi.single 0 1) =
      fun j ↦ match j.val with | 0 => 0 | 1 => 1 | 2 => 0 | _ => 1 := by
    ext j; fin_cases j <;> decide
  have hd1 : (hirzebruch 0).divisorDegree (Pi.single 1 1) =
      fun j ↦ match j.val with | 0 => 1 | 1 => 0 | 2 => 1 | _ => 0 := by
    ext j; fin_cases j <;> decide
  refine ⟨?_, ?_⟩
  · ext j
    simp only [H, rayDivisorClass, map_add, map_smul, classDegree_divisorClass, hd0, hd1,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases j <;> simp only [ZMod.val] <;> ring
  · simp only [H, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      classPairing_rayDivisorClass_self, hirzebruch_wallCoeff]
    have h01 : (hirzebruch 0).classPairing hN
        ((hirzebruch 0).rayDivisorClass 0) ((hirzebruch 0).rayDivisorClass 1) = 1 :=
      (hirzebruch 0).classPairing_rayDivisorClass_succ hN 0
    have h10 : (hirzebruch 0).classPairing hN
        ((hirzebruch 0).rayDivisorClass 1) ((hirzebruch 0).rayDivisorClass 0) = 1 := by
      rw [((hirzebruch 0).isSymm_classPairing hN).eq]; exact h01
    simp only [h01, h10, ↓reduceIte, zmod4_vals, neg_zero, mul_zero, add_zero]
    ring

end Examples

end RayCycle

end TauCeti.Toric
