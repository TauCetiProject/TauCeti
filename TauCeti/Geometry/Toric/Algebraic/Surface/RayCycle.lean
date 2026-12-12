/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.ClassGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.Alternating.FinTwo
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Ray cycles and divisor intersection theory on smooth complete toric surfaces

A smooth complete split toric surface `Y` has a fan whose primitive ray generators `u_j` in a
rank-two lattice `N` are arranged cyclically in counterclockwise order for a chosen orientation
`ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ`, so that `ω(u_j, u_{j+1}) = 1` for consecutive rays. The rays carry no
distinguished first element, so a *ray cycle* is indexed by a torsor `ι` under `ZMod n`: the
successor of `j : ι` is `(1 : ZMod n) +ᵥ j` and its predecessor is `(-1 : ZMod n) +ᵥ j`. The
index set may be `ZMod n` itself (`addGroupIsAddTorsor`), or the set of rays of a fan, so that
divisors are functions on the boundary components themselves. This file develops the
intersection theory of a ray cycle:

* the wall relations `u_{j-1} + u_{j+1} = c_j u_j` with `c_j = ω(u_{j-1}, u_{j+1})`;
* the fan class group `ClassGroup`, the intersection-degree map `classDegree`, the symmetric
  intersection pairing `classPairing`, the anticanonical class, and the integral lattice
  `classGroupLattice`;
* the exact degree sequence `0 → ClassGroup → ℤ^ι → N → 0` and, for a ray cycle indexed by the
  rays of a fan, the identification with `TauCeti.Toric.Fan.ClassGroup`;
* the area identity: cutting the cycle at any `i₀ : ι` gives the linear order
  `p ↦ p +ᵥ i₀` (`p : Fin n`), and `∑_{p < q} s_p s_q ω(u_p, u_q) = H · H` along it for
  `s = (H · D_j)_j`; the sum does not depend on the cut when `∑ s_j u_j = 0`, and it becomes
  `-H · H` in clockwise order;
* concrete values for `ℙ²` and Hirzebruch surfaces `F_k`.

## Main declarations

* `TauCeti.Toric.RayCycle`: a ray cycle indexed by a `ZMod n`-torsor.
* `TauCeti.Toric.RayCycle.add_ray_eq_wallCoeff_smul`: the wall relation.
* `TauCeti.Toric.RayCycle.ClassGroup`, `TauCeti.Toric.RayCycle.classDegree`,
  `TauCeti.Toric.RayCycle.classPairing`, `TauCeti.Toric.RayCycle.anticanonicalClass`.
* `TauCeti.Toric.RayCycle.exact_classDegree_raySum`, `TauCeti.Toric.RayCycle.raySum_surjective`
  and `TauCeti.Toric.RayCycle.classDegree_injective`: the exact degree sequence.
* `TauCeti.Toric.RayCycle.finrank_classGroup`: the class group has rank `n - 2`.
* `TauCeti.Toric.RayCycle.classGroupEquivFanClassGroup`: the identification with the class group
  of the fan, the identity on divisors.
* `TauCeti.Toric.RayCycle.cutAreaSum_shift`,
  `TauCeti.Toric.RayCycle.cutAreaSum_eq_of_raySum_eq_zero`,
  `TauCeti.Toric.RayCycle.cutAreaSum_classDegree` and
  `TauCeti.Toric.RayCycle.clockwiseAreaSum_classDegree`: the area identity.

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

/-- A cyclic sequence of vectors `u_j` in a lattice `N`, indexed by a torsor `ι` under `ZMod n`,
for an alternating integer 2-form `ω`, such that `ω(u_j, u_{j+1}) = 1` for every `j`, where
`j + 1` is `(1 : ZMod n) +ᵥ j`. -/
@[ext]
structure RayCycle {N : Type*} [AddCommGroup N] (ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ) (n : ℕ) [NeZero n]
    (ι : Type*) [AddTorsor (ZMod n) ι] where
  /-- The primitive ray generators in counterclockwise cyclic order. -/
  ray : ι → N
  /-- Consecutive rays have unit determinant `ω(u_j, u_{j+1}) = 1`. -/
  det_succ : ∀ j : ι, ω ![ray j, ray ((1 : ZMod n) +ᵥ j)] = 1

namespace RayCycle

section Basic

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

instance : CoeFun (RayCycle ω n ι) (fun _ ↦ ι → N) := ⟨RayCycle.ray⟩

/-- Every ray cycle has at least three rays. -/
theorem three_le (u : RayCycle ω n ι) : 3 ≤ n := by
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  have h0 : n ≠ 0 := NeZero.ne n
  have h1 : n ≠ 1 := by
    rintro rfl
    have h := u.det_succ j
    rw [Subsingleton.elim (1 : ZMod 1) 0, zero_vadd, ω.map_vecCons_self] at h
    norm_num at h
  have h2 : n ≠ 2 := by
    rintro rfl
    have h10 := u.det_succ ((1 : ZMod 2) +ᵥ j)
    rw [vadd_vadd, (by decide : (1 + 1 : ZMod 2) = 0), zero_vadd, ω.map_vecCons_swap,
      u.det_succ j] at h10
    norm_num at h10
  omega

/-- Consecutive rays with predecessor index satisfy `ω(u_{j-1}, u_j) = 1`. -/
theorem det_pred (u : RayCycle ω n ι) (j : ι) : ω ![u ((-1 : ZMod n) +ᵥ j), u j] = 1 := by
  simpa only [vadd_neg_vadd] using u.det_succ ((-1 : ZMod n) +ᵥ j)

/-- Every ray generator in a ray cycle is nonzero. -/
theorem ray_ne_zero (u : RayCycle ω n ι) (j : ι) : u j ≠ 0 := by
  intro hj
  have h := u.det_succ j
  rw [hj, ω.map_coord_zero (0 : Fin 2) rfl] at h
  norm_num at h

/-- The successor `j + 1` of an index is distinct from `j`. -/
theorem succ_ne_self (u : RayCycle ω n ι) (j : ι) : (1 : ZMod n) +ᵥ j ≠ j := by
  have : Fact (1 < n) := ⟨by have := u.three_le; omega⟩
  intro h
  exact one_ne_zero ((vadd_right_cancel_iff j).1 (h.trans (zero_vadd (ZMod n) j).symm))

/-- The predecessor `j - 1` of an index is distinct from `j`. -/
theorem pred_ne_self (u : RayCycle ω n ι) (j : ι) : (-1 : ZMod n) +ᵥ j ≠ j := fun h ↦
  u.succ_ne_self ((-1 : ZMod n) +ᵥ j) (by rw [vadd_neg_vadd, h])

/-- The two neighbours `j + 1` and `j - 1` of an index are distinct. -/
theorem succ_ne_pred (u : RayCycle ω n ι) (j : ι) :
    (1 : ZMod n) +ᵥ j ≠ (-1 : ZMod n) +ᵥ j := by
  rw [Ne, vadd_right_cancel_iff]
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).1 h2)
  have := u.three_le
  omega

/-- The wall coefficient `c_j = ω(u_{j-1}, u_{j+1})`, matching `-D_j²` on the toric surface. -/
def wallCoeff (u : RayCycle ω n ι) (j : ι) : ℤ :=
  ω ![u ((-1 : ZMod n) +ᵥ j), u ((1 : ZMod n) +ᵥ j)]

/-- Unfolding rule for `wallCoeff`. -/
theorem wallCoeff_def (u : RayCycle ω n ι) (j : ι) :
    u.wallCoeff j = ω ![u ((-1 : ZMod n) +ᵥ j), u ((1 : ZMod n) +ᵥ j)] := (rfl)

/-- A coefficient `c` with `u_{j-1} + u_{j+1} = c u_j` is the wall coefficient `c_j`. -/
theorem wallCoeff_unique (u : RayCycle ω n ι) (j : ι) {c : ℤ}
    (hc : u ((-1 : ZMod n) +ᵥ j) + u ((1 : ZMod n) +ᵥ j) = c • u j) : c = u.wallCoeff j := by
  have h := congrArg (fun x ↦ ω ![u ((-1 : ZMod n) +ᵥ j), x]) hc
  simp only [ω.map_vecCons_add_right, ω.map_vecCons_smul_right, ω.map_vecCons_self, zero_add,
    u.det_pred j, smul_eq_mul, mul_one] at h
  rw [wallCoeff_def, h]

end Basic

section RankTwo

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι] [Module.Free ℤ N]

/-- In a rank-two lattice, every vector expands in the basis `(u_j, u_{j+1})` with coefficients
`ω(z, u_{j+1})` and `ω(u_j, z)`. -/
theorem eq_det_smul_add_det_smul (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2)
    (j : ι) (z : N) :
    z = ω ![z, u ((1 : ZMod n) +ᵥ j)] • u j + ω ![u j, z] • u ((1 : ZMod n) +ᵥ j) :=
  (ω.map_vecCons_smul_add_map_vecCons_smul_of_finrank_eq_two hN (u.det_succ j) z).symm

/-- In a rank-two lattice, a vector `z` with `ω(z, w) = 0` for every `w` is zero. -/
theorem eq_zero_of_forall_det_eq_zero (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2)
    {z : N} (hz : ∀ w, ω ![z, w] = 0) : z = 0 := by
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  rw [u.eq_det_smul_add_det_smul hN j z, hz, ω.map_vecCons_swap, hz, neg_zero, zero_smul,
    zero_smul, add_zero]

/-- The wall relation `u_{j-1} + u_{j+1} = c_j u_j` between consecutive ray generators. -/
theorem add_ray_eq_wallCoeff_smul (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) (j : ι) :
    u ((-1 : ZMod n) +ᵥ j) + u ((1 : ZMod n) +ᵥ j) = u.wallCoeff j • u j := by
  have h := u.eq_det_smul_add_det_smul hN ((-1 : ZMod n) +ᵥ j) (u ((1 : ZMod n) +ᵥ j))
  rw [vadd_neg_vadd, ω.map_vecCons_swap (u ((1 : ZMod n) +ᵥ j)) (u j), u.det_succ j,
    ← wallCoeff_def] at h
  rw [h]
  module

end RankTwo

section Divisors

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- The divisor of a character `ℓ : N →ₗ[ℤ] ℤ` along the rays of `u`. -/
def characterDivisor (u : RayCycle ω n ι) : (N →ₗ[ℤ] ℤ) →ₗ[ℤ] (ι → ℤ) where
  toFun ℓ j := ℓ (u j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient of the divisor of a character `ℓ` along the ray `u_j` is `ℓ(u_j)`. -/
@[simp]
theorem characterDivisor_apply (u : RayCycle ω n ι) (ℓ : N →ₗ[ℤ] ℤ) (j : ι) :
    u.characterDivisor ℓ j = ℓ (u j) := (rfl)

/-- The divisor class group of a ray cycle: integer ray coefficients modulo character divisors. -/
abbrev ClassGroup (u : RayCycle ω n ι) : Type _ :=
  (ι → ℤ) ⧸ LinearMap.range u.characterDivisor

/-- The quotient map sending an invariant divisor `∑ a_j D_j` to its class in `u.ClassGroup`. -/
def divisorClass (u : RayCycle ω n ι) : (ι → ℤ) →ₗ[ℤ] u.ClassGroup := Submodule.mkQ _

/-- The class of an invariant divisor is its image in the quotient by the character divisors. -/
theorem divisorClass_apply (u : RayCycle ω n ι) (a : ι → ℤ) :
    u.divisorClass a = Submodule.Quotient.mk a := (rfl)

/-- Every element of the class group is the class of an invariant divisor. -/
theorem divisorClass_surjective (u : RayCycle ω n ι) : Function.Surjective u.divisorClass :=
  Submodule.mkQ_surjective _

/-- An invariant divisor has zero class exactly when it is the divisor of a character. -/
theorem divisorClass_eq_zero_iff (u : RayCycle ω n ι) {a : ι → ℤ} :
    u.divisorClass a = 0 ↔ ∃ ℓ : N →ₗ[ℤ] ℤ, u.characterDivisor ℓ = a := by
  rw [divisorClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

/-- The divisor of a character has zero class. -/
@[simp]
theorem divisorClass_characterDivisor (u : RayCycle ω n ι) (ℓ : N →ₗ[ℤ] ℤ) :
    u.divisorClass (u.characterDivisor ℓ) = 0 :=
  u.divisorClass_eq_zero_iff.2 ⟨ℓ, rfl⟩

/-- Two invariant divisors have the same class exactly when they differ by the divisor of a
character. -/
theorem divisorClass_eq_divisorClass_iff (u : RayCycle ω n ι) {a b : ι → ℤ} :
    u.divisorClass a = u.divisorClass b ↔ ∃ ℓ : N →ₗ[ℤ] ℤ, a = b + u.characterDivisor ℓ := by
  rw [← sub_eq_zero, ← map_sub, divisorClass_eq_zero_iff]
  exact exists_congr fun ℓ ↦ by rw [eq_comm, sub_eq_iff_eq_add']

/-- The presentation `N^* → ℤ^ι → ClassGroup → 0` is exact at `ℤ^ι`. -/
theorem exact_characterDivisor_divisorClass (u : RayCycle ω n ι) :
    Function.Exact u.characterDivisor u.divisorClass := fun _ ↦
  u.divisorClass_eq_zero_iff

/-- A linear map on divisors that vanishes on the character divisors descends to the class
group. -/
def ClassGroup.lift {u : RayCycle ω n ι} {A : Type*} [AddCommGroup A]
    (f : (ι → ℤ) →ₗ[ℤ] A) (hf : ∀ ℓ, f (u.characterDivisor ℓ) = 0) : u.ClassGroup →ₗ[ℤ] A :=
  Submodule.liftQ _ f <| by
    rintro _ ⟨ℓ, rfl⟩
    exact hf ℓ

/-- The map induced on the class group sends the class of a divisor to the value on the
divisor. -/
@[simp]
theorem ClassGroup.lift_divisorClass {u : RayCycle ω n ι} {A : Type*} [AddCommGroup A]
    (f : (ι → ℤ) →ₗ[ℤ] A) (hf : ∀ ℓ, f (u.characterDivisor ℓ) = 0) (a : ι → ℤ) :
    ClassGroup.lift f hf (u.divisorClass a) = f a := (rfl)

/-- Two linear maps out of the class group agree when they agree on the class of every invariant
divisor. -/
@[ext]
theorem ClassGroup.hom_ext {u : RayCycle ω n ι} {A : Type*} [AddCommGroup A]
    {f g : u.ClassGroup →ₗ[ℤ] A} (h : f ∘ₗ u.divisorClass = g ∘ₗ u.divisorClass) : f = g :=
  Submodule.linearMap_qext _ h

/-- The class `[D_j]` of the `j`-th boundary component. -/
def rayDivisorClass (u : RayCycle ω n ι) [DecidableEq ι] (j : ι) : u.ClassGroup :=
  u.divisorClass (Pi.single j 1)

/-- The anticanonical class `-K = ∑_j [D_j]`. -/
def anticanonicalClass (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι] : u.ClassGroup :=
  ∑ j : ι, u.rayDivisorClass j

/-- The anticanonical class is the class of the divisor with every coefficient `1`. -/
theorem anticanonicalClass_eq_divisorClass_one (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] : u.anticanonicalClass = u.divisorClass 1 := by
  rw [anticanonicalClass, ← Finset.univ_sum_single (1 : ι → ℤ), map_sum]
  simp only [rayDivisorClass, Pi.one_apply]

/-- The intersection-degree vector `(H · D_j)_j` of an invariant divisor `a : ι → ℤ`, given at
`j` by `a_{j-1} + a_{j+1} - c_j a_j`. -/
def divisorDegree (u : RayCycle ω n ι) : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) where
  toFun a j := a ((-1 : ZMod n) +ᵥ j) + a ((1 : ZMod n) +ᵥ j) - u.wallCoeff j * a j
  map_add' _ _ := by ext j; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Evaluation rule for `divisorDegree`. -/
@[simp]
theorem divisorDegree_apply (u : RayCycle ω n ι) (a : ι → ℤ) (j : ι) :
    u.divisorDegree a j =
      a ((-1 : ZMod n) +ᵥ j) + a ((1 : ZMod n) +ᵥ j) - u.wallCoeff j * a j := (rfl)

/-- The intersection pairing on invariant divisors `a, b : ι → ℤ`. -/
def divisorPairing (u : RayCycle ω n ι) [Fintype ι] : LinearMap.BilinForm ℤ (ι → ℤ) :=
  LinearMap.mk₂ ℤ (fun a b ↦ ∑ j : ι, a j * u.divisorDegree b j)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      ← Finset.mul_sum])

/-- Evaluation rule for `divisorPairing`. -/
theorem divisorPairing_apply (u : RayCycle ω n ι) [Fintype ι] (a b : ι → ℤ) :
    u.divisorPairing a b = ∑ j : ι, a j * u.divisorDegree b j := (rfl)

/-- The divisor intersection pairing is symmetric. -/
theorem isSymm_divisorPairing (u : RayCycle ω n ι) [Fintype ι] : u.divisorPairing.IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun a b ↦ ?_
  simp only [divisorPairing_apply, divisorDegree_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have h1 : ∑ j : ι, a j * b ((-1 : ZMod n) +ᵥ j) = ∑ j : ι, b j * a ((1 : ZMod n) +ᵥ j) :=
    Fintype.sum_equiv (Equiv.constVAdd ι (-1 : ZMod n)) _ _ fun j ↦ by
      simp [Equiv.coe_constVAdd, mul_comm]
  have h2 : ∑ j : ι, a j * b ((1 : ZMod n) +ᵥ j) = ∑ j : ι, b j * a ((-1 : ZMod n) +ᵥ j) :=
    Fintype.sum_equiv (Equiv.constVAdd ι (1 : ZMod n)) _ _ fun j ↦ by
      simp [Equiv.coe_constVAdd, mul_comm]
  have h3 : ∑ j : ι, a j * (u.wallCoeff j * b j) = ∑ j : ι, b j * (u.wallCoeff j * a j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Pairing with the boundary component `D_j` reads off the `j`-th intersection degree. -/
theorem divisorPairing_single_right (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (j : ι) : u.divisorPairing a (Pi.single j 1) = u.divisorDegree a j := by
  rw [u.isSymm_divisorPairing.eq, divisorPairing_apply]
  simp [Pi.single_apply]

/-- The self-intersection of a boundary component is `D_j² = -c_j`. -/
@[simp]
theorem divisorPairing_single_self (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι] (j : ι) :
    u.divisorPairing (Pi.single j 1) (Pi.single j 1) = -u.wallCoeff j := by
  rw [divisorPairing_single_right, divisorDegree_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (u.pred_ne_self j), Pi.single_eq_of_ne (u.succ_ne_self j)]
  ring

/-- Adjacent boundary components meet once: `D_j · D_{j+1} = 1`. -/
@[simp]
theorem divisorPairing_single_succ (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι] (j : ι) :
    u.divisorPairing (Pi.single j 1) (Pi.single ((1 : ZMod n) +ᵥ j) 1) = 1 := by
  have hne : (1 : ZMod n) +ᵥ ((1 : ZMod n) +ᵥ j) ≠ j := by
    simpa only [neg_vadd_vadd] using u.succ_ne_pred ((1 : ZMod n) +ᵥ j)
  rw [divisorPairing_single_right, divisorDegree_apply, neg_vadd_vadd, Pi.single_eq_same,
    Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (u.succ_ne_self j)]
  ring

/-- Adjacent boundary components meet once: `D_j · D_{j-1} = 1`. -/
@[simp]
theorem divisorPairing_single_pred (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι] (j : ι) :
    u.divisorPairing (Pi.single j 1) (Pi.single ((-1 : ZMod n) +ᵥ j) 1) = 1 := by
  rw [u.isSymm_divisorPairing.eq]
  simpa only [vadd_neg_vadd] using u.divisorPairing_single_succ ((-1 : ZMod n) +ᵥ j)

/-- Boundary components that are neither equal nor adjacent do not meet. -/
theorem divisorPairing_single_of_ne (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι] {i j : ι}
    (h0 : j ≠ i) (h1 : j ≠ (1 : ZMod n) +ᵥ i) (h2 : j ≠ (-1 : ZMod n) +ᵥ i) :
    u.divisorPairing (Pi.single i 1) (Pi.single j 1) = 0 := by
  rw [divisorPairing_single_right, divisorDegree_apply,
    Pi.single_eq_of_ne (fun h ↦ h1 (by rw [← h, vadd_neg_vadd])),
    Pi.single_eq_of_ne (fun h ↦ h2 (by rw [← h, neg_vadd_vadd])), Pi.single_eq_of_ne h0]
  simp

/-- Character divisors have zero degree on every boundary component. -/
theorem divisorDegree_characterDivisor (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (ℓ : N →ₗ[ℤ] ℤ) :
    u.divisorDegree (u.characterDivisor ℓ) = 0 := by
  ext j
  simp only [divisorDegree_apply, characterDivisor_apply, Pi.zero_apply]
  have h := congrArg ℓ (u.add_ray_eq_wallCoeff_smul hN j)
  rw [map_add, map_smul, smul_eq_mul] at h
  linarith

/-- The intersection-degree map `H ↦ (H · D_j)_j` on `u.ClassGroup`. -/
def classDegree (u : RayCycle ω n ι) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    u.ClassGroup →ₗ[ℤ] (ι → ℤ) :=
  ClassGroup.lift u.divisorDegree (u.divisorDegree_characterDivisor hN)

/-- The intersection degrees of the class of a divisor are those of the divisor. -/
@[simp]
theorem classDegree_divisorClass (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) :
    u.classDegree hN (u.divisorClass a) = u.divisorDegree a :=
  ClassGroup.lift_divisorClass _ _ a

/-- The intersection degrees of the boundary class `[D_j]`. -/
theorem classDegree_rayDivisorClass (u : RayCycle ω n ι) [DecidableEq ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classDegree hN (u.rayDivisorClass j) = u.divisorDegree (Pi.single j 1) :=
  u.classDegree_divisorClass hN _

/-- The intersection degrees of the anticanonical class are `-K · D_j = 2 - c_j`. -/
@[simp]
theorem classDegree_anticanonicalClass (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classDegree hN u.anticanonicalClass j = 2 - u.wallCoeff j := by
  rw [anticanonicalClass_eq_divisorClass_one, classDegree_divisorClass, divisorDegree_apply]
  simp only [Pi.one_apply, mul_one]
  ring

/-- The intersection pairing on `u.ClassGroup`. -/
def classPairing (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : LinearMap.BilinForm ℤ u.ClassGroup :=
  ClassGroup.lift
    (LinearMap.flip <| ClassGroup.lift (LinearMap.flip u.divisorPairing) fun ℓ ↦
      LinearMap.ext fun a ↦ by
        rw [LinearMap.flip_apply, LinearMap.zero_apply, divisorPairing_apply,
          u.divisorDegree_characterDivisor hN ℓ]
        simp)
    fun ℓ ↦ ClassGroup.hom_ext <| LinearMap.ext fun b ↦ by
      rw [LinearMap.comp_apply, LinearMap.flip_apply, ClassGroup.lift_divisorClass,
        LinearMap.flip_apply, u.isSymm_divisorPairing.eq, divisorPairing_apply,
        u.divisorDegree_characterDivisor hN ℓ, LinearMap.zero_comp, LinearMap.zero_apply]
      simp

/-- The intersection pairing of the classes of two divisors is their divisor pairing. -/
@[simp]
theorem classPairing_divisorClass (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a b : ι → ℤ) :
    u.classPairing hN (u.divisorClass a) (u.divisorClass b) = u.divisorPairing a b := by
  rw [classPairing, ClassGroup.lift_divisorClass, LinearMap.flip_apply,
    ClassGroup.lift_divisorClass, LinearMap.flip_apply]

/-- The intersection pairing on the class group is symmetric. -/
theorem isSymm_classPairing (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : (u.classPairing hN).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun H₁ H₂ ↦ ?_
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H₁
  obtain ⟨b, rfl⟩ := u.divisorClass_surjective H₂
  simpa only [classPairing_divisorClass] using u.isSymm_divisorPairing.eq a b

/-- Pairing a class with the boundary class `[D_j]` reads off its `j`-th intersection degree. -/
theorem classPairing_rayDivisorClass_right (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (H : u.ClassGroup) (j : ι) :
    u.classPairing hN H (u.rayDivisorClass j) = u.classDegree hN H j := by
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H
  rw [rayDivisorClass, classPairing_divisorClass, divisorPairing_single_right,
    classDegree_divisorClass]

/-- The self-intersection of a boundary class is `[D_j]² = -c_j`. -/
@[simp]
theorem classPairing_rayDivisorClass_self (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classPairing hN (u.rayDivisorClass j) (u.rayDivisorClass j) = -u.wallCoeff j := by
  rw [rayDivisorClass, classPairing_divisorClass, divisorPairing_single_self]

/-- Adjacent boundary classes meet once: `[D_j] · [D_{j+1}] = 1`. -/
@[simp]
theorem classPairing_rayDivisorClass_succ (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classPairing hN (u.rayDivisorClass j) (u.rayDivisorClass ((1 : ZMod n) +ᵥ j)) = 1 := by
  rw [rayDivisorClass, rayDivisorClass, classPairing_divisorClass, divisorPairing_single_succ]

/-- Adjacent boundary classes meet once: `[D_j] · [D_{j-1}] = 1`. -/
@[simp]
theorem classPairing_rayDivisorClass_pred (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classPairing hN (u.rayDivisorClass j) (u.rayDivisorClass ((-1 : ZMod n) +ᵥ j)) = 1 := by
  rw [rayDivisorClass, rayDivisorClass, classPairing_divisorClass, divisorPairing_single_pred]

/-- Boundary classes that are neither equal nor adjacent have intersection number zero. -/
theorem classPairing_rayDivisorClass_of_ne (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {i j : ι} (h0 : j ≠ i)
    (h1 : j ≠ (1 : ZMod n) +ᵥ i) (h2 : j ≠ (-1 : ZMod n) +ᵥ i) :
    u.classPairing hN (u.rayDivisorClass i) (u.rayDivisorClass j) = 0 := by
  rw [rayDivisorClass, rayDivisorClass, classPairing_divisorClass,
    u.divisorPairing_single_of_ne h0 h1 h2]

/-- The self-intersection of the anticanonical class is `K² = ∑_j (2 - c_j)`. -/
theorem classPairing_anticanonicalClass_self (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    u.classPairing hN u.anticanonicalClass u.anticanonicalClass = ∑ j : ι, (2 - u.wallCoeff j) := by
  nth_rewrite 2 [anticanonicalClass]
  simp only [map_sum, classPairing_rayDivisorClass_right, classDegree_anticanonicalClass]

end Divisors

section ExactSequence

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- The degree-sequence map `s ↦ ∑_j s_j u_j` from `ι → ℤ` to `N`. -/
def raySum (u : RayCycle ω n ι) [Fintype ι] : (ι → ℤ) →ₗ[ℤ] N where
  toFun s := ∑ j : ι, s j • u j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Evaluation rule for `raySum`. -/
theorem raySum_apply (u : RayCycle ω n ι) [Fintype ι] (s : ι → ℤ) :
    u.raySum s = ∑ j : ι, s j • u j := (rfl)

/-- The sum `∑_j s_j u_j` computed along the linear order `p ↦ p +ᵥ i₀` obtained by cutting the
cycle at `i₀`. -/
theorem raySum_eq_sum_fin (u : RayCycle ω n ι) [Fintype ι] (i₀ : ι) (s : ι → ℤ) :
    u.raySum s = ∑ p : Fin n,
      s (((p : ℕ) : ZMod n) +ᵥ i₀) • u (((p : ℕ) : ZMod n) +ᵥ i₀) := by
  rw [raySum_apply, ← ((ZMod.finEquiv n).toEquiv.trans (Equiv.vaddConst i₀)).sum_comp]
  simp only [Equiv.trans_apply, Equiv.coe_vaddConst, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    ZMod.finEquiv_apply]

/-- The divisor `s` concentrated on one ray `u_j` with coefficient `c` has `raySum` equal to
`c u_j`. -/
@[simp]
theorem raySum_single (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι] (j : ι) (c : ℤ) :
    u.raySum (Pi.single j c) = c • u j := by
  simp [raySum_apply, Pi.single_apply, ite_smul]

/-- The vector `z_j = a_{j+1} u_j - a_j u_{j+1}` used to invert `divisorDegree` on `ker raySum`
and to prove the area identity. -/
private def cyclePotential (u : RayCycle ω n ι) (a : ι → ℤ) (j : ι) : N :=
  a ((1 : ZMod n) +ᵥ j) • u j - a j • u ((1 : ZMod n) +ᵥ j)

private theorem cyclePotential_sub_pred (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) (j : ι) :
    cyclePotential u a j - cyclePotential u a ((-1 : ZMod n) +ᵥ j) =
      u.divisorDegree a j • u j := by
  simp only [cyclePotential, vadd_neg_vadd, divisorDegree_apply]
  have h1 : a j • u ((-1 : ZMod n) +ᵥ j) + a j • u ((1 : ZMod n) +ᵥ j) =
      (u.wallCoeff j * a j) • u j := by
    rw [← smul_add, u.add_ray_eq_wallCoeff_smul hN j, smul_smul, mul_comm]
  calc
    a ((1 : ZMod n) +ᵥ j) • u j - a j • u ((1 : ZMod n) +ᵥ j) -
        (a j • u ((-1 : ZMod n) +ᵥ j) - a ((-1 : ZMod n) +ᵥ j) • u j)
        = (a ((-1 : ZMod n) +ᵥ j) + a ((1 : ZMod n) +ᵥ j)) • u j -
          (a j • u ((-1 : ZMod n) +ᵥ j) + a j • u ((1 : ZMod n) +ᵥ j)) := by module
    _ = (a ((-1 : ZMod n) +ᵥ j) + a ((1 : ZMod n) +ᵥ j) - u.wallCoeff j * a j) • u j := by
      rw [h1, sub_smul]

private theorem det_cyclePotential_pred (u : RayCycle ω n ι) (a : ι → ℤ) (j : ι) :
    ω ![cyclePotential u a ((-1 : ZMod n) +ᵥ j), u j] = a j := by
  rw [cyclePotential, vadd_neg_vadd, ω.map_vecCons_sub_left, ω.map_vecCons_smul,
    ω.map_vecCons_smul, smul_eq_mul, smul_eq_mul, ω.map_vecCons_self, u.det_pred j]
  ring

/-- Partial sums of `(u.divisorDegree a)_j u_j` along the cut at `i₀` telescope to
`cyclePotential`. -/
private theorem sum_range_divisorDegree_smul (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) (i₀ : ι) :
    ∀ m : ℕ, (∑ p ∈ Finset.range m,
        u.divisorDegree a ((p : ZMod n) +ᵥ i₀) • u ((p : ZMod n) +ᵥ i₀)) =
      cyclePotential u a ((-1 : ZMod n) +ᵥ ((m : ZMod n) +ᵥ i₀)) -
        cyclePotential u a ((-1 : ZMod n) +ᵥ i₀)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_divisorDegree_smul u hN a i₀ m,
      ← cyclePotential_sub_pred u hN a ((m : ZMod n) +ᵥ i₀)]
    have hidx : (-1 : ZMod n) +ᵥ (((m + 1 : ℕ) : ZMod n) +ᵥ i₀) = (m : ZMod n) +ᵥ i₀ := by
      rw [vadd_vadd, Nat.cast_succ, show (-1 : ZMod n) + (m + 1) = m by ring]
    rw [hidx]
    abel

/-- On a rank-two lattice, the map `s ↦ ∑_j s_j u_j` is surjective. -/
theorem raySum_surjective (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Function.Surjective u.raySum := by
  classical
  intro y
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨Pi.single i₀ (ω ![y, u ((1 : ZMod n) +ᵥ i₀)]) +
    Pi.single ((1 : ZMod n) +ᵥ i₀) (ω ![u i₀, y]), ?_⟩
  rw [map_add, raySum_single, raySum_single]
  exact (u.eq_det_smul_add_det_smul hN i₀ y).symm

/-- Every divisor class satisfies `∑_j (H · D_j) u_j = 0`. -/
@[simp]
theorem raySum_classDegree (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (H : u.ClassGroup) :
    u.raySum (u.classDegree hN H) = 0 := by
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  rw [classDegree_divisorClass, u.raySum_eq_sum_fin i₀,
    Fin.sum_univ_eq_sum_range (fun p : ℕ ↦
      u.divisorDegree a ((p : ZMod n) +ᵥ i₀) • u ((p : ZMod n) +ᵥ i₀)),
    sum_range_divisorDegree_smul u hN a i₀ n, ZMod.natCast_self, zero_vadd, sub_self]

/-- The composite `ClassGroup → ℤ^ι → N` of the degree sequence is zero. -/
theorem raySum_comp_classDegree (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : u.raySum.comp (u.classDegree hN) = 0 :=
  LinearMap.ext fun H ↦ u.raySum_classDegree hN H

/-- A divisor class is uniquely determined by its intersection degrees with the boundary rays. -/
theorem classDegree_injective (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Function.Injective (u.classDegree hN) := by
  rw [injective_iff_map_eq_zero]
  intro H hH
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  rw [classDegree_divisorClass] at hH
  have hconst (m : ℕ) : cyclePotential u a ((m : ZMod n) +ᵥ i₀) = cyclePotential u a i₀ := by
    induction m with
    | zero => rw [Nat.cast_zero, zero_vadd]
    | succ m ih =>
      have hs := u.cyclePotential_sub_pred hN a (((m + 1 : ℕ) : ZMod n) +ᵥ i₀)
      rw [vadd_vadd, Nat.cast_succ, show (-1 : ZMod n) + (m + 1) = m by ring, congrFun hH,
        Pi.zero_apply, zero_smul, sub_eq_zero] at hs
      rw [Nat.cast_succ]
      exact hs.trans ih
  refine u.divisorClass_eq_zero_iff.2
    ⟨ω.toMultilinearMap.toBilinMap (cyclePotential u a i₀), funext fun j ↦ ?_⟩
  have hj : cyclePotential u a ((-1 : ZMod n) +ᵥ j) = cyclePotential u a i₀ := by
    rw [← vsub_vadd ((-1 : ZMod n) +ᵥ j) i₀,
      ← ZMod.natCast_zmod_val (((-1 : ZMod n) +ᵥ j) -ᵥ i₀)]
    exact hconst _
  rw [characterDivisor_apply, MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap,
    ← hj, det_cyclePotential_pred]

/-- Partial sums of `s_j u_j` when `∑ s_j u_j = 0`, as a function on the cycle. -/
private theorem exists_cycleStep_of_raySum_eq_zero (u : RayCycle ω n ι) [Fintype ι]
    {s : ι → ℤ} (hs : u.raySum s = 0) :
    ∃ z' : ι → N, ∀ j : ι, z' ((1 : ZMod n) +ᵥ j) = z' j + s j • u j := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  let z : ℕ → N := Nat.rec 0 fun k acc ↦ acc + s ((k : ZMod n) +ᵥ i₀) • u ((k : ZMod n) +ᵥ i₀)
  have hzn : z n = 0 := by
    have hzsum (m : ℕ) :
        z m = ∑ k ∈ Finset.range m, s ((k : ZMod n) +ᵥ i₀) • u ((k : ZMod n) +ᵥ i₀) := by
      induction m with | zero => rfl | succ m ih => rw [Finset.sum_range_succ, ← ih]
    rw [hzsum n, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ s ((k : ZMod n) +ᵥ i₀) •
      u ((k : ZMod n) +ᵥ i₀)), ← u.raySum_eq_sum_fin i₀, hs]
  refine ⟨fun j ↦ z (j -ᵥ i₀).val, fun j ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : ZMod n, x +ᵥ i₀ = j := ⟨j -ᵥ i₀, vsub_vadd j i₀⟩
  have : Fact (1 < n) := ⟨by have := u.three_le; omega⟩
  have hstep : z (x.val + 1) = z x.val + s (x +ᵥ i₀) • u (x +ᵥ i₀) := by
    simp only [z, ZMod.natCast_zmod_val]
  simp only [vadd_vadd, vadd_vsub]
  by_cases hlt : x.val + 1 < n
  · rw [add_comm, ZMod.val_add, ZMod.val_one n, Nat.mod_eq_of_lt hlt, hstep]
  · have heq : x.val + 1 = n := by have := x.val_lt; omega
    have hz0 : z 0 = 0 := rfl
    rw [add_comm, ZMod.val_add, ZMod.val_one n, heq, Nat.mod_self, hz0, ← hzn, ← hstep, heq]

/-- The image of `classDegree` is the kernel of `raySum`. -/
theorem range_classDegree_eq_ker_raySum (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    LinearMap.range (u.classDegree hN) = LinearMap.ker u.raySum := by
  refine le_antisymm (LinearMap.range_le_ker_iff.2 (u.raySum_comp_classDegree hN)) ?_
  intro s hs
  rw [LinearMap.mem_ker] at hs
  obtain ⟨z', hz'_succ⟩ := u.exists_cycleStep_of_raySum_eq_zero hs
  let a : ι → ℤ := fun j ↦ ω ![z' j, u j]
  have hcp (k : ι) : cyclePotential u a k = z' ((1 : ZMod n) +ᵥ k) := by
    have hexp := u.eq_det_smul_add_det_smul hN k (z' ((1 : ZMod n) +ᵥ k))
    have hdet2 : ω ![u k, z' ((1 : ZMod n) +ᵥ k)] = -a k := by
      rw [hz'_succ k, ω.map_vecCons_add_right, ω.map_vecCons_smul_right, ω.map_vecCons_self,
        smul_zero, add_zero, ω.map_vecCons_swap]
    rw [hdet2] at hexp
    simpa [cyclePotential, a, sub_eq_add_neg, neg_smul] using hexp.symm
  refine ⟨u.divisorClass a, ?_⟩
  rw [classDegree_divisorClass]
  ext j
  have hdiff := u.cyclePotential_sub_pred hN a j
  rw [hcp j, hcp ((-1 : ZMod n) +ᵥ j), vadd_neg_vadd, hz'_succ j, add_sub_cancel_left] at hdiff
  have hsmul : (u.divisorDegree a j - s j) • u j = 0 := by rw [sub_smul, hdiff, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 hsmul).resolve_right (u.ray_ne_zero j))

/-- The degree sequence `0 → ClassGroup → ℤ^ι → N → 0` is exact at `ℤ^ι`. -/
theorem exact_classDegree_raySum (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Function.Exact (u.classDegree hN) u.raySum :=
  LinearMap.exact_iff.2 (u.range_classDegree_eq_ker_raySum hN).symm

/-- The isomorphism `ClassGroup ≃ₗ[ℤ] ker raySum` given by the intersection degrees. -/
noncomputable def classDegreeEquivKerRaySum (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : u.ClassGroup ≃ₗ[ℤ] LinearMap.ker u.raySum :=
  (LinearEquiv.ofInjective (u.classDegree hN) (u.classDegree_injective hN)).trans
    (LinearEquiv.ofEq _ _ (u.range_classDegree_eq_ker_raySum hN))

/-- The isomorphism `classDegreeEquivKerRaySum` sends a class to its intersection degrees. -/
@[simp]
theorem coe_classDegreeEquivKerRaySum_apply (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (H : u.ClassGroup) :
    (u.classDegreeEquivKerRaySum hN H : ι → ℤ) = u.classDegree hN H := (rfl)

/-- The class group of a ray cycle is torsion-free. -/
theorem isTorsionFree_classGroup (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Module.IsTorsionFree ℤ u.ClassGroup :=
  (u.classDegree_injective hN).moduleIsTorsionFree _ (map_smul _)

/-- The class group of a ray cycle is a finitely generated `ℤ`-module. -/
theorem finite_classGroup (u : RayCycle ω n ι) [Finite ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Module.Finite ℤ u.ClassGroup :=
  Module.Finite.of_injective (u.classDegree hN) (u.classDegree_injective hN)

/-- The class group of a ray cycle is a free `ℤ`-module. -/
theorem free_classGroup (u : RayCycle ω n ι) [Finite ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Module.Free ℤ u.ClassGroup :=
  have := u.isTorsionFree_classGroup hN
  have := u.finite_classGroup hN
  inferInstance

/-- The class group of a ray cycle has rank `n - 2`, stated as
`finrank ℤ u.ClassGroup + 2 = n`. -/
theorem finrank_classGroup (u : RayCycle ω n ι) [Finite ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Module.finrank ℤ u.ClassGroup + 2 = n := by
  have := Fintype.ofFinite ι
  have := Module.finite_of_finrank_eq_succ hN
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker u.raySum)
  rw [(u.raySum.quotKerEquivOfSurjective (u.raySum_surjective hN)).finrank_eq, hN,
    ← (u.classDegreeEquivKerRaySum hN).finrank_eq, Module.finrank_pi,
    ← Fintype.card_congr (Equiv.vaddConst i₀), ZMod.card] at h1
  omega

/-- The intersection lattice on `ℚ ⊗[ℤ] u.ClassGroup` induced by `u.classPairing`. -/
noncomputable def classGroupLattice (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : IntegralLattice (ℚ ⊗[ℤ] u.ClassGroup) :=
  letI := u.free_classGroup hN
  letI := u.finite_classGroup hN
  IntegralLattice.ofIntegralForm (u.classPairing hN) (u.isSymm_classPairing hN)

/-- The form of `classGroupLattice` is the rationalization of the intersection pairing. -/
@[simp]
theorem classGroupLattice_form (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    (u.classGroupLattice hN).form = (u.classPairing hN).baseChange ℚ := by
  let _ := u.free_classGroup hN
  let _ := u.finite_classGroup hN
  exact IntegralLattice.ofIntegralForm_form _ _

/-- For a ray cycle indexed by the rays of a fan `Φ`, whose rays are the primitive generators,
the character divisors are those of the fan. -/
theorem range_characterDivisor_eq_fan {V : Type*} [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} [AddTorsor (ZMod n) Φ.Ray] (u : RayCycle ω n Φ.Ray)
    (hu : ∀ ρ, u ρ = ρ.primitiveGenerator) :
    LinearMap.range u.characterDivisor = LinearMap.range Φ.characterDivisor.toIntLinearMap := by
  ext a
  simp only [LinearMap.mem_range]
  refine ⟨fun ⟨ℓ, hℓ⟩ ↦ ⟨ℓ.toAddMonoidHom, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m.toIntLinearMap, ?_⟩⟩
  · rw [← hℓ]
    ext ρ
    simp [hu, Fan.characterDivisor_apply]
  · rw [← hm]
    ext ρ
    simp [hu, Fan.characterDivisor_apply]

/-- For a ray cycle indexed by the rays of a fan `Φ`, whose rays are the primitive generators,
the class group of the ray cycle is the class group of the fan: both are `Φ.Ray → ℤ` modulo the
same character divisors. -/
noncomputable def classGroupEquivFanClassGroup {V : Type*} [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ : Fan i} [AddTorsor (ZMod n) Φ.Ray] (u : RayCycle ω n Φ.Ray)
    (hu : ∀ ρ, u ρ = ρ.primitiveGenerator) : u.ClassGroup ≃ₗ[ℤ] Φ.ClassGroup :=
  Submodule.quotEquivOfEq _ _ (u.range_characterDivisor_eq_fan hu)

/-- The identification `classGroupEquivFanClassGroup` is the identity on divisors. -/
@[simp]
theorem classGroupEquivFanClassGroup_divisorClass {V : Type*} [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ : Fan i} [AddTorsor (ZMod n) Φ.Ray] (u : RayCycle ω n Φ.Ray)
    (hu : ∀ ρ, u ρ = ρ.primitiveGenerator) (a : Φ.Ray → ℤ) :
    u.classGroupEquivFanClassGroup hu (u.divisorClass a) = Φ.divisorClass a := by
  rw [divisorClass_apply, Fan.divisorClass_apply, classGroupEquivFanClassGroup,
    Submodule.quotEquivOfEq_mk]

end ExactSequence

section AreaIdentity

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- The counterclockwise area sum `∑_{p < q} s_p s_q ω(u_p, u_q)` along the linear order
`p ↦ p +ᵥ i₀` (`p : Fin n`) obtained by cutting the cycle at `i₀`. -/
def cutAreaSum (u : RayCycle ω n ι) (i₀ : ι) (s : ι → ℤ) : ℤ :=
  ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ p < q),
    s (((p : ℕ) : ZMod n) +ᵥ i₀) * s (((q : ℕ) : ZMod n) +ᵥ i₀) *
      ω ![u (((p : ℕ) : ZMod n) +ᵥ i₀), u (((q : ℕ) : ZMod n) +ᵥ i₀)]

/-- The clockwise area sum `∑_{p < q} s_p s_q ω(u_p, u_q)` along the linear order
`p ↦ -p +ᵥ i₀` (`p : Fin n`) obtained by cutting the cycle at `i₀`. -/
def clockwiseAreaSum (u : RayCycle ω n ι) (i₀ : ι) (s : ι → ℤ) : ℤ :=
  ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ p < q),
    s (-((p : ℕ) : ZMod n) +ᵥ i₀) * s (-((q : ℕ) : ZMod n) +ᵥ i₀) *
      ω ![u (-((p : ℕ) : ZMod n) +ᵥ i₀), u (-((q : ℕ) : ZMod n) +ᵥ i₀)]

end AreaIdentity

section CutSplit

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {m : ℕ} {ι : Type*}
  [AddTorsor (ZMod (m + 1)) ι]

/-- Splitting off the last element `i₀` of the order obtained by cutting at `i₁ = i₀ + 1`. -/
private theorem cutAreaSum_split_last (u : RayCycle ω (m + 1) ι) {i₀ i₁ : ι}
    (h1 : (1 : ZMod (m + 1)) +ᵥ i₀ = i₁) (s : ι → ℤ) :
    u.cutAreaSum i₁ s =
      (∑ p : Fin m, ∑ q : Fin m, if p < q then
        s (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁) * s (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁) *
          ω ![u (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁), u (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)] else 0) +
      ∑ p : Fin m, s (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁) * s i₀ *
        ω ![u (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁), u i₀] := by
  have hlast : ((m : ℕ) : ZMod (m + 1)) +ᵥ i₁ = i₀ := by
    rw [← h1, vadd_vadd, ← Nat.cast_succ, ZMod.natCast_self, zero_vadd]
  simp only [cutAreaSum, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [not_lt_of_ge (Fin.le_last _), ↓reduceIte, Finset.sum_const_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.castSucc_lt_last, ↓reduceIte, hlast,
    Fin.castSucc_lt_castSucc_iff]

/-- Splitting off the first element `i₀` of the order obtained by cutting at `i₀`; the rest is
the order obtained by cutting at `i₁ = i₀ + 1` with its last element removed. -/
private theorem cutAreaSum_split_first (u : RayCycle ω (m + 1) ι) {i₀ i₁ : ι}
    (h1 : (1 : ZMod (m + 1)) +ᵥ i₀ = i₁) (s : ι → ℤ) :
    u.cutAreaSum i₀ s =
      (∑ q : Fin m, s i₀ * s (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁) *
        ω ![u i₀, u (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)]) +
      ∑ p : Fin m, ∑ q : Fin m, if p < q then
        s (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁) * s (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁) *
          ω ![u (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁), u (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)] else 0 := by
  have hsucc (x : Fin m) :
      ((x.succ : ℕ) : ZMod (m + 1)) +ᵥ i₀ = ((x : ℕ) : ZMod (m + 1)) +ᵥ i₁ := by
    rw [← h1, vadd_vadd, Fin.val_succ, Nat.cast_succ]
  simp only [cutAreaSum, Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun p _ ↦ ?_)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_vadd, lt_self_iff_false, ↓reduceIte,
      Fin.succ_pos, zero_add, hsucc]
  · rw [Fin.sum_univ_succ]
    simp only [not_lt_of_gt (Fin.succ_pos p), ↓reduceIte, zero_add, Fin.succ_lt_succ_iff,
      hsucc]

/-- The shift identity on `m + 1` rays, with the sum over the order obtained by cutting at
`i₀`. -/
private theorem cutAreaSum_shift_succ (u : RayCycle ω (m + 1) ι) (i₀ : ι) (s : ι → ℤ) :
    u.cutAreaSum ((1 : ZMod (m + 1)) +ᵥ i₀) s - u.cutAreaSum i₀ s =
      -2 * s i₀ * ∑ p : Fin (m + 1),
        s (((p : ℕ) : ZMod (m + 1)) +ᵥ i₀) * ω ![u i₀, u (((p : ℕ) : ZMod (m + 1)) +ᵥ i₀)] := by
  obtain ⟨i₁, h1⟩ : ∃ i₁ : ι, (1 : ZMod (m + 1)) +ᵥ i₀ = i₁ := ⟨_, rfl⟩
  have hsum : (∑ p : Fin (m + 1), s i₀ * s (((p : ℕ) : ZMod (m + 1)) +ᵥ i₀) *
        ω ![u i₀, u (((p : ℕ) : ZMod (m + 1)) +ᵥ i₀)]) =
      ∑ q : Fin m, s i₀ * s (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁) *
        ω ![u i₀, u (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)] := by
    rw [Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, zero_vadd, ω.map_vecCons_self, mul_zero,
      zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← h1, vadd_vadd, Fin.val_succ, Nat.cast_succ]
  have hneg : (∑ p : Fin m, s (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁) * s i₀ *
        ω ![u (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁), u i₀]) =
      -∑ q : Fin m, s i₀ * s (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁) *
        ω ![u i₀, u (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ω.map_vecCons_swap (u (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁)) (u i₀)]
    ring
  rw [h1, u.cutAreaSum_split_last h1 s, u.cutAreaSum_split_first h1 s, hneg, ← hsum]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

end CutSplit

section AreaIdentity

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- Moving the cut from `i₀` to `i₀ + 1` changes `cutAreaSum` by
`-2 s_{i₀} ω(u_{i₀}, ∑ s_j u_j)`. -/
theorem cutAreaSum_shift (u : RayCycle ω n ι) [Fintype ι] (i₀ : ι) (s : ι → ℤ) :
    u.cutAreaSum ((1 : ZMod n) +ᵥ i₀) s - u.cutAreaSum i₀ s =
      -2 * s i₀ * ω ![u i₀, u.raySum s] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [u.cutAreaSum_shift_succ i₀ s, u.raySum_eq_sum_fin i₀, ω.map_vecCons_sum_right]
  simp only [ω.map_vecCons_smul_right, smul_eq_mul]

/-- When `∑ s_j u_j = 0`, `cutAreaSum` does not depend on the cut. -/
theorem cutAreaSum_eq_of_raySum_eq_zero (u : RayCycle ω n ι) [Fintype ι] {s : ι → ℤ}
    (hs : u.raySum s = 0) (i₀ i₁ : ι) : u.cutAreaSum i₁ s = u.cutAreaSum i₀ s := by
  have hstep (k : ι) : u.cutAreaSum ((1 : ZMod n) +ᵥ k) s = u.cutAreaSum k s := by
    have h := u.cutAreaSum_shift k s
    rw [hs, ω.map_coord_zero (1 : Fin 2) rfl, mul_zero] at h
    linarith
  have hnat (m : ℕ) : u.cutAreaSum ((m : ZMod n) +ᵥ i₀) s = u.cutAreaSum i₀ s := by
    induction m with
    | zero => rw [Nat.cast_zero, zero_vadd]
    | succ m ih => rw [Nat.cast_succ, add_comm, ← vadd_vadd, hstep, ih]
  rw [← vsub_vadd i₁ i₀, ← ZMod.natCast_zmod_val (i₁ -ᵥ i₀), hnat]

/-- Reversing the cyclic order negates the area sum: the clockwise order from `i₀` is the
reverse of the counterclockwise order from `i₀ + 1`. -/
theorem clockwiseAreaSum_eq_neg_cutAreaSum (u : RayCycle ω n ι) (i₀ : ι) (s : ι → ℤ) :
    u.clockwiseAreaSum i₀ s = -u.cutAreaSum ((1 : ZMod n) +ᵥ i₀) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  obtain ⟨i₁, h1⟩ : ∃ i₁ : ι, (1 : ZMod (m + 1)) +ᵥ i₀ = i₁ := ⟨_, rfl⟩
  rw [h1]
  let f : ι → ι → ℤ := fun i j ↦ s i * s j * ω ![u i, u j]
  have hrev (p : Fin (m + 1)) :
      -(((Fin.rev p : Fin (m + 1)) : ℕ) : ZMod (m + 1)) +ᵥ i₀ =
        ((p : ℕ) : ZMod (m + 1)) +ᵥ i₁ := by
    have hsub : m + 1 - (p.val + 1) = m - p.val := by omega
    have hm : ((m : ℕ) : ZMod (m + 1)) + 1 = 0 := by
      rw [← Nat.cast_succ, ZMod.natCast_self]
    rw [← h1, vadd_vadd, Fin.val_rev, hsub, Nat.cast_sub (Nat.le_of_lt_succ p.isLt)]
    congr 1
    linear_combination -hm
  have hrev' (r : Fin (m + 1)) :
      (((Fin.rev r : Fin (m + 1)) : ℕ) : ZMod (m + 1)) +ᵥ i₁ = -((r : ℕ) : ZMod (m + 1)) +ᵥ i₀ := by
    rw [← hrev (Fin.rev r), Fin.rev_rev]
  calc
    u.clockwiseAreaSum i₀ s = ∑ q : Fin (m + 1), ∑ p : Fin (m + 1), if p < q then
        f (-((p : ℕ) : ZMod (m + 1)) +ᵥ i₀) (-((q : ℕ) : ZMod (m + 1)) +ᵥ i₀) else 0 := by
      simp only [clockwiseAreaSum, f, Finset.sum_filter]; exact Finset.sum_comm
    _ = ∑ q : Fin (m + 1), ∑ p : Fin (m + 1), if q < p then
        f (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁) (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁) else 0 := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun q ↦
        Fintype.sum_equiv Fin.revPerm _ _ fun p ↦ ?_
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev]; rw [hrev' p, hrev' q]
    _ = -∑ q : Fin (m + 1), ∑ p : Fin (m + 1), if q < p then
        f (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁) (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs
      · simp only [f, ω.map_vecCons_swap (u (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁))]; ring
      · simp
    _ = -u.cutAreaSum i₁ s := by simp only [cutAreaSum, f, Finset.sum_filter]

/-- Partial sums of `(u.divisorDegree a)_j u_j` over an initial segment of the order obtained by
cutting at `i₀`. -/
private theorem sum_filter_lt_divisorDegree_smul (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) (i₀ : ι) (q : Fin n) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
      u.divisorDegree a (((p : ℕ) : ZMod n) +ᵥ i₀) • u (((p : ℕ) : ZMod n) +ᵥ i₀)) =
    cyclePotential u a ((-1 : ZMod n) +ᵥ (((q : ℕ) : ZMod n) +ᵥ i₀)) -
      cyclePotential u a ((-1 : ZMod n) +ᵥ i₀) := by
  have hbij : (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
      u.divisorDegree a (((p : ℕ) : ZMod n) +ᵥ i₀) • u (((p : ℕ) : ZMod n) +ᵥ i₀)) =
      ∑ p ∈ Finset.range q.val,
        u.divisorDegree a ((p : ZMod n) +ᵥ i₀) • u ((p : ZMod n) +ᵥ i₀) := by
    refine Finset.sum_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp; exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
    · intro p₁ _ p₂ _ h; exact Fin.ext h
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨⟨r, hr.trans q.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩
  rw [hbij, sum_range_divisorDegree_smul u hN a i₀ q.val]

/-- The inner sum of `cutAreaSum_classDegree`, evaluated through `cyclePotential`. -/
private theorem cutAreaSum_inner_divisorDegree (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) (i₀ : ι) (q : Fin n) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
      u.divisorDegree a (((p : ℕ) : ZMod n) +ᵥ i₀) *
        u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) *
          ω ![u (((p : ℕ) : ZMod n) +ᵥ i₀), u (((q : ℕ) : ZMod n) +ᵥ i₀)]) =
    u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) *
      (a (((q : ℕ) : ZMod n) +ᵥ i₀) -
        ω ![cyclePotential u a ((-1 : ZMod n) +ᵥ i₀), u (((q : ℕ) : ZMod n) +ᵥ i₀)]) := by
  rw [← u.det_cyclePotential_pred a (((q : ℕ) : ZMod n) +ᵥ i₀), ← ω.map_vecCons_sub_left,
    ← u.sum_filter_lt_divisorDegree_smul hN a i₀ q, ω.map_vecCons_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ω.map_vecCons_smul, smul_eq_mul]
  ring

/-- **Area identity** (counterclockwise order): for any class `H` and any cut `i₀`, the area sum
of the intersection degrees `s_j = H · D_j` along the order obtained by cutting at `i₀` is
`∑_{p < q} s_p s_q ω(u_p, u_q) = H · H`. -/
theorem cutAreaSum_classDegree (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (i₀ : ι) (H : u.ClassGroup) :
    u.cutAreaSum i₀ (u.classDegree hN H) = u.classPairing hN H H := by
  obtain ⟨a, rfl⟩ := u.divisorClass_surjective H
  have hray : (∑ q : Fin n, u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) *
      ω ![cyclePotential u a ((-1 : ZMod n) +ᵥ i₀), u (((q : ℕ) : ZMod n) +ᵥ i₀)]) = 0 := by
    have h0 : ω ![cyclePotential u a ((-1 : ZMod n) +ᵥ i₀), u.raySum (u.divisorDegree a)] = 0 := by
      rw [← classDegree_divisorClass u hN, raySum_classDegree, ω.map_coord_zero (1 : Fin 2) rfl]
    rw [u.raySum_eq_sum_fin i₀, ω.map_vecCons_sum_right] at h0
    simpa only [ω.map_vecCons_smul_right, smul_eq_mul] using h0
  calc
    u.cutAreaSum i₀ (u.classDegree hN (u.divisorClass a)) =
        ∑ q : Fin n, ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p < q),
          u.divisorDegree a (((p : ℕ) : ZMod n) +ᵥ i₀) *
            u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) *
              ω ![u (((p : ℕ) : ZMod n) +ᵥ i₀), u (((q : ℕ) : ZMod n) +ᵥ i₀)] := by
      rw [classDegree_divisorClass, cutAreaSum]; simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = (∑ q : Fin n, a (((q : ℕ) : ZMod n) +ᵥ i₀) *
          u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀)) -
        ∑ q : Fin n, u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) *
          ω ![cyclePotential u a ((-1 : ZMod n) +ᵥ i₀), u (((q : ℕ) : ZMod n) +ᵥ i₀)] := by
      simp_rw [u.cutAreaSum_inner_divisorDegree hN a i₀, mul_sub, Finset.sum_sub_distrib,
        mul_comm (u.divisorDegree a _)]
    _ = u.classPairing hN (u.divisorClass a) (u.divisorClass a) := by
      rw [hray, sub_zero, classPairing_divisorClass, divisorPairing_apply,
        ← ((ZMod.finEquiv n).toEquiv.trans (Equiv.vaddConst i₀)).sum_comp]
      simp only [Equiv.trans_apply, Equiv.coe_vaddConst, RingEquiv.toEquiv_eq_coe,
        EquivLike.coe_coe, ZMod.finEquiv_apply]

/-- **Area identity** (clockwise order): listing the boundary components in clockwise order
reverses the sign of the area sum to `-H · H`. -/
theorem clockwiseAreaSum_classDegree (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (i₀ : ι) (H : u.ClassGroup) :
    u.clockwiseAreaSum i₀ (u.classDegree hN H) = -u.classPairing hN H H := by
  rw [clockwiseAreaSum_eq_neg_cutAreaSum, cutAreaSum_classDegree]

end AreaIdentity

section Examples

/-- The ray cycle of `ℙ²`, with primitive rays `u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -1)`,
indexed by `ZMod 3`. -/
def projectivePlane :
    RayCycle (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ) 3 (ZMod 3) where
  ray j := if j = 0 then ![1, 0] else if j = 1 then ![0, 1] else ![-1, -1]
  det_succ j := by
    rw [Matrix.detRowAlternating_fin_two]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    all_goals simp +decide

/-- Every wall coefficient of `ℙ²` is `-1`, so every boundary line has self-intersection `1`. -/
@[simp]
theorem projectivePlane_wallCoeff (j : ZMod 3) : projectivePlane.wallCoeff j = -1 := by
  rw [wallCoeff_def, Matrix.detRowAlternating_fin_two]
  simp only [projectivePlane]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  all_goals simp +decide

/-- On `ℙ²`, a boundary line has intersection degree `1` with every boundary line. -/
theorem projectivePlane_classDegree_rayDivisorClass (i j : ZMod 3) :
    projectivePlane.classDegree (Module.finrank_fin_fun ℤ) (projectivePlane.rayDivisorClass i) j =
      1 := by
  rw [classDegree_rayDivisorClass, divisorDegree_apply, projectivePlane_wallCoeff]
  simp only [Pi.single_apply]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  all_goals simp +decide

/-- On `ℙ²`, the counterclockwise area sum of the degrees `(1, 1, 1)` of a line is `1 = H²`, for
every cut. -/
theorem projectivePlane_cutAreaSum_rayDivisorClass (i₀ i : ZMod 3) :
    projectivePlane.cutAreaSum i₀
      (projectivePlane.classDegree (Module.finrank_fin_fun ℤ) (projectivePlane.rayDivisorClass i)) =
      1 := by
  rw [cutAreaSum_classDegree, classPairing_rayDivisorClass_self, projectivePlane_wallCoeff,
    neg_neg]

/-- On `ℙ²`, the clockwise area sum of the degrees `(1, 1, 1)` of a line is `-1 = -H²`, for every
cut. -/
theorem projectivePlane_clockwiseAreaSum_rayDivisorClass (i₀ i : ZMod 3) :
    projectivePlane.clockwiseAreaSum i₀
      (projectivePlane.classDegree (Module.finrank_fin_fun ℤ) (projectivePlane.rayDivisorClass i)) =
      -1 := by
  rw [clockwiseAreaSum_classDegree, classPairing_rayDivisorClass_self, projectivePlane_wallCoeff,
    neg_neg]

/-- Without `∑ s_j u_j = 0` the area sum depends on the cut: on `ℙ²`, `s = (1, 1, 0)` gives
`1` when cut at `0` and `-1` when cut at `1`. -/
theorem projectivePlane_cut_dependence :
    projectivePlane.cutAreaSum 0 (Pi.single 0 1 + Pi.single 1 1) = 1 ∧
      projectivePlane.cutAreaSum 1 (Pi.single 0 1 + Pi.single 1 1) = -1 := by
  have h0 : projectivePlane.cutAreaSum 0 (Pi.single 0 1 + Pi.single 1 1) = 1 := by
    simp only [cutAreaSum, Finset.sum_filter, Fin.sum_univ_three, Matrix.detRowAlternating_fin_two,
      projectivePlane]
    simp +decide
  have hshift := projectivePlane.cutAreaSum_shift 0 (Pi.single 0 1 + Pi.single 1 1)
  have h01 := projectivePlane.det_succ 0
  rw [map_add, raySum_single, raySum_single, one_smul, one_smul,
    Matrix.detRowAlternating.map_vecCons_add_right, Matrix.detRowAlternating.map_vecCons_self,
    zero_add, vadd_eq_add, add_zero] at hshift
  rw [vadd_eq_add, add_zero] at h01
  refine ⟨h0, ?_⟩
  have hs0 : (Pi.single 0 1 + Pi.single 1 1 : ZMod 3 → ℤ) 0 = 1 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : ZMod 3) ≠ 1),
      add_zero]
  rw [h01, h0, hs0] at hshift
  linarith

/-- The ray cycle of the Hirzebruch surface `F_k`, with primitive rays
`u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -k)`, `u_3 = (0, -1)`, indexed by `ZMod 4`. -/
def hirzebruch (k : ℤ) :
    RayCycle (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ) 4 (ZMod 4) where
  ray j :=
    if j = 0 then ![1, 0] else if j = 1 then ![0, 1] else if j = 2 then ![-1, -k] else ![0, -1]
  det_succ j := by
    rw [Matrix.detRowAlternating_fin_two]
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
    all_goals simp +decide

/-- The wall coefficients of `F_k` are `(0, -k, 0, k)`. -/
@[simp]
theorem hirzebruch_wallCoeff (k : ℤ) (j : ZMod 4) :
    (hirzebruch k).wallCoeff j =
      if j = 0 then 0 else if j = 1 then -k else if j = 2 then 0 else k := by
  rw [wallCoeff_def, Matrix.detRowAlternating_fin_two]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  all_goals simp +decide [hirzebruch]

/-- On `F_0 = ℙ¹ × ℙ¹`, the class `H = a D_0 + b D_1` has intersection degrees `(b, a, b, a)`. -/
theorem hirzebruch_zero_classDegree (a b : ℤ) (j : ZMod 4) :
    (hirzebruch 0).classDegree (Module.finrank_fin_fun ℤ)
        (a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1) j =
      if j = 0 ∨ j = 2 then b else a := by
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    classDegree_rayDivisorClass, divisorDegree_apply, hirzebruch_wallCoeff, Pi.single_apply]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  all_goals simp +decide

/-- On `F_0 = ℙ¹ × ℙ¹`, the class `H = a D_0 + b D_1` has self-intersection `H · H = 2 a b`. -/
theorem hirzebruch_zero_classPairing_self (a b : ℤ) :
    (hirzebruch 0).classPairing (Module.finrank_fin_fun ℤ)
        (a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1)
        (a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1) =
      2 * a * b := by
  have h01 := (hirzebruch 0).classPairing_rayDivisorClass_succ (Module.finrank_fin_fun ℤ) 0
  have h10 := (hirzebruch 0).classPairing_rayDivisorClass_pred (Module.finrank_fin_fun ℤ) 1
  rw [vadd_eq_add, add_zero] at h01
  rw [vadd_eq_add, neg_add_cancel] at h10
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    classPairing_rayDivisorClass_self, hirzebruch_wallCoeff, h01, h10]
  simp +decide
  ring

end Examples

end RayCycle

end TauCeti.Toric
