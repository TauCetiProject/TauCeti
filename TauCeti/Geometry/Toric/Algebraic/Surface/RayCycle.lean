/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import TauCeti.Geometry.Toric.Algebraic.Divisor.ClassGroup
public import TauCeti.LinearAlgebra.Alternating.CyclicSum
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization

import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Data.ZMod.Torsor
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.TopDegree
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Ray cycles and divisor intersection theory on smooth complete toric surfaces

A smooth complete split toric surface `Y` has a fan whose primitive ray generators `u_j` in a
rank-two lattice `N` are arranged cyclically in counterclockwise order for a chosen orientation
`ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ`, so that `ω(u_j, u_{j+1}) = 1` for consecutive rays. The rays carry no
distinguished first element, so a *ray cycle* is indexed by a torsor `ι` under `ZMod n`: the
successor of `j : ι` is `(1 : ZMod n) +ᵥ j` and its predecessor is `(-1 : ZMod n) +ᵥ j`. Abstractly,
`TauCeti.Toric.RayCycle` enforces only this local unit-determinant condition, so a ray cycle may
repeat vectors or wind multiple times; the geometric interpretation in terms of boundary divisors
applies to cycles arising from smooth complete toric fans. The index set may be `ZMod n` itself
(`addGroupIsAddTorsor`), or the set of rays of a fan, so that
divisors are functions on the boundary components themselves. The class group of a ray cycle is
the class group `TauCeti.Toric.ClassGroup u.ray` of its rays. For a ray cycle indexed by the rays
of a fan `Φ` whose rays are the primitive generators, `hu : ∀ ρ, u ρ = ρ.primitiveGenerator`, this
is the class group of the fan through
`TauCeti.Toric.ClassGroup.congr (Equiv.refl _) (fun ρ ↦ (hu ρ).symm)`, which is the identity on
divisors; when `u.ray` is the primitive generator map itself, the two class groups
are the same type. This file develops the intersection theory of a ray cycle:

* the wall relations `u_{j-1} + u_{j+1} = c_j u_j` with `c_j = ω(u_{j-1}, u_{j+1})`;
* on the class group `TauCeti.Toric.ClassGroup u.ray` of the rays, the intersection-degree map
  `classDegree`, the symmetric intersection form `classIntersectionForm`, the anticanonical class,
  and the integral lattice `classGroupLattice` with its carrier equivalence
  `classGroupLatticeCarrierEquiv`;
* the exact degree sequence `0 → ClassGroup u.ray → ℤ^ι → N → 0`, whose last map
  `s ↦ ∑_j s_j u_j` is `Fintype.linearCombination ℤ u.ray`;
* the area identity: cutting the cycle at any `i₀ : ι` gives the linear order
  `p ↦ p +ᵥ i₀` (`p : Fin n`), and
  `ω.counterclockwiseAreaSum i₀ (fun j ↦ (H · D_j) • u_j) = H · H`
  (`counterclockwiseAreaSum_classDegree`), while in clockwise order
  `ω.clockwiseAreaSum i₀ (fun j ↦ (H · D_j) • u_j) = -H · H` (`clockwiseAreaSum_classDegree`).

## Main declarations

* `TauCeti.Toric.RayCycle.detDualEquiv` identifies an oriented lattice with its dual.
* `TauCeti.Toric.RayCycle.positiveCharacter` evaluates the orientation against a chosen ray.
* `TauCeti.Toric.RayCycle`: a ray cycle indexed by a `ZMod n`-torsor.
* `TauCeti.Toric.RayCycle.add_ray_eq_wallCoeff_smul`: the wall relation.
* `TauCeti.Toric.RayCycle.classDegree`, `TauCeti.Toric.RayCycle.classIntersectionForm`,
  `TauCeti.Toric.RayCycle.anticanonicalClass`, `TauCeti.Toric.RayCycle.classGroupLattice`.
* `TauCeti.Toric.RayCycle.exact_classDegree_linearCombination`,
  `TauCeti.Toric.RayCycle.linearCombination_surjective` and
  `TauCeti.Toric.RayCycle.classDegree_injective`: the exact degree sequence.
* `TauCeti.Toric.RayCycle.finrank_classGroup_add_two`: the class group has rank `n - 2`.
* `TauCeti.Toric.RayCycle.counterclockwiseAreaSum_classDegree` and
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
`j + 1` is `(1 : ZMod n) +ᵥ j`. Because only this local unit-determinant condition is imposed, a ray
cycle may repeat vectors or wind multiple times rather than arising from a smooth complete fan. -/
@[ext]
structure RayCycle {N : Type*} [AddCommGroup N] (ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ) (n : ℕ) [NeZero n]
    (ι : Type*) [AddTorsor (ZMod n) ι] where
  /-- The cyclically indexed family of ray vectors `u_j`. In cycles arising from a smooth complete
  toric fan, these are the primitive ray generators in counterclockwise cyclic order, though in
  general a `RayCycle` may repeat vectors or wind multiple times. -/
  ray : ι → N
  /-- Consecutive rays have unit determinant `ω(u_j, u_{j+1}) = 1`. -/
  det_succ : ∀ j : ι, ω ![ray j, ray ((1 : ZMod n) +ᵥ j)] = 1

attribute [simp] RayCycle.det_succ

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
@[simp]
theorem det_pred (u : RayCycle ω n ι) (j : ι) : ω ![u ((-1 : ZMod n) +ᵥ j), u j] = 1 := by
  simpa only [vadd_neg_vadd] using u.det_succ ((-1 : ZMod n) +ᵥ j)

/-- Every ray generator in a ray cycle is nonzero. -/
@[simp]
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

/-- The wall coefficient `c_j = ω(u_{j-1}, u_{j+1})`. For a ray cycle arising from a smooth
complete toric fan, this matches `-D_j²` on the corresponding toric surface. -/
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
    z = ω ![z, u ((1 : ZMod n) +ᵥ j)] • u j + ω ![u j, z] • u ((1 : ZMod n) +ᵥ j) := by
  have h := ω.smul_add_smul_eq_smul_of_finrank_eq_two hN
    (u j) (u ((1 : ZMod n) +ᵥ j)) z
  rw [u.det_succ j, one_smul] at h
  exact h.symm

/-- The wall relation `u_{j-1} + u_{j+1} = c_j u_j` between consecutive ray generators. -/
theorem add_ray_eq_wallCoeff_smul (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) (j : ι) :
    u ((-1 : ZMod n) +ᵥ j) + u ((1 : ZMod n) +ᵥ j) = u.wallCoeff j • u j := by
  have h := u.eq_det_smul_add_det_smul hN ((-1 : ZMod n) +ᵥ j) (u ((1 : ZMod n) +ᵥ j))
  rw [vadd_neg_vadd, ω.map_vecCons_swap (u ((1 : ZMod n) +ᵥ j)) (u j), u.det_succ j,
    ← wallCoeff_def] at h
  rw [h]
  module

end RankTwo

section CharacterMaps

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι] [Module.Free ℤ N]

/-- The orientation duality `N ≃ₗ[ℤ] Dual ℤ N`, `v ↦ (w ↦ ω ![v, w])`. -/
noncomputable def detDualEquiv (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) :
    N ≃ₗ[ℤ] Module.Dual ℤ N :=
  let i₀ : ι := Classical.choice inferInstance
  ω.dualEquivOfIsUnit hN (x := u i₀) (y := u ((1 : ZMod n) +ᵥ i₀)) (by simp [u.det_succ])
/-- The determinant duality is induced by the orientation bilinear form. -/
theorem detDualEquiv_toLinearMap (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) :
    (u.detDualEquiv hN).toLinearMap = ω.toMultilinearMap.toBilinMap := by
  unfold detDualEquiv
  apply AlternatingMap.dualEquivOfIsUnit_toLinearMap

/-- Evaluation of `detDualEquiv`. -/
@[simp] theorem detDualEquiv_apply_apply (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2)
    (v w : N) : u.detDualEquiv hN v w = ω ![v, w] :=
  AlternatingMap.dualEquivOfIsUnit_apply_apply _ _ _ v w
/-- The positive character `m_c = ω(u_c, -) ∈ Dual ℤ N` attached to boundary component `c`. -/
noncomputable def positiveCharacter (u : RayCycle ω n ι) (c : ι) :
    Module.Dual ℤ N := ω.toMultilinearMap.toBilinMap (u c)
/-- The positive character is the determinant dual of the boundary ray. -/
theorem positiveCharacter_eq_detDualEquiv (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2)
    (c : ι) : u.positiveCharacter c = u.detDualEquiv hN (u c) := by
  ext w; simp [positiveCharacter]

omit [Module.Free ℤ N] in
/-- Evaluation of the positive character `m_c`. -/
@[simp] theorem positiveCharacter_apply (u : RayCycle ω n ι) (c : ι)
    (w : N) : u.positiveCharacter c w = ω ![u c, w] := by simp [positiveCharacter]

end CharacterMaps

section Divisors

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- The class `[D_j]` of the `j`-th boundary component. -/
noncomputable def rayDivisorClass (u : RayCycle ω n ι) (j : ι) : ClassGroup u.ray :=
  divisorClass u.ray (Finsupp.single j 1)

/-- Representative rule for the boundary divisor class `[D_j]`. -/
theorem rayDivisorClass_def (u : RayCycle ω n ι) (j : ι) :
    u.rayDivisorClass j = divisorClass u.ray (Finsupp.single j 1) := (rfl)

/-- Representative rule for `[D_j]` in terms of `Pi.single` when `ι` has decidable equality. -/
theorem rayDivisorClass_eq_divisorClass_single (u : RayCycle ω n ι) [DecidableEq ι] (j : ι) :
    u.rayDivisorClass j = divisorClass u.ray (Pi.single j 1) := by
  rw [rayDivisorClass_def, Finsupp.coe_single]

/-- The anticanonical class `-K = ∑_j [D_j]`, represented by the all-ones divisor. -/
def anticanonicalClass (u : RayCycle ω n ι) : ClassGroup u.ray :=
  divisorClass u.ray 1

/-- Representative rule for the anticanonical class. -/
theorem anticanonicalClass_def (u : RayCycle ω n ι) :
    u.anticanonicalClass = divisorClass u.ray 1 := (rfl)

/-- The anticanonical class is the sum of the boundary divisor classes `-K = ∑_j [D_j]`. -/
theorem anticanonicalClass_eq_sum_rayDivisorClass (u : RayCycle ω n ι) [Fintype ι] :
    u.anticanonicalClass = ∑ j : ι, u.rayDivisorClass j := by
  classical
  rw [anticanonicalClass_def, ← Finset.univ_sum_single (1 : ι → ℤ), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rayDivisorClass_eq_divisorClass_single, Pi.one_apply]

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

/-- The intersection form on invariant divisors `a, b : ι → ℤ`. -/
def divisorIntersectionForm (u : RayCycle ω n ι) [Fintype ι] :
    LinearMap.BilinForm ℤ (ι → ℤ) :=
  LinearMap.mk₂ ℤ (fun a b ↦ ∑ j : ι, a j * u.divisorDegree b j)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      ← Finset.mul_sum])

/-- Evaluation rule for `divisorIntersectionForm`. -/
theorem divisorIntersectionForm_apply (u : RayCycle ω n ι) [Fintype ι] (a b : ι → ℤ) :
    u.divisorIntersectionForm a b = ∑ j : ι, a j * u.divisorDegree b j := (rfl)

/-- The divisor intersection form is symmetric. -/
theorem isSymm_divisorIntersectionForm (u : RayCycle ω n ι) [Fintype ι] :
    u.divisorIntersectionForm.IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun a b ↦ ?_
  simp only [divisorIntersectionForm_apply, divisorDegree_apply, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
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
theorem divisorIntersectionForm_single_right (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (j : ι) :
    u.divisorIntersectionForm a (Pi.single j 1) = u.divisorDegree a j := by
  rw [u.isSymm_divisorIntersectionForm.eq, divisorIntersectionForm_apply]
  simp [Pi.single_apply]

/-- The self-intersection of a boundary component is `D_j² = -c_j`. -/
@[simp]
theorem divisorIntersectionForm_single_self (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    (j : ι) :
    u.divisorIntersectionForm (Pi.single j 1) (Pi.single j 1) = -u.wallCoeff j := by
  rw [divisorIntersectionForm_single_right, divisorDegree_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (u.pred_ne_self j), Pi.single_eq_of_ne (u.succ_ne_self j)]
  ring

/-- Adjacent boundary components meet once: `D_j · D_{j+1} = 1`. -/
@[simp]
theorem divisorIntersectionForm_single_succ (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    (j : ι) :
    u.divisorIntersectionForm (Pi.single j 1) (Pi.single ((1 : ZMod n) +ᵥ j) 1) = 1 := by
  have hne : (1 : ZMod n) +ᵥ ((1 : ZMod n) +ᵥ j) ≠ j := by
    simpa only [neg_vadd_vadd] using u.succ_ne_pred ((1 : ZMod n) +ᵥ j)
  rw [divisorIntersectionForm_single_right, divisorDegree_apply, neg_vadd_vadd, Pi.single_eq_same,
    Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (u.succ_ne_self j)]
  ring

/-- Adjacent boundary components meet once: `D_j · D_{j-1} = 1`. -/
@[simp]
theorem divisorIntersectionForm_single_pred (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    (j : ι) :
    u.divisorIntersectionForm (Pi.single j 1) (Pi.single ((-1 : ZMod n) +ᵥ j) 1) = 1 := by
  rw [u.isSymm_divisorIntersectionForm.eq]
  simpa only [vadd_neg_vadd] using u.divisorIntersectionForm_single_succ ((-1 : ZMod n) +ᵥ j)

/-- Boundary components that are neither equal nor adjacent do not meet. -/
theorem divisorIntersectionForm_single_eq_zero_of_ne_of_ne_succ_of_ne_pred (u : RayCycle ω n ι)
    [Fintype ι] [DecidableEq ι] {i j : ι} (h0 : j ≠ i) (h1 : j ≠ (1 : ZMod n) +ᵥ i)
    (h2 : j ≠ (-1 : ZMod n) +ᵥ i) :
    u.divisorIntersectionForm (Pi.single i 1) (Pi.single j 1) = 0 := by
  rw [divisorIntersectionForm_single_right, divisorDegree_apply,
    Pi.single_eq_of_ne (fun h ↦ h1 (by rw [← h, vadd_neg_vadd])),
    Pi.single_eq_of_ne (fun h ↦ h2 (by rw [← h, neg_vadd_vadd])), Pi.single_eq_of_ne h0]
  simp

/-- Character divisors have zero degree on every boundary component. -/
@[simp]
theorem divisorDegree_characterDivisor (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (ℓ : N →+ ℤ) :
    u.divisorDegree (characterDivisor u.ray ℓ) = 0 := by
  ext j
  simp only [divisorDegree_apply, characterDivisor_apply, Pi.zero_apply]
  have h := congrArg ℓ (u.add_ray_eq_wallCoeff_smul hN j)
  rw [map_add, map_zsmul, smul_eq_mul] at h
  linarith

/-- The intersection-degree map `H ↦ (H · D_j)_j` on `ClassGroup u.ray`. -/
def classDegree (u : RayCycle ω n ι) [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    ClassGroup u.ray →ₗ[ℤ] (ι → ℤ) :=
  ClassGroup.lift u.divisorDegree (u.divisorDegree_characterDivisor hN)

/-- The intersection degrees of the class of a divisor are those of the divisor. -/
@[simp]
theorem classDegree_divisorClass (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) :
    u.classDegree hN (divisorClass u.ray a) = u.divisorDegree a :=
  ClassGroup.lift_divisorClass _ _ a

/-- The intersection degrees of the boundary class `[D_j]`. -/
@[simp]
theorem classDegree_rayDivisorClass (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classDegree hN (u.rayDivisorClass j) = u.divisorDegree (Finsupp.single j 1) :=
  u.classDegree_divisorClass hN _

/-- The intersection degrees of the anticanonical class are `-K · D_j = 2 - c_j`. -/
@[simp]
theorem classDegree_anticanonicalClass (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classDegree hN u.anticanonicalClass j = 2 - u.wallCoeff j := by
  rw [anticanonicalClass_def, classDegree_divisorClass, divisorDegree_apply]
  simp only [Pi.one_apply, mul_one]
  ring

/-- The intersection form on `ClassGroup u.ray`. -/
def classIntersectionForm (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : LinearMap.BilinForm ℤ (ClassGroup u.ray) :=
  LinearMap.IsRefl.liftQ₂ u.divisorIntersectionForm (LinearMap.range (characterDivisor u.ray))
    u.isSymm_divisorIntersectionForm.isRefl <| by
      rintro _ ⟨ℓ, rfl⟩
      rw [LinearMap.mem_ker]
      ext b
      rw [LinearMap.zero_apply, u.isSymm_divisorIntersectionForm.eq,
        divisorIntersectionForm_apply, u.divisorDegree_characterDivisor hN ℓ]
      simp

/-- The intersection form of the classes of two divisors is their divisor intersection form. -/
@[simp]
theorem classIntersectionForm_divisorClass (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a b : ι → ℤ) :
    u.classIntersectionForm hN (divisorClass u.ray a) (divisorClass u.ray b) =
      u.divisorIntersectionForm a b := by
  rw [classIntersectionForm, divisorClass_apply, divisorClass_apply, LinearMap.liftQ₂_mk]

/-- The intersection form on the class group is symmetric. -/
theorem isSymm_classIntersectionForm (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : (u.classIntersectionForm hN).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun H₁ H₂ ↦ ?_
  obtain ⟨a, rfl⟩ := divisorClass_surjective H₁
  obtain ⟨b, rfl⟩ := divisorClass_surjective H₂
  simpa only [classIntersectionForm_divisorClass] using u.isSymm_divisorIntersectionForm.eq a b

/-- The intersection form of two boundary classes `[D_i]` and `[D_j]` is the divisor
intersection form of `Pi.single i 1` and `Pi.single j 1`. -/
theorem classIntersectionForm_rayDivisorClass (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (i j : ι) :
    u.classIntersectionForm hN (u.rayDivisorClass i) (u.rayDivisorClass j) =
      u.divisorIntersectionForm (Pi.single i 1) (Pi.single j 1) := by
  rw [rayDivisorClass_eq_divisorClass_single, rayDivisorClass_eq_divisorClass_single,
    classIntersectionForm_divisorClass]

/-- Pairing a class with the boundary class `[D_j]` reads off its `j`-th intersection degree. -/
theorem classIntersectionForm_rayDivisorClass_right (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (H : ClassGroup u.ray) (j : ι) :
    u.classIntersectionForm hN H (u.rayDivisorClass j) = u.classDegree hN H j := by
  classical
  obtain ⟨a, rfl⟩ := divisorClass_surjective H
  rw [rayDivisorClass_eq_divisorClass_single, classIntersectionForm_divisorClass,
    divisorIntersectionForm_single_right, classDegree_divisorClass]

/-- Pairing the class of a divisor `a` with any class `H` sums the coefficients of `a` against
the intersection degrees of `H`: `[a] · H = ∑_j a_j (H · D_j)`. -/
theorem classIntersectionForm_divisorClass_left (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) (H : ClassGroup u.ray) :
    u.classIntersectionForm hN (divisorClass u.ray a) H = ∑ j : ι, a j * u.classDegree hN H j := by
  obtain ⟨b, rfl⟩ := divisorClass_surjective H
  rw [classIntersectionForm_divisorClass, divisorIntersectionForm_apply, classDegree_divisorClass]

/-- The self-intersection of a boundary class is `[D_j]² = -c_j`. -/
@[simp]
theorem classIntersectionForm_rayDivisorClass_self (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classIntersectionForm hN (u.rayDivisorClass j) (u.rayDivisorClass j) = -u.wallCoeff j := by
  classical
  rw [classIntersectionForm_rayDivisorClass, divisorIntersectionForm_single_self]

/-- Adjacent boundary classes meet once: `[D_j] · [D_{j+1}] = 1`. -/
@[simp]
theorem classIntersectionForm_rayDivisorClass_succ (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classIntersectionForm hN (u.rayDivisorClass j)
      (u.rayDivisorClass ((1 : ZMod n) +ᵥ j)) = 1 := by
  classical
  rw [classIntersectionForm_rayDivisorClass, divisorIntersectionForm_single_succ]

/-- Adjacent boundary classes meet once: `[D_j] · [D_{j-1}] = 1`. -/
@[simp]
theorem classIntersectionForm_rayDivisorClass_pred (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : ι) :
    u.classIntersectionForm hN (u.rayDivisorClass j)
      (u.rayDivisorClass ((-1 : ZMod n) +ᵥ j)) = 1 := by
  classical
  rw [classIntersectionForm_rayDivisorClass, divisorIntersectionForm_single_pred]

/-- Boundary classes that are neither equal nor adjacent have intersection number zero. -/
theorem classIntersectionForm_rayDivisorClass_eq_zero_of_ne_of_ne_succ_of_ne_pred
    (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {i j : ι}
    (h0 : j ≠ i) (h1 : j ≠ (1 : ZMod n) +ᵥ i) (h2 : j ≠ (-1 : ZMod n) +ᵥ i) :
    u.classIntersectionForm hN (u.rayDivisorClass i) (u.rayDivisorClass j) = 0 := by
  classical
  rw [classIntersectionForm_rayDivisorClass,
    u.divisorIntersectionForm_single_eq_zero_of_ne_of_ne_succ_of_ne_pred h0 h1 h2]

/-- The self-intersection of the anticanonical class is `K² = ∑_j (2 - c_j)`. -/
theorem classIntersectionForm_anticanonicalClass_self (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    u.classIntersectionForm hN u.anticanonicalClass u.anticanonicalClass =
      ∑ j : ι, (2 - u.wallCoeff j) := by
  rw [anticanonicalClass_def, classIntersectionForm_divisorClass, divisorIntersectionForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [divisorDegree_apply, Pi.one_apply, one_mul, mul_one]
  ring

end Divisors

section ExactSequence

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- The vector `z_j = a_{j+1} u_j - a_j u_{j+1}` used to invert `divisorDegree` on the kernel of
`s ↦ ∑_j s_j u_j` and to prove the area identity. -/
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
  simp only [cyclePotential, vadd_neg_vadd, ω.map_vecCons_sub_left, ω.map_vecCons_smul,
    smul_eq_mul, ω.map_vecCons_self, u.det_pred]
  ring

/-- Partial sums of `(u.divisorDegree a)_j u_j` along the cut at `i₀` telescope to
`cyclePotential`. -/
private theorem sum_range_divisorDegree_smul (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) (i₀ : ι) (m : ℕ) :
    (∑ p ∈ Finset.range m,
        u.divisorDegree a ((p : ZMod n) +ᵥ i₀) • u ((p : ZMod n) +ᵥ i₀)) =
      cyclePotential u a ((-1 : ZMod n) +ᵥ ((m : ZMod n) +ᵥ i₀)) -
        cyclePotential u a ((-1 : ZMod n) +ᵥ i₀) := by
  have hterm (k : ℕ) :
      u.divisorDegree a ((k : ZMod n) +ᵥ i₀) • u ((k : ZMod n) +ᵥ i₀) =
        cyclePotential u a ((-1 : ZMod n) +ᵥ (((k + 1 : ℕ) : ZMod n) +ᵥ i₀)) -
          cyclePotential u a ((-1 : ZMod n) +ᵥ ((k : ZMod n) +ᵥ i₀)) := by
    rw [Nat.cast_succ, add_comm (k : ZMod n) 1, ← vadd_vadd, neg_vadd_vadd]
    exact (u.cyclePotential_sub_pred hN a ((k : ZMod n) +ᵥ i₀)).symm
  simp_rw [hterm]
  simpa only [Nat.cast_zero, zero_vadd] using
    Finset.sum_range_sub (fun k ↦ cyclePotential u a ((-1 : ZMod n) +ᵥ ((k : ZMod n) +ᵥ i₀))) m

/-- On a rank-two lattice, the map `s ↦ ∑_j s_j u_j` is surjective. -/
theorem linearCombination_surjective (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Function.Surjective (Fintype.linearCombination ℤ u.ray) := by
  classical
  intro y
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨Pi.single i₀ (ω ![y, u ((1 : ZMod n) +ᵥ i₀)]) +
    Pi.single ((1 : ZMod n) +ᵥ i₀) (ω ![u i₀, y]), ?_⟩
  rw [map_add, Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single]
  exact (u.eq_det_smul_add_det_smul hN i₀ y).symm

/-- Every divisor class satisfies `∑_j (H · D_j) u_j = 0`. -/
@[simp]
theorem linearCombination_classDegree (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (H : ClassGroup u.ray) :
    Fintype.linearCombination ℤ u.ray (u.classDegree hN H) = 0 := by
  obtain ⟨a, rfl⟩ := divisorClass_surjective H
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  rw [classDegree_divisorClass, Fintype.linearCombination_apply,
    TauCeti.sum_eq_sum_range_zmod_vadd _ i₀,
    sum_range_divisorDegree_smul u hN a i₀ n, ZMod.natCast_self, zero_vadd, sub_self]

/-- The composite `ClassGroup → ℤ^ι → N` of the degree sequence is zero. -/
theorem linearCombination_comp_classDegree (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    (Fintype.linearCombination ℤ u.ray).comp (u.classDegree hN) = 0 :=
  LinearMap.ext fun H ↦ u.linearCombination_classDegree hN H

/-- A divisor class is uniquely determined by its intersection degrees with the boundary rays. -/
theorem classDegree_injective (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Function.Injective (u.classDegree hN) := by
  rw [injective_iff_map_eq_zero]
  intro H hH
  obtain ⟨a, rfl⟩ := divisorClass_surjective H
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  rw [classDegree_divisorClass] at hH
  have hstep (k : ι) : cyclePotential u a ((1 : ZMod n) +ᵥ k) = cyclePotential u a k := by
    have hs := u.cyclePotential_sub_pred hN a ((1 : ZMod n) +ᵥ k)
    rw [neg_vadd_vadd, congrFun hH, Pi.zero_apply, zero_smul, sub_eq_zero] at hs
    exact hs
  refine divisorClass_eq_zero_iff.2
    ⟨(ω.toMultilinearMap.toBilinMap (cyclePotential u a i₀)).toAddMonoidHom, funext fun j ↦ ?_⟩
  have hj : cyclePotential u a ((-1 : ZMod n) +ᵥ j) = cyclePotential u a i₀ :=
    TauCeti.eq_of_forall_vadd_one_eq hstep i₀ ((-1 : ZMod n) +ᵥ j)
  simp [← hj, det_cyclePotential_pred]

/-- The image of `classDegree` is the kernel of `s ↦ ∑_j s_j u_j`. -/
theorem range_classDegree_eq_ker_linearCombination (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    LinearMap.range (u.classDegree hN) = LinearMap.ker (Fintype.linearCombination ℤ u.ray) := by
  refine le_antisymm (LinearMap.range_le_ker_iff.2 (u.linearCombination_comp_classDegree hN)) ?_
  intro s hs
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hs
  obtain ⟨z', hz'_succ⟩ := TauCeti.exists_forall_vadd_one_eq_add hs
  let a : ι → ℤ := fun j ↦ ω ![z' j, u j]
  have hcp (k : ι) : cyclePotential u a k = z' ((1 : ZMod n) +ᵥ k) := by
    have hexp := u.eq_det_smul_add_det_smul hN k (z' ((1 : ZMod n) +ᵥ k))
    have hdet1 :
        ω ![z' ((1 : ZMod n) +ᵥ k), u ((1 : ZMod n) +ᵥ k)] = a ((1 : ZMod n) +ᵥ k) := rfl
    have hdet2 : ω ![u k, z' ((1 : ZMod n) +ᵥ k)] = -a k := by
      rw [hz'_succ k, ω.map_vecCons_add_right, ω.map_vecCons_smul_right, ω.map_vecCons_self,
        smul_zero, add_zero, ω.map_vecCons_swap]
    rw [cyclePotential, hexp, hdet1, hdet2]
    module
  refine ⟨divisorClass u.ray a, ?_⟩
  rw [classDegree_divisorClass]
  ext j
  have hdiff := u.cyclePotential_sub_pred hN a j
  rw [hcp j, hcp ((-1 : ZMod n) +ᵥ j), vadd_neg_vadd, hz'_succ j, add_sub_cancel_left] at hdiff
  have hsmul : (u.divisorDegree a j - s j) • u j = 0 := by rw [sub_smul, hdiff, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 hsmul).resolve_right (u.ray_ne_zero j))

/-- The degree sequence `0 → ClassGroup → ℤ^ι → N → 0` is exact at `ℤ^ι`. -/
theorem exact_classDegree_linearCombination (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    Function.Exact (u.classDegree hN) (Fintype.linearCombination ℤ u.ray) :=
  LinearMap.exact_iff.2 (u.range_classDegree_eq_ker_linearCombination hN).symm

/-- The isomorphism of the class group with the kernel of `s ↦ ∑_j s_j u_j` given by the
intersection degrees. -/
noncomputable def classDegreeEquivKerLinearCombination (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    ClassGroup u.ray ≃ₗ[ℤ] LinearMap.ker (Fintype.linearCombination ℤ u.ray) :=
  (LinearEquiv.ofInjective (u.classDegree hN) (u.classDegree_injective hN)).trans
    (LinearEquiv.ofEq _ _ (u.range_classDegree_eq_ker_linearCombination hN))

/-- The isomorphism `classDegreeEquivKerLinearCombination` sends a class to its intersection
degrees. -/
@[simp]
theorem coe_classDegreeEquivKerLinearCombination_apply (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (H : ClassGroup u.ray) :
    (u.classDegreeEquivKerLinearCombination hN H : ι → ℤ) = u.classDegree hN H := by
  rw [classDegreeEquivKerLinearCombination, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

/-- The inverse of `classDegreeEquivKerLinearCombination` produces the class with prescribed
intersection degrees. -/
@[simp]
theorem classDegree_classDegreeEquivKerLinearCombination_symm (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2)
    (s : LinearMap.ker (Fintype.linearCombination ℤ u.ray)) :
    u.classDegree hN ((u.classDegreeEquivKerLinearCombination hN).symm s) = (s : ι → ℤ) := by
  rw [← coe_classDegreeEquivKerLinearCombination_apply, LinearEquiv.apply_symm_apply]

/-- The class group of a ray cycle is torsion-free. -/
theorem isTorsionFree_classGroup (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Module.IsTorsionFree ℤ (ClassGroup u.ray) :=
  (u.classDegree_injective hN).moduleIsTorsionFree _ (map_smul _)

/-- The class group of a ray cycle is a finitely generated `ℤ`-module. -/
instance finite_classGroup (u : RayCycle ω n ι) : Module.Finite ℤ (ClassGroup u.ray) := by
  have := TauCeti.finite_zmod_torsor ι (n := n)
  infer_instance

/-- The class group of a ray cycle is a free `ℤ`-module. -/
theorem free_classGroup (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Module.Free ℤ (ClassGroup u.ray) :=
  have := u.isTorsionFree_classGroup hN
  inferInstance

/-- On a rank-two lattice, the character divisor map of a ray cycle is injective. -/
theorem characterDivisor_injective (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Function.Injective (characterDivisor u.ray) := by
  rw [injective_iff_map_eq_zero]
  intro ℓ hℓ
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have h0 : ℓ (u i₀) = 0 := by simpa using congrFun hℓ i₀
  have h1 : ℓ (u ((1 : ZMod n) +ᵥ i₀)) = 0 := by simpa using congrFun hℓ ((1 : ZMod n) +ᵥ i₀)
  ext z
  rw [AddMonoidHom.zero_apply]
  conv_lhs => rw [u.eq_det_smul_add_det_smul hN i₀ z]
  simp [h0, h1]

/-- The class group of a ray cycle has rank `n - 2`, stated as
`finrank ℤ (ClassGroup u.ray) + 2 = n`. -/
theorem finrank_classGroup_add_two (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : Module.finrank ℤ (ClassGroup u.ray) + 2 = n := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have := TauCeti.finite_zmod_torsor ι (n := n)
  have := Module.finite_of_finrank_eq_succ hN
  have h := Toric.finrank_classGroup_add_finrank_of_injective (u.characterDivisor_injective hN)
  rwa [hN, ← Nat.card_congr (Equiv.vaddConst i₀), Nat.card_zmod] at h

/-- The intersection lattice on `ℚ ⊗[ℤ] ClassGroup u.ray` induced by
`u.classIntersectionForm`. -/
noncomputable def classGroupLattice (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) : IntegralLattice (ℚ ⊗[ℤ] ClassGroup u.ray) :=
  let _ := u.free_classGroup hN
  IntegralLattice.ofIntegralForm (u.classIntersectionForm hN) (u.isSymm_classIntersectionForm hN)

/-- The form of `classGroupLattice` is the rationalization of the intersection form. -/
@[simp]
theorem classGroupLattice_form (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) :
    (u.classGroupLattice hN).form = (u.classIntersectionForm hN).baseChange ℚ := by
  let _ := u.free_classGroup hN
  exact IntegralLattice.ofIntegralForm_form _ _

/-- The carrier of `classGroupLattice` consists exactly of the unit pure tensors `1 ⊗ₜ H`. -/
@[simp]
theorem mem_classGroupLattice_carrier_iff (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (x : ℚ ⊗[ℤ] ClassGroup u.ray) :
    x ∈ (u.classGroupLattice hN).carrier ↔ ∃ H : ClassGroup u.ray, 1 ⊗ₜ[ℤ] H = x := by
  let _ := u.free_classGroup hN
  exact IntegralLattice.mem_ofIntegralForm_carrier_iff _ _ x

/-- The canonical identification of `ClassGroup u.ray` with the carrier of `classGroupLattice`. -/
noncomputable def classGroupLatticeCarrierEquiv (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) :
    ClassGroup u.ray ≃ₗ[ℤ] u.classGroupLattice hN :=
  let _ := u.free_classGroup hN
  IntegralLattice.ofIntegralForm.carrierEquiv _ _

/-- The carrier equivalence sends a divisor class `H` to the unit pure tensor `1 ⊗ₜ H`. -/
@[simp]
theorem coe_classGroupLatticeCarrierEquiv_apply (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (H : ClassGroup u.ray) :
    (u.classGroupLatticeCarrierEquiv hN H : ℚ ⊗[ℤ] ClassGroup u.ray) = 1 ⊗ₜ[ℤ] H := by
  let _ := u.free_classGroup hN
  exact IntegralLattice.ofIntegralForm.coe_carrierEquiv_apply _ _ H

/-- The inverse carrier equivalence recovers a divisor class from its unit pure tensor. -/
@[simp]
theorem classGroupLatticeCarrierEquiv_symm_tmul (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (H : ClassGroup u.ray)
    (h : (1 : ℚ) ⊗ₜ[ℤ] H ∈ (u.classGroupLattice hN).carrier) :
    (u.classGroupLatticeCarrierEquiv hN).symm ⟨1 ⊗ₜ[ℤ] H, h⟩ = H := by
  let _ := u.free_classGroup hN
  exact IntegralLattice.ofIntegralForm.carrierEquiv_symm_tmul _ _ H h

/-- Under the carrier equivalence, the integral form of `classGroupLattice` is
`classIntersectionForm`. -/
@[simp]
theorem integralForm_classGroupLatticeCarrierEquiv (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (H₁ H₂ : ClassGroup u.ray) :
    (u.classGroupLattice hN).integralForm
        (u.classGroupLatticeCarrierEquiv hN H₁) (u.classGroupLatticeCarrierEquiv hN H₂) =
      u.classIntersectionForm hN H₁ H₂ := by
  let _ := u.free_classGroup hN
  exact IntegralLattice.ofIntegralForm.integralForm_carrierEquiv _ _ H₁ H₂

end ExactSequence

section AreaIdentity

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- Partial sums of `(u.divisorDegree a)_j u_j` over an initial segment of the order obtained by
cutting at `i₀`. -/
private theorem sum_Iio_divisorDegree_smul (u : RayCycle ω n ι) [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) (i₀ : ι) (q : Fin n) :
    (∑ p ∈ Finset.Iio q,
      u.divisorDegree a (((p : ℕ) : ZMod n) +ᵥ i₀) • u (((p : ℕ) : ZMod n) +ᵥ i₀)) =
    cyclePotential u a ((-1 : ZMod n) +ᵥ (((q : ℕ) : ZMod n) +ᵥ i₀)) -
      cyclePotential u a ((-1 : ZMod n) +ᵥ i₀) := by
  have hmap :
      (∑ p ∈ Finset.Iio q,
        u.divisorDegree a (((p : ℕ) : ZMod n) +ᵥ i₀) • u (((p : ℕ) : ZMod n) +ᵥ i₀)) =
      ∑ p ∈ (Finset.Iio q).map Fin.valEmbedding,
        u.divisorDegree a ((p : ZMod n) +ᵥ i₀) • u ((p : ZMod n) +ᵥ i₀) :=
    (Finset.sum_map (Finset.Iio q) Fin.valEmbedding
      (fun p ↦ u.divisorDegree a ((p : ZMod n) +ᵥ i₀) • u ((p : ZMod n) +ᵥ i₀))).symm
  rw [hmap, Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]
  exact sum_range_divisorDegree_smul u hN a i₀ q.val

/-- The inner sum of `counterclockwiseAreaSum_classDegree`, evaluated through `cyclePotential`. -/
private theorem counterclockwiseAreaSum_inner_divisorDegree (u : RayCycle ω n ι)
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (a : ι → ℤ) (i₀ : ι) (q : Fin n) :
    (∑ p ∈ Finset.Iio q,
      ω ![u.divisorDegree a (((p : ℕ) : ZMod n) +ᵥ i₀) • u (((p : ℕ) : ZMod n) +ᵥ i₀),
        u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) • u (((q : ℕ) : ZMod n) +ᵥ i₀)]) =
    u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) *
      (a (((q : ℕ) : ZMod n) +ᵥ i₀) -
        ω ![cyclePotential u a ((-1 : ZMod n) +ᵥ i₀), u (((q : ℕ) : ZMod n) +ᵥ i₀)]) := by
  rw [← ω.map_vecCons_sum_left, u.sum_Iio_divisorDegree_smul hN a i₀ q]
  simp only [ω.map_vecCons_smul_right, ω.map_vecCons_sub_left, u.det_cyclePotential_pred,
    smul_eq_mul]

/-- **Area identity** (counterclockwise order): for any class `H` and any cut `i₀`, the area sum
of the intersection degrees `s_j = H · D_j` along the order obtained by cutting at `i₀` is
`∑_{p < q} s_p s_q ω(u_p, u_q) = H · H`. -/
theorem counterclockwiseAreaSum_classDegree (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (i₀ : ι) (H : ClassGroup u.ray) :
    ω.counterclockwiseAreaSum i₀ (fun j ↦ u.classDegree hN H j • u j) =
      u.classIntersectionForm hN H H := by
  obtain ⟨a, rfl⟩ := divisorClass_surjective H
  have hray : (∑ q : Fin n, u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) *
      ω ![cyclePotential u a ((-1 : ZMod n) +ᵥ i₀), u (((q : ℕ) : ZMod n) +ᵥ i₀)]) = 0 := by
    have h0 : ω ![cyclePotential u a ((-1 : ZMod n) +ᵥ i₀),
        Fintype.linearCombination ℤ u.ray (u.divisorDegree a)] = 0 := by
      rw [← classDegree_divisorClass u hN, linearCombination_classDegree,
        ω.map_coord_zero (1 : Fin 2) rfl]
    rw [Fintype.linearCombination_apply, TauCeti.sum_eq_sum_range_zmod_vadd _ i₀,
      Finset.sum_range, ω.map_vecCons_sum_right] at h0
    simpa only [ω.map_vecCons_smul_right, smul_eq_mul] using h0
  calc
    ω.counterclockwiseAreaSum i₀ (fun j ↦ u.classDegree hN (divisorClass u.ray a) j • u j) =
        ∑ q : Fin n, ∑ p ∈ Finset.Iio q,
          ω ![u.divisorDegree a (((p : ℕ) : ZMod n) +ᵥ i₀) • u (((p : ℕ) : ZMod n) +ᵥ i₀),
            u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) • u (((q : ℕ) : ZMod n) +ᵥ i₀)] := by
      simp_rw [classDegree_divisorClass]
      rw [ω.counterclockwiseAreaSum_def, ← Finset.sum_sum_Iio_eq_sum_sum_Ioi]
    _ = (∑ q : Fin n, a (((q : ℕ) : ZMod n) +ᵥ i₀) *
          u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀)) -
        ∑ q : Fin n, u.divisorDegree a (((q : ℕ) : ZMod n) +ᵥ i₀) *
          ω ![cyclePotential u a ((-1 : ZMod n) +ᵥ i₀), u (((q : ℕ) : ZMod n) +ᵥ i₀)] := by
      simp_rw [u.counterclockwiseAreaSum_inner_divisorDegree hN a i₀, mul_sub,
        Finset.sum_sub_distrib, mul_comm (u.divisorDegree a _)]
    _ = u.classIntersectionForm hN (divisorClass u.ray a) (divisorClass u.ray a) := by
      rw [hray, sub_zero, classIntersectionForm_divisorClass, divisorIntersectionForm_apply,
        TauCeti.sum_eq_sum_range_zmod_vadd _ i₀, Finset.sum_range]

/-- **Area identity** (clockwise order): listing the boundary components in clockwise order
reverses the sign of the area sum to `-H · H`. -/
theorem clockwiseAreaSum_classDegree (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (i₀ : ι) (H : ClassGroup u.ray) :
    ω.clockwiseAreaSum i₀ (fun j ↦ u.classDegree hN H j • u j) =
      -u.classIntersectionForm hN H H := by
  rw [ω.clockwiseAreaSum_eq_neg_counterclockwiseAreaSum, u.counterclockwiseAreaSum_classDegree]

end AreaIdentity

end RayCycle

end TauCeti.Toric
