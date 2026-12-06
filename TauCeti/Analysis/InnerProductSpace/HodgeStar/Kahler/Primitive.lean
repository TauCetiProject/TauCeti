/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Lefschetz
public import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.Algebra.Lie.Sl2.Lefschetz
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorPower.NumberOperator

/-!
# Pointwise hard Lefschetz and primitive `k`-vectors

Let `V` be a finite-dimensional real inner product space with an orthogonal almost complex
structure `J`, of complex dimension `n = J.complexFinrank`, so that `dim V = 2n`, and let
`ω ∈ ⋀² V` be its Kähler two-vector. The Lefschetz operator `L = ω ∧ ·` and its adjoint `Λ`
(`TauCeti.AlmostComplexStructure.lefschetz`, `TauCeti.AlmostComplexStructure.dualLefschetz`)
satisfy `[Λ, L] = (n - k) Id` on `⋀ᵏ V`. Together with the counting operator `H = (k - n) Id` on
`⋀ᵏ V`, the operators `L` and `Λ` therefore form an `sl₂`-triple acting on the exterior algebra.
This file draws the linear-algebraic consequences of the `sl₂` representation theory.

* **Pointwise hard Lefschetz.** The power `L^j : ⋀ᵏ V → ⋀ᵏ⁺²ʲ V`
  (`TauCeti.AlmostComplexStructure.lefschetzPow`) is injective when `k + j ≤ n`, and bijective
  when `k + j = n`. In particular `L^(n-k) : ⋀ᵏ V → ⋀²ⁿ⁻ᵏ V` is an isomorphism for `k ≤ n`.
* **Primitive `k`-vectors.** The primitive subspace `Pᵏ ⊆ ⋀ᵏ V`
  (`TauCeti.AlmostComplexStructure.primitive`) is the kernel of `L^(n-k+1)`. In degrees `k ≥ 2` it
  is the kernel of `Λ`; it is all of `⋀ᵏ V` for `k < 2`, and it vanishes for `k > n`.
* **Lefschetz decomposition.** Since `Λ` is the adjoint of `L`, the primitive subspace is the
  orthogonal complement of the image of `L`, so `⋀ᵏ⁺² V = L(⋀ᵏ V) ⊕ Pᵏ⁺²`, orthogonally.

At a point of a Hermitian manifold, `V` is the tangent space with its metric and complex
structure. The pointwise hard Lefschetz isomorphism on forms is what, on a compact Kähler manifold,
passes to harmonic forms and gives the hard Lefschetz theorem in cohomology, and the primitive
decomposition of forms is the setting of the Hodge–Riemann bilinear relations.

## Implementation notes

The three operators are realized on the whole exterior algebra: `L` as left multiplication by `ω`,
`Λ` as `(1/2) ∑ᵢ ι_{J bᵢ} ι_{bᵢ}` for the standard orthonormal basis `b`, and `H` as the number
operator `∑ᵢ ε_{bᵢ} ι_{bᵢ}` minus `n`. Their `sl₂` relations are checked on each exterior power
from `[Λ, L] = (n - k) Id`, and the injectivity of powers of a raising operator on the
eigenspaces of `H` (`TauCeti.Sl2.injOn_e_pow_eigenspace_neg`,
`TauCeti.Sl2.injOn_f_pow_eigenspace`) does the rest. Bijectivity then follows from
`dim ⋀ᵏ V = (2n choose k) = (2n choose 2n-k) = dim ⋀²ⁿ⁻ᵏ V`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2, Proposition 1.2.30.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley (1978), Chapter 0, §7.
-/

public section

noncomputable section

open Module exteriorPower CliffordAlgebra
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti.AlmostComplexStructure

variable (J : AlmostComplexStructure V)

/-! ### Powers of the Lefschetz operator -/

/-- The power `L^j = ω^j ∧ ·` of the Lefschetz operator, from the `k`-th exterior power to the
`(k + 2j)`-th: exterior multiplication by the `j`-th power of the Kähler two-vector `ω`. -/
def lefschetzPow (j k : ℕ) : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^(k + 2 * j) V :=
  (LinearMap.mulLeft ℝ ((J.kahlerForm : ExteriorAlgebra ℝ V) ^ j)).restrict fun _ hx ↦ by
    rw [LinearMap.mulLeft_apply]
    convert SetLike.mul_mem_graded (SetLike.pow_mem_graded j J.kahlerForm.property) hx using 2
    rw [smul_eq_mul]
    ring

/-- The power `L^j` of the Lefschetz operator is left multiplication by `ω^j` in the exterior
algebra. -/
@[simp]
theorem coe_lefschetzPow_apply (j k : ℕ) (x : ⋀[ℝ]^k V) :
    (J.lefschetzPow j k x : ExteriorAlgebra ℝ V) = (J.kahlerForm : ExteriorAlgebra ℝ V) ^ j * x :=
  (rfl)

/-! ### The `sl₂`-triple on the exterior algebra -/

/-- The Lefschetz operator on the whole exterior algebra. -/
private def lefAlg : Module.End ℝ (ExteriorAlgebra ℝ V) :=
  LinearMap.mulLeft ℝ (J.kahlerForm : ExteriorAlgebra ℝ V)

/-- The dual Lefschetz operator on the whole exterior algebra, `(1/2) ∑ᵢ ι_{J bᵢ} ι_{bᵢ}` for the
standard orthonormal basis `b`. -/
private def dualLefAlg : Module.End ℝ (ExteriorAlgebra ℝ V) :=
  (2⁻¹ : ℝ) • ∑ i, contractLeft (Q := (0 : QuadraticForm ℝ V))
      (innerₗ V (J (stdOrthonormalBasis ℝ V i))) ∘ₗ
    contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (stdOrthonormalBasis ℝ V i))

/-- The counting operator `H = (k - n) Id` on `⋀ᵏ V`, as the number operator minus `n`. -/
private def weightAlg (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Module.End ℝ (ExteriorAlgebra ℝ V) :=
  ∑ i, LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ (stdOrthonormalBasis ℝ V i)) ∘ₗ
      contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V (stdOrthonormalBasis ℝ V i)) -
    ((finrank ℝ V : ℝ) / 2) • 1

private theorem lefAlg_apply (x : ExteriorAlgebra ℝ V) :
    J.lefAlg x = (J.kahlerForm : ExteriorAlgebra ℝ V) * x :=
  (rfl)

private theorem weightAlg_apply {k : ℕ} {x : ExteriorAlgebra ℝ V} (hx : x ∈ ⋀[ℝ]^k V) :
    weightAlg V x = ((k : ℝ) - (finrank ℝ V : ℝ) / 2) • x := by
  have hN := (stdOrthonormalBasis ℝ V).toBasis.sum_ι_mul_contractLeft_coord hx
  simp only [OrthonormalBasis.toBasis_coord_real, OrthonormalBasis.coe_toBasis] at hN
  simp [weightAlg, LinearMap.sum_apply, hN, sub_smul, Nat.cast_smul_eq_nsmul]

private theorem dualLefAlg_apply_coe {k : ℕ} (x : ⋀[ℝ]^(k + 2) V) :
    J.dualLefAlg x = (J.dualLefschetz k x : ExteriorAlgebra ℝ V) := by
  simp [dualLefAlg, coe_dualLefschetz_apply J (stdOrthonormalBasis ℝ V), LinearMap.sum_apply]

private theorem dualLefAlg_apply_of_lt_two {k : ℕ} (hk : k < 2) {x : ExteriorAlgebra ℝ V}
    (hx : x ∈ ⋀[ℝ]^k V) : J.dualLefAlg x = 0 := by
  -- The double contraction of an element of degree below two vanishes.
  have h (u w : V) : contractLeft (Q := (0 : QuadraticForm ℝ V)) (innerₗ V u)
      (contractLeft (innerₗ V w) x) = 0 := by
    obtain _ | _ | k := k
    · rw [ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ hx, map_zero]
    · exact ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _
        (ExteriorAlgebra.contractLeft_mem_exteriorPower _ hx)
    · omega
  simp [dualLefAlg, LinearMap.sum_apply, h]

/-- The dual Lefschetz operator lowers the degree by two, and kills degrees below two. -/
private theorem dualLefAlg_apply_mem {k : ℕ} {x : ExteriorAlgebra ℝ V} (hx : x ∈ ⋀[ℝ]^(k + 2) V) :
    J.dualLefAlg x ∈ ⋀[ℝ]^k V := by
  have h := (J.dualLefschetz k ⟨x, hx⟩).property
  rwa [← J.dualLefAlg_apply_coe] at h

private theorem lefAlg_pow_apply (j : ℕ) (x : ExteriorAlgebra ℝ V) :
    (J.lefAlg ^ j) x = (J.kahlerForm : ExteriorAlgebra ℝ V) ^ j * x := by
  rw [lefAlg, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]

/-- The `k`-th exterior power lies in the `(k - n)`-eigenspace of the counting operator. -/
private theorem mem_eigenspace {k : ℕ} {x : ExteriorAlgebra ℝ V} (hx : x ∈ ⋀[ℝ]^k V) :
    x ∈ (weightAlg V).eigenspace ((k : ℝ) - J.complexFinrank) := by
  rw [Module.End.mem_eigenspace_iff, weightAlg_apply hx, J.finrank_real_eq_two_mul_complexFinrank]
  push_cast
  ring_nf

/-- In degree `k ≤ n`, the `k`-th exterior power lies in the `-(n - k)`-eigenspace of the counting
operator, the lowest weight space of the `sl₂`-strings through it. -/
private theorem mem_eigenspace_neg {k : ℕ} (hk : k ≤ J.complexFinrank) {x : ExteriorAlgebra ℝ V}
    (hx : x ∈ ⋀[ℝ]^k V) :
    x ∈ (weightAlg V).eigenspace (-((J.complexFinrank - k : ℕ) : ℝ)) := by
  convert J.mem_eigenspace hx using 2
  push_cast [hk]
  ring

variable {J} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

/-- `[L, Λ] = (k - n) Id` on `⋀ᵏ V`. -/
private theorem commutator_apply {k : ℕ} {x : ExteriorAlgebra ℝ V} (hx : x ∈ ⋀[ℝ]^k V) :
    J.lefAlg (J.dualLefAlg x) - J.dualLefAlg (J.lefAlg x) =
      ((k : ℝ) - (finrank ℝ V : ℝ) / 2) • x := by
  lift x to ⋀[ℝ]^k V using hx
  have hL : J.lefAlg x = (J.lefschetz k x : ExteriorAlgebra ℝ V) := by
    rw [lefAlg_apply, coe_lefschetz_apply]
  rw [hL, J.dualLefAlg_apply_coe]
  obtain hk | hk := lt_or_ge k 2
  · have h := congrArg Subtype.val (dualLefschetz_lefschetz_of_lt_two hJ hk x)
    simp only [SetLike.val_smul] at h
    rw [J.dualLefAlg_apply_of_lt_two hk x.property, map_zero, zero_sub, h]
    module
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h := congrArg Subtype.val (dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz hJ m x)
    simp only [Submodule.coe_sub, coe_lefschetz_apply, SetLike.val_smul] at h
    rw [J.dualLefAlg_apply_coe, lefAlg_apply, ← neg_sub, h]
    push_cast
    module

omit hJ in
private theorem hhe : weightAlg V * J.lefAlg - J.lefAlg * weightAlg V = 2 • J.lefAlg := by
  refine DirectSum.decompose_lhom_ext (fun i : ℕ ↦ ⋀[ℝ]^i V) fun k ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  have hωx : J.lefAlg x ∈ ⋀[ℝ]^(2 + k) V := SetLike.mul_mem_graded J.kahlerForm.property hx
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    weightAlg_apply hωx, weightAlg_apply hx, map_smul]
  push_cast
  module

omit hJ in
private theorem hhf :
    weightAlg V * J.dualLefAlg - J.dualLefAlg * weightAlg V = -(2 • J.dualLefAlg) := by
  refine DirectSum.decompose_lhom_ext (fun i : ℕ ↦ ⋀[ℝ]^i V) fun k ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
    LinearMap.smul_apply, weightAlg_apply hx, map_smul]
  obtain hk | hk := lt_or_ge k 2
  · simp [J.dualLefAlg_apply_of_lt_two hk hx]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [weightAlg_apply (J.dualLefAlg_apply_mem hx)]
    push_cast
    module

private theorem hef : J.lefAlg * J.dualLefAlg - J.dualLefAlg * J.lefAlg = weightAlg V := by
  refine DirectSum.decompose_lhom_ext (fun i : ℕ ↦ ⋀[ℝ]^i V) fun k ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, commutator_apply hJ hx,
    weightAlg_apply hx]

/-- A vector of positive weight killed by `Λ` is zero. -/
private theorem eq_zero_of_dualLefAlg_eq_zero {p : ℕ} (hp : 1 ≤ p) {x : ExteriorAlgebra ℝ V}
    (hx : x ∈ (weightAlg V).eigenspace (p : ℝ)) (hΛ : J.dualLefAlg x = 0) : x = 0 :=
  Sl2.injOn_f_pow_eigenspace hhe hhf (hef hJ) hp hx (zero_mem _) (by simpa using hΛ)

/-- **`Λ` commutes with `L^(i+1)` on the `-i`-eigenspace**, by
`Λ L^(i+1) = L^(i+1) Λ - (i + 1) L^i (H + i)`. -/
private theorem dualLefAlg_lefAlg_pow {i : ℕ} {x : ExteriorAlgebra ℝ V}
    (hx : x ∈ (weightAlg V).eigenspace (-(i : ℝ))) :
    J.dualLefAlg ((J.lefAlg ^ (i + 1)) x) = (J.lefAlg ^ (i + 1)) (J.dualLefAlg x) := by
  have h := congr($(Sl2.f_mul_e_pow_succ (hef hJ) hhe i) x)
  rw [Module.End.mem_eigenspace_iff] at hx
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    natCast_apply_eq_smul, hx, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul, neg_add_cancel, zero_smul,
    map_zero, smul_zero, sub_zero] at h
  exact h

/-! ### Pointwise hard Lefschetz -/

/-- **`L^j` is injective on `⋀ᵏ V` for `k + j ≤ n`**, where `n` is the complex dimension: the
powers of the Lefschetz operator up to the middle degree are injective. -/
theorem injective_lefschetzPow {j k : ℕ} (h : k + j ≤ J.complexFinrank) :
    Function.Injective (J.lefschetzPow j k) := by
  intro x y hxy
  refine Subtype.ext (Sl2.injOn_e_pow_eigenspace_neg hhe hhf (hef hJ)
    (j := j) (k := J.complexFinrank - k) (by omega) (J.mem_eigenspace_neg (by omega) x.property)
    (J.mem_eigenspace_neg (by omega) y.property) ?_)
  simpa [lefAlg_pow_apply] using congrArg Subtype.val hxy

/-- **Pointwise hard Lefschetz.** For `k + j = n`, the complex dimension, the power
`L^j : ⋀ᵏ V → ⋀ᵏ⁺²ʲ V = ⋀²ⁿ⁻ᵏ V` of the Lefschetz operator is a linear isomorphism. -/
theorem bijective_lefschetzPow {j k : ℕ} (h : k + j = J.complexFinrank) :
    Function.Bijective (J.lefschetzPow j k) := by
  have hinj := injective_lefschetzPow hJ h.le
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  rw [exteriorPower.finrank_eq, exteriorPower.finrank_eq, J.finrank_real_eq_two_mul_complexFinrank,
    ← Nat.choose_symm (by omega : k ≤ 2 * J.complexFinrank)]
  congr 1
  omega

/-! ### Primitive `k`-vectors -/

omit hJ in
variable (J) in
/-- The **primitive `k`-vectors** of an almost complex structure `J` of complex dimension `n`:
the kernel of `L^(n-k+1) : ⋀ᵏ V → ⋀²ⁿ⁻ᵏ⁺² V`, where `n - k + 1` is truncated at zero, so that the
kernel is zero for `k > n + 1`. With `J` orthogonal, these are the `k`-vectors killed by the dual
Lefschetz operator `Λ`
(`TauCeti.AlmostComplexStructure.primitive_add_two_eq_ker_dualLefschetz`), and there are none in
degrees `k > n` (`TauCeti.AlmostComplexStructure.primitive_eq_bot`). -/
def primitive (k : ℕ) : Submodule ℝ (⋀[ℝ]^k V) :=
  LinearMap.ker (J.lefschetzPow (J.complexFinrank + 1 - k) k)

omit hJ in
/-- A `k`-vector is primitive exactly when `L^(n-k+1)` kills it. -/
theorem mem_primitive_iff {k : ℕ} {x : ⋀[ℝ]^k V} :
    x ∈ J.primitive k ↔ J.lefschetzPow (J.complexFinrank + 1 - k) k x = 0 :=
  LinearMap.mem_ker

omit hJ in
/-- **There are no nonzero primitive `k`-vectors in degrees `k > n`**, the complex dimension. -/
theorem primitive_eq_bot {k : ℕ} (hk : J.complexFinrank < k) : J.primitive k = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_
  have h := congrArg Subtype.val (mem_primitive_iff.mp hx)
  rwa [coe_lefschetzPow_apply, show J.complexFinrank + 1 - k = 0 by omega, pow_zero,
    one_mul] at h

omit hJ in
/-- **Every `k`-vector of degree `k < 2` is primitive.** -/
theorem primitive_eq_top_of_lt_two {k : ℕ} (hk : k < 2) : J.primitive k = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ mem_primitive_iff.mpr ?_
  -- The target `⋀ᵏ⁺²⁽ⁿ⁺¹⁻ᵏ⁾ V` has degree above `dim V = 2n`, so it is zero.
  have : Subsingleton (⋀[ℝ]^(k + 2 * (J.complexFinrank + 1 - k)) V) := by
    rw [← Module.finrank_zero_iff (R := ℝ), exteriorPower.finrank_eq,
      J.finrank_real_eq_two_mul_complexFinrank]
    exact Nat.choose_eq_zero_of_lt (by omega)
  exact Subsingleton.elim _ _

/-- **Primitive `k`-vectors are those killed by `Λ`.** For `k ≥ 2`, a `k`-vector `x` satisfies
`L^(n-k+1) x = 0` exactly when `Λ x = 0`. -/
theorem primitive_add_two_eq_ker_dualLefschetz (k : ℕ) :
    J.primitive (k + 2) = LinearMap.ker (J.dualLefschetz k) := by
  ext x
  rw [mem_primitive_iff, LinearMap.mem_ker, ← ZeroMemClass.coe_eq_zero, coe_lefschetzPow_apply,
    ← lefAlg_pow_apply, ← ZeroMemClass.coe_eq_zero (x := J.dualLefschetz k x),
    ← J.dualLefAlg_apply_coe]
  obtain hk | hk := lt_or_ge J.complexFinrank (k + 2)
  · -- Above the middle degree `L^0 = Id`, and `x` has positive weight `k + 2 - n`.
    rw [show J.complexFinrank + 1 - (k + 2) = 0 by omega, pow_zero, one_apply_eq_self]
    refine ⟨fun hx ↦ by rw [hx, map_zero], fun hx ↦ eq_zero_of_dualLefAlg_eq_zero hJ
      (p := k + 2 - J.complexFinrank) (by omega) ?_ hx⟩
    convert J.mem_eigenspace x.property using 2
    push_cast [hk.le]
    ring
  · -- Up to the middle degree `x` has weight `-i` with `n = k + 2 + i`, and `L^(i+1) Λ x` is
    -- `Λ L^(i+1) x`.
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hk
    have hx : (x : ExteriorAlgebra ℝ V) ∈ (weightAlg V).eigenspace (-(i : ℝ)) := by
      convert J.mem_eigenspace x.property using 2
      rw [hi]
      push_cast
      ring
    rw [show J.complexFinrank + 1 - (k + 2) = i + 1 by omega]
    constructor
    · -- `L^(i+1) Λ x = 0` with `Λ x ∈ ⋀ᵏ V` and `k + (i + 1) ≤ n` forces `Λ x = 0`.
      intro h0
      have h1 : J.lefschetzPow (i + 1) k (J.dualLefschetz k x) = 0 := by
        rw [← ZeroMemClass.coe_eq_zero, coe_lefschetzPow_apply, ← lefAlg_pow_apply,
          ← J.dualLefAlg_apply_coe, ← dualLefAlg_lefAlg_pow hJ hx, h0, map_zero]
      rw [J.dualLefAlg_apply_coe,
        (injective_lefschetzPow hJ (by omega)).eq_iff' (map_zero _) |>.mp h1, ZeroMemClass.coe_zero]
    · -- `L^(i+1) x` has positive weight `i + 2` and is killed by `Λ`, so it vanishes.
      intro h0
      refine eq_zero_of_dualLefAlg_eq_zero hJ (p := i + 2) (by omega) ?_ ?_
      · convert Sl2.e_pow_apply_mem_eigenspace (hhe (J := J)) hx (i + 1) using 2
        push_cast
        ring
      · rw [dualLefAlg_lefAlg_pow hJ hx, h0, map_zero]

/-- A `(k + 2)`-vector is primitive exactly when `Λ` kills it. -/
theorem mem_primitive_add_two_iff {k : ℕ} {x : ⋀[ℝ]^(k + 2) V} :
    x ∈ J.primitive (k + 2) ↔ J.dualLefschetz k x = 0 := by
  rw [primitive_add_two_eq_ker_dualLefschetz hJ, LinearMap.mem_ker]

/-! ### The Lefschetz decomposition -/

/-- **Primitive `k`-vectors are orthogonal to the image of `L`**: in degree `k + 2`, the primitive
subspace is the orthogonal complement of `L(⋀ᵏ V)`. -/
theorem primitive_add_two_eq_orthogonal_range_lefschetz (k : ℕ) :
    J.primitive (k + 2) = (LinearMap.range (J.lefschetz k))ᗮ := by
  rw [primitive_add_two_eq_ker_dualLefschetz hJ, LinearMap.orthogonal_range, adjoint_lefschetz]

/-- **The Lefschetz decomposition** `⋀ᵏ⁺² V = L(⋀ᵏ V) ⊕ Pᵏ⁺²`: every `(k + 2)`-vector is uniquely
the sum of a vector `ω ∧ y` in the image of `L` and a primitive `(k + 2)`-vector, and the two
summands are orthogonal
(`TauCeti.AlmostComplexStructure.primitive_add_two_eq_orthogonal_range_lefschetz`). -/
theorem isCompl_range_lefschetz_primitive (k : ℕ) :
    IsCompl (LinearMap.range (J.lefschetz k)) (J.primitive (k + 2)) := by
  rw [primitive_add_two_eq_orthogonal_range_lefschetz hJ]
  exact Submodule.isCompl_orthogonal _

end TauCeti.AlmostComplexStructure
