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
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Pointwise hard Lefschetz, primitive `k`-vectors and the Lefschetz decomposition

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
  (`TauCeti.AlmostComplexStructure.primitive`) is the kernel of `L^(n+1-k)` (truncated
  subtraction). In degrees `k ≥ 2` it is the kernel of `Λ`; it is all of `⋀ᵏ V` for `k < 2`, and it
  vanishes for `k > n`.
* **One step of the Lefschetz decomposition.** Since `Λ` is the adjoint of `L`, the primitive
  subspace is the orthogonal complement of the image of `L`, so `⋀ᵏ⁺² V = L(⋀ᵏ V) ⊕ Pᵏ⁺²`,
  orthogonally. The operator `L : ⋀ᵏ V → ⋀ᵏ⁺² V` is injective for `k < n`, which gives
  `dim Pᵏ⁺² = C(2n, k + 2) - C(2n, k)`. This holds for every `k`, the right-hand side being a
  truncated difference: from degree `n + 1` on both sides vanish.
* **The Lefschetz decomposition.** On a primitive `j`-vector `p`, the operator `Λ L` acts on
  `Lⁱ p` by the scalar `(i + 1)(n - j - i)`. Hence `L` and `Λ` move between the **Lefschetz
  summands** `Lⁱ Pᵏ⁻²ⁱ ⊆ ⋀ᵏ V` (`TauCeti.AlmostComplexStructure.lefschetzSummand`), the
  `k`-vectors `ωⁱ ∧ p` with `p` primitive: `L` maps `Lⁱ Pᵏ⁻²ⁱ` onto `Lⁱ⁺¹ Pᵏ⁻²ⁱ` and `Λ` maps it
  back into `Lⁱ⁻¹ Pᵏ⁻²ⁱ`. Iterating the one-step decomposition, the summands span `⋀ᵏ V`, and
  moving the factors `L` across the inner product shows that they are pairwise orthogonal. So
  `⋀ᵏ V = ⊕ᵢ Lⁱ Pᵏ⁻²ⁱ`, an orthogonal internal direct sum, in which only the summands with
  `k - n ≤ i ≤ k / 2` are nonzero.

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

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2, Proposition 1.2.30
  (pointwise hard Lefschetz and the Lefschetz decomposition).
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

/-- `L^0` is the identity. -/
theorem coe_lefschetzPow_zero_apply (k : ℕ) (x : ⋀[ℝ]^k V) :
    (J.lefschetzPow 0 k x : ExteriorAlgebra ℝ V) = x := by
  rw [coe_lefschetzPow_apply, pow_zero, one_mul]

/-- `L^(j+1) = L ∘ L^j`. -/
theorem coe_lefschetzPow_succ_apply (j k : ℕ) (x : ⋀[ℝ]^k V) :
    (J.lefschetzPow (j + 1) k x : ExteriorAlgebra ℝ V) =
      J.lefschetz (k + 2 * j) (J.lefschetzPow j k x) := by
  simp [pow_succ', mul_assoc]

/-- The `j`-th power `ωʲ` of the Kähler two-vector, as an element of `⋀²ʲ V`. -/
def kahlerFormPow (j : ℕ) : ⋀[ℝ]^(2 * j) V :=
  ⟨(J.kahlerForm : ExteriorAlgebra ℝ V) ^ j, by
    have h := SetLike.pow_mem_graded j J.kahlerForm.property
    rwa [smul_eq_mul, mul_comm] at h⟩

/-- `ωʲ ∈ ⋀²ʲ V` is the `j`-th power of `ω` in the exterior algebra. -/
@[simp]
theorem coe_kahlerFormPow (j : ℕ) :
    (J.kahlerFormPow j : ExteriorAlgebra ℝ V) = (J.kahlerForm : ExteriorAlgebra ℝ V) ^ j :=
  (rfl)

/-- The power `L^j` of the Lefschetz operator is also exterior multiplication by `ωʲ` on the
right, `L^j x = x ∧ ωʲ`, since `ω` is central
(`TauCeti.AlmostComplexStructure.commute_kahlerForm`). -/
theorem lefschetzPow_eq_wedge (j k : ℕ) (x : ⋀[ℝ]^k V) :
    J.lefschetzPow j k x = exteriorPower.wedge ℝ V k (2 * j) x (J.kahlerFormPow j) :=
  Subtype.ext <| by
    rw [coe_lefschetzPow_apply, coe_wedge, coe_kahlerFormPow,
      ((J.commute_kahlerForm x).pow_left j).eq]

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
  simp [dualLefAlg, LinearMap.sum_apply,
    ExteriorAlgebra.contractLeft_contractLeft_eq_zero_of_lt_two _ _ hk hx]

/-- The dual Lefschetz operator lowers the degree by two. -/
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
operator. -/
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
  rw [← neg_sub, ← neg_sub (finrank ℝ V / 2 : ℝ), neg_smul]
  congr 1
  simpa [lefAlg, dualLefAlg, LinearMap.sum_apply, Finset.mul_sum] using
    sum_contractLeft_contractLeft_kahlerForm_mul_sub_kahlerForm_mul_sum hJ hx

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
theorem lefschetzPow_injective {j k : ℕ} (h : k + j ≤ J.complexFinrank) :
    Function.Injective (J.lefschetzPow j k) := by
  intro x y hxy
  refine Subtype.ext (Sl2.injOn_e_pow_eigenspace_neg hhe hhf (hef hJ)
    (j := j) (k := J.complexFinrank - k) (by omega) (J.mem_eigenspace_neg (by omega) x.property)
    (J.mem_eigenspace_neg (by omega) y.property) ?_)
  simpa [lefAlg_pow_apply] using congrArg Subtype.val hxy

/-- **`L` is injective on `⋀ᵏ V` for `k < n`**, the complex dimension. -/
theorem lefschetz_injective {k : ℕ} (h : k + 1 ≤ J.complexFinrank) :
    Function.Injective (J.lefschetz k) := fun x y hxy ↦
  lefschetzPow_injective hJ (j := 1) h <| Subtype.ext <| by
    rw [coe_lefschetzPow_apply, coe_lefschetzPow_apply, pow_one, ← coe_lefschetz_apply,
      ← coe_lefschetz_apply, hxy]

/-- **Pointwise hard Lefschetz.** For `k + j = n`, the complex dimension, the power
`L^j : ⋀ᵏ V → ⋀ᵏ⁺²ʲ V = ⋀²ⁿ⁻ᵏ V` of the Lefschetz operator is a linear isomorphism. -/
theorem lefschetzPow_bijective {j k : ℕ} (h : k + j = J.complexFinrank) :
    Function.Bijective (J.lefschetzPow j k) := by
  have hinj := lefschetzPow_injective hJ h.le
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  rw [exteriorPower.finrank_eq, exteriorPower.finrank_eq, J.finrank_real_eq_two_mul_complexFinrank,
    ← Nat.choose_symm (by omega : k ≤ 2 * J.complexFinrank)]
  congr 1
  omega

/-! ### Primitive `k`-vectors -/

omit hJ in
variable (J) in
/-- The **primitive `k`-vectors** of an almost complex structure `J` of complex dimension `n`:
the kernel of `L^(n+1-k) : ⋀ᵏ V → ⋀^(k + 2(n+1-k)) V`, with truncated subtraction `n + 1 - k`.
For `k > n` the exponent is zero and `L^0` is the identity, so the kernel is zero
(`TauCeti.AlmostComplexStructure.primitive_eq_bot`). With `J` orthogonal, in degrees `k ≥ 2` these
are the `k`-vectors killed by the dual Lefschetz operator `Λ`
(`TauCeti.AlmostComplexStructure.primitive_add_two_eq_ker_dualLefschetz`). -/
def primitive (k : ℕ) : Submodule ℝ (⋀[ℝ]^k V) :=
  LinearMap.ker (J.lefschetzPow (J.complexFinrank + 1 - k) k)

omit hJ in
/-- A `k`-vector is primitive exactly when `L^(n+1-k)` kills it. -/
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
  apply exteriorPower.eq_zero_of_finrank_lt
  rw [J.finrank_real_eq_two_mul_complexFinrank]
  omega

/-- **Primitive `k`-vectors are those killed by `Λ`.** For `k ≥ 2`, a `k`-vector `x` satisfies
`L^(n+1-k) x = 0` exactly when `Λ x = 0`. -/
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
        (lefschetzPow_injective hJ (by omega)).eq_iff' (map_zero _) |>.mp h1, ZeroMemClass.coe_zero]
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

/-! ### One step of the Lefschetz decomposition -/

/-- **Primitive `k`-vectors are orthogonal to the image of `L`**: in degree `k + 2`, the primitive
subspace is the orthogonal complement of `L(⋀ᵏ V)`. -/
theorem primitive_add_two_eq_orthogonal_range_lefschetz (k : ℕ) :
    J.primitive (k + 2) = (LinearMap.range (J.lefschetz k))ᗮ := by
  rw [primitive_add_two_eq_ker_dualLefschetz hJ, LinearMap.orthogonal_range, adjoint_lefschetz]

/-- **One step of the Lefschetz decomposition**, `⋀ᵏ⁺² V = L(⋀ᵏ V) ⊕ Pᵏ⁺²`: every `(k + 2)`-vector
is uniquely the sum of a vector `ω ∧ y` in the image of `L` and a primitive `(k + 2)`-vector, and
the two summands are orthogonal
(`TauCeti.AlmostComplexStructure.primitive_add_two_eq_orthogonal_range_lefschetz`). -/
theorem isCompl_range_lefschetz_primitive (k : ℕ) :
    IsCompl (LinearMap.range (J.lefschetz k)) (J.primitive (k + 2)) := by
  rw [primitive_add_two_eq_orthogonal_range_lefschetz hJ]
  exact Submodule.isCompl_orthogonal _

include hJ in
/-- **The primitive `(k + 2)`-vectors have dimension `C(2n, k + 2) - C(2n, k)`**, where `n` is the
complex dimension. From degree `n + 1` on both sides vanish, the right-hand side as a truncated
difference. -/
theorem finrank_primitive_add_two (k : ℕ) :
    finrank ℝ (J.primitive (k + 2)) =
      (2 * J.complexFinrank).choose (k + 2) - (2 * J.complexFinrank).choose k := by
  have h := Submodule.finrank_add_eq_of_isCompl (isCompl_range_lefschetz_primitive hJ k)
  have hle := LinearMap.finrank_range_le (J.lefschetz k)
  rw [exteriorPower.finrank_eq, J.finrank_real_eq_two_mul_complexFinrank] at h hle
  obtain hk | hk := le_or_gt (k + 1) J.complexFinrank
  · rw [LinearMap.finrank_range_of_inj (lefschetz_injective hJ hk), exteriorPower.finrank_eq,
      J.finrank_real_eq_two_mul_complexFinrank] at h
    omega
  · rw [primitive_eq_bot (by omega), finrank_bot] at h ⊢
    omega

/-! ### `Λ L` on the image of a primitive vector -/

/-- A primitive vector, read in the exterior algebra, is killed by `Λ`. -/
private theorem dualLefAlg_eq_zero_of_mem_primitive {j : ℕ} {p : ⋀[ℝ]^j V}
    (hp : p ∈ J.primitive j) : J.dualLefAlg p = 0 := by
  obtain hj | hj := lt_or_ge j 2
  · exact J.dualLefAlg_apply_of_lt_two hj p.property
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [J.dualLefAlg_apply_coe, (mem_primitive_add_two_iff hJ).mp hp, ZeroMemClass.coe_zero]

/-- `Λ (ωⁱ⁺¹ ∧ p) = (i + 1)(n - j - i) ωⁱ ∧ p` for a `j`-vector `p` killed by `Λ`: the
commutation formula `Λ Lⁱ⁺¹ = Lⁱ⁺¹ Λ - (i + 1) Lⁱ (H + i)` on the `(j - n)`-eigenvector `p`. -/
private theorem dualLefAlg_kahlerForm_pow_succ_mul {j : ℕ} {p : ExteriorAlgebra ℝ V}
    (hp : p ∈ ⋀[ℝ]^j V) (hΛ : J.dualLefAlg p = 0) (i : ℕ) :
    J.dualLefAlg ((J.kahlerForm : ExteriorAlgebra ℝ V) ^ (i + 1) * p) =
      (((i : ℝ) + 1) * ((J.complexFinrank : ℝ) - j - i)) •
        ((J.kahlerForm : ExteriorAlgebra ℝ V) ^ i * p) := by
  have h := congr($(Sl2.f_mul_e_pow_succ (hef hJ) hhe i) p)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    natCast_apply_eq_smul, Module.End.mem_eigenspace_iff.mp (J.mem_eigenspace hp), hΛ, map_zero,
    map_smul, ← Nat.cast_smul_eq_nsmul ℝ, lefAlg_pow_apply, ← add_smul, smul_smul,
    zero_sub] at h
  rw [h, ← neg_smul]
  congr 1
  push_cast
  ring

/-- **`Λ L` acts on `Lⁱ p` by `(i + 1)(n - j - i)`** for a primitive `j`-vector `p`, where `n` is
the complex dimension: `Λ (ω ∧ ωⁱ ∧ p) = (i + 1)(n - j - i) ωⁱ ∧ p`. This is the `sl₂` relation
that makes `L` and `Λ` raise and lower along the strings `p, L p, L² p, …` of the Lefschetz
decomposition. -/
theorem dualLefschetz_lefschetz_lefschetzPow {i j : ℕ} {p : ⋀[ℝ]^j V} (hp : p ∈ J.primitive j) :
    J.dualLefschetz (j + 2 * i) (J.lefschetz (j + 2 * i) (J.lefschetzPow i j p)) =
      (((i : ℝ) + 1) * ((J.complexFinrank : ℝ) - j - i)) • J.lefschetzPow i j p := by
  ext
  rw [← J.dualLefAlg_apply_coe, ← coe_lefschetzPow_succ_apply, coe_lefschetzPow_apply,
    dualLefAlg_kahlerForm_pow_succ_mul hJ p.property
      (dualLefAlg_eq_zero_of_mem_primitive hJ hp), Submodule.coe_smul, coe_lefschetzPow_apply]

/-! ### The Lefschetz decomposition -/

omit hJ

variable (J) in
/-- The **Lefschetz summand** `Lⁱ Pᵏ⁻²ⁱ` of `⋀ᵏ V`: the `k`-vectors `ωⁱ ∧ p` with `p` a primitive
`(k - 2i)`-vector. It is zero when `2i > k`
(`TauCeti.AlmostComplexStructure.lefschetzSummand_eq_bot`) and when `k - i > n`, the complex
dimension
(`TauCeti.AlmostComplexStructure.lefschetzSummand_eq_bot_of_complexFinrank_lt`). -/
def lefschetzSummand (k i : ℕ) : Submodule ℝ (⋀[ℝ]^k V) :=
  ((J.primitive (k - 2 * i)).map (LinearMap.mulLeft ℝ ((J.kahlerForm : ExteriorAlgebra ℝ V) ^ i) ∘ₗ
    (⋀[ℝ]^(k - 2 * i) V).subtype)).comap (⋀[ℝ]^k V).subtype

/-- A `k`-vector lies in the Lefschetz summand `Lⁱ Pᵏ⁻²ⁱ` exactly when it is `ωⁱ ∧ p` for a
primitive `(k - 2i)`-vector `p`. -/
theorem mem_lefschetzSummand_iff {k i : ℕ} {x : ⋀[ℝ]^k V} :
    x ∈ J.lefschetzSummand k i ↔
      ∃ p ∈ J.primitive (k - 2 * i), (J.kahlerForm : ExteriorAlgebra ℝ V) ^ i * p = x := by
  simp [lefschetzSummand]

/-- A `(j + 2i)`-vector lies in the Lefschetz summand `Lⁱ Pʲ` exactly when it is `Lⁱ p` for a
primitive `j`-vector `p`. -/
theorem mem_lefschetzSummand_add_iff {i j : ℕ} {x : ⋀[ℝ]^(j + 2 * i) V} :
    x ∈ J.lefschetzSummand (j + 2 * i) i ↔ ∃ p ∈ J.primitive j, J.lefschetzPow i j p = x := by
  rw [mem_lefschetzSummand_iff, Nat.add_sub_cancel]
  simp only [Subtype.ext_iff, coe_lefschetzPow_apply]

/-- `Lⁱ` maps a primitive `j`-vector into the Lefschetz summand `Lⁱ Pʲ` of `⋀ʲ⁺²ⁱ V`. -/
theorem lefschetzPow_mem_lefschetzSummand {i j : ℕ} {p : ⋀[ℝ]^j V} (hp : p ∈ J.primitive j) :
    J.lefschetzPow i j p ∈ J.lefschetzSummand (j + 2 * i) i :=
  mem_lefschetzSummand_add_iff.mpr ⟨p, hp, rfl⟩

/-- `L (ωⁱ ∧ p) = ωⁱ⁺¹ ∧ p`. -/
private theorem coe_lefschetz_eq_kahlerForm_pow_succ_mul {i k : ℕ} {x : ⋀[ℝ]^k V}
    {p : ExteriorAlgebra ℝ V} (hpx : (J.kahlerForm : ExteriorAlgebra ℝ V) ^ i * p = x) :
    (J.lefschetz k x : ExteriorAlgebra ℝ V) = J.kahlerForm ^ (i + 1) * p := by
  rw [coe_lefschetz_apply, ← hpx, ← mul_assoc, ← pow_succ']

/-- The summand `L⁰ Pᵏ` is the primitive subspace `Pᵏ`. -/
@[simp]
theorem lefschetzSummand_zero (k : ℕ) : J.lefschetzSummand k 0 = J.primitive k := by
  ext x
  rw [mem_lefschetzSummand_iff, mul_zero, Nat.sub_zero]
  simp

/-- **`Lⁱ Pᵏ⁻²ⁱ` vanishes for `2i > k`.** -/
theorem lefschetzSummand_eq_bot {k i : ℕ} (h : k < 2 * i) : J.lefschetzSummand k i = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_
  obtain ⟨p, -, hpx⟩ := mem_lefschetzSummand_iff.mp hx
  have hmem : (x : ExteriorAlgebra ℝ V) ∈ ⋀[ℝ]^(k - 2 * i + 2 * i) V := by
    rw [← hpx]
    exact (J.lefschetzPow i _ p).property
  exact (Submodule.disjoint_def.mp
    ((DirectSum.Decomposition.isInternal fun l : ℕ ↦ ⋀[ℝ]^l V).submodule_iSupIndep.pairwiseDisjoint
      (by omega : k ≠ k - 2 * i + 2 * i)) _ x.property hmem)

/-- **`Lⁱ Pᵏ⁻²ⁱ` vanishes for `k - i > n`**, the complex dimension: `Lⁱ` kills the primitive
`j`-vectors when `j + i > n`. -/
theorem lefschetzSummand_eq_bot_of_complexFinrank_lt {k i : ℕ} (h : J.complexFinrank < k - i) :
    J.lefschetzSummand k i = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_
  obtain ⟨p, hp, hpx⟩ := mem_lefschetzSummand_iff.mp hx
  have hp' := congrArg Subtype.val (mem_primitive_iff.mp hp)
  rw [coe_lefschetzPow_apply, ZeroMemClass.coe_zero] at hp'
  have hi : (J.kahlerForm : ExteriorAlgebra ℝ V) ^ i =
      J.kahlerForm ^ (i - (J.complexFinrank + 1 - (k - 2 * i))) *
        J.kahlerForm ^ (J.complexFinrank + 1 - (k - 2 * i)) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [ZeroMemClass.coe_zero, ← hpx, hi, mul_assoc, hp', mul_zero]

/-- **`L` maps `Lⁱ Pᵏ⁻²ⁱ` into `Lⁱ⁺¹ Pᵏ⁻²ⁱ`**, the next summand in degree `k + 2`. -/
theorem lefschetz_mem_lefschetzSummand {k i : ℕ} {x : ⋀[ℝ]^k V} (hx : x ∈ J.lefschetzSummand k i) :
    J.lefschetz k x ∈ J.lefschetzSummand (k + 2) (i + 1) := by
  obtain ⟨p, hp, hpx⟩ := mem_lefschetzSummand_iff.mp hx
  rw [mem_lefschetzSummand_iff, show k + 2 - 2 * (i + 1) = k - 2 * i by omega]
  exact ⟨p, hp, (J.coe_lefschetz_eq_kahlerForm_pow_succ_mul hpx).symm⟩

/-- **`L` maps `Lⁱ Pᵏ⁻²ⁱ` onto `Lⁱ⁺¹ Pᵏ⁻²ⁱ`**: the summand `Lⁱ⁺¹ Pᵏ⁻²ⁱ` of `⋀ᵏ⁺² V` is the image
under `L` of the summand `Lⁱ Pᵏ⁻²ⁱ` of `⋀ᵏ V`. -/
theorem lefschetzSummand_add_two_succ (k i : ℕ) :
    J.lefschetzSummand (k + 2) (i + 1) = (J.lefschetzSummand k i).map (J.lefschetz k) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.map_le_iff_le_comap.mpr fun _ ↦
    lefschetz_mem_lefschetzSummand)
  obtain hik | hik := lt_or_ge k (2 * i)
  · rw [lefschetzSummand_eq_bot (by omega), Submodule.mem_bot] at hx
    rw [hx]
    exact zero_mem _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hik
  rw [mem_lefschetzSummand_iff, show j + 2 * i + 2 - 2 * (i + 1) = j by omega] at hx
  obtain ⟨p, hp, hpx⟩ := hx
  exact ⟨J.lefschetzPow i j p, lefschetzPow_mem_lefschetzSummand hp, Subtype.ext <| by
    rw [← coe_lefschetzPow_succ_apply, coe_lefschetzPow_apply, hpx]⟩

include hJ in
/-- **`Λ` maps `Lⁱ⁺¹ Pᵏ⁻²ⁱ` into `Lⁱ Pᵏ⁻²ⁱ`**, the previous summand in degree `k`. -/
theorem dualLefschetz_mem_lefschetzSummand {k i : ℕ} {x : ⋀[ℝ]^(k + 2) V}
    (hx : x ∈ J.lefschetzSummand (k + 2) (i + 1)) :
    J.dualLefschetz k x ∈ J.lefschetzSummand k i := by
  rw [lefschetzSummand_add_two_succ] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨p, hp, hpy⟩ := mem_lefschetzSummand_iff.mp hy
  rw [mem_lefschetzSummand_iff]
  refine ⟨(((i : ℝ) + 1) * ((J.complexFinrank : ℝ) - (k - 2 * i : ℕ) - i)) • p,
    Submodule.smul_mem _ _ hp, ?_⟩
  rw [← J.dualLefAlg_apply_coe, J.coe_lefschetz_eq_kahlerForm_pow_succ_mul hpy,
    dualLefAlg_kahlerForm_pow_succ_mul hJ p.property (dualLefAlg_eq_zero_of_mem_primitive hJ hp),
    Submodule.coe_smul, mul_smul_comm]

include hJ in
/-- Vectors of the summands `Lⁱ Pᵏ⁻²ⁱ` and `Lⁱ' Pᵏ⁻²ⁱ'` with `i < i'` are orthogonal. Write the
second as `L y`; then `⟪x, L y⟫ = ⟪Λ x, y⟫`, and `Λ x` lies in `Lⁱ⁻¹ Pᵏ⁻²ⁱ` (or vanishes, for
`i = 0`, as `x` is primitive). -/
private theorem inner_eq_zero_of_mem_lefschetzSummand_of_lt {i i' k : ℕ} (hii' : i < i')
    {x y : ⋀[ℝ]^k V} (hx : x ∈ J.lefschetzSummand k i) (hy : y ∈ J.lefschetzSummand k i') :
    ⟪x, y⟫ = 0 := by
  obtain hk | hk := lt_or_ge k (2 * i')
  · rw [lefschetzSummand_eq_bot hk, Submodule.mem_bot] at hy
    rw [hy, inner_zero_right]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hii'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  rw [lefschetzSummand_add_two_succ] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  rw [← inner_dualLefschetz_left]
  cases i with
  | zero =>
    rw [lefschetzSummand_zero, mem_primitive_add_two_iff hJ] at hx
    rw [hx, inner_zero_left]
  | succ i =>
    exact inner_eq_zero_of_mem_lefschetzSummand_of_lt (by omega)
      (dualLefschetz_mem_lefschetzSummand hJ hx) hy
termination_by i

include hJ in
/-- **The Lefschetz summands of `⋀ᵏ V` are pairwise orthogonal.** -/
theorem isOrtho_lefschetzSummand {k i i' : ℕ} (h : i ≠ i') :
    J.lefschetzSummand k i ⟂ J.lefschetzSummand k i' := by
  refine Submodule.isOrtho_iff_inner_eq.mpr fun x hx y hy ↦ ?_
  obtain h | h := h.lt_or_gt
  · exact inner_eq_zero_of_mem_lefschetzSummand_of_lt hJ h hx hy
  · rw [real_inner_comm]
    exact inner_eq_zero_of_mem_lefschetzSummand_of_lt hJ h hy hx

include hJ in
/-- The Lefschetz summands of `⋀ᵏ V` form an orthogonal family. -/
theorem orthogonalFamily_lefschetzSummand (k : ℕ) :
    OrthogonalFamily ℝ (fun i ↦ J.lefschetzSummand k i)
      fun i ↦ (J.lefschetzSummand k i).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.mpr fun _ _ h ↦ isOrtho_lefschetzSummand hJ h

include hJ in
/-- **The Lefschetz summands span `⋀ᵏ V`**: every `k`-vector is a sum `∑ᵢ ωⁱ ∧ pᵢ` with `pᵢ` a
primitive `(k - 2i)`-vector. -/
theorem iSup_lefschetzSummand_eq_top (k : ℕ) : ⨆ i, J.lefschetzSummand k i = ⊤ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain hk | hk := lt_or_ge k 2
  · rw [eq_top_iff, ← primitive_eq_top_of_lt_two hk, ← lefschetzSummand_zero]
    exact le_iSup _ 0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  -- `⋀ᵐ⁺² V = L(⋀ᵐ V) ⊕ Pᵐ⁺²`, and `L` carries the summands of `⋀ᵐ V` to those of `⋀ᵐ⁺² V`.
  rw [eq_top_iff, ← (isCompl_range_lefschetz_primitive hJ m).sup_eq_top, sup_le_iff,
    LinearMap.range_eq_map, ← ih m (by omega), Submodule.map_iSup, ← lefschetzSummand_zero]
  refine ⟨iSup_le fun i ↦ ?_, le_iSup _ 0⟩
  rw [← lefschetzSummand_add_two_succ]
  exact le_iSup _ (i + 1)

include hJ in
/-- **The Lefschetz decomposition** `⋀ᵏ V = ⨁ᵢ Lⁱ Pᵏ⁻²ⁱ`: every `k`-vector is uniquely a sum
`∑ᵢ ωⁱ ∧ pᵢ` of vectors of the Lefschetz summands, which are moreover pairwise orthogonal
(`TauCeti.AlmostComplexStructure.orthogonalFamily_lefschetzSummand`). Only the summands with
`k - n ≤ i ≤ k / 2` are nonzero. -/
theorem isInternal_lefschetzSummand (k : ℕ) : DirectSum.IsInternal (J.lefschetzSummand k) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (orthogonalFamily_lefschetzSummand hJ k).independent (iSup_lefschetzSummand_eq_top hJ k)

end TauCeti.AlmostComplexStructure
