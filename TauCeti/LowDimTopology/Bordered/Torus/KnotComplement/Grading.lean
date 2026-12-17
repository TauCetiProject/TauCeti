/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Staircase
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Summand
public import TauCeti.Algebra.Matrix.Grading
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LowDimTopology.Bordered.Torus.Grading
import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Maslov

/-!
# Gradings of the type `D` structures of knot complements

The type `D` structure `TauCeti.SimplifiedKnotComplex.typeD` of a knot complement with framing `n`
is built from simplified arrow data of the shape of the knot Floer complex `CFK⁻(K)`: a vertically
simplified basis `ξ`, a horizontally simplified basis `η`, their arrows, the distinguished elements
`ξ₀` and `η₀` and an integer `τ`. This file grades it, in the sense of Lipshitz, Ozsváth and
Thurston, by a set `T` with an action of the grading group `G = StrandGradingGroup (Fin 4)` of the
torus algebra: every coefficient `δ¹ x ∋ a ⊗ y` satisfies `gr(a) • gr y = λ⁻¹ • gr x`, so that `δ¹`
is homogeneous of degree `λ⁻¹`. The input is a choice of Maslov and Alexander gradings of the two
bases with the conventions of `CFK⁻(K)` (`TauCeti.SimplifiedKnotComplex.Grading`): vertical arrows
of length `ℓ` lower `(M, A)` by `(1, ℓ)`, horizontal arrows of length `ℓ` raise them by
`(2ℓ - 1, ℓ)`, `ξ₀` has gradings `(0, τ)`, `η₀` has gradings `(-2τ, -τ)`, and the change of basis
between `ξ` and `η` preserves the gradings.

**The degrees.** A generator `ξ a` of gradings `(M, A)` has degree `gr(M, A) • t` for a base point
`t ∈ T`, where `gr(M, A) = λ^(M - A) (λ gr(ρ₂₃))^(-A)` has Maslov component `M - 3A / 2` and
boundary `A ([1] - [3])` (`TauCeti.SimplifiedKnotComplex.generatorGrading`,
`TauCeti.SimplifiedKnotComplex.generatorGrading_eq_lambda_zpow_mul_zpow`). The generators of the
chains of the arrows and of the unstable chain have the degrees forced by their arrows, starting
from `ξ s`, `η s` and `ξ₀` (`TauCeti.SimplifiedKnotComplex.Grading.typeDGrading`). The arrows at the
far ends of the chains of a vertical or horizontal arrow are then homogeneous exactly because of
the changes of `(M, A)` along it: in `G`,

`λ gr(ρ₁₂₃) (λ gr(ρ₂₃))^(ℓ-1) (λ gr(ρ₁))⁻¹ gr(M, A) = gr(M - 1, A - ℓ)` and
`λ gr(ρ₃) (λ gr(ρ₂₃))^(ℓ-1) λ gr(ρ₂) gr(M + 2ℓ - 1, A + ℓ) = gr(M, A)`.

**The framing element.** The unstable chain from `ξ₀` to `η₀` closes a loop of arrows, which is
homogeneous only up to an element of `G` fixing `t`. In all three cases `n < 2τ`, `n = 2τ` and
`n > 2τ` this element is the same, the **framing element**

`P_n = (-(n + 1) / 2, [0] + n [1] - [2] - n [3])`

(`TauCeti.SimplifiedKnotComplex.framingGrading`), which depends on the framing `n` but not on `τ`.
So when `P_n • t = t`, the type `D` structure is graded by `typeDGrading n t`
(`TauCeti.SimplifiedKnotComplex.Grading.coeff_typeD_mem_homogeneousMatrices`). The canonical choice
is the set `G ⧸ ⟨P_n⟩` of left cosets with the coset of `1`, which `P_n` fixes
(`TauCeti.SimplifiedKnotComplex.framingGrading_smul_coe_one`) and whose stabilizer is exactly
`⟨P_n⟩` (`MulAction.stabilizer_quotient`): the grading set of the knot complement is a set of
cosets of a cyclic subgroup, as for the solid tori. At the framings `-(n + 1)` and `0`, where the
unknot complement is the chain `torusChainTypeD n` and the structure `δ¹ x = ρ₁₂ ⊗ x`, the framing
element is the element of `G` whose fixed points grade those solid-torus structures
(`TauCeti.SimplifiedKnotComplex.framingGrading_neg_natCast_sub_one`,
`TauCeti.SimplifiedKnotComplex.framingGrading_zero`).

**The grading is faithful.** If the stabilizer of `t` lies in `⟨P_n⟩`, the degrees of two elements
`ξ a` and `ξ b` differ by `λᵏ` exactly when `A a = A b` and `M a = M b + k`
(`TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_typeDGrading_inl_eq_iff`): the orbits of
the powers of `λ` separate the Alexander gradings, and within an orbit the exponent of `λ` is the
relative Maslov grading. The proof reads the boundary of `gr(ξ a)⁻¹ λᵏ gr(ξ b) ∈ ⟨P_n⟩` at the
point `0`, where only `P_n` has a nonzero coefficient.

**Examples.** The unknot (`TauCeti.SimplifiedKnotComplex.unknotGrading`) and every staircase
(`TauCeti.SimplifiedKnotComplex.staircaseGrading`), in particular the right-handed trefoil, carry
such gradings.

The change of basis preserves gradings, and so does its inverse
(`TauCeti.SimplifiedKnotComplex.Grading.basisChange_inv_eq_zero`, by
`Matrix.units_inv_apply_eq_zero_of_apply_eq_zero`); this is what makes the coefficients written in
the basis `ξ` through the change of basis homogeneous. These are gradings of the algebraic type `D`
structures: identifying them with the gradings of the type `D` structures of knot complements
defined by holomorphic curves, and the orbits of `λ` with `Spinᶜ` structures, is not part of this
file.

## Main definitions

* `TauCeti.SimplifiedKnotComplex.Grading`: Maslov and Alexander gradings of simplified arrow data.
* `TauCeti.SimplifiedKnotComplex.generatorGrading`: the element `gr(M, A)` of the grading group.
* `TauCeti.SimplifiedKnotComplex.framingGrading`: the framing element `P_n`.
* `TauCeti.SimplifiedKnotComplex.Grading.typeDGrading`: the degrees of the generators of the type
  `D` structure with framing `n`.
* `TauCeti.SimplifiedKnotComplex.unknotGrading`, `TauCeti.SimplifiedKnotComplex.staircaseGrading`:
  the gradings of the unknot and of the staircases.

## Main results

* `TauCeti.SimplifiedKnotComplex.Grading.coeff_typeD_mem_homogeneousMatrices`: the type `D`
  structure is graded by `typeDGrading n t` whenever `P_n • t = t`.
* `TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_typeDGrading_inl_eq_iff`: the grading
  recovers the Maslov and Alexander gradings of the knot complex.
* `TauCeti.SimplifiedKnotComplex.framingGrading_neg_natCast_sub_one`,
  `TauCeti.SimplifiedKnotComplex.framingGrading_zero`: agreement with the gradings of the
  solid-torus structures.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by `G`-sets), §3.3 (the grading of the algebra), Chapter 11 and Appendix A,
  Theorem A.11 (the type `D` structures of knot complements).
* J. Hom, *Bordered Heegaard Floer homology and the tau-invariant of cable knots*, J. Topol. **7**
  (2014), [arXiv:1202.1463](https://arxiv.org/abs/1202.1463), §2.4 (the conventions for the
  simplified bases and their gradings followed here).
-/

public section

noncomputable section

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra StrandDiagram StrandGradingGroup

/-- The form `L` on the boundaries of the points `0, 1, 2, 3`, written out. -/
theorem StrandGradingGroup.linking_fin_four (δ δ' : Fin 4 → ℤ) :
    linking δ δ' = -((δ 0 : ℚ) * δ' 0 / 2) - δ 1 * (δ' 0 + δ' 1 / 2) -
      δ 2 * (δ' 0 + δ' 1 + δ' 2 / 2) - δ 3 * (δ' 0 + δ' 1 + δ' 2 + δ' 3 / 2) := by
  simp [linking_apply, pointMultiplicity_apply, Fin.sum_univ_four, Finset.sum_filter]
  ring

namespace SimplifiedKnotComplex

/-- **The grading of a generator** of the knot complex of Maslov grading `M` and Alexander
grading `A`: the element of Maslov component `M - 3A / 2` and boundary `A ([1] - [3])`, which is
`λ^(M - A) (λ gr(ρ₂₃))^(-A)` (`generatorGrading_eq_lambda_zpow_mul_zpow`). -/
def generatorGrading (M A : ℤ) : StrandGradingGroup (Fin 4) :=
  StrandGradingGroup.mk ((M : ℚ) - 3 * A / 2) (A • (Pi.single 1 1 - Pi.single 3 1))

/-- **The framing element** of the framing `n`: the element of Maslov component `-(n + 1) / 2` and
boundary `[0] + n [1] - [2] - n [3]`. The unstable chain of the type `D` structure of a knot
complement with framing `n` is homogeneous exactly up to this element, whatever `τ` is. -/
def framingGrading (n : ℤ) : StrandGradingGroup (Fin 4) :=
  StrandGradingGroup.mk (-((n : ℚ) + 1) / 2)
    (Pi.single 0 1 + n • Pi.single 1 1 - Pi.single 2 1 - n • Pi.single 3 1)

@[simp]
theorem generatorGrading_maslov (M A : ℤ) : (generatorGrading M A).maslov = M - 3 * A / 2 := by
  simp [generatorGrading]

@[simp]
theorem generatorGrading_boundary (M A : ℤ) :
    (generatorGrading M A).boundary = A • (Pi.single 1 1 - Pi.single 3 1) := by
  simp [generatorGrading]

@[simp]
theorem framingGrading_maslov (n : ℤ) : (framingGrading n).maslov = -((n : ℚ) + 1) / 2 := by
  simp [framingGrading]

@[simp]
theorem framingGrading_boundary (n : ℤ) :
    (framingGrading n).boundary =
      Pi.single 0 1 + n • Pi.single 1 1 - Pi.single 2 1 - n • Pi.single 3 1 := by
  simp [framingGrading]

/-- **The canonical base point**: the framing element fixes the coset of `1` in the set of left
cosets of the subgroup it generates, whose stabilizer is exactly that subgroup
(`MulAction.stabilizer_quotient`). -/
theorem framingGrading_smul_coe_one (n : ℤ) :
    framingGrading n • ((1 : StrandGradingGroup (Fin 4)) :
        StrandGradingGroup (Fin 4) ⧸ Subgroup.zpowers (framingGrading n)) =
      ((1 : StrandGradingGroup (Fin 4)) :
        StrandGradingGroup (Fin 4) ⧸ Subgroup.zpowers (framingGrading n)) :=
  MulAction.mem_stabilizer_iff.1
    ((MulAction.stabilizer_quotient _).ge (Subgroup.mem_zpowers _))

/-- The gradings of generators determine their Maslov and Alexander gradings. -/
@[simp]
theorem generatorGrading_inj {M A M' A' : ℤ} :
    generatorGrading M A = generatorGrading M' A' ↔ M = M' ∧ A = A' := by
  refine ⟨fun h ↦ ?_, fun ⟨hM, hA⟩ ↦ hM ▸ hA ▸ rfl⟩
  have hA : A = A' := by simpa using congrFun (congrArg StrandGradingGroup.boundary h) 1
  subst hA
  have hM := congrArg StrandGradingGroup.maslov h
  simp only [generatorGrading_maslov, sub_left_inj, Int.cast_inj] at hM
  exact ⟨hM, rfl⟩

/-- Multiplying by `λᵏ` shifts the Maslov grading by `k`. -/
theorem lambda_zpow_mul_generatorGrading (k M A : ℤ) :
    lambda ^ k * generatorGrading M A = generatorGrading (M + k) A := by
  rw [lambda_zpow_mul]
  ext <;> simp [generatorGrading]
  ring

/-- The generators of gradings `(0, 0)` have trivial grading element. -/
@[simp]
theorem generatorGrading_zero_zero : generatorGrading 0 0 = 1 := by
  ext <;> simp

/-- The grading elements multiply by adding the gradings. -/
@[simp]
theorem generatorGrading_mul (M A M' A' : ℤ) :
    generatorGrading M A * generatorGrading M' A' = generatorGrading (M + M') (A + A') := by
  ext i
  · simp [linking_fin_four]
    ring
  · simp
    ring

/-- The inverse of a grading element negates the gradings. -/
@[simp]
theorem generatorGrading_inv (M A : ℤ) :
    (generatorGrading M A)⁻¹ = generatorGrading (-M) (-A) :=
  inv_eq_of_mul_eq_one_right (by
    rw [generatorGrading_mul, add_neg_cancel, add_neg_cancel, generatorGrading_zero_zero])

/-- The powers of a grading element multiply the gradings. -/
@[simp]
theorem generatorGrading_zpow (M A z : ℤ) :
    generatorGrading M A ^ z = generatorGrading (z * M) (z * A) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih =>
    rw [zpow_add_one, ih, generatorGrading_mul]
    congr 1 <;> ring
  | pred z ih =>
    rw [zpow_sub_one, ih, generatorGrading_inv, generatorGrading_mul]
    congr 1 <;> ring

/-- The powers of the framing element: `P_nʲ` has Maslov component `-j (n + 1) / 2` and boundary
`j` times that of `P_n`. -/
theorem framingGrading_zpow (n j : ℤ) :
    framingGrading n ^ j = StrandGradingGroup.mk (-(j * (n + 1)) / 2)
      (j • (Pi.single 0 1 + n • Pi.single 1 1 - Pi.single 2 1 - n • Pi.single 3 1)) := by
  induction j using Int.induction_on with
  | zero => ext <;> simp
  | succ j ih =>
    rw [zpow_add_one, ih]
    ext i
    · simp [linking_fin_four]
      ring
    · fin_cases i <;> simp <;> ring
  | pred j ih =>
    rw [zpow_sub_one, ih]
    ext i
    · simp [linking_fin_four]
      ring
    · fin_cases i <;> simp <;> ring

/-- The powers of `λ gr(ρ₂₃)`, whose boundaries are multiples of `[3] - [1]`. -/
private theorem lambda_mul_grading_one_three_pow (k : ℕ) :
    ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k =
      StrandGradingGroup.mk ((k : ℚ) / 2) ((k : ℤ) • (Pi.single 3 1 - Pi.single 1 1)) := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih, grading_single (by decide)]
    ext i
    · simp [linking_fin_four]
      ring
    · fin_cases i <;> simp
      ring

/-- The integer powers of `λ gr(ρ₂₃)`, whose boundaries are multiples of `[3] - [1]`. -/
private theorem lambda_mul_grading_one_three_zpow (z : ℤ) :
    ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ z =
      StrandGradingGroup.mk ((z : ℚ) / 2) (z • (Pi.single 3 1 - Pi.single 1 1)) := by
  rcases z with k | k
  · simpa using lambda_mul_grading_one_three_pow k
  · rw [zpow_negSucc, lambda_mul_grading_one_three_pow]
    ext i
    · simp [linking_fin_four]
      ring
    · fin_cases i <;> simp

/-- **The grading of a generator** of Maslov grading `M` and Alexander grading `A` is
`λ^(M - A) (λ gr(ρ₂₃))^(-A)`. -/
theorem generatorGrading_eq_lambda_zpow_mul_zpow (M A : ℤ) :
    generatorGrading M A = lambda ^ (M - A) *
      ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (-A) := by
  rw [lambda_mul_grading_one_three_zpow, lambda_zpow_mul]
  ext i
  · simp [generatorGrading]
    ring
  · fin_cases i <;> simp [generatorGrading]

-- The far end of the chain of a vertical arrow of length `k + 1`.
private theorem vert_identity (k : ℕ) (M A : ℤ) :
    (single (0 : Fin 4) 3 (by decide)).grading *
        ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k *
        (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹ * generatorGrading M A =
      lambda⁻¹ * generatorGrading (M - 1) (A - (k + 1)) := by
  rw [lambda_mul_grading_one_three_pow, grading_single (by decide), grading_single (by decide)]
  ext i
  · simp [generatorGrading, linking_fin_four]
    ring
  · fin_cases i <;> simp [generatorGrading] <;> ring

-- The far end of the chain of a horizontal arrow of length `k + 1`.
private theorem horiz_identity (k : ℕ) (M A : ℤ) :
    (lambda * (single (2 : Fin 4) 3 (by decide)).grading) *
        ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k *
        (lambda * (single (1 : Fin 4) 2 (by decide)).grading) *
        generatorGrading (M + 2 * (k + 1) - 1) (A + (k + 1)) =
      generatorGrading M A := by
  rw [lambda_mul_grading_one_three_pow, grading_single (by decide), grading_single (by decide)]
  ext i
  · simp [generatorGrading, linking_fin_four]
    ring
  · fin_cases i <;> simp [generatorGrading] <;> ring

-- The unstable chain closes up to the framing element below `2τ`.
private theorem neg_identity (k : ℕ) (n τ : ℤ) (h : (k : ℤ) + 1 = 2 * τ - n) :
    (lambda * (single (2 : Fin 4) 3 (by decide)).grading) *
        ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k *
        (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹ * generatorGrading 0 τ =
      generatorGrading (-2 * τ) (-τ) * framingGrading n := by
  rw [lambda_mul_grading_one_three_pow, grading_single (by decide), grading_single (by decide)]
  have h' : (k : ℚ) = 2 * τ - n - 1 := by exact_mod_cast (by omega : (k : ℤ) = 2 * τ - n - 1)
  ext i
  · simp [generatorGrading, framingGrading, linking_fin_four, h']
    ring
  · fin_cases i <;> simp [generatorGrading, framingGrading] <;> omega

-- The unstable chain closes up to the framing element above `2τ`.
private theorem pos_identity (k : ℕ) (n τ : ℤ) (h : (k : ℤ) + 1 = n - 2 * τ) :
    (lambda * (single (0 : Fin 4) 3 (by decide)).grading) *
        ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k *
        (lambda * (single (1 : Fin 4) 2 (by decide)).grading) *
        generatorGrading (-2 * τ) (-τ) * framingGrading n =
      generatorGrading 0 τ := by
  rw [lambda_mul_grading_one_three_pow, grading_single (by decide), grading_single (by decide)]
  have h' : (k : ℚ) = n - 2 * τ - 1 := by exact_mod_cast (by omega : (k : ℤ) = n - 2 * τ - 1)
  ext i
  · simp [generatorGrading, framingGrading, linking_fin_four, h']
    ring
  · fin_cases i <;> simp [generatorGrading, framingGrading] <;> omega

-- The arrow `ξ₀ → ρ₁₂ ⊗ η₀` at the framing `2τ` is homogeneous up to the framing element.
private theorem zero_identity (τ : ℤ) :
    (lambda : StrandGradingGroup (Fin 4)) * (single (0 : Fin 4) 2 (by decide)).grading *
        generatorGrading (-2 * τ) (-τ) * framingGrading (2 * τ) =
      generatorGrading 0 τ := by
  rw [grading_single (by decide)]
  ext i
  · simp [generatorGrading, framingGrading, linking_fin_four]
    ring
  · fin_cases i <;> simp [generatorGrading, framingGrading] <;> ring


/-- At the framing `-(n + 1)` the framing element is `gr(ρ₃) (λ gr(ρ₂₃))ⁿ gr(ρ₁)⁻¹`, whose fixed
points grade the solid-torus chain `torusChainTypeD n`
(`TauCeti.StrandsAlgebra.coeff_torusChainTypeD_mem_homogeneousMatrices`), the type `D` structure of
the unknot complement with this framing. -/
theorem framingGrading_neg_natCast_sub_one (n : ℕ) :
    framingGrading (-n - 1) = (single (2 : Fin 4) 3 (by decide)).grading *
      ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ n *
        (single (0 : Fin 4) 1 (by decide)).grading⁻¹ := by
  rw [lambda_mul_grading_one_three_pow, grading_single (by decide), grading_single (by decide)]
  ext i
  · simp [framingGrading, linking_fin_four]
    ring
  · fin_cases i <;> simp [framingGrading]
    ring

/-- At the framing `0` the framing element is `(λ gr(ρ₁₂))⁻¹`, whose fixed points are those of
`λ gr(ρ₁₂)`, which grade the type `D` structure `δ¹ x = ρ₁₂ ⊗ x`
(`TauCeti.StrandsAlgebra.coeff_torusRho₁₂TypeD_mem_homogeneousMatrices`) of the unknot complement
with this framing. -/
theorem framingGrading_zero :
    framingGrading 0 = (lambda * (single (0 : Fin 4) 2 (by decide)).grading)⁻¹ := by
  rw [grading_single (by decide)]
  ext i
  · simp [framingGrading, linking_fin_four]
    norm_num
  · fin_cases i <;> simp [framingGrading]

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G]
  (C : SimplifiedKnotComplex R G V H)
  {T : Type*} [MulAction (StrandGradingGroup (Fin 4)) T]

/-- **Maslov and Alexander gradings** of simplified arrow data, with the conventions of the knot
Floer complex `CFK⁻(K)`: gradings `(M, A)` of the vertically simplified basis `ξ` and `(M', A')` of
the horizontally simplified basis `η`. A vertical arrow `ξ s → ξ t` of length `ℓ` lowers `M` by
one and `A` by `ℓ`; a horizontal arrow `η s → η t` of length `ℓ`, a term `U^ℓ η t` of the
differential of `η s`, raises `A'` by `ℓ` and `M'` by `2ℓ - 1`. The element `ξ₀` has gradings
`(0, τ)` and `η₀` has gradings `(-2τ, -τ)`, and the change of basis only relates elements of the
same gradings. -/
structure Grading where
  /-- The Maslov grading of the vertically simplified basis `ξ`. -/
  maslov : G → ℤ
  /-- The Alexander grading of the vertically simplified basis `ξ`. -/
  alexander : G → ℤ
  /-- The Maslov grading of the horizontally simplified basis `η`. -/
  horizMaslov : G → ℤ
  /-- The Alexander grading of the horizontally simplified basis `η`. -/
  horizAlexander : G → ℤ
  /-- A vertical arrow lowers the Maslov grading by one. -/
  maslov_vertTarget (v : V) : maslov (C.vertTarget v) = maslov (C.vertSource v) - 1
  /-- A vertical arrow of length `ℓ` lowers the Alexander grading by `ℓ`. -/
  alexander_vertTarget (v : V) :
    alexander (C.vertTarget v) = alexander (C.vertSource v) - C.vertLength v
  /-- A horizontal arrow of length `ℓ` raises the Maslov grading by `2ℓ - 1`. -/
  horizMaslov_horizTarget (h : H) :
    horizMaslov (C.horizTarget h) = horizMaslov (C.horizSource h) + 2 * C.horizLength h - 1
  /-- A horizontal arrow of length `ℓ` raises the Alexander grading by `ℓ`. -/
  horizAlexander_horizTarget (h : H) :
    horizAlexander (C.horizTarget h) = horizAlexander (C.horizSource h) + C.horizLength h
  /-- The element `ξ₀` has Maslov grading `0`. -/
  maslov_vertUnpaired : maslov C.vertUnpaired = 0
  /-- The element `ξ₀` has Alexander grading `τ`. -/
  alexander_vertUnpaired : alexander C.vertUnpaired = C.tau
  /-- The element `η₀` has Maslov grading `-2τ`. -/
  horizMaslov_horizUnpaired : horizMaslov C.horizUnpaired = -2 * C.tau
  /-- The element `η₀` has Alexander grading `-τ`. -/
  horizAlexander_horizUnpaired : horizAlexander C.horizUnpaired = -C.tau
  /-- The change of basis only relates elements with the same gradings. -/
  basisChange_eq_zero (c b : G) :
    (horizMaslov c, horizAlexander c) ≠ (maslov b, alexander b) →
      (C.basisChange : Matrix G G R) c b = 0

namespace Grading

variable {C} (𝔤 : C.Grading)

/-- The inverse of the change of basis only relates elements with the same gradings. -/
theorem basisChange_inv_eq_zero (b c : G)
    (h : (𝔤.maslov b, 𝔤.alexander b) ≠ (𝔤.horizMaslov c, 𝔤.horizAlexander c)) :
    (↑C.basisChange⁻¹ : Matrix G G R) b c = 0 :=
  Matrix.units_inv_apply_eq_zero_of_apply_eq_zero 𝔤.basisChange_eq_zero h

/-- The grading of a generator of the type `D` structure with framing `n` in a `G`-set `T`, for
a base point `t`: `ξ a` has degree `gr(M a, A a) t`
(`TauCeti.SimplifiedKnotComplex.generatorGrading`), the chains of the arrows and the unstable chain
have the degrees forced by their arrows, starting from `ξ s`, `η s` and `ξ₀`. -/
def typeDGrading (n : ℤ) (t : T) : C.Gen n → T
  | .inl a => generatorGrading (𝔤.maslov a) (𝔤.alexander a) • t
  | .inr (.inl ⟨v, k⟩) =>
    (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (k : ℕ) * (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹) •
      generatorGrading (𝔤.maslov (C.vertSource v)) (𝔤.alexander (C.vertSource v)) • t
  | .inr (.inr (.inl ⟨h, k⟩)) =>
    ((((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (k : ℕ))⁻¹ * (lambda * (single (2 : Fin 4) 3 (by decide)).grading)⁻¹) •
      generatorGrading (𝔤.horizMaslov (C.horizSource h)) (𝔤.horizAlexander (C.horizSource h)) • t
  | .inr (.inr (.inr j)) =>
    (if n < 2 * C.tau then
      ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (j : ℕ) * (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹
    else
      (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (j : ℕ))⁻¹ * (lambda * (single (0 : Fin 4) 3 (by decide)).grading)⁻¹) •
      generatorGrading 0 C.tau • t

/-- The element `ξ a` has degree `gr(M a, A a) • t`. -/
@[simp]
theorem typeDGrading_inl (n : ℤ) (t : T) (a : G) :
    𝔤.typeDGrading n t (.inl a) = generatorGrading (𝔤.maslov a) (𝔤.alexander a) • t :=
  (rfl)

/-- The generator `κ_k` of the chain of a vertical arrow `ξ s → ξ t` has degree
`(λ gr(ρ₂₃))ᵏ (λ gr(ρ₁))⁻¹ gr(ξ s)`. -/
@[simp]
theorem typeDGrading_vertChain (n : ℤ) (t : T) (v : V) (k : Fin (C.vertLength v)) :
    𝔤.typeDGrading n t (.inr (.inl ⟨v, k⟩)) =
      (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
          (k : ℕ) * (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹) •
        generatorGrading (𝔤.maslov (C.vertSource v)) (𝔤.alexander (C.vertSource v)) • t :=
  (rfl)

/-- The generator `λ_k` of the chain of a horizontal arrow `η s → η t` has degree
`(λ gr(ρ₂₃))⁻ᵏ (λ gr(ρ₃))⁻¹ gr(η s)`. -/
@[simp]
theorem typeDGrading_horizChain (n : ℤ) (t : T) (h : H) (k : Fin (C.horizLength h)) :
    𝔤.typeDGrading n t (.inr (.inr (.inl ⟨h, k⟩))) =
      ((((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
          (k : ℕ))⁻¹ * (lambda * (single (2 : Fin 4) 3 (by decide)).grading)⁻¹) •
        generatorGrading (𝔤.horizMaslov (C.horizSource h)) (𝔤.horizAlexander (C.horizSource h)) •
          t :=
  (rfl)

/-- Below the framing `2τ`, the generator `μ_j` of the unstable chain has degree
`(λ gr(ρ₂₃))ʲ (λ gr(ρ₁))⁻¹ gr(ξ₀)`. -/
theorem typeDGrading_unstableChain_of_lt {n : ℤ} (hn : n < 2 * C.tau) (t : T)
    (j : Fin (n - 2 * C.tau).natAbs) :
    𝔤.typeDGrading n t (.inr (.inr (.inr j))) =
      (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
          (j : ℕ) * (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹) •
        generatorGrading 0 C.tau • t := by
  simp [typeDGrading, hn]

/-- From the framing `2τ` on, the generator `μ_j` of the unstable chain has degree
`(λ gr(ρ₂₃))⁻ʲ (λ gr(ρ₁₂₃))⁻¹ gr(ξ₀)`. -/
theorem typeDGrading_unstableChain_of_le {n : ℤ} (hn : 2 * C.tau ≤ n) (t : T)
    (j : Fin (n - 2 * C.tau).natAbs) :
    𝔤.typeDGrading n t (.inr (.inr (.inr j))) =
      ((((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
          (j : ℕ))⁻¹ * (lambda * (single (0 : Fin 4) 3 (by decide)).grading)⁻¹) •
        generatorGrading 0 C.tau • t := by
  simp [typeDGrading, not_lt.2 hn]

/-- The grading of `ξ₀`. -/
private theorem typeDGrading_vertUnpaired (n : ℤ) (t : T) :
    𝔤.typeDGrading n t (.inl C.vertUnpaired) = generatorGrading 0 C.tau • t := by
  rw [typeDGrading_inl, 𝔤.maslov_vertUnpaired, 𝔤.alexander_vertUnpaired]

/-- An element `ξ b` related by the change of basis to `η c` has the grading of `η c`. -/
private theorem generatorGrading_of_basisChange_ne_zero {c b : G}
    (hcb : (C.basisChange : Matrix G G R) c b ≠ 0) :
    generatorGrading (𝔤.maslov b) (𝔤.alexander b) =
      generatorGrading (𝔤.horizMaslov c) (𝔤.horizAlexander c) := by
  obtain ⟨hM, hA⟩ := Prod.ext_iff.1 (not_imp_comm.1 (𝔤.basisChange_eq_zero c b) hcb)
  dsimp only at hM hA
  rw [← hM, ← hA]

/-- An element `ξ b` related by the inverse change of basis to `η c` has the grading of `η c`. -/
private theorem generatorGrading_of_basisChange_inv_ne_zero {b c : G}
    (hbc : (↑C.basisChange⁻¹ : Matrix G G R) b c ≠ 0) :
    generatorGrading (𝔤.maslov b) (𝔤.alexander b) =
      generatorGrading (𝔤.horizMaslov c) (𝔤.horizAlexander c) := by
  obtain ⟨hM, hA⟩ := Prod.ext_iff.1 (not_imp_comm.1 (𝔤.basisChange_inv_eq_zero b c) hbc)
  dsimp only at hM hA
  rw [hM, hA]

/-- **The grading recovers the Maslov and Alexander gradings.** In a `G`-set in which the stabilizer
of the base point `t` lies in the subgroup generated by the framing element, as for the cosets of
that subgroup, the degrees of two generators `ξ a` and `ξ b` of the knot complex differ by `λᵏ`
exactly when their Alexander gradings agree and their Maslov gradings differ by `k`. -/
theorem lambda_zpow_smul_typeDGrading_inl_eq_iff {n : ℤ} {t : T}
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers (framingGrading n)) (a b : G) (k : ℤ) :
    (lambda ^ k : StrandGradingGroup (Fin 4)) • 𝔤.typeDGrading n t (.inl b) =
        𝔤.typeDGrading n t (.inl a) ↔
      𝔤.maslov a = 𝔤.maslov b + k ∧ 𝔤.alexander a = 𝔤.alexander b := by
  rw [typeDGrading_inl, typeDGrading_inl, smul_smul, lambda_zpow_mul_generatorGrading]
  refine ⟨fun h ↦ ?_, fun ⟨hM, hA⟩ ↦ by rw [hM, hA]⟩
  -- `gr(ξ a)⁻¹ λᵏ gr(ξ b)` fixes `t`, so it is a power of the framing element; comparing the
  -- boundaries at the point `0`, where only the framing element has a nonzero coefficient, it is
  -- trivial.
  have hmem : (generatorGrading (𝔤.maslov a) (𝔤.alexander a))⁻¹ *
      generatorGrading (𝔤.maslov b + k) (𝔤.alexander b) ∈
        MulAction.stabilizer (StrandGradingGroup (Fin 4)) t := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (ht hmem)
  have h0 : j = 0 := by
    simpa using congrFun (congrArg StrandGradingGroup.boundary hj) 0
  rw [h0, zpow_zero, eq_comm, inv_mul_eq_one] at hj
  exact generatorGrading_inj.1 hj

section TypeD

variable [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]

variable {n : ℤ} {t : T}

/-- The coefficient from `x` to `y` is homogeneous of degree `λ⁻¹` for `typeDGrading n t`. -/
private abbrev CoeffMem (n : ℤ) (t : T) (x y : C.Gen n) : Prop :=
  (C.typeD n).coeff x y ∈ ⨆ g : {g : StrandGradingGroup (Fin 4) //
      g • 𝔤.typeDGrading n t y = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • 𝔤.typeDGrading n t x},
    matchedSummandGradedPart R genusOne.pair 1 g.val

/-- The arrow `ξ₀ → ρ₁₂ ⊗ η₀` at the framing `2τ`. -/
private theorem coeffMem_inl_inl (ht : framingGrading n • t = t) (a b : G) :
    𝔤.CoeffMem n t (.inl a) (.inl b) := by
  rw [CoeffMem, typeD_coeff_inl_inl]
  split_ifs with hab
  · obtain ⟨hn, rfl⟩ := hab
    refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
    rw [typeDGrading_vertUnpaired, typeDGrading_inl, 𝔤.generatorGrading_of_basisChange_ne_zero hP,
      𝔤.horizMaslov_horizUnpaired, 𝔤.horizAlexander_horizUnpaired]
    conv_lhs => rw [← ht]
    simp only [smul_smul]
    congr 1
    rw [hn, ← zero_identity C.tau]
    group
  · exact zero_mem _

/-- The arrows `ξ s → ρ₁ ⊗ κ₀` and `ξ t → ρ₁₂₃ ⊗ κ_{ℓ-1}` into the chain of a vertical arrow. -/
private theorem coeffMem_inl_vertChain (a : G) (v : V) (k : Fin (C.vertLength v)) :
    𝔤.CoeffMem n t (.inl a) (.inr (.inl ⟨v, k⟩)) := by
  rw [CoeffMem, typeD_coeff_inl_vertChain]
  refine add_mem ?_ ?_ <;> split_ifs with hab
  · obtain ⟨rfl, hk⟩ := hab
    refine oneStrandChord_mem_iSup R _ ?_
    simp only [typeDGrading_vertChain, typeDGrading_inl, hk, pow_zero, one_mul, smul_smul]
    congr 1
    group
  · exact zero_mem _
  · obtain ⟨rfl, hk⟩ := hab
    refine oneStrandChord_mem_iSup R _ ?_
    simp only [typeDGrading_vertChain, typeDGrading_inl, smul_smul]
    rw [𝔤.maslov_vertTarget, 𝔤.alexander_vertTarget]
    congr 1
    have hℓ : (C.vertLength v : ℤ) = (k : ℕ) + 1 := by omega
    rw [hℓ, ← vert_identity]
    group
  · exact zero_mem _

/-- The arrow `ξ a → ρ₃ ⊗ λ₀` into the chain of a horizontal arrow `η s → η t`, for `ξ a` related
to `η s` by the inverse change of basis. -/
private theorem coeffMem_inl_horizChain (a : G) (h : H) (k : Fin (C.horizLength h)) :
    𝔤.CoeffMem n t (.inl a) (.inr (.inr (.inl ⟨h, k⟩))) := by
  rw [CoeffMem, typeD_coeff_inl_horizChain]
  split_ifs with hk
  · refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
    simp only [typeDGrading_horizChain, typeDGrading_inl, hk, pow_zero, inv_one, one_mul,
      smul_smul, 𝔤.generatorGrading_of_basisChange_inv_ne_zero hP]
    congr 1
    group
  · exact zero_mem _

/-- The arrows `ξ₀ → ρ₁ ⊗ μ₀` and `η₀ → ρ₃ ⊗ μ_{m-1}` into the unstable chain below `2τ`, and
`ξ₀ → ρ₁₂₃ ⊗ μ₀` above. -/
private theorem coeffMem_inl_unstableChain (ht : framingGrading n • t = t) (a : G)
    (j' : Fin (n - 2 * C.tau).natAbs) :
    𝔤.CoeffMem n t (.inl a) (.inr (.inr (.inr j'))) := by
  rw [CoeffMem, typeD_coeff_inl_unstableChain]
  refine add_mem (add_mem ?_ ?_) ?_ <;> split_ifs with hab
  · obtain ⟨hn, rfl, hj⟩ := hab
    refine oneStrandChord_mem_iSup R _ ?_
    rw [typeDGrading_unstableChain_of_lt _ hn, typeDGrading_vertUnpaired, hj, pow_zero,
      one_mul, smul_smul]
    congr 1
    group
  · exact zero_mem _
  · obtain ⟨hn, hj⟩ := hab
    refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
    rw [typeDGrading_unstableChain_of_lt _ hn, typeDGrading_inl,
      𝔤.generatorGrading_of_basisChange_inv_ne_zero hP, 𝔤.horizMaslov_horizUnpaired,
      𝔤.horizAlexander_horizUnpaired]
    conv_rhs => rw [← ht]
    simp only [smul_smul]
    congr 1
    rw [← mul_assoc, ← neg_identity j' n C.tau (by omega)]
    group
  · exact zero_mem _
  · obtain ⟨hn, rfl, hj⟩ := hab
    refine oneStrandChord_mem_iSup R _ ?_
    rw [typeDGrading_unstableChain_of_le _ hn.le, typeDGrading_vertUnpaired, hj, pow_zero,
      inv_one, one_mul, smul_smul]
    congr 1
    group
  · exact zero_mem _

/-- The arrows out of the chain of a vertical arrow, `κ_{k+1} → ρ₂₃ ⊗ κ_k`. -/
private theorem coeffMem_vertChain (v : V) (k : Fin (C.vertLength v)) (y : C.Gen n) :
    𝔤.CoeffMem n t (.inr (.inl ⟨v, k⟩)) y := by
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;> rw [CoeffMem]
  · simp
  · rw [typeD_coeff_vertChain_vertChain]
    split_ifs with hvk
    · obtain ⟨rfl, hk⟩ := hvk
      refine oneStrandChord_mem_iSup R _ ?_
      rw [typeDGrading_vertChain, typeDGrading_vertChain, hk, pow_succ']
      simp only [smul_smul, mul_assoc, inv_mul_cancel_left]
    · exact zero_mem _
  all_goals simp

/-- The arrows out of the chain of a horizontal arrow: `λ_k → ρ₂₃ ⊗ λ_{k+1}`, and
`λ_{ℓ-1} → ρ₂ ⊗ η t`, for `ξ b` related to `η t` by the change of basis. -/
private theorem coeffMem_horizChain (h : H) (k : Fin (C.horizLength h)) (y : C.Gen n) :
    𝔤.CoeffMem n t (.inr (.inr (.inl ⟨h, k⟩))) y := by
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;> rw [CoeffMem]
  · rw [typeD_coeff_horizChain_inl]
    split_ifs with hk
    · refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
      have hℓ : (C.horizLength h : ℤ) = (k : ℕ) + 1 := by omega
      rw [typeDGrading_horizChain, typeDGrading_inl, 𝔤.generatorGrading_of_basisChange_ne_zero hP,
        𝔤.horizMaslov_horizTarget, 𝔤.horizAlexander_horizTarget, hℓ, smul_smul, smul_smul,
        smul_smul]
      congr 1
      rw [← horiz_identity k (𝔤.horizMaslov (C.horizSource h))
        (𝔤.horizAlexander (C.horizSource h))]
      group
    · exact zero_mem _
  · simp
  · rw [typeD_coeff_horizChain_horizChain]
    split_ifs with hhk
    · obtain ⟨rfl, hk⟩ := hhk
      refine oneStrandChord_mem_iSup R _ ?_
      rw [typeDGrading_horizChain, typeDGrading_horizChain, hk, pow_succ]
      simp only [smul_smul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    · exact zero_mem _
  · simp

/-- The arrows out of the unstable chain: `μ_{j+1} → ρ₂₃ ⊗ μ_j` below `2τ`, and
`μ_j → ρ₂₃ ⊗ μ_{j+1}` and `μ_{m-1} → ρ₂ ⊗ η₀` above. -/
private theorem coeffMem_unstableChain (ht : framingGrading n • t = t)
    (j : Fin (n - 2 * C.tau).natAbs) (y : C.Gen n) :
    𝔤.CoeffMem n t (.inr (.inr (.inr j))) y := by
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;> rw [CoeffMem]
  · rw [typeD_coeff_unstableChain_inl]
    split_ifs with hj
    · obtain ⟨hn, hj⟩ := hj
      refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
      rw [typeDGrading_unstableChain_of_le _ hn.le, typeDGrading_inl,
        𝔤.generatorGrading_of_basisChange_ne_zero hP, 𝔤.horizMaslov_horizUnpaired,
        𝔤.horizAlexander_horizUnpaired]
      conv_lhs => rw [← ht]
      simp only [smul_smul]
      congr 1
      rw [← pos_identity j n C.tau (by omega)]
      group
    · exact zero_mem _
  · simp
  · simp
  · rw [typeD_coeff_unstableChain_unstableChain]
    split_ifs with hjj
    · refine oneStrandChord_mem_iSup R _ ?_
      rcases hjj with ⟨hn, hj⟩ | ⟨hn, hj⟩
      · rw [typeDGrading_unstableChain_of_lt _ hn, typeDGrading_unstableChain_of_lt _ hn, hj,
          pow_succ']
        simp only [smul_smul, mul_assoc, inv_mul_cancel_left]
      · rw [typeDGrading_unstableChain_of_le _ hn.le, typeDGrading_unstableChain_of_le _ hn.le,
          hj, pow_succ]
        simp only [smul_smul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    · exact zero_mem _

/-- **The type `D` structure of a knot complement is graded.** For gradings of the arrow data and
a base point `t` fixed by the framing element `P_n`, the type `D` structure with framing `n` is
graded by `typeDGrading n t`: its coefficients are homogeneous of degree `λ⁻¹`. -/
theorem coeff_typeD_mem_homogeneousMatrices (n : ℤ) {t : T} (ht : framingGrading n • t = t) :
    (C.typeD n).coeff ∈ homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1)
      (𝔤.typeDGrading n t) (𝔤.typeDGrading n t) lambda⁻¹ := by
  refine mem_homogeneousMatrices_iff.2 fun x y ↦ ?_
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j
  · rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
    · exact 𝔤.coeffMem_inl_inl ht a b
    · exact 𝔤.coeffMem_inl_vertChain a v' k'
    · exact 𝔤.coeffMem_inl_horizChain a h' k'
    · exact 𝔤.coeffMem_inl_unstableChain ht a j'
  · exact 𝔤.coeffMem_vertChain v k y
  · exact 𝔤.coeffMem_horizChain h k y
  · exact 𝔤.coeffMem_unstableChain ht j y

end TypeD

end Grading

/-! ### Examples -/

variable (R) in
/-- The gradings of the knot Floer complex of the unknot: its single generator has Maslov and
Alexander gradings `0`. -/
def unknotGrading : (unknot R).Grading where
  maslov _ := 0
  alexander _ := 0
  horizMaslov _ := 0
  horizAlexander _ := 0
  maslov_vertTarget v := v.elim
  alexander_vertTarget v := v.elim
  horizMaslov_horizTarget h := h.elim
  horizAlexander_horizTarget h := h.elim
  maslov_vertUnpaired := rfl
  alexander_vertUnpaired := by simp
  horizMaslov_horizUnpaired := by simp
  horizAlexander_horizUnpaired := by simp
  basisChange_eq_zero c b h := absurd rfl h

/-- The generator of the unknot has Maslov grading `0`. -/
@[simp]
theorem unknotGrading_maslov (u : Unit) : (unknotGrading R).maslov u = 0 :=
  (rfl)

/-- The generator of the unknot has Alexander grading `0`. -/
@[simp]
theorem unknotGrading_alexander (u : Unit) : (unknotGrading R).alexander u = 0 :=
  (rfl)

/-- The generator of the unknot has horizontal Maslov grading `0`. -/
@[simp]
theorem unknotGrading_horizMaslov (u : Unit) : (unknotGrading R).horizMaslov u = 0 :=
  (rfl)

/-- The generator of the unknot has horizontal Alexander grading `0`. -/
@[simp]
theorem unknotGrading_horizAlexander (u : Unit) : (unknotGrading R).horizAlexander u = 0 :=
  (rfl)

section Staircase

variable {m : ℕ} (s : Fin m → ℕ+)

/-- The Maslov grading of `x_j` in the staircase: `-2 (s₀ + ⋯ + s_{i-1})` for `j = 2i`, and
`-2 (s₀ + ⋯ + sᵢ) + 1` for `j = 2i + 1`. -/
private def staircaseMaslov (j : ℕ) : ℤ :=
  -2 * prefixSum ((j + 1) / 2) (fun l ↦ ((s l : ℕ) : ℤ)) + (j % 2 : ℕ)

/-- The Alexander grading of `x_j` in the staircase: `g` minus the lengths of the horizontal steps
`s₀, …, s_{⌈j/2⌉-1}` and of the vertical steps `s_{m-1}, …, s_{m-⌊j/2⌋}` before it, for
`g = s₀ + ⋯ + s_{m-1}`. -/
private def staircaseAlexander (j : ℕ) : ℤ :=
  ∑ i, ((s i : ℕ) : ℤ) - prefixSum ((j + 1) / 2) (fun l ↦ ((s l : ℕ) : ℤ)) -
    prefixSum (j / 2) (fun l ↦ ((s l.rev : ℕ) : ℤ))

/-- The Maslov grading of `x_{2i}` in the staircase. -/
private theorem staircaseMaslov_two_mul (i : ℕ) :
    staircaseMaslov s (2 * i) = -2 * prefixSum i (fun l ↦ ((s l : ℕ) : ℤ)) := by
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [staircaseMaslov, hdiv]

/-- The Maslov grading of `x_{2i+1}` in the staircase. -/
private theorem staircaseMaslov_two_mul_add_one (i : ℕ) :
    staircaseMaslov s (2 * i + 1) = -2 * prefixSum (i + 1) (fun l ↦ ((s l : ℕ) : ℤ)) + 1 := by
  have hdiv : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  rw [staircaseMaslov, hdiv, hmod, Nat.cast_one]

/-- The Alexander grading of `x_{2i}` in the staircase. -/
private theorem staircaseAlexander_two_mul (i : ℕ) :
    staircaseAlexander s (2 * i) = ∑ k, ((s k : ℕ) : ℤ) -
      prefixSum i (fun l ↦ ((s l : ℕ) : ℤ)) - prefixSum i (fun l ↦ ((s l.rev : ℕ) : ℤ)) := by
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [staircaseAlexander, hdiv]

/-- The Alexander grading of `x_{2i+1}` in the staircase. -/
private theorem staircaseAlexander_two_mul_add_one (i : ℕ) :
    staircaseAlexander s (2 * i + 1) = ∑ k, ((s k : ℕ) : ℤ) -
      prefixSum (i + 1) (fun l ↦ ((s l : ℕ) : ℤ)) - prefixSum i (fun l ↦ ((s l.rev : ℕ) : ℤ)) := by
  have hdiv₁ : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  have hdiv₂ : (2 * i + 1) / 2 = i := by omega
  rw [staircaseAlexander, hdiv₁, hdiv₂]

variable (R) in
/-- **The gradings of a staircase**: `x₀` has gradings `(0, g)`, each horizontal step
`x_{2i+1} → x_{2i}` of length `sᵢ` and each vertical step `x_{2i+1} → x_{2i+2}` of length
`s_{m-1-i}` change them as for a knot Floer complex, and `x_{2m}` has gradings `(-2g, -g)`, for
`g = s₀ + ⋯ + s_{m-1}`. For the step lengths of an L-space knot these are the gradings of its knot
Floer complex. -/
def staircaseGrading : (staircase R s).Grading where
  maslov j := staircaseMaslov s j
  alexander j := staircaseAlexander s j
  horizMaslov j := staircaseMaslov s j
  horizAlexander j := staircaseAlexander s j
  maslov_vertTarget i := by
    simp only [val_staircase_vertTarget, val_staircase_vertSource, ← mul_add_one,
      staircaseMaslov_two_mul, staircaseMaslov_two_mul_add_one]
    ring
  alexander_vertTarget i := by
    simp only [val_staircase_vertTarget, val_staircase_vertSource, staircase_vertLength,
      ← mul_add_one, staircaseAlexander_two_mul, staircaseAlexander_two_mul_add_one,
      prefixSum_succ i.isLt, Fin.eta]
    ring
  horizMaslov_horizTarget i := by
    simp only [val_staircase_horizTarget, val_staircase_horizSource, staircase_horizLength,
      staircaseMaslov_two_mul, staircaseMaslov_two_mul_add_one, prefixSum_succ i.isLt, Fin.eta]
    ring
  horizAlexander_horizTarget i := by
    simp only [val_staircase_horizTarget, val_staircase_horizSource, staircase_horizLength,
      staircaseAlexander_two_mul, staircaseAlexander_two_mul_add_one, prefixSum_succ i.isLt,
      Fin.eta]
    ring
  maslov_vertUnpaired := by simp [staircaseMaslov]
  alexander_vertUnpaired := by simp [staircaseAlexander]
  horizMaslov_horizUnpaired := by
    simp [staircase_horizUnpaired, staircaseMaslov_two_mul, prefixSum_of_le le_rfl]
  horizAlexander_horizUnpaired := by
    have hrev : ∑ l : Fin m, ((s l.rev : ℕ) : ℤ) = ∑ l, ((s l : ℕ) : ℤ) :=
      Equiv.sum_comp Fin.revPerm fun l ↦ ((s l : ℕ) : ℤ)
    simp only [staircase_horizUnpaired, Fin.val_last, staircase_tau, staircaseAlexander_two_mul,
      prefixSum_of_le le_rfl, hrev]
    ring
  basisChange_eq_zero c b h := by
    rw [staircase_basisChange, Units.val_one]
    exact Matrix.one_apply_ne fun hcb ↦ h (hcb ▸ rfl)

/-- The Maslov grading of `x_{2i}` in a staircase is `-2 (s₀ + ⋯ + s_{i-1})`. -/
@[simp]
theorem staircaseGrading_maslov_two_mul (i : ℕ) (hi : 2 * i < 2 * m + 1) :
    (staircaseGrading R s).maslov ⟨2 * i, hi⟩ =
      -2 * ∑ l : Fin m with Fin.val l < i, ((s l : ℕ) : ℤ) :=
  (staircaseMaslov_two_mul s i).trans (by rw [prefixSum_def])

/-- The Maslov grading of `x_{2i+1}` in a staircase is `-2 (s₀ + ⋯ + s_{i-1}) - (2sᵢ - 1)`. -/
@[simp]
theorem staircaseGrading_maslov_two_mul_add_one (i : ℕ) (hi : 2 * i + 1 < 2 * m + 1) :
    (staircaseGrading R s).maslov ⟨2 * i + 1, hi⟩ =
      -2 * ∑ l : Fin m with Fin.val l < i, ((s l : ℕ) : ℤ) -
        (2 * ((s ⟨i, by omega⟩ : ℕ) : ℤ) - 1) :=
  (staircaseMaslov_two_mul_add_one s i).trans
    (by rw [prefixSum_succ (by omega), prefixSum_def]; ring)

/-- The Alexander grading of `x_{2i}` in a staircase is `g` minus the lengths of the `i` horizontal
steps `s₀, …, s_{i-1}` and of the `i` vertical steps `s_{m-1}, …, s_{m-i}` before it, for
`g = s₀ + ⋯ + s_{m-1}`. -/
@[simp]
theorem staircaseGrading_alexander_two_mul (i : ℕ) (hi : 2 * i < 2 * m + 1) :
    (staircaseGrading R s).alexander ⟨2 * i, hi⟩ =
      ∑ k, ((s k : ℕ) : ℤ) -
        ∑ l : Fin m with Fin.val l < i, (((s l : ℕ) : ℤ) + ((s l.rev : ℕ) : ℤ)) :=
  (staircaseAlexander_two_mul s i).trans
    (by rw [Finset.sum_add_distrib, prefixSum_def, prefixSum_def]; ring)

/-- The Alexander grading of `x_{2i+1}` in a staircase is that of `x_{2i}` minus `sᵢ`. -/
@[simp]
theorem staircaseGrading_alexander_two_mul_add_one (i : ℕ) (hi : 2 * i + 1 < 2 * m + 1) :
    (staircaseGrading R s).alexander ⟨2 * i + 1, hi⟩ =
      ∑ k, ((s k : ℕ) : ℤ) -
        ∑ l : Fin m with Fin.val l < i, (((s l : ℕ) : ℤ) + ((s l.rev : ℕ) : ℤ)) -
          ((s ⟨i, by omega⟩ : ℕ) : ℤ) :=
  (staircaseAlexander_two_mul_add_one s i).trans (by
    rw [prefixSum_succ (by omega), Finset.sum_add_distrib, prefixSum_def, prefixSum_def]; ring)

/-- The horizontally simplified basis of a staircase is the vertically simplified one, with the
same Maslov gradings. -/
@[simp]
theorem staircaseGrading_horizMaslov (j : Fin (2 * m + 1)) :
    (staircaseGrading R s).horizMaslov j = (staircaseGrading R s).maslov j :=
  (rfl)

/-- The horizontally simplified basis of a staircase is the vertically simplified one, with the
same Alexander gradings. -/
@[simp]
theorem staircaseGrading_horizAlexander (j : Fin (2 * m + 1)) :
    (staircaseGrading R s).horizAlexander j = (staircaseGrading R s).alexander j :=
  (rfl)

end Staircase

end SimplifiedKnotComplex

end TauCeti
