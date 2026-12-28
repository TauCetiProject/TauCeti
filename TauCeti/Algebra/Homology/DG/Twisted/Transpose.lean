/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Opposite
public import TauCeti.Algebra.Homology.DG.Twisted.Complex
public import TauCeti.Algebra.Homology.DG.Twisted.Map
public import TauCeti.Algebra.Homology.DG.Module.Opposite

/-!
# Transposes of twisting, continuation and parametrized cocycles

Let `m` be a twisting cocycle on the generators `P`, graded by `ind`, with values in a
differential graded algebra `(A, d)`. Its **transpose** `mᵀ`
(`TauCeti.TwistingCocycle.transpose`) is the matrix

`mᵀ y x = -(-1) ^ (k choose 2) • op (m x y)`,  `k = ind x - ind y`,

with values in the Koszul-signed graded opposite `Aᵒᵖ` of `A`
(`TauCeti.GradedOpposite`), on the same generators graded by `-ind`. It is again a twisting
cocycle: the degree of `op (m x y)` is that of `m x y`, which is the degree the reversed grading
asks of the entry `mᵀ y x`, and the matrix is one-sided for `-ind` because `m` is for `ind`.
The twisting equation for `mᵀ y x` is that of `m x y` read in `Aᵒᵖ`, in which
`op (m z y) * op (m x z)` is `op (m x z * m z y)` up to the Koszul sign of the two degrees. The
sign `-(-1) ^ (k choose 2)` is what makes the signs of the two twisting equations agree: since
`(a + b choose 2) = (a choose 2) + (b choose 2) + a * b`, it absorbs the Koszul sign and turns the
sign `(-1) ^ (ind x - ind z)` of the twisting equation of `m` into the sign
`(-1) ^ (ind z - ind y)` of that of `mᵀ`. Without it, the summands through `z` of the two sides
would differ by `(-1) ^ (1 + a * b)` for `a = ind x - ind z` and `b = ind z - ind y`.

A differential graded left module `M` over `A` is a differential graded right module over `Aᵒᵖ`
(`TauCeti.IsDGLeftModule.gradedOppositeRight`), so the twisted differential of `mᵀ`
(`TauCeti.twistedDifferential`) acts on `P → M`, with the generator `y` in degree `ind y`. On a
homogeneous elementary tensor `α ⊗ y`, with `α` of degree `q`, it is

`δ (α ⊗ y) = d α ⊗ y - Σ_x (-1) ^ ((k choose 2) + q * k) • (m x y • α) ⊗ x`,  `k = ind x - ind y`

(`TauCeti.TwistingCocycle.twistedDifferential_transpose_single_apply`): the entries of `m` act on
the left, and the differential runs against the arrows of `m`, from `y` to every `x` whose
coefficient `m x y` is nonzero, raising the index. This is the cochain complex of `m` with
coefficients in a left module. In Morse theory, where `m x y` is the evaluation of the space of
trajectories from `x` down to `y`, it is the Morse coboundary with differential graded
coefficients, the cochain side of Poincaré duality; for coefficients in degree zero it is the
transpose of the Morse boundary, up to the signs above.

The matrix `-mᵀ` also appears, with values in `A` itself, as the twisting matrix
`TauCeti.TwistingCocycle.twistMatrix` of a one-sided twisted object over the one-object
differential graded category of `A`, whose composition is the Koszul-signed opposite product. The
transpose here is instead a twisting cocycle in its own right, so the twisted complexes and their
API apply to it.

Transposition is natural in the algebra (`TauCeti.TwistingCocycle.transpose_map`): it commutes
with the image of a twisting cocycle under a morphism of differential graded algebras and the
induced morphism of graded opposites.

Continuation cocycles and their homotopies transpose as well, against their direction. For a
continuation cocycle `ν : mP → mQ` (`TauCeti.ContinuationCocycle`) the matrix

`νᵀ y x = (-1) ^ (k choose 2) • op (ν x y)`,  `k = ind x - indQ y`,

is a continuation cocycle `mQᵀ → mPᵀ` (`TauCeti.ContinuationCocycle.transpose`), and for a
parametrized cocycle `η` from `ν₀` to `ν₁` (`TauCeti.ParametrizedCocycle`) the matrix with the same
sign is a parametrized cocycle from `ν₀ᵀ` to `ν₁ᵀ` (`TauCeti.ParametrizedCocycle.transpose`). The
sign carries no extra `-1`, unlike that of `mᵀ`: a twisting cocycle raises the twisted degree by
one, a continuation cocycle preserves it, and a parametrized cocycle lowers it by one, and with the
same quadratic sign `(-1) ^ (k choose 2)` the three equations transpose to the equations of the
same kind. Transposition fixes the Kronecker cocycles and reverses composition,
`(ν₁ ν₂)ᵀ = ν₂ᵀ ν₁ᵀ` (`TauCeti.ContinuationCocycle.transpose_refl`,
`TauCeti.ContinuationCocycle.transpose_comp`), commutes with reversing and composing
parametrized cocycles, and exchanges composing them on the right and on the left with continuation
cocycles.

With coefficients in a left module, the continuation map of `νᵀ` sends `α ⊗ y`, with `α` of
degree `q`, to `Σ_x (-1) ^ ((k choose 2) + q * k) • (ν x y • α) ⊗ x`
(`TauCeti.ContinuationCocycle.continuationMap_transpose_single_apply`), and the homotopy map of
`ηᵀ` has the same form (`TauCeti.ParametrizedCocycle.homotopyMap_transpose_single_apply`). This is
the cochain side of the functoriality of twisted complexes: where the continuation map of a
direct map `f : X → Y` of Morse complexes is the pushforward `f_*` on homology with differential
graded coefficients, the continuation map of its transpose is the pullback `f^*` on the cochains
with coefficients in a left module. This cochain pullback is the one from which the Umkehr map
`f_! = D_X ∘ f^* ∘ D_Y⁻¹` of Barraud–Damian–Humilière–Oancea is built through Poincaré duality.
Since `η` transposes to a parametrized cocycle, homotopic continuation cocycles have chain
homotopic transposed continuation maps
(`TauCeti.ParametrizedCocycle.homotopyMap_twistedDifferential` applied to `ηᵀ`).

## Main definitions

* `TauCeti.TwistingCocycle.transpose`: the transpose `mᵀ` over the graded opposite, on the
  reversed grading.
* `TauCeti.TwistingCocycle.IsTranspose`: a twisting cocycle is the transpose of another one, read
  through a map of the algebras into another algebra, such as a reversal of loops.
* `TauCeti.ContinuationCocycle.transpose`: the transpose `νᵀ : mQᵀ → mPᵀ` of a continuation
  cocycle `ν : mP → mQ`.
* `TauCeti.ParametrizedCocycle.transpose`: the transpose of a parametrized cocycle, between the
  transposed continuation cocycles.

## Main results

* `TauCeti.TwistingCocycle.transpose_m`: the entries of the transpose.
* `TauCeti.TwistingCocycle.unop_unop_transpose_transpose_m`: transposing twice returns the original
  entries.
* `TauCeti.TwistingCocycle.transpose_map`: transposition commutes with morphisms of differential
  graded algebras.
* `TauCeti.TwistingCocycle.isTranspose_transpose`, `TauCeti.TwistingCocycle.IsTranspose.map`:
  the transpose `mᵀ` is a transpose through `op`, and being a transpose is natural in the target
  algebra.
* `TauCeti.TwistingCocycle.twistedDifferential_transpose_single_apply`: the twisted differential of
  the transpose with coefficients in a left module, on homogeneous elementary tensors.
* `TauCeti.ContinuationCocycle.transpose_refl`, `TauCeti.ContinuationCocycle.transpose_ofEq`,
  `TauCeti.ContinuationCocycle.transpose_comp`: transposition fixes the Kronecker cocycles, also
  between equal twisting cocycles, and reverses composition.
* `TauCeti.ContinuationCocycle.unop_unop_transpose_transpose_ν`,
  `TauCeti.ParametrizedCocycle.unop_unop_transpose_transpose_h`: transposing a continuation or
  parametrized cocycle twice returns the original entries.
* `TauCeti.ContinuationCocycle.transpose_map_ν`, `TauCeti.ParametrizedCocycle.transpose_map_h`:
  transposition of continuation and parametrized cocycles commutes with morphisms of differential
  graded algebras.
* `TauCeti.ParametrizedCocycle.transpose_symm`, `TauCeti.ParametrizedCocycle.transpose_trans`:
  transposition commutes with reversing and composing parametrized cocycles.
* `TauCeti.ParametrizedCocycle.transpose_compRight_h`,
  `TauCeti.ParametrizedCocycle.transpose_compLeft_h`: transposition exchanges composing a
  parametrized cocycle on the right and on the left with a continuation cocycle.
* `TauCeti.ContinuationCocycle.continuationMap_transpose_single_apply`,
  `TauCeti.ParametrizedCocycle.homotopyMap_transpose_single_apply`: the continuation and homotopy
  maps of transposes with coefficients in a left module, on homogeneous elementary tensors.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.1, for the graded
  opposite.
-/

public section

namespace TauCeti

universe uR uA uB uP uQ uS uT uM

section TransposeEntry

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ}

/-- **The transpose of a product.** For an entry `a` from `i` to `j` and an entry `b` from `j` to
`k`, of degrees `j - i + c` and `k - j + e`, the transpose sign of `i - k` times `op (a * b)` is the
product of the transposed factors in reverse order, up to `(-1) ^ (c e + c (j - k) + e (i - j))`.
Since `(u + v choose 2) = (u choose 2) + (v choose 2) + u v`, the transpose signs absorb the Koszul
sign of `op b * op a`, up to the degree offsets `c` and `e`. -/
private theorem transposeSign_smul_op_mul [GradedAlgebra G.piece] {i j k c e : ℤ} {a b : A}
    (ha : a ∈ G.piece (j - i + c)) (hb : b ∈ G.piece (k - j + e)) :
    (quadraticExponent (i - k)).negOnePow • op G (a * b) =
      (c * e + c * (j - k) + e * (i - j)).negOnePow •
        ((quadraticExponent (j - k)).negOnePow • op G b *
          (quadraticExponent (i - j)).negOnePow • op G a) := by
  rw [smul_mul_smul_comm, op_mul G hb ha, smul_smul, smul_smul,
    show i - k = (i - j) + (j - k) by ring, quadraticExponent_add]
  congr 1
  simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-(c * e), by ring⟩

end TransposeEntry

namespace TwistingCocycle

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A}
  {P : Type uP} [Fintype P] {ind : P → ℤ}

/-- **The transpose of a twisting cocycle.** For a twisting cocycle `m` on `P` graded by `ind`,
with values in `A`, the matrix `mᵀ y x = -(-1) ^ ((ind x - ind y) choose 2) • op (m x y)`, with
values in the Koszul-signed graded opposite of `A` and its unchanged differential, is a twisting
cocycle on `P` graded by `-ind`. -/
noncomputable def transpose (m : TwistingCocycle G.piece d P ind) :
    TwistingCocycle (grading G).piece (GradedOpposite.differential G d) P (fun x ↦ -ind x) where
  m y x := -((quadraticExponent (ind x - ind y)).negOnePow • op G (m.m x y))
  mem_graded y x := neg_mem (by
    convert units_smul_op_mem_piece G _ (m.mem_graded x y) using 2
    ring)
  twisting y x := by
    -- Expand the left side by the twisting equation of `m x y`, read through `op`.
    rw [map_neg, LinearMapClass.map_smul_of_tower, differential_op, m.twisting x y, op_sum,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    -- The summand through `z`, from `m x z * m z y`.
    rw [op_units_smul, smul_comm _ (ind x - ind z).negOnePow,
      transposeSign_smul_op_mul (c := 1) (e := 1) (m.mem_graded x z) (m.mem_graded z y),
      neg_mul_neg, smul_smul, ← Int.negOnePow_add, ← Units.neg_smul, ← Int.negOnePow_succ]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨1 + ind x - ind z, by ring⟩
  one_sided y x h := by
    rw [m.one_sided x y (by omega), op_zero, smul_zero, neg_zero]

/-- The entries of the transpose. -/
@[simp]
theorem transpose_m (m : TwistingCocycle G.piece d P ind) (y x : P) :
    m.transpose.m y x = -((quadraticExponent (ind x - ind y)).negOnePow • op G (m.m x y)) :=
  (rfl)

/-- Transposing twice returns the original entries, read through the two graded opposites: the
two transpose signs cancel. -/
theorem unop_unop_transpose_transpose_m (m : TwistingCocycle G.piece d P ind) (x y : P) :
    unop G (unop (grading G) (m.transpose.transpose.m x y)) = m.m x y := by
  simp [neg_add_eq_sub, smul_smul]

section Map

variable {B : Type uB} [Ring B] [Algebra R B] {G' : InternalGrading R B ℤ} [GradedAlgebra G'.piece]
  {d' : B →ₗ[R] B} {hA : IsDGAlgebra G.piece d} {hB : IsDGAlgebra G'.piece d'}

/-- **Transposition is natural** in the algebra: transposing the image of a twisting cocycle under
a morphism `f` of differential graded algebras gives the image of the transpose under the induced
morphism `f.gradedOpposite` of graded opposites. -/
theorem transpose_map (f : DGAlgHom hA hB) (m : TwistingCocycle G.piece d P ind) :
    (m.map f).transpose = m.transpose.map f.gradedOpposite := by
  refine TwistingCocycle.ext fun y x ↦ ?_
  rw [transpose_m, map_m, map_m, transpose_m, map_neg, map_zsmul_unit,
    DGAlgHom.gradedOpposite_apply, unop_op]

end Map

section LeftModule

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {H : InternalGrading R M ℤ} [SetLike.GradedSMul G.piece H.piece]

/-- **The twisted differential of the transpose, with coefficients in a left module.** A graded
left `A`-module `M` is a right module over the graded opposite of `A`
(`TauCeti.GradedOpposite.leftToRightModule`). For the transpose of a twisting cocycle `m`, the
twisted differential of a homogeneous elementary tensor `α ⊗ y`, with `α` of degree `q`, has
`x`-component `(d α ⊗ y)_x - (-1) ^ ((k choose 2) + q * k) • (m x y • α)` for
`k = ind x - ind y`: the entry `m x y` of `m` acts on `α` on the left. -/
theorem twistedDifferential_transpose_single_apply [DecidableEq P]
    (m : TwistingCocycle G.piece d P ind) (dM : M →ₗ[R] M) (y x : P) {q : ℤ} {α : M}
    (hα : α ∈ H.piece q) :
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G H
    twistedDifferential m.transpose.m H.piece dM (Pi.single y α) x =
      (Pi.single y (dM α) : P → M) x -
        (quadraticExponent (ind x - ind y) + q * (ind x - ind y)).negOnePow • (m.m x y • α) := by
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G H
  rw [twistedDifferential_single_apply (R := R) _ dM y x hα, sub_eq_add_neg, transpose_m,
    MulOpposite.op_neg, neg_smul, leftToRight_units_smul_smul_of_mem G H _ (m.mem_graded x y) hα,
    smul_neg, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 3
  rw [Int.negOnePow_eq_iff]
  exact ⟨q - q * (ind x - ind y), by ring⟩

end LeftModule

end TwistingCocycle

/-! ### Transposes read through a map of the algebras -/

section IsTranspose

open InternalGrading

variable {R : Type uR} [CommRing R]
  {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} {dA : A →ₗ[R] A}
  {A' : Type uB} [Ring A'] [Algebra R A'] {𝒜' : ℤ → Submodule R A'} {dA' : A' →ₗ[R] A'}
  {P : Type uP} [Fintype P] {ind ind' : P → ℤ}

/-- A twisting cocycle `m'` over `𝒜'` **is the transpose** of the twisting cocycle `m` over `𝒜`,
read through the map `r : A → A'`: it is graded by minus the grading of `m`, and its entry from `y`
to `x` is `-(-1) ^ ((ind x - ind y) choose 2) • r (m x y)`. -/
structure TwistingCocycle.IsTranspose (r : A → A') (m : TwistingCocycle 𝒜 dA P ind)
    (m' : TwistingCocycle 𝒜' dA' P ind') : Prop where
  /-- The transpose is graded by minus the grading. -/
  ind_eq : ∀ x, ind' x = -ind x
  /-- The entries of the transpose. -/
  m_eq : ∀ x y, m'.m y x = -((quadraticExponent (ind x - ind y)).negOnePow • r (m.m x y))

/-- **Being a transpose is symmetric**: if `m'` is the transpose of `m` through `r`, then `m` is the
transpose of `m'` through every linear left inverse of `r`. -/
theorem TwistingCocycle.IsTranspose.symm {r : A → A'} {m : TwistingCocycle 𝒜 dA P ind}
    {m' : TwistingCocycle 𝒜' dA' P ind'} (h : m.IsTranspose r m') {r' : A' →ₗ[R] A}
    (hr : Function.LeftInverse r' r) : m'.IsTranspose r' m where
  ind_eq x := by rw [h.ind_eq, neg_neg]
  m_eq y x := by
    rw [h.m_eq, map_neg, map_zsmul_unit, hr, h.ind_eq, h.ind_eq, neg_sub_neg, smul_neg, neg_neg,
      smul_smul, Int.units_mul_self, one_smul]

/-- **The transpose is a transpose**: `mᵀ` is the transpose of `m` through `op`. -/
theorem TwistingCocycle.isTranspose_transpose {G : InternalGrading R A ℤ} [GradedAlgebra G.piece]
    {d : A →ₗ[R] A} (m : TwistingCocycle G.piece d P ind) :
    m.IsTranspose (GradedOpposite.op G) m.transpose where
  ind_eq _ := rfl
  m_eq _ _ := rfl

/-- **Being a transpose is natural** in the target algebra: if `m'` is the transpose of `m` through
`r`, then the image of `m'` under a morphism `f` of differential graded algebras is the transpose of
`m` through `f ∘ r`. -/
theorem TwistingCocycle.IsTranspose.map {B : Type uM} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} {dB : B →ₗ[R] B} [GradedAlgebra 𝒜'] [GradedAlgebra ℬ]
    {hA' : IsDGAlgebra 𝒜' dA'} {hB : IsDGAlgebra ℬ dB} {r : A → A'}
    {m : TwistingCocycle 𝒜 dA P ind} {m' : TwistingCocycle 𝒜' dA' P ind'} (h : m.IsTranspose r m')
    (f : DGAlgHom hA' hB) : m.IsTranspose (f ∘ r) (m'.map f) where
  ind_eq := h.ind_eq
  m_eq x y := by rw [map_m, h.m_eq, map_neg, map_zsmul_unit, Function.comp_apply]

end IsTranspose

/-! ### Transposing continuation and parametrized cocycles -/

namespace ContinuationCocycle

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A}
  {P : Type uP} [Fintype P] {ind : P → ℤ} {Q : Type uQ} [Fintype Q] {indQ : Q → ℤ}
  {mP : TwistingCocycle G.piece d P ind} {mQ : TwistingCocycle G.piece d Q indQ}

/-- **The transpose of a continuation cocycle.** For a continuation cocycle `ν` from `mP` to `mQ`,
the matrix `νᵀ y x = (-1) ^ ((ind x - indQ y) choose 2) • op (ν x y)`, with values in the
Koszul-signed graded opposite of `A`, is a continuation cocycle from `mQᵀ` to `mPᵀ`. -/
noncomputable def transpose (ν : ContinuationCocycle mP mQ) :
    ContinuationCocycle mQ.transpose mP.transpose where
  ν y x := (quadraticExponent (ind x - indQ y)).negOnePow • op G (ν.ν x y)
  mem_graded y x := by
    convert units_smul_op_mem_piece G _ (ν.mem_graded x y) using 2
    ring
  continuation y x := by
    rw [LinearMapClass.map_smul_of_tower, differential_op, ν.continuation x y, op_add, op_sum,
      op_sum, smul_add, Finset.smul_sum, Finset.smul_sum, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ ?_
    · -- The summand through `z : Q`, from `ν x z * mQ z y`.
      rw [op_units_smul, smul_comm _ (ind x - indQ z - 1).negOnePow,
        transposeSign_smul_op_mul (c := 0) (e := 1) (by rw [add_zero]; exact ν.mem_graded x z)
          (mQ.mem_graded z y), TwistingCocycle.transpose_m, smul_smul, ← Int.negOnePow_add,
        Int.negOnePow_odd _ (by rw [Int.odd_iff]; omega), Units.neg_smul, one_smul, neg_mul]
    · -- The summand through `z : P`, from `mP x z * ν z y`.
      rw [transposeSign_smul_op_mul (c := 1) (e := 0) (mP.mem_graded x z)
          (by rw [add_zero]; exact ν.mem_graded z y), TwistingCocycle.transpose_m, mul_neg,
        smul_neg, ← Units.neg_smul, ← Int.negOnePow_succ]
      congr 2
      ring

/-- The entries of the transpose of a continuation cocycle. -/
@[simp]
theorem transpose_ν (ν : ContinuationCocycle mP mQ) (y : Q) (x : P) :
    ν.transpose.ν y x = (quadraticExponent (ind x - indQ y)).negOnePow • op G (ν.ν x y) :=
  (rfl)

/-- Transposing twice returns the original entries, read through the two graded opposites: the
two transpose signs cancel. -/
theorem unop_unop_transpose_transpose_ν (ν : ContinuationCocycle mP mQ) (x : P) (y : Q) :
    unop G (unop (grading G) (ν.transpose.transpose.ν x y)) = ν.ν x y := by
  simp [neg_add_eq_sub, smul_smul]

/-- The transpose of the zero continuation cocycle is zero. -/
@[simp]
theorem transpose_zero : (0 : ContinuationCocycle mP mQ).transpose = 0 := by
  refine ext fun y x ↦ ?_
  simp [op_zero]

/-- The transpose of a continuation cocycle whose matrix is the identity, such as a Kronecker
continuation cocycle `TauCeti.ContinuationCocycle.refl`, has the identity matrix. -/
theorem transpose_ν_eq_one [DecidableEq P] {m : TwistingCocycle G.piece d P ind}
    {ν : ContinuationCocycle mP m} (h : ν.ν = (1 : Matrix P P A)) :
    ν.transpose.ν = (1 : Matrix P P (GradedOpposite G)) := by
  funext y x
  rw [transpose_ν, h, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [op_one]
  · simp [hxy, Ne.symm hxy, op_zero]

/-- The transpose of the Kronecker continuation cocycle of `m` is the Kronecker continuation
cocycle of the transpose of `m`. -/
@[simp]
theorem transpose_refl [DecidableEq P] (hd : d 1 = 0) (m : TwistingCocycle G.piece d P ind) :
    (refl hd m).transpose =
      refl (by rw [← op_one G, differential_op, hd, op_zero]) m.transpose :=
  ext fun y x ↦ by rw [transpose_ν_eq_one (refl_ν hd m), refl_ν]

/-- The transpose of the Kronecker continuation cocycle between equal twisting cocycles is the
Kronecker continuation cocycle between their transposes. -/
@[simp]
theorem transpose_ofEq [DecidableEq P] (hd : d 1 = 0) {m : TwistingCocycle G.piece d P ind}
    (hm : mP = m) :
    (ofEq hd hm).transpose =
      ofEq (by rw [← op_one G, differential_op, hd, op_zero]) (congrArg (·.transpose) hm.symm) := by
  subst hm
  rw [ofEq_rfl, ofEq_rfl, transpose_refl]

/-- **Transposition reverses composition**: the transpose of the composite of `ν₁ : mP → mQ` and
`ν₂ : mQ → mS` is the composite of `ν₂ᵀ : mSᵀ → mQᵀ` and `ν₁ᵀ : mQᵀ → mPᵀ`. -/
@[simp]
theorem transpose_comp {S : Type uS} [Fintype S] {indS : S → ℤ}
    {mS : TwistingCocycle G.piece d S indS} (h : IsDGAlgebra G.piece d)
    (ν₁ : ContinuationCocycle mP mQ) (ν₂ : ContinuationCocycle mQ mS) :
    (ν₁.comp h ν₂).transpose = ν₂.transpose.comp h.gradedOpposite ν₁.transpose := by
  refine ext fun y x ↦ ?_
  rw [transpose_ν, comp_ν, comp_ν, Matrix.mul_apply, Matrix.mul_apply, op_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, transpose_ν, transpose_ν,
    transposeSign_smul_op_mul (c := 0) (e := 0) (by rw [add_zero]; exact ν₁.mem_graded x z)
      (by rw [add_zero]; exact ν₂.mem_graded z y)]
  simp only [zero_mul, add_zero, Int.negOnePow_zero, one_smul]

section Map

variable {B : Type uB} [Ring B] [Algebra R B] {G' : InternalGrading R B ℤ} [GradedAlgebra G'.piece]
  {d' : B →ₗ[R] B} {hA : IsDGAlgebra G.piece d} {hB : IsDGAlgebra G'.piece d'}

/-- **Transposition of continuation cocycles is natural** in the algebra: the entries of the
transpose of the image of `ν` under a morphism `f` of differential graded algebras are the images
of the entries of the transpose of `ν` under the induced morphism `f.gradedOpposite`. -/
theorem transpose_map_ν (f : DGAlgHom hA hB) (ν : ContinuationCocycle mP mQ) (y : Q) (x : P) :
    (ν.map f).transpose.ν y x = f.gradedOpposite (ν.transpose.ν y x) := by
  rw [transpose_ν, map_ν, transpose_ν, map_zsmul_unit, DGAlgHom.gradedOpposite_apply, unop_op]

end Map

section LeftModule

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {H : InternalGrading R M ℤ} [SetLike.GradedSMul G.piece H.piece]

/-- **The continuation map of the transpose, with coefficients in a left module.** A graded left
`A`-module `M` is a right module over the graded opposite of `A`
(`TauCeti.GradedOpposite.leftToRightModule`). The transpose of a continuation cocycle
`ν : mP → mQ` sends a homogeneous elementary tensor `α ⊗ y`, with `α` of degree `q`, to the sum
over `x` of `(-1) ^ ((k choose 2) + q * k) • (ν x y • α) ⊗ x` for `k = ind x - indQ y`: the
entry `ν x y` acts on `α` on the left, against the direction of `ν`. -/
theorem continuationMap_transpose_single_apply [DecidableEq Q] (ν : ContinuationCocycle mP mQ)
    (y : Q) {q : ℤ} {α : M} (hα : α ∈ H.piece q) (x : P) :
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G H
    continuationMap R M ν.transpose.ν (Pi.single y α) x =
      (quadraticExponent (ind x - indQ y) + q * (ind x - indQ y)).negOnePow • (ν.ν x y • α) := by
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G H
  rw [continuationMap_single_apply, transpose_ν,
    leftToRight_units_smul_smul_of_mem G H _ (ν.mem_graded x y) hα, ← Int.negOnePow_sub]
  congr 2
  ring

end LeftModule

end ContinuationCocycle

namespace ParametrizedCocycle

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A}
  {P : Type uP} [Fintype P] {ind : P → ℤ} {Q : Type uQ} [Fintype Q] {indQ : Q → ℤ}
  {mP : TwistingCocycle G.piece d P ind} {mQ : TwistingCocycle G.piece d Q indQ}
  {ν₀ ν₁ ν₂ : ContinuationCocycle mP mQ}

/-- **The transpose of a parametrized cocycle.** For a parametrized cocycle `η` from `ν₀` to `ν₁`,
the matrix `ηᵀ y x = (-1) ^ ((ind x - indQ y) choose 2) • op (η x y)` is a parametrized cocycle
from `ν₀ᵀ` to `ν₁ᵀ`. -/
noncomputable def transpose (η : ParametrizedCocycle ν₀ ν₁) :
    ParametrizedCocycle ν₀.transpose ν₁.transpose where
  h y x := (quadraticExponent (ind x - indQ y)).negOnePow • op G (η.h x y)
  mem_graded y x := by
    convert units_smul_op_mem_piece G _ (η.mem_graded x y) using 2
    ring
  parametrized y x := by
    rw [LinearMapClass.map_smul_of_tower, differential_op, η.parametrized x y, op_add, op_add,
      op_sub, op_sum, op_sum, smul_add, smul_add, smul_sub, Finset.smul_sum, Finset.smul_sum,
      add_right_comm]
    -- The difference of the transposed continuation cocycles matches on the nose; compare the sums.
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
      refine Finset.sum_congr rfl fun z _ ↦ ?_
    · -- The summand through `z : Q`, from `η x z * mQ z y`.
      rw [TwistingCocycle.transpose_m, neg_mul, smul_neg, ← Units.neg_smul, ← Int.negOnePow_succ,
        op_units_smul, smul_comm _ (ind x - indQ z).negOnePow,
        transposeSign_smul_op_mul (c := -1) (e := 1)
          (by rw [← sub_eq_add_neg]; exact η.mem_graded x z) (mQ.mem_graded z y),
        smul_smul, ← Int.negOnePow_add]
      congr 1
      rw [Int.negOnePow_eq_iff, Int.even_iff]
      omega
    · -- The summand through `z : P`, from `mP x z * η z y`.
      rw [TwistingCocycle.transpose_m, mul_neg, smul_neg, ← Units.neg_smul, ← Int.negOnePow_succ,
        op_units_smul, smul_comm _ (ind x - ind z).negOnePow,
        transposeSign_smul_op_mul (c := 1) (e := -1) (mP.mem_graded x z)
          (by rw [← sub_eq_add_neg]; exact η.mem_graded z y),
        smul_smul, ← Int.negOnePow_add]
      congr 1
      rw [Int.negOnePow_eq_iff, Int.even_iff]
      omega

/-- The entries of the transpose of a parametrized cocycle. -/
@[simp]
theorem transpose_h (η : ParametrizedCocycle ν₀ ν₁) (y : Q) (x : P) :
    η.transpose.h y x = (quadraticExponent (ind x - indQ y)).negOnePow • op G (η.h x y) :=
  (rfl)

/-- Transposing a parametrized cocycle twice returns the original entries, read through the two
graded opposites: the two transpose signs cancel. -/
theorem unop_unop_transpose_transpose_h (η : ParametrizedCocycle ν₀ ν₁) (x : P) (y : Q) :
    unop G (unop (grading G) (η.transpose.transpose.h x y)) = η.h x y := by
  simp [neg_add_eq_sub, smul_smul]

/-- The transpose of the zero parametrized cocycle between equal continuation cocycles is zero. -/
@[simp]
theorem transpose_ofEq (hν : ν₀ = ν₁) : (ofEq hν).transpose = ofEq (congrArg _ hν) := by
  refine ext fun y x ↦ ?_
  simp [op_zero]

/-- Transposition commutes with reversing a parametrized cocycle. -/
@[simp]
theorem transpose_symm (η : ParametrizedCocycle ν₀ ν₁) : η.symm.transpose = η.transpose.symm := by
  refine ext fun y x ↦ ?_
  simp [op_neg]

/-- Transposition commutes with composing parametrized cocycles. -/
@[simp]
theorem transpose_trans (η₁ : ParametrizedCocycle ν₀ ν₁) (η₂ : ParametrizedCocycle ν₁ ν₂) :
    (η₁.trans η₂).transpose = η₁.transpose.trans η₂.transpose := by
  refine ext fun y x ↦ ?_
  simp [op_add]

section Whisker

variable {S : Type uS} [Fintype S] {indS : S → ℤ} {mS : TwistingCocycle G.piece d S indS}
  {T : Type uT} [Fintype T] {indT : T → ℤ} {mT : TwistingCocycle G.piece d T indT}
  (hA : IsDGAlgebra G.piece d)

/-- **Transposition turns composing on the right into composing on the left**: for
`μ : mQ → mS`, the transpose of `η μ` has the entries of `τ(μᵀ) ηᵀ`. The two are parametrized
cocycles between `(ν₀ μ)ᵀ` and `(ν₁ μ)ᵀ` and between `μᵀ ν₀ᵀ` and `μᵀ ν₁ᵀ`, which agree by
`TauCeti.ContinuationCocycle.transpose_comp`. -/
theorem transpose_compRight_h (η : ParametrizedCocycle ν₀ ν₁) (μ : ContinuationCocycle mQ mS)
    (y : S) (x : P) :
    (η.compRight hA μ).transpose.h y x =
      (η.transpose.compLeft hA.gradedOpposite μ.transpose).h y x := by
  rw [transpose_h, compRight_h, compLeft_h, Matrix.mul_apply, Matrix.mul_apply, op_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Matrix.of_apply, Matrix.signTwist_apply, transpose_h, ContinuationCocycle.transpose_ν]
  rw [transposeSign_smul_op_mul (c := -1) (e := 0)
      (by rw [← sub_eq_add_neg]; exact η.mem_graded x w) (by rw [add_zero]; exact μ.mem_graded w y)]
  simp only [smul_mul_assoc]
  congr 2
  ring

/-- **Transposition turns composing on the left into composing on the right**: for
`μ : mT → mP`, the transpose of `τ(μ) η` has the entries of `ηᵀ μᵀ`. The two are parametrized
cocycles between `(μ ν₀)ᵀ` and `(μ ν₁)ᵀ` and between `ν₀ᵀ μᵀ` and `ν₁ᵀ μᵀ`, which agree by
`TauCeti.ContinuationCocycle.transpose_comp`. -/
theorem transpose_compLeft_h (η : ParametrizedCocycle ν₀ ν₁) (μ : ContinuationCocycle mT mP)
    (y : Q) (x : T) :
    (η.compLeft hA μ).transpose.h y x =
      (η.transpose.compRight hA.gradedOpposite μ.transpose).h y x := by
  rw [transpose_h, compLeft_h, compRight_h, Matrix.mul_apply, Matrix.mul_apply, op_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Matrix.of_apply, Matrix.signTwist_apply, transpose_h, ContinuationCocycle.transpose_ν]
  -- The sign twist of `μ` cancels the Koszul sign of the transposed product.
  rw [smul_mul_assoc, op_units_smul, smul_comm _ (ind w - indT x).negOnePow,
    transposeSign_smul_op_mul (c := 0) (e := -1) (by rw [add_zero]; exact μ.mem_graded x w)
      (by rw [← sub_eq_add_neg]; exact η.mem_graded w y),
    smul_smul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨ind w - indT x, by ring⟩, one_smul]

end Whisker

section Map

variable {B : Type uB} [Ring B] [Algebra R B] {G' : InternalGrading R B ℤ} [GradedAlgebra G'.piece]
  {d' : B →ₗ[R] B} {hA : IsDGAlgebra G.piece d} {hB : IsDGAlgebra G'.piece d'}

/-- **Transposition of parametrized cocycles is natural** in the algebra: the entries of the
transpose of the image of `η` under a morphism `f` of differential graded algebras are the images
of the entries of the transpose of `η` under the induced morphism `f.gradedOpposite`. -/
theorem transpose_map_h (f : DGAlgHom hA hB) (η : ParametrizedCocycle ν₀ ν₁) (y : Q) (x : P) :
    (η.map f).transpose.h y x = f.gradedOpposite (η.transpose.h y x) := by
  rw [transpose_h, map_h, transpose_h, map_zsmul_unit, DGAlgHom.gradedOpposite_apply, unop_op]

end Map

section LeftModule

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {H : InternalGrading R M ℤ} [SetLike.GradedSMul G.piece H.piece]

/-- **The homotopy map of the transpose, with coefficients in a left module.** For a parametrized
cocycle `η` and a homogeneous elementary tensor `α ⊗ y`, with `α` of degree `q`, the homotopy map
of `ηᵀ` has `x`-component `(-1) ^ ((k choose 2) + q * k) • (η x y • α)` for
`k = ind x - indQ y`. The sign is that of the continuation map of a transpose
(`TauCeti.ContinuationCocycle.continuationMap_transpose_single_apply`): the Koszul sign `(-1) ^ q`
of the homotopy map and the sign `(-1) ^ (q * (-k - 1))` of the left action of `η x y`, of degree
`-k - 1`, multiply to `(-1) ^ (q * k)`. -/
theorem homotopyMap_transpose_single_apply [DecidableEq Q] (η : ParametrizedCocycle ν₀ ν₁)
    (y : Q) {q : ℤ} {α : M} (hα : α ∈ H.piece q) (x : P) :
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G H
    homotopyMap η.transpose.h H.piece (Pi.single y α) x =
      (quadraticExponent (ind x - indQ y) + q * (ind x - indQ y)).negOnePow • (η.h x y • α) := by
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G H
  rw [homotopyMap_single_apply _ y hα, transpose_h,
    leftToRight_units_smul_smul_of_mem G H _ (η.mem_graded x y) hα, smul_smul, ← Int.negOnePow_sub,
    ← Int.negOnePow_sub, ← Int.negOnePow_neg]
  congr 2
  ring

end LeftModule

end ParametrizedCocycle

end TauCeti
