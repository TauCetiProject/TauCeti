/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Matrix
public import TauCeti.Algebra.Homology.DG.Twisted.Complex
public import TauCeti.Algebra.Homology.DG.Twisted.Filtration
public import Mathlib.Data.Matrix.Mul
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Continuation cocycles and the chain maps they induce

A **continuation cocycle** from a twisting cocycle `mP` on `(P, ind)` to a twisting cocycle
`mQ` on `(Q, indQ)`, over a differential graded algebra `(𝒜, d)`, is a matrix
`ν x y ∈ 𝒜 (indQ y - ind x)` with
`d (ν x y) = Σ_z mP x z * ν z y + Σ_z (-1) ^ (ind x - indQ z - 1) • (ν x z * mQ z y)`
(the source's Definition 1.10, transcribed to the cohomological grading `C^{-n} = C_n` of
`TauCeti.Algebra.Homology.DG.Twisted.Cocycle`).  It induces, for every differential graded right
module `(ℳ, dM)`, the degree-zero map `continuationMap ν : ℳ ⊗ ⟨P⟩ → ℳ ⊗ ⟨Q⟩`,
`Ψ (α ⊗ x) = Σ_y (α · ν x y) ⊗ y`, which preserves the total grading and commutes with the
twisted differentials: this is the **continuation map**.

The Kronecker matrix is a continuation cocycle from `m` to itself, inducing the identity, and the
matrix product of continuation cocycles `m¹ → m²` and `m² → m³` is a continuation cocycle
`m¹ → m³`, inducing the composite of the continuation maps.

As in `TauCeti.Algebra.Homology.DG.Twisted.Complex`, the map is defined for any matrix `ν`, the
theorems take the degree and continuation equations as hypotheses, and the bundled
`ContinuationCocycle` comes last.

## Main definitions

* `TauCeti.continuationMap R M ν`: the map `(P → M) →ₗ[R] (Q → M)` of a matrix `ν`, and
  `TauCeti.continuationMapₗ`: the same map as an `R`-linear map in the matrix.
* `TauCeti.ContinuationCocycle mP mQ`: continuation cocycles between twisting cocycles, with
  `refl` and `comp`, and `TauCeti.ContinuationCocycle.reindex`, a continuation cocycle read along
  bijections of the generators that move both gradings by the same constant.

## Main results

* `TauCeti.continuationMap_mem_twistedTotalGrading`: the continuation map has total degree zero,
  and `TauCeti.continuationMap_mem_twistedTotalGrading_add`: entries of degree
  `indQ y - ind x + c` shift the total degree by `c`.
* `TauCeti.continuationMap_twistedDifferential`: the continuation map is a chain map,
  `Ψ ∘ D_P = D_Q ∘ Ψ`, for a differential graded right module.
* `TauCeti.continuationMap_kronecker`, `TauCeti.continuationMap_matMul`: the Kronecker matrix
  induces the identity and the matrix product induces the composite.
* `TauCeti.continuationMap_diagonal`: a diagonal matrix `v` induces `α ⊗ x ↦ (α · v x) ⊗ x`.
* `TauCeti.continuationMap_self_eq_vecMul`: on functions to `A` itself, the continuation map is
  the product of row vectors with the matrix.
* `TauCeti.continuation_kronecker`, `TauCeti.continuation_matMul`: the Kronecker matrix and the
  matrix product satisfy the continuation equation.
* `TauCeti.continuation_iff_map`: the continuation equation in matrix form,
  `d ν = mP ν - τ(ν) mQ`, where `τ` is the sign twist `Matrix.signTwist`.
* `TauCeti.ContinuationCocycle.d_ν_eq_zero_of_eq`,
  `TauCeti.ContinuationCocycle.d_ν_eq_sum_sub_sum_of_eq_add_one`: for a continuation cocycle that
  does not increase the index, the entries between generators of equal index are cycles of degree
  zero, and the continuation equation at index difference one.
* `TauCeti.ContinuationCocycle.comp_ν_eq_zero_of_nonpos`,
  `TauCeti.ContinuationCocycle.comp_ν_self_of_nonpos`: over a nonpositively graded algebra,
  vanishing between distinct generators of equal index passes to composites, whose diagonal
  entries are the products of the diagonal entries.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.10.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3–4.
-/

public section

open DirectSum MulOpposite

namespace TauCeti

universe uR uA uM uP uQ uS uT

section Map

variable (R : Type uR) {A : Type uA} (M : Type uM) [CommSemiring R] [Semiring A]
  {P : Type uP} {Q : Type uQ} [Fintype P]
  [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

/-- The map `ℳ ⊗ ⟨P⟩ → ℳ ⊗ ⟨Q⟩` of a matrix `ν : P → Q → A`, on the models `P → M` and
`Q → M`: its `y`-component is `(Ψ f) y = Σ_x op (ν x y) • f x`, so that on an elementary tensor
`Ψ (α ⊗ x) = Σ_y (α · ν x y) ⊗ y` (`continuationMap_single`), with no Koszul sign. -/
noncomputable def continuationMap (ν : P → Q → A) : (P → M) →ₗ[R] (Q → M) where
  toFun f y := ∑ x, op (ν x y) • f x
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm r]

variable {R M} (ν : P → Q → A)

/-- The `y`-component of the continuation map; not `@[simp]`, so that the elementary-tensor
normal form `continuationMap_single_apply` is reached first. -/
theorem continuationMap_apply (f : P → M) (y : Q) :
    continuationMap R M ν f y = ∑ x, op (ν x y) • f x :=
  (rfl)

/-- The continuation map is additive in the matrix. -/
theorem continuationMap_add (F G : Matrix P Q A) :
    continuationMap R M (F + G) = continuationMap R M F + continuationMap R M G :=
  LinearMap.ext fun f ↦ funext fun y ↦ (continuationMap_apply (F + G) f y).trans <| by
    simp only [LinearMap.add_apply, Pi.add_apply, continuationMap_apply F,
      continuationMap_apply G, Matrix.add_apply, op_add, add_smul, Finset.sum_add_distrib]

variable (R M P Q) in
/-- The zero matrix induces the zero map. -/
@[simp]
theorem continuationMap_zero : continuationMap R M (0 : Matrix P Q A) = 0 :=
  LinearMap.ext fun f ↦ funext fun y ↦ (continuationMap_apply (0 : Matrix P Q A) f y).trans <| by
    simp only [Matrix.zero_apply, op_zero, zero_smul, Finset.sum_const_zero, LinearMap.zero_apply,
      Pi.zero_apply]

/-- The continuation map of a finite sum of matrices is the sum of their continuation maps. -/
theorem continuationMap_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix P Q A) :
    continuationMap R M (∑ i ∈ s, F i : Matrix P Q A) = ∑ i ∈ s, continuationMap R M (F i) :=
  map_sum (G := Matrix P Q A →+ (P → M) →ₗ[R] Q → M)
    ⟨⟨continuationMap R M, continuationMap_zero R M P Q⟩, continuationMap_add⟩ F s

section Linear

variable [Module R A] [IsScalarTower R Aᵐᵒᵖ M]

/-- The continuation map is homogeneous in the matrix. -/
theorem continuationMap_smul (r : R) (F : Matrix P Q A) :
    continuationMap R M (r • F) = r • continuationMap R M F :=
  LinearMap.ext fun f ↦ funext fun y ↦ (continuationMap_apply (r • F) f y).trans <| by
    simp only [LinearMap.smul_apply, Pi.smul_apply, continuationMap_apply F, Finset.smul_sum,
      Matrix.smul_apply, op_smul, smul_assoc]

variable (R M P Q) in
/-- The continuation map as an `R`-linear map in the matrix. -/
noncomputable def continuationMapₗ : Matrix P Q A →ₗ[R] (P → M) →ₗ[R] Q → M where
  toFun := continuationMap R M
  map_add' := continuationMap_add
  map_smul' := continuationMap_smul

@[simp]
theorem continuationMapₗ_apply (F : Matrix P Q A) :
    continuationMapₗ R M P Q F = continuationMap R M F :=
  (rfl)

end Linear

/-- The `y`-component of the continuation map of an elementary tensor `α ⊗ x`. -/
@[simp]
theorem continuationMap_single_apply [DecidableEq P] (x : P) (α : M) (y : Q) :
    continuationMap R M ν (Pi.single x α) y = op (ν x y) • α := by
  simp only [continuationMap_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The continuation map of an elementary tensor: `Ψ (α ⊗ x) = Σ_y (α · ν x y) ⊗ y`. -/
theorem continuationMap_single [Fintype Q] [DecidableEq P] [DecidableEq Q] (x : P) (α : M) :
    continuationMap R M ν (Pi.single x α) = ∑ y, Pi.single y (op (ν x y) • α) := by
  funext y'
  rw [continuationMap_single_apply, Finset.sum_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Map

/-! ### The maps of the Kronecker matrix and of a matrix product -/

section MapMatrix

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommSemiring R] [Semiring A]
  {P : Type uP} {Q : Type uQ} {S : Type uS} [Fintype P] [Fintype Q]
  [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

/-- The Kronecker matrix induces the identity. -/
@[simp]
theorem continuationMap_kronecker [DecidableEq P] :
    continuationMap R M (1 : Matrix P P A) = LinearMap.id := by
  refine LinearMap.ext fun f ↦ funext fun y ↦ (continuationMap_apply _ f y).trans ?_
  rw [LinearMap.id_apply]
  simp only [Matrix.one_apply, apply_ite op, op_one, op_zero, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A diagonal matrix acts on each generator separately: `α ⊗ x ↦ (α · v x) ⊗ x`. -/
@[simp]
theorem continuationMap_diagonal [DecidableEq P] (v : P → A) (f : P → M) (y : P) :
    continuationMap R M (Matrix.diagonal v) f y = op (v y) • f y := by
  refine (continuationMap_apply _ f y).trans ?_
  simp only [Matrix.diagonal_apply, apply_ite op, op_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The matrix product induces the composite of the continuation maps. -/
theorem continuationMap_matMul (F : Matrix P Q A) (G : Matrix Q S A) :
    continuationMap R M (F * G) = (continuationMap R M G).comp (continuationMap R M F) := by
  refine LinearMap.ext fun f ↦ funext fun z ↦ ?_
  rw [LinearMap.comp_apply, continuationMap_apply (F * G), continuationMap_apply G]
  simp only [continuationMap_apply F, Matrix.mul_apply, Finset.op_sum, Finset.sum_smul,
    Finset.smul_sum, op_mul, mul_smul]
  exact Finset.sum_comm

end MapMatrix

section Self

variable {R : Type uR} {A : Type uA} [CommSemiring R] [Semiring A] [Module R A]
  [SMulCommClass R Aᵐᵒᵖ A] {P : Type uP} {Q : Type uQ} [Fintype P]

/-- On functions to the coefficient ring itself, the continuation map of a matrix is the product
of row vectors with the matrix. -/
theorem continuationMap_self_eq_vecMul (G : Matrix P Q A) (φ : P → A) :
    continuationMap R A G φ = Matrix.vecMul φ G :=
  funext fun q => (continuationMap_apply G φ q).trans <| by
    simp only [op_smul_eq_mul, Matrix.vecMul, dotProduct]

end Self

section Properties

variable {R : Type uR} {A : Type uA} {M : Type uM}
  {P : Type uP} {Q : Type uQ} {ind : P → ℤ} {indQ : Q → ℤ}
  [Fintype P] (ν : P → Q → A)

section Semiring

variable [CommSemiring R] [Semiring A]
  [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

/-- The continuation map of a matrix with no entries strictly increasing the index preserves the
index filtration. -/
theorem continuationMap_mem_twistedIndexFiltration
    (hν : ∀ x y, ind x < indQ y → ν x y = 0) {p : ℤ} {f : P → M}
    (hf : f ∈ twistedIndexFiltration (R := R) ind p) :
    continuationMap R M ν f ∈ twistedIndexFiltration (R := R) indQ p := by
  rw [mem_twistedIndexFiltration_iff] at hf ⊢
  intro y hy
  rw [continuationMap_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases le_or_gt (ind x) p with hx | hx
  · rw [hν x y (hx.trans_lt hy), MulOpposite.op_zero, zero_smul]
  · rw [hf x hx, smul_zero]

variable [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The continuation map of a matrix with homogeneous entries of degree `indQ y - ind x + c`
shifts the total degree by `c`. -/
theorem continuationMap_mem_twistedTotalGrading_add {c : ℤ}
    (hν : ∀ x y, ν x y ∈ 𝒜 (indQ y - ind x + c)) {n : ℤ} {f : P → M}
    (hf : f ∈ twistedTotalGrading ℳ ind n) :
    continuationMap R M ν f ∈ twistedTotalGrading ℳ indQ (n + c) := by
  rw [mem_twistedTotalGrading_iff] at hf ⊢
  intro y
  rw [continuationMap_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have := op_smul_mem_of_mem_graded (hν x y) (hf x)
  convert this using 2
  ring

/-- The continuation map of a matrix with homogeneous entries of degree `indQ y - ind x`
preserves the total degree. -/
theorem continuationMap_mem_twistedTotalGrading (hν : ∀ x y, ν x y ∈ 𝒜 (indQ y - ind x))
    {n : ℤ} {f : P → M} (hf : f ∈ twistedTotalGrading ℳ ind n) :
    continuationMap R M ν f ∈ twistedTotalGrading ℳ indQ n := by
  simpa using continuationMap_mem_twistedTotalGrading_add ν (c := 0) (by simpa using hν) hf

end Semiring

variable [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  [Fintype Q] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d} (mP : P → P → A) (mQ : Q → Q → A) (dM : M →ₗ[R] M)

/-- **The continuation map is a chain map**: for a matrix `ν` with homogeneous entries which
satisfies the continuation equation between `mP` and `mQ`, and a differential graded right module
`(ℳ, dM)`, `Ψ ∘ D_P = D_Q ∘ Ψ`. -/
theorem continuationMap_twistedDifferential (hν : ∀ x y, ν x y ∈ 𝒜 (indQ y - ind x))
    (hc : ∀ x y, d (ν x y) =
      ∑ z, mP x z * ν z y + ∑ z, (ind x - indQ z - 1).negOnePow • (ν x z * mQ z y))
    (hM : IsDGRightModule h ℳ dM) (f : P → M) :
    continuationMap R M ν (twistedDifferential mP ℳ dM f) =
      twistedDifferential mQ ℳ dM (continuationMap R M ν f) := by
  classical
  -- Reduce to a homogeneous elementary tensor `α ⊗ x`.
  suffices key : ∀ (x : P) {q : ℤ} {α : M}, α ∈ ℳ q →
      continuationMap R M ν (twistedDifferential mP ℳ dM (Pi.single x α)) =
        twistedDifferential mQ ℳ dM (continuationMap R M ν (Pi.single x α)) by
    have hlin : continuationMap R M ν ∘ₗ twistedDifferential mP ℳ dM =
        twistedDifferential mQ ℳ dM ∘ₗ continuationMap R M ν :=
      LinearMap.pi_ext_of_decomposition ℳ fun x q α hα ↦ key x hα
    exact LinearMap.congr_fun hlin f
  intro x q α hα
  funext w
  -- Left-hand side: `Ψ` of `D_P (α ⊗ x) = dM α ⊗ x + (-1) ^ q Σ_z (α · mP x z) ⊗ z`.
  have hL : continuationMap R M ν (twistedDifferential mP ℳ dM (Pi.single x α)) w =
      op (ν x w) • dM α + ∑ z, op (ν z w) • (q.negOnePow • (op (mP x z) • α)) := by
    rw [twistedDifferential_single mP dM x hα, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
      continuationMap_single_apply]
    simp only [continuationMap_single_apply]
  -- Right-hand side: `D_Q` of `Ψ (α ⊗ x) = Σ_y (α · ν x y) ⊗ y`, through the Leibniz rule.
  have hR : twistedDifferential mQ ℳ dM (continuationMap R M ν (Pi.single x α)) w =
      (op (ν x w) • dM α + q.negOnePow • (op (d (ν x w)) • α)) +
        ∑ y, (q + (indQ y - ind x)).negOnePow • (op (mQ y w) • (op (ν x y) • α)) := by
    rw [continuationMap_single, map_sum, Finset.sum_apply]
    simp only [twistedDifferential_single_apply mQ dM _ w (op_smul_mem_of_mem_graded (hν x _) hα)]
    rw [Finset.sum_add_distrib, ← hM.leibniz hα]
    congr 1
    simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hL, hR, hc x w, op_add, add_smul, smul_add, add_assoc]
  congr 1
  -- The `mP` terms agree.
  have h₁ : q.negOnePow • (op (∑ z, mP x z * ν z w) • α) =
      ∑ z, op (ν z w) • (q.negOnePow • (op (mP x z) • α)) := by
    rw [Finset.op_sum, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [op_mul, mul_smul, smul_comm q.negOnePow (op (ν z w))]
  -- The two `mQ` sums cancel through the sign identity
  -- `(-1) ^ q (-1) ^ (ind x - indQ z - 1) = -(-1) ^ (q + indQ z - ind x)`.
  have h₂ : q.negOnePow • (op (∑ z, (ind x - indQ z - 1).negOnePow • (ν x z * mQ z w)) • α) +
      ∑ y, (q + (indQ y - ind x)).negOnePow • (op (mQ y w) • (op (ν x y) • α)) = 0 := by
    rw [Finset.op_sum, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hsign : q.negOnePow * (ind x - indQ z - 1).negOnePow =
        -(q + (indQ z - ind x)).negOnePow := by
      rw [← Int.negOnePow_succ]
      exact (Int.negOnePow_mul_negOnePow_eq_iff ..).2 ⟨ind x - indQ z - 1, by ring⟩
    rw [op_smul, smul_assoc, smul_smul, hsign, op_mul, mul_smul, Units.neg_smul, neg_add_cancel]
  rw [h₁, add_assoc, h₂, add_zero]

end Properties

/-! ### The Kronecker matrix and the matrix product -/

section Kronecker

variable {R : Type uR} {A : Type uA}
  {P : Type uP} {ind : P → ℤ} [DecidableEq P]

section Semiring

variable [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/-- The Kronecker matrix has entries of degree `ind y - ind x`. -/
theorem kronecker_mem_graded (x y : P) : (1 : Matrix P P A) x y ∈ 𝒜 (ind y - ind x) := by
  rw [Matrix.one_apply]
  split_ifs with hxy
  · subst hxy
    rw [sub_self]
    exact SetLike.one_mem_graded 𝒜
  · exact zero_mem _

end Semiring

variable [CommRing R] [Ring A] [Algebra R A] [Fintype P] {d : A →ₗ[R] A} (m : P → P → A)

/-- The Kronecker matrix satisfies the continuation equation from `m` to `m`, for any matrix `m`,
as soon as `d 1 = 0`. -/
theorem continuation_kronecker (hd : d 1 = 0) (x y : P) :
    d ((1 : Matrix P P A) x y) = ∑ z, m x z * (1 : Matrix P P A) z y +
      ∑ z, (ind x - ind z - 1).negOnePow • ((1 : Matrix P P A) x z * m z y) := by
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, smul_ite,
    smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sub_self, zero_sub, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
    add_neg_cancel]
  split_ifs with hxy
  · exact hd
  · exact map_zero d

end Kronecker

section MatMul

variable {R : Type uR} {A : Type uA}
  {P : Type uP} {Q : Type uQ} {S : Type uS} {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  [Fintype Q] (ν₁ : P → Q → A) (ν₂ : Q → S → A)

section Semiring

variable [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/-- The matrix product of matrices with entries of degrees `indQ y - ind x` and `indS z - indQ y`
has entries of degree `indS z - ind x`. -/
theorem matMul_mem_graded (hν₁ : ∀ x y, ν₁ x y ∈ 𝒜 (indQ y - ind x))
    (hν₂ : ∀ y z, ν₂ y z ∈ 𝒜 (indS z - indQ y)) (x : P) (z : S) :
    (Matrix.of ν₁ * Matrix.of ν₂) x z ∈ 𝒜 (indS z - ind x) := by
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun y _ ↦ ?_
  simp only [Matrix.of_apply]
  have := SetLike.mul_mem_graded (hν₁ x y) (hν₂ y z)
  convert this using 2
  ring

end Semiring

variable [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  [Fintype P] [Fintype S] {d : A →ₗ[R] A}

/-- The matrix product of continuation cocycles `m₁ → m₂` and `m₂ → m₃` satisfies the
continuation equation from `m₁` to `m₃`. -/
theorem continuation_matMul (h : IsDGAlgebra 𝒜 d) (m₁ : P → P → A) (m₂ : Q → Q → A)
    (m₃ : S → S → A) (hν₁ : ∀ x y, ν₁ x y ∈ 𝒜 (indQ y - ind x))
    (hc₁ : ∀ x y, d (ν₁ x y) =
      ∑ z, m₁ x z * ν₁ z y + ∑ z, (ind x - indQ z - 1).negOnePow • (ν₁ x z * m₂ z y))
    (hc₂ : ∀ y w, d (ν₂ y w) =
      ∑ z, m₂ y z * ν₂ z w + ∑ z, (indQ y - indS z - 1).negOnePow • (ν₂ y z * m₃ z w))
    (x : P) (y : S) :
    d ((Matrix.of ν₁ * Matrix.of ν₂) x y) =
      ∑ w, m₁ x w * (Matrix.of ν₁ * Matrix.of ν₂) w y +
        ∑ w, (ind x - indS w - 1).negOnePow • ((Matrix.of ν₁ * Matrix.of ν₂) x w * m₃ w y) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, map_sum]
  have hL : ∀ z, d (ν₁ x z * ν₂ z y) =
      d (ν₁ x z) * ν₂ z y + (indQ z - ind x).negOnePow • (ν₁ x z * d (ν₂ z y)) :=
    fun z ↦ h.leibniz (hν₁ x z) _
  simp only [hL, hc₁, hc₂, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, Finset.smul_sum, Finset.sum_add_distrib, mul_assoc]
  simp only [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  -- The `m₁` terms agree after exchanging the two sums.
  have hA : (∑ x₁ : Q, ∑ x₂ : P, m₁ x x₂ * (ν₁ x₂ x₁ * ν₂ x₁ y)) =
      ∑ x₁ : P, ∑ i : Q, m₁ x x₁ * (ν₁ x₁ i * ν₂ i y) :=
    Finset.sum_comm
  -- The two `m₂` sums cancel: `(-1) ^ (ind x - indQ z - 1) = -(-1) ^ (indQ z - ind x)`.
  have hBC : (∑ x₁ : Q, ∑ x₂ : Q,
        (ind x - indQ x₂ - 1).negOnePow • (ν₁ x x₂ * (m₂ x₂ x₁ * ν₂ x₁ y))) +
      ∑ x₁ : Q, ∑ i : Q, (indQ x₁ - ind x).negOnePow • (ν₁ x x₁ * (m₂ x₁ i * ν₂ i y)) = 0 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [Int.negOnePow_sub_sub_one, Units.neg_smul, neg_add_cancel]
  -- The `m₃` terms agree: `(-1) ^ (indQ z - ind x) (-1) ^ (indQ z - indS w - 1)` is
  -- `(-1) ^ (ind x - indS w - 1)`.
  have hD : (∑ x₁ : Q, ∑ x₂ : S, ((indQ x₁ - ind x).negOnePow * (indQ x₁ - indS x₂ - 1).negOnePow) •
        (ν₁ x x₁ * (ν₂ x₁ x₂ * m₃ x₂ y))) =
      ∑ x₁ : S, ∑ x₂ : Q, (ind x - indS x₁ - 1).negOnePow • (ν₁ x x₂ * (ν₂ x₂ x₁ * m₃ x₁ y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    rw [(Int.negOnePow_mul_negOnePow_eq_iff _ _ (ind x - indS w - 1)).2 ⟨indQ z - ind x, by ring⟩]
  rw [hA, hD, add_assoc, ← add_assoc _ _ (∑ x₁ : S, ∑ x₂ : Q,
    (ind x - indS x₁ - 1).negOnePow • (ν₁ x x₂ * (ν₂ x₂ x₁ * m₃ x₁ y))), hBC, zero_add]

end MatMul

section MatrixForm

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {Q : Type uQ} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {d : A →ₗ[R] A}

/-- The continuation equation, in matrix form: `d ν = mP ν - τ(ν) mQ`, where `τ` is the sign
twist `Matrix.signTwist`. -/
theorem continuation_iff_map (ν : Matrix P Q A) (mP : Matrix P P A) (mQ : Matrix Q Q A) :
    (∀ x y, d (ν x y) =
      ∑ z, mP x z * ν z y + ∑ z, (ind x - indQ z - 1).negOnePow • (ν x z * mQ z y)) ↔
      ν.map d = mP * ν - ν.signTwist ind indQ * mQ := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.signTwist_apply,
    smul_mul_assoc, Int.negOnePow_sub_sub_one, Units.neg_smul, Finset.sum_neg_distrib,
    ← sub_eq_add_neg]

end MatrixForm

/-! ### Continuation cocycles -/

section Cocycle

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {Q : Type uQ} {S : Type uS} {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  [Fintype P] [Fintype Q] [Fintype S]
  {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A}

/-- A **continuation cocycle** from the twisting cocycle `mP` on `(P, ind)` to the twisting cocycle
`mQ` on `(Q, indQ)` (the source's Definition 1.10): a matrix `ν x y ∈ 𝒜 (indQ y - ind x)` with
`d (ν x y) = Σ_z mP x z * ν z y + Σ_z (-1) ^ (ind x - indQ z - 1) • (ν x z * mQ z y)`. -/
structure ContinuationCocycle (mP : TwistingCocycle 𝒜 d P ind) (mQ : TwistingCocycle 𝒜 d Q indQ)
    where
  /-- The entries of the continuation cocycle. -/
  ν : P → Q → A
  /-- The entry `ν x y` has cohomological degree `indQ y - ind x`. -/
  mem_graded : ∀ x y, ν x y ∈ 𝒜 (indQ y - ind x)
  /-- The continuation equation. -/
  continuation : ∀ x y, d (ν x y) =
    ∑ z, mP.m x z * ν z y + ∑ z, (ind x - indQ z - 1).negOnePow • (ν x z * mQ.m z y)

namespace ContinuationCocycle

variable {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {mS : TwistingCocycle 𝒜 d S indS}

@[ext]
theorem ext {ν₁ ν₂ : ContinuationCocycle mP mQ} (h : ∀ x y, ν₁.ν x y = ν₂.ν x y) : ν₁ = ν₂ := by
  obtain ⟨ν₁, _, _⟩ := ν₁
  obtain ⟨ν₂, _, _⟩ := ν₂
  obtain rfl : ν₁ = ν₂ := funext fun x ↦ funext fun y ↦ h x y
  rfl

/-- The zero matrix is a continuation cocycle between any two twisting cocycles. -/
instance : Zero (ContinuationCocycle mP mQ) where
  zero :=
    { ν := 0
      mem_graded := fun _ _ ↦ zero_mem _
      continuation := fun _ _ ↦ by simp }

@[simp]
theorem zero_ν : (0 : ContinuationCocycle mP mQ).ν = 0 :=
  (rfl)

/-- Over an algebra concentrated in cohomological degrees `≤ 0`, a continuation cocycle has no
entries strictly increasing the index: `ν x y` has degree `indQ y - ind x`. -/
theorem ν_eq_zero_of_lt_of_nonpos (ν : ContinuationCocycle mP mQ) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)
    {x : P} {y : Q} (hxy : ind x < indQ y) : ν.ν x y = 0 := by
  have hν := ν.mem_graded x y
  rw [h𝒜 _ (by omega)] at hν
  exact (Submodule.mem_bot R).1 hν

/-- The entries of a continuation cocycle between generators of equal index have degree zero. -/
theorem ν_mem_zero_of_eq (ν : ContinuationCocycle mP mQ) {x : P} {y : Q}
    (hxy : ind x = indQ y) : ν.ν x y ∈ 𝒜 0 := by
  have h := ν.mem_graded x y
  rwa [show indQ y - ind x = 0 by omega] at h

/-- For a continuation cocycle with no entries strictly increasing the index, the entries between
generators of equal index are cycles. -/
theorem d_ν_eq_zero_of_eq (ν : ContinuationCocycle mP mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) {x : P} {y : Q} (hxy : ind x = indQ y) :
    d (ν.ν x y) = 0 := by
  -- In the continuation equation every product passes through a generator whose index is
  -- strictly between theirs, so it vanishes.
  have h₁ : ∀ z, mP.m x z * ν.ν z y = 0 := fun z ↦ by
    rcases le_or_gt (ind x) (ind z) with h | h
    · rw [mP.one_sided x z h, zero_mul]
    · rw [hν z y (by omega), mul_zero]
  have h₂ : ∀ z, ν.ν x z * mQ.m z y = 0 := fun z ↦ by
    rcases le_or_gt (indQ z) (indQ y) with h | h
    · rw [mQ.one_sided z y h, mul_zero]
    · rw [hν x z (by omega), zero_mul]
  simp [ν.continuation x y, h₁, h₂]

/-- **The continuation equation at index difference one**, for a continuation cocycle with no
entries strictly increasing the index: between a generator `x` of index `q + 1` and a generator `y`
of index `q`, the differential of the entry is the difference of the products through the
generators of index `q` of `P` and through those of index `q + 1` of `Q`. -/
theorem d_ν_eq_sum_sub_sum_of_eq_add_one (ν : ContinuationCocycle mP mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) {x : P} {y : Q} (q : ℤ) (hx : ind x = q + 1)
    (hy : indQ y = q) :
    d (ν.ν x y) = ∑ z : {z : P // ind z = q}, mP.m x z * ν.ν z y -
      ∑ z : {z : Q // indQ z = q + 1}, ν.ν x z * mQ.m z y := by
  rw [ν.continuation x y, sub_eq_add_neg]
  congr 1
  · rw [← Finset.sum_subtype (Finset.univ.filter fun z ↦ ind z = q) (by simp)
      fun z ↦ mP.m x z * ν.ν z y]
    refine (Finset.sum_filter_of_ne fun z _ hz ↦ ?_).symm
    by_contra hne
    rcases le_or_gt (ind x) (ind z) with h | h
    · exact hz (by rw [mP.one_sided x z h, zero_mul])
    · exact hz (by rw [hν z y (by omega), mul_zero])
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_subtype (Finset.univ.filter fun z ↦ indQ z = q + 1)
      (by simp) fun z ↦ -(ν.ν x z * mQ.m z y), Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hz
    · rw [show ind x - indQ z - 1 = -1 by omega]
      simp
    · rcases le_or_gt (indQ z) q with h | h
      · rw [mQ.one_sided z y (by omega), mul_zero, smul_zero]
      · rw [hν x z (by omega), zero_mul, smul_zero]

variable [GradedAlgebra 𝒜]

/-- The Kronecker matrix, as a continuation cocycle from `m` to itself, for a differential with
`d 1 = 0`. -/
def refl [DecidableEq P] (hd : d 1 = 0) (m : TwistingCocycle 𝒜 d P ind) :
    ContinuationCocycle m m where
  ν := (1 : Matrix P P A)
  mem_graded := kronecker_mem_graded
  continuation := continuation_kronecker m.m hd

@[simp]
theorem refl_ν [DecidableEq P] (hd : d 1 = 0) (m : TwistingCocycle 𝒜 d P ind) :
    (refl hd m).ν = (1 : Matrix P P A) :=
  (rfl)

/-- The matrix product of continuation cocycles `mP → mQ` and `mQ → mS`, a continuation cocycle
`mP → mS`. -/
def comp (h : IsDGAlgebra 𝒜 d) (ν₁ : ContinuationCocycle mP mQ) (ν₂ : ContinuationCocycle mQ mS) :
    ContinuationCocycle mP mS where
  ν := Matrix.of ν₁.ν * Matrix.of ν₂.ν
  mem_graded := matMul_mem_graded ν₁.ν ν₂.ν ν₁.mem_graded ν₂.mem_graded
  continuation := continuation_matMul ν₁.ν ν₂.ν h mP.m mQ.m mS.m ν₁.mem_graded ν₁.continuation
    ν₂.continuation

@[simp]
theorem comp_ν (h : IsDGAlgebra 𝒜 d) (ν₁ : ContinuationCocycle mP mQ)
    (ν₂ : ContinuationCocycle mQ mS) : (ν₁.comp h ν₂).ν = Matrix.of ν₁.ν * Matrix.of ν₂.ν :=
  (rfl)

/-- The entries of a composite of continuation cocycles: the entry from `x` to `y` is the sum over
`z` of the entry of `ν₁` from `x` to `z` times the entry of `ν₂` from `z` to `y`. Unlike `comp_ν`,
it applies to nested composites one at a time, without wrapping a matrix product in `Matrix.of`. -/
theorem comp_ν_apply (h : IsDGAlgebra 𝒜 d) (ν₁ : ContinuationCocycle mP mQ)
    (ν₂ : ContinuationCocycle mQ mS) (x : P) (y : S) :
    (ν₁.comp h ν₂).ν x y = ∑ z, ν₁.ν x z * ν₂.ν z y := by
  simp only [comp_ν, Matrix.mul_apply, Matrix.of_apply]

/-- The Kronecker continuation cocycle is a left identity for the composition. -/
@[simp]
theorem refl_comp [DecidableEq P] (h : IsDGAlgebra 𝒜 d) (ν : ContinuationCocycle mP mQ) :
    (refl h.map_one_eq_zero mP).comp h ν = ν := by
  ext x y
  rw [comp_ν, refl_ν]
  exact congrFun (congrFun (Matrix.one_mul (Matrix.of ν.ν)) x) y

/-- The Kronecker continuation cocycle is a right identity for the composition. -/
@[simp]
theorem comp_refl [DecidableEq Q] (h : IsDGAlgebra 𝒜 d) (ν : ContinuationCocycle mP mQ) :
    ν.comp h (refl h.map_one_eq_zero mQ) = ν := by
  ext x y
  rw [comp_ν, refl_ν]
  exact congrFun (congrFun (Matrix.mul_one (Matrix.of ν.ν)) x) y

/-- The composition of continuation cocycles is associative. -/
theorem comp_assoc {T : Type uT} {indT : T → ℤ} [Fintype T] {mT : TwistingCocycle 𝒜 d T indT}
    (h : IsDGAlgebra 𝒜 d) (ν₁ : ContinuationCocycle mP mQ) (ν₂ : ContinuationCocycle mQ mS)
    (ν₃ : ContinuationCocycle mS mT) :
    (ν₁.comp h ν₂).comp h ν₃ = ν₁.comp h (ν₂.comp h ν₃) := by
  ext x y
  rw [comp_ν, comp_ν, comp_ν, comp_ν]
  exact congrFun (congrFun
    (Matrix.mul_assoc (Matrix.of ν₁.ν) (Matrix.of ν₂.ν) (Matrix.of ν₃.ν)) x) y

/-- The Kronecker continuation cocycle has no entries strictly increasing the index. -/
theorem refl_ν_eq_zero_of_lt [DecidableEq P] (hd : d 1 = 0) (m : TwistingCocycle 𝒜 d P ind)
    {x y : P} (hxy : ind x < ind y) : (refl hd m).ν x y = 0 := by
  rw [refl_ν, Matrix.one_apply_ne fun hxy' ↦ (hxy' ▸ hxy).false]

/-- **Action shifts add under composition.** If `ν₁` raises the action by at most `δ₁` and `ν₂`
by at most `δ₂`, their composite raises it by at most `δ₁ + δ₂`. -/
theorem comp_ν_eq_zero_of_add_lt {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {actP : P → Γ} {actQ : Q → Γ} {actS : S → Γ} (h : IsDGAlgebra 𝒜 d)
    (ν₁ : ContinuationCocycle mP mQ) (ν₂ : ContinuationCocycle mQ mS) {δ₁ δ₂ : Γ}
    (h₁ : ∀ x y, actP x + δ₁ < actQ y → ν₁.ν x y = 0)
    (h₂ : ∀ y z, actQ y + δ₂ < actS z → ν₂.ν y z = 0) {x : P} {z : S}
    (hxz : actP x + (δ₁ + δ₂) < actS z) : (ν₁.comp h ν₂).ν x z = 0 := by
  rw [comp_ν, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hxy : actP x + δ₁ < actQ y
  · rw [Matrix.of_apply, h₁ x y hxy, zero_mul]
  · have : actQ y + δ₂ < actS z := by
      calc actQ y + δ₂ ≤ actP x + δ₁ + δ₂ := by gcongr; exact not_lt.1 hxy
        _ < actS z := by rwa [add_assoc]
    rw [Matrix.of_apply, Matrix.of_apply, h₂ y z this, mul_zero]

section NonposComp

variable {m₁ m₂ m₃ : TwistingCocycle 𝒜 d P ind} {h : IsDGAlgebra 𝒜 d}

omit [GradedAlgebra 𝒜] in
/-- Over a nonpositively graded algebra, **a product `ν₁ x z * ν₂ z y` between generators `x` and
`y` of equal index vanishes through every `z ≠ x`**, when `ν₁` vanishes between distinct
generators of equal index: if `ind z ≠ ind x`, one of the two factors strictly increases the
index. -/
theorem ν_mul_ν_eq_zero_of_nonpos (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) (ν₁ : ContinuationCocycle m₁ m₂)
    (ν₂ : ContinuationCocycle m₂ m₃) (hν₁ : ∀ x y, ind x = ind y → x ≠ y → ν₁.ν x y = 0)
    {x y z : P} (hxy : ind x = ind y) (hzx : z ≠ x) : ν₁.ν x z * ν₂.ν z y = 0 := by
  rcases lt_trichotomy (ind x) (ind z) with hxz | hxz | hxz
  · rw [ν₁.ν_eq_zero_of_lt_of_nonpos h𝒜 hxz, zero_mul]
  · rw [hν₁ x z hxz (Ne.symm hzx), zero_mul]
  · rw [ν₂.ν_eq_zero_of_lt_of_nonpos h𝒜 (hxy ▸ hxz), mul_zero]

/-- **The composite of continuation cocycles vanishing between distinct generators of equal index
vanishes there too**, over a nonpositively graded algebra: a product `ν₁ x z * ν₂ z y` through a
generator `z` of a different index has a factor that strictly increases the index. -/
theorem comp_ν_eq_zero_of_nonpos (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)
    (ν₁ : ContinuationCocycle m₁ m₂) (ν₂ : ContinuationCocycle m₂ m₃)
    (hν₁ : ∀ x y, ind x = ind y → x ≠ y → ν₁.ν x y = 0)
    (hν₂ : ∀ x y, ind x = ind y → x ≠ y → ν₂.ν x y = 0) {x y : P} (hxy : ind x = ind y)
    (hne : x ≠ y) : (ν₁.comp h ν₂).ν x y = 0 := by
  simp only [comp_ν, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hzx : z = x
  · rw [hzx, hν₂ x y hxy hne, mul_zero]
  · exact ν_mul_ν_eq_zero_of_nonpos h𝒜 ν₁ ν₂ hν₁ hxy hzx

/-- **The diagonal of a composite of continuation cocycles is the product of the diagonals**, over a
nonpositively graded algebra, when the first cocycle vanishes between distinct generators of equal
index. -/
theorem comp_ν_self_of_nonpos (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)
    (ν₁ : ContinuationCocycle m₁ m₂) (ν₂ : ContinuationCocycle m₂ m₃)
    (hν₁ : ∀ x y, ind x = ind y → x ≠ y → ν₁.ν x y = 0) (x : P) :
    (ν₁.comp h ν₂).ν x x = ν₁.ν x x * ν₂.ν x x := by
  simp only [comp_ν, Matrix.mul_apply, Matrix.of_apply]
  exact Finset.sum_eq_single x (fun z _ hzx ↦ ν_mul_ν_eq_zero_of_nonpos h𝒜 ν₁ ν₂ hν₁ rfl hzx)
    (by simp)

end NonposComp

section AddCommMonoid

variable [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

/-- The Kronecker continuation cocycle induces the identity. -/
theorem continuationMap_refl [DecidableEq P] (hd : d 1 = 0) (m : TwistingCocycle 𝒜 d P ind) :
    continuationMap R M (refl hd m).ν = LinearMap.id :=
  continuationMap_kronecker

/-- The composite continuation cocycle induces the composite of the continuation maps. -/
theorem continuationMap_comp (h : IsDGAlgebra 𝒜 d) (ν₁ : ContinuationCocycle mP mQ)
    (ν₂ : ContinuationCocycle mQ mS) :
    continuationMap R M (ν₁.comp h ν₂).ν =
      (continuationMap R M ν₂.ν).comp (continuationMap R M ν₁.ν) :=
  continuationMap_matMul ν₁.ν ν₂.ν

variable {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The continuation map of a continuation cocycle preserves the total degree. -/
theorem continuationMap_mem_twistedTotalGrading (ν : ContinuationCocycle mP mQ) {n : ℤ}
    {f : P → M} (hf : f ∈ twistedTotalGrading ℳ ind n) :
    continuationMap R M ν.ν f ∈ twistedTotalGrading ℳ indQ n :=
  TauCeti.continuationMap_mem_twistedTotalGrading ν.ν ν.mem_graded hf

end AddCommMonoid

variable [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} {h : IsDGAlgebra 𝒜 d}

/-- **The continuation map of a continuation cocycle is a chain map** between the twisted
complexes of a differential graded right module. -/
theorem continuationMap_twistedDifferential (ν : ContinuationCocycle mP mQ)
    (hM : IsDGRightModule h ℳ dM) (f : P → M) :
    continuationMap R M ν.ν (twistedDifferential mP.m ℳ dM f) =
      twistedDifferential mQ.m ℳ dM (continuationMap R M ν.ν f) :=
  TauCeti.continuationMap_twistedDifferential ν.ν mP.m mQ.m dM ν.mem_graded ν.continuation hM f

section Reindex

variable {P' : Type*} {Q' : Type*} [Fintype P'] [Fintype Q'] {ind' : P' → ℤ} {indQ' : Q' → ℤ}
  {mP' : TwistingCocycle 𝒜 d P' ind'} {mQ' : TwistingCocycle 𝒜 d Q' indQ'}

/-- **Reindexing a continuation cocycle.** Let `eP : P' ≃ P` and `eQ : Q' ≃ Q` identify the
generators of twisting cocycles `mP'` and `mQ'` with those of `mP` and `mQ`, carrying the entries of
`mP'` and `mQ'` to those of `mP` and `mQ`, and the gradings to those of `mP` and `mQ` moved by the
same constant `c`. Then the entries `ν (eP x) (eQ y)` of a continuation cocycle `ν` from `mP` to
`mQ` form a continuation cocycle from `mP'` to `mQ'`: the degree conditions and the signs of the
continuation equation involve the gradings only through differences. -/
def reindex (ν : ContinuationCocycle mP mQ) (eP : P' ≃ P) (eQ : Q' ≃ Q) (c : ℤ)
    (hind : ∀ x, ind' x = ind (eP x) + c) (hindQ : ∀ y, indQ' y = indQ (eQ y) + c)
    (hmP : ∀ x x', mP'.m x x' = mP.m (eP x) (eP x'))
    (hmQ : ∀ y y', mQ'.m y y' = mQ.m (eQ y) (eQ y')) :
    ContinuationCocycle mP' mQ' where
  ν x y := ν.ν (eP x) (eQ y)
  mem_graded x y := by
    rw [hindQ, hind, add_sub_add_right_eq_sub]
    exact ν.mem_graded _ _
  continuation x y := by
    rw [ν.continuation]
    congr 1
    · exact (Fintype.sum_equiv eP _ _ fun z ↦ by rw [hmP]).symm
    · exact (Fintype.sum_equiv eQ _ _ fun z ↦ by
        rw [hmQ, hind, hindQ, add_sub_add_right_eq_sub]).symm

omit [GradedAlgebra 𝒜] in
@[simp]
theorem reindex_ν (ν : ContinuationCocycle mP mQ) (eP : P' ≃ P) (eQ : Q' ≃ Q) (c : ℤ)
    (hind : ∀ x, ind' x = ind (eP x) + c) (hindQ : ∀ y, indQ' y = indQ (eQ y) + c)
    (hmP : ∀ x x', mP'.m x x' = mP.m (eP x) (eP x'))
    (hmQ : ∀ y y', mQ'.m y y' = mQ.m (eQ y) (eQ y')) (x : P') (y : Q') :
    (ν.reindex eP eQ c hind hindQ hmP hmQ).ν x y = ν.ν (eP x) (eQ y) :=
  (rfl)

end Reindex

end ContinuationCocycle

end Cocycle

end TauCeti
