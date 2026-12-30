/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Contraction of the exterior algebra by an alternating form

Let `B` be an alternating bilinear form on a module `M` over a commutative ring `R`. The
**contraction** by `B` is the linear endomorphism `κ` of the exterior algebra of `M`, of degree
`-2`, given on a wedge of vectors by

`κ (v₁ ∧ ⋯ ∧ vₙ) = ∑_{a < b} (-1) ^ (a + b - 1) B (v_a, v_b) • v₁ ∧ ⋯ ∧ v̂_a ∧ ⋯ ∧ v̂_b ∧ ⋯ ∧ vₙ`.

It is determined by `κ 1 = 0` and the recursion `κ (v ∧ x) = v ∧ κ x + B (v, ·) ⌋ x`, where `⌋` is
the contraction of the exterior algebra by a linear functional; this is how it is constructed.
Each unordered pair of vectors occurs once in the sum, so no division by two is involved, and the
construction makes sense over any commutative ring.

An isometry of alternating forms commutes with the contractions
(`LinearMap.BilinForm.IsAlt.exteriorContraction_map`). In particular, the contraction by the
standard symplectic form is equivariant for the symplectic group.

## Main definitions

* `LinearMap.BilinForm.IsAlt.exteriorContraction`: the contraction of the exterior algebra by an
  alternating form.

## Main results

* `LinearMap.BilinForm.IsAlt.exteriorContraction_ι_mul`: the recursion on a left vector factor.
* `LinearMap.BilinForm.IsAlt.exteriorContraction_ιMulti`: the sum over pairs of deleted vectors.
* `LinearMap.BilinForm.IsAlt.exteriorContraction_ιMulti_eq_zero`: the contraction kills a wedge of
  pairwise orthogonal vectors.
* `LinearMap.BilinForm.IsAlt.exteriorContraction_mem_exteriorPower`: the contraction has degree
  `-2`.
* `LinearMap.BilinForm.IsAlt.exteriorContraction_ι_mul_ι_mul`: the commutator of the contraction
  with exterior multiplication by `a ∧ b`.
* `LinearMap.BilinForm.IsAlt.exteriorContraction_map`: naturality for isometries.

## References

* N. Bourbaki, *Algebra*, Chapter III, §11, for contractions of the exterior algebra.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, GTM 129 (1991), §17.2, for the
  contraction by a symplectic form.
-/

public section

noncomputable section

open CliffordAlgebra

namespace LinearMap.BilinForm.IsAlt

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N}

/-- The step `(x, y) ↦ v ∧ y + B (v, ·) ⌋ x` of the recursion defining the contraction by `B`. -/
private def exteriorContractionAux (B : LinearMap.BilinForm R M) :
    M →ₗ[R] ExteriorAlgebra R M × ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  (LinearMap.lcomp R _ (LinearMap.snd R _ _)).comp
      ((LinearMap.mul R (ExteriorAlgebra R M)).comp (ExteriorAlgebra.ι R)) +
    (LinearMap.lcomp R _ (LinearMap.fst R _ _)).comp
      ((contractLeft (Q := (0 : QuadraticForm R M))).comp B)

private theorem exteriorContractionAux_apply (v : M)
    (p : ExteriorAlgebra R M × ExteriorAlgebra R M) :
    exteriorContractionAux B v p = ExteriorAlgebra.ι R v * p.2 +
      contractLeft (Q := (0 : QuadraticForm R M)) (B v) p.1 :=
  rfl

/-- The **contraction of the exterior algebra by an alternating form** `B`: the linear map of
degree `-2` with `κ 1 = 0` and `κ (v ∧ x) = v ∧ κ x + B (v, ·) ⌋ x`. On a wedge of vectors it is the
signed sum over the pairs of deleted vectors, see
`LinearMap.BilinForm.IsAlt.exteriorContraction_ιMulti`. -/
def exteriorContraction (hB : B.IsAlt) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  foldr' (0 : QuadraticForm R M) (exteriorContractionAux B)
    (fun v x y ↦ by
      simp only [exteriorContractionAux_apply, mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
        contractLeft_ι_mul, hB v]
      simp) 0

variable (hB : B.IsAlt)

@[simp]
theorem exteriorContraction_algebraMap (r : R) :
    hB.exteriorContraction (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  rw [exteriorContraction, foldr'_algebraMap, smul_zero]

@[simp]
theorem exteriorContraction_one : hB.exteriorContraction 1 = 0 := by
  simpa using hB.exteriorContraction_algebraMap 1

/-- The recursion defining the contraction: `κ (v ∧ x) = v ∧ κ x + B (v, ·) ⌋ x`. -/
@[simp]
theorem exteriorContraction_ι_mul (v : M) (x : ExteriorAlgebra R M) :
    hB.exteriorContraction (ExteriorAlgebra.ι R v * x) =
      ExteriorAlgebra.ι R v * hB.exteriorContraction x +
        contractLeft (Q := (0 : QuadraticForm R M)) (B v) x := by
  rw [exteriorContraction, foldr'_ι_mul, exteriorContractionAux_apply]

@[simp]
theorem exteriorContraction_ι (v : M) :
    hB.exteriorContraction (ExteriorAlgebra.ι R v) = 0 := by
  simpa using hB.exteriorContraction_ι_mul v 1

/-- On two vectors the contraction is the form itself: `κ (v ∧ w) = B (v, w)`. -/
theorem exteriorContraction_ι_mul_ι (v w : M) :
    hB.exteriorContraction (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) =
      algebraMap R (ExteriorAlgebra R M) (B v w) := by
  simp

/-- The contraction by an alternating form commutes with the contraction by a linear functional. -/
theorem exteriorContraction_contractLeft (d : Module.Dual R M) (x : ExteriorAlgebra R M) :
    hB.exteriorContraction (contractLeft (Q := (0 : QuadraticForm R M)) d x) =
      contractLeft (Q := (0 : QuadraticForm R M)) d (hB.exteriorContraction x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    simp only [contractLeft_ι_mul, map_sub, map_smul, map_add, exteriorContraction_ι_mul, hx,
      contractLeft_comm d (B v)]
    abel

/-- **Isometries commute with the contractions.** If `C (f v, f w) = B (v, w)`, then the map of
exterior algebras induced by `f` carries the contraction by `B` to the contraction by `C`. -/
theorem exteriorContraction_map (hC : C.IsAlt) (f : M →ₗ[R] N)
    (hf : ∀ v w, C (f v) (f w) = B v w) (x : ExteriorAlgebra R M) :
    hC.exteriorContraction (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (hB.exteriorContraction x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    have hcomp : C (f v) ∘ₗ f = B v := LinearMap.ext (hf v)
    simp only [map_mul, map_add, ExteriorAlgebra.map_apply_ι, exteriorContraction_ι_mul, hx,
      ExteriorAlgebra.contractLeft_map, hcomp]

/-- **The commutator of the contraction with exterior multiplication by a two-vector**:
`κ (a ∧ b ∧ x) = a ∧ b ∧ κ x + B (a, b) x + a ∧ (B (b, ·) ⌋ x) - b ∧ (B (a, ·) ⌋ x)`. -/
theorem exteriorContraction_ι_mul_ι_mul (a b : M) (x : ExteriorAlgebra R M) :
    hB.exteriorContraction (ExteriorAlgebra.ι R a * (ExteriorAlgebra.ι R b * x)) =
      ExteriorAlgebra.ι R a * (ExteriorAlgebra.ι R b * hB.exteriorContraction x) + B a b • x +
        ExteriorAlgebra.ι R a * contractLeft (Q := (0 : QuadraticForm R M)) (B b) x -
        ExteriorAlgebra.ι R b * contractLeft (Q := (0 : QuadraticForm R M)) (B a) x := by
  simp only [exteriorContraction_ι_mul, contractLeft_ι_mul, mul_add]
  abel

/-! ### The formula on a wedge of vectors -/

/-- **The contraction on a wedge of vectors** is the signed sum over the pairs of deleted vectors.
A pair of positions of `Fin (n + 2)` is written as `(a, b.succ)` with `a ≤ b`; then the vector at
`b.succ` has position `b` once the one at `a` is deleted. In terms of positions counted from one,
the sign `(-1) ^ (a + b)` is `(-1) ^ (p + q - 1)` for the pair `p < q`. -/
theorem exteriorContraction_ιMulti {n : ℕ} (v : Fin (n + 2) → M) :
    hB.exteriorContraction (ExteriorAlgebra.ιMulti R (n + 2) v) =
      ∑ a : Fin (n + 1), ∑ b ∈ Finset.Ici a,
        ((-1 : R) ^ (a + b : ℕ) * B (v a.castSucc) (v b.succ)) •
          ExteriorAlgebra.ιMulti R n (b.removeNth (a.castSucc.removeNth v)) := by
  simp only [← Finset.filter_le_eq_Ici, Finset.sum_filter]
  induction n with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail, Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    -- The pairs containing the first vector come from `B (x, ·) ⌋ ·`, the others from the
    -- recursive call on the remaining vectors.
    induction v using Fin.consCases with | _ x w
    rw [← ExteriorAlgebra.ι_mul_ιMulti, exteriorContraction_ι_mul, ih,
      TauCeti.ExteriorAlgebra.contractLeft_ιMulti, add_comm]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [Fin.sum_univ_succ]
      simp [Finset.mul_sum, Fin.removeNth_succ_cons, pow_add, Matrix.vecTail]

/-- **The contraction kills the wedges of pairwise orthogonal vectors**, for instance of vectors in
an isotropic subspace. -/
theorem exteriorContraction_ιMulti_eq_zero {n : ℕ} {v : Fin n → M}
    (hv : ∀ i j, i < j → B (v i) (v j) = 0) :
    hB.exteriorContraction (ExteriorAlgebra.ιMulti R n v) = 0 := by
  match n with
  | 0 => simp
  | 1 => simp [ExteriorAlgebra.ιMulti_apply]
  | n + 2 =>
    rw [exteriorContraction_ιMulti]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    rw [hv _ _ (Fin.castSucc_lt_succ_iff.2 (Finset.mem_Ici.1 hb)), mul_zero, zero_smul]

/-! ### The degree -/

/-- The contraction vanishes in the degrees `0` and `1`. -/
theorem exteriorContraction_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) : hB.exteriorContraction x = 0 := by
  rw [← exteriorPower.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact hB.exteriorContraction_ιMulti_eq_zero fun i j hij ↦ by omega
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- The contraction lowers the degree by two. -/
theorem exteriorContraction_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^(n + 2) M) : hB.exteriorContraction x ∈ ⋀[R]^n M := by
  rw [← exteriorPower.ιMulti_span_fixedDegree] at hx
  refine (Submodule.span_le (p := (⋀[R]^n M).comap hB.exteriorContraction)).2 ?_ hx
  rintro _ ⟨v, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, exteriorContraction_ιMulti]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _
    (exteriorPower.ιMulti R n _).property

end LinearMap.BilinForm.IsAlt
