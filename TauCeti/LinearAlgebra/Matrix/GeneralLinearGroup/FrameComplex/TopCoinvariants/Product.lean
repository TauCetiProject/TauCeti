/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Ring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.TopCoinvariants.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.BlockSum
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# The product on the top homology of the complexes of frames

Let `R` be a ring satisfying the rank condition (`RankCondition`), for instance a nontrivial
commutative ring, and let `Sₙ(R)` be the coinvariants of the top homology of the complex of
unimodular frames of `Rⁿ` (`TauCeti.topFrameCoinvariants`). The direct sum of a frame of `Rⁿ` with
`n` columns and a frame of `Rᵐ` with `m` columns is a frame of `Rⁿ⁺ᵐ` with `n + m` columns. This
file shows that it induces Suslin's associative product `Sₙ(R) × Sₘ(R) → Sₙ₊ₘ(R)`, whose unit is the
class of the empty frame, so that `⨁ₙ Sₙ(R)` is a graded ring.

A chain is a cycle exactly when the chain on words formed by the columns of its frames has no
boundary (`TauCeti.mem_range_topFrameHomologyι_iff`), and the direct sum of frames becomes the
concatenation of words. Hence the product of two cycles is a cycle by the Leibniz rule
`TauCeti.wordBoundary_wordConcat`, and the associativity of the product is that of concatenation.
The product passes to the coinvariants because the direct sum of frames is equivariant for the block
sum `GL_n(R) × GL_m(R) → GL_{n+m}(R)`.

If `R` is commutative, products of the classes `⟨a₁, …, aₙ⟩` (`TauCeti.topFrameClass`) are computed
by coning off cycles (`TauCeti.mk_eq_sum_smul_topFrameClass`). For example

`⟨a⟩ ⟨b⟩ = ⟨a, b⟩ - ⟨1, b⟩ - ⟨a, 1⟩ + ⟨1, 1⟩`,

so `⟨a⟩ ⟨b⟩` is in general not `⟨a, b⟩`: for `a = b = 1` the product vanishes, but `⟨1, 1⟩` does not
if `k` is nontrivial (`TauCeti.topFrameClass_ne_zero`).

## Main definitions

* `TauCeti.generalPositionBlockSum A B`: the direct sum of two frames.
* `TauCeti.topFrameHomologyMul k R n m`: the product on the top homology.
* `TauCeti.topFrameCoinvariantsMul k R n m`: the product `Sₙ(R) × Sₘ(R) → Sₙ₊ₘ(R)`.
* `TauCeti.topFrameCoinvariantsOne k R`: its unit, the class of the empty frame.
* The instances `DirectSum.GRing (topFrameCoinvariants k R)` and
  `DirectSum.GAlgebra k (topFrameCoinvariants k R)`, which make `⨁ₙ Sₙ(R)` a ring and a
  `k`-algebra.
* `TauCeti.topFrameCoinvariantsEMul k R n`: multiplication by `e = ⟨1, 1⟩`, a map
  `Sₙ(R) → Sₙ₊₂(R)`.

## Main results

* `TauCeti.topFrameHomologyι_topFrameHomologyMul`: the cycle of a product.
* `TauCeti.topFrameCoinvariantsMul_one_left`, `TauCeti.topFrameCoinvariantsMul_one_right`,
  `TauCeti.topFrameCoinvariantsMul_assoc`: the unit laws and associativity.
* `TauCeti.mk_eq_smul_topFrameCoinvariantsOne`: the classes for `n = 0` in terms of the unit, which
  over a commutative ring is the class `⟨⟩` (`TauCeti.topFrameCoinvariantsOne_eq_topFrameClass`).
* `TauCeti.topFrameCoinvariantsMul_degree_zero_left`,
  `TauCeti.topFrameCoinvariantsMul_degree_zero_right`: over a nontrivial commutative ring, the
  product with an element of `S₀(R) ≅ k` is the scalar multiplication.
* `TauCeti.topFrameCoinvariantsMul_mk_mk_eq_sum`: the product of the classes of two cycles in terms
  of the classes `⟨a₁, …, aₙ₊ₘ⟩`.
* `TauCeti.topFrameCoinvariantsMul_topFrameClass_singleton_singleton`: the formula for `⟨a⟩ ⟨b⟩`.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

universe u w

/-! ### Direct sums of frames -/

section BlockSum

variable {R : Type u} [Ring R] {n m : ℕ}

/-- The **direct sum** of a frame `A` of `Rⁿ` with `n` columns and a frame `B` of `Rᵐ` with `m`
columns: the frame of `Rⁿ⁺ᵐ` formed by the columns of `A`, in the first `n` coordinates, followed by
those of `B`, in the last `m`. -/
def generalPositionBlockSum (A : (generalPositionSystem R (Fin n)).carrier n)
    (B : (generalPositionSystem R (Fin m)).carrier m) :
    (generalPositionSystem R (Fin (n + m))).carrier (n + m) :=
  ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B), by
    rw [mem_generalPositionSystem_carrier_iff_of_le (by simp), reindex_apply,
      submatrix_equiv_mem_unimodularFrames_iff, fromBlocks_zero_zero_mem_unimodularFrames_iff]
    exact ⟨(mem_generalPositionSystem_carrier_iff_of_le (by simp)).1 A.property,
      (mem_generalPositionSystem_carrier_iff_of_le (by simp)).1 B.property⟩⟩

@[simp]
theorem coe_generalPositionBlockSum (A : (generalPositionSystem R (Fin n)).carrier n)
    (B : (generalPositionSystem R (Fin m)).carrier m) :
    (generalPositionBlockSum A B : Matrix (Fin (n + m)) (Fin (n + m)) R) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (A : Matrix (Fin n) (Fin n) R) 0 0 (B : Matrix (Fin m) (Fin m) R)) :=
  (rfl)

/-- The block sum `g ⊞ h` acts on direct sums of frames componentwise. -/
theorem blockSumGL_smul_generalPositionBlockSum (g : GL (Fin n) R) (h : GL (Fin m) R)
    (A : (generalPositionSystem R (Fin n)).carrier n)
    (B : (generalPositionSystem R (Fin m)).carrier m) :
    blockSumGL R (g, h) • generalPositionBlockSum A B =
      generalPositionBlockSum (g • A) (h • B) := by
  refine Subtype.ext ?_
  simp only [ColumnSystem.coe_smul, MonoidHom.id_apply, coe_generalPositionBlockSum,
    coe_blockSumGL, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp

/-- The word of the columns of a direct sum is the concatenation of those of the summands, their
letters extended by zero. -/
private theorem ofFn_col_generalPositionBlockSum (A : (generalPositionSystem R (Fin n)).carrier n)
    (B : (generalPositionSystem R (Fin m)).carrier m) :
    List.ofFn (generalPositionBlockSum A B : Matrix (Fin (n + m)) (Fin (n + m)) R).col =
      (List.ofFn (A : Matrix (Fin n) (Fin n) R).col).map (Fin.append · (0 : Fin m → R)) ++
        (List.ofFn (B : Matrix (Fin m) (Fin m) R).col).map (Fin.append (0 : Fin n → R)) := by
  rw [List.map_ofFn, List.map_ofFn, ← List.ofFn_fin_append]
  congr 1
  ext j i
  cases j using Fin.addCases <;> cases i using Fin.addCases <;> simp

end BlockSum

/-! ### The product on the top homology -/

section Homology

section ChainMul

variable (k : Type w) [CommSemiring k] (R : Type u) [Ring R] (n m : ℕ)

/-- The direct sum of frames, extended bilinearly to chains. -/
def generalPositionChainMul :
    MonoidAlgebra k ((generalPositionSystem R (Fin n)).carrier n) →ₗ[k]
      MonoidAlgebra k ((generalPositionSystem R (Fin m)).carrier m) →ₗ[k]
        MonoidAlgebra k ((generalPositionSystem R (Fin (n + m))).carrier (n + m)) :=
  (MonoidAlgebra.basis _ k).constr k fun A ↦
    MonoidAlgebra.mapDomainLinearMap k k (generalPositionBlockSum A)

variable {R n m} in
@[simp]
theorem generalPositionChainMul_single_single (A : (generalPositionSystem R (Fin n)).carrier n)
    (B : (generalPositionSystem R (Fin m)).carrier m) (r s : k) :
    generalPositionChainMul k R n m (MonoidAlgebra.single A r) (MonoidAlgebra.single B s) =
      MonoidAlgebra.single (generalPositionBlockSum A B) (r * s) := by
  simp [generalPositionChainMul, MonoidAlgebra.basis_constr_single]

end ChainMul

variable (k : Type w) [CommRing k] (R : Type u) [Ring R] (n m : ℕ)

private theorem wordChain_generalPositionChainMul
    (x : MonoidAlgebra k ((generalPositionSystem R (Fin n)).carrier n))
    (y : MonoidAlgebra k ((generalPositionSystem R (Fin m)).carrier m)) :
    ColumnSystem.wordChain _ k (n + m) (generalPositionChainMul k R n m x y) =
      wordConcat k (Fin (n + m) → R)
        ((ColumnSystem.wordChain _ k n x).mapDomain (List.map (Fin.append · 0)))
        ((ColumnSystem.wordChain _ k m y).mapDomain (List.map (Fin.append 0))) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, Finsupp.mapDomain_add, hx, hx']
  | single A r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, Finsupp.mapDomain_add, hy, hy']
    | single B s =>
      rw [generalPositionChainMul_single_single]
      simp only [ColumnSystem.wordChain_single, Finsupp.mapDomain_single,
        wordConcat_single_single, ofFn_col_generalPositionBlockSum]

variable {k R n m} in
private theorem generalPositionChainMul_ρ_ρ (g : GL (Fin n) R) (h : GL (Fin m) R)
    (x : MonoidAlgebra k ((generalPositionSystem R (Fin n)).carrier n))
    (y : MonoidAlgebra k ((generalPositionSystem R (Fin m)).carrier m)) :
    generalPositionChainMul k R n m (Representation.ofMulAction k _ _ g x)
        (Representation.ofMulAction k _ _ h y) =
      Representation.ofMulAction k _ _ (blockSumGL R (g, h))
        (generalPositionChainMul k R n m x y) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single A r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single B s => simp [blockSumGL_smul_generalPositionBlockSum]

variable [RankCondition R]

/-- The chain on words of columns underlying a class in the top homology. -/
private def topWord : topFrameHomology k R n →ₗ[k] (List (Fin n → R) →₀ k) :=
  ColumnSystem.wordChain _ k n ∘ₗ (topFrameHomologyι k R n).hom.toLinearMap

private theorem topWord_apply (x : topFrameHomology k R n) :
    topWord k R n x = ColumnSystem.wordChain _ k n ((topFrameHomologyι k R n).hom x) :=
  (rfl)

private theorem topWord_injective : Function.Injective (topWord k R n) :=
  (ColumnSystem.wordChain_injective _ k n).comp (topFrameHomologyι_injective k R n)

private theorem wordBoundary_topWord (x : topFrameHomology k R n) :
    wordBoundary k (Fin n → R) (topWord k R n x) = 0 :=
  (mem_range_topFrameHomologyι_iff k R n).1 ⟨x, rfl⟩

private theorem topWord_mem_supported (x : topFrameHomology k R n) :
    topWord k R n x ∈ Finsupp.supported k k {l | l.length = n} :=
  ColumnSystem.wordChain_mem_supported _ k _

private theorem generalPositionChainMul_mem_range (x : topFrameHomology k R n)
    (y : topFrameHomology k R m) :
    generalPositionChainMul k R n m ((topFrameHomologyι k R n).hom x)
      ((topFrameHomologyι k R m).hom y) ∈
        LinearMap.range (topFrameHomologyι k R (n + m)).hom.toLinearMap := by
  rw [mem_range_topFrameHomologyι_iff, wordChain_generalPositionChainMul,
    ← topWord_apply, ← topWord_apply, wordBoundary_wordConcat k (p := n)
      (Finsupp.mapDomain_mem_supported k (topWord_mem_supported k R n x)
        fun l hl ↦ by simpa using hl),
    wordBoundary_mapDomain_map, wordBoundary_mapDomain_map, wordBoundary_topWord,
    wordBoundary_topWord]
  simp

/-- The **product on the top homology of the complexes of frames**, induced by the direct sum of
frames: by the Leibniz rule the product of two cycles is a cycle. -/
def topFrameHomologyMul :
    topFrameHomology k R n →ₗ[k] topFrameHomology k R m →ₗ[k] topFrameHomology k R (n + m) :=
  LinearMap.codRestrict₂
    ((generalPositionChainMul k R n m).compl₁₂ (topFrameHomologyι k R n).hom.toLinearMap
      (topFrameHomologyι k R m).hom.toLinearMap)
    (topFrameHomologyι k R (n + m)).hom.toLinearMap (topFrameHomologyι_injective k R (n + m))
    (generalPositionChainMul_mem_range k R n m)

variable {k R n m}

/-- The product of two classes in the top homology is, as a cycle, the product of their cycles. -/
@[simp]
theorem topFrameHomologyι_topFrameHomologyMul (x : topFrameHomology k R n)
    (y : topFrameHomology k R m) :
    (topFrameHomologyι k R (n + m)).hom (topFrameHomologyMul k R n m x y) =
      generalPositionChainMul k R n m ((topFrameHomologyι k R n).hom x)
        ((topFrameHomologyι k R m).hom y) :=
  LinearMap.codRestrict₂_apply _ (topFrameHomologyι k R (n + m)).hom.toLinearMap _ _ x y

private theorem topWord_topFrameHomologyMul (x : topFrameHomology k R n)
    (y : topFrameHomology k R m) :
    topWord k R (n + m) (topFrameHomologyMul k R n m x y) =
      wordConcat k (Fin (n + m) → R)
        ((topWord k R n x).mapDomain (List.map (Fin.append · 0)))
        ((topWord k R m y).mapDomain (List.map (Fin.append 0))) := by
  rw [topWord_apply, topFrameHomologyι_topFrameHomologyMul, wordChain_generalPositionChainMul,
    topWord_apply, topWord_apply]

/-- The product on the top homology is equivariant for the block sum of matrices. -/
theorem topFrameHomologyMul_ρ_ρ (g : GL (Fin n) R) (h : GL (Fin m) R)
    (x : topFrameHomology k R n) (y : topFrameHomology k R m) :
    topFrameHomologyMul k R n m ((topFrameHomology k R n).ρ g x)
        ((topFrameHomology k R m).ρ h y) =
      (topFrameHomology k R (n + m)).ρ (blockSumGL R (g, h))
        (topFrameHomologyMul k R n m x y) := by
  apply topFrameHomologyι_injective k R (n + m)
  rw [topFrameHomologyι_topFrameHomologyMul, Rep.hom_comm_apply, Rep.hom_comm_apply,
    Rep.hom_comm_apply, topFrameHomologyι_topFrameHomologyMul]
  exact generalPositionChainMul_ρ_ρ g h _ _

end Homology

/-! ### The product on the coinvariants -/

section Coinvariants

variable (k : Type w) [CommRing k] (R : Type u) [Ring R] [RankCondition R] (n m : ℕ)

private theorem mk_topFrameHomologyMul_ρ_left (g : GL (Fin n) R) (x : topFrameHomology k R n)
    (y : topFrameHomology k R m) :
    Representation.Coinvariants.mk (topFrameHomology k R (n + m)).ρ
        (topFrameHomologyMul k R n m ((topFrameHomology k R n).ρ g x) y) =
      Representation.Coinvariants.mk _ (topFrameHomologyMul k R n m x y) := by
  simpa using congrArg (Representation.Coinvariants.mk (topFrameHomology k R (n + m)).ρ)
    (topFrameHomologyMul_ρ_ρ g 1 x y)

private theorem mk_topFrameHomologyMul_ρ_right (h : GL (Fin m) R) (x : topFrameHomology k R n)
    (y : topFrameHomology k R m) :
    Representation.Coinvariants.mk (topFrameHomology k R (n + m)).ρ
        (topFrameHomologyMul k R n m x ((topFrameHomology k R m).ρ h y)) =
      Representation.Coinvariants.mk _ (topFrameHomologyMul k R n m x y) := by
  simpa using congrArg (Representation.Coinvariants.mk (topFrameHomology k R (n + m)).ρ)
    (topFrameHomologyMul_ρ_ρ 1 h x y)

/-- **Suslin's product** `Sₙ(R) × Sₘ(R) → Sₙ₊ₘ(R)` on the coinvariants of the top homology of the
complexes of frames, induced by the direct sum of frames. -/
def topFrameCoinvariantsMul :
    topFrameCoinvariants k R n →ₗ[k] topFrameCoinvariants k R m →ₗ[k]
      topFrameCoinvariants k R (n + m) :=
  (Representation.Coinvariants.lift _ (Representation.Coinvariants.lift _
    ((topFrameHomologyMul k R n m).compr₂ (Representation.Coinvariants.mk _))
    fun g ↦ LinearMap.ext₂ fun x y ↦ mk_topFrameHomologyMul_ρ_left k R n m g x y).flip
    fun h ↦ LinearMap.ext fun y ↦ Representation.Coinvariants.hom_ext <| LinearMap.ext fun x ↦
      mk_topFrameHomologyMul_ρ_right k R n m h x y).flip

variable {k R n m}

/-- The product of the classes of two elements of the top homology is that of their product. -/
@[simp]
theorem topFrameCoinvariantsMul_mk_mk (x : topFrameHomology k R n) (y : topFrameHomology k R m) :
    topFrameCoinvariantsMul k R n m (Representation.Coinvariants.mk _ x)
        (Representation.Coinvariants.mk _ y) =
      Representation.Coinvariants.mk _ (topFrameHomologyMul k R n m x y) := by
  simp [topFrameCoinvariantsMul]

end Coinvariants

/-! ### The graded ring -/

section Graded

variable (k : Type w) [CommRing k] (R : Type u) [Ring R]

/-- The empty frame of `R⁰`. -/
private def emptyFrame : (generalPositionSystem R (Fin 0)).carrier 0 :=
  ⟨0, (mem_generalPositionSystem_carrier_iff_of_le (by simp)).2
    (mem_unimodularFrames_iff.2 ⟨0, Subsingleton.elim _ _⟩)⟩

variable [RankCondition R]

/-- The element of the top homology for `n = 0` whose cycle is the empty frame. -/
private def topFrameHomologyOne : topFrameHomology k R 0 :=
  (CategoryTheory.inv (topFrameHomologyι k R 0)).hom (MonoidAlgebra.single (emptyFrame R) 1)

private theorem topFrameHomologyι_topFrameHomologyOne :
    (topFrameHomologyι k R 0).hom (topFrameHomologyOne k R) =
      MonoidAlgebra.single (emptyFrame R) 1 := by
  rw [topFrameHomologyOne, ← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    CategoryTheory.IsIso.inv_hom_id, Rep.hom_id, Representation.IntertwiningMap.id_apply]

private theorem topWord_topFrameHomologyOne :
    topWord k R 0 (topFrameHomologyOne k R) = Finsupp.single [] 1 := by
  rw [topWord_apply, topFrameHomologyι_topFrameHomologyOne]
  simp

/-- The class of the empty frame in `S₀(R)`, the unit for Suslin's product. Over a commutative ring
it is the class `⟨⟩` (`TauCeti.topFrameCoinvariantsOne_eq_topFrameClass`). -/
def topFrameCoinvariantsOne : topFrameCoinvariants k R 0 :=
  Representation.Coinvariants.mk _ (topFrameHomologyOne k R)

variable {k R}

/-- The class of a multiple `r • A` of the empty frame `A` is `r • 1`, for the unit `1` of Suslin's
product. Every chain for `n = 0` is such a multiple. -/
theorem mk_eq_smul_topFrameCoinvariantsOne {x : topFrameHomology k R 0}
    {A : (generalPositionSystem R (Fin 0)).carrier 0} {r : k}
    (hx : (topFrameHomologyι k R 0).hom x = MonoidAlgebra.single A r) :
    Representation.Coinvariants.mk _ x = r • topFrameCoinvariantsOne k R := by
  rw [topFrameCoinvariantsOne, ← map_smul]
  congr 1
  apply topFrameHomologyι_injective k R 0
  rw [map_smul, topFrameHomologyι_topFrameHomologyOne, hx, Subsingleton.elim A (emptyFrame R)]
  simp

/-- Classes in the coinvariants for `a = b` agree when their chains on words do, up to the
identification of `Fin a` and `Fin b`. -/
private theorem gradedMonoid_mk_eq_mk {a b : ℕ} (h : a = b) {x : topFrameHomology k R a}
    {y : topFrameHomology k R b}
    (hxy : (topWord k R a x).mapDomain (List.map (· ∘ Fin.cast h.symm)) = topWord k R b y) :
    GradedMonoid.mk (A := topFrameCoinvariants k R) a (Representation.Coinvariants.mk _ x) =
      GradedMonoid.mk b (Representation.Coinvariants.mk _ y) := by
  subst h
  rw [mapDomain_map_eq_self fun v ↦ by simp] at hxy
  rw [topWord_injective k R a hxy]

/-- **Left unit law** for Suslin's product: `1 x = x`. The degrees `0 + n` and `n` are not
definitionally equal, so this is an equality in the graded monoid of the groups `Sₙ(R)`. -/
theorem topFrameCoinvariantsMul_one_left {n : ℕ} (x : topFrameCoinvariants k R n) :
    GradedMonoid.mk (A := topFrameCoinvariants k R) (0 + n)
        (topFrameCoinvariantsMul k R 0 n (topFrameCoinvariantsOne k R) x) =
      GradedMonoid.mk n x := by
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  rw [topFrameCoinvariantsOne, topFrameCoinvariantsMul_mk_mk]
  refine gradedMonoid_mk_eq_mk (Nat.zero_add n) ?_
  rw [topWord_topFrameHomologyMul, topWord_topFrameHomologyOne, Finsupp.mapDomain_single,
    List.map_nil, wordConcat_single_nil_left, ← Finsupp.mapDomain_comp, List.map_comp_map]
  refine mapDomain_map_eq_self (fun v ↦ funext fun i ↦ ?_) _
  simp only [Function.comp_apply, Fin.append_left_nil _ _ rfl, Fin.cast_cast, Fin.cast_eq_self]

/-- **Right unit law** for Suslin's product: `x 1 = x`, as an equality in the graded monoid of the
groups `Sₙ(R)`. -/
theorem topFrameCoinvariantsMul_one_right {n : ℕ} (x : topFrameCoinvariants k R n) :
    GradedMonoid.mk (A := topFrameCoinvariants k R) (n + 0)
        (topFrameCoinvariantsMul k R n 0 x (topFrameCoinvariantsOne k R)) =
      GradedMonoid.mk n x := by
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  rw [topFrameCoinvariantsOne, topFrameCoinvariantsMul_mk_mk]
  refine gradedMonoid_mk_eq_mk (Nat.add_zero n) ?_
  rw [topWord_topFrameHomologyMul, topWord_topFrameHomologyOne, Finsupp.mapDomain_single,
    List.map_nil, wordConcat_single_nil_right, ← Finsupp.mapDomain_comp, List.map_comp_map]
  refine mapDomain_map_eq_self (fun v ↦ funext fun i ↦ ?_) _
  simp only [Function.comp_apply, Fin.append_right_nil _ _ rfl, Fin.cast_eq_self]

/-- **Associativity** of Suslin's product: `(x y) z = x (y z)`, as an equality in the graded monoid
of the groups `Sₙ(R)`, since the degrees `a + b + c` and `a + (b + c)` are not definitionally
equal. -/
theorem topFrameCoinvariantsMul_assoc {a b c : ℕ} (x : topFrameCoinvariants k R a)
    (y : topFrameCoinvariants k R b) (z : topFrameCoinvariants k R c) :
    GradedMonoid.mk (A := topFrameCoinvariants k R) (a + b + c)
        (topFrameCoinvariantsMul k R _ _ (topFrameCoinvariantsMul k R _ _ x y) z) =
      GradedMonoid.mk (a + (b + c))
        (topFrameCoinvariantsMul k R _ _ x (topFrameCoinvariantsMul k R _ _ y z)) := by
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
  obtain ⟨z, rfl⟩ := Representation.Coinvariants.mk_surjective _ z
  simp only [topFrameCoinvariantsMul_mk_mk]
  refine gradedMonoid_mk_eq_mk (Nat.add_assoc a b c) ?_
  have hcast (v : Fin (a + (b + c)) → R) :
      (v ∘ Fin.cast (Nat.add_assoc a b c)) ∘ Fin.cast (Nat.add_assoc a b c).symm = v := by
    ext i
    simp
  -- the two ways of extending the letters of each of the three words by zero agree
  have hx : ((· ∘ Fin.cast (Nat.add_assoc a b c).symm) ∘
      (Fin.append · (0 : Fin c → R)) ∘ (Fin.append · (0 : Fin b → R))) =
        (Fin.append · (0 : Fin (b + c) → R)) := funext fun v ↦ by
    simp only [Function.comp_apply]
    rw [Fin.append_assoc, Fin.append_zero_zero, hcast]
  have hy : ((· ∘ Fin.cast (Nat.add_assoc a b c).symm) ∘
      (Fin.append · (0 : Fin c → R)) ∘ Fin.append (0 : Fin a → R)) =
        Fin.append (0 : Fin a → R) ∘ (Fin.append · (0 : Fin c → R)) := funext fun v ↦ by
    simp only [Function.comp_apply]
    rw [Fin.append_assoc, hcast]
  have hz : ((· ∘ Fin.cast (Nat.add_assoc a b c).symm) ∘ Fin.append (0 : Fin (a + b) → R)) =
        Fin.append (0 : Fin a → R) ∘ Fin.append (0 : Fin b → R) := funext fun v ↦ by
    simp only [Function.comp_apply]
    rw [← Fin.append_zero_zero, Fin.append_assoc, hcast]
  simp only [topWord_topFrameHomologyMul, mapDomain_map_wordConcat, ← Finsupp.mapDomain_comp,
    List.map_comp_map, wordConcat_assoc, hx, hy, hz]

/-- **Suslin's graded ring** `S(R) = ⨁ₙ Sₙ(R)`, with the product induced by direct sums of
frames. -/
instance : DirectSum.GRing (topFrameCoinvariants k R) :=
  TauCeti.DirectSum.gRingOfMul
    (fun n m ↦ LinearMap.toAddMonoidHom'.comp (topFrameCoinvariantsMul k R n m).toAddMonoidHom)
    (topFrameCoinvariantsOne k R) topFrameCoinvariantsMul_one_left topFrameCoinvariantsMul_one_right
    topFrameCoinvariantsMul_assoc

-- As for the other graded rings built by `TauCeti.DirectSum.gRingOfMul`, the simp lemmas are stated
-- for the bilinear product rather than for the composite passed to that construction.
/-- The graded unit is `TauCeti.topFrameCoinvariantsOne`. -/
@[simp]
theorem topFrameCoinvariants_gOne_def :
    (GradedMonoid.GOne.one : topFrameCoinvariants k R 0) = topFrameCoinvariantsOne k R :=
  TauCeti.DirectSum.gRingOfMul_gOne

/-- The graded multiplication is `TauCeti.topFrameCoinvariantsMul`. -/
@[simp]
theorem topFrameCoinvariants_gMul_def {n m : ℕ} (x : topFrameCoinvariants k R n)
    (y : topFrameCoinvariants k R m) :
    GradedMonoid.GMul.mul x y = topFrameCoinvariantsMul k R n m x y :=
  TauCeti.DirectSum.gRingOfMul_gMul x y

/-- The graded ring `⨁ₙ Sₙ(R)` is an algebra over the coefficients. -/
instance : DirectSum.GAlgebra k (topFrameCoinvariants k R) :=
  TauCeti.DirectSum.gAlgebraOfModule (fun r _ _ x y ↦ by simp) fun r _ _ x y ↦ by simp

/-- The structure map of the graded algebra `⨁ₙ Sₙ(R)` is `r ↦ r • 1`. -/
@[simp]
theorem topFrameCoinvariants_gAlgebra_toFun (r : k) :
    DirectSum.GAlgebra.toFun (A := topFrameCoinvariants k R) r = r • topFrameCoinvariantsOne k R :=
  (TauCeti.DirectSum.gAlgebraOfModule_toFun r).trans <| by rw [topFrameCoinvariants_gOne_def]

/-- The product in `⨁ₙ Sₙ(R)` of two homogeneous elements. -/
@[simp]
theorem directSum_of_mul_of_topFrameCoinvariants {n m : ℕ} (x : topFrameCoinvariants k R n)
    (y : topFrameCoinvariants k R m) :
    DirectSum.of (topFrameCoinvariants k R) n x * DirectSum.of (topFrameCoinvariants k R) m y =
      DirectSum.of (topFrameCoinvariants k R) (n + m) (topFrameCoinvariantsMul k R n m x y) :=
  DirectSum.of_mul_of x y

end Graded

/-! ### Products of the classes `⟨a₁, …, aₙ⟩` -/

section Class

variable (k : Type w) [CommRing k] {R : Type u} [CommRing R] [Nontrivial R] {n m : ℕ}

/-- The unit of `⨁ₙ Sₙ(R)` is the class `⟨⟩`. -/
theorem topFrameCoinvariantsOne_eq_topFrameClass (a : Fin 0 → Rˣ) :
    topFrameCoinvariantsOne k R = topFrameClass k a := by
  have h := topFrameHomologyι_topFrameBoundary_single k (standardGeneralPosition a) 1
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul] at h
  rw [topFrameClass_def, mk_eq_smul_topFrameCoinvariantsOne h, one_smul]

/-- Under the identification of `S₀(R)` with the coefficients, the unit of Suslin's product is
`1`. -/
@[simp]
theorem topFrameCoinvariantsZeroEquiv_topFrameCoinvariantsOne :
    topFrameCoinvariantsZeroEquiv k R (topFrameCoinvariantsOne k R) = 1 := by
  rw [topFrameCoinvariantsOne_eq_topFrameClass k ![], topFrameCoinvariantsZeroEquiv_topFrameClass]

variable {k}

/-- Every element of `S₀(R)` is the multiple of the unit of Suslin's product by the corresponding
coefficient. -/
@[simp]
theorem topFrameCoinvariantsZeroEquiv_smul_topFrameCoinvariantsOne
    (x : topFrameCoinvariants k R 0) :
    topFrameCoinvariantsZeroEquiv k R x • topFrameCoinvariantsOne k R = x :=
  (topFrameCoinvariantsZeroEquiv k R).injective (by simp)

/-- **`S₀(R)` acts by scalars from the left**: the product `x y` with an element `x` of `S₀(R)` is
the multiple of `y` by the coefficient corresponding to `x`. As in the unit laws, this is an
equality in the graded monoid of the groups `Sₙ(R)`. -/
theorem topFrameCoinvariantsMul_degree_zero_left (x : topFrameCoinvariants k R 0)
    (y : topFrameCoinvariants k R n) :
    GradedMonoid.mk (A := topFrameCoinvariants k R) (0 + n) (topFrameCoinvariantsMul k R 0 n x y) =
      GradedMonoid.mk n (topFrameCoinvariantsZeroEquiv k R x • y) := by
  conv_lhs => rw [← topFrameCoinvariantsZeroEquiv_smul_topFrameCoinvariantsOne x]
  rw [LinearMap.map_smul₂, ← GradedMonoid.smul_mk, topFrameCoinvariantsMul_one_left,
    GradedMonoid.smul_mk]

/-- **`S₀(R)` acts by scalars from the right**: the product `x y` with an element `y` of `S₀(R)` is
the multiple of `x` by the coefficient corresponding to `y`, as an equality in the graded monoid of
the groups `Sₙ(R)`. -/
theorem topFrameCoinvariantsMul_degree_zero_right (x : topFrameCoinvariants k R n)
    (y : topFrameCoinvariants k R 0) :
    GradedMonoid.mk (A := topFrameCoinvariants k R) (n + 0) (topFrameCoinvariantsMul k R n 0 x y) =
      GradedMonoid.mk n (topFrameCoinvariantsZeroEquiv k R y • x) := by
  conv_lhs => rw [← topFrameCoinvariantsZeroEquiv_smul_topFrameCoinvariantsOne y]
  rw [map_smul, ← GradedMonoid.smul_mk, topFrameCoinvariantsMul_one_right, GradedMonoid.smul_mk]

/-- **The product of two classes.** Let `x` and `y` be classes in the top homology, with cycles
`∑ cᵢ Aᵢ` and `∑ dⱼ Bⱼ`, and let `v` and `w` be vectors whose coordinates `aᵢ` in the basis `Aᵢ` and
`bⱼ` in the basis `Bⱼ` are units. Then the product of the images of `x` and `y` in the coinvariants
is `(-1)ⁿ⁺ᵐ ∑ cᵢ dⱼ ⟨aᵢ, bⱼ⟩`. -/
theorem topFrameCoinvariantsMul_mk_mk_eq_sum {κ μ : Type*} {s : Finset κ} {t : Finset μ}
    {c : κ → k} {d : μ → k} {A : κ → (generalPositionSystem R (Fin n)).carrier n}
    {B : μ → (generalPositionSystem R (Fin m)).carrier m} {a : κ → Fin n → Rˣ}
    {b : μ → Fin m → Rˣ} {v : Fin n → R} {w : Fin m → R} {x : topFrameHomology k R n}
    {y : topFrameHomology k R m}
    (hx : (topFrameHomologyι k R n).hom x = ∑ i ∈ s, MonoidAlgebra.single (A i) (c i))
    (hy : (topFrameHomologyι k R m).hom y = ∑ j ∈ t, MonoidAlgebra.single (B j) (d j))
    (ha : ∀ i ∈ s, (A i : Matrix (Fin n) (Fin n) R) *ᵥ (fun r ↦ (a i r : R)) = v)
    (hb : ∀ j ∈ t, (B j : Matrix (Fin m) (Fin m) R) *ᵥ (fun r ↦ (b j r : R)) = w) :
    topFrameCoinvariantsMul k R n m (Representation.Coinvariants.mk _ x)
        (Representation.Coinvariants.mk _ y) =
      (-1 : ℤ) ^ (n + m) • ∑ i ∈ s, ∑ j ∈ t,
        (c i * d j) • topFrameClass k (Fin.append (a i) (b j)) := by
  rw [topFrameCoinvariantsMul_mk_mk, ← Finset.sum_product']
  refine mk_eq_sum_smul_topFrameClass k (s := s ×ˢ t) (c := fun p ↦ c p.1 * d p.2)
    (A := fun p ↦ generalPositionBlockSum (A p.1) (B p.2))
    (a := fun p ↦ Fin.append (a p.1) (b p.2)) (v := Fin.append v w) ?_ fun p hp ↦ ?_
  · rw [topFrameHomologyι_topFrameHomologyMul, hx, hy, Finset.sum_product]
    simp only [map_sum, LinearMap.sum_apply, generalPositionChainMul_single_single]
    exact Finset.sum_comm
  · obtain ⟨hi, hj⟩ := Finset.mem_product.1 hp
    have happ : (fun r ↦ ((Fin.append (a p.1) (b p.2) r : Rˣ) : R)) =
        Fin.append (fun r ↦ (a p.1 r : R)) fun r ↦ (b p.2 r : R) :=
      Fin.comp_append Units.val (a p.1) (b p.2)
    rw [coe_generalPositionBlockSum, happ, reindex_fromBlocks_zero_zero_mulVec_append, ha _ hi,
      hb _ hj]

/-- The class `⟨a⟩`, for `n = 1`, is that of the cycle `(a) - (1)`. -/
private theorem topFrameHomologyι_topFrameBoundary_standardGeneralPosition_singleton (a : Rˣ) :
    (topFrameHomologyι k R 1).hom ((topFrameBoundary k R 1).hom
      (MonoidAlgebra.single (standardGeneralPosition ![a]) 1)) = ∑ i : Fin 2,
        MonoidAlgebra.single (ColumnSystem.face _ i (standardGeneralPosition ![a]))
          ((-1 : k) ^ (i : ℕ)) := by
  rw [topFrameHomologyι_topFrameBoundary_single]
  simp [Fin.sum_univ_two]

omit [Nontrivial R] in
private theorem face_standardGeneralPosition_singleton_mulVec (a : Rˣ) (i : Fin 2) :
    (ColumnSystem.face _ i (standardGeneralPosition ![a]) : Matrix (Fin 1) (Fin 1) R) *ᵥ
      (fun r ↦ ((![![1], ![a]] : Fin 2 → Fin 1 → Rˣ) i r : R)) = ![(a : R)] := by
  have h0 : snocCol (1 : Matrix (Fin 1) (Fin 1) R) (fun _ ↦ (a : R)) 0 0 = 1 := by
    rw [show (0 : Fin 2) = Fin.castSucc 0 from Fin.castSucc_zero.symm, snocCol_apply_castSucc,
      one_apply_eq]
  have h1 : snocCol (1 : Matrix (Fin 1) (Fin 1) R) (fun _ ↦ (a : R)) 0 1 = a := by
    rw [show (1 : Fin 2) = Fin.last 1 by simp, snocCol_apply_last]
  ext r
  fin_cases i <;> fin_cases r <;> simp [mulVec, dotProduct, h0, h1]

/-- For `n = m = 1`, `⟨a⟩ ⟨b⟩ = ⟨a, b⟩ - ⟨1, b⟩ - ⟨a, 1⟩ + ⟨1, 1⟩`. -/
theorem topFrameCoinvariantsMul_topFrameClass_singleton_singleton (a b : Rˣ) :
    topFrameCoinvariantsMul k R 1 1 (topFrameClass k ![a]) (topFrameClass k ![b]) =
      topFrameClass k ![a, b] - topFrameClass k ![1, b] - topFrameClass k ![a, 1] +
        topFrameClass k ![1, 1] := by
  have happ (x y : Rˣ) : Fin.append ![x] ![y] = ![x, y] := by
    simp [Fin.append_right_eq_snoc]
  rw [topFrameClass_def k ![a], topFrameClass_def k ![b], topFrameCoinvariantsMul_mk_mk_eq_sum
    (topFrameHomologyι_topFrameBoundary_standardGeneralPosition_singleton a)
    (topFrameHomologyι_topFrameBoundary_standardGeneralPosition_singleton b)
    (fun i _ ↦ face_standardGeneralPosition_singleton_mulVec a i)
    fun i _ ↦ face_standardGeneralPosition_singleton_mulVec b i]
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, happ]
  simp
  abel

variable (k R n) in
/-- Left multiplication by Suslin's class `e = ⟨1, 1⟩`, as a map `Sₙ(R) → Sₙ₊₂(R)`. -/
def topFrameCoinvariantsEMul : topFrameCoinvariants k R n →ₗ[k] topFrameCoinvariants k R (n + 2) :=
  (LinearEquiv.cast (M := topFrameCoinvariants k R) (Nat.add_comm 2 n)).toLinearMap ∘ₗ
    topFrameCoinvariantsMul k R 2 n (topFrameClass k ![1, 1])

/-- The value of `TauCeti.topFrameCoinvariantsEMul` is the product with `⟨1, 1⟩`, transported from
degree `2 + n` to degree `n + 2`. -/
theorem topFrameCoinvariantsEMul_apply (x : topFrameCoinvariants k R n) :
    topFrameCoinvariantsEMul k R n x =
      LinearEquiv.cast (R := k) (M := topFrameCoinvariants k R) (Nat.add_comm 2 n)
        (topFrameCoinvariantsMul k R 2 n (topFrameClass k ![1, 1]) x) :=
  (rfl)

/-- In the graded ring `⨁ₙ Sₙ(R)`, the map `TauCeti.topFrameCoinvariantsEMul` is left multiplication
by `⟨1, 1⟩`. -/
theorem directSum_of_topFrameCoinvariantsEMul (x : topFrameCoinvariants k R n) :
    DirectSum.of (topFrameCoinvariants k R) (n + 2) (topFrameCoinvariantsEMul k R n x) =
      DirectSum.of (topFrameCoinvariants k R) 2 (topFrameClass k ![1, 1]) *
        DirectSum.of (topFrameCoinvariants k R) n x := by
  rw [directSum_of_mul_of_topFrameCoinvariants, topFrameCoinvariantsEMul_apply,
    TauCeti.DirectSum.of_cast]

end Class

end TauCeti
