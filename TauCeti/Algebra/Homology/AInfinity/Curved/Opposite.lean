/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Opposite
public import TauCeti.Algebra.Homology.AInfinity.Curved.DG
public import TauCeti.Algebra.Homology.Curved.Algebra.Opposite

/-!
# The opposite of a curved `A∞` algebra

The opposite of a curved `A∞` algebra `𝒜` on a graded module `A` is the curved `A∞` algebra on
the same graded module whose operations of positive arity are those of the opposite of an
uncurved `A∞` algebra (`TauCeti.AInfinityAlgebra.op`): on homogeneous inputs

`mₙᵒᵖ(x₀, …, xₙ₋₁) = (-1) ^ (∑_{i < j} |xᵢ| |xⱼ| + (n - 1).choose 2) • mₙ(xₙ₋₁, …, x₀)`,

and whose curvature is `-m₀`. The sign on the curvature is forced. The arity-one identity
`m₁(m₁(a)) = m₂(a, m₀) - m₂(m₀, a)` holds in the right-module convention, and passing to the
opposite exchanges the two sides of `m₂` without a Koszul sign, since the curvature has even
degree; so the curvature `m₀` would satisfy the arity-one identity of the opposite with the wrong
sign, while `-m₀` satisfies it. In every positive arity the terms of the curved Stasheff identity
inserting the curvature acquire one more sign than the other terms under reversal
(`TauCeti.AInfinity.opExp_replaceDeg_zero`), which the sign of the curvature cancels. This is the
`A∞` form of the opposite of a curved differential graded algebra, whose curvature is `-op w`
(`TauCeti.IsCurvedDGAlgebra.gradedOpposite`): the opposite of the curved `A∞` algebra of a curved
differential graded algebra is the curved `A∞` algebra of its graded opposite. For curved
differential graded algebras, the graded opposite is how left modules are treated as right
modules (`TauCeti.isCurvedDGLeftModule_iff_gradedOppositeRight`).

## Main definitions

* `TauCeti.CurvedAInfinityAlgebra.op`: the opposite of a curved `A∞` algebra.

## Main results

* `TauCeti.AInfinity.curvatureInsertionSum_opOperation`: inserting elements of degree two into the
  opposite operations is, up to the sign `-(-1) ^ opExp n d`, inserting them at the reflected
  positions into the original operations on the reversed word.
* `TauCeti.CurvedAInfinityAlgebra.curvature_op`: the curvature of the opposite is `-m₀`.
* `TauCeti.CurvedAInfinityAlgebra.op_m_apply`: the operations of positive arity of the opposite on
  homogeneous inputs.
* `TauCeti.CurvedAInfinityAlgebra.op_op`: passing to the opposite is an involution.
* `TauCeti.CurvedAInfinityAlgebra.op_m_one` and `TauCeti.CurvedAInfinityAlgebra.op_m_two_apply`:
  the unary operation is unchanged and the binary operation is the Koszul-signed reversed product.
* `TauCeti.CurvedAInfinityAlgebra.StrictUnit.op`: a strict unit is a strict unit of the opposite.
* `TauCeti.AInfinityAlgebra.toCurvedAInfinityAlgebra_op`: on uncurved `A∞` algebras, the curved
  opposite is the uncurved one.
* `TauCeti.IsCurvedDGAlgebra.op_m_toCurvedAInfinityAlgebra_apply`: the passage to the graded
  opposite intertwines the opposite of the curved `A∞` algebra of a curved differential graded
  algebra with the curved `A∞` algebra of its graded opposite.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Section 3.2, for curved
  (filtered) `A∞` algebras.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Section 6.2, for
  the curvature `-op w` of the opposite of a curved differential graded algebra.
* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1--2,
  for the Koszul sign convention.
-/

public section

open _root_.MultilinearMap

universe uR uA

namespace TauCeti

namespace AInfinity

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  {G : InternalGrading R A ℤ} {m : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A) A}

/-- **Curvature insertions into the opposite operations.** In positive arity `n`, inserting
elements `c p` of degree two at the positions `p ≤ n` of a homogeneous word in the opposite
operations is, up to the opposite sign `(-1) ^ opExp n d` of the word, inserting their negatives
at the reflected positions `n - p` into the original operations on the reversed word. The extra
sign, absent from the other Stasheff terms (`TauCeti.AInfinity.stasheffSum_opOperation`), is why
the opposite of a curved `A∞` algebra has curvature `-m₀`. -/
theorem curvatureInsertionSum_opOperation {n : ℕ} (hn : 0 < n) (d : ℕ → ℤ) (x : ℕ → A)
    (hx : ∀ i < n, x i ∈ G.piece (d i)) (c : ℕ → A) (hc : ∀ p ≤ n, c p ∈ G.piece 2) :
    curvatureInsertionSum (opOperation G m) x c n =
      negOnePowCast R (opExp n d) •
        curvatureInsertionSum m (fun i ↦ x (n - 1 - i)) (fun p ↦ -c (n - p)) n := by
  rw [curvatureInsertionSum_def, curvatureInsertionSum_def, Finset.smul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_range] at hp
  have hq : n + 1 - 1 - p = n - p := by omega
  have hc' : c p ∈ G.piece (blockDeg d p 0) := by
    simpa [blockDeg_def] using hc p (by omega)
  rw [hq, evalNat_opOperation (n + 1) (replaceDeg d p 0) _ fun i hi ↦
    replaceBlock_mem_replaceDeg_of_mem_blockDeg G.piece (n := n) hx hc' (by omega) (by omega),
    show n - (n - p) = p by omega, ← neg_one_smul R (c p),
    evalNat_replaceBlock_smul _ _ _ (by omega)]
  -- The reversed word is the reversed original word with `c p` inserted at position `n - p`.
  have hw : evalNat (m (n + 1)) (fun i ↦ replaceBlock x p 0 (c p) (n + 1 - 1 - i)) =
      evalNat (m (n + 1)) (replaceBlock (fun i ↦ x (n - 1 - i)) (n - p) 0 (c p)) := by
    refine evalNat_congr _ fun i hi ↦ ?_
    rcases lt_trichotomy i (n - p) with h | rfl | h
    · rw [replaceBlock_of_gt _ _ _ _ (by omega), replaceBlock_of_lt _ _ _ _ h]
      congr 1
      omega
    · rw [show n + 1 - 1 - (n - p) = p by omega, replaceBlock_self, replaceBlock_self]
    · rw [replaceBlock_of_lt _ _ _ _ (by omega), replaceBlock_of_gt _ _ _ _ h]
      congr 1
      omega
  rw [hw, smul_smul, smul_smul, smul_smul, ← negOnePowCast_one, ← negOnePowCast_add,
    ← negOnePowCast_add, ← negOnePowCast_add]
  congr 1
  -- The signs differ by an even exponent, by the sign identity for the inserted degree two.
  rw [opExp_replaceDeg_zero d hn (by omega)]
  exact negOnePowCast_eq_of_even_sub ⟨∑ i ∈ Finset.range n, d i + p - 1, by
    rw [Nat.cast_sub (by omega : p ≤ n)]
    ring⟩

end AInfinity

namespace CurvedAInfinityAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  (𝒜 : CurvedAInfinityAlgebra R A)

/-- The operations of the opposite: the curvature `-m₀` in arity zero, and the opposite
operations `TauCeti.AInfinity.opOperation` in positive arity. -/
private noncomputable def opOperation :
    ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A :=
  Function.update (AInfinity.opOperation 𝒜.grading 𝒜.m) 0 (-𝒜.m 0)

private theorem opOperation_zero : 𝒜.opOperation 0 = -𝒜.m 0 :=
  Function.update_self ..

private theorem opOperation_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    𝒜.opOperation n = AInfinity.opOperation 𝒜.grading 𝒜.m n :=
  Function.update_of_ne hn ..

/-- The operations of the opposite satisfy the curved Stasheff identities. In positive arity the
curved Stasheff sum of the opposite is the opposite sign of the word times that of `𝒜` on the
reversed word: for the terms inserting the curvature `-m₀` by
`TauCeti.AInfinity.curvatureInsertionSum_opOperation`, and for the others by
`TauCeti.AInfinity.stasheffSum_opOperation`. In arity zero it is `m₁(-m₀) = -m₁(m₀)`. -/
private theorem curvedStasheffSum_opOperation (n : ℕ) (d : ℕ → ℤ) (x : ℕ → A)
    (hx : ∀ i < n, x i ∈ 𝒜.grading.piece (d i)) :
    AInfinity.curvedStasheffSum 𝒜.opOperation d x n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- Arity zero: `m₁ᵒᵖ(-m₀) = -m₁(m₀) = 0`.
    rw [AInfinity.curvedStasheffSum_zero]
    rw [𝒜.opOperation_of_ne_zero one_ne_zero, 𝒜.opOperation_zero,
      AInfinity.opOperation_apply (fun _ ↦ 2) _ fun _ ↦ by simpa using 𝒜.curvature_mem]
    have e : (fun _ : Fin 1 ↦ -𝒜.curvature) = ![-𝒜.curvature] := funext fun i ↦ by fin_cases i; rfl
    simp [e, ← differential_apply, differential_curvature]
  have hpos : ∀ k, 0 < k → 𝒜.opOperation k = AInfinity.opOperation 𝒜.grading 𝒜.m k :=
    fun k hk ↦ 𝒜.opOperation_of_ne_zero hk.ne'
  rw [AInfinity.curvedStasheffSum_eq_stasheffSum_add, AInfinity.sum_stasheffTerm_inner_zero,
    AInfinity.stasheffSum_congr_of_pos _ _ _ hpos,
    AInfinity.curvatureInsertionSum_congr _ _ (hpos _ n.succ_pos), 𝒜.opOperation_zero,
    AInfinity.stasheffSum_opOperation (fun k _ ↦ 𝒜.m_degree k) n d x hx,
    AInfinity.curvatureInsertionSum_opOperation hn d x hx _ fun _ _ ↦ ?_]
  · have h := 𝒜.stasheff n (fun i ↦ d (n - 1 - i)) (fun i ↦ x (n - 1 - i)) fun i hi ↦
      hx _ (by omega)
    rw [AInfinity.curvedStasheffSum_eq_stasheffSum_add,
      AInfinity.sum_stasheffTerm_inner_zero] at h
    simpa [← smul_add] using congrArg (negOnePowCast R (AInfinity.opExp n d) • ·) h
  · simpa using neg_mem 𝒜.curvature_mem

/-- The **opposite** of a curved `A∞` algebra: the same graded module, with curvature `-m₀` and,
in positive arity, the operations

`m n (x₀, …, xₙ₋₁) = (-1) ^ opExp n d • m n (xₙ₋₁, …, x₀)`

on homogeneous inputs of degrees `d`, where `AInfinity.opExp n d` is the Koszul exponent
`∑_{i < j} d i * d j` of reversing the inputs plus `(n - 1).choose 2`. -/
noncomputable def op : CurvedAInfinityAlgebra R A where
  grading := 𝒜.grading
  m := 𝒜.opOperation
  m_degree n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [𝒜.opOperation_zero]
      exact (𝒜.m_degree 0).neg
    · rw [𝒜.opOperation_of_ne_zero hn.ne']
      exact AInfinity.isHomogeneous_opOperation (𝒜.m_degree n)
  stasheff := 𝒜.curvedStasheffSum_opOperation

/-- The opposite has the same grading. -/
@[simp]
theorem op_grading : 𝒜.op.grading = 𝒜.grading := (rfl)

/-- The nullary operation of the opposite is the negative of the original one. -/
@[simp]
theorem op_m_zero : 𝒜.op.m 0 = -𝒜.m 0 :=
  𝒜.opOperation_zero

/-- **The curvature of the opposite** is the negative `-m₀` of the curvature. -/
@[simp]
theorem curvature_op : 𝒜.op.curvature = -𝒜.curvature := by
  rw [← m_zero_apply 𝒜.op ![], op_m_zero, neg_apply, m_zero_apply]

/-- In positive arity, the operations of the opposite are the opposite operations
`AInfinity.opOperation` of the original ones. -/
theorem op_m_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    𝒜.op.m n = AInfinity.opOperation 𝒜.grading 𝒜.m n :=
  𝒜.opOperation_of_ne_zero hn

/-- **The operations of positive arity of the opposite** on homogeneous inputs: the original
operation on the reversed inputs, with the sign `(-1) ^ opExp n d`. -/
theorem op_m_apply {n : ℕ} (hn : n ≠ 0) (d : ℕ → ℤ) (x : Fin n → A)
    (hx : ∀ i : Fin n, x i ∈ 𝒜.grading.piece (d i)) :
    𝒜.op.m n x = negOnePowCast R (AInfinity.opExp n d) • 𝒜.m n (fun i ↦ x i.rev) := by
  rw [op_m_of_ne_zero 𝒜 hn]
  exact AInfinity.opOperation_apply d x hx

/-- **The opposite is an involution.** -/
@[simp]
theorem op_op : 𝒜.op.op = 𝒜 := by
  refine ext rfl (funext fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [op_m_zero, op_m_zero, neg_neg]
  refine InternalGrading.multilinearMap_ext_nat 𝒜.grading fun d x hx ↦ ?_
  have hrev : ∀ i : Fin n, x i.rev ∈ 𝒜.grading.piece (d (n - 1 - i)) := fun i ↦ by
    have hi : n - (i + 1) = n - 1 - i := by omega
    simpa [Fin.val_rev, hi] using hx i.rev
  rw [op_m_apply 𝒜.op hn.ne' d x (by simpa using hx),
    op_m_apply 𝒜 hn.ne' (fun i ↦ d (n - 1 - i)) _ hrev, AInfinity.opExp_reverse, smul_smul,
    ← negOnePowCast_add, ← two_mul, negOnePowCast_two_mul, one_smul]
  simp

/-- Passing to the opposite is an involution. -/
theorem op_involutive : Function.Involutive (op (R := R) (A := A)) :=
  op_op

/-- A curved `A∞` algebra is determined by its opposite. -/
theorem op_injective : Function.Injective (op (R := R) (A := A)) :=
  op_involutive.injective

/-- Two curved `A∞` algebras have the same opposite exactly when they are equal. -/
@[simp]
theorem op_inj {𝒜 𝒜' : CurvedAInfinityAlgebra R A} : 𝒜.op = 𝒜'.op ↔ 𝒜 = 𝒜' :=
  op_injective.eq_iff

/-- An operation of the opposite vanishes exactly when the corresponding original operation does.
In particular the opposite of a curved `A∞` algebra with vanishing higher operations again has
vanishing higher operations. -/
@[simp]
theorem op_m_eq_zero_iff (n : ℕ) : 𝒜.op.m n = 0 ↔ 𝒜.m n = 0 := by
  have key (ℬ : CurvedAInfinityAlgebra R A) (h : ℬ.m n = 0) : ℬ.op.m n = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [op_m_zero, h, neg_zero]
    exact InternalGrading.multilinearMap_ext_nat ℬ.grading fun d x hx ↦ by
      simp [op_m_apply ℬ hn.ne' d x hx, h]
  refine ⟨fun h ↦ ?_, key 𝒜⟩
  simpa using key 𝒜.op h

/-- The unary operation of the opposite is the original unary operation. -/
@[simp]
theorem op_m_one : 𝒜.op.m 1 = 𝒜.m 1 := by
  refine InternalGrading.multilinearMap_ext_nat 𝒜.grading fun d x hx ↦ ?_
  rw [op_m_apply 𝒜 one_ne_zero d x hx, AInfinity.opExp_one, negOnePowCast_zero, one_smul]
  congr 1
  funext i
  rw [Subsingleton.elim i.rev i]

/-- The opposite has the same differential. -/
@[simp]
theorem differential_op : 𝒜.op.differential = 𝒜.differential := by
  ext x
  simp

/-- **The binary operation of the opposite** is the Koszul-signed reversed product
`m₂ᵒᵖ(x, y) = (-1) ^ (p * q) • m₂(y, x)` for `x` of degree `p` and `y` of degree `q`. -/
theorem op_m_two_apply {p q : ℤ} {x y : A} (hx : x ∈ 𝒜.grading.piece p)
    (hy : y ∈ 𝒜.grading.piece q) :
    𝒜.op.m 2 ![x, y] = negOnePowCast R (p * q) • 𝒜.m 2 ![y, x] := by
  rw [op_m_apply 𝒜 two_ne_zero (fun i ↦ if i = 0 then p else q) ![x, y]
    (fun i ↦ by fin_cases i <;> simpa), AInfinity.opExp_two]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- A strict unit of a curved `A∞` algebra is a strict unit of its opposite. -/
theorem StrictUnit.op {𝒜 : CurvedAInfinityAlgebra R A} {e : A} (h : 𝒜.StrictUnit e) :
    𝒜.op.StrictUnit e where
  degree_zero := by simpa using h.degree_zero
  binary_left x := by
    have hu (y : A) : Function.update ![e, 0] 1 y = ![e, y] := by ext i; fin_cases i <;> rfl
    have hL : (𝒜.op.m 2).toLinearMap ![e, 0] 1 = LinearMap.id :=
      𝒜.grading.linearMap_ext fun q y hy ↦ by
        simp [hu, op_m_two_apply 𝒜 h.degree_zero hy, h.binary_right]
    simpa [hu] using LinearMap.congr_fun hL x
  binary_right x := by
    have hu (y : A) : Function.update ![0, e] 0 y = ![y, e] := Fin.update_cons_zero ..
    have hL : (𝒜.op.m 2).toLinearMap ![0, e] 0 = LinearMap.id :=
      𝒜.grading.linearMap_ext fun q y hy ↦ by
        simp [hu, op_m_two_apply 𝒜 hy h.degree_zero, h.binary_left]
    simpa [hu] using LinearMap.congr_fun hL x
  higher n hn x hx := by
    obtain ⟨i, hi⟩ := hx
    rw [op_m_of_ne_zero 𝒜 i.pos.ne']
    exact AInfinity.opOperation_eq_zero_of_exists_eq h.degree_zero (h.higher n hn) x ⟨i, hi⟩

end CurvedAInfinityAlgebra

namespace AInfinityAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]

/-- **The curved opposite extends the uncurved one**: an uncurved `A∞` algebra has curvature zero,
and its opposite as a curved `A∞` algebra is its opposite `TauCeti.AInfinityAlgebra.op`. -/
@[simp]
theorem toCurvedAInfinityAlgebra_op (𝒜 : AInfinityAlgebra R A) :
    𝒜.op.toCurvedAInfinityAlgebra = 𝒜.toCurvedAInfinityAlgebra.op := by
  refine CurvedAInfinityAlgebra.ext (by simp) (funext fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [AInfinityAlgebra.m_zero]
  refine InternalGrading.multilinearMap_ext_nat 𝒜.grading fun d x hx ↦ ?_
  rw [toCurvedAInfinityAlgebra_m, op_m_apply 𝒜 d x hx,
    CurvedAInfinityAlgebra.op_m_apply _ hn.ne' d x (by simpa using hx), toCurvedAInfinityAlgebra_m]

end AInfinityAlgebra

namespace IsCurvedDGAlgebra

-- The decomposition of a graded algebra on `G.piece` is the one of its `GradedAlgebra` structure,
-- under which `IsCurvedDGAlgebra.toCurvedAInfinityAlgebra` is stated; disable the competing
-- instance attached to the internal grading `G`.
attribute [-instance] InternalGrading.instDecompositionSubmodulePiece

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A} {w : A}

/-- **The opposite of the curved `A∞` algebra of a curved differential graded algebra is the
curved `A∞` algebra of its graded opposite.** The passage `GradedOpposite.op` to the Koszul-signed
graded opposite, a curved differential graded algebra of curvature `-op w`
(`TauCeti.IsCurvedDGAlgebra.gradedOpposite`), intertwines the operations of the opposite of the
curved `A∞` algebra of `h` with those of the curved `A∞` algebra of `h.gradedOpposite`, the
curvature included. -/
theorem op_m_toCurvedAInfinityAlgebra_apply (h : IsCurvedDGAlgebra G.piece d w) (n : ℕ)
    (x : Fin n → A) :
    GradedOpposite.op G (h.toCurvedAInfinityAlgebra.op.m n x) =
      h.gradedOpposite.toCurvedAInfinityAlgebra.m n fun i ↦ GradedOpposite.op G (x i) := by
  suffices e : (GradedOpposite.opLinearEquiv G).toLinearMap.compMultilinearMap
      (h.toCurvedAInfinityAlgebra.op.m n) =
      (h.gradedOpposite.toCurvedAInfinityAlgebra.m n).compLinearMap
        fun _ ↦ (GradedOpposite.opLinearEquiv G).toLinearMap by
    simpa using MultilinearMap.congr_fun e x
  refine InternalGrading.multilinearMap_ext (fun _ : Fin n ↦ G) fun e x hx ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply]
  simp only [LinearEquiv.coe_coe, GradedOpposite.opLinearEquiv_apply]
  rcases n with _ | _ | _ | n
  · simp [GradedOpposite.op_neg]
  · rw [CurvedAInfinityAlgebra.op_m_one, toCurvedAInfinityAlgebra_m_one_apply,
      toCurvedAInfinityAlgebra_m_one_apply, GradedOpposite.differential_op]
  · have hx₀ : x 0 ∈ h.toCurvedAInfinityAlgebra.grading.piece (e 0) := by
      simpa using hx 0
    have hx₁ : x 1 ∈ h.toCurvedAInfinityAlgebra.grading.piece (e 1) := by
      simpa using hx 1
    have hx' : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hx', CurvedAInfinityAlgebra.op_m_two_apply _ hx₀ hx₁, toCurvedAInfinityAlgebra_m_two_apply,
      toCurvedAInfinityAlgebra_m_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [GradedOpposite.op_mul G (hx 0) (hx 1), GradedOpposite.op_smul G,
      negOnePow_smul_eq_negOnePowCast_smul (R := R)]
  · rw [(CurvedAInfinityAlgebra.op_m_eq_zero_iff _ _).2 (toCurvedAInfinityAlgebra_m_add_three _ n),
      toCurvedAInfinityAlgebra_m_add_three]
    simp

end IsCurvedDGAlgebra

end TauCeti
