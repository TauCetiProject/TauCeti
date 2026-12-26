/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Curved.Algebra
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Cohomology
public import TauCeti.LinearAlgebra.Multilinear.Flip

/-!
# Curved right `A∞` modules

A curved right `A∞` module over a curved `A∞` algebra `𝒜` with curvature `m₀` is an internally
`ℤ`-graded module `M` with operations

`m_{n+1}^M : M ⊗ A^{⊗ n} → M`

of degree `1 - n`, the module input first, satisfying the module Stasheff identities of a right
`A∞` module (`TauCeti.AInfinityRightModule.stasheffSum`) completed by the **curvature
insertions**: the terms in which an operation of `𝒜` of arity zero collapses the empty block
between two inputs. The curvature can be inserted after the module input and after each algebra
input, but not in front of the module input, since every module operation reads its module input
first. With the sign rule `(-1) ^ (r + s * t)` of `TauCeti.AInfinityRightModule.stasheffSum`, the
insertion after the module input and `p` algebra inputs contributes

`(-1) ^ (p + 1) m_{n+2}^M(x, a₀, …, a_{p-1}, m₀, a_p, …, a_{n-1})`.

In arity one the identity says that the unary operation `d_M = m₁^M` squares to the right action
of the curvature,

`d_M (d_M x) = m₂^M(x, m₀)`

(`TauCeti.CurvedAInfinityRightModule.differential_differential`). This is the right-module
convention `d_M² (x) = x w` of `TauCeti.IsCurvedDGRightModule`, and it is the counterpart of the
identity `m₁(m₁(a)) = m₂(a, m₀) - m₂(m₀, a)` of the algebra
(`TauCeti.CurvedAInfinityAlgebra.differential_differential`). So the regular module of a curved
`A∞` algebra is in general not a curved right module over it: the square of its unary operation is
the commutator with the curvature, not the right action.

As for `TauCeti.CurvedAInfinityAlgebra`, the structure is stated through its unsuspended
Stasheff identities rather than as a coderivation of the cofree bar comodule `sM ⊗ Tᶜ(sA)`:
with curvature, the algebra bar coderivation sends the empty word to the curvature. The Taylor map
`TauCeti.CurvedAInfinityRightModule.taylor` on `M ⊗ Tᶜ(A)` is the suspension of the operations,
as for the uncurved modules.

Over an uncurved `A∞` algebra, regarded as a curved one of zero curvature, the curvature
insertions vanish, and the curved right modules are exactly the right `A∞` modules
(`TauCeti.AInfinityRightModule.curvedEquiv`).

## Main definitions

* `TauCeti.CurvedAInfinityRightModule.stasheffSum`: the unsuspended curved module Stasheff
  expression of each arity.
* `TauCeti.CurvedAInfinityRightModule`: a curved right `A∞` module over a curved `A∞` algebra.
* `TauCeti.CurvedAInfinityRightModule.taylor`: its Taylor map on `M ⊗ Tᶜ(A)`.
* `TauCeti.CurvedAInfinityRightModule.differential`: its unary operation as a linear map.
* `TauCeti.AInfinityRightModule.toCurvedAInfinityRightModule` and
  `TauCeti.CurvedAInfinityRightModule.toAInfinityRightModule`: the comparison with right `A∞`
  modules over an uncurved algebra.
* `TauCeti.AInfinityRightModule.curvedEquiv`: right `A∞` modules over an uncurved algebra are the
  curved right modules over it.

## Main results

* `TauCeti.CurvedAInfinityRightModule.stasheffSum_toCurvedAInfinityAlgebra`: over an uncurved
  algebra the curved module Stasheff expression is the uncurved one.
* `TauCeti.CurvedAInfinityRightModule.stasheffSum_zero`,
  `TauCeti.CurvedAInfinityRightModule.stasheffSum_one` and
  `TauCeti.CurvedAInfinityRightModule.stasheffSum_two`: the expressions of arities one, two and
  three, written out.
* `TauCeti.CurvedAInfinityRightModule.stasheffSum_eq_zero_of_m_eq_zero_of_three_le`: the
  expressions of arity at least four vanish when all operations of arity at least three do.
* `TauCeti.CurvedAInfinityRightModule.taylor_tmul_one_eq_differential`: the Taylor map on the empty
  word is the differential.
* `TauCeti.CurvedAInfinityRightModule.differential_differential`: the unary operation squares to
  the right action of the curvature.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Chapter 3, for
  curved filtered `A∞` algebras and their modules.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Section 6.2, for
  curved DG modules. His curvature is the negative of the right-module curvature used here.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 4, for the signs of right
  `A∞` modules.
-/

public section

open scoped TensorProduct
open _root_.MultilinearMap (evalNat evalNat_def)

namespace TauCeti

universe uR uA uM

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]

namespace CurvedAInfinityRightModule

/-! ### The curved module Stasheff expression -/

/-- **The unsuspended curved module Stasheff expression** of arity `n + 1`, for operations `m` of a
right module over the curved `A∞` algebra `𝒜`, on a module input `x` of degree `e` and algebra
inputs `a 0, …, a (n - 1)` of degrees `d`. It is the module Stasheff expression
`TauCeti.AInfinityRightModule.stasheffSum`, with the operations of positive arity of `𝒜`
collapsing the blocks of algebra inputs, minus the curvature insertions
`TauCeti.AInfinity.curvatureInsertionSum` of the operations with module input `x`. So the insertion
of the curvature of `𝒜` after the module input and the first `p` algebra inputs, for `p ≤ n`, has
the sign `(-1) ^ (p + 1)` of the rule `(-1) ^ (r + s * t)` at `r = p + 1` and `s = 0`; the curvature
has even degree, so it crosses the inputs before it without a Koszul sign. -/
def stasheffSum (𝒜 : CurvedAInfinityAlgebra R A)
    (m : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n - 1) ↦ A) M)
    (x : M) (e : ℤ) (d : ℕ → ℤ) (a : ℕ → A) (n : ℕ) : M :=
  AInfinityRightModule.stasheffSum 𝒜.m m x e d a n -
    AInfinity.curvatureInsertionSum (fun k ↦ m (k + 1) x) a (fun _ ↦ 𝒜.curvature) n

/-- The curved module Stasheff expression is the uncurved one minus the curvature insertions. -/
theorem stasheffSum_def (𝒜 : CurvedAInfinityAlgebra R A)
    (m : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n - 1) ↦ A) M)
    (x : M) (e : ℤ) (d : ℕ → ℤ) (a : ℕ → A) (n : ℕ) :
    stasheffSum 𝒜 m x e d a n =
      AInfinityRightModule.stasheffSum 𝒜.m m x e d a n -
        AInfinity.curvatureInsertionSum (fun k ↦ m (k + 1) x) a (fun _ ↦ 𝒜.curvature) n :=
  (rfl)

/-- **Over an uncurved algebra the curved module Stasheff expression is the uncurved one**: the
curvature is zero, so every curvature insertion vanishes. -/
@[simp]
theorem stasheffSum_toCurvedAInfinityAlgebra (AA : AInfinityAlgebra R A)
    (m : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n - 1) ↦ A) M)
    (x : M) (e : ℤ) (d : ℕ → ℤ) (a : ℕ → A) (n : ℕ) :
    stasheffSum AA.toCurvedAInfinityAlgebra m x e d a n =
      AInfinityRightModule.stasheffSum AA.m m x e d a n := by
  rw [stasheffSum_def, AInfinityAlgebra.curvature_toCurvedAInfinityAlgebra,
    AInfinityAlgebra.toCurvedAInfinityAlgebra_m, AInfinity.curvatureInsertionSum_const_zero,
    sub_zero]

/-- **The curved module Stasheff expressions of arity at least four vanish** when the operations
of arity at least three of the module and of the algebra vanish: every term contains such an
operation. -/
theorem stasheffSum_eq_zero_of_m_eq_zero_of_three_le (𝒜 : CurvedAInfinityAlgebra R A)
    {m : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n - 1) ↦ A) M}
    (hm : ∀ k, 3 ≤ k → m k = 0) (h𝒜 : ∀ k, 3 ≤ k → 𝒜.m k = 0) (x : M) (e : ℤ) (d : ℕ → ℤ)
    (a : ℕ → A) {n : ℕ} (hn : 3 ≤ n) : stasheffSum 𝒜 m x e d a n = 0 := by
  -- A composite term contains an operation of arity at least three, inner or outer.
  have hcomp : ∀ k ∈ Finset.range (n + 1),
      negOnePowCast R (((k : ℤ) + 1) * ((n : ℤ) - k)) •
        evalNat (m (n - k + 1) (evalNat (m (k + 1) x) a)) (fun j ↦ a (k + j)) = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rcases le_or_gt 2 k with hk2 | hk2
    · rw [hm (k + 1) (by omega)]
      simp [evalNat_def]
    · rw [hm (n - k + 1) (by omega)]
      simp [evalNat_def]
  -- A collapsed block of length `s` has outer arity `n - s + 2`, so it has `s ≥ n ≥ 3` inputs.
  have hblock : ∀ p ∈ Finset.range n, ∀ s ∈ Finset.Icc 1 (n - p),
      negOnePowCast R ((p : ℤ) + 1 + s * ((n : ℤ) - p - s) +
          (2 - s) * (e + ∑ i ∈ Finset.range p, d i)) •
        evalNat (m (p + 1 + (n - p - s) + 1) x)
          (replaceBlock a p s (evalNat (𝒜.m s) fun j ↦ a (p + j))) = 0 := by
    intro p hp s hs
    rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range] at hp
    rcases le_or_gt 3 s with hs3 | hs3
    · rw [h𝒜 s hs3, evalNat_def, evalNat_def,
        (m (p + 1 + (n - p - s) + 1) x).map_coord_zero (⟨p, by omega⟩ : Fin _) (by simp),
        smul_zero]
    · rw [hm (p + 1 + (n - p - s) + 1) (by omega)]
      simp [evalNat_def]
  rw [stasheffSum_def, AInfinityRightModule.stasheffSum_def, Finset.sum_eq_zero hcomp,
    Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero (hblock p hp),
    AInfinity.curvatureInsertionSum_def]
  simp [hm (n + 1 + 1) (by omega), evalNat_def]

variable (𝒜 : CurvedAInfinityAlgebra R A)
  (m : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n - 1) ↦ A) M)
  (x : M) (e : ℤ) (d : ℕ → ℤ) (a : ℕ → A)

/-- **The curved module Stasheff expression of arity one**: the square of the unary operation
minus the right action of the curvature. -/
theorem stasheffSum_zero :
    stasheffSum 𝒜 m x e d a 0 = m 1 (m 1 x ![]) ![] - m 2 x ![𝒜.curvature] := by
  rw [stasheffSum_def, AInfinityRightModule.stasheffSum_def, AInfinity.curvatureInsertionSum_zero]
  simp

/-- **The curved module Stasheff expression of arity two**, on a module input `x` of degree `e`:
`m₁^M(m₂^M(x, a)) - m₂^M(m₁^M(x), a) - (-1) ^ e m₂^M(x, m₁(a))`, the Leibniz expression, plus the
curvature insertions `m₃^M(x, a, m₀) - m₃^M(x, m₀, a)`. -/
theorem stasheffSum_one :
    stasheffSum 𝒜 m x e d a 1 =
      m 1 (m 2 x ![a 0]) ![] - m 2 (m 1 x ![]) ![a 0] -
          negOnePowCast R e • m 2 x ![𝒜.m 1 ![a 0]] +
        (m 3 x ![a 0, 𝒜.curvature] - m 3 x ![𝒜.curvature, a 0]) := by
  rw [stasheffSum_def, AInfinityRightModule.stasheffSum_def, AInfinity.curvatureInsertionSum_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero,
    Nat.reduceSub, Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]
  simp [negOnePowCast_add, sub_eq_add_neg]
  abel

/-- **The curved module Stasheff expression of arity three**, on a module input `x` of degree `e`
and a first algebra input `a` of degree `d 0`: the associativity expression
`m₂^M(m₂^M(x, a), b) - m₂^M(x, m₂(a, b))`, plus the differential of the ternary operation, plus the
curvature insertions `m₄^M(x, a, m₀, b) - m₄^M(x, m₀, a, b) - m₄^M(x, a, b, m₀)`. When the ternary
and quaternary operations vanish, only the associativity expression is left. -/
theorem stasheffSum_two :
    stasheffSum 𝒜 m x e d a 2 =
      m 2 (m 2 x ![a 0]) ![a 1] - m 2 x ![𝒜.m 2 ![a 0, a 1]] +
          (m 1 (m 3 x ![a 0, a 1]) ![] + m 3 (m 1 x ![]) ![a 0, a 1] +
            negOnePowCast R e • m 3 x ![𝒜.m 1 ![a 0], a 1] +
            negOnePowCast R (e + d 0) • m 3 x ![a 0, 𝒜.m 1 ![a 1]]) +
        (m 4 x ![a 0, 𝒜.curvature, a 1] - m 4 x ![𝒜.curvature, a 0, a 1] -
          m 4 x ![a 0, a 1, 𝒜.curvature]) := by
  rw [stasheffSum_def, AInfinityRightModule.stasheffSum_def, AInfinity.curvatureInsertionSum_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero,
    Nat.reduceSub, Nat.reduceAdd, show Finset.Icc 1 2 = {1, 2} from rfl, Finset.Icc_self,
    Finset.sum_insert (show 1 ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton]
  simp [negOnePowCast_add, negOnePowCast_even even_two, sub_eq_add_neg]
  abel

end CurvedAInfinityRightModule

/-! ### Curved right modules -/

/-- A **curved right `A∞` module** over a curved `A∞` algebra `𝒜`: an internal `ℤ`-grading of
`M` and operations `m (n + 1) : M × A ^ n → M` of degree `1 - n`, the module input first,
satisfying the curved module Stasheff identities `TauCeti.CurvedAInfinityRightModule.stasheffSum`
on homogeneous inputs in every arity. There is no operation of arity zero, and `m 0` is the junk
value `0`. -/
structure CurvedAInfinityRightModule (𝒜 : CurvedAInfinityAlgebra R A) (M : Type uM)
    [AddCommGroup M] [Module R M] where
  /-- The internal cohomological grading of the module carrier. -/
  grading : InternalGrading R M ℤ
  /-- The unsuspended arity-`n` operation, with the module input first and `n - 1` algebra
  inputs. -/
  m : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n - 1) ↦ A) M
  /-- There is no operation of arity zero. -/
  m_zero : m 0 = 0
  /-- The operation of arity `n + 1` has cohomological degree `1 - n`. -/
  m_mem_piece (n : ℕ) {x : M} {p : ℤ} (hx : x ∈ grading.piece p) (a : Fin n → A)
    (d : Fin n → ℤ) (ha : ∀ i, a i ∈ 𝒜.grading.piece (d i)) :
    m (n + 1) x a ∈ grading.piece (p + ∑ i, d i + (1 - n))
  /-- The curved module Stasheff identities on homogeneous inputs, in every arity. -/
  stasheff (n : ℕ) {x : M} {e : ℤ} (hx : x ∈ grading.piece e) (d : ℕ → ℤ) (a : ℕ → A)
    (ha : ∀ i < n, a i ∈ 𝒜.grading.piece (d i)) :
    CurvedAInfinityRightModule.stasheffSum 𝒜 m x e d a n = 0

namespace CurvedAInfinityRightModule

attribute [simp] m_zero

variable {𝒜 : CurvedAInfinityAlgebra R A}

/-- Curved right modules on a fixed carrier are determined by their grading and their
operations. -/
@[ext]
theorem ext {MM NN : CurvedAInfinityRightModule 𝒜 M} (hG : MM.grading = NN.grading)
    (hm : MM.m = NN.m) : MM = NN := by
  cases MM
  cases NN
  simp only at hG hm
  subst hG hm
  rfl

variable (MM : CurvedAInfinityRightModule 𝒜 M)

/-! ### The Taylor map -/

/-- The **Taylor map** of a curved right module on `M ⊗ Tᶜ(A)`, the cofree bar comodule
`sM ⊗ Tᶜ(sA)` with the suspensions recorded by shifted gradings: on the summand `M ⊗ A^{⊗ n}` it
evaluates the operation `m (n + 1)` on Koszul-twisted inputs, as the Taylor map of a right `A∞`
module does (`TauCeti.AInfinityRightModule.taylor_tmul_of_tprod`). -/
noncomputable def taylor : (M ⊗[R] TensorWords R A) →ₗ[R] M :=
  ungradedTaylorMap fun n ↦
    ((MM.m (n + 1)).comp (MM.grading.koszulTwist n)).flipMultilinear.compLinearMap
      fun i : Fin n ↦ 𝒜.grading.koszulTwist ((n : ℤ) - 1 - i)

/-- On a pure word, the Taylor map evaluates the operation on Koszul-twisted inputs. -/
@[simp]
theorem taylor_tmul_of_tprod (n : ℕ) (x : M) (a : Fin n → A) :
    MM.taylor (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) =
      MM.m (n + 1) (MM.grading.koszulTwist n x)
        fun i : Fin n ↦ 𝒜.grading.koszulTwist ((n : ℤ) - 1 - i) (a i) := by
  rw [taylor, ungradedTaylorMap_tmul_of_tprod]
  simp

/-! ### The differential -/

/-- The **differential** of a curved right module: its unary operation. -/
def differential : M →ₗ[R] M where
  toFun x := MM.m 1 x ![]
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The differential evaluates the unary operation. -/
@[simp]
theorem differential_apply (x : M) : MM.differential x = MM.m 1 x ![] :=
  (rfl)

/-- On the empty algebra word, the Taylor map is the differential. -/
@[simp]
theorem taylor_tmul_one_eq_differential (x : M) :
    MM.taylor (x ⊗ₜ[R] (1 : TensorWords R A)) = MM.differential x := by
  have hone : TensorWords.of R A 0 (PiTensorProduct.tprod R ![]) = 1 := by
    rw [TensorWords.of_tprod_eq_subword, TensorWords.subword_length_zero R _ le_rfl]
  rw [← hone, taylor_tmul_of_tprod, Nat.cast_zero, InternalGrading.koszulTwist_zero,
    LinearMap.id_apply, differential_apply]
  exact congrArg (MM.m 1 x) (funext fun i : Fin 0 ↦ i.elim0)

/-- The differential raises the degree by one. -/
theorem differential_mem_piece {p : ℤ} {x : M} (hx : x ∈ MM.grading.piece p) :
    MM.differential x ∈ MM.grading.piece (p + 1) := by
  simpa using MM.m_mem_piece 0 hx ![] ![] fun i ↦ i.elim0

/-- **The unary operation squares to the right action of the curvature**,
`d_M (d_M x) = m₂^M(x, m₀)`: the curved module Stasheff identity of arity one. -/
theorem differential_differential (x : M) :
    MM.differential (MM.differential x) = MM.m 2 x ![𝒜.curvature] := by
  induction x using DirectSum.Decomposition.inductionOn MM.grading.piece with
  | zero => simp
  | homogeneous y =>
    have hs := MM.stasheff 0 y.property (fun _ ↦ 0) (fun _ ↦ 0) fun i hi ↦ absurd hi (by omega)
    rwa [stasheffSum_zero, sub_eq_zero] at hs
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, _root_.add_apply]

end CurvedAInfinityRightModule

/-! ### Comparison with uncurved right modules -/

namespace AInfinityRightModule

variable {AA : AInfinityAlgebra R A}

/-- A right `A∞` module over an uncurved `A∞` algebra is a curved right module over it, regarded
as a curved `A∞` algebra of curvature zero, with the same operations. -/
noncomputable def toCurvedAInfinityRightModule (MM : AInfinityRightModule AA M) :
    CurvedAInfinityRightModule AA.toCurvedAInfinityAlgebra M where
  grading := MM.grading
  m := MM.m
  m_zero := MM.m_zero
  m_mem_piece n _ _ hx a d ha := MM.m_mem_piece n hx a d (by simpa using ha)
  stasheff n _ _ hx d a ha := by
    rw [CurvedAInfinityRightModule.stasheffSum_toCurvedAInfinityAlgebra]
    exact MM.stasheff n hx d a (by simpa using ha)

@[simp]
theorem toCurvedAInfinityRightModule_grading (MM : AInfinityRightModule AA M) :
    MM.toCurvedAInfinityRightModule.grading = MM.grading :=
  (rfl)

@[simp]
theorem toCurvedAInfinityRightModule_m (MM : AInfinityRightModule AA M) :
    MM.toCurvedAInfinityRightModule.m = MM.m :=
  (rfl)

end AInfinityRightModule

namespace CurvedAInfinityRightModule

variable {AA : AInfinityAlgebra R A}

/-- A curved right module over an uncurved `A∞` algebra, regarded as a curved `A∞` algebra of
curvature zero, is a right `A∞` module over it with the same operations: its Taylor map is the
suspension of the operations. -/
noncomputable def toAInfinityRightModule
    (MM : CurvedAInfinityRightModule AA.toCurvedAInfinityAlgebra M) :
    AInfinityRightModule AA M :=
  AInfinityRightModule.ofStasheff MM.grading MM.m
    (fun n _ _ hx a d ha ↦ MM.m_mem_piece n hx a d (by simpa using ha)) MM.taylor
    (by simp) fun n _ _ hx d a ha ↦ by
      rw [← stasheffSum_toCurvedAInfinityAlgebra]
      exact MM.stasheff n hx d a (by simpa using ha)

@[simp]
theorem toAInfinityRightModule_grading
    (MM : CurvedAInfinityRightModule AA.toCurvedAInfinityAlgebra M) :
    MM.toAInfinityRightModule.grading = MM.grading :=
  AInfinityRightModule.ofStasheff_grading ..

@[simp]
theorem toAInfinityRightModule_m (MM : CurvedAInfinityRightModule AA.toCurvedAInfinityAlgebra M) :
    MM.toAInfinityRightModule.m = MM.m :=
  AInfinityRightModule.ofStasheff_m _ _ _ _ _ _ MM.m_zero

/-- Regarding a curved right module over an uncurved algebra as a right `A∞` module keeps its
Taylor map. -/
@[simp]
theorem taylor_toAInfinityRightModule
    (MM : CurvedAInfinityRightModule AA.toCurvedAInfinityAlgebra M) :
    MM.toAInfinityRightModule.taylor = MM.taylor :=
  AInfinityRightModule.ofStasheff_taylor ..

/-- Regarding a curved right module over an uncurved algebra as a right `A∞` module keeps its
differential. -/
@[simp]
theorem differential_toAInfinityRightModule
    (MM : CurvedAInfinityRightModule AA.toCurvedAInfinityAlgebra M) :
    MM.toAInfinityRightModule.differential = MM.differential := by
  ext x
  rw [AInfinityRightModule.differential_apply, toAInfinityRightModule_m, differential_apply]
  exact congrArg (MM.m 1 x) (funext fun i : Fin 0 ↦ i.elim0)

@[simp]
theorem toCurvedAInfinityRightModule_toAInfinityRightModule
    (MM : CurvedAInfinityRightModule AA.toCurvedAInfinityAlgebra M) :
    MM.toAInfinityRightModule.toCurvedAInfinityRightModule = MM :=
  ext (by simp) (by simp)

end CurvedAInfinityRightModule

namespace AInfinityRightModule

variable {AA : AInfinityAlgebra R A}

@[simp]
theorem toAInfinityRightModule_toCurvedAInfinityRightModule (MM : AInfinityRightModule AA M) :
    MM.toCurvedAInfinityRightModule.toAInfinityRightModule = MM :=
  ext_m (by simp) fun n ↦ by simp

/-- Regarding a right `A∞` module as a curved right module keeps its Taylor map. -/
@[simp]
theorem taylor_toCurvedAInfinityRightModule (MM : AInfinityRightModule AA M) :
    MM.toCurvedAInfinityRightModule.taylor = MM.taylor := by
  rw [← CurvedAInfinityRightModule.taylor_toAInfinityRightModule,
    toAInfinityRightModule_toCurvedAInfinityRightModule]

/-- Regarding a right `A∞` module as a curved right module keeps its differential. -/
@[simp]
theorem differential_toCurvedAInfinityRightModule (MM : AInfinityRightModule AA M) :
    MM.toCurvedAInfinityRightModule.differential = MM.differential := by
  rw [← CurvedAInfinityRightModule.differential_toAInfinityRightModule,
    toAInfinityRightModule_toCurvedAInfinityRightModule]

variable (AA) in
/-- **Right `A∞` modules over an uncurved `A∞` algebra are the curved right modules over it**,
regarded as a curved `A∞` algebra of curvature zero. -/
noncomputable def curvedEquiv :
    AInfinityRightModule AA M ≃ CurvedAInfinityRightModule AA.toCurvedAInfinityAlgebra M where
  toFun MM := MM.toCurvedAInfinityRightModule
  invFun MM := MM.toAInfinityRightModule
  left_inv MM := MM.toAInfinityRightModule_toCurvedAInfinityRightModule
  right_inv MM := MM.toCurvedAInfinityRightModule_toAInfinityRightModule

@[simp]
theorem curvedEquiv_apply (MM : AInfinityRightModule AA M) :
    curvedEquiv AA MM = MM.toCurvedAInfinityRightModule :=
  (rfl)

@[simp]
theorem curvedEquiv_symm_apply (MM : CurvedAInfinityRightModule AA.toCurvedAInfinityAlgebra M) :
    (curvedEquiv AA).symm MM = MM.toAInfinityRightModule :=
  (rfl)

end AInfinityRightModule

end TauCeti
