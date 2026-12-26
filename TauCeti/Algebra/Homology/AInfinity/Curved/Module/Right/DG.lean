/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Curved.DG
public import TauCeti.Algebra.Homology.AInfinity.Curved.Module.Right.Basic
public import TauCeti.Algebra.Homology.Curved.Module.Right.Defs

/-!
# Curved differential graded right modules as curved right `A∞` modules

Let `(A, d, w)` be a curved differential graded algebra and `𝒜` its curved `A∞` algebra
(`TauCeti.IsCurvedDGAlgebra.toCurvedAInfinityAlgebra`), with curvature `m₀ = w`, `m₁ = d` and
`m₂` the product. A curved differential graded right module `(M, d_M)` over `(A, d, w)`
(`TauCeti.IsCurvedDGRightModule`) is a curved right `A∞` module over `𝒜` with `m₁^M = d_M`,
`m₂^M(x, a) = x a` and no higher operations
(`TauCeti.IsCurvedDGRightModule.toCurvedAInfinityRightModule`). The curved module Stasheff
identities of arities one to three are the curvature equation `d_M (d_M x) = x w`, the graded
Leibniz rule and the associativity of the action. In arity two the curvature insertions have outer
arity three and vanish, and every identity of arity at least four vanishes term by term.

Conversely, fix a grading `ℳ` of `M`. A curved right `A∞` module structure over `𝒜` with grading
`ℳ`, whose binary operation is the action and whose ternary operation vanishes, makes its unary
operation a curved differential graded right module
(`TauCeti.CurvedAInfinityRightModule.isCurvedDGRightModule`): this is the differential graded
truncation. If all its higher operations vanish, it is the curved right
`A∞` module of that curved differential graded right module
(`TauCeti.CurvedAInfinityRightModule.eq_toCurvedAInfinityRightModule`).

The two constructions match the right-module curvature conventions: the curved module identity
of arity one, `d_M (d_M x) = m₂^M(x, m₀)`, is the equation `d_M (d_M x) = x w` of
`TauCeti.IsCurvedDGRightModule` on the nose.

## Main definitions

* `TauCeti.IsCurvedDGRightModule.toCurvedAInfinityRightModule`: the curved right `A∞` module of a
  curved differential graded right module.

## Main results

* `TauCeti.IsCurvedDGRightModule.toCurvedAInfinityRightModule_m_one_apply`,
  `TauCeti.IsCurvedDGRightModule.toCurvedAInfinityRightModule_m_two_apply` and
  `TauCeti.IsCurvedDGRightModule.toCurvedAInfinityRightModule_m_of_three_le`: its operations are
  the differential, the action and zero.
* `TauCeti.CurvedAInfinityRightModule.isCurvedDGRightModule`: the differential graded truncation
  of a curved right `A∞` module.
* `TauCeti.CurvedAInfinityRightModule.eq_toCurvedAInfinityRightModule`: a curved right `A∞`
  module with grading `ℳ`, the action as binary operation and no higher operations is the curved
  right `A∞` module of its truncation.

## References

* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Section 6.2, for
  curved DG modules. His curvature is the negative of the right-module curvature used here.
* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Chapter 3.
-/

public section

open MulOpposite
open _root_.MultilinearMap (evalNat evalNat_def)

namespace TauCeti

universe uR uA uM

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [DirectSum.Decomposition ℳ]

/-! ### The curved right `A∞` module of a curved DG right module -/

namespace IsCurvedDGRightModule

/-- The operations of a curved differential graded right module with differential `dM`:
`m₁^M = dM`, `m₂^M(x, a) = x a`, and zero otherwise. -/
private noncomputable def dgRightModuleOperation (dM : M →ₗ[R] M) :
    (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n - 1) ↦ A) M
  | 0 => 0
  | 1 => (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R) (fun _ : Fin 0 ↦ A)
      M).toLinearMap ∘ₗ dM
  | 2 => (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) A M (0 : Fin 1)).toLinearMap ∘ₗ
      LinearMap.mk₂ R (fun x a ↦ op a • x) (fun _ _ _ ↦ smul_add ..)
        (fun _ _ _ ↦ (smul_comm ..).symm) (fun _ _ _ ↦ by rw [op_add, add_smul])
        (fun _ _ _ ↦ by rw [op_smul, smul_assoc])
  | _ + 3 => 0

variable {dM : M →ₗ[R] M}

private theorem dgRightModuleOperation_one_apply (x : M) :
    dgRightModuleOperation (A := A) dM 1 x ![] = dM x :=
  (rfl)

private theorem dgRightModuleOperation_two_apply (x : M) (b : A) :
    dgRightModuleOperation dM 2 x ![b] = op b • x :=
  (rfl)

private theorem dgRightModuleOperation_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    dgRightModuleOperation (A := A) dM n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- The operations of a curved differential graded right module satisfy every curved module
Stasheff identity on a homogeneous module input. -/
private theorem stasheffSum_dgRightModuleOperation {h : IsCurvedDGAlgebra 𝒜 d w}
    (hM : IsCurvedDGRightModule h ℳ dM) (n : ℕ) {x : M} {e : ℤ} (hx : x ∈ ℳ e)
    (deg : ℕ → ℤ) (a : ℕ → A) :
    CurvedAInfinityRightModule.stasheffSum h.toCurvedAInfinityAlgebra
      (dgRightModuleOperation dM) x e deg a n = 0 := by
  match n with
  | 0 =>
    rw [CurvedAInfinityRightModule.stasheffSum_zero, dgRightModuleOperation_one_apply,
      dgRightModuleOperation_one_apply, dgRightModuleOperation_two_apply,
      IsCurvedDGAlgebra.curvature_toCurvedAInfinityAlgebra, hM.sq_eq, sub_self]
  | 1 =>
    rw [CurvedAInfinityRightModule.stasheffSum_one, dgRightModuleOperation_of_three_le le_rfl,
      dgRightModuleOperation_two_apply, dgRightModuleOperation_two_apply,
      dgRightModuleOperation_two_apply, dgRightModuleOperation_one_apply,
      dgRightModuleOperation_one_apply, IsCurvedDGAlgebra.toCurvedAInfinityAlgebra_m_one_apply,
      hM.leibniz hx, negOnePow_smul_eq_negOnePowCast_smul (R := R)]
    simp
  | 2 =>
    -- Only the two associativity terms survive: every other term has an operation of arity three
    -- or four.
    have key : dgRightModuleOperation dM 2 (dgRightModuleOperation dM 2 x ![a 0]) ![a 1] +
        -dgRightModuleOperation dM 2 x ![a 0 * a 1] = 0 := by
      rw [dgRightModuleOperation_two_apply, dgRightModuleOperation_two_apply,
        dgRightModuleOperation_two_apply, op_mul, mul_smul, add_neg_cancel]
    rw [CurvedAInfinityRightModule.stasheffSum_def, AInfinityRightModule.stasheffSum_def,
      AInfinity.curvatureInsertionSum_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, Nat.reduceAdd, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_insert (show 1 ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton,
      dgRightModuleOperation_of_three_le (n := 3) le_rfl,
      dgRightModuleOperation_of_three_le (n := 4) (by norm_num)]
    simpa [evalNat_def, IsCurvedDGAlgebra.toCurvedAInfinityAlgebra_m_two_apply,
      negOnePowCast_even even_two, negOnePowCast_one,
      dgRightModuleOperation_of_three_le (n := 3) le_rfl] using key
  | n + 3 =>
    exact CurvedAInfinityRightModule.stasheffSum_eq_zero_of_m_eq_zero_of_three_le _
      (fun _ ↦ dgRightModuleOperation_of_three_le)
      (fun _ ↦ h.toCurvedAInfinityAlgebra_m_of_three_le) x e deg a (by omega)

variable {h : IsCurvedDGAlgebra 𝒜 d w}

/-- **The curved right `A∞` module of a curved differential graded right module** `(M, d_M)` over
`(A, d, w)`: a curved right module over the curved `A∞` algebra of `(A, d, w)`, with
`m₁^M = d_M`, `m₂^M(x, a) = x a`, and no higher operations. -/
noncomputable def toCurvedAInfinityRightModule (hM : IsCurvedDGRightModule h ℳ dM) :
    CurvedAInfinityRightModule h.toCurvedAInfinityAlgebra M where
  grading := InternalGrading.ofDecomposition ℳ
  m := dgRightModuleOperation dM
  m_zero := rfl
  m_mem_piece n x p hx b e hb := by
    rw [InternalGrading.ofDecomposition_piece] at hx ⊢
    match n with
    | 0 =>
      have hb : b = ![] := Subsingleton.elim _ _
      subst hb
      rw [dgRightModuleOperation_one_apply]
      simpa using hM.isHomogeneous.map_mem hx
    | 1 =>
      have hb' : b = ![b 0] := by
        ext i
        fin_cases i
        rfl
      have hop : op (b 0) ∈ (InternalGrading.ofDecomposition 𝒜).opposite.piece (e 0) := by
        simpa using hb 0
      rw [hb', dgRightModuleOperation_two_apply]
      simpa [add_comm] using SetLike.GradedSMul.smul_mem hop hx
    | n + 2 =>
      rw [dgRightModuleOperation_of_three_le (by omega), LinearMap.zero_apply, _root_.zero_apply]
      exact zero_mem _
  stasheff n _ _ hx deg a _ := by
    rw [InternalGrading.ofDecomposition_piece] at hx
    exact stasheffSum_dgRightModuleOperation hM n hx deg a

variable (hM : IsCurvedDGRightModule h ℳ dM)

/-- The curved right `A∞` module of a curved differential graded right module carries the grading
of the module. -/
@[simp]
theorem toCurvedAInfinityRightModule_grading :
    hM.toCurvedAInfinityRightModule.grading = InternalGrading.ofDecomposition ℳ :=
  (rfl)

/-- The unary operation of the curved right `A∞` module of a curved differential graded right
module is its differential. -/
@[simp]
theorem toCurvedAInfinityRightModule_m_one_apply (x : M) (b : Fin 0 → A) :
    hM.toCurvedAInfinityRightModule.m 1 x b = dM x :=
  (rfl)

/-- The binary operation of the curved right `A∞` module of a curved differential graded right
module is the action. -/
@[simp]
theorem toCurvedAInfinityRightModule_m_two_apply (x : M) (b : Fin 1 → A) :
    hM.toCurvedAInfinityRightModule.m 2 x b = op (b 0) • x :=
  (rfl)

/-- The operations of arity at least three of the curved right `A∞` module of a curved
differential graded right module vanish. -/
theorem toCurvedAInfinityRightModule_m_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    hM.toCurvedAInfinityRightModule.m n = 0 :=
  dgRightModuleOperation_of_three_le hn

/-- The simp-normal form of `toCurvedAInfinityRightModule_m_of_three_le`. -/
@[simp]
theorem toCurvedAInfinityRightModule_m_add_three (n : ℕ) :
    hM.toCurvedAInfinityRightModule.m (n + 3) = 0 :=
  hM.toCurvedAInfinityRightModule_m_of_three_le (by omega)

/-- The differential of the curved right `A∞` module of a curved differential graded right module
is its differential. -/
@[simp]
theorem differential_toCurvedAInfinityRightModule :
    hM.toCurvedAInfinityRightModule.differential = dM := by
  ext x
  rw [CurvedAInfinityRightModule.differential_apply]
  rfl

end IsCurvedDGRightModule

/-! ### The differential graded truncation -/

namespace CurvedAInfinityRightModule

variable {h : IsCurvedDGAlgebra 𝒜 d w}

/-- **The differential graded truncation.** If the grading of a curved right `A∞` module
structure over the curved `A∞` algebra of `(A, d, w)` is `ℳ`, its binary operation is the action
and its ternary operation vanishes, then its unary operation is a curved differential graded right
module over `(A, d, w)`, for the grading `ℳ`. -/
theorem isCurvedDGRightModule (MM : CurvedAInfinityRightModule h.toCurvedAInfinityAlgebra M)
    (hG : MM.grading = InternalGrading.ofDecomposition ℳ)
    (hm₂ : ∀ x b, MM.m 2 x ![b] = op b • x) (hm₃ : MM.m 3 = 0) :
    IsCurvedDGRightModule h ℳ MM.differential where
  isHomogeneous := LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    simpa [hG] using MM.differential_mem_piece (p := p) (by simpa [hG] using hx)
  leibniz {q x} hx b := by
    have hx' : x ∈ MM.grading.piece q := by simpa [hG] using hx
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i b =>
      have hs := MM.stasheff 1 hx' (fun _ ↦ i) (fun _ ↦ (b : A)) fun _ _ ↦ by simp
      rw [stasheffSum_one, hm₃] at hs
      simpa [hm₂, sub_eq_zero, sub_eq_iff_eq_add, add_comm,
        ← negOnePow_smul_eq_negOnePowCast_smul (R := R)] using hs
    | add b c hb hc =>
      simp only [op_add, add_smul, map_add, hb, hc, smul_add]
      abel
  sq_eq x := by
    rw [differential_differential, hm₂, IsCurvedDGAlgebra.curvature_toCurvedAInfinityAlgebra]

/-- A curved right `A∞` module structure over the curved `A∞` algebra of `(A, d, w)` whose grading
is `ℳ`, whose binary operation is the action and whose higher operations vanish is the curved right
`A∞` module of the curved differential graded right module given by its unary operation. -/
theorem eq_toCurvedAInfinityRightModule
    (MM : CurvedAInfinityRightModule h.toCurvedAInfinityAlgebra M)
    (hG : MM.grading = InternalGrading.ofDecomposition ℳ)
    (hm₂ : ∀ x b, MM.m 2 x ![b] = op b • x) (hm : ∀ n, 3 ≤ n → MM.m n = 0) :
    MM = (MM.isCurvedDGRightModule hG hm₂ (hm 3 le_rfl)).toCurvedAInfinityRightModule := by
  refine ext (hG.trans (IsCurvedDGRightModule.toCurvedAInfinityRightModule_grading _).symm)
    (funext fun n ↦ ?_)
  match n with
  | 0 => rw [m_zero, m_zero]
  | 1 =>
    ext x b
    rw [IsCurvedDGRightModule.toCurvedAInfinityRightModule_m_one_apply, differential_apply]
    congr 1
    exact funext fun i : Fin 0 ↦ i.elim0
  | 2 =>
    ext x b
    rw [IsCurvedDGRightModule.toCurvedAInfinityRightModule_m_two_apply, ← hm₂]
    congr 1
    ext i
    fin_cases i
    rfl
  | n + 3 =>
    rw [IsCurvedDGRightModule.toCurvedAInfinityRightModule_m_add_three]
    exact hm (n + 3) (by omega)

end CurvedAInfinityRightModule

end TauCeti
