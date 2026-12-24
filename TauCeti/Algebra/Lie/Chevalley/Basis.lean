/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Reductive
public import Mathlib.Algebra.Lie.Basis.Basic
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Lie.Chevalley.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Base.CartanMatrix
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.TensorProduct.ZSMul

/-!
# The Lie algebra basis of a rational Chevalley Lie algebra

Let `P` be a finite root datum with a table `c` of Chevalley constants. The derived ideal of the
rational Chevalley Lie algebra `ℚ ⊗ ChevalleyLieAlgebra c` contains the root vectors and the
coroots. This file records their brackets, and proves that for a base `b` of `P` the root vectors of
the simple roots and of their negatives form a `LieAlgebra.Basis` of the derived ideal with matrix
`b.cartanMatrix`. The lattices need not be finitely generated, and the root datum may have a central
torus.

## Main definitions

* `RootPairing.ChevalleyConstants.derivedRoot`, `RootPairing.ChevalleyConstants.derivedCoroot`:
  the root vectors and the coroots as elements of the derived ideal.
* `RootPairing.Base.chevalleyLieBasis`: the simple root vectors as a `LieAlgebra.Basis` of the
  derived ideal.

## Implementation notes

`RootPairing.Base.chevalleyLieBasis` follows Mathlib's `LieAlgebra.exists_basis_of_base`,
which gives such a basis for a Killing Lie algebra from its root spaces, and has the same matrix and
the same choice of generators. The proof that the simple root vectors generate the derived ideal
follows Mathlib's `LieAlgebra.lieSpan_range_union_eq_top_of_mem_rootSpace`: induction on the roots
for a root and its negative together, and then the coroots as brackets of root vectors.

## References

* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §25
-/

public section

open LieAlgebra Module Set TauCeti TensorProduct
open RootPairing.ChevalleyLieAlgebra

/-! ### Root vectors and coroots in the derived ideal -/

namespace RootPairing.ChevalleyConstants

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (c : P.ChevalleyConstants)

local notation "A₀" => ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c

/-- A root vector, in the derived ideal of the rational Chevalley Lie algebra. -/
noncomputable def derivedRoot (i : ι) : derivedSeries ℚ A₀ 1 :=
  ⟨1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, tmul_root_mem_derivedSeries_one c ℚ i⟩

/-- A coroot, in the derived ideal of the rational Chevalley Lie algebra. -/
noncomputable def derivedCoroot (i : ι) : derivedSeries ℚ A₀ 1 :=
  ⟨1 ⊗ₜ[ℤ] cartan c (P.coroot i), tmul_cartan_coroot_mem_derivedSeries_one c ℚ i⟩

@[simp]
theorem coe_derivedRoot (i : ι) : (c.derivedRoot i : A₀) = 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i :=
  (rfl)

@[simp]
theorem coe_derivedCoroot (i : ι) :
    (c.derivedCoroot i : A₀) = 1 ⊗ₜ[ℤ] cartan c (P.coroot i) := (rfl)

/-- The inclusion of the derived ideal commutes with integer multiples. -/
private theorem coe_zsmul_derivedRoot (n : ℤ) (i : ι) :
    ((n • c.derivedRoot i : derivedSeries ℚ A₀ 1) : A₀) =
      n • (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i := by
  rw [AddSubgroupClass.coe_zsmul, coe_derivedRoot]

/-- The Cartan vectors act by zero on the coroots. This is the `simp` form of
`RootPairing.ChevalleyConstants.lie_derivedCoroot_derivedCoroot`: `simp` first rewrites the bracket
of two elements of the derived ideal as the action of the first one, regarded as an element of the
Lie algebra. -/
@[simp]
theorem tmul_cartan_lie_derivedCoroot (y : Y) (j : ι) :
    ⁅(1 ⊗ₜ[ℤ] cartan c y : A₀), c.derivedCoroot j⁆ = 0 :=
  Subtype.ext <| by
    refine (LieSubmodule.coe_bracket (derivedSeries ℚ A₀ 1) _ _).trans ?_
    rw [coe_derivedCoroot, tmul_cartan_lie_tmul_cartan, LieSubmodule.coe_zero]

/-- A Cartan vector acts on a root vector by the value of the root. This is the `simp` form of
`RootPairing.ChevalleyConstants.lie_derivedCoroot_derivedRoot`, for every Cartan vector. -/
@[simp]
theorem tmul_cartan_lie_derivedRoot (y : Y) (j : ι) :
    ⁅(1 ⊗ₜ[ℤ] cartan c y : A₀), c.derivedRoot j⁆ =
      P.toLinearMap (P.root j) y • c.derivedRoot j :=
  Subtype.ext <| by
    refine (LieSubmodule.coe_bracket (derivedSeries ℚ A₀ 1) _ _).trans ?_
    rw [coe_derivedRoot, ExtendScalars.bracket_tmul, mul_one, cartan_lie_root, tmul_zsmul,
      coe_zsmul_derivedRoot]

/-- A root vector acts on a coroot by minus the pairing of the root and the coroot. This is the
`simp` form of the bracket `⁅c.derivedRoot i, c.derivedCoroot j⁆`. -/
@[simp]
theorem tmul_root_lie_derivedCoroot (i j : ι) :
    ⁅(1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i : A₀), c.derivedCoroot j⁆ =
      -(P.pairing i j • c.derivedRoot i) :=
  Subtype.ext <| by
    refine (LieSubmodule.coe_bracket (derivedSeries ℚ A₀ 1) _ _).trans ?_
    rw [coe_derivedCoroot, ExtendScalars.bracket_tmul, mul_one, root_lie_cartan,
      root_coroot_eq_pairing, tmul_neg, tmul_zsmul, LieSubmodule.coe_neg, coe_zsmul_derivedRoot]

/-- The root vector of a root acts on the root vector of its negative by giving the coroot. This is
the `simp` form of `RootPairing.ChevalleyConstants.lie_derivedRoot_reflectionPerm`. -/
@[simp]
theorem tmul_root_lie_derivedRoot_reflectionPerm (i : ι) :
    ⁅(1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i : A₀), c.derivedRoot (P.reflectionPerm i i)⁆ =
      c.derivedCoroot i :=
  Subtype.ext <| by
    refine (LieSubmodule.coe_bracket (derivedSeries ℚ A₀ 1) _ _).trans ?_
    rw [coe_derivedRoot, coe_derivedCoroot, tmul_root_lie_tmul_root_reflectionPerm]

/-- The coroots commute. -/
theorem lie_derivedCoroot_derivedCoroot (i j : ι) : ⁅c.derivedCoroot i, c.derivedCoroot j⁆ = 0 :=
  Subtype.ext <| by
    refine (LieSubalgebra.coe_bracket (derivedSeries ℚ A₀ 1 : LieSubalgebra ℚ A₀) _ _).trans ?_
    rw [coe_derivedCoroot, coe_derivedCoroot, tmul_cartan_lie_tmul_cartan, LieSubmodule.coe_zero]

/-- The bracket of the root vectors of a root and of its negative is the coroot. -/
theorem lie_derivedRoot_reflectionPerm (i : ι) :
    ⁅c.derivedRoot i, c.derivedRoot (P.reflectionPerm i i)⁆ = c.derivedCoroot i :=
  Subtype.ext <| by
    refine (LieSubalgebra.coe_bracket (derivedSeries ℚ A₀ 1 : LieSubalgebra ℚ A₀) _ _).trans ?_
    rw [coe_derivedRoot, coe_derivedRoot, coe_derivedCoroot, tmul_root_lie_tmul_root_reflectionPerm]

/-- A coroot acts on a root vector by the pairing of the root and the coroot. -/
theorem lie_derivedCoroot_derivedRoot (i j : ι) :
    ⁅c.derivedCoroot i, c.derivedRoot j⁆ = P.pairing j i • c.derivedRoot j :=
  Subtype.ext <| by
    refine (LieSubalgebra.coe_bracket (derivedSeries ℚ A₀ 1 : LieSubalgebra ℚ A₀) _ _).trans ?_
    rw [coe_derivedCoroot, coe_derivedRoot, ExtendScalars.bracket_tmul, mul_one,
      cartan_lie_root, root_coroot_eq_pairing, tmul_zsmul, coe_zsmul_derivedRoot]

/-- If the sum of two roots is a root, the bracket of their root vectors is the structure constant
times the root vector of the sum. -/
theorem lie_derivedRoot_of_root_eq_add {i j k : ι} (h : P.root k = P.root i + P.root j) :
    ⁅c.derivedRoot i, c.derivedRoot j⁆ = c.structConst i j • c.derivedRoot k :=
  Subtype.ext <| by
    refine (LieSubalgebra.coe_bracket (derivedSeries ℚ A₀ 1 : LieSubalgebra ℚ A₀) _ _).trans ?_
    rw [coe_derivedRoot, coe_derivedRoot, ExtendScalars.bracket_tmul, mul_one,
      root_lie_root_of_root_eq_add c h, tmul_zsmul, coe_zsmul_derivedRoot]

/-- If the sum of two roots is neither zero nor a root, their root vectors commute. -/
theorem lie_derivedRoot_of_notMem_of_add_ne_zero {i j : ι}
    (hnot : P.root i + P.root j ∉ range P.root) (hne : P.root i + P.root j ≠ 0) :
    ⁅c.derivedRoot i, c.derivedRoot j⁆ = 0 :=
  Subtype.ext <| by
    refine (LieSubalgebra.coe_bracket (derivedSeries ℚ A₀ 1 : LieSubalgebra ℚ A₀) _ _).trans ?_
    rw [coe_derivedRoot, coe_derivedRoot, ExtendScalars.bracket_tmul,
      root_lie_root_of_notMem_of_add_ne_zero c hnot hne, tmul_zero, LieSubmodule.coe_zero]

end RootPairing.ChevalleyConstants

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (b : P.Base) (c : P.ChevalleyConstants)

local notation "A₀" => ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c

/-! ### The simple root vectors generate the derived ideal -/

private theorem derivedRoot_mem_lieSpan (i : ι) :
    c.derivedRoot i ∈ LieSubalgebra.lieSpan ℚ _
      (range (fun i : b.support ↦ c.derivedRoot i) ∪
        range fun i : b.support ↦ c.derivedRoot (P.reflectionPerm i i)) := by
  have : P.IsReduced := c.isReduced
  set S := LieSubalgebra.lieSpan ℚ (derivedSeries ℚ A₀ 1)
      (range (fun i : b.support ↦ c.derivedRoot i) ∪
        range fun i : b.support ↦ c.derivedRoot (P.reflectionPerm i i))
  -- A bracket of root vectors with sum a root is a nonzero multiple of the root vector.
  have hadd {i j k : ι} (h : P.root k = P.root i + P.root j) (hi : c.derivedRoot i ∈ S)
      (hj : c.derivedRoot j ∈ S) : c.derivedRoot k ∈ S := by
    have hl := S.lie_mem hi hj
    rw [c.lie_derivedRoot_of_root_eq_add h, ← Int.cast_smul_eq_zsmul ℚ] at hl
    exact (S.toSubmodule.smul_mem_iff (Int.cast_ne_zero.mpr (c.structConst_ne_zero h))).mp hl
  suffices h : c.derivedRoot i ∈ S ∧ c.derivedRoot (P.reflectionPerm i i) ∈ S from h.1
  refine b.induction_add i (p := fun i ↦ c.derivedRoot i ∈ S ∧
    c.derivedRoot (P.reflectionPerm i i) ∈ S) (fun i hi ↦ ⟨hi.2, ?_⟩) (fun i hi ↦ ⟨?_, ?_⟩) ?_
  · have h : P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i :=
      TauCeti.reflectionPerm_self_involutive P i
    rw [h]
    exact hi.1
  · exact LieSubalgebra.subset_lieSpan (Or.inl ⟨⟨i, hi⟩, rfl⟩)
  · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨⟨i, hi⟩, rfl⟩)
  · intro i j k h hi hj
    have hj' : c.derivedRoot j ∈ S ∧ c.derivedRoot (P.reflectionPerm j j) ∈ S :=
      ⟨LieSubalgebra.subset_lieSpan (Or.inl ⟨⟨j, hj⟩, rfl⟩),
        LieSubalgebra.subset_lieSpan (Or.inr ⟨⟨j, hj⟩, rfl⟩)⟩
    exact ⟨hadd h hi.1 hj'.1,
      hadd (by simp only [P.root_reflectionPerm_self, h, neg_add]) hi.2 hj'.2⟩

private theorem lieSpan_derivedRoot_eq_top :
    LieSubalgebra.lieSpan ℚ (derivedSeries ℚ A₀ 1)
      (range (fun i : b.support ↦ c.derivedRoot i) ∪
        range fun i : b.support ↦ c.derivedRoot (P.reflectionPerm i i)) = ⊤ := by
  set S := LieSubalgebra.lieSpan ℚ (derivedSeries ℚ A₀ 1)
      (range (fun i : b.support ↦ c.derivedRoot i) ∪
        range fun i : b.support ↦ c.derivedRoot (P.reflectionPerm i i))
  have hS (i : ι) : c.derivedRoot i ∈ S := b.derivedRoot_mem_lieSpan c i
  refine eq_top_iff.mpr fun x _ ↦ ?_
  suffices h : (derivedSeries ℚ A₀ 1).toSubmodule ≤
      S.toSubmodule.map (derivedSeries ℚ A₀ 1).toSubmodule.subtype by
    obtain ⟨y, hy, hyx⟩ := h x.property
    rw [Submodule.subtype_apply] at hyx
    exact Subtype.ext hyx ▸ hy
  refine (derivedSeries_one_eq_span c ℚ).le.trans (Submodule.span_le.mpr ?_)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨c.derivedCoroot i, c.lie_derivedRoot_reflectionPerm i ▸ S.lie_mem (hS _) (hS _),
      c.coe_derivedCoroot i⟩
  · exact ⟨c.derivedRoot i, hS i, c.coe_derivedRoot i⟩

private theorem linearIndependent_derivedCoroot :
    LinearIndependent ℚ fun i : b.support ↦ c.derivedCoroot i := by
  refine .of_comp (derivedSeries ℚ A₀ 1).toSubmodule.subtype ?_
  have h : (derivedSeries ℚ A₀ 1).toSubmodule.subtype ∘ (fun i : b.support ↦ c.derivedCoroot i) =
      fun i : b.support ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i) :=
    funext fun i ↦ c.coe_derivedCoroot i
  rw [h]
  exact Module.Flat.linearIndependent_one_tmul <| b.linearIndepOn_coroot.linearIndependent.map'
    (cartan c) (LinearMap.ker_eq_bot.mpr (cartan_injective c))

/-- **The simple root vectors of the rational Chevalley Lie algebra**, as a Lie algebra basis of
its derived ideal: `h i` is the coroot, `e i` the root vector of the simple root `i`, and `f i` the
root vector of its negative. -/
noncomputable def chevalleyLieBasis :
    LieAlgebra.Basis b.support
      (LieSubalgebra.lieSpan ℚ (derivedSeries ℚ A₀ 1)
        (range fun i : b.support ↦ c.derivedCoroot i)) where
  A := b.cartanMatrix
  h i := c.derivedCoroot i
  e i := c.derivedRoot i
  f i := c.derivedRoot (P.reflectionPerm i i)
  cartan_eq_lieSpan := rfl
  span_ef := b.lieSpan_derivedRoot_eq_top c
  linInd := b.linearIndependent_derivedCoroot c
  nondegen := b.cartanMatrix_nondegenerate'
  sl2 i :=
    { h_ne_zero := (b.linearIndependent_derivedCoroot c).ne_zero i
      lie_e_f := c.lie_derivedRoot_reflectionPerm i
      lie_h_e_nsmul := by
        rw [c.lie_derivedCoroot_derivedRoot, P.pairing_same, ofNat_smul_eq_nsmul]
      lie_h_f_nsmul := by
        rw [c.lie_derivedCoroot_derivedRoot, P.pairing_reflectionPerm_self_left, P.pairing_same,
          neg_smul, ofNat_smul_eq_nsmul] }
  lie_h_h _ _ := c.lie_derivedCoroot_derivedCoroot _ _
  lie_h_e i j := by rw [c.lie_derivedCoroot_derivedRoot, cartanMatrix_apply_int]
  lie_h_f i j := by
    rw [c.lie_derivedCoroot_derivedRoot, cartanMatrix_apply_int, P.pairing_reflectionPerm_self_left]
  lie_e_f_ne i j hij := by
    refine c.lie_derivedRoot_of_notMem_of_add_ne_zero ?_ ?_ <;>
      rw [P.root_reflectionPerm_self, ← sub_eq_add_neg]
    · exact b.sub_notMem_range_root i.property j.property
    · exact fun h ↦ hij (Subtype.ext (P.root.injective (sub_eq_zero.mp h)))

section Fields

variable (i : b.support)

@[simp]
theorem chevalleyLieBasis_A : (b.chevalleyLieBasis c).A = b.cartanMatrix := (rfl)

@[simp]
theorem chevalleyLieBasis_h : (b.chevalleyLieBasis c).h i = c.derivedCoroot i := (rfl)

@[simp]
theorem chevalleyLieBasis_e : (b.chevalleyLieBasis c).e i = c.derivedRoot i := (rfl)

@[simp]
theorem chevalleyLieBasis_f :
    (b.chevalleyLieBasis c).f i = c.derivedRoot (P.reflectionPerm i i) := (rfl)

end Fields

end RootPairing.Base
