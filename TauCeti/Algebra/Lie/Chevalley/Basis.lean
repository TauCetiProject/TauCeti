/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Reductive
public import Mathlib.Algebra.Lie.Basis.Basic
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.RootSystem.Base.CartanMatrix
import TauCeti.LinearAlgebra.RootSystem.BaseChange.CorootSpan
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.TensorProduct.ZSMul

/-!
# The Lie algebra basis of the derived ideal of a Chevalley Lie algebra

Let `P` be a finite root datum with a table `c` of Chevalley constants, and let `A` be a commutative
ring. The derived ideal of the Chevalley Lie algebra `A ⊗ ChevalleyLieAlgebra c` over `A` contains
the coroots and, if `2` is invertible in `A`, the root vectors. This file records their brackets.
If `A` is a nontrivial `ℚ`-algebra, for example a field of characteristic zero, it proves that for a
base `b` of `P` the root vectors of the simple roots and of their negatives form a
`LieAlgebra.Basis` of the derived ideal with matrix `b.cartanMatrix`. The lattices need not be
finitely generated, and the root datum may have a central torus.

## Main definitions

* `RootPairing.ChevalleyConstants.derivedRoot`, `RootPairing.ChevalleyConstants.derivedCoroot`:
  the root vectors and the coroots as elements of the derived ideal. The root vectors need `2` to be
  invertible.
* `RootPairing.Base.chevalleyLieBasis`: the simple root vectors as a `LieAlgebra.Basis` of the
  derived ideal, over a nontrivial commutative `ℚ`-algebra.

## Main results

* `RootPairing.Base.range_baseChange_cartan_eq_center_sup_span_coroot`: over a commutative
  `ℚ`-algebra the Cartan part is spanned by the center and the simple coroots.
* `RootPairing.Base.lieSpan_cartan_union_root_eq_top`: the Cartan vectors and the root vectors of
  the simple roots and of their negatives generate the Chevalley Lie algebra over a `ℚ`-algebra.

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
  (c : P.ChevalleyConstants) (A : Type*) [CommRing A]

local notation "A₀" => A ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c

/-- A coroot, in the derived ideal of the Chevalley Lie algebra over a commutative ring `A`. -/
noncomputable def derivedCoroot (i : ι) : derivedSeries A A₀ 1 :=
  ⟨1 ⊗ₜ[ℤ] cartan c (P.coroot i), tmul_cartan_coroot_mem_derivedSeries_one c A i⟩

@[simp]
theorem coe_derivedCoroot (i : ι) :
    (c.derivedCoroot A i : A₀) = 1 ⊗ₜ[ℤ] cartan c (P.coroot i) := (rfl)

/-- The Cartan vectors act by zero on the coroots. In this lemma and the simp lemmas below, the
first element of the bracket is in the Lie algebra, since `simp` rewrites the bracket of two
elements of the derived ideal as the action of the first one, regarded as an element of the Lie
algebra. -/
@[simp]
theorem tmul_cartan_lie_derivedCoroot (y : Y) (j : ι) :
    ⁅(1 ⊗ₜ[ℤ] cartan c y : A₀), c.derivedCoroot A j⁆ = 0 :=
  Subtype.ext <| by
    rw [LieSubmodule.coe_bracket, coe_derivedCoroot, ExtendScalars.bracket_tmul, cartan_lie_cartan,
      tmul_zero, LieSubmodule.coe_zero]

variable [Invertible (2 : A)]

/-- A root vector, in the derived ideal of the Chevalley Lie algebra over a commutative ring `A` in
which `2` is invertible. -/
noncomputable def derivedRoot (i : ι) : derivedSeries A A₀ 1 :=
  ⟨1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, tmul_root_mem_derivedSeries_one c A i⟩

@[simp]
theorem coe_derivedRoot (i : ι) : (c.derivedRoot A i : A₀) = 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i :=
  (rfl)

/-- The inclusion of the derived ideal commutes with integer multiples. -/
private theorem coe_zsmul_derivedRoot (n : ℤ) (i : ι) :
    ((n • c.derivedRoot A i : derivedSeries A A₀ 1) : A₀) =
      n • (1 : A) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i := by
  rw [AddSubgroupClass.coe_zsmul, coe_derivedRoot]

/-- A Cartan vector acts on a root vector by the value of the root. -/
@[simp]
theorem tmul_cartan_lie_derivedRoot (y : Y) (j : ι) :
    ⁅(1 ⊗ₜ[ℤ] cartan c y : A₀), c.derivedRoot A j⁆ =
      P.toLinearMap (P.root j) y • c.derivedRoot A j :=
  Subtype.ext <| by
    rw [LieSubmodule.coe_bracket, coe_derivedRoot, ExtendScalars.bracket_tmul, mul_one,
      cartan_lie_root, tmul_zsmul, coe_zsmul_derivedRoot]

/-- The bracket of a root vector with a coroot is minus the pairing of the root and the coroot,
times the root vector. -/
@[simp]
theorem tmul_root_lie_derivedCoroot (i j : ι) :
    ⁅(1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i : A₀), c.derivedCoroot A j⁆ =
      -(P.pairing i j • c.derivedRoot A i) :=
  Subtype.ext <| by
    rw [LieSubmodule.coe_bracket, coe_derivedCoroot, ExtendScalars.bracket_tmul, mul_one,
      root_lie_cartan, root_coroot_eq_pairing, tmul_neg, tmul_zsmul, LieSubmodule.coe_neg,
      coe_zsmul_derivedRoot]

/-- The bracket of the root vectors of a root and of its negative is the coroot. -/
@[simp]
theorem tmul_root_lie_derivedRoot_reflectionPerm (i : ι) :
    ⁅(1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i : A₀), c.derivedRoot A (P.reflectionPerm i i)⁆ =
      c.derivedCoroot A i :=
  Subtype.ext <| by
    rw [LieSubmodule.coe_bracket, coe_derivedRoot, coe_derivedCoroot, ExtendScalars.bracket_tmul,
      mul_one, root_lie_root_reflectionPerm]

/-- If the sum of two roots is a root, the bracket of their root vectors is the structure constant
times the root vector of the sum. -/
theorem lie_derivedRoot_of_root_eq_add {i j k : ι} (h : P.root k = P.root i + P.root j) :
    ⁅c.derivedRoot A i, c.derivedRoot A j⁆ = c.structConst i j • c.derivedRoot A k :=
  Subtype.ext <| by
    rw [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, coe_derivedRoot, coe_derivedRoot,
      ExtendScalars.bracket_tmul, mul_one, root_lie_root_of_root_eq_add c h, tmul_zsmul,
      coe_zsmul_derivedRoot]

/-- If the sum of two roots is neither zero nor a root, their root vectors commute. -/
theorem lie_derivedRoot_of_notMem_of_add_ne_zero {i j : ι}
    (hnot : P.root i + P.root j ∉ range P.root) (hne : P.root i + P.root j ≠ 0) :
    ⁅c.derivedRoot A i, c.derivedRoot A j⁆ = 0 :=
  Subtype.ext <| by
    rw [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, coe_derivedRoot, coe_derivedRoot,
      ExtendScalars.bracket_tmul, root_lie_root_of_notMem_of_add_ne_zero c hnot hne, tmul_zero,
      LieSubmodule.coe_zero]

end RootPairing.ChevalleyConstants

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (b : P.Base) (c : P.ChevalleyConstants) (A : Type*) [CommRing A] [Algebra ℚ A]
  [Invertible (2 : A)]

local notation "A₀" => A ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c

/-! ### The Cartan part -/

omit [Invertible (2 : A)] in
/-- **The Cartan part is spanned by the center and the simple coroots**, over every commutative
`ℚ`-algebra. The cocharacter lattice need not split into central and coroot directions over
`ℤ`. -/
theorem range_baseChange_cartan_eq_center_sup_span_coroot :
    LinearMap.range ((cartan c).baseChange A) = (center A A₀).toSubmodule ⊔
      Submodule.span A (range fun i : b.support ↦ (1 : A) ⊗ₜ[ℤ] cartan c (P.coroot i)) := by
  refine le_antisymm ?_ (sup_le (fun z hz ↦ ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨y, rfl⟩
    -- The complement of the coroot span in `A ⊗ Y` is the common kernel of the roots.
    obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.1 <|
      (P.isCompl_span_coroot_iInf_ker_baseChange A).symm.sup_eq_top ▸ Submodule.mem_top (x := y)
    rw [map_add]
    refine Submodule.add_mem_sup
      ((baseChange_cartan_mem_center_iff c A z).2 (by simpa using hz)) ?_
    refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem hd)
    rintro _ ⟨i, rfl⟩
    -- A coroot is an integral combination of the simple ones.
    have h := Submodule.apply_mem_span_image_of_mem_span
      ((TensorProduct.mk ℤ A _ 1).comp (cartan c)) (b.coroot_mem_span_int i)
    rw [← image_comp, image_eq_range] at h
    simpa using Submodule.span_le_restrictScalars ℤ A _ h
  · obtain ⟨hr, -⟩ := (mem_center_baseChange_iff c A z).1 hz
    exact ⟨(baseChangeEquiv c A z).1, (baseChangeEquiv c A).injective (by
      rw [baseChangeEquiv_cartan]; exact Prod.ext rfl hr.symm)⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨1 ⊗ₜ P.coroot i, by simp⟩

/-! ### The simple root vectors generate the derived ideal -/

private theorem derivedRoot_mem_lieSpan (i : ι) :
    c.derivedRoot A i ∈ LieSubalgebra.lieSpan A _
      (range (fun i : b.support ↦ c.derivedRoot A i) ∪
        range fun i : b.support ↦ c.derivedRoot A (P.reflectionPerm i i)) := by
  have : P.IsReduced := c.isReduced
  set S := LieSubalgebra.lieSpan A (derivedSeries A A₀ 1)
      (range (fun i : b.support ↦ c.derivedRoot A i) ∪
        range fun i : b.support ↦ c.derivedRoot A (P.reflectionPerm i i))
  -- A bracket of root vectors with sum a root is a nonzero multiple of the root vector.
  have hadd {i j k : ι} (h : P.root k = P.root i + P.root j) (hi : c.derivedRoot A i ∈ S)
      (hj : c.derivedRoot A j ∈ S) : c.derivedRoot A k ∈ S := by
    have hl := S.lie_mem hi hj
    rw [c.lie_derivedRoot_of_root_eq_add A h, ← Int.cast_smul_eq_zsmul A] at hl
    have hu : IsUnit (c.structConst i j : A) := by
      simpa using isUnit_algebraMap_int_of_mem_nonZeroDivisors (R := A)
        (mem_nonZeroDivisors_of_ne_zero (c.structConst_ne_zero h))
    exact (S.toSubmodule.smul_mem_iff_of_isUnit hu).mp hl
  suffices h : c.derivedRoot A i ∈ S ∧ c.derivedRoot A (P.reflectionPerm i i) ∈ S from h.1
  refine b.induction_add i (p := fun i ↦ c.derivedRoot A i ∈ S ∧
    c.derivedRoot A (P.reflectionPerm i i) ∈ S) (fun i hi ↦ ⟨hi.2, ?_⟩) (fun i hi ↦ ⟨?_, ?_⟩) ?_
  · have h : P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i :=
      TauCeti.reflectionPerm_self_involutive P i
    rw [h]
    exact hi.1
  · exact LieSubalgebra.subset_lieSpan (Or.inl ⟨⟨i, hi⟩, rfl⟩)
  · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨⟨i, hi⟩, rfl⟩)
  · intro i j k h hi hj
    have hj' : c.derivedRoot A j ∈ S ∧ c.derivedRoot A (P.reflectionPerm j j) ∈ S :=
      ⟨LieSubalgebra.subset_lieSpan (Or.inl ⟨⟨j, hj⟩, rfl⟩),
        LieSubalgebra.subset_lieSpan (Or.inr ⟨⟨j, hj⟩, rfl⟩)⟩
    exact ⟨hadd h hi.1 hj'.1,
      hadd (by simp only [P.root_reflectionPerm_self, h, neg_add]) hi.2 hj'.2⟩

private theorem lieSpan_derivedRoot_eq_top :
    LieSubalgebra.lieSpan A (derivedSeries A A₀ 1)
      (range (fun i : b.support ↦ c.derivedRoot A i) ∪
        range fun i : b.support ↦ c.derivedRoot A (P.reflectionPerm i i)) = ⊤ := by
  set S := LieSubalgebra.lieSpan A (derivedSeries A A₀ 1)
      (range (fun i : b.support ↦ c.derivedRoot A i) ∪
        range fun i : b.support ↦ c.derivedRoot A (P.reflectionPerm i i))
  have hS (i : ι) : c.derivedRoot A i ∈ S := b.derivedRoot_mem_lieSpan c A i
  refine eq_top_iff.mpr fun x _ ↦ ?_
  suffices h : (derivedSeries A A₀ 1).toSubmodule ≤
      S.toSubmodule.map (derivedSeries A A₀ 1).toSubmodule.subtype by
    obtain ⟨y, hy, hyx⟩ := h x.property
    rw [Submodule.subtype_apply] at hyx
    exact Subtype.ext hyx ▸ hy
  refine (derivedSeries_one_eq_span c A).le.trans (Submodule.span_le.mpr ?_)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨c.derivedCoroot A i, by simpa using S.lie_mem (hS i) (hS (P.reflectionPerm i i)),
      c.coe_derivedCoroot A i⟩
  · exact ⟨c.derivedRoot A i, hS i, c.coe_derivedRoot A i⟩

omit [Invertible (2 : A)] in
/-- **Generators of the Chevalley Lie algebra** over a commutative `ℚ`-algebra: the Cartan vectors
and the root vectors of the simple roots and of their negatives. -/
theorem lieSpan_cartan_union_root_eq_top :
    LieSubalgebra.lieSpan A A₀
      (range (fun y ↦ 1 ⊗ₜ[ℤ] cartan c y) ∪
        range (fun i : b.support ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) ∪
        range fun i : b.support ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm i i)) =
      ⊤ := by
  have h2 : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ A)
  let : Invertible (2 : A) := h2.invertible
  set S := LieSubalgebra.lieSpan A A₀
      (range (fun y ↦ 1 ⊗ₜ[ℤ] cartan c y) ∪
        range (fun i : b.support ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) ∪
        range fun i : b.support ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm i i))
  -- The derived ideal is generated by the simple root vectors.
  have hD : ⊤ ≤ S.comap (derivedSeries A A₀ 1).incl := by
    rw [← b.lieSpan_derivedRoot_eq_top c A, LieSubalgebra.lieSpan_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, LieSubalgebra.mem_comap, LieIdeal.incl_apply,
        c.coe_derivedRoot A i]
      exact LieSubalgebra.subset_lieSpan (.inl (.inr ⟨i, rfl⟩))
    · rw [SetLike.mem_coe, LieSubalgebra.mem_comap, LieIdeal.incl_apply,
        c.coe_derivedRoot A (P.reflectionPerm i i)]
      exact LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule, eq_top_iff,
    ← range_baseChange_cartan_sup_derivedSeries_one c A]
  refine sup_le ?_ fun x hx ↦ ?_
  · rw [LinearMap.range_baseChange, Submodule.baseChange_le_iff_le_comap]
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, LieSubalgebra.mem_toSubmodule,
      TensorProduct.mk_apply]
    exact LieSubalgebra.subset_lieSpan (.inl (.inl ⟨y, rfl⟩))
  · have h := hD (LieSubalgebra.mem_top
      (⟨x, (LieSubmodule.mem_toSubmodule _).1 hx⟩ : derivedSeries A A₀ 1))
    rw [LieSubalgebra.mem_comap, LieIdeal.incl_apply] at h
    rwa [LieSubalgebra.mem_toSubmodule]

omit [Invertible (2 : A)] in
private theorem linearIndependent_derivedCoroot :
    LinearIndependent A fun i : b.support ↦ c.derivedCoroot A i := by
  refine .of_comp (derivedSeries A A₀ 1).toSubmodule.subtype ?_
  have h : (derivedSeries A A₀ 1).toSubmodule.subtype ∘ (fun i : b.support ↦ c.derivedCoroot A i) =
      fun i : b.support ↦ (1 : A) ⊗ₜ[ℤ] cartan c (P.coroot i) :=
    funext fun i ↦ c.coe_derivedCoroot A i
  rw [h]
  have : Module.Flat ℤ A := .trans ℤ ℚ A
  exact Module.Flat.linearIndependent_one_tmul <| b.linearIndepOn_coroot.linearIndependent.map'
    (cartan c) (LinearMap.ker_eq_bot.mpr (cartan_injective c))

variable [Nontrivial A]

/-- **The simple root vectors of the Chevalley Lie algebra** over a nontrivial commutative
`ℚ`-algebra `A`, as a Lie algebra basis of its derived ideal: `h i` is the coroot, `e i` the root
vector of the simple root `i`, and `f i` the root vector of its negative. -/
noncomputable def chevalleyLieBasis :
    LieAlgebra.Basis b.support
      (LieSubalgebra.lieSpan A (derivedSeries A A₀ 1)
        (range fun i : b.support ↦ c.derivedCoroot A i)) where
  A := b.cartanMatrix
  h i := c.derivedCoroot A i
  e i := c.derivedRoot A i
  f i := c.derivedRoot A (P.reflectionPerm i i)
  cartan_eq_lieSpan := rfl
  span_ef := b.lieSpan_derivedRoot_eq_top c A
  linInd := b.linearIndependent_derivedCoroot c A
  nondegen := b.cartanMatrix_nondegenerate'
  sl2 i :=
    { h_ne_zero := (b.linearIndependent_derivedCoroot c A).ne_zero i
      lie_e_f := by simp
      lie_h_e_nsmul := by simp [ofNat_smul_eq_nsmul]
      lie_h_f_nsmul := by simp [ofNat_smul_eq_nsmul] }
  lie_h_h _ _ := by simp
  lie_h_e i j := by simp [cartanMatrix_apply_int]
  lie_h_f i j := by simp [cartanMatrix_apply_int]
  lie_e_f_ne i j hij := by
    refine c.lie_derivedRoot_of_notMem_of_add_ne_zero A ?_ ?_ <;>
      rw [P.root_reflectionPerm_self, ← sub_eq_add_neg]
    · exact b.sub_notMem_range_root i.property j.property
    · exact fun h ↦ hij (Subtype.ext (P.root.injective (sub_eq_zero.mp h)))

section Fields

variable (i : b.support)

@[simp]
theorem chevalleyLieBasis_A : (b.chevalleyLieBasis c A).A = b.cartanMatrix := (rfl)

@[simp]
theorem chevalleyLieBasis_h : (b.chevalleyLieBasis c A).h i = c.derivedCoroot A i := (rfl)

@[simp]
theorem chevalleyLieBasis_e : (b.chevalleyLieBasis c A).e i = c.derivedRoot A i := (rfl)

@[simp]
theorem chevalleyLieBasis_f :
    (b.chevalleyLieBasis c A).f i = c.derivedRoot A (P.reflectionPerm i i) := (rfl)

end Fields

end RootPairing.Base
