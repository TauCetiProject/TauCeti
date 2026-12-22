/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Frame.Components
public import TauCeti.Algebra.Lie.Presentation.Serre.BaseChange
public import TauCeti.Algebra.Lie.Presentation.Serre.Injective
public import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Basis.Reindex
import TauCeti.Algebra.Lie.Chevalley.BaseChange
import TauCeti.Algebra.Lie.Chevalley.SignComparison
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Pi.Radical
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.CartanMatrixInt
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.TensorProduct.ZSMul
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Killing

/-!
# Serre's presentation for an arbitrary Cartan matrix of finite type

Let `CM` be a Cartan matrix of finite type, possibly decomposable, and `K` a field of
characteristic zero. This file proves that the Lie algebra `Matrix.ToLieAlgebra K CM` presented by
Serre's relations is finite-dimensional with nondegenerate Killing form.

The proof goes through the Chevalley Lie algebra of a finite reduced root datum `P` with base `b`.
For the Chevalley constants attached to `b`, its derived ideal over `ℚ` is the product of the pinned
Lie algebras of the components of `P` (`RootPairing.Base.geckDerivedEquiv`), so it is Killing. The
same holds for every table of constants, since the Lie algebras of two tables are isomorphic
(`RootPairing.ChevalleyLieAlgebra.exists_lieEquiv`). The root vectors of the simple roots and
of their negatives form a `LieAlgebra.Basis` of it with matrix `b.cartanMatrix`, and Serre's
theorem identifies it with the presentation. Every Cartan matrix of finite type is the matrix of
such a base, and extension of scalars passes from `ℚ` to `K`.

## Main definitions

* `RootPairing.ChevalleyLieAlgebra.derivedRoot`, `RootPairing.ChevalleyLieAlgebra.derivedCoroot`:
  the root vectors and the coroots as elements of the derived ideal.
* `RootPairing.Base.chevalleyLieBasis`: the simple root vectors as a `LieAlgebra.Basis` of the
  derived ideal of the rational Chevalley Lie algebra.
* `RootPairing.Base.serreDerivedEquiv`: the presentation of that ideal by Serre's relations.

## Main results

* `RootPairing.ChevalleyLieAlgebra.isKilling_derivedSeries`: the derived ideal is Killing, for every
  table of Chevalley constants.
* `Matrix.IsFiniteCartan.finite_toLieAlgebra` and `Matrix.IsFiniteCartan.isKilling_toLieAlgebra`:
  for a Cartan matrix of finite type, the Lie algebra presented by Serre's relations over a field
  of characteristic zero is finite-dimensional, and its Killing form is nondegenerate.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI, §4 and appendix
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  §§18, 25
-/

public section

open LieAlgebra Module Set TauCeti TensorProduct
open RootPairing.ChevalleyLieAlgebra
open scoped Matrix

/-! ### Root vectors and coroots in the derived ideal -/

namespace RootPairing.ChevalleyLieAlgebra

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
theorem coe_derivedRoot (i : ι) : (derivedRoot c i : A₀) = 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i :=
  (rfl)

@[simp]
theorem coe_derivedCoroot (i : ι) :
    (derivedCoroot c i : A₀) = 1 ⊗ₜ[ℤ] cartan c (P.coroot i) := (rfl)

/-- The bracket of the root vectors of a root and of its negative is the coroot. -/
theorem lie_derivedRoot_reflectionPerm (i : ι) :
    ⁅derivedRoot c i, derivedRoot c (P.reflectionPerm i i)⁆ = derivedCoroot c i :=
  Subtype.ext (tmul_root_lie_tmul_root_reflectionPerm c i)

/-- A coroot acts on a root vector by the pairing of the root and the coroot. -/
theorem lie_derivedCoroot_derivedRoot (i j : ι) :
    ⁅derivedCoroot c i, derivedRoot c j⁆ = P.pairing j i • derivedRoot c j :=
  Subtype.ext <| by
    refine (LieSubalgebra.coe_bracket (derivedSeries ℚ A₀ 1 : LieSubalgebra ℚ A₀) _ _).trans ?_
    rw [coe_derivedCoroot, coe_derivedRoot, ExtendScalars.bracket_tmul, mul_one,
      cartan_lie_root, root_coroot_eq_pairing, tmul_zsmul]
    rfl

/-- If the sum of two roots is a root, the bracket of their root vectors is the structure constant
times the root vector of the sum. -/
theorem lie_derivedRoot_of_root_eq_add {i j k : ι} (h : P.root k = P.root i + P.root j) :
    ⁅derivedRoot c i, derivedRoot c j⁆ = c.structConst i j • derivedRoot c k :=
  Subtype.ext <| by
    refine (LieSubalgebra.coe_bracket (derivedSeries ℚ A₀ 1 : LieSubalgebra ℚ A₀) _ _).trans ?_
    rw [coe_derivedRoot, coe_derivedRoot, ExtendScalars.bracket_tmul, mul_one,
      root_lie_root_of_root_eq_add c h, tmul_zsmul]
    rfl

end RootPairing.ChevalleyLieAlgebra

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (b : P.Base) (c : P.ChevalleyConstants)

local notation "A₀" => ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c

/-! ### The simple root vectors generate the derived ideal -/

private theorem derivedRoot_mem_lieSpan (i : ι) :
    derivedRoot c i ∈ LieSubalgebra.lieSpan ℚ _
      (range (fun i : b.support ↦ derivedRoot c i) ∪
        range fun i : b.support ↦ derivedRoot c (P.reflectionPerm i i)) := by
  have : P.IsReduced := c.isReduced
  set S := LieSubalgebra.lieSpan ℚ (derivedSeries ℚ A₀ 1)
      (range (fun i : b.support ↦ derivedRoot c i) ∪
        range fun i : b.support ↦ derivedRoot c (P.reflectionPerm i i))
  -- A bracket of root vectors with sum a root is a nonzero multiple of the root vector.
  have hadd {i j k : ι} (h : P.root k = P.root i + P.root j) (hi : derivedRoot c i ∈ S)
      (hj : derivedRoot c j ∈ S) : derivedRoot c k ∈ S := by
    have hl := S.lie_mem hi hj
    rw [lie_derivedRoot_of_root_eq_add c h, ← Int.cast_smul_eq_zsmul ℚ] at hl
    exact (S.toSubmodule.smul_mem_iff (Int.cast_ne_zero.mpr (c.structConst_ne_zero h))).mp hl
  suffices h : derivedRoot c i ∈ S ∧ derivedRoot c (P.reflectionPerm i i) ∈ S from h.1
  refine b.induction_add i (p := fun i ↦ derivedRoot c i ∈ S ∧
    derivedRoot c (P.reflectionPerm i i) ∈ S) (fun i hi ↦ ⟨hi.2, ?_⟩) (fun i hi ↦ ⟨?_, ?_⟩) ?_
  · convert hi.1
    exact P.root.injective (by simp)
  · exact LieSubalgebra.subset_lieSpan (Or.inl ⟨⟨i, hi⟩, rfl⟩)
  · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨⟨i, hi⟩, rfl⟩)
  · intro i j k h hi hj
    have hj' : derivedRoot c j ∈ S ∧ derivedRoot c (P.reflectionPerm j j) ∈ S :=
      ⟨LieSubalgebra.subset_lieSpan (Or.inl ⟨⟨j, hj⟩, rfl⟩),
        LieSubalgebra.subset_lieSpan (Or.inr ⟨⟨j, hj⟩, rfl⟩)⟩
    exact ⟨hadd h hi.1 hj'.1,
      hadd (by simp only [P.root_reflectionPerm_self, h, neg_add]) hi.2 hj'.2⟩

private theorem lieSpan_derivedRoot_eq_top :
    LieSubalgebra.lieSpan ℚ (derivedSeries ℚ A₀ 1)
      (range (fun i : b.support ↦ derivedRoot c i) ∪
        range fun i : b.support ↦ derivedRoot c (P.reflectionPerm i i)) = ⊤ := by
  set S := LieSubalgebra.lieSpan ℚ (derivedSeries ℚ A₀ 1)
      (range (fun i : b.support ↦ derivedRoot c i) ∪
        range fun i : b.support ↦ derivedRoot c (P.reflectionPerm i i))
  have hS (i : ι) : derivedRoot c i ∈ S := b.derivedRoot_mem_lieSpan c i
  refine eq_top_iff.mpr fun x _ ↦ ?_
  suffices h : (derivedSeries ℚ A₀ 1).toSubmodule ≤
      S.toSubmodule.map (derivedSeries ℚ A₀ 1).toSubmodule.subtype by
    obtain ⟨y, hy, hyx⟩ := h x.property
    exact Subtype.ext hyx ▸ hy
  refine (derivedSeries_one_eq_span c ℚ).le.trans (Submodule.span_le.mpr ?_)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨derivedCoroot c i, lie_derivedRoot_reflectionPerm c i ▸ S.lie_mem (hS _) (hS _), rfl⟩
  · exact ⟨derivedRoot c i, hS i, rfl⟩

private theorem linearIndependent_derivedCoroot :
    LinearIndependent ℚ fun i : b.support ↦ derivedCoroot c i := by
  refine .of_comp (derivedSeries ℚ A₀ 1).toSubmodule.subtype ?_
  exact Module.Flat.linearIndependent_one_tmul <| b.linearIndepOn_coroot.linearIndependent.map'
    (cartan c) (LinearMap.ker_eq_bot.mpr (cartan_injective c))

/-- **The simple root vectors of the rational Chevalley Lie algebra**, as a Lie algebra basis of
its derived ideal: `h i` is the coroot, `e i` the root vector of the simple root `i`, and `f i` the
root vector of its negative. -/
noncomputable def chevalleyLieBasis :
    LieAlgebra.Basis b.support
      (LieSubalgebra.lieSpan ℚ (derivedSeries ℚ A₀ 1)
        (range fun i : b.support ↦ derivedCoroot c i)) where
  A := b.cartanMatrix
  h i := derivedCoroot c i
  e i := derivedRoot c i
  f i := derivedRoot c (P.reflectionPerm i i)
  cartan_eq_lieSpan := rfl
  span_ef := b.lieSpan_derivedRoot_eq_top c
  linInd := b.linearIndependent_derivedCoroot c
  nondegen := b.cartanMatrix_nondegenerate_int
  sl2 i :=
    { h_ne_zero := (b.linearIndependent_derivedCoroot c).ne_zero i
      lie_e_f := lie_derivedRoot_reflectionPerm c i
      lie_h_e_nsmul := by
        rw [lie_derivedCoroot_derivedRoot, P.pairing_same, ofNat_smul_eq_nsmul]
      lie_h_f_nsmul := by
        rw [lie_derivedCoroot_derivedRoot, P.pairing_reflectionPerm_self_left, P.pairing_same,
          neg_smul, ofNat_smul_eq_nsmul] }
  lie_h_h _ _ := Subtype.ext (tmul_cartan_lie_tmul_cartan c _ _)
  lie_h_e i j := by rw [lie_derivedCoroot_derivedRoot, cartanMatrix_apply_int]
  lie_h_f i j := by
    rw [lie_derivedCoroot_derivedRoot, cartanMatrix_apply_int, P.pairing_reflectionPerm_self_left]
  lie_e_f_ne i j hij := Subtype.ext <| by
    have hsub : P.root i - P.root j ∉ range P.root := b.sub_notMem_range_root i.property j.property
    have hne : P.root i - P.root j ≠ 0 := fun h ↦
      hij (Subtype.ext (P.root.injective (sub_eq_zero.mp h)))
    refine (LieSubalgebra.coe_bracket (derivedSeries ℚ A₀ 1 : LieSubalgebra ℚ A₀) _ _).trans ?_
    rw [coe_derivedRoot, coe_derivedRoot, ExtendScalars.bracket_tmul,
      root_lie_root_of_notMem_of_add_ne_zero c
        (by rwa [P.root_reflectionPerm_self, ← sub_eq_add_neg])
        (by rwa [P.root_reflectionPerm_self, ← sub_eq_add_neg]), tmul_zero, LieSubmodule.coe_zero]

section Fields

variable (i : b.support)

@[simp]
theorem chevalleyLieBasis_A : (b.chevalleyLieBasis c).A = b.cartanMatrix := (rfl)

@[simp]
theorem chevalleyLieBasis_h : (b.chevalleyLieBasis c).h i = derivedCoroot c i := (rfl)

@[simp]
theorem chevalleyLieBasis_e : (b.chevalleyLieBasis c).e i = derivedRoot c i := (rfl)

@[simp]
theorem chevalleyLieBasis_f :
    (b.chevalleyLieBasis c).f i = derivedRoot c (P.reflectionPerm i i) := (rfl)

end Fields

end RootPairing.Base

/-! ### The derived ideal is Killing -/

namespace RootPairing.ChevalleyLieAlgebra

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (c : P.ChevalleyConstants)

/-- The derived ideal of the rational Chevalley Lie algebra is finite-dimensional: it is spanned by
the coroots and the root vectors. -/
theorem finite_derivedSeries :
    Module.Finite ℚ (derivedSeries ℚ (ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) :=
  .of_fg <| derivedSeries_one_eq_span c ℚ ▸
    Submodule.fg_span ((finite_range _).union (finite_range _))

/-- **The derived ideal of the rational Chevalley Lie algebra has nondegenerate Killing form**, for
every table of Chevalley constants of a finite root datum with finitely generated cocharacter
lattice `Y`. -/
theorem isKilling_derivedSeries [Module.Finite ℤ Y] :
    IsKilling ℚ (derivedSeries ℚ (ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) := by
  have := c.isReduced
  obtain ⟨b⟩ := P.nonempty_base_int
  -- Instance search finds each hypothesis of this instance, but not the instance itself.
  have : IsKilling ℚ (∀ C : P.Component,
      (b.componentDynkinType C).lieAlgebra (b.valid_componentDynkinType C)) :=
    HasTrivialRadical.instIsKilling ℚ _
  have := b.geckDerivedEquiv.isKilling
  -- The Lie algebras of two tables of constants are isomorphic.
  obtain ⟨-, e, -⟩ := exists_lieEquiv b.chevalleyConstants c
  exact ((e.baseChange ℚ).derivedSeriesCongr 1).isKilling

end RootPairing.ChevalleyLieAlgebra

/-! ### Serre's presentation of the derived ideal -/

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (b : P.Base) (c : P.ChevalleyConstants) [Module.Finite ℤ Y]

/-- **The derived ideal of the rational Chevalley Lie algebra is presented by Serre's relations**
for the transposed Cartan matrix of a base, for every table `c` of Chevalley constants of a finite
root datum with finitely generated cocharacter lattice `Y`. The generators go to the coroots and the
root vectors of the simple roots and their negatives. -/
noncomputable def serreDerivedEquiv [DecidableEq b.support] :
    Matrix.ToLieAlgebra ℚ b.cartanMatrixᵀ ≃ₗ⁅ℚ⁆
      derivedSeries ℚ (ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1 :=
  have := finite_derivedSeries c
  have := isKilling_derivedSeries c
  (b.chevalleyLieBasis c).serreLiftEquiv (by simp)

section SerreDerivedEquiv

variable [DecidableEq b.support] (i : b.support)

@[simp]
theorem serreDerivedEquiv_serreH :
    b.serreDerivedEquiv c (serreH ℚ b.cartanMatrixᵀ i) = derivedCoroot c i := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_serreE :
    b.serreDerivedEquiv c (serreE ℚ b.cartanMatrixᵀ i) = derivedRoot c i := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_serreF :
    b.serreDerivedEquiv c (serreF ℚ b.cartanMatrixᵀ i) =
      derivedRoot c (P.reflectionPerm i i) := by
  simp [serreDerivedEquiv]

end SerreDerivedEquiv

end RootPairing.Base

/-! ### Cartan matrices of finite type -/

namespace Matrix.IsFiniteCartan

variable {n : Type*} [Fintype n] [DecidableEq n] {CM : Matrix n n ℤ}

/-- The realisation over `ℤ` of a Cartan matrix of finite type with coroots the standard basis. -/
private noncomputable def intRealisation (hCM : CM.IsFiniteCartan) :
    CartanMatrix.Realisation n ℤ (n → ℤ) (n → ℤ) where
  matrix := CM
  isCartan := hCM
  pairing := dotProductEquiv ℤ n
  isPerfPair := LinearEquiv.instIsPerfPair _
  sRoot i := CM i
  sCoroot i := Pi.single i 1
  pairingMatrix i j := by simp

private theorem finite_and_isKilling_rat (hCM : CM.IsFiniteCartan) :
    Module.Finite ℚ (Matrix.ToLieAlgebra ℚ CM) ∧ IsKilling ℚ (Matrix.ToLieAlgebra ℚ CM) := by
  let rl := hCM.transpose.intRealisation
  let b := rl.rootPairingBase
  let c := b.chevalleyConstants
  have := finite_derivedSeries c
  have := isKilling_derivedSeries c
  let B := (b.chevalleyLieBasis c).reindex rl.rootPairingBaseEquiv.symm
  have hA : B.Aᵀ = CM := by
    have h : B.A = rl.matrix := by
      rw [LieAlgebra.Basis.reindex_A, RootPairing.Base.chevalleyLieBasis_A]
      exact rl.rootPairingBase_cartanMatrix_eq
    rw [h]
    exact CM.transpose_transpose
  let φ := B.serreLiftEquiv hA
  exact ⟨.equiv φ.symm.toLinearEquiv, φ.symm.isKilling⟩

variable (K : Type*) [Field K] [CharZero K]

/-- **The Lie algebra presented by Serre's relations for a Cartan matrix of finite type is
finite-dimensional.** -/
theorem finite_toLieAlgebra (hCM : CM.IsFiniteCartan) :
    Module.Finite K (Matrix.ToLieAlgebra K CM) :=
  have := hCM.finite_and_isKilling_rat.1
  .equiv (serreBaseChangeEquiv ℚ K CM).symm.toLinearEquiv

/-- **The Lie algebra presented by Serre's relations for a Cartan matrix of finite type has
nondegenerate Killing form**, over any field of characteristic zero. The matrix may be
decomposable. -/
theorem isKilling_toLieAlgebra (hCM : CM.IsFiniteCartan) :
    IsKilling K (Matrix.ToLieAlgebra K CM) :=
  have := hCM.finite_and_isKilling_rat.1
  have := (isKilling_baseChange_iff ℚ K _).mpr hCM.finite_and_isKilling_rat.2
  (serreBaseChangeEquiv ℚ K CM).symm.isKilling

end Matrix.IsFiniteCartan
