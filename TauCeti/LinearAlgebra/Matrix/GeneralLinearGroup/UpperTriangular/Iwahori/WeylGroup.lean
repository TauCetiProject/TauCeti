/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
public import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# The Iwahori–Weyl group of split `GL_n`

The monomial normalizer of the diagonal torus maps to the extended affine Weyl group
`ℤ^n ⋊ S_n`. The permutation is unchanged and the translation coordinates are the negatives of
the orders of the diagonal factors. The kernel consists of the diagonal matrices with entries
in the units of the valuation ring. Equivalently it is the intersection of the normalizer with
the upper triangular Iwahori subgroup.

For a normalized discrete valuation the map is surjective. This identifies the normalizer
quotient with the coordinates of `GeneralLinear.diagonalExtendedAffineWeylGroupMulEquiv` and
recovers `GeneralLinear.iwahoriWeylLift` as a section after choosing a uniformizer. The quotient
also gives a well-defined map to Iwahori double cosets.

For the normalizer quotient description, see Haines and Rapoport, *On parahoric subgroups*,
Definition 7.
-/

public section

open Equiv Matrix
open scoped WithZero

namespace Valuation

open TauCeti TauCeti.GeneralLinear

variable {K : Type*} {n : ℕ}

section Ring

variable [Ring K] [Nontrivial K]

variable (v : Valuation K ℤᵐ⁰)

/-- The Iwahori–Weyl coordinates of a monomial matrix. The diagonal factor contributes its
coordinatewise negative orders and the permutation factor contributes its permutation. -/
noncomputable def monomialToIwahoriWeyl :
    monomialGL K n →* PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) :=
  (WreathProduct.map (v.powChar (Multiplicative.ofAdd 1))).comp
    wreathProductMulEquivMonomialGL.symm.toMonoidHom

/-- The Iwahori–Weyl coordinates on a diagonal times a permutation matrix. -/
@[simp]
theorem monomialToIwahoriWeyl_apply (d : Fin n → Kˣ) (σ : Perm (Fin n)) :
    monomialToIwahoriWeyl v
        ⟨GeneralLinearGroup.diagonal d * permutationGL σ,
          diagGL_mul_permutationGL_mem_monomialGL d σ⟩ =
      ⟨fun i ↦ Multiplicative.ofAdd (-v.ord (d i : K)), σ⟩ := by
  rw [monomialToIwahoriWeyl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    wreathProductMulEquivMonomialGL_symm_apply]
  apply SemidirectProduct.ext
  · funext i
    apply Multiplicative.toAdd.injective
    simp [WreathProduct.map_left, Valuation.ord_def]
  · exact WreathProduct.map_right _ _

/-- The Iwahori–Weyl coordinates of a diagonal matrix are a pure translation. -/
@[simp]
theorem monomialToIwahoriWeyl_diagGL (d : Fin n → Kˣ) :
    monomialToIwahoriWeyl v ⟨GeneralLinearGroup.diagonal d, diagGL_mem_monomialGL d⟩ =
      SemidirectProduct.inl (fun i ↦ Multiplicative.ofAdd (-v.ord (d i : K))) := by
  rw [← wreathProductMulEquivMonomialGL_inl, monomialToIwahoriWeyl, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  simp only [SemidirectProduct.ext_iff, funext_iff, WreathProduct.map_left, WreathProduct.map_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, and_true]
  intro i
  apply Multiplicative.toAdd.injective
  simp [v.ord_def]

/-- The Iwahori–Weyl coordinates of a permutation matrix are a pure permutation. -/
@[simp]
theorem monomialToIwahoriWeyl_permutationMonomialGL (σ : Perm (Fin n)) :
    monomialToIwahoriWeyl v (permutationMonomialGL K n σ) = SemidirectProduct.inr σ := by
  rw [← wreathProductMulEquivMonomialGL_inr, monomialToIwahoriWeyl, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  simp [SemidirectProduct.ext_iff, funext_iff]

private theorem monomialToIwahoriWeyl_diag_zpow_mul_permutationGL (u : Kˣ)
    (hu : v.ord (u : K) = 1)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    monomialToIwahoriWeyl v
        ⟨GeneralLinearGroup.diagonal (fun i ↦ u ^ (-(w.left i).toAdd)) * permutationGL w.right,
          diagGL_mul_permutationGL_mem_monomialGL _ _⟩ = w := by
  have hchar : v.powChar (Multiplicative.ofAdd 1) u = Multiplicative.ofAdd (-1) := by
    have hlog : WithZero.log (v (u : K)) = -1 := by
      simpa only [Valuation.ord_def, neg_eq_iff_eq_neg] using hu
    rw [v.powChar_apply, hlog]
    rfl
  simp only [monomialToIwahoriWeyl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    wreathProductMulEquivMonomialGL_symm_apply, SemidirectProduct.ext_iff, funext_iff,
    WreathProduct.map_left, WreathProduct.map_right, map_zpow, hchar]
  simp only [and_true]
  intro i
  apply Multiplicative.toAdd.injective
  simp

end Ring

section CommRing

variable [CommRing K] [Nontrivial K] (v : Valuation K ℤᵐ⁰)

/-- For a uniformizer of order one, the standard monomial lift has the prescribed
Iwahori–Weyl coordinates. -/
@[simp]
theorem monomialToIwahoriWeyl_iwahoriWeylLift (u : Kˣ) (hu : v.ord (u : K) = 1)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    monomialToIwahoriWeyl v
        ⟨iwahoriWeylLift u w, u.iwahoriWeylLift_mem_monomialGL w⟩ = w := by
  have h : (⟨iwahoriWeylLift u w, u.iwahoriWeylLift_mem_monomialGL w⟩ : monomialGL K n) =
      ⟨GeneralLinearGroup.diagonal (fun i ↦ u ^ (-(w.left i).toAdd)) * permutationGL w.right,
        diagGL_mul_permutationGL_mem_monomialGL _ _⟩ :=
    Subtype.ext (iwahoriWeylLift_apply u w)
  rw [h]
  exact monomialToIwahoriWeyl_diag_zpow_mul_permutationGL v u hu w

end CommRing

section DivisionRing

variable [DivisionRing K] (v : Valuation K ℤᵐ⁰)

/-- Over a division ring with normalized discrete valuation the Iwahori–Weyl coordinates are
surjective. -/
theorem monomialToIwahoriWeyl_surjective (hv : Function.Surjective v) :
    Function.Surjective (monomialToIwahoriWeyl (n := n) v) := by
  obtain ⟨t, ht⟩ := (v.surjective_iff_exists_ord_eq_one).mp hv
  exact fun w ↦ ⟨_, monomialToIwahoriWeyl_diag_zpow_mul_permutationGL v t ht w⟩

/-- For a normalized discrete valuation on a division ring, the monomial subgroup modulo
the kernel of the coordinate map is the semidirect product of the translation lattice and the
permutation group. -/
noncomputable def monomialQuotientMulEquivIwahoriWeyl (n : ℕ) (hv : Function.Surjective v) :
    monomialGL K n ⧸ (monomialToIwahoriWeyl (n := n) v).ker ≃*
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (monomialToIwahoriWeyl_surjective v hv)

/-- The quotient equivalence evaluates a normalizer representative by taking its
Iwahori–Weyl coordinates. -/
@[simp]
theorem monomialQuotientMulEquivIwahoriWeyl_mk (hv : Function.Surjective v)
    (g : monomialGL K n) :
    monomialQuotientMulEquivIwahoriWeyl v n hv (QuotientGroup.mk g) =
      monomialToIwahoriWeyl v g :=
  TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ g

end DivisionRing

section Field

variable [Field K] (v : Valuation K ℤᵐ⁰)

/-- A monomial matrix lies in the kernel exactly when it is diagonal and all its diagonal
entries lie in the units of the valuation ring. -/
theorem mem_ker_monomialToIwahoriWeyl_iff (g : monomialGL K n) :
    g ∈ (monomialToIwahoriWeyl v).ker ↔
      ∃ d : Fin n → Kˣ, (∀ i, d i ∈ v.valuationSubring.unitGroup) ∧
        (g : GL (Fin n) K) = GeneralLinearGroup.diagonal d := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨d, σ, rfl⟩ := mem_monomialGL_iff.mp hg
  simp only [MonoidHom.mem_ker, monomialToIwahoriWeyl_apply,
    SemidirectProduct.ext_iff, SemidirectProduct.one_left, SemidirectProduct.one_right]
  constructor
  · rintro ⟨hd, rfl⟩
    refine ⟨d, fun i ↦ (v.mem_unitGroup_iff_ord_eq_zero (d i)).mpr ?_, by simp⟩
    simpa using congrArg (fun a : Fin n → Multiplicative ℤ ↦ (a i).toAdd) hd
  · rintro ⟨e, he, h⟩
    have h' : GeneralLinearGroup.diagonal d * permutationGL σ =
        GeneralLinearGroup.diagonal e * permutationGL 1 := by simpa using h
    obtain ⟨rfl, rfl⟩ := diagGL_mul_permutationGL_inj.mp h'
    exact ⟨funext fun i ↦ by simp [(v.mem_unitGroup_iff_ord_eq_zero (d i)).mp (he i)], rfl⟩

/-- The kernel of the coordinate map is the intersection of the monomial normalizer with
the Iwahori subgroup. -/
theorem ker_monomialToIwahoriWeyl (n : ℕ) :
    (monomialToIwahoriWeyl (n := n) v).ker =
      ((iwahori (Fin n) v.valuationSubring).map
        (GeneralLinearGroup.map (algebraMap v.valuationSubring K))).subgroupOf
        (monomialGL K n) := by
  ext g
  obtain ⟨g, hg⟩ := g
  obtain ⟨d, σ, rfl⟩ := mem_monomialGL_iff.mp hg
  rw [Subgroup.mem_subgroupOf, diagGL_mul_permutationGL_mem_map_iwahori_iff,
    MonoidHom.mem_ker, monomialToIwahoriWeyl_apply, SemidirectProduct.ext_iff]
  simp [funext_iff, v.mem_unitGroup_iff_ord_eq_zero, and_comm]

/-- Monomial representatives of the same Iwahori–Weyl element define the same Iwahori
double coset. -/
theorem doubleCoset_eq_of_monomialToIwahoriWeyl_eq {g g' : monomialGL K n}
    (h : monomialToIwahoriWeyl v g = monomialToIwahoriWeyl v g') :
    let I := (iwahori (Fin n) v.valuationSubring).map
      (GeneralLinearGroup.map (algebraMap v.valuationSubring K))
    DoubleCoset.doubleCoset (g : GL (Fin n) K) I I =
      DoubleCoset.doubleCoset (g' : GL (Fin n) K) I I := by
  dsimp only
  have hker : g'⁻¹ * g ∈ (monomialToIwahoriWeyl v).ker := by
    simp [h]
  rw [ker_monomialToIwahoriWeyl, Subgroup.mem_subgroupOf] at hker
  apply DoubleCoset.doubleCoset_eq_of_mem
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨1, one_mem _, ((g' : GL (Fin n) K)⁻¹ * g), hker, by simp⟩

/-- The double coset attached to an Iwahori–Weyl element of split `GL_n`, formed by taking
the double coset of a monomial representative. -/
noncomputable def iwahoriWeylToDoubleCoset (n : ℕ) (hv : Function.Surjective v) :
    let I := (iwahori (Fin n) v.valuationSubring).map
      (GeneralLinearGroup.map (algebraMap v.valuationSubring K))
    PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) →
      DoubleCoset.Quotient (I : Set (GL (Fin n) K)) (I : Set (GL (Fin n) K)) :=
  fun w ↦ DoubleCoset.mk _ _ ((monomialToIwahoriWeyl_surjective v hv w).choose : monomialGL K n)

/-- The double-coset map takes the coordinates of any monomial matrix to the double coset of
that matrix. -/
@[simp]
theorem iwahoriWeylToDoubleCoset_monomialToIwahoriWeyl (hv : Function.Surjective v)
    (g : monomialGL K n) :
    iwahoriWeylToDoubleCoset v n hv (monomialToIwahoriWeyl v g) =
      DoubleCoset.mk
        ((iwahori (Fin n) v.valuationSubring).map
          (GeneralLinearGroup.map (algebraMap v.valuationSubring K))) _
        (g : GL (Fin n) K) := by
  rw [iwahoriWeylToDoubleCoset]
  exact DoubleCoset.mk_eq_of_doubleCoset_eq <|
    doubleCoset_eq_of_monomialToIwahoriWeyl_eq v
      (monomialToIwahoriWeyl_surjective v hv (monomialToIwahoriWeyl v g)).choose_spec

end Field

end Valuation
