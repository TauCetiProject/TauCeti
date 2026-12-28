/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.RingTheory.Valuation.Discrete.Order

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

namespace TauCeti

/-- A diagonal times permutation matrix lies in the Iwahori subgroup over a valuation ring
exactly when its permutation is trivial and its diagonal entries are valuation-ring units. -/
theorem diagGL_mul_permutationGL_mem_map_iwahori_iff
    {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι] {A : ValuationSubring K}
    {d : ι → Kˣ} {σ : Perm ι} :
    GeneralLinearGroup.diagonal d * permutationGL σ ∈
        (iwahori ι A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      σ = 1 ∧ ∀ i, d i ∈ A.unitGroup := by
  constructor
  · rintro ⟨g, hg, heq⟩
    have hunit (i : ι) := isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge hg i
    have hentry (i : ι) :
        ((g : Matrix ι ι A) i i : K) = if i = σ i then (d i : K) else 0 := by
      simpa [GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_diagonal_apply,
        Matrix.diagonal_apply] using congrArg (fun M : GL ι K ↦ (M : Matrix ι ι K) i i) heq
    have hσ (i : ι) : i = σ i := by
      by_contra hi
      exact (hunit i).ne_zero (Subtype.ext (by simpa [hi] using hentry i))
    refine ⟨Equiv.ext fun i ↦ (hσ i).symm, fun i ↦ ?_⟩
    have hd : (d i : K) = ((g : Matrix ι ι A) i i : K) := by
      have hi := hentry i
      rw [ite_eq_left (hσ i)] at hi
      exact hi.symm
    rw [A.mem_unitGroup_iff, hd, ← (hunit i).unit_spec]
    exact A.valuation_unit (hunit i).unit
  · rintro ⟨rfl, hd⟩
    let e (i : ι) : Aˣ := A.unitGroupMulEquiv ⟨d i, hd i⟩
    refine ⟨GeneralLinearGroup.diagonal e, diagGL_mem_upperTriangularCongruenceSubgroup e, ?_⟩
    ext i j
    by_cases hij : i = j <;> simp [hij, e]

end TauCeti

namespace TauCeti.GeneralLinear

variable {K : Type*} [Field K] {n : ℕ}

private def monomialFactorsToGL :
    PermutationWreathProduct Kˣ (Perm (Fin n)) (Fin n) →* GL (Fin n) K :=
  SemidirectProduct.lift GeneralLinearGroup.diagonal permutationGL fun σ ↦ MonoidHom.ext fun d ↦ by
    simp [permutationGL_mul_diagGL, funext_iff, Equiv.Perm.smul_def]

private theorem monomialFactorsToGL_apply
    (g : PermutationWreathProduct Kˣ (Perm (Fin n)) (Fin n)) :
    monomialFactorsToGL g = GeneralLinearGroup.diagonal g.left * permutationGL g.right := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
  rw [map_mul, monomialFactorsToGL, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]

private def monomialFactorsToMonomial :
    PermutationWreathProduct Kˣ (Perm (Fin n)) (Fin n) →* monomialGL K n :=
  monomialFactorsToGL.codRestrict (monomialGL K n) fun g ↦ by
    rw [monomialFactorsToGL_apply]
    exact diagGL_mul_permutationGL_mem_monomialGL g.left g.right

private theorem monomialFactorsToMonomial_apply
    (g : PermutationWreathProduct Kˣ (Perm (Fin n)) (Fin n)) :
    monomialFactorsToMonomial g =
      ⟨GeneralLinearGroup.diagonal g.left * permutationGL g.right,
        diagGL_mul_permutationGL_mem_monomialGL g.left g.right⟩ :=
  Subtype.ext (monomialFactorsToGL_apply g)

private noncomputable def monomialFactors :
    PermutationWreathProduct Kˣ (Perm (Fin n)) (Fin n) ≃* monomialGL K n :=
  MulEquiv.ofBijective monomialFactorsToMonomial
    ⟨fun g h heq ↦ by
      rw [monomialFactorsToMonomial_apply, monomialFactorsToMonomial_apply] at heq
      obtain ⟨hl, hr⟩ := diagGL_mul_permutationGL_inj.mp (congrArg Subtype.val heq)
      exact SemidirectProduct.ext hl hr,
    fun ⟨g, hg⟩ ↦ by
      obtain ⟨d, σ, rfl⟩ := mem_monomialGL_iff.mp hg
      exact ⟨⟨d, σ⟩, monomialFactorsToMonomial_apply _⟩⟩

private theorem monomialFactors_apply (d : Fin n → Kˣ) (σ : Perm (Fin n)) :
    monomialFactors (⟨d, σ⟩ : PermutationWreathProduct Kˣ (Perm (Fin n)) (Fin n)) =
      ⟨GeneralLinearGroup.diagonal d * permutationGL σ,
        diagGL_mul_permutationGL_mem_monomialGL d σ⟩ :=
  monomialFactorsToMonomial_apply _

variable (v : Valuation K ℤᵐ⁰)

/-- The Iwahori–Weyl coordinates of a monomial matrix. The diagonal factor contributes its
coordinatewise negative orders and the permutation factor contributes its permutation. -/
noncomputable def monomialToIwahoriWeyl :
    monomialGL K n →* PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) :=
  (SemidirectProduct.map ((v.powChar (Multiplicative.ofAdd 1)).compLeft (Fin n))
    (MonoidHom.id _) fun _ ↦ rfl).comp monomialFactors.symm.toMonoidHom

/-- The Iwahori–Weyl coordinates on a diagonal times a permutation matrix. -/
@[simp]
theorem monomialToIwahoriWeyl_apply (d : Fin n → Kˣ) (σ : Perm (Fin n)) :
    monomialToIwahoriWeyl v
        ⟨GeneralLinearGroup.diagonal d * permutationGL σ,
          diagGL_mul_permutationGL_mem_monomialGL d σ⟩ =
      ⟨fun i ↦ Multiplicative.ofAdd (-v.ord (d i : K)), σ⟩ := by
  rw [← monomialFactors_apply d σ, monomialToIwahoriWeyl, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  apply SemidirectProduct.ext
  · funext i
    apply Multiplicative.toAdd.injective
    simp [MonoidHom.compLeft, Valuation.ord_def]
  · rfl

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

/-- The standard lift of an Iwahori–Weyl element is a monomial matrix. -/
theorem iwahoriWeylLift_mem_monomialGL (u : Kˣ)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    iwahoriWeylLift u w ∈ monomialGL K n := by
  rw [iwahoriWeylLift_apply]
  exact diagGL_mul_permutationGL_mem_monomialGL _ _

/-- For a uniformizer of order one, the standard monomial lift has the prescribed
Iwahori–Weyl coordinates. -/
@[simp]
theorem monomialToIwahoriWeyl_iwahoriWeylLift (u : Kˣ) (hu : v.ord (u : K) = 1)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    monomialToIwahoriWeyl v
        ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_monomialGL u w⟩ = w := by
  let d : Fin n → Kˣ := fun i ↦ u ^ (-(w.left i).toAdd)
  have h : (⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_monomialGL u w⟩ : monomialGL K n) =
      ⟨GeneralLinearGroup.diagonal d * permutationGL w.right,
        diagGL_mul_permutationGL_mem_monomialGL d w.right⟩ :=
    Subtype.ext (iwahoriWeylLift_apply u w)
  rw [h, monomialToIwahoriWeyl_apply]
  refine SemidirectProduct.ext (funext fun i ↦ ?_) rfl
  simp [d, v.ord_zpow, hu]

/-- Over a field with normalized discrete valuation the Iwahori–Weyl coordinates are
surjective. -/
theorem monomialToIwahoriWeyl_surjective (hv : Function.Surjective v) :
    Function.Surjective (monomialToIwahoriWeyl (n := n) v) := by
  obtain ⟨t, ht⟩ := (v.surjective_iff_exists_ord_eq_one).mp hv
  exact fun w ↦ ⟨_, monomialToIwahoriWeyl_iwahoriWeylLift v t ht w⟩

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

/-- The Iwahori–Weyl quotient of the split diagonal normalizer of `GL_n(K)` is the
semidirect product of the cocharacter lattice and the permutation group. Its kernel
is identified with the intersection with the Iwahori by `ker_monomialToIwahoriWeyl`. -/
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
  (rfl)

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

end TauCeti.GeneralLinear
