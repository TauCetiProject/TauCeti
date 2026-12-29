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
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# The Iwahori–Weyl group of split `GL_n`

The monomial normalizer of the diagonal torus maps to the extended affine Weyl group
`ℤ^n ⋊ S_n`. The permutation is unchanged and the translation coordinates are the negatives of
the orders of the diagonal factors. The kernel consists of the diagonal matrices with entries
in the units of the valuation ring. Equivalently it is the intersection of the normalizer with
the upper triangular Iwahori subgroup.

For a normalized discrete valuation the map is surjective. This identifies the normalizer
quotient with the coordinates of `GeneralLinear.diagonalExtendedAffineWeylGroupMulEquiv` and
recovers `GeneralLinear.iwahoriWeylLift` as a section after choosing a uniformizer.
The Iwahori–Bruhat bijection `Valuation.iwahoriBruhat` follows from monomial elimination and
uniqueness of the valuation and column of each monomial pivot.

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
  have h : (⟨GeneralLinearGroup.diagonal d, diagGL_mem_monomialGL d⟩ : monomialGL K n) =
      ⟨GeneralLinearGroup.diagonal d * permutationGL 1,
        diagGL_mul_permutationGL_mem_monomialGL d 1⟩ :=
    Subtype.ext (by simp)
  rw [h, monomialToIwahoriWeyl_apply]
  exact SemidirectProduct.ext (SemidirectProduct.left_inl _).symm
    (SemidirectProduct.right_inl _).symm

/-- The Iwahori–Weyl coordinates of a permutation matrix are a pure permutation. -/
@[simp]
theorem monomialToIwahoriWeyl_permutationMonomialGL (σ : Perm (Fin n)) :
    monomialToIwahoriWeyl v (permutationMonomialGL K n σ) = SemidirectProduct.inr σ := by
  have h : permutationMonomialGL K n σ =
      ⟨GeneralLinearGroup.diagonal 1 * permutationGL σ,
        diagGL_mul_permutationGL_mem_monomialGL 1 σ⟩ :=
    Subtype.ext (by simp)
  rw [h, monomialToIwahoriWeyl_apply]
  simp [SemidirectProduct.ext_iff, funext_iff]

private theorem monomialToIwahoriWeyl_diag_zpow_mul_permutationGL (u : Kˣ)
    (hu : v.ord (u : K) = 1)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    monomialToIwahoriWeyl v
        ⟨GeneralLinearGroup.diagonal (fun i ↦ u ^ (-(w.left i).toAdd)) * permutationGL w.right,
          diagGL_mul_permutationGL_mem_monomialGL _ _⟩ = w := by
  have hlog : WithZero.log (v (u : K)) = -1 := by
    simpa only [Valuation.ord_def, neg_eq_iff_eq_neg] using hu
  rw [monomialToIwahoriWeyl_apply]
  apply SemidirectProduct.ext
  · funext i
    apply Multiplicative.toAdd.injective
    simp [Valuation.ord_def, map_units_zpow, WithZero.log_zpow, hlog]
  · rfl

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

local notation "I[" v ", " n "]" => Subgroup.map
  (GeneralLinearGroup.map (algebraMap (Valuation.valuationSubring v) K))
  (iwahori (Fin n) (Valuation.valuationSubring v))

local notation "Iₛ[" v ", " n "]" => Set.image
  (GeneralLinearGroup.map (algebraMap (Valuation.valuationSubring v) K))
  (iwahori (Fin n) (Valuation.valuationSubring v) : Set (GL (Fin n) (Valuation.valuationSubring v)))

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

/-- A monomial matrix lies in the kernel exactly when it is diagonal and all its diagonal
entries lie in the units of the valuation ring. -/
theorem mem_ker_monomialToIwahoriWeyl_iff (g : monomialGL K n) :
    g ∈ (monomialToIwahoriWeyl v).ker ↔
      ∃ d : Fin n → Kˣ, (∀ i, d i ∈ v.valuationSubring.unitGroup) ∧
        (g : GL (Fin n) K) = GeneralLinearGroup.diagonal d := by
  rw [ker_monomialToIwahoriWeyl, Subgroup.mem_subgroupOf]
  constructor
  · intro hg
    obtain ⟨d, σ, h⟩ := mem_monomialGL_iff.mp g.property
    rw [h, diagGL_mul_permutationGL_mem_map_iwahori_iff] at hg
    obtain ⟨rfl, hd⟩ := hg
    exact ⟨d, hd, by simpa using h⟩
  · rintro ⟨d, hd, h⟩
    rw [h]
    simpa using
      (diagGL_mul_permutationGL_mem_map_iwahori_iff (σ := 1)).mpr ⟨rfl, hd⟩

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

-- At the first monomial's pivot column, the left Iwahori factor contributes a diagonal unit.
-- The right Iwahori factor contributes an integral entry, in the maximal ideal below the diagonal.
private theorem monomial_pivot_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) {ι : Type*} [Fintype ι] [LinearOrder ι]
    {d e : ι → Kˣ} {σ τ : Perm ι} {a b : GL ι w.valuationSubring}
    (ha : a ∈ iwahori ι w.valuationSubring) (hb : b ∈ iwahori ι w.valuationSubring)
    (h : GeneralLinearGroup.map (algebraMap w.valuationSubring K) a *
        (GeneralLinearGroup.diagonal d * permutationGL σ) =
      (GeneralLinearGroup.diagonal e * permutationGL τ) *
        GeneralLinearGroup.map (algebraMap w.valuationSubring K) b) (i : ι) :
    w (d i : K) ≤ w (e i : K) ∧
      (σ.symm i < τ.symm i → w (d i : K) < w (e i : K)) := by
  have hentry := congrArg (fun g : GL ι K ↦ g i (σ.symm i)) h
  rw [← mul_assoc, coe_mul_permutationGL_apply, Equiv.apply_symm_apply, mul_assoc] at hentry
  simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, mul_diagonal, diagonal_mul,
    permutationGL_coe, ← permMatrixHom_apply, permMatrixHom_mul_apply,
    GeneralLinearGroup.map_apply] at hentry
  have hdiag : w ((a i i : w.valuationSubring) : K) = 1 :=
    (Valuation.valuationSubring.integers w).one_of_isUnit
      (isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
        (IsLocalRing.ringJacobson_eq_maximalIdeal w.valuationSubring).ge ha i)
  have hval : w (d i : K) = w (e i : K) *
      w ((b (τ.symm i) (σ.symm i) : w.valuationSubring) : K) := by
    simpa [map_mul, hdiag, ValuationSubring.algebraMap_apply] using congrArg w hentry
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rw [hval]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      ((w.mem_valuationSubring_iff _).mp (b (τ.symm i) (σ.symm i)).property)
      (a := w (e i : K)) zero_le
  · rw [hval]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (w.mem_maximalIdeal_iff.mp
      (mem_upperTriangularCongruenceSubgroup_iff.mp hb hlt))
      (pos_iff_ne_zero.mpr (w.ne_zero_iff.mpr (e i).ne_zero))

/-- Two monomial matrices belong to the same Iwahori double coset precisely when their
Iwahori–Weyl coordinates agree. -/
theorem doubleCoset_mk_eq_iff_monomialToIwahoriWeyl_eq {g g' : monomialGL K n} :
    DoubleCoset.mk I[v, n] I[v, n] (g : GL (Fin n) K) =
        DoubleCoset.mk I[v, n] I[v, n] (g' : GL (Fin n) K) ↔
      monomialToIwahoriWeyl v g = monomialToIwahoriWeyl v g' := by
  refine ⟨fun h ↦ ?_, fun h ↦ DoubleCoset.mk_eq_of_doubleCoset_eq
    (doubleCoset_eq_of_monomialToIwahoriWeyl_eq v h)⟩
  obtain ⟨a, ⟨a₀, ha₀, rfl⟩, b, ⟨b₀, hb₀, rfl⟩, hab⟩ := DoubleCoset.eq.mp h
  obtain ⟨d, σ, hd⟩ := mem_monomialGL_iff.mp g.property
  obtain ⟨e, τ, he⟩ := mem_monomialGL_iff.mp g'.property
  rw [hd, he] at hab
  have forward := monomial_pivot_le v (d := d) (e := e) (σ := σ) (τ := τ)
    (a := a₀) (b := b₀⁻¹) ha₀ (inv_mem hb₀)
    (by
      rw [_root_.map_inv, eq_mul_inv_iff_mul_eq]
      exact hab.symm)
  have reverse := monomial_pivot_le v (d := e) (e := d) (σ := τ) (τ := σ)
    (a := a₀⁻¹) (b := b₀) (inv_mem ha₀) hb₀
    (by
      rw [_root_.map_inv, inv_mul_eq_iff_eq_mul]
      simpa only [mul_assoc] using hab)
  -- Comparing in both directions forces equality of valuations and rules out either strict
  -- ordering of the pivot columns.
  have hval (i) := le_antisymm (forward i).1 (reverse i).1
  have hperm : σ = τ := congrArg Equiv.symm <| Equiv.ext fun i ↦
    le_antisymm (le_of_not_gt fun hlt ↦ (reverse i).2 hlt |>.not_ge (forward i).1)
      (le_of_not_gt fun hlt ↦ (forward i).2 hlt |>.not_ge (reverse i).1)
  have hg : g = ⟨_, diagGL_mul_permutationGL_mem_monomialGL d σ⟩ := Subtype.ext hd
  have hg' : g' = ⟨_, diagGL_mul_permutationGL_mem_monomialGL e τ⟩ := Subtype.ext he
  rw [hg, hg', monomialToIwahoriWeyl_apply, monomialToIwahoriWeyl_apply]
  exact SemidirectProduct.ext (funext fun i ↦ by simp [Valuation.ord_def, hval i]) hperm

private noncomputable def iwahoriWeylToDoubleCoset (n : ℕ) (hv : Function.Surjective v) :
    PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) →
      DoubleCoset.Quotient Iₛ[v, n] Iₛ[v, n] :=
  fun w ↦ DoubleCoset.mk I[v, n] I[v, n]
    ((monomialToIwahoriWeyl_surjective v hv w).choose : monomialGL K n)

private theorem iwahoriWeylToDoubleCoset_monomialToIwahoriWeyl (hv : Function.Surjective v)
    (g : monomialGL K n) :
    iwahoriWeylToDoubleCoset v n hv (monomialToIwahoriWeyl v g) =
      DoubleCoset.mk I[v, n] I[v, n] (g : GL (Fin n) K) := by
  rw [iwahoriWeylToDoubleCoset]
  exact (doubleCoset_mk_eq_iff_monomialToIwahoriWeyl_eq v).mpr
    (monomialToIwahoriWeyl_surjective v hv (monomialToIwahoriWeyl v g)).choose_spec

/-- The Iwahori–Bruhat bijection for split `GL_n` over a field with a normalized discrete
valuation. It sends an Iwahori–Weyl element to the double coset of its monomial lift. -/
noncomputable def iwahoriBruhat (n : ℕ) (hv : Function.Surjective v) :
    PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) ≃
      DoubleCoset.Quotient Iₛ[v, n] Iₛ[v, n] := by
  refine Equiv.ofBijective (iwahoriWeylToDoubleCoset v n hv) ⟨?_, ?_⟩
  · intro w w' h
    obtain ⟨g, rfl⟩ := monomialToIwahoriWeyl_surjective v hv w
    obtain ⟨g', rfl⟩ := monomialToIwahoriWeyl_surjective v hv w'
    simp only [iwahoriWeylToDoubleCoset_monomialToIwahoriWeyl] at h
    exact (doubleCoset_mk_eq_iff_monomialToIwahoriWeyl_eq v).mp h
  · intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    obtain ⟨a, ha, d, σ, b, hb, hg⟩ :=
      exists_eq_mul_diagGL_mul_permutationGL_mul_mem_map_iwahoriOne v.valuationSubring g
    have hle : (iwahoriOne (Fin n) v.valuationSubring).map
        (GeneralLinearGroup.map (algebraMap v.valuationSubring K)) ≤ I[v, n] :=
      Subgroup.map_mono iwahoriOne_le_iwahori
    exact ⟨monomialToIwahoriWeyl v ⟨_, diagGL_mul_permutationGL_mem_monomialGL d σ⟩,
      (iwahoriWeylToDoubleCoset_monomialToIwahoriWeyl v hv _).trans
        (DoubleCoset.eq.mpr ⟨a, hle ha, b, hle hb, by simpa only [mul_assoc] using hg⟩)⟩

/-- The Iwahori–Bruhat bijection takes the coordinates of a monomial matrix to its double coset. -/
@[simp]
theorem iwahoriBruhat_monomialToIwahoriWeyl (hv : Function.Surjective v) (g : monomialGL K n) :
    iwahoriBruhat v n hv (monomialToIwahoriWeyl v g) =
      DoubleCoset.mk I[v, n] I[v, n] (g : GL (Fin n) K) :=
  iwahoriWeylToDoubleCoset_monomialToIwahoriWeyl v hv g

/-- The inverse Iwahori–Bruhat bijection reads off the coordinates of a monomial representative. -/
@[simp]
theorem iwahoriBruhat_symm_mk (hv : Function.Surjective v) (g : monomialGL K n) :
    (iwahoriBruhat v n hv).symm (DoubleCoset.mk I[v, n] I[v, n] (g : GL (Fin n) K)) =
      monomialToIwahoriWeyl v g := by
  rw [← iwahoriBruhat_monomialToIwahoriWeyl v hv g, Equiv.symm_apply_apply]

end Field

end Valuation
