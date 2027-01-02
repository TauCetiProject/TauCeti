/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
public import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.Data.Fintype.Sort
import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat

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

The translation coordinates add up to the negative of the order of the determinant
(`Valuation.sum_toAdd_monomialToIwahoriWeyl_left`). Conjugation by a monomial matrix changes the
valuations of the entries as its coordinates prescribe (`Valuation.conj_mem_map_iwahori_iff`). So
the monomial matrices of length zero normalize the Iwahori subgroup
(`Valuation.mem_normalizer_map_iwahori_of_iwahoriWeylLength_eq_zero`). If the valuation is
surjective and there is at least one index, then the determinants of the elements of the normalizer
have every order (`Valuation.exists_mem_normalizer_map_iwahori_ord_det_eq`).

For the normalizer quotient description, see Haines and Rapoport, *On parahoric subgroups*,
Definition 7.
-/

public section

open Equiv Matrix
open WithZero (exp)
open scoped WithZero

namespace Valuation

open TauCeti TauCeti.GeneralLinear

universe u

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
theorem monomialToIwahoriWeyl_diagonalMonomialGL (d : Fin n → Kˣ) :
    monomialToIwahoriWeyl v (diagonalMonomialGL K n d) =
      SemidirectProduct.inl (fun i ↦ Multiplicative.ofAdd (-v.ord (d i : K))) := by
  have h : diagonalMonomialGL K n d =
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

/-- Conjugation by a monomial matrix with coordinates `(a, σ)` moves the entry at `(σ⁻¹ i, σ⁻¹ j)`
to the position `(i, j)` and multiplies its valuation by `exp (a i - a j)`. -/
theorem valuation_monomialGL_mul_mul_inv_apply (g : monomialGL K n) (x : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) :
    v ((g.val.val * x * g.val⁻¹.val) i j) =
      exp (((monomialToIwahoriWeyl v g).left i).toAdd -
          ((monomialToIwahoriWeyl v g).left j).toAdd) *
        v (x ((monomialToIwahoriWeyl v g).right.symm i)
          ((monomialToIwahoriWeyl v g).right.symm j)) := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨d, σ, rfl⟩ := mem_monomialGL_iff.1 hg
  have hd (i : Fin n) : v (d i) = exp (-v.ord (d i : K)) :=
    v.valuation_eq_exp_neg_ord ((d i).isUnit.map v).ne_zero
  rw [monomialToIwahoriWeyl_apply, coe_diagGL_mul_permutationGL_mul_mul_inv_apply, map_mul, map_mul,
    map_units_inv, hd, hd, mul_right_comm, ← WithZero.exp_neg, ← WithZero.exp_add]
  simp [sub_eq_add_neg]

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

/-- The translation coordinates of a monomial matrix add up to the negative of the order of its
determinant. -/
theorem sum_toAdd_monomialToIwahoriWeyl_left (g : monomialGL K n) :
    ∑ i, ((monomialToIwahoriWeyl v g).left i).toAdd = -v.ord g.val.val.det := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨d, σ, rfl⟩ := mem_monomialGL_iff.mp hg
  rw [monomialToIwahoriWeyl_apply, det_diagGL_mul_permutationGL, v.ord_intCast_units_mul,
    v.ord_prod _ fun i _ ↦ ((d i).isUnit.map v).ne_zero]
  simp

/-- A monomial matrix lies in the kernel of the Kottwitz homomorphism if and only if its translation
coordinates have sum zero. -/
theorem coe_monomialGL_mem_ker_kottwitzHom_iff {g : monomialGL K n} :
    (g : GL (Fin n) K) ∈ (GeneralLinearGroup.kottwitzHom v).ker ↔
      ∑ i, ((monomialToIwahoriWeyl v g).left i).toAdd = 0 := by
  rw [GeneralLinearGroup.mem_ker_kottwitzHom_iff, sum_toAdd_monomialToIwahoriWeyl_left, neg_eq_zero]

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

local notation "Iₛ[" v ", " n "]" => (I[v, n] : Set (GL (Fin n) K))

/-! ### Conjugation by a monomial matrix -/

/-- **Conjugates in the Iwahori subgroup.** The conjugate of `x` by a monomial matrix with
coordinates `(a, σ)` lies in the Iwahori subgroup if and only if the entry of `x` at each position
`(σ⁻¹ i, σ⁻¹ j)` has valuation at most `exp (a j - a i)`, or `exp (a j - a i - 1)` in case `j < i`,
and the determinant of `x` has valuation `1`. -/
theorem conj_mem_map_iwahori_iff {g : monomialGL K n} {x : GL (Fin n) K} :
    g * x * (g : GL (Fin n) K)⁻¹ ∈ I[v, n] ↔
      (∀ i j, v (x ((monomialToIwahoriWeyl v g).right.symm i)
          ((monomialToIwahoriWeyl v g).right.symm j)) ≤
        exp ((if j < i then -1 else 0) - (((monomialToIwahoriWeyl v g).left i).toAdd -
          ((monomialToIwahoriWeyl v g).left j).toAdd) : ℤ)) ∧ v x.val.det = 1 := by
  rw [mem_map_iwahori_iff_le_exp]
  refine and_congr (forall₂_congr fun i j ↦ ?_) ?_
  · rw [Units.val_mul, Units.val_mul, valuation_monomialGL_mul_mul_inv_apply,
      ← le_div_iff₀' (WithZero.exp_pos), ← WithZero.exp_sub]
  · rw [← GeneralLinearGroup.val_det_apply, map_mul, map_mul, _root_.map_inv, mul_inv_cancel_comm,
      GeneralLinearGroup.val_det_apply]

/-- **Elements of length zero normalize the Iwahori subgroup**: a monomial matrix whose coordinates
have length zero in the Iwahori–Weyl group of `GL_(n+1)` normalizes the Iwahori subgroup. -/
theorem mem_normalizer_map_iwahori_of_iwahoriWeylLength_eq_zero
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    {g : monomialGL K (n + 1)} (hg : (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (monomialToIwahoriWeyl v g)) = 0) :
    (g : GL (Fin (n + 1)) K) ∈
      Subgroup.normalizer (I[v, n + 1] : Set (GL (Fin (n + 1)) K)) := by
  have key {g : monomialGL K (n + 1)} (hg : (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (monomialToIwahoriWeyl v g)) = 0)
      {x : GL (Fin (n + 1)) K} (hx : x ∈ I[v, n + 1]) :
      g * x * (g : GL (Fin (n + 1)) K)⁻¹ ∈ I[v, n + 1] := by
    rw [mem_map_iwahori_iff_le_exp] at hx
    refine (v.conj_mem_map_iwahori_iff).2 ⟨fun i j ↦
      (hx.1 _ _).trans (WithZero.exp_le_exp.2 ?_), hx.2⟩
    obtain rfl | hij := eq_or_ne i j
    · simp
    have h := (diagonalRootBase n).iwahoriWeylLength_eq_zero_iff_alcoveShift.1 hg
      ⟨(.up i, .up j), by simpa using hij⟩
    rw [alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv] at h
    dsimp only at h
    have := lt_or_gt_of_ne ((monomialToIwahoriWeyl v g).right.symm.injective.ne hij)
    have := lt_or_gt_of_ne hij
    split_ifs at h ⊢ <;> omega
  refine Subgroup.mem_normalizer_iff.2 fun x ↦ ⟨key hg, fun hx ↦ ?_⟩
  have := key (g := g⁻¹)
    (by rwa [_root_.map_inv, _root_.map_inv, RootPairing.Base.iwahoriWeylLength_inv]) hx
  simpa [mul_assoc] using this

/-- **The normalizer of the Iwahori subgroup meets every Kottwitz class**: if `v` is surjective and
`ι` is nonempty, then for every integer `k` some matrix in the normalizer of the Iwahori subgroup of
`GL_ι(K)` has a determinant of order `k`. -/
theorem exists_mem_normalizer_map_iwahori_ord_det_eq (ι : Type*) [Fintype ι] [LinearOrder ι]
    [Nonempty ι] (hv : Function.Surjective v) (k : ℤ) :
    ∃ w ∈ Subgroup.normalizer ((iwahori ι v.valuationSubring).map
      (GeneralLinearGroup.map (algebraMap v.valuationSubring K)) : Set (GL ι K)),
        v.ord w.val.det = k := by
  classical
  -- Take a power of a monomial matrix for the rotation of the base alcove, which has length zero.
  obtain ⟨g, hg⟩ := monomialToIwahoriWeyl_surjective v hv (alcoveRotation (Fintype.card ι - 1))
  have hmem := v.mem_normalizer_map_iwahori_of_iwahoriWeylLength_eq_zero.{0} (g := g)
    (by rw [hg]; exact iwahoriWeylLength_alcoveRotation)
  have hk : v.ord (g ^ (-k)).val.val.det = k := by
    rw [← GeneralLinearGroup.toAdd_kottwitzHom_apply, SubgroupClass.coe_zpow, map_zpow, toAdd_zpow,
      GeneralLinearGroup.toAdd_kottwitzHom_apply, ← neg_neg (v.ord _),
      ← sum_toAdd_monomialToIwahoriWeyl_left, hg]
    simp [alcoveRotation_left_apply]
  let e := (Fintype.orderIsoFinSucc ι).symm
  refine ⟨e.toEquiv.reindexGL K (g ^ (-k)).val, Subgroup.mem_normalizer_iff.2 fun x ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (e.toEquiv.reindexGL K).surjective x
    rw [← map_mul, ← _root_.map_inv, ← map_mul,
      OrderIso.reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff,
      OrderIso.reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff]
    exact Subgroup.mem_normalizer_iff.1 (zpow_mem hmem _) x
  · rw [← GeneralLinearGroup.val_det_apply, Equiv.det_reindexGL,
      GeneralLinearGroup.val_det_apply, hk]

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

/-- Two monomial matrices belong to the same Iwahori double coset precisely when their
Iwahori–Weyl coordinates agree. -/
-- Rewrite before simp expands the mapped subgroup coercions by Subgroup.coe_map.
@[simp↓]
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

/-- The Iwahori–Bruhat bijection for split `GL_n` over a field with a normalized discrete
valuation. It sends an Iwahori–Weyl element to the double coset of its monomial lift. -/
noncomputable def iwahoriBruhat (n : ℕ) (hv : Function.Surjective v) :
    PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n) ≃
      DoubleCoset.Quotient Iₛ[v, n] Iₛ[v, n] := by
  let c := monomialToIwahoriWeyl (n := n) v
  let q (g : monomialGL K n) := DoubleCoset.mk I[v, n] I[v, n] (g : GL (Fin n) K)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    obtain ⟨a, ha, d, σ, b, hb, hg⟩ :=
      exists_eq_mul_diagGL_mul_permutationGL_mul_mem_map_iwahoriOne v.valuationSubring g
    have hle : (iwahoriOne (Fin n) v.valuationSubring).map
        (GeneralLinearGroup.map (algebraMap v.valuationSubring K)) ≤ I[v, n] :=
      Subgroup.map_mono iwahoriOne_le_iwahori
    exact ⟨⟨_, diagGL_mul_permutationGL_mem_monomialGL d σ⟩,
      DoubleCoset.eq.mpr ⟨a, hle ha, b, hle hb, by simpa only [mul_assoc] using hg⟩⟩
  exact (Setoid.quotientKerEquivOfSurjective c (monomialToIwahoriWeyl_surjective v hv)).symm.trans
    (Setoid.surjectiveKerEqEquiv (Setoid.ker c)
      ⟨q, hq, Setoid.ext fun _ _ ↦ doubleCoset_mk_eq_iff_monomialToIwahoriWeyl_eq v⟩)

/-- The Iwahori–Bruhat bijection takes the coordinates of a monomial matrix to its double coset. -/
@[simp↓]
theorem iwahoriBruhat_monomialToIwahoriWeyl (hv : Function.Surjective v) (g : monomialGL K n) :
    iwahoriBruhat v n hv (monomialToIwahoriWeyl v g) =
      DoubleCoset.mk I[v, n] I[v, n] (g : GL (Fin n) K) := by
  let c := monomialToIwahoriWeyl (n := n) v
  let e := Setoid.quotientKerEquivOfSurjective c (monomialToIwahoriWeyl_surjective v hv)
  have h : e (Quotient.mk (Setoid.ker c) g) = c g := rfl
  rw [iwahoriBruhat, Equiv.trans_apply, ← h, Equiv.symm_apply_apply,
    Setoid.surjectiveKerEqEquiv_apply_mk]

/-- The inverse Iwahori–Bruhat bijection reads off the coordinates of a monomial representative. -/
@[simp↓]
theorem iwahoriBruhat_symm_mk (hv : Function.Surjective v) (g : monomialGL K n) :
    (iwahoriBruhat v n hv).symm (DoubleCoset.mk I[v, n] I[v, n] (g : GL (Fin n) K)) =
      monomialToIwahoriWeyl v g := by
  rw [← iwahoriBruhat_monomialToIwahoriWeyl v hv g, Equiv.symm_apply_apply]

end Field

end Valuation
