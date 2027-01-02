/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Superbasic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.ExtendedSemiModule
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.Order.Floor.Div
import TauCeti.NumberTheory.HeckeStacks.ADLV.StratumNonempty

/-!
# Points of the superbasic affine Deligne–Lusztig locus and extended semi-modules

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an element
`ϖ` of valuation `1`, and let `σ` be an automorphism of `K` preserving `v`. The superbasic element
`b = TauCeti.ADLV.superbasicElement m ϖ` of `GL_h(K)` sends `e_i` to `e_{i+m}`, where
`e_{i+h} = ϖ e_i`, so that `x ↦ b σ(x)` is `TauCeti.ADLV.superbasicFrobenius m σ ϖ`. The
element `b` and its algebraic properties (its action on vectors, its entries, its images under ring
homomorphisms, the relations between the `b_m` and the valuation of `det b`) are treated over any
commutative ring `K` with a unit `ϖ`, for instance `W(A)[1/p]` with `ϖ = p`. That `K` is a field is
only used from the section on the points of the locus onward.

A coset `g GL_h(O)` is the lattice `M = g O^h`. The lattice `M` has Hodge type `μ` exactly when
`g⁻¹ b σ(g)` lies in the double coset `GL_h(O) ϖ^μ GL_h(O)`, that is, when the coset lies in the
affine Deligne–Lusztig locus `TauCeti.ADLV.affineDeligneLusztigPoints` of `b` and `ϖ^μ`
(`TauCeti.ADLV.hasHodgeType_coefficientLattice_iff`). So a point of the locus with `v(det g) = 0`
has an extended semi-module `(A(M), φ_M)` for `μ`
(`TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem`), and by
`TauCeti.finite_extendedSemiModule` only finitely many occur for `m` coprime to `h`.

Conversely, for `m` coprime to `h` every extended semi-module for `μ` occurs: some point of the
locus has the prescribed leading indices and function `φ`
(`TauCeti.ExtendedSemiModule.exists_hasHodgeType`). As the type of a semi-module can be any `μ` of
sum `m` up to order, the locus of `ϖ^μ` meets the determinant-zero component exactly when
`∑ μ_i = m`.

## Main definitions

* `TauCeti.ADLV.superbasicElement m ϖ`: the superbasic element of `GL_h(K)`.

## Main results

* `TauCeti.ADLV.superbasicElement_mulVec`: `b σ(x)` is the superbasic Frobenius of `x`; as an
  equality of maps, `TauCeti.ADLV.mulVecSemilinear_superbasicElement`.
* `TauCeti.ADLV.valuation_det_superbasicElement`: `v(det b) = m v(ϖ)`.
* `TauCeti.ADLV.superbasicElement_add`: the superbasic elements form a commuting family,
  `b_{m+n} = b_m b_n`; and `TauCeti.ADLV.superbasicElement_mul_eq_scalar`: `b_{n h}` is the
  scalar `ϖ ^ n`.
* `TauCeti.ADLV.superbasicElement_apply`: the entries of `b_n`.
* `TauCeti.ADLV.map_superbasicElement`: `σ(b_n)` is the superbasic element for `σ(ϖ)`.
* `TauCeti.ADLV.iwahoriWeylLift_superbasicIwahoriWeylElement`: `b_m` is the lift of an element of
  the Iwahori–Weyl group to monomial matrices.
* `TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem`: the extended semi-module of a point of
  the determinant-zero component.
* `TauCeti.ADLV.sum_eq_of_mem_affineDeligneLusztigPoints`: for any `m` and `h`, a point of the
  locus of `ϖ^μ` forces `∑ μ_i = m`.
* `TauCeti.ADLV.exists_mem_affineDeligneLusztigPoints_of_extendedSemiModule`: for `m` coprime to
  `h` and `v(ϖ) = 1`, every extended semi-module for `μ` is the extended semi-module of a point of
  the determinant-zero component.
* `TauCeti.ADLV.exists_mem_affineDeligneLusztigPoints_iff_sum_eq`: for `m` coprime to `h` and
  `v(ϖ) = 1`, the locus of `ϖ^μ` meets the determinant-zero component exactly when `∑ μ_i = m`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2 and §4.
-/

public section

namespace TauCeti.ADLV

open _root_.Matrix
open scoped MatrixGroups

variable {h : ℕ}

/-! ### The superbasic element -/

section SuperbasicElement

variable {K : Type*} [CommRing K]

/-- The *superbasic element* `b` of `GL_h(K)` of slope `m / h` ([Vie06, §2]): `b e_i = e_{i+m}`,
where `e_{i+h} = ϖ e_i`. -/
noncomputable def superbasicElement [NeZero h] (m : ℕ) (ϖ : Kˣ) : GL (Fin h) K :=
  (Pi.basisFun K (Fin h)).toGL
    (LinearEquiv.ofBijective (superbasicFrobenius m (RingHom.id K) (ϖ : K))
      (superbasicFrobenius_bijective Function.bijective_id ϖ.isUnit))

/-- `b σ(x)` is the superbasic Frobenius of `x`. -/
theorem superbasicElement_mulVec [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : Kˣ) (x : Fin h → K) :
    (superbasicElement m ϖ : GL (Fin h) K).val *ᵥ (σ ∘ x) = superbasicFrobenius m σ (ϖ : K) x := by
  rw [superbasicElement, Module.Basis.val_toGL_basisFun_mulVec, LinearEquiv.ofBijective_apply]
  ext k
  simp

/-- The semilinear map `x ↦ b σ(x)` is the superbasic Frobenius. -/
@[simp]
theorem mulVecSemilinear_superbasicElement [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : Kˣ) :
    (superbasicElement m ϖ : GL (Fin h) K).val.mulVecSemilinear σ =
      superbasicFrobenius m σ (ϖ : K) :=
  LinearMap.ext fun x => (mulVecSemilinear_apply σ _ x).trans (superbasicElement_mulVec m σ ϖ x)

/-- The determinant of the superbasic element of slope `m / h` has valuation `m v(ϖ)`. -/
@[simp]
theorem valuation_det_superbasicElement [NeZero h] {Γ : Type*}
    [LinearOrderedAddCommMonoidWithTop Γ] (v : AddValuation K Γ) (m : ℕ) (ϖ : Kˣ) :
    v (superbasicElement m ϖ : GL (Fin h) K).val.det = m • v (ϖ : K) := by
  -- Permuting the rows by `i ↦ i + m` gives the diagonal matrix with entries `ϖ ^ ((i + m) / h)`.
  have hdiag : (superbasicElement m ϖ : GL (Fin h) K).val.submatrix
      (Equiv.addRight (Fin.ofNat h m)) id =
      diagonal fun i : Fin h => (ϖ : K) ^ (((i : ℕ) + m) / h) := by
    ext i j
    have hcol := congrFun (superbasicElement_mulVec m (RingHom.id K) ϖ (Pi.single j 1))
      (i + Fin.ofNat h m)
    rw [RingHom.coe_id, Function.id_comp, mulVec_single_one, col_apply,
      superbasicFrobenius_apply_add] at hcol
    rw [submatrix_apply, id_eq, Equiv.coe_addRight, hcol]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  -- The exponents add up to `m` by Hermite's identity.
  have hsum : ∑ i : Fin h, ((i : ℕ) + m) / h = m := by
    have h0 : ∑ i ∈ Finset.range h, i / h = 0 :=
      Finset.sum_eq_zero fun i hi => Nat.div_eq_of_lt (Finset.mem_range.mp hi)
    rw [Fin.sum_univ_eq_sum_range fun i => (i + m) / h]
    simpa [add_comm, h0] using Nat.sum_range_add_mul_div (NeZero.ne h) h.coprime_one_left m
  have hdet := congrArg (fun A : Matrix (Fin h) (Fin h) K => v A.det) hdiag
  simpa only [det_permute, det_diagonal, v.map_mul, AddValuation.map_units_intCast, zero_add,
    AddValuation.map_prod, v.map_pow, ← Finset.sum_smul, hsum] using hdet

/-- The superbasic element `b_n` acts on column vectors as the linear superbasic map of slope
`n / h`. -/
@[simp]
theorem mulVecLin_superbasicElement [NeZero h] (n : ℕ) (ϖ : Kˣ) :
    (superbasicElement (h := h) n ϖ : GL (Fin h) K).val.mulVecLin =
      superbasicFrobenius n (RingHom.id K) (ϖ : K) :=
  LinearMap.ext fun x => by simpa using superbasicElement_mulVec n (RingHom.id K) ϖ x

/-- The superbasic elements form a commuting family: `b_{m+n} = b_m b_n`. -/
theorem superbasicElement_add [NeZero h] (m n : ℕ) (ϖ : Kˣ) :
    superbasicElement (h := h) (m + n) ϖ = superbasicElement m ϖ * superbasicElement n ϖ := by
  refine Units.ext (Matrix.ext_iff_mulVec.mpr fun x => ?_)
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply,
    ← Matrix.mulVecLin_apply, mulVecLin_superbasicElement, mulVecLin_superbasicElement,
    mulVecLin_superbasicElement, superbasicFrobenius_id_superbasicFrobenius]

/-- The superbasic elements commute. -/
theorem superbasicElement_mul_comm [NeZero h] (m n : ℕ) (ϖ : Kˣ) :
    superbasicElement (h := h) m ϖ * superbasicElement n ϖ =
      superbasicElement n ϖ * superbasicElement m ϖ := by
  rw [← superbasicElement_add, ← superbasicElement_add, add_comm]

/-- The entry `(i, j)` of `b_n` is the coordinate `i` of `b_n e_j`. -/
theorem superbasicElement_apply [NeZero h] (n : ℕ) (ϖ : Kˣ) (i j : Fin h) :
    (superbasicElement n ϖ : GL (Fin h) K) i j =
      superbasicFrobenius n (RingHom.id K) (ϖ : K) (Pi.single j 1) i := by
  rw [← mulVecLin_superbasicElement, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply]

/-- A ring homomorphism `σ` carries the superbasic element `b_n` for `ϖ` to that for `σ ϖ`. In
particular an endomorphism fixing `ϖ` fixes `b_n`. -/
@[simp]
theorem map_superbasicElement [NeZero h] {L : Type*} [CommRing L] (σ : K →+* L) (ϖ : Kˣ) (n : ℕ) :
    GeneralLinearGroup.map σ (superbasicElement (h := h) n ϖ) =
      superbasicElement n (Units.map (σ : K →* L) ϖ) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [GeneralLinearGroup.map_apply, superbasicElement_apply, superbasicElement_apply]
  simp [Pi.single_apply, apply_ite σ]

/-- The superbasic element of slope `0` is the identity. -/
@[simp]
theorem superbasicElement_zero [NeZero h] (ϖ : Kˣ) : superbasicElement (h := h) 0 ϖ = 1 := by
  refine Units.ext (Matrix.ext_iff_mulVec.mpr fun x => ?_)
  rw [Units.val_one, Matrix.one_mulVec, ← Matrix.mulVecLin_apply, mulVecLin_superbasicElement,
    superbasicFrobenius_zero, RingHom.coe_id, Function.id_comp]

/-- The powers of a superbasic element are superbasic: `b_n ^ k = b_{n k}`. -/
@[simp]
theorem superbasicElement_pow [NeZero h] (n k : ℕ) (ϖ : Kˣ) :
    superbasicElement (h := h) n ϖ ^ k = superbasicElement (n * k) ϖ := by
  induction k with
  | zero => rw [pow_zero, mul_zero, superbasicElement_zero]
  | succ k ih => rw [pow_succ, ih, ← superbasicElement_add, mul_add_one]

/-- The superbasic element of slope `n h / h` is the scalar `ϖ ^ n`. In particular
`b_n ^ h = ϖ ^ n`. -/
theorem superbasicElement_mul_eq_scalar [NeZero h] (n : ℕ) (ϖ : Kˣ) :
    superbasicElement (h := h) (n * h) ϖ = GeneralLinearGroup.scalar (Fin h) (ϖ ^ n) := by
  refine Units.ext (Matrix.ext_iff_mulVec.mpr fun x => ?_)
  rw [← Matrix.mulVecLin_apply, mulVecLin_superbasicElement, ← zero_add (n * h),
    superbasicFrobenius_add_mul, superbasicFrobenius_zero, RingHom.coe_id, Function.id_comp]
  ext k
  simp [Matrix.scalar_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal]

/-- **The superbasic element is a monomial lift**: it is the lift of
`TauCeti.GeneralLinear.superbasicIwahoriWeylElement` to monomial matrices, for the unit `ϖ`. -/
@[simp]
theorem iwahoriWeylLift_superbasicIwahoriWeylElement [NeZero h] (m : ℕ) (ϖ : Kˣ) :
    GeneralLinear.iwahoriWeylLift ϖ (GeneralLinear.superbasicIwahoriWeylElement h m) =
      superbasicElement m ϖ := by
  refine Units.ext (Matrix.mulVec_injective (funext fun x ↦ funext fun i ↦ ?_))
  obtain ⟨i, rfl⟩ := (Equiv.addRight (Fin.ofNat h m)).surjective i
  have hb := congrFun (superbasicElement_mulVec m (RingHom.id K) ϖ x) (i + Fin.ofNat h m)
  rw [superbasicFrobenius_apply_add, RingHom.coe_id, Function.id_comp, id_eq] at hb
  rw [GeneralLinear.iwahoriWeylLift_mulVec_apply, Equiv.coe_addRight, hb,
    GeneralLinear.superbasicIwahoriWeylElement_left_apply,
    GeneralLinear.superbasicIwahoriWeylElement_right]
  simp only [toAdd_ofAdd, neg_neg, zpow_natCast, add_sub_cancel_right, Units.val_pow_eq_pow_val]
  simp

end SuperbasicElement

/-! ### Points of the locus -/

variable {K : Type*} [Field K] [NeZero h] {v : AddValuation K (WithTop ℤ)} {m : ℕ} {σ : K →+* K}
  {ϖ : Kˣ}
  {μ : Fin h → ℕ}

/-- **The extended semi-module of a point of the superbasic locus** ([Vie06, §4]). Let `σ` be
surjective and preserve `v`, and let `v(ϖ) = 1`. Let the coset of `g` lie in the affine
Deligne–Lusztig locus of the superbasic element `b` and `ϖ^μ`, and in the determinant-zero component
`v(det g) = 0`. Then there is a unique extended semi-module for `μ` whose semi-module is the set of
leading indices of `M = g O^h` and whose function is `φ_M`. -/
theorem existsUnique_extendedSemiModule_of_mem (hσ : ∀ c, v (σ c) = v c)
    (hσs : Function.Surjective σ) (hϖ : v ϖ = 1) {g : GL (Fin h) K}
    (hdet : v (g : Matrix (Fin h) (Fin h) K).det = 0)
    (hg : (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i)) :
    letI M : Submodule (AddValuation.toValuation v).integer (Fin h → K) :=
      GeneralLinearGroup.coefficientLattice g
    ∃! E : ExtendedSemiModule m h μ, E.A = leadingIndices v (M : Set (Fin h → K)) ∧
      E.φ = frobeniusDivisibility v m σ (ϖ : K) M := by
  have hM := (hasHodgeType_coefficientLattice_iff hσ hσs).mpr hg
  rw [mulVecSemilinear_superbasicElement] at hM
  have hA : IsNormalizedSemiModule m h (leadingIndices v ((GeneralLinearGroup.coefficientLattice g :
      Submodule (AddValuation.toValuation v).integer (Fin h → K)) : Set (Fin h → K))) := by
    have hof := GeneralLinearGroup.det_of_smul_basisFun g
    rw [← GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice] at hM ⊢
    refine (isNormalizedSemiModule_leadingIndices_span_iff (m := m) hσ hϖ ?_
      fun _ hx => hM.apply_mem hσ (zero_le_one.trans_eq hϖ.symm) hx).mpr (hof ▸ hdet)
    rw [hof]
    exact v.ne_top_iff.mp (hdet.trans_ne WithTop.zero_ne_top)
  exact ⟨hM.extendedSemiModule hσ hσs hϖ hA, ⟨hM.extendedSemiModule_A hσ hσs hϖ hA,
    hM.extendedSemiModule_φ hσ hσs hϖ hA⟩, fun E hE => ExtendedSemiModule.ext
      (hE.2.trans (hM.extendedSemiModule_φ hσ hσs hϖ hA).symm)⟩

/-- **Every stratum has a point** ([Vie06, Theorem 4.3]). Let `σ` preserve `v`, let `v(ϖ) = 1` and
let `m` be coprime to `h`. For every extended semi-module `E` for `μ`, the locus of the superbasic
element `b` and `ϖ^μ` has a point `g` in the determinant-zero component such that the lattice
`g O^h` has set of leading indices `E.A` and function `φ` equal to `E.φ`. -/
theorem exists_mem_affineDeligneLusztigPoints_of_extendedSemiModule (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) (hmh : m.Coprime h) (E : ExtendedSemiModule m h μ) :
    ∃ g : GL (Fin h) K, v (g : Matrix (Fin h) (Fin h) K).det = 0 ∧
      (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
        affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
          (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i) ∧
      leadingIndices v ((GeneralLinearGroup.coefficientLattice g : Submodule
        (AddValuation.toValuation v).integer (Fin h → K)) : Set (Fin h → K)) = E.A ∧
      frobeniusDivisibility v m σ (ϖ : K) (GeneralLinearGroup.coefficientLattice g) = E.φ := by
  obtain ⟨M, hM, hL, hφ⟩ := E.exists_hasHodgeType hσ hϖ hmh
  obtain ⟨u, -, hu, -⟩ := hasHodgeType_iff.mp hM
  obtain ⟨P, rfl⟩ := GeneralLinearGroup.smul_basisFun_surjective u
  obtain rfl : GeneralLinearGroup.coefficientLattice P = M :=
    (GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice P).symm.trans hu
  refine ⟨P, ?_, HasHodgeType.mk_mem_affineDeligneLusztigPoints
    (by rwa [mulVecSemilinear_superbasicElement]), hL, hφ⟩
  -- The leading indices form a normalized semi-module, so `v(det P) = 0`.
  have hof := GeneralLinearGroup.det_of_smul_basisFun P
  rw [← hof]
  refine (isNormalizedSemiModule_leadingIndices_span_iff (m := m) hσ hϖ ?_ fun x hx => ?_).mp ?_
  · rw [hof]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnits_det_units P)
  · rw [hu] at hx ⊢
    exact hM.apply_mem hσ (zero_le_one.trans_eq hϖ.symm) hx
  · rw [hu, hL]
    exact E.isNormalizedSemiModule

/-- Let `σ` preserve `v` and let `v(ϖ) ≠ 0`. If the locus of the superbasic element of slope `m / h`
and `ϖ^μ` has a point, then `∑ μ_i = m`. -/
theorem sum_eq_of_mem_affineDeligneLusztigPoints (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ ≠ 0)
    {g : GL (Fin h) K}
    (hg : (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i)) : ∑ i, μ i = m := by
  have hdet := valuation_det_eq_sum_smul_of_mem_affineDeligneLusztigPoints hσ hg
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr ϖ.ne_zero)
  rw [← hn] at hϖ
  rw [valuation_det_superbasicElement, ← hn, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    WithTop.coe_inj, nsmul_eq_mul, nsmul_eq_mul] at hdet
  exact_mod_cast (mul_right_cancel₀ (by exact_mod_cast hϖ) hdet).symm

/-- **Nonemptiness of the superbasic locus** ([Vie06, §2 and §4]). Let `σ` preserve `v`, let
`v(ϖ) = 1` and let `m` be coprime to `h`. The locus of the superbasic element `b` of slope `m / h`
and `ϖ^μ` has a point in the determinant-zero component `v(det g) = 0` exactly when
`∑ μ_i = m`. -/
theorem exists_mem_affineDeligneLusztigPoints_iff_sum_eq (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) (hmh : m.Coprime h) :
    (∃ g : GL (Fin h) K, v (g : Matrix (Fin h) (Fin h) K).det = 0 ∧
      (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
        affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
          (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i)) ↔ ∑ i, μ i = m := by
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  refine ⟨fun ⟨g, _, hg⟩ => sum_eq_of_mem_affineDeligneLusztigPoints hσ
    (hϖ.trans_ne one_ne_zero) hg, fun hsum => ?_⟩
  -- Realize a semi-module of type `μ` sorted.
  obtain ⟨A, hA, hAμ⟩ := exists_isNormalizedSemiModule_semiModuleType_eq_of_monotone hmh
    (Tuple.monotone_sort μ) ((Equiv.sum_comp (Tuple.sort μ) μ).trans hsum)
  obtain ⟨g, hdet, hg, -⟩ := exists_mem_affineDeligneLusztigPoints_of_extendedSemiModule hσ hϖ hmh
    (ExtendedSemiModule.cyclic hA hh hmh ⟨Tuple.sort μ, hAμ.symm⟩)
  exact ⟨g, hdet, hg⟩

end TauCeti.ADLV
