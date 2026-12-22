/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Antidiagonal
public import TauCeti.LinearAlgebra.SymplecticOLattice.PolarizationType
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.Algebra.Module.Lattice

/-!
# The self-dual lattice of the quasi-split unitary similitude group

Let `F` be a CM field with complex conjugation `x ↦ star x`, and let `n` be a natural number. On
`V = F^(2n)`, with coordinates `x_{u_i} = x_i` and `x_{f_i} = x_(2n-1-i)` for `i < n`, consider the
skew-hermitian form

`⟨x, y⟩ = ∑ᵢ (x_{u_i} star y_{f_i} - x_{f_i} star y_{u_i})`

and the rational alternating form `(x, y) = tr_{F/ℚ} ⟨x, y⟩`. A *unitary similitude datum*
consists of `F`, of `n ≥ 1` and of an `𝓞 F`-lattice `L ⊆ V` which is its own dual for `(·,·)`; it
defines the quasi-split unitary similitude group over `ℤ`.

This file constructs the standard such lattice `L = (𝓞 F)^n ⊕ (𝔡⁻¹)^n`, with `𝔡⁻¹` the inverse
different of `F`, as a symplectic lattice with an action of `𝓞 F` whose involution is complex
conjugation, and proves that it is self-dual. The inverse different is needed: the coordinates
`x_{u_i}` and `x_{f_i}` are paired by the trace form of `F`, for which the dual of `𝓞 F` is `𝔡⁻¹`.

The form `sesqTraceForm ℚ conj (JAntidiag n F)` used here is
`(x, y) ↦ tr ∑ᵢ (star x_{u_i} y_{f_i} - star x_{f_i} y_{u_i})`, semilinear in the first variable
before taking traces. As the trace is invariant under conjugation, it is the form `(·,·)` above
(`TauCeti.quasiSplitPairing_apply`).

## Main definitions

* `TauCeti.instStarRingRingOfIntegers`: complex conjugation as the star operation of `𝓞 F`.
* `TauCeti.quasiSplitPairing F n`: the rational alternating form on `F^(2n)`.
* `TauCeti.quasiSplitLattice F n`: the lattice `(𝓞 F)^n ⊕ (𝔡⁻¹)^n`.
* `TauCeti.UnitarySimilitudeDatum F n`: an `𝓞 F`-lattice in `F^(2n)` self-dual for that form.
* `TauCeti.UnitarySimilitudeDatum.dimension`: the number `d = [F⁺ : ℚ] n²`.

## Main results

* `TauCeti.mem_similitudeGroupOf_iff_quasiSplitPairing`: the rational points of the unitary
  similitude group are the similitudes of the rational alternating form.
* `TauCeti.dual_quasiSplitLattice`: the lattice `(𝓞 F)^n ⊕ (𝔡⁻¹)^n` is its own dual.
* `TauCeti.dualIndex_quasiSplitLattice`: its dual index is `1`.
* `TauCeti.UnitarySimilitudeDatum.polarizationType_eq_one`: every polarization type entry of a
  unitary similitude datum is `1`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField Module
open scoped nonZeroDivisors

namespace TauCeti

variable (F : Type*) [Field F] [NumberField F] [IsCMField F] (n : ℕ)

/-- Complex conjugation as the star operation on the ring of integers of a CM field. -/
instance instStarRingRingOfIntegers : StarRing (𝓞 F) where
  star := ringOfIntegersComplexConj F
  star_involutive := ringOfIntegersComplexConj_apply_apply F
  star_mul _ _ := by rw [map_mul, mul_comm]
  star_add _ _ := map_add _ _ _

variable {F} in
/-- The star operation on the ring of integers is the restriction of the one on the field. -/
@[simp, norm_cast]
theorem coe_star_ringOfIntegers (a : 𝓞 F) : ((star a : 𝓞 F) : F) = star (a : F) :=
  (rfl)

/-! ### The rational alternating form -/

/-- The rational alternating form `(x, y) = tr_{F/ℚ} ⟨x, y⟩` on `F^(2n)` attached to the
antidiagonal skew-hermitian form `⟨·,·⟩`. The explicit formula is
`TauCeti.quasiSplitPairing_apply`. -/
def quasiSplitPairing : LinearMap.BilinForm ℚ (Fin (n + n) → F) :=
  sesqTraceForm ℚ ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) (JAntidiag n F)

/-- The rational alternating form is the trace form of the antidiagonal matrix for complex
conjugation. -/
theorem quasiSplitPairing_def : quasiSplitPairing F n =
    sesqTraceForm ℚ ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) (JAntidiag n F) :=
  (rfl)

variable {F n}

/-- The rational alternating form, with the conjugation on the first variable. -/
theorem quasiSplitPairing_apply_star_left (x y : Fin (n + n) → F) :
    quasiSplitPairing F n x y = Algebra.trace ℚ F (∑ i : Fin n,
      (star (x (i.castAdd n)) * y (i.rev.addNat n) -
        star (x (i.rev.addNat n)) * y (i.castAdd n))) := by
  rw [quasiSplitPairing, sesqTraceForm_apply, ← AlgHom.coe_toRingHom,
    comp_dotProduct_JAntidiag_mulVec]
  rfl

/-- The trace from a CM field is invariant under complex conjugation. -/
private theorem trace_star (x : F) : Algebra.trace ℚ F (star x) = Algebra.trace ℚ F x :=
  Algebra.trace_eq_of_algEquiv ((complexConj F).restrictScalars ℚ) x

/-- **The rational alternating form is the trace of the skew-hermitian form**
`⟨x, y⟩ = ∑ᵢ (x_i star y_(2n-1-i) - x_(2n-1-i) star y_i)`. -/
theorem quasiSplitPairing_apply (x y : Fin (n + n) → F) :
    quasiSplitPairing F n x y = Algebra.trace ℚ F (∑ i : Fin n,
      (x (i.castAdd n) * star (y (i.rev.addNat n)) -
        x (i.rev.addNat n) * star (y (i.castAdd n)))) := by
  rw [quasiSplitPairing_apply_star_left, ← trace_star]
  simp [mul_comm]

/-- The rational form is alternating. -/
theorem isAlt_quasiSplitPairing : (quasiSplitPairing F n).IsAlt :=
  isAlt_sesqTraceForm_JAntidiag (σ := ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F))
    (complexConj_apply_apply F)

/-- Pairing with a multiple of the basis vector `f_i` reads off the coordinate `x_{u_i}`. -/
theorem quasiSplitPairing_single_addNat (x : Fin (n + n) → F) (i : Fin n) (z : F) :
    quasiSplitPairing F n x (Pi.single (i.rev.addNat n) z) =
      Algebra.trace ℚ F (star (x (i.castAdd n)) * z) := by
  rw [quasiSplitPairing_apply_star_left, Finset.sum_eq_single i]
  · have h : i.castAdd n ≠ i.rev.addNat n := fun h ↦ by
      simpa using (congrArg Fin.val h).symm.trans_lt i.isLt
    simp [Pi.single_eq_of_ne h]
  · intro j _ hj
    have h₁ : j.rev.addNat n ≠ i.rev.addNat n := by simpa using hj
    have h₂ : j.castAdd n ≠ i.rev.addNat n := fun h ↦ by
      simpa using (congrArg Fin.val h).symm.trans_lt j.isLt
    simp [Pi.single_eq_of_ne h₁, Pi.single_eq_of_ne h₂]
  · simp

/-- Pairing with a multiple of the basis vector `u_i` reads off minus the coordinate `x_{f_i}`. -/
theorem quasiSplitPairing_single_castAdd (x : Fin (n + n) → F) (i : Fin n) (z : F) :
    quasiSplitPairing F n x (Pi.single (i.castAdd n) z) =
      -Algebra.trace ℚ F (star (x (i.rev.addNat n)) * z) := by
  rw [quasiSplitPairing_apply_star_left, ← map_neg, Finset.sum_eq_single i]
  · have h : i.rev.addNat n ≠ i.castAdd n := fun h ↦ by
      simpa using (congrArg Fin.val h).trans_lt i.isLt
    simp [Pi.single_eq_of_ne h, mul_comm]
  · intro j _ hj
    have h₁ : j.castAdd n ≠ i.castAdd n := by simpa using hj
    have h₂ : j.rev.addNat n ≠ i.castAdd n := fun h ↦ by
      simpa using (congrArg Fin.val h).trans_lt i.isLt
    simp [Pi.single_eq_of_ne h₁, Pi.single_eq_of_ne h₂]
  · simp

/-- A property of the indices `j < 2n` holds for all of them when it holds for the indices `u_i`
and for the indices `f_i`. -/
private theorem forall_coord_iff {p : Fin (n + n) → Prop} :
    (∀ j, p j) ↔ (∀ i : Fin n, p (i.castAdd n)) ∧ ∀ i : Fin n, p (i.rev.addNat n) := by
  rw [Fin.forall_fin_add]
  refine and_congr_right fun _ ↦ ?_
  simpa [Fin.natAdd_eq_addNat] using
    (Fin.revPerm.forall_congr_left (p := fun i : Fin n ↦ p (i.addNat n)))

/-- The rational alternating form is nondegenerate. -/
theorem nondegenerate_quasiSplitPairing : (quasiSplitPairing F n).Nondegenerate := by
  have key (w : F) (h : ∀ z, Algebra.trace ℚ F (star w * z) = 0) : w = 0 :=
    star_eq_zero.mp ((traceForm_nondegenerate ℚ F).1 _ h)
  have hleft (x : Fin (n + n) → F) (hx : ∀ y, quasiSplitPairing F n x y = 0) : x = 0 :=
    funext <| forall_coord_iff.mpr
      ⟨fun i ↦ key _ fun z ↦ by rw [← quasiSplitPairing_single_addNat, hx],
        fun i ↦ key _ fun z ↦ by rw [← neg_eq_zero, ← quasiSplitPairing_single_castAdd, hx]⟩
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by
    rw [← isAlt_quasiSplitPairing.neg_eq, hy, neg_zero]⟩

/-- Multiplication by `star a` is adjoint to multiplication by `a`. -/
theorem quasiSplitPairing_smul_left (a : F) (x y : Fin (n + n) → F) :
    quasiSplitPairing F n (a • x) y = quasiSplitPairing F n x (star a • y) := by
  simp only [quasiSplitPairing_apply_star_left, Pi.smul_apply, smul_eq_mul, star_mul']
  congr! 3 with i <;> ring

/-- **Similitudes are detected by the rational form.** The rational points of the quasi-split
unitary similitude group, the pairs `(g, c)` with `star(g)ᵀ Q g = c Q`, are the pairs multiplying
`(x, y) = tr_{F/ℚ} ⟨x, y⟩` by `c`. -/
theorem mem_similitudeGroupOf_iff_quasiSplitPairing {p : GL (Fin (n + n)) F × ℚˣ} :
    p ∈ similitudeGroupOf ℚ
        (((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) : F →+* F) (JAntidiag n F) ↔
      ∀ x y, quasiSplitPairing F n ((p.1 : Matrix _ _ F) *ᵥ x) ((p.1 : Matrix _ _ F) *ᵥ y) =
        (p.2 : ℚ) • quasiSplitPairing F n x y :=
  mem_similitudeGroupOf_iff_sesqTraceForm

/-! ### The lattice -/

/-- An element has integral trace against the inverse different exactly when it is integral. -/
private theorem forall_trace_inv_differentIdeal_iff {w : F} :
    (∀ z ∈ (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹,
      Algebra.trace ℚ F (star w * z) ∈ (1 : Submodule ℤ ℚ)) ↔
        w ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have h : star w ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ↔ w ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have (v : F) (hv : v ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
        star v ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hv
      exact (FractionalIdeal.mem_one_iff _).mpr ⟨star a, coe_star_ringOfIntegers a⟩
    exact ⟨fun hw ↦ by simpa using this _ hw, this w⟩
  rw [← h, coeIdeal_differentIdeal ℤ ℚ F, inv_inv]
  conv_rhs => rw [← FractionalIdeal.dual_dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
    FractionalIdeal.mem_dual (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]
  simp only [Submodule.mem_one, Algebra.traceForm_apply, RingHom.mem_range]

/-- An element has integral trace against `𝓞 F` exactly when it lies in the inverse different. -/
private theorem forall_trace_one_iff {w : F} :
    (∀ z ∈ (1 : FractionalIdeal (𝓞 F)⁰ F),
      Algebra.trace ℚ F (star w * z) ∈ (1 : Submodule ℤ ℚ)) ↔
        w ∈ (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  -- `star` is the restriction to `ℚ` of the automorphism `complexConj F`
  rw [← AlgEquiv.apply_mem_inv_coeIdeal_differentIdeal_iff (R := ℤ) (K := ℚ)
    ((complexConj F).restrictScalars ℚ), coeIdeal_differentIdeal ℤ ℚ F, inv_inv,
    FractionalIdeal.mem_dual one_ne_zero]
  simp only [Submodule.mem_one, Algebra.traceForm_apply, RingHom.mem_range]
  rfl

omit [IsCMField F] in
/-- A nonzero fractional ideal of `F` is a full `ℤ`-lattice. -/
private theorem isFullLattice_fractionalIdeal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ).IsFullLattice ℚ := by
  have h : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (basisOfFractionalIdeal F I)) := by
    ext x
    exact (mem_span_basisOfFractionalIdeal F).symm
  rw [h]
  infer_instance

variable (F n)

/-- The fractional ideals `𝓞 F` and `𝔡⁻¹` containing the coordinates of `(𝓞 F)^n ⊕ (𝔡⁻¹)^n`. -/
private def quasiSplitIdeal : Fin (n + n) → (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Fin.append (fun _ ↦ 1) (fun _ ↦ (Units.mk0 (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)
    (by simp [coeIdeal_differentIdeal ℤ ℚ F]))⁻¹)

/-- The `𝓞 F`-module `(𝓞 F)^n ⊕ (𝔡⁻¹)^n` in `F^(2n)`. -/
private def quasiSplitSubmodule : Submodule (𝓞 F) (Fin (n + n) → F) :=
  Submodule.pi Set.univ fun j ↦ ((quasiSplitIdeal F n j : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) F)

variable {F n}

omit [IsCMField F] in
private theorem mem_quasiSplitSubmodule_iff {x : Fin (n + n) → F} :
    x ∈ quasiSplitSubmodule F n ↔
      (∀ i : Fin n, x (i.castAdd n) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
        ∀ i : Fin n, x (i.rev.addNat n) ∈
          (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  simp only [quasiSplitSubmodule, Submodule.mem_pi, Set.mem_univ, true_imp_iff,
    FractionalIdeal.mem_coeToSubmodule]
  rw [forall_coord_iff (p := fun j ↦ x j ∈ (quasiSplitIdeal F n j : FractionalIdeal (𝓞 F)⁰ F))]
  simp [quasiSplitIdeal, ← Fin.natAdd_eq_addNat]

/-- Trace-integrality against `(𝓞 F)^n ⊕ (𝔡⁻¹)^n` is membership in `(𝓞 F)^n ⊕ (𝔡⁻¹)^n`. -/
private theorem forall_quasiSplitPairing_mem_iff {x : Fin (n + n) → F} :
    (∀ y ∈ quasiSplitSubmodule F n, quasiSplitPairing F n x y ∈ (1 : Submodule ℤ ℚ)) ↔
      x ∈ quasiSplitSubmodule F n := by
  rw [mem_quasiSplitSubmodule_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h₁, h₂⟩ y hy ↦ ?_⟩
  · refine forall_trace_inv_differentIdeal_iff.mp fun z hz ↦ ?_
    rw [← quasiSplitPairing_single_addNat]
    refine h _ fun j _ ↦ ?_
    rcases eq_or_ne j (i.rev.addNat n) with rfl | hj
    · simpa [quasiSplitIdeal, ← Fin.natAdd_eq_addNat] using hz
    · simp [Pi.single_eq_of_ne hj]
  · refine forall_trace_one_iff.mp fun z hz ↦ ?_
    rw [← neg_mem_iff, ← quasiSplitPairing_single_castAdd]
    refine h _ fun j _ ↦ ?_
    rcases eq_or_ne j (i.castAdd n) with rfl | hj
    · simpa [quasiSplitIdeal] using hz
    · simp [Pi.single_eq_of_ne hj]
  · rw [mem_quasiSplitSubmodule_iff] at hy
    rw [quasiSplitPairing_apply_star_left, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_sub]
    exact sub_mem (forall_trace_inv_differentIdeal_iff.mpr (h₁ i) _ (hy.2 i))
      (forall_trace_one_iff.mpr (h₂ i) _ (hy.1 i))

variable (F n)

/-- **The standard lattice `(𝓞 F)^n ⊕ (𝔡⁻¹)^n` of the quasi-split unitary similitude group**, as a
symplectic lattice in `F^(2n)` with an action of `𝓞 F` whose involution is complex conjugation.
Its pairing is the rational alternating form `(x, y) = tr_{F/ℚ} ⟨x, y⟩`
(`TauCeti.pairing_quasiSplitLattice`). -/
def quasiSplitLattice : SymplecticOLattice (𝓞 F) (Fin (n + n) → F) where
  toSubmodule := quasiSplitSubmodule F n
  isFullLattice := by
    have (j : Fin (n + n)) := isFullLattice_fractionalIdeal (quasiSplitIdeal F n j)
    exact Submodule.IsFullLattice.pi (A := ℚ) fun j ↦
      ((quasiSplitIdeal F n j : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  pairing := quasiSplitPairing F n
  isAlt := isAlt_quasiSplitPairing
  nondegenerate := nondegenerate_quasiSplitPairing
  integral _ hx := forall_quasiSplitPairing_mem_iff.mpr hx
  adjoint a x y := by
    -- the action of `𝓞 F` on `F^(2n)` is through its inclusion in `F`
    have h (b : 𝓞 F) (z : Fin (n + n) → F) : b • z = (b : F) • z := (algebraMap_smul F b z).symm
    rw [h, h, quasiSplitPairing_smul_left, coe_star_ringOfIntegers]

@[simp]
theorem pairing_quasiSplitLattice : (quasiSplitLattice F n).pairing = quasiSplitPairing F n :=
  (rfl)

variable {F n}

/-- A vector lies in `(𝓞 F)^n ⊕ (𝔡⁻¹)^n` when its first `n` coordinates are integral and its last
`n` coordinates lie in the inverse different. -/
@[simp]
theorem mem_quasiSplitLattice {x : Fin (n + n) → F} :
    x ∈ (quasiSplitLattice F n).toSubmodule ↔
      (∀ i : Fin n, x (i.castAdd n) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
        ∀ i : Fin n, x (i.addNat n) ∈
          (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
  mem_quasiSplitSubmodule_iff.trans <| and_congr_right fun _ ↦ by
    simpa using Fin.revPerm.forall_congr_left (p := fun i : Fin n ↦ x (i.rev.addNat n) ∈
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹)

/-- **The lattice `(𝓞 F)^n ⊕ (𝔡⁻¹)^n` is self-dual** for `(x, y) = tr_{F/ℚ} ⟨x, y⟩`. -/
@[simp]
theorem dual_quasiSplitLattice :
    (quasiSplitLattice F n).dual = (quasiSplitLattice F n).toSubmodule := by
  ext x
  exact (quasiSplitLattice F n).mem_dual.trans forall_quasiSplitPairing_mem_iff

/-- The self-dual lattice `(𝓞 F)^n ⊕ (𝔡⁻¹)^n` has dual index one. -/
theorem dualIndex_quasiSplitLattice : (quasiSplitLattice F n).dualIndex = 1 := by
  simp

/-! ### Unitary similitude data -/

variable (F n)

/-- A **unitary similitude datum** of size `n ≥ 1` over the CM field `F`: an `𝓞 F`-lattice in
`F^(2n)` which is its own dual for the rational alternating form `(x, y) = tr_{F/ℚ} ⟨x, y⟩` of the
antidiagonal skew-hermitian form. -/
structure UnitarySimilitudeDatum [NeZero n] extends
    SymplecticOLattice (𝓞 F) (Fin (n + n) → F) where
  /-- The pairing is the trace of the antidiagonal skew-hermitian form. -/
  pairing_eq : pairing = quasiSplitPairing F n
  /-- The lattice is its own dual. -/
  dual_eq : toSymplecticOLattice.dual = toSubmodule

namespace UnitarySimilitudeDatum

variable [NeZero n]

/-- The unitary similitude datum of the lattice `(𝓞 F)^n ⊕ (𝔡⁻¹)^n`. -/
def standard : UnitarySimilitudeDatum F n where
  toSymplecticOLattice := quasiSplitLattice F n
  pairing_eq := pairing_quasiSplitLattice F n
  dual_eq := dual_quasiSplitLattice

@[simp]
theorem toSymplecticOLattice_standard :
    (standard F n).toSymplecticOLattice = quasiSplitLattice F n :=
  (rfl)

instance instInhabited : Inhabited (UnitarySimilitudeDatum F n) := ⟨standard F n⟩

variable {F n} (D : UnitarySimilitudeDatum F n)

/-- A unitary similitude datum is determined by its lattice. -/
@[ext]
theorem ext {D E : UnitarySimilitudeDatum F n} (h : D.toSubmodule = E.toSubmodule) : D = E := by
  have := SymplecticOLattice.ext h (D.pairing_eq.trans E.pairing_eq.symm)
  cases D
  cases E
  simpa using this

/-- The lattice of a unitary similitude datum has dual index one. -/
@[simp]
theorem dualIndex_eq_one : D.dualIndex = 1 :=
  D.dualIndex_eq_one_iff.mpr D.dual_eq

/-- Every entry of the polarization type of a unitary similitude datum is one. -/
@[simp]
theorem polarizationType_eq_one (i : Fin (finrank ℤ D.lattice / 2)) : D.polarizationType i = 1 :=
  D.dualIndex_eq_one_iff_forall_polarizationType_eq_one.mp D.dualIndex_eq_one i

/-- The lattice of a unitary similitude datum has rank `2n [F : ℚ]` over `ℤ`. -/
theorem finrank_lattice : finrank ℤ D.lattice = 2 * n * finrank ℚ F := by
  rw [Submodule.IsFullLattice.finrank_eq ℚ D.lattice, finrank_pi_fintype]
  simp [two_mul]

variable (F n) in
omit [IsCMField F] [NeZero n] in
/-- The number `d = [F⁺ : ℚ] n²` attached to unitary similitude data of size `n` over `F`: the
complex dimension of the symmetric space, whose real dimension is `2d`. -/
def dimension : ℕ :=
  finrank ℚ (maximalRealSubfield F) * n ^ 2

omit [IsCMField F] [NeZero n] in
theorem dimension_def : dimension F n = finrank ℚ (maximalRealSubfield F) * n ^ 2 :=
  (rfl)

/-- The rank of the lattice and the dimension of the symmetric space determine each other:
`n · rank L = 4d`. -/
theorem mul_finrank_lattice : n * finrank ℤ D.lattice = 4 * dimension F n := by
  have : finrank ℚ F = finrank ℚ (maximalRealSubfield F) * 2 := by
    rw [← finrank_mul_finrank ℚ (maximalRealSubfield F) F,
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield F) F]
  rw [finrank_lattice, this, dimension]
  ring

end UnitarySimilitudeDatum

end TauCeti
