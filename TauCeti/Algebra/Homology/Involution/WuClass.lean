/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
public import TauCeti.Algebra.Homology.Involution.Pairing.Basic
public import TauCeti.Algebra.Module.Involution.Tate
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The Wu class of a symmetric structure

Let `J` be a module with involution on `M` over a ring `R`, and `K` a chain complex of left
`R`-modules. An `n`-cycle `φ` of the homotopy fixed points `Hom_R(K, DK)^{hC₂}`
(`TauCeti.ModuleWithInvolution.symmetricPairingComplex`) is a family of pairings `φ_s` of degree
`n + s`, where `φ_{s + 1}` is a homotopy between `φ_s` and its transpose up to sign. For a cycle `y`
of `K` of degree `-n`, the value `φ_n(y, y)` is a symmetric element of `M`. Its class modulo the
norms `a + J a` depends only on the homology classes of `φ` and `y`, and defines the **Wu class**

`v₀(q) : H_(-n)(K) → H_T⁰(C₂; M)`, `[y] ↦ [φ_n(y, y)]`,

of `q = [φ]` (`TauCeti.ModuleWithInvolution.wuClass`). It is additive in `q`, and it is `R`-linear
for the Tate-diagonal action of `R` on `H_T⁰(C₂; M)`
(`TauCeti.ModuleWithInvolution.TateZero`).

For the dual `K = DC` of a complex `C` the source is `Hⁿ(C) = H_(-n)(DC)`, and `q` is a class of
`Hom_R(DC, DDC)^{hC₂}`. When the bidual map of `C` is an isomorphism, this is Ranicki's Wu class of
an `n`-dimensional symmetric structure on `C`. The structure is *even* when it vanishes.

In dimension `0` the Wu class of a symmetric form `b` is its diagonal `x ↦ [b(x, x)]`, so it
vanishes exactly when every `b(x, x)` is a norm. In positive dimension it depends on the higher
coherence `φ_n`: it vanishes on every class given by a strictly symmetric pairing.

For forms with values in a commutative ring, the diagonal modulo `2` and its relation to even forms
are studied in `TauCeti.LinearAlgebra.BilinearForm.Tate.Symm`.

## Main definitions

* `TauCeti.ModuleWithInvolution.wuClass`: the Wu class of a class in the homology of
  `Hom_R(K, DK)^{hC₂}`.
* `TauCeti.ModuleWithInvolution.strictSymmetricClass`: the class given by a closed pairing which is
  equal to its transpose.
* `TauCeti.ModuleWithInvolution.symmetricFormClass`,
  `TauCeti.ModuleWithInvolution.singleFormClass`: the zero-dimensional classes given by a symmetric
  form on `K_0`, and by a symmetric form on a module placed in degree `0`.
* `TauCeti.ModuleWithInvolution.singleFormClassEquiv`: the group of symmetric forms on a module `P`
  is the group of zero-dimensional symmetric classes on `P` placed in degree `0`.

## Main results

* `TauCeti.ModuleWithInvolution.wuClass_homologyπ_homologyπ`: the Wu class on cycles.
* `TauCeti.ModuleWithInvolution.wuClass_homologyMap_symmetricPairingComplexMap`: naturality in `K`.
* `TauCeti.ModuleWithInvolution.wuClass_succ_strictSymmetricClass_eq_zero`: the Wu class of a
  strictly symmetric pairing of positive dimension vanishes.
* `TauCeti.ModuleWithInvolution.wuClass_singleFormClass` and
  `TauCeti.ModuleWithInvolution.wuClass_singleFormClass_eq_zero_iff`: the Wu class of a form on a
  module, and its vanishing.
* `TauCeti.ModuleWithInvolution.exists_symmetricFormClass_eq` and
  `TauCeti.ModuleWithInvolution.symmetricFormClass_inj`: on a complex which vanishes in negative
  degrees, the symmetric classes of degree `0` are those of the symmetric forms on `K_0` which
  vanish on boundaries, each given by a unique form.
* `TauCeti.ModuleWithInvolution.exists_symmetricFormClass_eq_homologyπ`: the form giving the class
  of a cycle `φ` is its component `φ₀`.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1 (Wu classes) and §3 (even symmetric complexes).
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19 and the proof of Theorem 1.2.22.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} {K K' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- The total sign of the transposition in the differential of `Hom_R(K, DK)^{hC₂}`, on a pair of
elements of the same degree. -/
private lemma neg_one_pow_succ_smul_negOnePow_mul_self (p : ℤ) (s : ℕ) (m : M) :
    (-1 : ℤ) ^ (s + 1) • (p * p).negOnePow • m = (p + s + 1).negOnePow • m := by
  rw [← Int.coe_negOnePow_natCast, Units.smul_def, Units.smul_def, smul_smul,
    ← Units.val_mul, Int.negOnePow_mul_self, ← Int.negOnePow_add]
  rw [show ((s + 1 : ℕ) : ℤ) + p = p + s + 1 by push_cast; ring]

/-- The coefficients of the differential of a cycle of `Hom_R(K, DK)^{hC₂}` vanish. -/
private lemma coeff_d_apply_eq_zero {n m : ℤ} {φ : (J.symmetricPairingComplex K).X n}
    (hφ : ((J.symmetricPairingComplex K).d n m).hom φ = 0) (s : ℕ) {p q : ℤ}
    (h : p + q + (m + s) = 0) (x : K.X p) (y : K.X q) :
    (J.symmetricPairingCoeff K m s).hom (((J.symmetricPairingComplex K).d n m).hom φ)
      p q ⟨h⟩ x y = 0 := by
  rw [hφ, map_zero, pairingComplex_X_zero_apply, LinearMap.zero_apply, zero_apply]

/-- On cycles `x`, `y` of degree `p`, a coefficient `φ_s` of a cycle `φ` of `Hom_R(K, DK)^{hC₂}` is
symmetric when `p + s` is even: `φ_s(x, y) = J (φ_s(y, x))`. -/
private lemma coeff_apply_eq_apply_coeff_swap {n : ℤ} {s : ℕ} {p : ℤ}
    {φ : (J.symmetricPairingComplex K).X n}
    (hφ : ((J.symmetricPairingComplex K).d n (n - 1)).hom φ = 0) (h : p + p + (n + s) = 0)
    (hs : Even (p + s)) {x y : K.X p} (hx : (K.d p (p - 1)).hom x = 0)
    (hy : (K.d p (p - 1)).hom y = 0) :
    (J.symmetricPairingCoeff K n s).hom φ p p ⟨h⟩ x y =
      J ((J.symmetricPairingCoeff K n s).hom φ p p ⟨h⟩ y x) := by
  have key := symmetricPairingComplex_d_coeff_succ_apply (show n - 1 + 1 = n by omega) s φ
    (p' := p - 1) (q' := p - 1) (by push_cast; omega) (by push_cast; omega)
    (by push_cast; omega) x y
  rw [coeff_d_apply_eq_zero hφ, hx, hy, neg_one_pow_succ_smul_negOnePow_mul_self,
    Int.negOnePow_odd _ hs.add_one, Int.negOnePow_even (n + s) ⟨-p, by omega⟩] at key
  simpa [Units.smul_def, add_neg_eq_zero] using key.symm

/-- On a cycle `x` of degree `p`, the coefficient in position `s` of a boundary of
`Hom_R(K, DK)^{hC₂}` is a norm when `p + s` is even. -/
private lemma exists_add_apply_eq_coeff_d {n m : ℤ} (hnm : m + 1 = n) {s : ℕ} {p : ℤ}
    (ψ : (J.symmetricPairingComplex K).X n) (h : p + p + (m + s) = 0) (hs : Even (p + s))
    {x : K.X p} (hx : (K.d p (p - 1)).hom x = 0) :
    ∃ a, a + J a = (J.symmetricPairingCoeff K m s).hom
      (((J.symmetricPairingComplex K).d n m).hom ψ) p p ⟨h⟩ x x := by
  rcases s with _ | s
  · refine ⟨0, ?_⟩
    rw [symmetricPairingComplex_d_coeff_zero_apply ψ (p' := p - 1) (q' := p - 1) h (by omega)
      (by omega), hx]
    simp
  · push_cast at h
    have hs' : Even (p + s + 1) := by simpa [add_assoc] using hs
    refine ⟨(J.symmetricPairingCoeff K n s).hom ψ p p ⟨by omega⟩ x x, ?_⟩
    rw [symmetricPairingComplex_d_coeff_succ_apply hnm s ψ (p' := p - 1) (q' := p - 1)
      (by push_cast; omega) (by push_cast; omega) (by push_cast; omega), hx,
      neg_one_pow_succ_smul_negOnePow_mul_self, Int.negOnePow_even _ hs',
      Int.negOnePow_even (n + s) ⟨-p, by omega⟩]
    simp

/-- The equation `d φ = 0` in position `s + 1` for a cycle `φ` of `Hom_R(K, DK)^{hC₂}`, evaluated at
`(z, d z)`. -/
private lemma coeff_succ_d_apply_d_apply {n : ℤ} {s : ℕ} {p r : ℤ} (hr : p + 1 = r)
    {φ : (J.symmetricPairingComplex K).X n}
    (hφ : ((J.symmetricPairingComplex K).d n (n - 1)).hom φ = 0)
    (h : p + p + (n + (s + 1 : ℕ)) = 0) (z : K.X r) :
    (J.symmetricPairingCoeff K n (s + 1)).hom φ p p ⟨h⟩ ((K.d r p).hom z) ((K.d r p).hom z) =
      -((J.symmetricPairingCoeff K n s).hom φ r p ⟨by push_cast at h; omega⟩ z ((K.d r p).hom z) +
        (-1 : ℤ) ^ (s + 1) •
          J ((J.symmetricPairingCoeff K n s).hom φ p r ⟨by push_cast at h; omega⟩
            ((K.d r p).hom z) z)) := by
  push_cast at h
  have key := symmetricPairingComplex_d_coeff_succ_apply (show n - 1 + 1 = n by omega) s φ
    (p' := p) (q' := p - 1) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
    z ((K.d r p).hom z)
  rw [coeff_d_apply_eq_zero hφ, K.d_comp_d_apply, Int.negOnePow_odd (r + p) ⟨p, by omega⟩,
    Int.negOnePow_odd (n + s) ⟨-p - 1, by omega⟩,
    Int.negOnePow_even (r * p) (by rw [← hr, mul_comm]; exact Int.even_mul_succ_self p)] at key
  simp only [map_zero, smul_zero, zero_add, Units.neg_smul, one_smul] at key
  linear_combination (norm := module) key

/-- The equation `d φ = 0` in position `s` for a cycle `φ` of `Hom_R(K, DK)^{hC₂}`, evaluated at
`(z, z)`, in the parity where the transposition contributes a norm. -/
private lemma exists_coeff_d_apply_add_eq_zero {n : ℤ} {s : ℕ} {p r : ℤ} (hr : p + 1 = r)
    {φ : (J.symmetricPairingComplex K).X n}
    (hφ : ((J.symmetricPairingComplex K).d n (n - 1)).hom φ = 0) (h : p + r + (n + s) = 0)
    (hs : Even (r + s)) (z : K.X r) :
    ∃ a, (-1 : ℤ) ^ s •
        (J.symmetricPairingCoeff K n s).hom φ r p ⟨by omega⟩ z ((K.d r p).hom z) +
      (J.symmetricPairingCoeff K n s).hom φ p r ⟨h⟩ ((K.d r p).hom z) z + (a + J a) = 0 := by
  have hrs : (r.negOnePow : ℤ) = (-1 : ℤ) ^ s := by
    rw [← Int.coe_negOnePow_natCast, Units.val_inj, Int.negOnePow_eq_iff]
    simpa [Int.even_sub, Int.even_add] using hs
  rcases s with _ | s
  · have key := symmetricPairingComplex_d_coeff_zero_apply φ (m := n - 1) (p' := p) (q' := p)
      (by push_cast at h ⊢; omega) (by push_cast at h ⊢; omega) h z z
    rw [coeff_d_apply_eq_zero hφ, Int.negOnePow_even (r + r) ⟨r, rfl⟩, Units.smul_def, hrs] at key
    exact ⟨0, by simpa using key.symm⟩
  · push_cast at h hs
    have key := symmetricPairingComplex_d_coeff_succ_apply (show n - 1 + 1 = n by omega) s φ
      (p' := p) (q' := p) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega) z z
    rw [coeff_d_apply_eq_zero hφ, Int.negOnePow_even (r + r) ⟨r, rfl⟩, Units.smul_def, hrs,
      neg_one_pow_succ_smul_negOnePow_mul_self,
      Int.negOnePow_even (r + s + 1) (by rwa [add_assoc]),
      Int.negOnePow_even (n + s) ⟨-p - 1, by omega⟩] at key
    simp only [one_smul] at key
    exact ⟨_, key.symm⟩

/-- On a boundary `d z`, a coefficient `φ_s` of a cycle `φ` of `Hom_R(K, DK)^{hC₂}` is a norm when
`p + s` is even, for `p` the degree of `d z`. -/
private lemma exists_add_apply_eq_coeff_d_apply {n : ℤ} {s : ℕ} {p r : ℤ} (hr : p + 1 = r)
    {φ : (J.symmetricPairingComplex K).X n}
    (hφ : ((J.symmetricPairingComplex K).d n (n - 1)).hom φ = 0) (h : p + p + (n + s) = 0)
    (hs : Even (p + s)) (z : K.X r) :
    ∃ a, a + J a = (J.symmetricPairingCoeff K n s).hom φ p p ⟨h⟩
      ((K.d r p).hom z) ((K.d r p).hom z) := by
  rcases s with _ | s
  · -- In position `0` the value is that of `d φ₀ = 0` at `(z, d z)`, up to sign.
    have key := symmetricPairingComplex_d_coeff_zero_apply φ (m := n - 1) (p' := p) (q' := p - 1)
      (by push_cast at h ⊢; omega) (by push_cast at h ⊢; omega) h z ((K.d r p).hom z)
    rw [coeff_d_apply_eq_zero hφ, K.d_comp_d_apply,
      Int.negOnePow_odd (r + p) ⟨p, by omega⟩] at key
    exact ⟨0, by simpa [eq_comm (a := (0 : M))] using key⟩
  · obtain ⟨a, ha⟩ := exists_coeff_d_apply_add_eq_zero (s := s) hr hφ
      (by push_cast at h; omega) (by push_cast at hs; convert hs using 1; omega) z
    rw [coeff_succ_d_apply_d_apply hr hφ h]
    generalize (J.symmetricPairingCoeff K n s).hom φ r p _ z ((K.d r p).hom z) = u at ha ⊢
    generalize (J.symmetricPairingCoeff K n s).hom φ p r _ ((K.d r p).hom z) z = v at ha ⊢
    -- Now `v = -(-1)ˢ u - (a + J a)`, and the value is `-(u - (-1)ˢ J v)`.
    obtain rfl : v = -((-1 : ℤ) ^ s • u) - (a + J a) := by
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← ha]; abel
    refine ⟨-u - (-1 : ℤ) ^ s • a, ?_⟩
    rcases neg_one_pow_eq_or ℤ s with h | h <;>
    · simp only [pow_succ, h, map_sub, map_neg, map_add, apply_apply, one_smul,
        neg_smul, mul_neg, mul_one, neg_neg]
      abel

/-! ### The Wu class -/

section WuClass

variable (n : ℕ) {m p : ℤ} (hm : (n : ℤ) = m) (hp : p + m = 0)

include hm hp in
/-- The diagonal value `φ_n(y, y)` of an `n`-cycle `φ` of `Hom_R(K, DK)^{hC₂}` on a cycle `y` of
degree `-n` is a symmetric element of the coefficient. -/
theorem apply_symmetricPairingCoeff_iCycles_self (φ : (J.symmetricPairingComplex K).cycles m)
    (y : K.cycles p) :
    J ((J.symmetricPairingCoeff K m n).hom (((J.symmetricPairingComplex K).iCycles m).hom φ)
        p p ⟨by omega⟩ (K.iCycles p y) (K.iCycles p y)) =
      (J.symmetricPairingCoeff K m n).hom (((J.symmetricPairingComplex K).iCycles m).hom φ)
        p p ⟨by omega⟩ (K.iCycles p y) (K.iCycles p y) :=
  (coeff_apply_eq_apply_coeff_swap (addCommGrpCat_d_iCycles_apply _ _ _ φ) _ ⟨0, by omega⟩
    (K.moduleCat_d_iCycles_apply _ _ y) (K.moduleCat_d_iCycles_apply _ _ y)).symm

/-- The map `y ↦ [φ_n(y, y)]` on the cycles of `K` of degree `-n`. -/
private def wuCycles (φ : (J.symmetricPairingComplex K).cycles m) :
    K.cycles p →ₗ[R] J.TateZero where
  toFun y := .mk J _ (apply_symmetricPairingCoeff_iCycles_self n hm hp φ y)
  map_add' x y := by
    rw [← TateZero.mk_add, TateZero.mk_eq_mk_iff]
    refine ⟨(J.symmetricPairingCoeff K m n).hom (((J.symmetricPairingComplex K).iCycles m).hom φ)
        p p ⟨by omega⟩ (K.iCycles p y) (K.iCycles p x), ?_⟩
    rw [← coeff_apply_eq_apply_coeff_swap (addCommGrpCat_d_iCycles_apply _ _ _ φ) _
      ⟨0, by omega⟩ (K.moduleCat_d_iCycles_apply _ _ x) (K.moduleCat_d_iCycles_apply _ _ y)]
    simp only [map_add, add_apply]
    abel
  map_smul' r y := by
    rw [RingHom.id_apply, TateZero.smul_mk]
    congr 1
    simp only [map_smul, FormDual.smul_apply]

private lemma wuCycles_apply (φ : (J.symmetricPairingComplex K).cycles m) (y : K.cycles p) :
    wuCycles n hm hp φ y = .mk J _ (apply_symmetricPairingCoeff_iCycles_self n hm hp φ y) :=
  rfl

/-- The map `y ↦ [φ_n(y, y)]` vanishes on boundaries. -/
private lemma wuCycles_toCycles (φ : (J.symmetricPairingComplex K).cycles m) (z : K.X (p + 1)) :
    wuCycles n hm hp φ (K.toCycles (p + 1) p z) = 0 := by
  rw [wuCycles_apply, TateZero.mk_eq_zero_iff, K.moduleCat_iCycles_toCycles_apply]
  exact exists_add_apply_eq_coeff_d_apply rfl (addCommGrpCat_d_iCycles_apply _ _ _ φ) _
    ⟨0, by omega⟩ z

/-- The Wu class of a cycle of `Hom_R(K, DK)^{hC₂}`. -/
private def wuOfCycle (φ : (J.symmetricPairingComplex K).cycles m) :
    K.homology p →ₗ[R] J.TateZero :=
  ((K.homologyIsCokernel (p + 1) p (by simp)).desc
    (CokernelCofork.ofπ (Z := ModuleCat.of R J.TateZero) (ModuleCat.ofHom (wuCycles n hm hp φ))
      (ModuleCat.hom_ext (LinearMap.ext (wuCycles_toCycles n hm hp φ))))).hom

private lemma wuOfCycle_homologyπ (φ : (J.symmetricPairingComplex K).cycles m)
    (y : K.cycles p) : wuOfCycle n hm hp φ (K.homologyπ p y) = wuCycles n hm hp φ y :=
  ConcreteCategory.congr_hom
    (Cofork.IsColimit.π_desc (K.homologyIsCokernel (p + 1) p (by simp))) y

private lemma wuOfCycle_add (φ ψ : (J.symmetricPairingComplex K).cycles m) :
    wuOfCycle n hm hp (φ + ψ) = wuOfCycle n hm hp φ + wuOfCycle n hm hp ψ :=
  moduleCat_linearMap_ext_homologyπ fun y ↦ by
    simp [wuOfCycle_homologyπ, wuCycles_apply, ← TateZero.mk_add]

/-- The Wu class of a boundary vanishes. -/
private lemma wuOfCycle_toCycles (ψ : (J.symmetricPairingComplex K).X (m + 1)) :
    wuOfCycle n hm hp (((J.symmetricPairingComplex K).toCycles (m + 1) m).hom ψ) = 0 :=
  moduleCat_linearMap_ext_homologyπ fun y ↦ by
    rw [wuOfCycle_homologyπ, LinearMap.zero_apply, wuCycles_apply, TateZero.mk_eq_zero_iff,
      addCommGrpCat_iCycles_toCycles_apply]
    exact exists_add_apply_eq_coeff_d rfl ψ _ ⟨0, by omega⟩ (K.moduleCat_d_iCycles_apply _ _ y)

variable (J K) in
/-- The **Wu class** `v₀(q) : H_(-n)(K) → H_T⁰(C₂; M)` of a class `q` in degree `n` of the homology
of `Hom_R(K, DK)^{hC₂}`. If `q` is the class of a cycle `φ` with coefficients `φ_s`, it sends the
class of a cycle `y` of `K` to the class of the symmetric element `φ_n(y, y)`. It is linear for the
Tate-diagonal action of `R` on `H_T⁰(C₂; M)`, and additive in `q`.

For the dual complex `K = DC` its source is `Hⁿ(C) = H_(-n)(DC)`. The degrees are passed as integers
`m` and `p` with proofs of `n = m` and `p + m = 0`. -/
def wuClass : (J.symmetricPairingComplex K).homology m →+ (K.homology p →ₗ[R] J.TateZero) :=
  (((J.symmetricPairingComplex K).homologyIsCokernel (m + 1) m (by simp)).desc
    (CokernelCofork.ofπ (Z := AddCommGrpCat.of (K.homology p →ₗ[R] J.TateZero))
      (AddCommGrpCat.ofHom (AddMonoidHom.mk' (wuOfCycle n hm hp) (wuOfCycle_add n hm hp)))
      (AddCommGrpCat.hom_ext (AddMonoidHom.ext (wuOfCycle_toCycles n hm hp))))).hom

private lemma wuClass_homologyπ (φ : (J.symmetricPairingComplex K).cycles m) :
    J.wuClass K n hm hp (((J.symmetricPairingComplex K).homologyπ m).hom φ) =
      wuOfCycle n hm hp φ :=
  ConcreteCategory.congr_hom (Cofork.IsColimit.π_desc
    ((J.symmetricPairingComplex K).homologyIsCokernel (m + 1) m (by simp))) φ

/-- **The Wu class on cycles.** The Wu class of the class of `φ` sends the class of `y` to the class
of the symmetric element `φ_n(y, y)`. -/
@[simp]
theorem wuClass_homologyπ_homologyπ (φ : (J.symmetricPairingComplex K).cycles m)
    (y : K.cycles p) :
    J.wuClass K n hm hp (((J.symmetricPairingComplex K).homologyπ m).hom φ) (K.homologyπ p y) =
      .mk J _ (apply_symmetricPairingCoeff_iCycles_self n hm hp φ y) := by
  rw [wuClass_homologyπ, wuOfCycle_homologyπ, wuCycles_apply]

/-- **Naturality of the Wu class.** For a chain map `f : K' ⟶ K`, the Wu class of the pullback of
`q` along `f` is the Wu class of `q` composed with the map induced by `f` on homology. -/
theorem wuClass_homologyMap_symmetricPairingComplexMap (f : K' ⟶ K)
    (q : (J.symmetricPairingComplex K).homology m) :
    J.wuClass K' n hm hp ((homologyMap (J.symmetricPairingComplexMap f) m).hom q) =
      J.wuClass K n hm hp q ∘ₗ (homologyMap f p).hom := by
  obtain ⟨φ, rfl⟩ := addCommGrpCat_homologyπ_surjective _ _ q
  refine moduleCat_linearMap_ext_homologyπ fun y ↦ ?_
  rw [LinearMap.comp_apply, addCommGrpCat_homologyMap_homologyπ_apply,
    moduleCat_homologyMap_homologyπ, wuClass_homologyπ_homologyπ, wuClass_homologyπ_homologyπ]
  congr 1
  rw [addCommGrpCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply,
    symmetricPairingComplexMap_f_coeff_apply]

/-- Pulling back along a chain map which is surjective on `H_(-n)`, for instance a
quasi-isomorphism, preserves and reflects the vanishing of the Wu class. -/
theorem wuClass_homologyMap_symmetricPairingComplexMap_eq_zero_iff (f : K' ⟶ K)
    [Epi (homologyMap f p)] (q : (J.symmetricPairingComplex K).homology m) :
    J.wuClass K' n hm hp ((homologyMap (J.symmetricPairingComplexMap f) m).hom q) = 0 ↔
      J.wuClass K n hm hp q = 0 := by
  rw [wuClass_homologyMap_symmetricPairingComplexMap, ← LinearMap.zero_comp (homologyMap f p).hom,
    LinearMap.cancel_right ((ModuleCat.epi_iff_surjective _).1 inferInstance)]

end WuClass

/-! ### Strictly symmetric classes -/

section Strict

variable {m p : ℤ} (hp : p + m = 0) (b : (J.pairingComplex K K).X m)
  (hb : ((J.pairingTranspose K K).f m).hom b = b)
  (hd : ((J.pairingComplex K K).d m (m - 1)).hom b = 0)

/-- The class in `H_m(Hom_R(K, DK)^{hC₂})` of a closed symmetric pairing `b` of degree `m`: the
class of the cycle with coefficients `φ₀ = b` and `φ_s = 0` for `s > 0`. -/
def strictSymmetricClass : (J.symmetricPairingComplex K).homology m :=
  ((J.symmetricPairingComplex K).homologyπ m).hom <|
    (J.symmetricPairingComplex K).addCommGrpCatCyclesMk
      (((J.pairingComplex K K).homotopyFixedPointsι (J.pairingTranspose K K)
        (J.pairingTranspose_comp_pairingTranspose K K) m).hom b) (m - 1) (by simp) <| by
      rw [← AddCommGrpCat.comp_apply, ChainComplex.homotopyFixedPointsι_d (sub_add_cancel m 1)]
      simp [Units.smul_def, hb, hd]

/-- The class of a closed symmetric pairing `b` is the class of the cycle `(b, 0, 0, …)`. The
hypothesis `h` always holds; it is needed to state the equation. -/
theorem strictSymmetricClass_def
    (h : ((J.symmetricPairingComplex K).d m (m - 1)).hom
      (((J.pairingComplex K K).homotopyFixedPointsι (J.pairingTranspose K K)
        (J.pairingTranspose_comp_pairingTranspose K K) m).hom b) = 0) :
    strictSymmetricClass b hb hd =
      ((J.symmetricPairingComplex K).homologyπ m).hom
        ((J.symmetricPairingComplex K).addCommGrpCatCyclesMk _ (m - 1) (by simp) h) :=
  (rfl)

/-- The underlying pairing of the class of a closed symmetric pairing `b` is the class of `b`. -/
@[simp]
theorem symmetricPairingHomologyForget_strictSymmetricClass :
    J.symmetricPairingHomologyForget K m (strictSymmetricClass b hb hd) =
      ((J.pairingComplex K K).homologyπ m).hom
        ((J.pairingComplex K K).addCommGrpCatCyclesMk b (m - 1) (by simp) hd) := by
  rw [strictSymmetricClass, symmetricPairingHomologyForget_def,
    homologyMap_homologyπ_addCommGrpCatCyclesMk]
  congr 2
  rw [← AddCommGrpCat.comp_apply, ChainComplex.homotopyFixedPointsι_homotopyFixedPointsπ_f,
    AddCommGrpCat.id_apply]

/-- The class of a sum of closed symmetric pairings is the sum of their classes. -/
theorem strictSymmetricClass_add (b' : (J.pairingComplex K K).X m)
    (hb' : ((J.pairingTranspose K K).f m).hom b' = b')
    (hd' : ((J.pairingComplex K K).d m (m - 1)).hom b' = 0) :
    strictSymmetricClass (b + b') (by rw [map_add, hb, hb']) (by rw [map_add, hd, hd', add_zero]) =
      strictSymmetricClass b hb hd + strictSymmetricClass b' hb' hd' := by
  rw [strictSymmetricClass, strictSymmetricClass, strictSymmetricClass, ← map_add]
  congr 1
  exact addCommGrpCat_iCycles_injective _ _ (by simp)

/-- The pullback of the class of a closed symmetric pairing `b` along a chain map is the class of
the pullback of `b`. The hypotheses `hb'` and `hd'` always hold; they are needed to state the
equation. -/
theorem homologyMap_symmetricPairingComplexMap_strictSymmetricClass (φ : K' ⟶ K)
    (hb' : ((J.pairingTranspose K' K').f m).hom (((J.pairingComplexMap φ φ).f m).hom b) =
      ((J.pairingComplexMap φ φ).f m).hom b)
    (hd' : ((J.pairingComplex K' K').d m (m - 1)).hom (((J.pairingComplexMap φ φ).f m).hom b) = 0) :
    (homologyMap (J.symmetricPairingComplexMap φ) m).hom (strictSymmetricClass b hb hd) =
      strictSymmetricClass _ hb' hd' := by
  rw [strictSymmetricClass, homologyMap_homologyπ_addCommGrpCatCyclesMk, strictSymmetricClass]
  congr 1
  apply addCommGrpCat_iCycles_injective
  rw [iCycles_addCommGrpCatCyclesMk, iCycles_addCommGrpCatCyclesMk, ← AddCommGrpCat.comp_apply,
    symmetricPairingComplexMap_def, ChainComplex.homotopyFixedPointsι_homotopyFixedPointsMap_f,
    AddCommGrpCat.comp_apply]

/-- In dimension `0` the Wu class of a closed symmetric pairing `b` is its diagonal,
`[y] ↦ [b(y, y)]`. -/
theorem wuClass_zero_strictSymmetricClass_homologyπ (hm : ((0 : ℕ) : ℤ) = m) (y : K.cycles p)
    (h : J (b p p ⟨by omega⟩ (K.iCycles p y) (K.iCycles p y)) =
      b p p ⟨by omega⟩ (K.iCycles p y) (K.iCycles p y)) :
    J.wuClass K 0 hm hp (strictSymmetricClass b hb hd) (K.homologyπ p y) = .mk J _ h := by
  rw [strictSymmetricClass, wuClass_homologyπ_homologyπ]
  congr 1
  rw [iCycles_addCommGrpCatCyclesMk, ← AddCommGrpCat.comp_apply,
    ChainComplex.homotopyFixedPointsι_coeff_zero, pairingComplex_XIsoOfEq_hom_apply]

/-- In positive dimension the Wu class of a closed symmetric pairing vanishes: the Wu class
only sees the higher coherences of a symmetric class. -/
theorem wuClass_succ_strictSymmetricClass_eq_zero (n : ℕ) (hm : ((n + 1 : ℕ) : ℤ) = m) :
    J.wuClass K (n + 1) hm hp (strictSymmetricClass b hb hd) = 0 :=
  moduleCat_linearMap_ext_homologyπ fun y ↦ by
    rw [strictSymmetricClass, wuClass_homologyπ_homologyπ, LinearMap.zero_apply,
      TateZero.mk_eq_zero_iff]
    refine ⟨0, ?_⟩
    rw [iCycles_addCommGrpCatCyclesMk, ← AddCommGrpCat.comp_apply,
      ChainComplex.homotopyFixedPointsι_coeff_succ, AddCommGrpCat.zero_apply,
      pairingComplex_X_zero_apply, LinearMap.zero_apply, zero_apply, map_zero, add_zero]

end Strict

/-! ### Symmetric forms in degree zero -/

section Form

variable (b : K.X 0 →ₗ[R] J.FormDual (K.X 0)) (hb : J.formTranspose b = b)
  (hd : ∀ x y, b ((K.d 1 0).hom x) y = 0)

/-- The class in `H_0(Hom_R(K, DK)^{hC₂})` of a symmetric form `b` on `K_0` which vanishes on
boundaries. For a module `P` placed in degree `0`, this is the zero-dimensional symmetric class
given by a symmetric `M`-valued form on `P`. -/
def symmetricFormClass : (J.symmetricPairingComplex K).homology 0 :=
  strictSymmetricClass (J.formPairing K K b) (by rw [pairingTranspose_formPairing, hb])
    (d_formPairing_eq_zero b hd (fun x y ↦ by
      rw [← hb, formTranspose_apply, hd, map_zero]) _)

/-- The class of a symmetric form `b` is the class of the closed symmetric pairing given by `b` in
degrees `(0, 0)`. The hypotheses `hb'` and `hd'` always hold; they are needed to state the
equation. -/
theorem symmetricFormClass_def
    (hb' : ((J.pairingTranspose K K).f 0).hom (J.formPairing K K b) = J.formPairing K K b)
    (hd' : ((J.pairingComplex K K).d 0 (0 - 1)).hom (J.formPairing K K b) = 0) :
    symmetricFormClass b hb hd = strictSymmetricClass (J.formPairing K K b) hb' hd' :=
  (rfl)

/-- The class of a sum of symmetric forms is the sum of their classes. -/
theorem symmetricFormClass_add (b' : K.X 0 →ₗ[R] J.FormDual (K.X 0)) (hb' : J.formTranspose b' = b')
    (hd' : ∀ x y, b' ((K.d 1 0).hom x) y = 0) :
    symmetricFormClass (b + b') (by rw [map_add, hb, hb']) (by simp [hd, hd']) =
      symmetricFormClass b hb hd + symmetricFormClass b' hb' hd' := by
  simp only [symmetricFormClass, formPairing_add]
  exact strictSymmetricClass_add ..

/-- The pullback of the class of a symmetric form `b` along a chain map `φ` is the class of the
pullback of `b` along the component of `φ` in degree `0`. -/
@[simp]
theorem homologyMap_symmetricPairingComplexMap_symmetricFormClass (φ : K' ⟶ K) :
    (homologyMap (J.symmetricPairingComplexMap φ) 0).hom (symmetricFormClass b hb hd) =
      symmetricFormClass (J.formDualMap (φ.f 0).hom ∘ₗ b ∘ₗ (φ.f 0).hom)
        (by rw [formTranspose_formDualMap_comp_comp, hb])
        (fun x y ↦ by
          simp only [LinearMap.comp_apply, formDualMap_apply]
          rw [← ModuleCat.comp_apply, ← φ.comm, ModuleCat.comp_apply]
          exact hd _ _) := by
  have h := J.pairingComplexMap_formPairing φ φ b
  rw [symmetricFormClass, homologyMap_symmetricPairingComplexMap_strictSymmetricClass]
  · simp only [h, symmetricFormClass]
  · rw [h, pairingTranspose_formPairing, formTranspose_formDualMap_comp_comp, hb]
  · rw [← AddCommGrpCat.comp_apply, (J.pairingComplexMap φ φ).comm, AddCommGrpCat.comp_apply,
      d_formPairing_eq_zero b hd (fun x y ↦ by rw [← hb, formTranspose_apply, hd, map_zero]),
      map_zero]

omit b hb hd in
/-- On a complex which vanishes in negative degrees, the components of a pairing of nonnegative
degree vanish outside degrees `(0, 0)`. -/
private lemma pairing_apply_eq_zero_of_ne (hK : ∀ i < 0, IsZero (K.X i)) {n : ℤ} (hn : 0 ≤ n)
    (f : (J.pairingComplex K K).X n) {p q : ℤ} (h : p + q + n = 0) (hpq : p ≠ 0 ∨ q ≠ 0)
    (x : K.X p) (y : K.X q) : f p q ⟨h⟩ x y = 0 := by
  rcases lt_or_ge p 0 with hp | hp
  · have := ModuleCat.subsingleton_of_isZero (hK p hp)
    rw [Subsingleton.elim x 0, map_zero, zero_apply]
  · have := ModuleCat.subsingleton_of_isZero (hK q (by omega))
    rw [Subsingleton.elim y 0, map_zero]

/-- On a complex which vanishes in negative degrees, a symmetric form is determined by its class. -/
theorem symmetricFormClass_inj (hK : ∀ i < 0, IsZero (K.X i))
    {b' : K.X 0 →ₗ[R] J.FormDual (K.X 0)} {hb' : J.formTranspose b' = b'}
    {hd' : ∀ x y, b' ((K.d 1 0).hom x) y = 0} :
    symmetricFormClass b hb hd = symmetricFormClass b' hb' hd' ↔ b = b' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h' := congrArg (J.symmetricPairingHomologyForget K 0) h
  rw [symmetricFormClass, symmetricFormClass, symmetricPairingHomologyForget_strictSymmetricClass,
    symmetricPairingHomologyForget_strictSymmetricClass, ← sub_eq_zero, ← map_sub,
    addCommGrpCat_homologyπ_eq_zero_iff _ ((down ℤ).prev_eq' (show (down ℤ).Rel 1 0 by simp))] at h'
  obtain ⟨y, hy⟩ := h'
  obtain rfl : y = 0 := pairingComplex_X_ext fun p q h u v ↦ by
    rw [pairing_apply_eq_zero_of_ne hK (by omega) y h (by omega), pairingComplex_X_zero_apply,
      LinearMap.zero_apply, zero_apply]
  rw [map_zero, map_sub, iCycles_addCommGrpCatCyclesMk, iCycles_addCommGrpCatCyclesMk, eq_comm,
    sub_eq_zero] at hy
  ext x y
  have h₀ := congr($hy 0 0 ⟨by simp⟩ x y)
  rwa [formPairing_apply, formPairing_apply] at h₀

/-- **The class of a cycle of dimension zero.** On a complex `K` which vanishes in negative degrees,
the class of a cycle `φ = (φ₀, φ₁, …)` of degree `0` of `Hom_R(K, DK)^{hC₂}` is the class of the
form `φ₀` on `K_0`, which is symmetric and vanishes on boundaries. -/
theorem exists_symmetricFormClass_eq_homologyπ (hK : ∀ i < 0, IsZero (K.X i))
    (z : (J.symmetricPairingComplex K).cycles 0) :
    ∃ (hb : J.formTranspose ((J.symmetricPairingCoeff K 0 0).hom
          (((J.symmetricPairingComplex K).iCycles 0).hom z) 0 0 ⟨by simp⟩) =
        (J.symmetricPairingCoeff K 0 0).hom
          (((J.symmetricPairingComplex K).iCycles 0).hom z) 0 0 ⟨by simp⟩)
      (hd : ∀ x y, (J.symmetricPairingCoeff K 0 0).hom
        (((J.symmetricPairingComplex K).iCycles 0).hom z) 0 0 ⟨by simp⟩ ((K.d 1 0).hom x) y = 0),
      symmetricFormClass _ hb hd = ((J.symmetricPairingComplex K).homologyπ 0).hom z := by
  set φ := ((J.symmetricPairingComplex K).iCycles 0).hom z with hφ
  have hφd : ((J.symmetricPairingComplex K).d 0 (0 - 1)).hom φ = 0 :=
    addCommGrpCat_d_iCycles_apply _ _ _ z
  have hd₀ (x : K.X 0) : (K.d 0 (0 - 1)).hom x = 0 :=
    have := ModuleCat.subsingleton_of_isZero (hK (0 - 1) (by simp))
    Subsingleton.elim _ _
  let b : K.X 0 →ₗ[R] J.FormDual (K.X 0) := (J.symmetricPairingCoeff K 0 0).hom φ 0 0 ⟨by simp⟩
  have hb : J.formTranspose b = b := by
    ext x y
    rw [formTranspose_apply]
    exact (coeff_apply_eq_apply_coeff_swap hφd _ (by simp) (hd₀ x) (hd₀ y)).symm
  have hd (x : K.X 1) (y : K.X 0) : b ((K.d 1 0).hom x) y = 0 := by
    have h := symmetricPairingComplex_d_coeff_zero_apply φ (p := 1) (q := 0) (q' := 0 - 1)
      (p' := 0) (m := 0 - 1) (by simp) (by simp) (by simp) x y
    rw [coeff_d_apply_eq_zero hφd, hd₀, map_zero, smul_zero, zero_add, eq_comm,
      smul_eq_zero_iff_eq] at h
    exact h
  refine ⟨hb, hd, ?_⟩
  rw [symmetricFormClass, strictSymmetricClass]
  congr 1
  apply addCommGrpCat_iCycles_injective
  rw [iCycles_addCommGrpCatCyclesMk, ← hφ]
  -- Both families have the coefficient `b` in position `0` and vanish in the other positions.
  refine Concrete.isLimit_ext _ ((J.pairingComplex K K).homotopyFixedPointsIsLimit _ _ 0) _ _
    fun ⟨s⟩ ↦ pairingComplex_X_ext fun p q h x y ↦ ?_
  dsimp only at h
  simp only [Fan.mk_π_app]
  rw [← AddCommGrpCat.comp_apply]
  rcases s with _ | s
  · rw [ChainComplex.homotopyFixedPointsι_coeff_zero, pairingComplex_XIsoOfEq_hom_apply]
    by_cases hp : p = 0
    · obtain rfl : q = 0 := by omega
      subst hp
      rw [formPairing_apply]
    · rw [formPairing_eq_zero _ _ hp, pairing_apply_eq_zero_of_ne hK (by simp) _ _ (.inl hp),
        LinearMap.zero_apply, zero_apply]
  · rw [ChainComplex.homotopyFixedPointsι_coeff_succ, AddCommGrpCat.zero_apply,
      pairingComplex_X_zero_apply, LinearMap.zero_apply, zero_apply,
      pairing_apply_eq_zero_of_ne hK (by omega) _ _ (by omega)]

/-- **Zero-dimensional symmetric classes are symmetric forms.** On a complex `K` which vanishes
in negative degrees, every symmetric class of degree `0` is the class of a symmetric form on `K_0`
which vanishes on boundaries. The form is unique by `symmetricFormClass_inj`. -/
theorem exists_symmetricFormClass_eq (hK : ∀ i < 0, IsZero (K.X i))
    (q : (J.symmetricPairingComplex K).homology 0) :
    ∃ (b : K.X 0 →ₗ[R] J.FormDual (K.X 0)) (hb : J.formTranspose b = b)
      (hd : ∀ x y, b ((K.d 1 0).hom x) y = 0), symmetricFormClass b hb hd = q := by
  obtain ⟨z, rfl⟩ := addCommGrpCat_homologyπ_surjective _ _ q
  exact ⟨_, exists_symmetricFormClass_eq_homologyπ hK z⟩

/-- **The Wu class of a symmetric form** is its diagonal `[y] ↦ [b(y, y)]`. -/
theorem wuClass_symmetricFormClass_homologyπ (y : K.cycles 0)
    (h : J (b (K.iCycles 0 y) (K.iCycles 0 y)) = b (K.iCycles 0 y) (K.iCycles 0 y)) :
    J.wuClass K 0 Nat.cast_zero (add_zero 0) (symmetricFormClass b hb hd) (K.homologyπ 0 y) =
      .mk J _ h := by
  rw [symmetricFormClass, wuClass_zero_strictSymmetricClass_homologyπ]
  · congr 1
    exact formPairing_apply ..
  · rwa [formPairing_apply]

/-- **The Wu class of a symmetric form vanishes exactly when the form is even on cycles**, that is
when all its diagonal values are norms `a + J a`. -/
theorem wuClass_symmetricFormClass_eq_zero_iff :
    J.wuClass K 0 Nat.cast_zero (add_zero 0) (symmetricFormClass b hb hd) = 0 ↔
      ∀ x, (K.d 0 (-1)).hom x = 0 → ∃ a, a + J a = b x x := by
  have hbs (x : K.X 0) : J (b x x) = b x x := apply_eq_apply_swap_of_formTranspose_eq hb x x
  constructor
  · intro h x hx
    have := LinearMap.congr_fun h
      (K.homologyπ 0 (K.moduleCatCyclesMk x (-1) (by simp) hx))
    rw [wuClass_symmetricFormClass_homologyπ _ _ _ _ (hbs _), LinearMap.zero_apply,
      TateZero.mk_eq_zero_iff, K.iCycles_moduleCatCyclesMk] at this
    exact this
  · intro h
    refine moduleCat_linearMap_ext_homologyπ fun y ↦ ?_
    rw [wuClass_symmetricFormClass_homologyπ _ _ _ _ (hbs _), LinearMap.zero_apply,
      TateZero.mk_eq_zero_iff]
    exact h _ (K.moduleCat_d_iCycles_apply _ _ y)

end Form

/-! ### Forms on a module -/

section Single

variable {P : ModuleCat.{v} R} (b : P →ₗ[R] J.FormDual P) (hb : J.formTranspose b = b)

/-- The zero-dimensional symmetric class given by a symmetric `M`-valued form `b` on a module
`P`: a class in `H_0(Hom_R(K, DK)^{hC₂})` for the complex `K` with `P` in degree `0`. -/
def singleFormClass :
    (J.symmetricPairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)).homology 0 :=
  symmetricFormClass
    (J.formDualMap (singleObjXSelf (down ℤ) 0 P).hom.hom ∘ₗ b ∘ₗ
      (singleObjXSelf (down ℤ) 0 P).hom.hom)
    (by
      ext x y
      simpa using DFunLike.congr_fun (LinearMap.congr_fun hb _) _)
    (by simp)

/-- The class of a form `b` on `P` is the class of the form on the term of degree `0` of the complex
with `P` in degree `0` which corresponds to `b`. The hypotheses `hb'` and `hd'` always hold; they
are needed to state the equation. -/
theorem singleFormClass_def
    (hb' : J.formTranspose (J.formDualMap (singleObjXSelf (down ℤ) 0 P).hom.hom ∘ₗ b ∘ₗ
        (singleObjXSelf (down ℤ) 0 P).hom.hom) =
      J.formDualMap (singleObjXSelf (down ℤ) 0 P).hom.hom ∘ₗ b ∘ₗ
        (singleObjXSelf (down ℤ) 0 P).hom.hom)
    (hd' : ∀ x y, (J.formDualMap (singleObjXSelf (down ℤ) 0 P).hom.hom ∘ₗ b ∘ₗ
      (singleObjXSelf (down ℤ) 0 P).hom.hom)
        ((((single (ModuleCat.{v} R) (down ℤ) 0).obj P).d 1 0).hom x) y = 0) :
    singleFormClass b hb = symmetricFormClass _ hb' hd' :=
  (rfl)

/-- The pullback of the class of a form `b` on `P` along a linear map `g : P' ⟶ P` is the class of
the form `(x, y) ↦ b (g x, g y)`. -/
@[simp]
theorem homologyMap_symmetricPairingComplexMap_singleFormClass {P' : ModuleCat.{v} R} (g : P' ⟶ P) :
    (homologyMap (J.symmetricPairingComplexMap ((single (ModuleCat.{v} R) (down ℤ) 0).map g)) 0).hom
        (singleFormClass b hb) =
      singleFormClass (J.formDualMap g.hom ∘ₗ b ∘ₗ g.hom)
        (by rw [formTranspose_formDualMap_comp_comp, hb]) := by
  simp only [singleFormClass, homologyMap_symmetricPairingComplexMap_symmetricFormClass]
  congr 1
  ext x y
  simp [single_map_f_self]

/-- The class of a sum of symmetric forms on a module is the sum of their classes. -/
theorem singleFormClass_add (b' : P →ₗ[R] J.FormDual P) (hb' : J.formTranspose b' = b') :
    singleFormClass (b + b') (by rw [map_add, hb, hb']) =
      singleFormClass b hb + singleFormClass b' hb' := by
  simp only [singleFormClass]
  rw [← symmetricFormClass_add]
  congr 1
  ext x y
  simp

/-- A symmetric form on a module is determined by its class. -/
theorem singleFormClass_inj {b' : P →ₗ[R] J.FormDual P} {hb' : J.formTranspose b' = b'} :
    singleFormClass b hb = singleFormClass b' hb' ↔ b = b' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [singleFormClass, singleFormClass, symmetricFormClass_inj _ _ _
    fun i hi ↦ isZero_single_obj_X (down ℤ) 0 P i hi.ne] at h
  ext x y
  simpa using congr($h ((singleObjXSelf (down ℤ) 0 P).inv.hom x)
    ((singleObjXSelf (down ℤ) 0 P).inv.hom y))

variable (J P) in
/-- **Zero-dimensional symmetric classes on a module** `P` are the symmetric `M`-valued forms on
`P`: sending a form to its class is an isomorphism from the group of symmetric forms onto
`H_0(Hom_R(K, DK)^{hC₂})`, for the complex `K` with `P` in degree `0`. -/
def singleFormClassEquiv : J.symmetricPairings P ≃+
    (J.symmetricPairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)).homology 0 :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun b ↦ singleFormClass b.val (mem_symmetricPairings.1 b.property))
      fun b b' ↦ singleFormClass_add _ _ _ _) <| by
    refine ⟨fun b b' h ↦ Subtype.ext ((singleFormClass_inj b.val
      (mem_symmetricPairings.1 b.property) (hb' := mem_symmetricPairings.1 b'.property)).1 h),
      fun q ↦ ?_⟩
    obtain ⟨b, hb, hd, rfl⟩ := exists_symmetricFormClass_eq
      (fun i hi ↦ isZero_single_obj_X (down ℤ) 0 P i hi.ne) q
    refine ⟨⟨J.formDualMap (singleObjXSelf (down ℤ) 0 P).inv.hom ∘ₗ b ∘ₗ
      (singleObjXSelf (down ℤ) 0 P).inv.hom, ?_⟩, ?_⟩
    · rw [mem_symmetricPairings, formTranspose_formDualMap_comp_comp, hb]
    · simp only [AddMonoidHom.mk'_apply, singleFormClass]
      congr 1
      ext x y
      simp

/-- The isomorphism `singleFormClassEquiv` sends a symmetric form to its class. -/
@[simp]
theorem singleFormClassEquiv_apply (b : J.symmetricPairings P) :
    J.singleFormClassEquiv P b = singleFormClass b.val (mem_symmetricPairings.1 b.property) :=
  (rfl)

/-- The class of the zero form on a module is zero. -/
@[simp]
theorem singleFormClass_zero : singleFormClass (0 : P →ₗ[R] J.FormDual P) (map_zero _) = 0 :=
  map_zero (J.singleFormClassEquiv P)

/-- The class of the negative of a symmetric form on a module is the negative of its class. -/
theorem singleFormClass_neg :
    singleFormClass (-b) (by rw [map_neg, hb]) = -singleFormClass b hb :=
  map_neg (J.singleFormClassEquiv P) ⟨b, mem_symmetricPairings.2 hb⟩

/-- **The Wu class of a form `b` on `P`** is its diagonal `x ↦ [b(x, x)]`, for the identification of
`P` with the homology of the complex with `P` in degree `0`. -/
theorem wuClass_singleFormClass (x : P) (h : J (b x x) = b x x) :
    J.wuClass _ 0 Nat.cast_zero (add_zero 0) (singleFormClass b hb)
      ((singleObjHomologySelfIso (down ℤ) 0 P).inv x) = .mk J _ h := by
  have hx : (singleObjHomologySelfIso (down ℤ) 0 P).inv x =
      ((single (ModuleCat.{v} R) (down ℤ) 0).obj P).homologyπ 0
        ((singleObjCyclesSelfIso (down ℤ) 0 P).inv x) := by
    rw [← ModuleCat.comp_apply, singleObjCyclesSelfIso_inv_homologyπ]
  have hx' : (singleObjXSelf (down ℤ) 0 P).hom
      (((single (ModuleCat.{v} R) (down ℤ) 0).obj P).iCycles 0
        ((singleObjCyclesSelfIso (down ℤ) 0 P).inv x)) = x := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, singleObjCyclesSelfIso_inv_iCycles_assoc]
    simp
  have key : (J.formDualMap (singleObjXSelf (down ℤ) 0 P).hom.hom ∘ₗ b ∘ₗ
      (singleObjXSelf (down ℤ) 0 P).hom.hom)
        (((single (ModuleCat.{v} R) (down ℤ) 0).obj P).iCycles 0
          ((singleObjCyclesSelfIso (down ℤ) 0 P).inv x))
        (((single (ModuleCat.{v} R) (down ℤ) 0).obj P).iCycles 0
          ((singleObjCyclesSelfIso (down ℤ) 0 P).inv x)) = b x x := by
    simpa using congr(b $hx' $hx')
  rw [hx, singleFormClass, wuClass_symmetricFormClass_homologyπ _ _ _ _ (by rw [key]; exact h)]
  simp only [key]

/-- **The Wu class of a form `b` on `P` vanishes exactly when `b` is even on the diagonal**, that is
when all the values `b(x, x)` are norms `a + J a`. In particular it vanishes for alternating
forms. -/
theorem wuClass_singleFormClass_eq_zero_iff :
    J.wuClass _ 0 Nat.cast_zero (add_zero 0) (singleFormClass b hb) = 0 ↔
      ∀ x, ∃ a, a + J a = b x x := by
  have hbs (x : P) : J (b x x) = b x x := apply_eq_apply_swap_of_formTranspose_eq hb x x
  let e := (singleObjHomologySelfIso (down ℤ) 0 P).toLinearEquiv
  rw [← LinearMap.cancel_right e.symm.surjective, LinearMap.zero_comp, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [LinearMap.zero_apply, ← TateZero.mk_eq_zero_iff (hbs x), ← wuClass_singleFormClass b hb x,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Iso.toLinearEquiv_symm,
    Iso.toLinearEquiv_apply, Iso.symm_hom]

end Single

/-- **The unit form is not even.** Let `S` be a commutative ring in which `1` is not of the form
`a + a`, for instance `ℤ` or `𝔽₂`. Then the Wu class of the form `⟨1⟩`, `(x, y) ↦ x y`, is not
zero. -/
theorem wuClass_singleFormClass_mul_ne_zero {S : Type u} [CommRing S] (h : ¬Even (1 : S)) :
    (trivial S S).wuClass _ 0 Nat.cast_zero (add_zero 0)
      (singleFormClass (P := .of S S)
        ((formDualEquivDual S (secondAction_trivial S S)).symm.toLinearMap ∘ₗ LinearMap.mul S S)
        (by ext; simp)) ≠ 0 := by
  rw [Ne, wuClass_singleFormClass_eq_zero_iff]
  intro h'
  obtain ⟨a, ha⟩ := h' (1 : S)
  exact h ⟨a, by simpa using ha.symm⟩

end TauCeti.ModuleWithInvolution
