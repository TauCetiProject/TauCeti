/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Ring.NegOnePow
public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.ModuleCat
public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Power
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Massey's pairings of exact couples

A pairing of three exact couples of modules is a family of bilinear maps on their `E` terms.
Massey's condition `μ_n` controls how the pairing interacts with elements whose image under `k`
lies in the image of `i ^ n`. The condition `μ_0` is the graded Leibniz rule for `d = j ∘ k`, and
under it `μ_{m+1}` for a pairing is equivalent to `μ_m` for the pairing induced on the derived
couples. Consequently a pairing satisfying every `μ_n` induces pairings on all pages of the
associated spectral sequences, each page's pairing being induced on homology by the previous one,
and each differential `d_r` is a graded derivation for it. These pairings are natural.

The grading is an arbitrary additive commutative group `κ`, and the sign is determined by a
function `ℓ : κ → ℤ`. For the usual cohomological bigrading,
`κ = ℤ × ℤ` and `ℓ (s, t) = s + t`.

## Main declarations

* `TauCeti.ExactCouple.Pairing`: a bilinear pairing of exact couples of modules.
* `TauCeti.ExactCouple.Pairing.IsMassey`: Massey's condition `μ_n`.
* `TauCeti.ExactCouple.Pairing.isMassey_zero_iff`: `μ_0` is the Leibniz rule.
* `TauCeti.ExactCouple.Pairing.derived`: the pairing induced on derived couples.
* `TauCeti.ExactCouple.Pairing.isMassey_succ_iff_derived`: Massey's equivalence.
* `TauCeti.ExactCouple.Pairing.iterate`: the pairings on all iterated derived couples.

## References

* W. S. Massey, *Products in exact couples*, Ann. of Math. 59 (1954).
* J. P. May, *A primer on spectral sequences*, Section 4, Proposition 4.1 and Corollary 4.2.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory Category Limits

universe u v

variable {R : Type u} [CommRing R] {κ : Type*} [AddCommGroup κ] {a b c : κ}

namespace ExactCouple

/-! ### Pairings and Massey's conditions -/

/-- A pairing of exact couples of modules is a family of bilinear maps
`X₁.E p × X₂.E q → X.E t` for `p + q = t`. -/
@[ext]
structure Pairing (X₁ X₂ X : ExactCouple (ModuleCat.{v} R) a b c) where
  /-- The bilinear map in degrees `p`, `q` and `t = p + q`. -/
  mul ⦃p q t : κ⦄ (h : p + q = t) : X₁.E p →ₗ[R] X₂.E q →ₗ[R] X.E t

namespace Pairing

variable {X₁ X₂ X : ExactCouple (ModuleCat.{v} R) a b c}

/-- Massey's condition `μ_n`: whenever `k x = i ^ n u` and `k y = i ^ n v`, there is `w` with
`k (x y) = i ^ n w` and `j w = (j u) y + (-1) ^ ℓ p x (j v)`. The indices are arbitrary subject to
the degree equations of the maps. -/
def IsMassey (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) (n : ℕ) : Prop :=
  ∀ ⦃p q t p₁ q₁ t₁ p₂ q₂ t₂ : κ⦄ (hpq : p + q = t)
    (hp₁ : p₁ + n • a = p + c) (hq₁ : q₁ + n • a = q + c)
    (ht₁ : t₁ + n • a = t + c)
    (hp₂ : p₁ + b = p₂) (hq₂ : q₁ + b = q₂) (ht₂ : t₁ + b = t₂)
    (h₁ : p₂ + q = t₂) (h₂ : p + q₂ = t₂)
    (x : X₁.E p) (y : X₂.E q) (u : X₁.D p₁) (v : X₂.D q₁),
    (X₁.k (rfl : p + c = p + c)).hom x = (X₁.iPow n hp₁).hom u →
    (X₂.k (rfl : q + c = q + c)).hom y = (X₂.iPow n hq₁).hom v →
    ∃ w : X.D t₁,
      (X.k (rfl : t + c = t + c)).hom (φ.mul hpq x y) = (X.iPow n ht₁).hom w ∧
      (X.j ht₂).hom w = φ.mul h₁ ((X₁.j hp₂).hom u) y +
        (Int.negOnePow (ℓ p) : ℤ) • φ.mul h₂ x ((X₂.j hq₂).hom v)

/-- Massey's condition `μ_n` unfolded into the existence condition on elements. -/
lemma isMassey_iff (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) (n : ℕ) :
    φ.IsMassey ℓ n ↔
      ∀ ⦃p q t p₁ q₁ t₁ p₂ q₂ t₂ : κ⦄ (hpq : p + q = t)
        (hp₁ : p₁ + n • a = p + c) (hq₁ : q₁ + n • a = q + c)
        (ht₁ : t₁ + n • a = t + c)
        (hp₂ : p₁ + b = p₂) (hq₂ : q₁ + b = q₂) (ht₂ : t₁ + b = t₂)
        (h₁ : p₂ + q = t₂) (h₂ : p + q₂ = t₂)
        (x : X₁.E p) (y : X₂.E q) (u : X₁.D p₁) (v : X₂.D q₁),
        (X₁.k (rfl : p + c = p + c)).hom x = (X₁.iPow n hp₁).hom u →
        (X₂.k (rfl : q + c = q + c)).hom y = (X₂.iPow n hq₁).hom v →
        ∃ w : X.D t₁,
          (X.k (rfl : t + c = t + c)).hom (φ.mul hpq x y) = (X.iPow n ht₁).hom w ∧
          (X.j ht₂).hom w = φ.mul h₁ ((X₁.j hp₂).hom u) y +
            (Int.negOnePow (ℓ p) : ℤ) • φ.mul h₂ x ((X₂.j hq₂).hom v) :=
  -- Parentheses keep this equivalence from being exported as a definitional equality.
  (Iff.rfl)

/-- The graded Leibniz rule for the differential `d = j ∘ k` with respect to a pairing. -/
def IsLeibniz (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) : Prop :=
  ∀ ⦃p q t p' q' t' : κ⦄ (hpq : p + q = t)
    (hp : p + c + b = p') (hq : q + c + b = q') (ht : t + c + b = t')
    (h₁ : p' + q = t') (h₂ : p + q' = t')
    (x : X₁.E p) (y : X₂.E q),
    (X.d ht).hom (φ.mul hpq x y) =
      φ.mul h₁ ((X₁.d hp).hom x) y +
      (Int.negOnePow (ℓ p) : ℤ) • φ.mul h₂ x ((X₂.d hq).hom y)

/-- The graded Leibniz rule unfolded: `d (x y) = d(x) y ± x d(y)`. -/
lemma isLeibniz_iff (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) :
    φ.IsLeibniz ℓ ↔
      ∀ ⦃p q t p' q' t' : κ⦄ (hpq : p + q = t)
        (hp : p + c + b = p') (hq : q + c + b = q') (ht : t + c + b = t')
        (h₁ : p' + q = t') (h₂ : p + q' = t')
        (x : X₁.E p) (y : X₂.E q),
        (X.d ht).hom (φ.mul hpq x y) =
          φ.mul h₁ ((X₁.d hp).hom x) y +
          (Int.negOnePow (ℓ p) : ℤ) • φ.mul h₂ x ((X₂.d hq).hom y) :=
  -- Parentheses keep this equivalence from being exported as a definitional equality.
  (Iff.rfl)

/-- Massey's condition `μ_0` holds if and only if the differential `d = j ∘ k` satisfies the
graded Leibniz rule. -/
theorem isMassey_zero_iff (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) :
    φ.IsMassey ℓ 0 ↔ φ.IsLeibniz ℓ := by
  rw [isMassey_iff, isLeibniz_iff]
  constructor
  · intro hφ p q t p' q' t' hpq hp hq ht h₁ h₂ x y
    obtain ⟨w, hw, hj⟩ := hφ (p₁ := p + c) (q₁ := q + c) (t₁ := t + c)
      (p₂ := p') (q₂ := q') (t₂ := t') hpq
      (by simp) (by simp) (by simp) hp hq ht h₁ h₂
      x y ((X₁.k rfl).hom x) ((X₂.k rfl).hom y)
      (by simp only [ExactCouple.iPow_zero_self, ModuleCat.hom_id, LinearMap.id_apply])
      (by simp only [ExactCouple.iPow_zero_self, ModuleCat.hom_id, LinearMap.id_apply])
    simp only [ExactCouple.iPow_zero_self, ModuleCat.hom_id, LinearMap.id_apply] at hw
    simp only [d_apply_eq]
    rw [hw]
    exact hj
  · intro hφ p q t p₁ q₁ t₁ p₂ q₂ t₂ hpq hp₁ hq₁ ht₁ hp₂ hq₂ ht₂ h₁ h₂ x y u v hx hy
    obtain rfl : p₁ = p + c := by simpa using hp₁
    obtain rfl : q₁ = q + c := by simpa using hq₁
    obtain rfl : t₁ = t + c := by simpa using ht₁
    simp only [ExactCouple.iPow_zero_self, ModuleCat.hom_id, LinearMap.id_apply] at hx hy
    subst hx hy
    refine ⟨(X.k (rfl : t + c = t + c)).hom (φ.mul hpq x y), ?_, ?_⟩
    · simp only [ExactCouple.iPow_zero_self, ModuleCat.hom_id, LinearMap.id_apply]
    have e := hφ hpq hp₂ hq₂ ht₂ h₁ h₂ x y
    simpa only [d_apply_eq] using e

/-! ### The pairing of derived couples -/

variable {ℓ : κ → ℤ} {φ : Pairing X₁ X₂ X}

/-- The product of two cycles is a cycle when the pairing satisfies the Leibniz rule. -/
lemma mul_mem_ker_d (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t)
    {x : X₁.E p} {y : X₂.E q}
    (hx : x ∈ LinearMap.ker (X₁.shortComplex p).g.hom)
    (hy : y ∈ LinearMap.ker (X₂.shortComplex q).g.hom) :
    φ.mul hpq x y ∈ LinearMap.ker (X.shortComplex t).g.hom := by
  rw [LinearMap.mem_ker, (isLeibniz_iff ℓ φ).mp hφ hpq
    (add_assoc p c b) (add_assoc q c b) (add_assoc t c b)
    (by rw [← hpq]; abel) (by rw [← hpq]; abel)]
  have hx' : (X₁.d (add_assoc p c b)).hom x = 0 := hx
  have hy' : (X₂.d (add_assoc q c b)).hom y = 0 := hy
  simp [hx', hy']

private def cyclePair (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t) :
    LinearMap.ker (X₁.shortComplex p).g.hom →ₗ[R]
      LinearMap.ker (X₂.shortComplex q).g.hom →ₗ[R] X.derivedE t := by
  let f := (φ.mul hpq).domRestrict₁₂
    (LinearMap.ker (X₁.shortComplex p).g.hom) (LinearMap.ker (X₂.shortComplex q).g.hom)
  let i := (LinearMap.ker (X.shortComplex t).g.hom).subtype
  exact (f.codRestrict₂ i Subtype.val_injective fun x y ↦
    ⟨⟨φ.mul hpq x y, mul_mem_ker_d hφ hpq x.property y.property⟩, rfl⟩).compr₂
      (X.derivedClass t)

private lemma pair_d_right (hφ : φ.IsLeibniz ℓ) {p q₀ q t₀ t : κ}
    (hq : q₀ + c + b = q) (ht₀ : p + q₀ = t₀) (hpq : p + q = t) (ht : t₀ + c + b = t)
    (x : X₁.E p) (hx : (X₁.d (add_assoc p c b)).hom x = 0) (w : X₂.E q₀) :
    φ.mul hpq x ((X₂.d hq).hom w) =
      (X.d ht).hom ((Int.negOnePow (ℓ p) : ℤ) • φ.mul ht₀ x w) := by
  rw [map_zsmul, (isLeibniz_iff ℓ φ).mp hφ ht₀ (add_assoc p c b) hq ht
    (by rw [← ht, ← ht₀]; abel) hpq]
  simp only [hx, map_zero, LinearMap.zero_apply, zero_add, smul_smul, Int.units_coe_mul_self,
    one_smul]

private lemma pair_d_left (hφ : φ.IsLeibniz ℓ) {p₀ p q t₀ t : κ}
    (hp : p₀ + c + b = p) (ht₀ : p₀ + q = t₀) (hpq : p + q = t) (ht : t₀ + c + b = t)
    (w : X₁.E p₀) (y : X₂.E q) (hy : (X₂.d (add_assoc q c b)).hom y = 0) :
    φ.mul hpq ((X₁.d hp).hom w) y = (X.d ht).hom (φ.mul ht₀ w y) := by
  rw [(isLeibniz_iff ℓ φ).mp hφ ht₀ hp (add_assoc q c b) ht hpq
    (by rw [← ht, ← ht₀]; abel)]
  simp only [hy, map_zero, smul_zero, add_zero]

private lemma cyclePair_apply (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t)
    (x : LinearMap.ker (X₁.shortComplex p).g.hom)
    (y : LinearMap.ker (X₂.shortComplex q).g.hom) :
    cyclePair hφ hpq x y =
      X.derivedClass t ⟨φ.mul hpq x y, mul_mem_ker_d hφ hpq x.property y.property⟩ := by
  unfold cyclePair
  rw [LinearMap.compr₂_apply]
  apply congrArg (X.derivedClass t)
  apply Subtype.ext
  rw [← Submodule.subtype_apply]
  exact Eq.trans (LinearMap.codRestrict₂_apply _ _ _ _ x y)
    (LinearMap.domRestrict₁₂_apply _ _ _ x y)

private lemma cyclePair_boundary_right (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t) :
    LinearMap.range (X₂.shortComplex q).moduleCatToCycles ≤
      LinearMap.ker (cyclePair hφ hpq).flip := by
  rintro y ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro x
  rw [LinearMap.flip_apply, LinearMap.zero_apply, cyclePair_apply]
  exact derivedClass_eq_zero_of_d X (p₀ := p + (q - (c + b))) (by rw [← hpq]; abel)
    ((Int.negOnePow (ℓ p) : ℤ) • φ.mul (rfl : p + (q - (c + b)) = _) (x : X₁.E p) w) _
    (pair_d_right hφ (by abel) rfl hpq (by rw [← hpq]; abel) _ x.property w)

private lemma cyclePair_boundary_left (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t) :
    LinearMap.range (X₁.shortComplex p).moduleCatToCycles ≤
      LinearMap.ker (cyclePair hφ hpq) := by
  rintro x ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro y
  rw [LinearMap.zero_apply, cyclePair_apply]
  exact derivedClass_eq_zero_of_d X (p₀ := (p - (c + b)) + q) (by rw [← hpq]; abel)
    (φ.mul (rfl : (p - (c + b)) + q = _) w (y : X₂.E q)) _
    (pair_d_left hφ (by abel) rfl hpq (by rw [← hpq]; abel) w _ y.property)

/-- The pairing induced on the derived couples by a pairing satisfying the graded Leibniz rule:
it sends the classes of two cycles to the class of their product. The new degree `b'` of the
map `j` is specified by `b' + a = b`. -/
def derived (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b) :
    Pairing (X₁.derived b' hb) (X₂.derived b' hb) (X.derived b' hb) where
  mul := fun {p q _} hpq ↦
    ((cyclePair hφ hpq).liftQ₂
      (LinearMap.range (X₁.shortComplex p).moduleCatToCycles)
      (LinearMap.range (X₂.shortComplex q).moduleCatToCycles)
      (cyclePair_boundary_left hφ hpq) (cyclePair_boundary_right hφ hpq)).compl₁₂
        (X₁.shortComplex p).moduleCatHomologyIso.hom.hom
        (X₂.shortComplex q).moduleCatHomologyIso.hom.hom

private lemma derived_mul_apply (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b)
    {p q t : κ} (hpq : p + q = t) (x : (X₁.shortComplex p).homology)
    (y : (X₂.shortComplex q).homology) :
    (derived hφ b' hb).mul hpq x y =
      ((cyclePair hφ hpq).liftQ₂
        (LinearMap.range (X₁.shortComplex p).moduleCatToCycles)
        (LinearMap.range (X₂.shortComplex q).moduleCatToCycles)
        (cyclePair_boundary_left hφ hpq) (cyclePair_boundary_right hφ hpq))
        ((X₁.shortComplex p).moduleCatHomologyIso.hom.hom x)
        ((X₂.shortComplex q).moduleCatHomologyIso.hom.hom y) :=
  (rfl)

/-- The derived pairing on classes of cycles is the class of the product. -/
lemma derived_mul_derivedClass (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b)
    {p q t : κ} (hpq : p + q = t)
    (x : LinearMap.ker (X₁.shortComplex p).g.hom)
    (y : LinearMap.ker (X₂.shortComplex q).g.hom) :
    (derived hφ b' hb).mul hpq (X₁.derivedClass p x) (X₂.derivedClass q y) =
      X.derivedClass t ⟨φ.mul hpq x y, mul_mem_ker_d hφ hpq x.property y.property⟩ := by
  rw [derivedClass_apply, derivedClass_apply, derived_mul_apply,
    ShortComplex.moduleCatHomologyIso_hom_moduleCatHomologyClass,
    ShortComplex.moduleCatHomologyIso_hom_moduleCatHomologyClass,
    ShortComplex.moduleCatLeftHomologyData_π_hom, ShortComplex.moduleCatLeftHomologyData_π_hom,
    Submodule.mkQ_apply, Submodule.mkQ_apply,
    LinearMap.liftQ₂_mk, cyclePair_apply]

/-- Two pairings of derived couples are equal if they agree on all pairs of classes of cycles. -/
lemma ext_derivedClass {b' : κ} {hb : b' + a = b}
    {ψ ψ' : Pairing (X₁.derived b' hb) (X₂.derived b' hb) (X.derived b' hb)}
    (h : ∀ ⦃p q t : κ⦄ (hpq : p + q = t)
      (x : LinearMap.ker (X₁.shortComplex p).g.hom)
      (y : LinearMap.ker (X₂.shortComplex q).g.hom),
      ψ.mul hpq (X₁.derivedClass p x) (X₂.derivedClass q y) =
        ψ'.mul hpq (X₁.derivedClass p x) (X₂.derivedClass q y)) : ψ = ψ' := by
  ext p q t hpq x y
  obtain ⟨x, rfl⟩ := X₁.derivedClass_surjective p x
  obtain ⟨y, rfl⟩ := X₂.derivedClass_surjective q y
  exact h hpq x y

/-! ### Massey's equivalence -/

private lemma derivedDι_derived_k_mul_derivedClass (hφ : φ.IsLeibniz ℓ)
    (b' : κ) (hb : b' + a = b) {p q t : κ} (hpq : p + q = t)
    (x : LinearMap.ker (X₁.shortComplex p).g.hom)
    (y : LinearMap.ker (X₂.shortComplex q).g.hom) :
    (X.derivedDι (t + c)).hom (((X.derived b' hb).k (rfl : t + c = t + c)).hom
      ((derived hφ b' hb).mul hpq (X₁.derivedClass p x) (X₂.derivedClass q y))) =
        (X.k (rfl : t + c = t + c)).hom (φ.mul hpq x y) := by
  -- Rewrite up to the identifications of the derived terms with `derivedD` and `derivedE`.
  erw [derived_mul_derivedClass, derived_k, X.derivedDι_derivedK_derivedClass]

private lemma derived_j_eq_mul_derivedClass_iff (hφ : φ.IsLeibniz ℓ)
    (b' : κ) (hb : b' + a = b) {p q p₀ q₀ t₀ p₁ q₁ t₁ p₂ q₂ t₂ : κ}
    (ap : p₀ + a = p₁) (aq : q₀ + a = q₁) (at' : t₀ + a = t₁)
    (hp₂ : p₁ + b' = p₂) (hq₂ : q₁ + b' = q₂) (ht₂ : t₁ + b' = t₂)
    (fp : p₀ + b = p₂) (fq : q₀ + b = q₂) (ft : t₀ + b = t₂)
    (h₁ : p₂ + q = t₂) (h₂ : p + q₂ = t₂)
    (x : LinearMap.ker (X₁.shortComplex p).g.hom)
    (y : LinearMap.ker (X₂.shortComplex q).g.hom) (u : X₁.D p₀) (v : X₂.D q₀) (w : X.D t₀) :
    ((X.derived b' hb).j ht₂).hom ((X.toDerivedD at').hom w) =
        (derived hφ b' hb).mul h₁ (((X₁.derived b' hb).j hp₂).hom ((X₁.toDerivedD ap).hom u))
          (X₂.derivedClass q y) +
        (Int.negOnePow (ℓ p) : ℤ) • (derived hφ b' hb).mul h₂ (X₁.derivedClass p x)
          (((X₂.derived b' hb).j hq₂).hom ((X₂.toDerivedD aq).hom v)) ↔
      X.derivedClass t₂ ⟨(X.j ft).hom w, X.j_apply_mem_ker ft w⟩ =
        X.derivedClass t₂
          (⟨φ.mul h₁ ((X₁.j fp).hom u) y,
              mul_mem_ker_d hφ h₁ (X₁.j_apply_mem_ker fp u) y.property⟩ +
            (Int.negOnePow (ℓ p) : ℤ) •
              ⟨φ.mul h₂ x ((X₂.j fq).hom v),
                mul_mem_ker_d hφ h₂ x.property (X₂.j_apply_mem_ker fq v)⟩) := by
  -- Rewrite up to the identifications of the derived terms with `derivedD` and `derivedE`.
  erw [ExactCouple.derived_j, ExactCouple.derived_j, ExactCouple.derived_j,
    X.derivedJ_toDerivedD hb at' ht₂ ft, X₁.derivedJ_toDerivedD hb ap hp₂ fp,
    X₂.derivedJ_toDerivedD hb aq hq₂ fq, derived_mul_derivedClass, derived_mul_derivedClass,
    map_add, map_zsmul]
  rfl

private lemma isMassey_derived (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b) (m : ℕ)
    (H : φ.IsMassey ℓ (m + 1)) : (derived hφ b' hb).IsMassey ℓ m := by
  rw [isMassey_iff]
  intro p q t p₁ q₁ t₁ p₂ q₂ t₂ hpq hp₁ hq₁ ht₁ hp₂ hq₂ ht₂ h₁ h₂ x y u v hx hy
  obtain ⟨x, rfl⟩ := X₁.derivedClass_surjective p x
  obtain ⟨y, rfl⟩ := X₂.derivedClass_surjective q y
  have ap : p₁ - a + a = p₁ := sub_add_cancel _ _
  have aq : q₁ - a + a = q₁ := sub_add_cancel _ _
  have at' : t₁ - a + a = t₁ := sub_add_cancel _ _
  obtain ⟨u, rfl⟩ := X₁.toDerivedD_surjective ap u
  obtain ⟨v, rfl⟩ := X₂.toDerivedD_surjective aq v
  have e₁ : p₁ - a + (m + 1) • a = p + c := by rw [succ_nsmul, ← hp₁]; abel
  have e₂ : q₁ - a + (m + 1) • a = q + c := by rw [succ_nsmul, ← hq₁]; abel
  have e₃ : t₁ - a + (m + 1) • a = t + c := by rw [succ_nsmul, ← ht₁]; abel
  have f₁ : p₁ - a + b = p₂ := by rw [← hb, ← hp₂]; abel
  have f₂ : q₁ - a + b = q₂ := by rw [← hb, ← hq₂]; abel
  have f₃ : t₁ - a + b = t₂ := by rw [← hb, ← ht₂]; abel
  have hx' := (X₁.derived_k_derivedClass_eq_iPow_toDerivedD_iff b' hb m ap hp₁ e₁ x u).1 hx
  have hy' := (X₂.derived_k_derivedClass_eq_iPow_toDerivedD_iff b' hb m aq hq₁ e₂ y v).1 hy
  obtain ⟨w, hw, hj⟩ :=
    (isMassey_iff ℓ φ _).mp H hpq e₁ e₂ e₃ f₁ f₂ f₃ h₁ h₂ x y u v hx' hy'
  refine ⟨(X.toDerivedD at').hom w, ?_, ?_⟩
  · apply X.derivedDι_injective (t + c)
    -- Apply the elementwise identities across the derived-couple wrapper.
    erw [derivedDι_derived_k_mul_derivedClass hφ b' hb hpq x y,
      X.derivedDι_derived_iPow_toDerivedD b' hb m at' ht₁ e₃]
    exact hw
  · apply (derived_j_eq_mul_derivedClass_iff hφ b' hb ap aq at' hp₂ hq₂ ht₂
      f₁ f₂ f₃ h₁ h₂ x y u v w).2
    exact congrArg (X.derivedClass t₂) (Subtype.ext hj)

private lemma isMassey_succ_of_derived (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b) (m : ℕ)
    (H : (derived hφ b' hb).IsMassey ℓ m) : φ.IsMassey ℓ (m + 1) := by
  rw [isMassey_iff]
  intro p q t p₁ q₁ t₁ p₂ q₂ t₂ hpq hp₁ hq₁ ht₁ hp₂ hq₂ ht₂ h₁ h₂ x y u v hx hy
  let x' : LinearMap.ker (X₁.shortComplex p).g.hom :=
    ⟨x, mem_ker_of_k_eq X₁ m hp₁ x u hx⟩
  let y' : LinearMap.ker (X₂.shortComplex q).g.hom :=
    ⟨y, mem_ker_of_k_eq X₂ m hq₁ y v hy⟩
  have e₁ : p₁ + a + m • a = p + c := by rw [← hp₁, succ_nsmul]; abel
  have e₂ : q₁ + a + m • a = q + c := by rw [← hq₁, succ_nsmul]; abel
  have e₃ : t₁ + a + m • a = t + c := by rw [← ht₁, succ_nsmul]; abel
  have f₁ : p₁ + a + b' = p₂ := by rw [← hp₂, ← hb]; abel
  have f₂ : q₁ + a + b' = q₂ := by rw [← hq₂, ← hb]; abel
  have f₃ : t₁ + a + b' = t₂ := by rw [← ht₂, ← hb]; abel
  have hx' := (X₁.derived_k_derivedClass_eq_iPow_toDerivedD_iff b' hb m rfl e₁ hp₁ x' u).2 hx
  have hy' := (X₂.derived_k_derivedClass_eq_iPow_toDerivedD_iff b' hb m rfl e₂ hq₁ y' v).2 hy
  obtain ⟨w', hw', hj'⟩ :=
    (isMassey_iff ℓ (derived hφ b' hb) m).mp H hpq e₁ e₂ e₃ f₁ f₂ f₃ h₁ h₂
    (X₁.derivedClass p x') (X₂.derivedClass q y')
    ((X₁.toDerivedD (rfl : p₁ + a = p₁ + a)).hom u)
    ((X₂.toDerivedD (rfl : q₁ + a = q₁ + a)).hom v) hx' hy'
  obtain ⟨w, rfl⟩ := X.toDerivedD_surjective (rfl : t₁ + a = t₁ + a) w'
  have hw : (X.k (rfl : t + c = t + c)).hom (φ.mul hpq x y) =
      (X.iPow (m + 1) ht₁).hom w := by
    have e := congrArg (X.derivedDι (t + c)).hom hw'
    -- Apply the elementwise identities across the derived-couple wrapper.
    erw [derivedDι_derived_k_mul_derivedClass hφ b' hb hpq x' y',
      X.derivedDι_derived_iPow_toDerivedD b' hb m rfl e₃ ht₁] at e
    exact e
  have hj'' := (derived_j_eq_mul_derivedClass_iff hφ b' hb rfl rfl rfl f₁ f₂ f₃
    hp₂ hq₂ ht₂ h₁ h₂ x' y' u v w).1 hj'
  obtain ⟨w'', h₁'', h₂''⟩ := X.exists_iPow_eq_and_j_eq_of_derivedClass_eq m ht₁ ht₂ w _ hj''
  exact ⟨w'', hw.trans h₁''.symm, h₂''⟩

/-- **Massey's theorem**: if a pairing satisfies the graded Leibniz rule, then it satisfies
Massey's condition `μ_{m+1}` if and only if the induced pairing of derived couples satisfies
`μ_m`. The new degree `b'` of the map `j` is specified by `b' + a = b`. -/
theorem isMassey_succ_iff_derived (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b) (m : ℕ) :
    φ.IsMassey ℓ (m + 1) ↔ (derived hφ b' hb).IsMassey ℓ m := by
  exact ⟨isMassey_derived hφ b' hb m, isMassey_succ_of_derived hφ b' hb m⟩

/-! ### Transport along equal degrees -/

/-- A pairing, regarded as a pairing of the same exact couples after changing the degree of `j`
along an equality. -/
def ofDegreeEq (φ : Pairing X₁ X₂ X) {b' : κ} (hb : b = b') :
    Pairing (X₁.ofDegreeEq hb) (X₂.ofDegreeEq hb) (X.ofDegreeEq hb) where
  mul := fun ⦃_ _ _⦄ hpq ↦ φ.mul hpq

/-- Transport of the degree of `j` preserves multiplication on the `E` terms. -/
@[simp]
lemma ofDegreeEq_mul (φ : Pairing X₁ X₂ X) {b' : κ} (hb : b = b') {p q t : κ}
    (hpq : p + q = t) (x : X₁.E p) (y : X₂.E q) :
    (φ.ofDegreeEq hb).mul hpq x y = φ.mul hpq x y := (rfl)

/-- Changing the degree of `j` along an equality preserves Massey's conditions. -/
@[simp]
lemma isMassey_ofDegreeEq_iff (φ : Pairing X₁ X₂ X) {b' : κ} (hb : b = b') (ℓ : κ → ℤ)
    (n : ℕ) :
    (φ.ofDegreeEq hb).IsMassey ℓ n ↔ φ.IsMassey ℓ n := by
  subst hb
  -- Along reflexivity, `ofDegreeEq` leaves the exact couples unchanged and
  -- `(φ.ofDegreeEq rfl).mul` is `φ.mul`.
  exact Iff.rfl

/-! ### Pairings on all iterated derived couples -/

private def iterateAux (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X)
    (hφ : ∀ n, φ.IsMassey ℓ n) :
    (r : ℕ) →
      {ψ : Pairing (X₁.iterate r) (X₂.iterate r) (X.iterate r) // ∀ n, ψ.IsMassey ℓ n}
  | 0 => ⟨φ.ofDegreeEq (by simp), fun n ↦ (isMassey_ofDegreeEq_iff φ _ ℓ n).2 (hφ n)⟩
  | r + 1 =>
    let prev := iterateAux ℓ φ hφ r
    let hL := (isMassey_zero_iff ℓ prev.val).1 (prev.property 0)
    ⟨Pairing.derived hL _ (by rw [succ_nsmul]; abel),
      fun n ↦
        (isMassey_succ_iff_derived hL _ (by rw [succ_nsmul]; abel) n).1 (prev.property (n + 1))⟩

/-- The pairing induced on the `r`-th iterated derived couples by a pairing satisfying all of
Massey's conditions. This is the pairing on page `r + 1` of the associated spectral sequences. -/
def iterate (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.IsMassey ℓ n)
    (r : ℕ) :
    Pairing (X₁.iterate r) (X₂.iterate r) (X.iterate r) :=
  (iterateAux ℓ φ hφ r).val

/-- Every iterated pairing satisfies all of Massey's conditions. -/
theorem isMassey_iterate (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.IsMassey ℓ n)
    (r n : ℕ) :
    (φ.iterate ℓ hφ r).IsMassey ℓ n :=
  (iterateAux ℓ φ hφ r).property n

/-- Every iterated pairing satisfies the graded Leibniz rule. -/
theorem isLeibniz_iterate (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.IsMassey ℓ n)
    (r : ℕ) :
    (φ.iterate ℓ hφ r).IsLeibniz ℓ :=
  (isMassey_zero_iff ℓ _).1 (isMassey_iterate ℓ φ hφ r 0)

/-- The zeroth iterated pairing is the original pairing. -/
lemma iterate_zero_mul (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.IsMassey ℓ n)
    {p q t : κ} (hpq : p + q = t) (x : X₁.E p) (y : X₂.E q) :
    (φ.iterate ℓ hφ 0).mul hpq x y = φ.mul hpq x y := (rfl)

/-- The pairing on the next iterated derived couple is induced on homology by the previous one. -/
@[simp]
lemma iterate_succ (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.IsMassey ℓ n)
    (r : ℕ) :
    φ.iterate ℓ hφ (r + 1) =
      Pairing.derived (isLeibniz_iterate ℓ φ hφ r) _ (by rw [succ_nsmul]; abel) := (rfl)

end Pairing

namespace Pairing

variable {X₁ X₂ X Y₁ Y₂ Y : ExactCouple (ModuleCat.{v} R) a b c}

/-- If the three morphisms intertwine `φ` and `ψ`, their derived morphisms intertwine the
derived pairings. Both pairings satisfy the graded Leibniz rule for the same sign function
`ℓ`, and `b' + a = b` specifies the derived degree. -/
theorem derived_naturality {ℓ : κ → ℤ} {φ : Pairing X₁ X₂ X} (hφ : φ.IsLeibniz ℓ)
    {ψ : Pairing Y₁ Y₂ Y} (hψ : ψ.IsLeibniz ℓ)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f : X ⟶ Y)
    (hf : ∀ ⦃p q t : κ⦄ (hpq : p + q = t) (x : X₁.E p) (y : X₂.E q),
      (ExactCouple.Hom.homE f t).hom (φ.mul hpq x y) =
        ψ.mul hpq ((ExactCouple.Hom.homE f₁ p).hom x) ((ExactCouple.Hom.homE f₂ q).hom y))
    (b' : κ) (hb : b' + a = b) {p q t : κ} (hpq : p + q = t)
    (x : (X₁.derived b' hb).E p) (y : (X₂.derived b' hb).E q) :
    (ExactCouple.Hom.homE (ExactCouple.derivedMap f b' hb) t).hom
        ((derived hφ b' hb).mul hpq x y) =
      (derived hψ b' hb).mul hpq
        ((ExactCouple.Hom.homE (ExactCouple.derivedMap f₁ b' hb) p).hom x)
        ((ExactCouple.Hom.homE (ExactCouple.derivedMap f₂ b' hb) q).hom y) := by
  obtain ⟨x, rfl⟩ := X₁.derivedClass_surjective p x
  obtain ⟨y, rfl⟩ := X₂.derivedClass_surjective q y
  simp only [ExactCouple.derivedMap_homE]
  -- Identify the terms of a derived couple with the derived terms themselves.
  erw [derived_mul_derivedClass]
  erw [derivedEMap_derivedClass, derivedEMap_derivedClass, derivedEMap_derivedClass,
    derived_mul_derivedClass]
  congr 1
  exact Subtype.ext (hf hpq x y)

/-- If the three morphisms intertwine `φ` and `ψ`, their iterates intertwine the iterated
pairings. Both pairings satisfy every Massey condition for the same sign function `ℓ`. -/
theorem iterate_naturality (ℓ : κ → ℤ) (φ : Pairing X₁ X₂ X)
    (hφ : ∀ n, φ.IsMassey ℓ n)
    (ψ : Pairing Y₁ Y₂ Y) (hψ : ∀ n, ψ.IsMassey ℓ n)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f : X ⟶ Y)
    (hf : ∀ ⦃p q t : κ⦄ (hpq : p + q = t) (x : X₁.E p) (y : X₂.E q),
      (ExactCouple.Hom.homE f t).hom (φ.mul hpq x y) =
        ψ.mul hpq ((ExactCouple.Hom.homE f₁ p).hom x) ((ExactCouple.Hom.homE f₂ q).hom y))
    (r : ℕ) {p q t : κ} (hpq : p + q = t)
    (x : (X₁.iterate r).E p) (y : (X₂.iterate r).E q) :
    (ExactCouple.Hom.homE (ExactCouple.iterateMap f r) t).hom ((φ.iterate ℓ hφ r).mul hpq x y) =
      (ψ.iterate ℓ hψ r).mul hpq
        ((ExactCouple.Hom.homE (ExactCouple.iterateMap f₁ r) p).hom x)
        ((ExactCouple.Hom.homE (ExactCouple.iterateMap f₂ r) q).hom y) := by
  induction r generalizing p q t with
  | zero =>
    rw [ExactCouple.iterateMap_zero_homE, ExactCouple.iterateMap_zero_homE,
      ExactCouple.iterateMap_zero_homE]
    exact (congrArg (Hom.homE f t).hom (iterate_zero_mul ℓ φ hφ hpq x y)).trans
      ((hf hpq x y).trans (iterate_zero_mul ℓ ψ hψ hpq _ _).symm)
  | succ r ih =>
    rw [iterate_succ, iterate_succ, ExactCouple.iterateMap_succ, ExactCouple.iterateMap_succ,
      ExactCouple.iterateMap_succ]
    exact derived_naturality _ _ _ _ _ (fun ⦃_ _ _⦄ h x y ↦ ih h x y) _ _ hpq x y

end Pairing
end ExactCouple
end TauCeti
