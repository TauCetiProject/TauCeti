/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Ring.NegOnePow
public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Hom
public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Power
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Massey's pairings of exact couples

A pairing of three exact couples of modules is a family of bilinear maps on their `E` terms.
Massey's condition `μ_n` controls how the pairing interacts with elements whose image under `k`
lies in the image of `i ^ n`. The condition `μ_0` is the graded Leibniz rule for `d = j ∘ k`, and
under it `μ_{m+1}` for a pairing is equivalent to `μ_m` for the pairing induced on the derived
couples. Consequently a pairing satisfying every `μ_n` induces pairings on all pages of the
associated spectral sequences, each page's pairing being induced on homology by the previous one,
and each differential `d_r` is a graded derivation for it. These pairings are natural.

The grading is an arbitrary additive commutative group `κ`, and the sign is determined by an
additive map `ℓ : κ → ℤ`. For the usual cohomological bigrading,
`κ = ℤ × ℤ` and `ℓ (s, t) = s + t`.

## Main declarations

* `TauCeti.ExactCouple.Pairing`: a bilinear pairing of exact couples of modules.
* `TauCeti.ExactCouple.Pairing.Massey`: Massey's condition `μ_n`.
* `TauCeti.ExactCouple.Pairing.massey_zero_iff`: `μ_0` is the Leibniz rule.
* `TauCeti.ExactCouple.Pairing.derived`: the pairing induced on derived couples.
* `TauCeti.ExactCouple.Pairing.massey_succ_iff_derived`: Massey's equivalence.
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

section Elements

variable (X : ExactCouple (ModuleCat.{v} R) a b c)

private lemma apply_eq_of_comp {A B D : ModuleCat.{v} R} {f : A ⟶ B} {g : B ⟶ D} {k : A ⟶ D}
    (h : f ≫ g = k) (x : A) : g.hom (f.hom x) = k.hom x :=
  congrArg (fun m : A ⟶ D ↦ m.hom x) h

@[simp] private lemma j_i_apply {x y z : κ} (hxy : x + a = y) (hyz : y + b = z) (w : X.D x) :
    (X.j hyz).hom ((X.i hxy).hom w) = 0 :=
  apply_eq_of_comp (X.i_comp_j hxy hyz) w

@[simp] private lemma i_k_apply {x y z : κ} (hxy : x + c = y) (hyz : y + a = z) (w : X.E x) :
    (X.i hyz).hom ((X.k hxy).hom w) = 0 :=
  apply_eq_of_comp (X.k_comp_i hxy hyz) w

private lemma j_iPow_succ_apply (n : ℕ) {w x y : κ} (hwx : w + (n + 1) • a = x)
    (hxy : x + b = y) (v : X.D w) : (X.j hxy).hom ((X.iPow (n + 1) hwx).hom v) = 0 :=
  apply_eq_of_comp (X.iPow_succ_comp_j n hwx hxy) v

private lemma iPow_succ_apply' (n : ℕ) {w x y : κ} (hwy : w + (n + 1) • a = y)
    (hwx : w + a = x) (hxy : x + n • a = y) (v : X.D w) :
    (X.iPow (n + 1) hwy).hom v = (X.iPow n hxy).hom ((X.i hwx).hom v) :=
  (apply_eq_of_comp (X.iPow_succ' n hwy hwx hxy).symm v).symm

private lemma iPow_succ_k_apply (n : ℕ) {w x y : κ} (hwx : w + c = x)
    (hxy : x + (n + 1) • a = y) (v : X.E w) :
    (X.iPow (n + 1) hxy).hom ((X.k hwx).hom v) = 0 :=
  apply_eq_of_comp (X.k_comp_iPow_succ n hwx hxy) v

private lemma derivedDι_injective (y : κ) : Function.Injective (X.derivedDι y).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

private lemma toDerivedD_surjective {x y : κ} (h : x + a = y) :
    Function.Surjective (X.toDerivedD h).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

private lemma derived_iPow_ι (b' : κ) (hb : b' + a = b) (n : ℕ) {x y : κ}
    (h : x + n • a = y) (v : (X.derived b' hb).D x) :
    (X.derivedDι y).hom (((X.derived b' hb).iPow n h).hom v) =
      (X.iPow n h).hom ((X.derivedDι x).hom v) :=
  apply_eq_of_comp (X.derived_iPow_comp_derivedDι b' hb n h) v

/-! ### Classes of cycles in the derived couple -/

/-- The class in the derived couple of a cycle of the differential `d = j ∘ k`. -/
def derivedClass (p : κ) :
    LinearMap.ker (X.shortComplex p).g.hom →ₗ[R] X.derivedE p :=
  (X.shortComplex p).moduleCatHomologyIso.inv.hom ∘ₗ
    (X.shortComplex p).moduleCatLeftHomologyData.π.hom

/-- The class of a categorical cycle is its image under the projection to homology. -/
lemma derivedClass_eq_homologyπ (p : κ) (z : (X.shortComplex p).cycles)
    (hz : (X.shortComplex p).iCycles.hom z ∈ LinearMap.ker (X.shortComplex p).g.hom) :
    X.derivedClass p ⟨_, hz⟩ = (X.shortComplex p).homologyπ.hom z := by
  let S := X.shortComplex p
  have h₁ : S.moduleCatCyclesIso.hom.hom z = ⟨S.iCycles.hom z, hz⟩ := by
    apply Subtype.ext
    exact apply_eq_of_comp S.moduleCatCyclesIso_hom_i z
  have h₂ := apply_eq_of_comp S.π_moduleCatCyclesIso_hom z
  -- Unfold the definition in this file; rewriting cannot see through it.
  change S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom _) = _
  rw [← h₁]
  -- Unfold the definition in this file; rewriting cannot see through it.
  change S.moduleCatHomologyIso.inv.hom
    ((S.moduleCatCyclesIso.hom ≫ S.moduleCatLeftHomologyData.π).hom z) = _
  rw [← h₂]
  exact apply_eq_of_comp S.moduleCatHomologyIso.hom_inv_id _

/-- Two cycles have the same class exactly when their difference is a boundary. -/
lemma derivedClass_eq_iff (p : κ) (z z' : LinearMap.ker (X.shortComplex p).g.hom) :
    X.derivedClass p z = X.derivedClass p z' ↔
      ∃ w : X.E (p - (c + b)),
        (X.d (show p - (c + b) + c + b = p by abel)).hom w = (z : X.E p) - z' := by
  have hinj : Function.Injective (X.shortComplex p).moduleCatHomologyIso.inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact hinj.eq_iff.trans
    ((X.shortComplex p).moduleCatLeftHomologyData_π_hom_eq_iff z z')

/-- Every element of the `E` term of the derived couple is the class of a cycle. -/
lemma derivedClass_surjective (p : κ) : Function.Surjective (X.derivedClass p) := by
  intro y
  obtain ⟨z, hz⟩ := (X.shortComplex p).moduleCatLeftHomologyData_π_hom_surjective
    ((X.shortComplex p).moduleCatHomologyIso.hom.hom y)
  refine ⟨z, ?_⟩
  -- Unfold the definition in this file; rewriting cannot see through it.
  change (X.shortComplex p).moduleCatHomologyIso.inv.hom
    ((X.shortComplex p).moduleCatLeftHomologyData.π.hom z) = y
  rw [hz]
  exact apply_eq_of_comp (X.shortComplex p).moduleCatHomologyIso.hom_inv_id y

/-- The map `k` of the derived couple sends the class of a cycle `z` to `k z`. -/
lemma derivedDι_derivedK_derivedClass {p q : κ} (h : p + c = q)
    (z : LinearMap.ker (X.shortComplex p).g.hom) :
    (X.derivedDι q).hom ((X.derivedK h).hom (X.derivedClass p z)) = (X.k h).hom z := by
  let S := X.shortComplex p
  let w := S.moduleCatCyclesIso.inv.hom z
  have hw : S.iCycles.hom w = (z : X.E p) :=
    apply_eq_of_comp S.moduleCatCyclesIso_inv_iCycles z
  have hz : S.iCycles.hom w ∈ LinearMap.ker S.g.hom := by rw [hw]; exact z.property
  have e : z = ⟨S.iCycles.hom w, hz⟩ := Subtype.ext hw.symm
  have e₁ := apply_eq_of_comp (X.homologyπ_derivedK_ι h) w
  have e₂ : X.derivedClass p z = S.homologyπ.hom w :=
    (congrArg (X.derivedClass p) e).trans (X.derivedClass_eq_homologyπ p w hz)
  rw [e₂]
  exact e₁.trans (congrArg (X.k h).hom hw)

/-- The map `j` of the derived couple sends `i u` to the class of `j u`. -/
lemma derivedJ_toDerivedD {b' : κ} (hb : b' + a = b) {w x y : κ}
    (hwx : w + a = x) (h : x + b' = y) (hwy : w + b = y) (v : X.D w) :
    (X.derivedJ hb h).hom ((X.toDerivedD hwx).hom v) =
      X.derivedClass y ⟨(X.j hwy).hom v, by
        exact apply_eq_of_comp (X.j_comp_shortComplex_g hwy) v⟩ := by
  let S := X.shortComplex y
  have e₁ := apply_eq_of_comp (X.toDerivedD_comp_derivedJ hb hwx h hwy) v
  rw [e₁]
  have hc : S.iCycles.hom ((S.liftCycles (X.j hwy) (X.j_comp_shortComplex_g hwy)).hom v) =
      (X.j hwy).hom v := apply_eq_of_comp (S.liftCycles_i _ _) v
  have hz : S.iCycles.hom ((S.liftCycles (X.j hwy) (X.j_comp_shortComplex_g hwy)).hom v) ∈
      LinearMap.ker S.g.hom := by
    rw [hc]
    exact apply_eq_of_comp (X.j_comp_shortComplex_g hwy) v
  exact (X.derivedClass_eq_homologyπ y _ hz).symm.trans
    (congrArg (X.derivedClass y) (Subtype.ext hc))

private def descend (p : κ) {N : Type*} [AddCommGroup N] [Module R N]
    (f : LinearMap.ker (X.shortComplex p).g.hom →ₗ[R] N)
    (hf : LinearMap.range (X.shortComplex p).moduleCatToCycles ≤ LinearMap.ker f) :
    X.derivedE p →ₗ[R] N :=
  ((LinearMap.range (X.shortComplex p).moduleCatToCycles).liftQ f hf) ∘ₗ
    (X.shortComplex p).moduleCatHomologyIso.hom.hom

private lemma descend_derivedClass (p : κ) {N : Type*} [AddCommGroup N] [Module R N]
    (f : LinearMap.ker (X.shortComplex p).g.hom →ₗ[R] N)
    (hf : LinearMap.range (X.shortComplex p).moduleCatToCycles ≤ LinearMap.ker f)
    (z : LinearMap.ker (X.shortComplex p).g.hom) :
    X.descend p f hf (X.derivedClass p z) = f z := by
  have e := apply_eq_of_comp (X.shortComplex p).moduleCatHomologyIso.inv_hom_id
    ((X.shortComplex p).moduleCatLeftHomologyData.π.hom z)
  -- Unfold the definition in this file; rewriting cannot see through it.
  change ((LinearMap.range (X.shortComplex p).moduleCatToCycles).liftQ f hf)
    (((X.shortComplex p).moduleCatHomologyIso.hom).hom
      (((X.shortComplex p).moduleCatHomologyIso.inv).hom
        ((X.shortComplex p).moduleCatLeftHomologyData.π.hom z))) = f z
  rw [e]
  -- The lifted map on a quotient representative is the original map, by definition of `liftQ`.
  exact Submodule.liftQ_apply _ _ z

end Elements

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
def Massey (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X) (n : ℕ) : Prop :=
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

private lemma d_apply_eq (Y : ExactCouple (ModuleCat.{v} R) a b c) {x y : κ}
    (h : x + c + b = y) (w : Y.E x) :
    (Y.d h).hom w = (Y.j h).hom ((Y.k (rfl : x + c = x + c)).hom w) :=
  (apply_eq_of_comp (Y.d_eq h (rfl : x + c = x + c) h).symm w).symm

/-- The graded Leibniz rule for the differential `d = j ∘ k` with respect to a pairing. -/
def IsLeibniz (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X) : Prop :=
  ∀ ⦃p q t p' q' t' : κ⦄ (hpq : p + q = t)
    (hp : p + c + b = p') (hq : q + c + b = q') (ht : t + c + b = t')
    (h₁ : p' + q = t') (h₂ : p + q' = t')
    (x : X₁.E p) (y : X₂.E q),
    (X.d ht).hom (φ.mul hpq x y) =
      φ.mul h₁ ((X₁.d hp).hom x) y +
      (Int.negOnePow (ℓ p) : ℤ) • φ.mul h₂ x ((X₂.d hq).hom y)

private lemma iPow_zero_self (Y : ExactCouple (ModuleCat.{v} R) a b c) {x : κ}
    (h : x + 0 • a = x) (w : Y.D x) : (Y.iPow 0 h).hom w = w :=
  congrArg (fun m : Y.D x ⟶ Y.D x ↦ m.hom w) (Y.iPow_zero_self h)

/-- Massey's condition `μ_0` holds if and only if the differential `d = j ∘ k` satisfies the
graded Leibniz rule. -/
theorem massey_zero_iff (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X) :
    φ.Massey ℓ 0 ↔ φ.IsLeibniz ℓ := by
  constructor
  · intro hφ p q t p' q' t' hpq hp hq ht h₁ h₂ x y
    obtain ⟨w, hw, hj⟩ := hφ (p₁ := p + c) (q₁ := q + c) (t₁ := t + c)
      (p₂ := p') (q₂ := q') (t₂ := t') hpq
      (by simp) (by simp) (by simp) hp hq ht h₁ h₂
      x y ((X₁.k rfl).hom x) ((X₂.k rfl).hom y)
      (iPow_zero_self _ _ _).symm (iPow_zero_self _ _ _).symm
    rw [iPow_zero_self] at hw
    simp only [d_apply_eq]
    rw [hw]
    exact hj
  · intro hφ p q t p₁ q₁ t₁ p₂ q₂ t₂ hpq hp₁ hq₁ ht₁ hp₂ hq₂ ht₂ h₁ h₂ x y u v hx hy
    obtain rfl : p₁ = p + c := by simpa using hp₁
    obtain rfl : q₁ = q + c := by simpa using hq₁
    obtain rfl : t₁ = t + c := by simpa using ht₁
    rw [iPow_zero_self] at hx hy
    subst hx hy
    refine ⟨(X.k (rfl : t + c = t + c)).hom (φ.mul hpq x y), (iPow_zero_self _ _ _).symm, ?_⟩
    have e := hφ hpq hp₂ hq₂ ht₂ h₁ h₂ x y
    simpa only [d_apply_eq] using e

/-! ### The pairing of derived couples -/

/-! ### The pairing of derived couples -/

private abbrev Cyc (Y : ExactCouple (ModuleCat.{v} R) a b c) (p : κ) :=
  LinearMap.ker (Y.shortComplex p).g.hom

private lemma cyc_iff (Y : ExactCouple (ModuleCat.{v} R) a b c) {p : κ} (x : Y.E p) :
    x ∈ LinearMap.ker (Y.shortComplex p).g.hom ↔
      (Y.d (add_assoc p c b)).hom x = 0 := LinearMap.mem_ker

variable {ℓ : κ →+ ℤ} {φ : Pairing X₁ X₂ X}

/-- The product of two cycles is a cycle when the pairing satisfies the Leibniz rule. -/
lemma mul_mem_ker_d (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t)
    {x : X₁.E p} {y : X₂.E q}
    (hx : x ∈ LinearMap.ker (X₁.shortComplex p).g.hom)
    (hy : y ∈ LinearMap.ker (X₂.shortComplex q).g.hom) :
    φ.mul hpq x y ∈ LinearMap.ker (X.shortComplex t).g.hom := by
  rw [cyc_iff, hφ hpq (add_assoc p c b) (add_assoc q c b) (add_assoc t c b)
    (by rw [← hpq]; abel) (by rw [← hpq]; abel)]
  have hx' : (X₁.d (add_assoc p c b)).hom x = 0 := hx
  have hy' : (X₂.d (add_assoc q c b)).hom y = 0 := hy
  simp [hx', hy']

private def cyclePair (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t) :
    Cyc X₁ p →ₗ[R] Cyc X₂ q →ₗ[R] X.derivedE t :=
  LinearMap.mk₂ R
    (fun x y ↦ X.derivedClass t ⟨φ.mul hpq x y, mul_mem_ker_d hφ hpq x.property y.property⟩)
    (by intros; rw [← map_add]; congr 1; ext; simp)
    (by intros; rw [← map_smul]; congr 1; ext; simp)
    (by intros; rw [← map_add]; congr 1; ext; simp)
    (by intros; rw [← map_smul]; congr 1; ext; simp)

private lemma derivedClass_eq_zero_of_d (Y : ExactCouple (ModuleCat.{v} R) a b c)
    {p₀ p : κ} (hp : p₀ + c + b = p) (w : Y.E p₀) (z : Cyc Y p)
    (hz : (z : Y.E p) = (Y.d hp).hom w) : Y.derivedClass p z = 0 := by
  obtain rfl : p₀ = p - (c + b) := by rw [← hp]; abel
  rw [← map_zero (Y.derivedClass p), Y.derivedClass_eq_iff]
  refine ⟨w, ?_⟩
  simpa using hz.symm

private lemma sign_mul_self (n : ℤ) :
    (Int.negOnePow n : ℤ) * (Int.negOnePow n : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma pair_d_right (hφ : φ.IsLeibniz ℓ) {p q₀ q t₀ t : κ}
    (hq : q₀ + c + b = q) (ht₀ : p + q₀ = t₀) (hpq : p + q = t) (ht : t₀ + c + b = t)
    (x : X₁.E p) (hx : (X₁.d (add_assoc p c b)).hom x = 0) (w : X₂.E q₀) :
    φ.mul hpq x ((X₂.d hq).hom w) =
      (X.d ht).hom ((Int.negOnePow (ℓ p) : ℤ) • φ.mul ht₀ x w) := by
  rw [map_zsmul, hφ ht₀ (add_assoc p c b) hq ht (by rw [← ht, ← ht₀]; abel) hpq]
  simp only [hx, map_zero, LinearMap.zero_apply, zero_add, smul_smul, sign_mul_self, one_smul]

private lemma pair_d_left (hφ : φ.IsLeibniz ℓ) {p₀ p q t₀ t : κ}
    (hp : p₀ + c + b = p) (ht₀ : p₀ + q = t₀) (hpq : p + q = t) (ht : t₀ + c + b = t)
    (w : X₁.E p₀) (y : X₂.E q) (hy : (X₂.d (add_assoc q c b)).hom y = 0) :
    φ.mul hpq ((X₁.d hp).hom w) y = (X.d ht).hom (φ.mul ht₀ w y) := by
  rw [hφ ht₀ hp (add_assoc q c b) ht hpq (by rw [← ht, ← ht₀]; abel)]
  simp only [hy, map_zero, smul_zero, add_zero]

private lemma cyclePair_boundary_right (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t)
    (x : Cyc X₁ p) :
    LinearMap.range (X₂.shortComplex q).moduleCatToCycles ≤
      LinearMap.ker (cyclePair hφ hpq x) := by
  rintro y ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  exact derivedClass_eq_zero_of_d X (p₀ := p + (q - (c + b))) (by rw [← hpq]; abel)
    ((Int.negOnePow (ℓ p) : ℤ) • φ.mul (rfl : p + (q - (c + b)) = _) (x : X₁.E p) w) _
    (pair_d_right hφ (by abel) rfl hpq (by rw [← hpq]; abel) _ x.property w)

private def derivedPairRight (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t) :
    Cyc X₁ p →ₗ[R] X₂.derivedE q →ₗ[R] X.derivedE t where
  toFun x := X₂.descend q (cyclePair hφ hpq x) (cyclePair_boundary_right hφ hpq x)
  map_add' x x' := by
    apply LinearMap.ext
    intro y
    obtain ⟨y, rfl⟩ := X₂.derivedClass_surjective q y
    dsimp only
    rw [LinearMap.add_apply, descend_derivedClass, descend_derivedClass, descend_derivedClass]
    exact congrArg (fun m ↦ m y) ((cyclePair hφ hpq).map_add x x')
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    obtain ⟨y, rfl⟩ := X₂.derivedClass_surjective q y
    dsimp only
    rw [LinearMap.smul_apply, descend_derivedClass, descend_derivedClass]
    exact congrArg (fun m ↦ m y) ((cyclePair hφ hpq).map_smul r x)

private lemma derivedPairRight_boundary (hφ : φ.IsLeibniz ℓ) {p q t : κ} (hpq : p + q = t) :
    LinearMap.range (X₁.shortComplex p).moduleCatToCycles ≤
      LinearMap.ker (derivedPairRight hφ hpq) := by
  rintro x ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro y
  obtain ⟨y, rfl⟩ := X₂.derivedClass_surjective q y
  rw [LinearMap.zero_apply]
  -- Unfold the definition in this file; rewriting cannot see through it.
  change X₂.descend q _ _ (X₂.derivedClass q y) = 0
  rw [descend_derivedClass]
  exact derivedClass_eq_zero_of_d X (p₀ := (p - (c + b)) + q) (by rw [← hpq]; abel)
    (φ.mul (rfl : (p - (c + b)) + q = _) w (y : X₂.E q)) _
    (pair_d_left hφ (by abel) rfl hpq (by rw [← hpq]; abel) w _ y.property)

/-- The pairing induced on the derived couples by a pairing satisfying the graded Leibniz rule:
it sends the classes of two cycles to the class of their product. -/
def derived (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b) :
    Pairing (X₁.derived b' hb) (X₂.derived b' hb) (X.derived b' hb) where
  mul := fun {p _ _} hpq ↦
    X₁.descend p (derivedPairRight hφ hpq) (derivedPairRight_boundary hφ hpq)

/-- The derived pairing on classes of cycles is the class of the product. -/
lemma derived_mul_derivedClass (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b)
    {p q t : κ} (hpq : p + q = t)
    (x : LinearMap.ker (X₁.shortComplex p).g.hom)
    (y : LinearMap.ker (X₂.shortComplex q).g.hom) :
    (derived hφ b' hb).mul hpq (X₁.derivedClass p x) (X₂.derivedClass q y) =
      X.derivedClass t ⟨φ.mul hpq x y, mul_mem_ker_d hφ hpq x.property y.property⟩ := by
  have e₁ := X₁.descend_derivedClass p (derivedPairRight hφ hpq)
    (derivedPairRight_boundary hφ hpq) x
  have e₂ := X₂.descend_derivedClass q (cyclePair hφ hpq x)
    (cyclePair_boundary_right hφ hpq x) y
  exact (congrArg
    (fun m : X₂.derivedE q →ₗ[R] X.derivedE t ↦ m (X₂.derivedClass q y)) e₁).trans e₂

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

private lemma derived_pow_toDerivedD (Y : ExactCouple (ModuleCat.{v} R) a b c)
    (b' : κ) (hb : b' + a = b) (m : ℕ) {w x y : κ}
    (hwx : w + a = x) (hxy : x + m • a = y) (hwy : w + (m + 1) • a = y) (v : Y.D w) :
    (Y.derivedDι y).hom
      (((Y.derived b' hb).iPow m hxy).hom ((Y.toDerivedD hwx).hom v)) =
        (Y.iPow (m + 1) hwy).hom v := by
  have e := Y.derived_iPow_ι b' hb m hxy ((Y.toDerivedD hwx).hom v)
  rw [apply_eq_of_comp (Y.toDerivedD_ι hwx)] at e
  exact e.trans (Y.iPow_succ_apply' m hwy hwx hxy v).symm

private lemma derived_k_ι (Y : ExactCouple (ModuleCat.{v} R) a b c)
    (b' : κ) (hb : b' + a = b) {p q : κ} (h : p + c = q)
    (z : LinearMap.ker (Y.shortComplex p).g.hom) :
    (Y.derivedDι q).hom
      (((Y.derived b' hb).k h).hom (Y.derivedClass p z)) = (Y.k h).hom z := by
  rw [ExactCouple.derived_k]
  exact Y.derivedDι_derivedK_derivedClass h z

private lemma j_mem (Y : ExactCouple (ModuleCat.{v} R) a b c) {w y : κ} (h : w + b = y)
    (v : Y.D w) : (Y.j h).hom v ∈ LinearMap.ker (Y.shortComplex y).g.hom :=
  apply_eq_of_comp (Y.j_comp_shortComplex_g h) v

private lemma derived_j_toDerivedD (Y : ExactCouple (ModuleCat.{v} R) a b c)
    {b' : κ} (hb : b' + a = b) {w x y : κ}
    (hwx : w + a = x) (h : x + b' = y) (hwy : w + b = y) (v : Y.D w) :
    ((Y.derived b' hb).j h).hom ((Y.toDerivedD hwx).hom v) =
      Y.derivedClass y ⟨(Y.j hwy).hom v, j_mem Y hwy v⟩ := by
  rw [ExactCouple.derived_j]
  exact Y.derivedJ_toDerivedD hb hwx h hwy v

private lemma mem_ker_of_k_eq (Y : ExactCouple (ModuleCat.{v} R) a b c)
    (m : ℕ) {p p₁ : κ} (hp₁ : p₁ + (m + 1) • a = p + c)
    (x : Y.E p) (u : Y.D p₁)
    (hx : (Y.k (rfl : p + c = p + c)).hom x = (Y.iPow (m + 1) hp₁).hom u) :
    x ∈ LinearMap.ker (Y.shortComplex p).g.hom := by
  rw [cyc_iff, d_apply_eq, hx]
  exact Y.j_iPow_succ_apply m hp₁ _ u

private lemma derivedClass_add_zsmul (Y : ExactCouple (ModuleCat.{v} R) a b c) (p : κ)
    (s : ℤ) (z z₁ z₂ : LinearMap.ker (Y.shortComplex p).g.hom)
    (h : (z : Y.E p) = (z₁ : Y.E p) + s • (z₂ : Y.E p)) :
    Y.derivedClass p z = Y.derivedClass p z₁ + s • Y.derivedClass p z₂ := by
  have e : z = z₁ + s • z₂ := Subtype.ext h
  rw [e, map_add, map_zsmul]

private lemma massey_derived (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b) (m : ℕ)
    (H : φ.Massey ℓ (m + 1)) : (derived hφ b' hb).Massey ℓ m := by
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
  have hx' : (X₁.k (rfl : p + c = p + c)).hom x = (X₁.iPow (m + 1) e₁).hom u := by
    rw [← derived_k_ι X₁ b' hb, ← derived_pow_toDerivedD X₁ b' hb m ap hp₁ e₁]
    exact congrArg _ hx
  have hy' : (X₂.k (rfl : q + c = q + c)).hom y = (X₂.iPow (m + 1) e₂).hom v := by
    rw [← derived_k_ι X₂ b' hb, ← derived_pow_toDerivedD X₂ b' hb m aq hq₁ e₂]
    exact congrArg _ hy
  obtain ⟨w, hw, hj⟩ := H hpq e₁ e₂ e₃ f₁ f₂ f₃ h₁ h₂ x y u v hx' hy'
  refine ⟨(X.toDerivedD at').hom w, ?_, ?_⟩
  · apply X.derivedDι_injective (t + c)
    rw [derived_mul_derivedClass, derived_k_ι X b' hb,
      derived_pow_toDerivedD X b' hb m at' ht₁ e₃]
    exact hw
  · rw [derived_j_toDerivedD X hb at' ht₂ f₃, derived_j_toDerivedD X₁ hb ap hp₂ f₁,
      derived_j_toDerivedD X₂ hb aq hq₂ f₂, derived_mul_derivedClass,
      derived_mul_derivedClass]
    exact derivedClass_add_zsmul X t₂ _ _ _ _ hj

private lemma derived_k_eq_of_k_eq (Y : ExactCouple (ModuleCat.{v} R) a b c)
    (b' : κ) (hb : b' + a = b) (m : ℕ) {p p₁ : κ}
    (hp₁ : p₁ + (m + 1) • a = p + c) (e : p₁ + a + m • a = p + c)
    (x : LinearMap.ker (Y.shortComplex p).g.hom) (u : Y.D p₁)
    (hx : (Y.k (rfl : p + c = p + c)).hom x = (Y.iPow (m + 1) hp₁).hom u) :
    ((Y.derived b' hb).k (rfl : p + c = p + c)).hom (Y.derivedClass p x) =
      ((Y.derived b' hb).iPow m e).hom ((Y.toDerivedD (rfl : p₁ + a = p₁ + a)).hom u) := by
  apply Y.derivedDι_injective (p + c)
  rw [derived_k_ι, derived_pow_toDerivedD Y b' hb m rfl e hp₁]
  exact hx

/-- If `j w` differs from a cycle by a boundary, correcting `w` by the image under `k` gives the
desired value of `j` without changing a positive power of `i` applied to `w`. -/
private lemma exists_sub_k_of_derivedClass_eq (Y : ExactCouple (ModuleCat.{v} R) a b c)
    (m : ℕ) {t t₁ t₂ : κ} (ht₁ : t₁ + (m + 1) • a = t + c) (ht₂ : t₁ + b = t₂)
    (w : Y.D t₁) (z₀ : LinearMap.ker (Y.shortComplex t₂).g.hom)
    (h : Y.derivedClass t₂ ⟨(Y.j ht₂).hom w, j_mem Y ht₂ w⟩ = Y.derivedClass t₂ z₀) :
    ∃ w' : Y.D t₁, (Y.iPow (m + 1) ht₁).hom w' = (Y.iPow (m + 1) ht₁).hom w ∧
      (Y.j ht₂).hom w' = (z₀ : Y.E t₂) := by
  obtain ⟨z, hz⟩ := (Y.derivedClass_eq_iff t₂ _ _).1 h
  have kz : t₂ - (c + b) + c = t₁ := by rw [← ht₂]; abel
  refine ⟨w - (Y.k kz).hom z, ?_, ?_⟩
  · rw [map_sub, Y.iPow_succ_k_apply m kz ht₁, sub_zero]
  · rw [map_sub]
    have hdk :
        (Y.d (show t₂ - (c + b) + c + b = t₂ by abel)).hom z =
          (Y.j ht₂).hom ((Y.k kz).hom z) :=
      (apply_eq_of_comp (Y.d_eq (by abel) kz ht₂).symm z).symm
    rw [hdk.symm.trans hz]
    exact sub_sub_cancel _ _

private lemma massey_succ_of_derived (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b) (m : ℕ)
    (H : (derived hφ b' hb).Massey ℓ m) : φ.Massey ℓ (m + 1) := by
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
  have hx' := derived_k_eq_of_k_eq X₁ b' hb m hp₁ e₁ x' u hx
  have hy' := derived_k_eq_of_k_eq X₂ b' hb m hq₁ e₂ y' v hy
  obtain ⟨w', hw', hj'⟩ := H hpq e₁ e₂ e₃ f₁ f₂ f₃ h₁ h₂
    (X₁.derivedClass p x') (X₂.derivedClass q y')
    ((X₁.toDerivedD (rfl : p₁ + a = p₁ + a)).hom u)
    ((X₂.toDerivedD (rfl : q₁ + a = q₁ + a)).hom v) hx' hy'
  obtain ⟨w, rfl⟩ := X.toDerivedD_surjective (rfl : t₁ + a = t₁ + a) w'
  have hw : (X.k (rfl : t + c = t + c)).hom (φ.mul hpq x y) =
      (X.iPow (m + 1) ht₁).hom w := by
    have e := congrArg (X.derivedDι (t + c)).hom hw'
    rw [derived_mul_derivedClass, derived_k_ι,
      derived_pow_toDerivedD X b' hb m rfl e₃ ht₁] at e
    exact e
  rw [derived_j_toDerivedD X hb rfl f₃ ht₂, derived_j_toDerivedD X₁ hb rfl f₁ hp₂,
    derived_j_toDerivedD X₂ hb rfl f₂ hq₂, derived_mul_derivedClass,
    derived_mul_derivedClass] at hj'
  let z₀ : LinearMap.ker (X.shortComplex t₂).g.hom :=
    ⟨_, mul_mem_ker_d hφ h₁ (j_mem X₁ hp₂ u) (mem_ker_of_k_eq X₂ m hq₁ y v hy)⟩ +
    (Int.negOnePow (ℓ p) : ℤ) •
      ⟨_, mul_mem_ker_d hφ h₂ (mem_ker_of_k_eq X₁ m hp₁ x u hx) (j_mem X₂ hq₂ v)⟩
  have hj'' :
      X.derivedClass t₂ ⟨(X.j ht₂).hom w, j_mem X ht₂ w⟩ = X.derivedClass t₂ z₀ :=
    hj'.trans (derivedClass_add_zsmul X t₂ _ z₀ _ _ rfl).symm
  obtain ⟨w'', h₁'', h₂''⟩ := exists_sub_k_of_derivedClass_eq X m ht₁ ht₂ w z₀ hj''
  exact ⟨w'', hw.trans h₁''.symm, h₂''⟩

/-- **Massey's theorem**: if a pairing satisfies the graded Leibniz rule, then it satisfies
Massey's condition `μ_{m+1}` if and only if the induced pairing of derived couples satisfies
`μ_m`. -/
theorem massey_succ_iff_derived (hφ : φ.IsLeibniz ℓ) (b' : κ) (hb : b' + a = b) (m : ℕ) :
    φ.Massey ℓ (m + 1) ↔ (derived hφ b' hb).Massey ℓ m := by
  exact ⟨massey_derived hφ b' hb m, massey_succ_of_derived hφ b' hb m⟩

/-! ### Transport along equal degrees -/

/-- A pairing, regarded as a pairing of the same exact couples after changing the degree of `j`
along an equality. -/
def ofDegreeEq (φ : Pairing X₁ X₂ X) {b' : κ} (hb : b = b') :
    Pairing (X₁.ofDegreeEq hb) (X₂.ofDegreeEq hb) (X.ofDegreeEq hb) where
  mul := fun ⦃_ _ _⦄ hpq ↦ φ.mul hpq

@[simp]
lemma ofDegreeEq_mul (φ : Pairing X₁ X₂ X) {b' : κ} (hb : b = b') {p q t : κ}
    (hpq : p + q = t) (x : X₁.E p) (y : X₂.E q) :
    (φ.ofDegreeEq hb).mul hpq x y = φ.mul hpq x y := by rfl

/-- Changing the degree of `j` along an equality preserves Massey's conditions. -/
lemma massey_ofDegreeEq_iff (φ : Pairing X₁ X₂ X) {b' : κ} (hb : b = b') (ℓ : κ →+ ℤ)
    (n : ℕ) :
    (φ.ofDegreeEq hb).Massey ℓ n ↔ φ.Massey ℓ n := by
  subst hb
  constructor
  · intro H p q t p₁ q₁ t₁ p₂ q₂ t₂ hpq hp₁ hq₁ ht₁ hp₂ hq₂ ht₂ h₁ h₂ x y u v hx hy
    obtain ⟨w, hw, he⟩ := H hpq hp₁ hq₁ ht₁ hp₂ hq₂ ht₂ h₁ h₂ x y u v
      (by erw [ExactCouple.ofDegreeEq_iPow]; exact hx)
      (by erw [ExactCouple.ofDegreeEq_iPow]; exact hy)
    refine ⟨w, ?_, ?_⟩
    · erw [ExactCouple.ofDegreeEq_iPow, ofDegreeEq_mul, ExactCouple.ofDegreeEq_k] at hw
      exact hw
    · erw [ExactCouple.ofDegreeEq_j, ExactCouple.ofDegreeEq_j, ExactCouple.ofDegreeEq_j,
        ofDegreeEq_mul, ofDegreeEq_mul] at he
      exact he
  · intro H p q t p₁ q₁ t₁ p₂ q₂ t₂ hpq hp₁ hq₁ ht₁ hp₂ hq₂ ht₂ h₁ h₂ x y u v hx hy
    erw [ExactCouple.ofDegreeEq_iPow, ExactCouple.ofDegreeEq_k] at hx hy
    obtain ⟨w, hw, he⟩ := H hpq hp₁ hq₁ ht₁ hp₂ hq₂ ht₂ h₁ h₂ x y u v hx hy
    refine ⟨w, ?_, ?_⟩
    · erw [ExactCouple.ofDegreeEq_iPow, ofDegreeEq_mul, ExactCouple.ofDegreeEq_k]
      exact hw
    · erw [ExactCouple.ofDegreeEq_j, ExactCouple.ofDegreeEq_j, ExactCouple.ofDegreeEq_j,
        ofDegreeEq_mul, ofDegreeEq_mul]
      exact he

/-! ### Pairings on all iterated derived couples -/

private lemma iterate_succ_degree (r : ℕ) :
    (b - (r + 1) • a) + a = b - r • a := by
  rw [succ_nsmul]
  abel

private def iterateAux (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X)
    (hφ : ∀ n, φ.Massey ℓ n) :
    (r : ℕ) →
      {ψ : Pairing (X₁.iterate r) (X₂.iterate r) (X.iterate r) // ∀ n, ψ.Massey ℓ n}
  | 0 => ⟨φ.ofDegreeEq (by simp), fun n ↦ (massey_ofDegreeEq_iff φ _ ℓ n).2 (hφ n)⟩
  | r + 1 =>
    let prev := iterateAux ℓ φ hφ r
    let hL := (massey_zero_iff ℓ prev.val).1 (prev.property 0)
    ⟨Pairing.derived hL _ (iterate_succ_degree r),
      fun n ↦
        (massey_succ_iff_derived hL _ (iterate_succ_degree r) n).1 (prev.property (n + 1))⟩

/-- The pairing induced on the `r`-th iterated derived couples by a pairing satisfying all of
Massey's conditions. This is the pairing on page `r + 1` of the associated spectral sequences. -/
def iterate (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.Massey ℓ n)
    (r : ℕ) :
    Pairing (X₁.iterate r) (X₂.iterate r) (X.iterate r) :=
  (iterateAux ℓ φ hφ r).val

/-- Every iterated pairing satisfies all of Massey's conditions. -/
theorem massey_iterate (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.Massey ℓ n)
    (r n : ℕ) :
    (φ.iterate ℓ hφ r).Massey ℓ n :=
  (iterateAux ℓ φ hφ r).property n

/-- Every iterated pairing satisfies the graded Leibniz rule. -/
theorem isLeibniz_iterate (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.Massey ℓ n)
    (r : ℕ) :
    (φ.iterate ℓ hφ r).IsLeibniz ℓ :=
  (massey_zero_iff ℓ _).1 (massey_iterate ℓ φ hφ r 0)

lemma iterate_zero_mul (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.Massey ℓ n)
    {p q t : κ} (hpq : p + q = t) (x : X₁.E p) (y : X₂.E q) :
    (φ.iterate ℓ hφ 0).mul hpq x y = φ.mul hpq x y := by rfl

/-- The pairing on the next iterated derived couple is induced on homology by the previous one. -/
@[simp]
lemma iterate_succ (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X) (hφ : ∀ n, φ.Massey ℓ n)
    (r : ℕ) :
    φ.iterate ℓ hφ (r + 1) =
      Pairing.derived (isLeibniz_iterate ℓ φ hφ r) _ (by rw [succ_nsmul]; abel) := (rfl)

end Pairing

/-! ### Naturality -/

section MapClass

variable {X Y : ExactCouple (ModuleCat.{v} R) a b c}

/-- A morphism of exact couples maps cycles to cycles. -/
private lemma iCycles_cyclesMap_moduleCatCyclesIso_inv (f : X ⟶ Y) (p : κ)
    (x : LinearMap.ker (X.shortComplex p).g.hom) :
    (Y.shortComplex p).iCycles.hom
        ((ShortComplex.cyclesMap (shortComplexMap f p)).hom
          ((X.shortComplex p).moduleCatCyclesIso.inv.hom x)) =
      (Hom.homE f p).hom x := by
  let S := X.shortComplex p
  let w := S.moduleCatCyclesIso.inv.hom x
  have hw : S.iCycles.hom w = (x : X.E p) :=
    apply_eq_of_comp S.moduleCatCyclesIso_inv_iCycles x
  have h₁ : (Y.shortComplex p).iCycles.hom
      ((ShortComplex.cyclesMap (shortComplexMap f p)).hom w) =
      (shortComplexMap f p).τ₂.hom (S.iCycles.hom w) :=
    apply_eq_of_comp (ShortComplex.cyclesMap_i (shortComplexMap f p)) w
  rw [h₁, hw, shortComplexMap_τ₂]

/-- A morphism of exact couples maps cycles to cycles. -/
lemma homE_mem_ker_d (f : X ⟶ Y) {p : κ} {x : X.E p}
    (hx : x ∈ LinearMap.ker (X.shortComplex p).g.hom) :
    (Hom.homE f p).hom x ∈ LinearMap.ker (Y.shortComplex p).g.hom := by
  rw [← iCycles_cyclesMap_moduleCatCyclesIso_inv f p ⟨x, hx⟩]
  exact apply_eq_of_comp (Y.shortComplex p).iCycles_g _

/-- A morphism of exact couples sends the class of a cycle to the class of its image. -/
lemma derivedEMap_derivedClass (f : X ⟶ Y) (p : κ)
    (x : LinearMap.ker (X.shortComplex p).g.hom) :
    (derivedEMap f p).hom (X.derivedClass p x) =
      Y.derivedClass p ⟨(Hom.homE f p).hom x, homE_mem_ker_d f x.property⟩ := by
  let S := X.shortComplex p
  let w := S.moduleCatCyclesIso.inv.hom x
  have hw : S.iCycles.hom w = (x : X.E p) :=
    apply_eq_of_comp S.moduleCatCyclesIso_inv_iCycles x
  have hz : S.iCycles.hom w ∈ LinearMap.ker S.g.hom := by rw [hw]; exact x.property
  have e : x = ⟨S.iCycles.hom w, hz⟩ := Subtype.ext hw.symm
  have e₂ : X.derivedClass p x = S.homologyπ.hom w :=
    (congrArg (X.derivedClass p) e).trans (X.derivedClass_eq_homologyπ p w hz)
  let w' := (ShortComplex.cyclesMap (shortComplexMap f p)).hom w
  have hw' : (Y.shortComplex p).iCycles.hom w' = (Hom.homE f p).hom x :=
    iCycles_cyclesMap_moduleCatCyclesIso_inv f p x
  have hz' : (Y.shortComplex p).iCycles.hom w' ∈ LinearMap.ker (Y.shortComplex p).g.hom := by
    rw [hw']; exact homE_mem_ker_d f x.property
  rw [e₂]
  have e₃ := apply_eq_of_comp (homologyπ_derivedEMap f p) w
  refine e₃.trans ?_
  exact (Y.derivedClass_eq_homologyπ p w' hz').symm.trans
    (congrArg (Y.derivedClass p) (Subtype.ext hw'))

end MapClass

namespace Pairing

variable {X₁ X₂ X Y₁ Y₂ Y : ExactCouple (ModuleCat.{v} R) a b c}

/-- Morphisms of exact couples compatible with pairings induce, on derived couples, morphisms
compatible with the derived pairings. -/
theorem derived_naturality {ℓ : κ →+ ℤ} {φ : Pairing X₁ X₂ X} (hφ : φ.IsLeibniz ℓ)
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

/-- The pairings induced on all iterated derived couples are natural in morphisms of exact
couples compatible with the pairings. -/
theorem iterate_naturality (ℓ : κ →+ ℤ) (φ : Pairing X₁ X₂ X)
    (hφ : ∀ n, φ.Massey ℓ n)
    (ψ : Pairing Y₁ Y₂ Y) (hψ : ∀ n, ψ.Massey ℓ n)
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
    convert hf hpq x y using 1 <;> rfl
  | succ r ih =>
    rw [iterate_succ, iterate_succ, ExactCouple.iterateMap_succ, ExactCouple.iterateMap_succ,
      ExactCouple.iterateMap_succ]
    exact derived_naturality _ _ _ _ _ (fun ⦃_ _ _⦄ h x y ↦ ih h x y) _ _ hpq x y

end Pairing
end ExactCouple
end TauCeti

