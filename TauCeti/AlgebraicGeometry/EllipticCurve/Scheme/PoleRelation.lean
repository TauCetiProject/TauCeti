/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.CoordinateRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weighted sections of a line bundle in the plane cubic linear system

For sections of weights one, two and three the six weight-six monomials yield a
Weierstrass equation as soon as they span the square of the weight-three section.
Their local coefficients are linearly independent over a field at a point where the
coefficient of the weight-one section is a non-zero-divisor and not a unit, and the other two
coefficients are units.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition III.3.1.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens} {m n : ℕ}

/-- The product of local sections of two tensor powers of the same sheaf. -/
noncomputable def mulTensorPowSections (s : Γ(tensorPow L m, U))
    (t : Γ(tensorPow L n, U)) : Γ(tensorPow L (n + m), U) :=
  (tensorPowAddIso L m n).hom.app U (tmulRight (tensorPow L m) t s)

/-- Tensor products of sections of powers multiply their local coefficients in a frame. -/
theorem mulTensorPowSections_smul_tensorPowSection (e : Γ(L, U))
    (a b : Γ(X, U)) (m n : ℕ) :
    mulTensorPowSections (a • tensorPowSection e m) (b • tensorPowSection e n) =
      (a * b) • tensorPowSection e (n + m) := by
  rw [mulTensorPowSections, tmulRight_smul, (tmulRight _ _).map_smul, Hom.app_smul, Hom.app_smul,
    tensorPowAddIso_hom_app_tmulRight_tensorPowSection, smul_smul, mul_comm]

/-- Weighted products commute with restriction to a smaller open. -/
theorem map_mulTensorPowSections (i : V ⟶ U) (s : Γ(tensorPow L m, U))
    (t : Γ(tensorPow L n, U)) :
    (tensorPow L (n + m)).presheaf.map i.op (mulTensorPowSections s t) =
      mulTensorPowSections ((tensorPow L m).presheaf.map i.op s)
        ((tensorPow L n).presheaf.map i.op t) := by
  rw [mulTensorPowSections, mulTensorPowSections,
    ← (tensorPowAddIso L m n).hom.naturality_apply, map_tmulRight]

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}

/-- The six weight-six monomials `z⁶, xz⁴, yz³, x²z², xyz, x³` used to express `y²` for
weighted coordinates of weights one, two and three. -/
noncomputable def weierstrassPoleMonomials (z : Γ(L, U)) (x : Γ(tensorPow L 2, U))
    (y : Γ(tensorPow L 3, U)) : Fin 6 → Γ(tensorPow L 6, U) :=
  ![tensorPowSection z 6,
    mulTensorPowSections x (tensorPowSection z 4),
    mulTensorPowSections y (tensorPowSection z 3),
    mulTensorPowSections (mulTensorPowSections x x) (tensorPowSection z 2),
    mulTensorPowSections (mulTensorPowSections x y) (tensorPowSection z 1),
    mulTensorPowSections (mulTensorPowSections x x) x]


/-- The weight-six monomials are compatible with restriction to smaller opens. -/
theorem map_weierstrassPoleMonomials {V : X.Opens} (j : V ⟶ U) (z : Γ(L, U))
    (x : Γ(tensorPow L 2, U)) (y : Γ(tensorPow L 3, U)) (i : Fin 6) :
    (tensorPow L 6).presheaf.map j.op (weierstrassPoleMonomials z x y i) =
      weierstrassPoleMonomials (L.presheaf.map j.op z)
        ((tensorPow L 2).presheaf.map j.op x) ((tensorPow L 3).presheaf.map j.op y) i := by
  fin_cases i <;> simp [weierstrassPoleMonomials, map_tensorPowSection j z 1,
    map_tensorPowSection j z 2, map_tensorPowSection j z 3, map_tensorPowSection j z 4,
    map_tensorPowSection j z 6,
    map_mulTensorPowSections (m := 2) (n := 2), map_mulTensorPowSections (m := 2) (n := 3),
    map_mulTensorPowSections (m := 2) (n := 4), map_mulTensorPowSections (m := 3) (n := 3),
    map_mulTensorPowSections (m := 4) (n := 2), map_mulTensorPowSections (m := 5) (n := 1)]

/-- The coefficients of the six weight-six monomials in a trivialization. -/
@[expose] def weierstrassWeightedMonomials {A : Type*} [CommRing A] (z x y : A) : Fin 6 → A :=
  ![z ^ 6, x * z ^ 4, y * z ^ 3, x ^ 2 * z ^ 2, x * y * z, x ^ 3]

/-- In a local frame, each weight-six monomial is the corresponding scalar monomial
times the sixth tensor power of the frame. -/
theorem weierstrassPoleMonomials_smul_tensorPowSection (e : Γ(L, U))
    (z x y : Γ(X, U)) (i : Fin 6) :
    weierstrassPoleMonomials (z • e) (x • tensorPowSection e 2) (y • tensorPowSection e 3) i =
      weierstrassWeightedMonomials z x y i • tensorPowSection e 6 := by
  fin_cases i <;> simp [weierstrassPoleMonomials, weierstrassWeightedMonomials,
    tensorPowSection_smul, mulTensorPowSections_smul_tensorPowSection e _ _ 2 2,
    mulTensorPowSections_smul_tensorPowSection e _ _ 2 3,
    mulTensorPowSections_smul_tensorPowSection e _ _ 2 4,
    mulTensorPowSections_smul_tensorPowSection e _ _ 3 3,
    mulTensorPowSections_smul_tensorPowSection e _ _ 4 2,
    mulTensorPowSections_smul_tensorPowSection e _ _ 5 1, pow_succ, mul_assoc]

/-- In the weight-six relation, scaling the two affine coordinates by the coefficient
of the cubic monomial makes the leading term monic. -/
@[expose] def weierstrassCurveOfPoleRelation {R : Type*} [CommRing R] (c : Fin 6 → R) :
    WeierstrassCurve R :=
  ⟨-c 4, c 3, -(c 5 * c 2), c 5 * c 1, c 5 ^ 2 * c 0⟩

/-- The weight-six relation implies the homogeneous Weierstrass equation for the weight-three
coordinates over every coefficient algebra. -/
theorem weierstrassCurveOfPoleRelation_equation {R A : Type*} [CommRing R] [CommRing A]
    (c : Fin 6 → R) (φ : R →+* A) (z x y : A)
    (h : y ^ 2 = ∑ i, φ (c i) * weierstrassWeightedMonomials z x y i) :
    ((weierstrassCurveOfPoleRelation c).map φ).toProjective.Equation
      ![φ (c 5) * x * z, φ (c 5) * y, z ^ 3] := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp [weierstrassWeightedMonomials, Fin.sum_univ_succ] at h
  simp [weierstrassCurveOfPoleRelation, WeierstrassCurve.map]
  linear_combination φ (c 5) ^ 2 * z ^ 3 * h

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]

/-- In a local ring over a field, a non-zero-divisor in the maximal ideal and two unit
coefficients give linearly independent weight-six Weierstrass monomials. -/
theorem linearIndependent_weierstrassWeightedMonomials_of_localRing
    {z x y : A} (hz : z ∈ nonZeroDivisors A) (hm : z ∈ IsLocalRing.maximalIdeal A)
    (hx : IsUnit x) (hy : IsUnit y) : LinearIndependent k (weierstrassWeightedMonomials z x y) := by
  have step (a : k) (u v : A) (hu : IsUnit u) (h : algebraMap k A a * u + z * v = 0) :
      a = 0 ∧ v = 0 := by
    let φ := (IsLocalRing.residue A).comp (algebraMap k A)
    have h' : φ a * IsLocalRing.residue A u = 0 := by
      simpa [φ, (IsLocalRing.residue_eq_zero_iff z).mpr hm] using congrArg (IsLocalRing.residue A) h
    have ha : a = 0 := (map_eq_zero φ).mp ((mul_eq_zero.mp h').resolve_right
      (hu.map (IsLocalRing.residue A)).ne_zero)
    rw [ha, map_zero, zero_mul, zero_add] at h
    exact ⟨ha, (mul_left_mem_nonZeroDivisors_eq_zero_iff hz).mp h⟩
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  let a := (algebraMap k A) ∘ r
  let v₄ := a 1 * x + z * (a 0 * z)
  let v₃ := a 2 * y + z * v₄
  let v₂ := a 3 * x ^ 2 + z * v₃
  let v₁ := a 4 * (x * y) + z * v₂
  have h₅ : a 5 * x ^ 3 + z * v₁ = 0 := by
    simp [Fin.sum_univ_succ, weierstrassWeightedMonomials, Algebra.smul_def] at hr
    dsimp [v₁, v₂, v₃, v₄, a]
    linear_combination hr
  obtain ⟨h5, h₄⟩ := step (r 5) _ _ (hx.pow 3) h₅
  obtain ⟨h4, h₃⟩ := step (r 4) _ _ (hx.mul hy) h₄
  obtain ⟨h3, h₂⟩ := step (r 3) _ _ (hx.pow 2) h₃
  obtain ⟨h2, h₁⟩ := step (r 2) _ _ hy h₂
  obtain ⟨h1, h₀⟩ := step (r 1) _ _ hx h₁
  have h0 := (map_eq_zero (algebraMap k A)).mp
    ((mul_right_mem_nonZeroDivisors_eq_zero_iff hz).mp h₀)
  fin_cases i <;> assumption

/-- Inside any neighbourhood of a point, simultaneous trivialization expresses the sections
of weights one, two, and three as coefficients of powers of one frame. -/
theorem exists_weierstrassPole_frame {Z : Scheme.{u}} (L : InvertibleSheaf Z)
    {W : Z.Opens} {p : Z} (hpW : p ∈ W) (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤))
    (y : Γ(tensorPow L.obj 3, ⊤)) :
    ∃ (U : Z.Opens) (e : Γ(L.obj, U)) (a b d : Γ(Z, U)), p ∈ U ∧ U ≤ W ∧
      U ≤ L.obj.nonvanishingLocus e ∧
      (∀ n : ℕ, 0 < n → U ≤ (tensorPow L.obj n).nonvanishingLocus (tensorPowSection e n)) ∧
      a • e = L.obj.presheaf.map U.leTop.op z ∧
      b • tensorPowSection e 2 = (tensorPow L.obj 2).presheaf.map U.leTop.op x ∧
      d • tensorPowSection e 3 = (tensorPow L.obj 3).presheaf.map U.leTop.op y := by
  obtain ⟨T, τ, hp⟩ := exists_mem_trivialization L.obj p
  let U := W ⊓ T
  let e := L.obj.presheaf.map (homOfLE (show U ≤ T from inf_le_right)).op
    (trivializationGenerator L.obj τ)
  have he : U ≤ L.obj.nonvanishingLocus e := by
    dsimp only [e]
    rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl inf_le_right
  have hepow (n : ℕ) (hn : 0 < n) : U ≤ (tensorPow L.obj n).nonvanishingLocus
      (tensorPowSection e n) := (nonvanishingLocus_tensorPowSection e hn).ge.trans' he
  let j := U.leTop
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus he (L.obj.presheaf.map j.op z)
  obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus (hepow 2 (by decide))
    ((tensorPow L.obj 2).presheaf.map j.op x)
  obtain ⟨d, hd⟩ := surjective_smul_of_le_nonvanishingLocus (hepow 3 (by decide))
    ((tensorPow L.obj 3).presheaf.map j.op y)
  dsimp only at ha hb hd
  exact ⟨U, e, a, b, d, ⟨hpW, hp⟩, inf_le_left, he, hepow, ha, hb, hd⟩

/-- Written in a frame `e` with `z = a e`, `x = b e²` and `y = d e³`, a weighted relation among
global sections becomes the same relation among the coefficients `a`, `b` and `d`. -/
theorem sq_eq_sum_weierstrassWeightedMonomials_of_frame {Z : Scheme.{u}} {R : Type*}
    [CommRing R] (L : InvertibleSheaf Z) (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤))
    (y : Γ(tensorPow L.obj 3, ⊤)) (c : Fin 6 → R) (φ : R →+* Γ(Z, ⊤))
    (h : mulTensorPowSections y y = ∑ i, φ (c i) • weierstrassPoleMonomials z x y i)
    {U : Z.Opens} (e : Γ(L.obj, U)) (a b d : Γ(Z, U))
    (he : U ≤ (tensorPow L.obj 6).nonvanishingLocus (tensorPowSection e 6))
    (ha : a • e = L.obj.presheaf.map U.leTop.op z)
    (hb : b • tensorPowSection e 2 = (tensorPow L.obj 2).presheaf.map U.leTop.op x)
    (hd : d • tensorPowSection e 3 = (tensorPow L.obj 3).presheaf.map U.leTop.op y) :
    d ^ 2 = ∑ i, (Z.presheaf.map U.leTop.op).hom (φ (c i)) *
      weierstrassWeightedMonomials a b d i := by
  have hres := congrArg ((tensorPow L.obj 6).presheaf.map U.leTop.op) h
  simp only [map_mulTensorPowSections (m := 3) (n := 3), map_sum,
    AlgebraicGeometry.Scheme.Modules.map_smul] at hres
  rw [← hd, mulTensorPowSections_smul_tensorPowSection e d d 3 3] at hres
  apply injective_smul_of_le_nonvanishingLocus he
  dsimp only
  rw [Finset.sum_smul, pow_two]
  refine hres.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_weierstrassPoleMonomials U.leTop z x y i, ← ha, ← hb, ← hd,
    weierstrassPoleMonomials_smul_tensorPowSection, smul_smul]

end TauCeti.AlgebraicGeometry
