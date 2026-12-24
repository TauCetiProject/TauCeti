/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.PoleRelation
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Germ
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Weighted sections of a line bundle in the plane cubic linear system

Let `L` be an invertible sheaf on a scheme and `z`, `x`, `y` global sections of `L`, `L²` and
`L³`, of weights one, two and three. Their six products of weight six,
`z⁶, xz⁴, yz³, x²z², xyz, x³`, are sections of `L⁶`
(`TauCeti.AlgebraicGeometry.weierstrassPoleMonomials`). For the zero section `[0]` of an elliptic
curve, take `L = 𝒪([0])`, let `z` be its canonical section, which is the function `1` and vanishes
along `[0]` as a section of `L`, and let `x` and `y` be functions with poles of orders two and
three along `[0]`. Then these products are the monomials in which the pole-order-six relation for
`y²` is written.

Near every point, a single frame `e` of `L` writes `z = a e`, `x = b e²` and `y = d e³`
(`TauCeti.AlgebraicGeometry.exists_weierstrassPole_frame`), and then each monomial is the
corresponding scalar monomial in `a`, `b`, `d` times `e⁶`
(`TauCeti.AlgebraicGeometry.weierstrassPoleMonomials_smul_tensorPowSection`). A relation
`y² = Σ cᵢ mᵢ` among global sections therefore becomes the same relation among the coefficients
(`TauCeti.AlgebraicGeometry.sq_eq_sum_weierstrassWeightedMonomials_of_frame`), to which the
algebra of `TauCeti.AlgebraicGeometry.EllipticCurve.PoleRelation` applies: it gives a Weierstrass
equation, and at a zero of `z` where `x` and `y` do not vanish the coefficients are independent.
At a zero of `z` where `y` does not vanish, the coefficient `c₅` of `x³` is a unit: there every
other term of the relation vanishes, while `y²` does not
(`TauCeti.AlgebraicGeometry.mem_basicOpen_of_weierstrassPoleRelation`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.5–2.2.6.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition III.3.1.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules

universe u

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

section Entries

variable (z : Γ(L, U)) (x : Γ(tensorPow L 2, U)) (y : Γ(tensorPow L 3, U))

/-- The first weight-six monomial is `z⁶`. -/
@[simp]
theorem weierstrassPoleMonomials_zero : weierstrassPoleMonomials z x y 0 = tensorPowSection z 6 :=
  (rfl)

/-- The second weight-six monomial is `x z⁴`. -/
@[simp]
theorem weierstrassPoleMonomials_one :
    weierstrassPoleMonomials z x y 1 = mulTensorPowSections x (tensorPowSection z 4) :=
  (rfl)

/-- The third weight-six monomial is `y z³`. -/
@[simp]
theorem weierstrassPoleMonomials_two :
    weierstrassPoleMonomials z x y 2 = mulTensorPowSections y (tensorPowSection z 3) :=
  (rfl)

/-- The fourth weight-six monomial is `x² z²`. -/
@[simp]
theorem weierstrassPoleMonomials_three :
    weierstrassPoleMonomials z x y 3 =
      mulTensorPowSections (mulTensorPowSections x x) (tensorPowSection z 2) :=
  (rfl)

/-- The fifth weight-six monomial is `x y z`. -/
@[simp]
theorem weierstrassPoleMonomials_four :
    weierstrassPoleMonomials z x y 4 =
      mulTensorPowSections (mulTensorPowSections x y) (tensorPowSection z 1) :=
  (rfl)

/-- The sixth weight-six monomial is `x³`. -/
@[simp]
theorem weierstrassPoleMonomials_five :
    weierstrassPoleMonomials z x y 5 = mulTensorPowSections (mulTensorPowSections x x) x :=
  (rfl)

end Entries

/-- The weight-six monomials are compatible with restriction to smaller opens. -/
@[simp]
theorem map_weierstrassPoleMonomials {V : X.Opens} (j : V ⟶ U) (z : Γ(L, U))
    (x : Γ(tensorPow L 2, U)) (y : Γ(tensorPow L 3, U)) (i : Fin 6) :
    (tensorPow L 6).presheaf.map j.op (weierstrassPoleMonomials z x y i) =
      weierstrassPoleMonomials (L.presheaf.map j.op z)
        ((tensorPow L 2).presheaf.map j.op x) ((tensorPow L 3).presheaf.map j.op y) i := by
  -- The products `mulTensorPowSections` land in `tensorPow L (n + m)`, which is `tensorPow L 6`
  -- only up to the arithmetic of the indices, so each restriction lemma is instantiated at its
  -- degrees.
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    weierstrassPoleMonomials_zero, weierstrassPoleMonomials_one, weierstrassPoleMonomials_two,
    weierstrassPoleMonomials_three, weierstrassPoleMonomials_four, weierstrassPoleMonomials_five,
    map_tensorPowSection j z 1, map_tensorPowSection j z 2,
    map_tensorPowSection j z 3, map_tensorPowSection j z 4, map_tensorPowSection j z 6,
    map_mulTensorPowSections (m := 2) (n := 2), map_mulTensorPowSections (m := 2) (n := 3),
    map_mulTensorPowSections (m := 2) (n := 4), map_mulTensorPowSections (m := 3) (n := 3),
    map_mulTensorPowSections (m := 4) (n := 2), map_mulTensorPowSections (m := 5) (n := 1)]

/-- In a local frame, each weight-six monomial is the corresponding scalar monomial
times the sixth tensor power of the frame. -/
theorem weierstrassPoleMonomials_smul_tensorPowSection (e : Γ(L, U))
    (z x y : Γ(X, U)) (i : Fin 6) :
    weierstrassPoleMonomials (z • e) (x • tensorPowSection e 2) (y • tensorPowSection e 3) i =
      weierstrassWeightedMonomials z x y i • tensorPowSection e 6 := by
  -- As in `map_weierstrassPoleMonomials`, the product formula is instantiated at each pair of
  -- degrees that occurs.
  fin_cases i <;> simp [tensorPowSection_smul,
    mulTensorPowSections_smul_tensorPowSection e _ _ 2 2,
    mulTensorPowSections_smul_tensorPowSection e _ _ 2 3,
    mulTensorPowSections_smul_tensorPowSection e _ _ 2 4,
    mulTensorPowSections_smul_tensorPowSection e _ _ 3 3,
    mulTensorPowSections_smul_tensorPowSection e _ _ 4 2,
    mulTensorPowSections_smul_tensorPowSection e _ _ 5 1, pow_succ, mul_assoc]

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
  let e := L.obj.presheaf.map (homOfLE (inf_le_right : U ≤ T)).op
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

/-- At a zero of `z` where `y` is nonvanishing, the coefficient of `x³` in the weighted
Weierstrass relation is a unit in the local ring. -/
theorem mem_basicOpen_of_weierstrassPoleRelation {Z : Scheme.{u}} (L : InvertibleSheaf Z)
    (p : Z) (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤))
    (c : Fin 6 → Γ(Z, ⊤))
    (h : mulTensorPowSections y y = ∑ i, c i • weierstrassPoleMonomials z x y i)
    (hpz : p ∉ L.obj.nonvanishingLocus z) (hpy : p ∈ (tensorPow L.obj 3).nonvanishingLocus y) :
    p ∈ Z.basicOpen (c 5) := by
  obtain ⟨U, e, a, b, d, hp, _, he, hepow, ha, hb, hd⟩ :=
    exists_weierstrassPole_frame L (W := ⊤) (p := p) trivial z x y
  let j := U.leTop
  let φ := (Z.presheaf.map j.op).hom
  have hsc : d ^ 2 = ∑ i, φ (c i) * weierstrassWeightedMonomials a b d i :=
    sq_eq_sum_weierstrassWeightedMonomials_of_frame L z x y c (RingHom.id _) h e a b d
      (hepow 6 (by decide)) ha hb hd
  -- In the residue field at `p` the section `z` vanishes, so the relation reads `y² = c₅ x³`.
  let ρ := (Z.evaluation U p hp).hom
  have ha0 : ρ a = 0 := (Z.evaluation_eq_zero_iff_notMem_basicOpen p hp a).mpr fun hu ↦
    hpz ((isUnit_germ_iff_mem_nonvanishingLocus j z he ha hp).mp ((Z.mem_basicOpen a p hp).mp hu))
  have hd0 : ρ d ≠ 0 := (Z.evaluation_ne_zero_iff_mem_basicOpen p hp d).mpr
    ((Z.mem_basicOpen d p hp).mpr ((isUnit_germ_iff_mem_nonvanishingLocus j y
      (hepow 3 (by decide)) hd hp).mpr hpy))
  have hrel : ρ d ^ 2 = ρ (φ (c 5)) * ρ b ^ 3 := by
    rw [← map_pow, hsc, map_sum]
    simp only [map_mul, map_weierstrassWeightedMonomials, ha0]
    exact sum_mul_weierstrassWeightedMonomials_zero_left _ _ fun i ↦ ρ (φ (c i))
  have hp' : p ∈ Z.basicOpen (φ (c 5)) :=
    (Z.evaluation_ne_zero_iff_mem_basicOpen p hp (φ (c 5))).mp fun h0 ↦
      pow_ne_zero 2 hd0 (by rw [hrel, show ρ (φ (c 5)) = 0 from h0, zero_mul])
  rw [(Z.basicOpen_res _ j.op : Z.basicOpen (φ (c 5)) = U ⊓ Z.basicOpen (c 5))] at hp'
  exact hp'.2

end TauCeti.AlgebraicGeometry
