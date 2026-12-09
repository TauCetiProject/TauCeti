/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FromSections
import TauCeti.CategoryTheory.Thin

/-!
# The cubic equation on the ratio charts of a weighted linear system

Let `L` be an invertible sheaf on a scheme `X` with global sections `z` of `L`, `x` of `L ^ 2`
and `y` of `L ^ 3`. Suppose they satisfy a weight-six pole relation
`y² = ∑ cᵢ mᵢ(z, x, y)` in the sections of `L ^ 6`, where the `mᵢ` are the six monomials
`z⁶, x z⁴, y z³, x² z², x y z, x³` and the `cᵢ` come from a ring `R`. The three weight-three
sections `c₅ x z, c₅ y, z³` of `L ^ 3` then satisfy the homogeneous Weierstrass equation of
`weierstrassCurveOfPoleRelation c` on the chart of each of them. Nothing is assumed about `X`:
the equation is checked near each point, in a local trivialization of `L`, by the algebraic
lemma `weierstrassCurveOfPoleRelation_equation`.

## Main definitions and results

* `TauCeti.AlgebraicGeometry.weierstrassPoleCoordinates`: the three weight-three sections.
* `TauCeti.AlgebraicGeometry.map_weierstrassPoleCoordinates_of_frame`: their restrictions in
  a local frame of `L`.
* `TauCeti.AlgebraicGeometry.sectionEquation_weierstrassPoleCoordinates`: the pole relation
  gives the Weierstrass equation on every ratio chart.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition III.3.1.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

section Coordinates

variable {X : Scheme.{u}} {L : X.Modules} {U : X.Opens} (u : Γ(X, U)) (z : Γ(L, U))
  (x : Γ(tensorPow L 2, U)) (y : Γ(tensorPow L 3, U))

/-- The three weight-three sections giving the cubic map associated with a pole relation. -/
noncomputable def weierstrassPoleCoordinates : Fin 3 → Γ(tensorPow L 3, U) :=
  ![u • mulTensorPowSections x (tensorPowSection z 1), u • y, tensorPowSection z 3]

/-- The first weight-three coordinate is `u • x z`. -/
@[simp]
theorem weierstrassPoleCoordinates_zero :
    weierstrassPoleCoordinates u z x y 0 = u • mulTensorPowSections x (tensorPowSection z 1) :=
  (rfl)

/-- The second weight-three coordinate is `u • y`. -/
@[simp]
theorem weierstrassPoleCoordinates_one : weierstrassPoleCoordinates u z x y 1 = u • y :=
  (rfl)

/-- The third weight-three coordinate is `z³`. -/
@[simp]
theorem weierstrassPoleCoordinates_two :
    weierstrassPoleCoordinates u z x y 2 = tensorPowSection z 3 :=
  (rfl)

end Coordinates

variable {X : Scheme.{u}}

/-- In a local frame `e` of `L` on `V`, with `z = a e`, `x = b e²` and `y = d e³` there, the
three weight-three sections restrict to `u b a e³`, `u d e³` and `a³ e³`. -/
theorem map_weierstrassPoleCoordinates_of_frame (L : X.Modules) (u : Γ(X, ⊤))
    (z : Γ(L, ⊤)) (x : Γ(tensorPow L 2, ⊤)) (y : Γ(tensorPow L 3, ⊤))
    {V : X.Opens} (e : Γ(L, V)) (a b d : Γ(X, V))
    (ha : a • e = L.presheaf.map V.leTop.op z)
    (hb : b • tensorPowSection e 2 = (tensorPow L 2).presheaf.map V.leTop.op x)
    (hd : d • tensorPowSection e 3 = (tensorPow L 3).presheaf.map V.leTop.op y)
    (i : Fin 3) :
    (tensorPow L 3).presheaf.map V.leTop.op (weierstrassPoleCoordinates u z x y i) =
      ![X.presheaf.map V.leTop.op u * b * a, X.presheaf.map V.leTop.op u * d, a ^ 3] i •
        tensorPowSection e 3 := by
  fin_cases i
  · simp only [Fin.zero_eta, weierstrassPoleCoordinates_zero, Matrix.cons_val_zero]
    rw [AlgebraicGeometry.Scheme.Modules.map_smul, map_mulTensorPowSections V.leTop x _,
      map_tensorPowSection V.leTop z 1, ← ha, ← hb, tensorPowSection_smul,
      mulTensorPowSections_smul_tensorPowSection e b (a ^ 1) 2 1, pow_one, smul_smul,
      mul_assoc]
  · simp only [Fin.mk_one, weierstrassPoleCoordinates_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [AlgebraicGeometry.Scheme.Modules.map_smul, ← hd, smul_smul]
  · simp only [Fin.reduceFinMk, weierstrassPoleCoordinates_two, Matrix.cons_val]
    rw [map_tensorPowSection V.leTop z 3, ← ha, tensorPowSection_smul]

private theorem equation_sectionRatio_of_frame (M : InvertibleSheaf X) (s : Fin 3 → Γ(M.obj, ⊤))
    (i : Fin 3) {V : X.Opens} (hV : V ≤ M.obj.nonvanishingLocus (s i))
    (e : Γ(M.obj, V)) (P : Fin 3 → Γ(X, V))
    (hs : ∀ k, M.obj.presheaf.map V.leTop.op (s k) = P k • e)
    (W : WeierstrassCurve.Projective Γ(X, V)) (hP : W.Equation P) :
    W.Equation ((X.presheaf.map (homOfLE hV).op).hom ∘ M.sectionRatio s i) := by
  have he : V ≤ M.obj.nonvanishingLocus e := by
    have h := congrArg M.obj.nonvanishingLocus (hs i)
    rw [nonvanishingLocus_map, inf_eq_left.mpr hV, nonvanishingLocus_smul] at h
    exact h.le.trans inf_le_right
  let ψ := (X.presheaf.map (homOfLE hV).op).hom
  have hgen : V ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map V.leTop.op (s i)) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl hV
  have hinj := injective_smul_of_le_nonvanishingLocus he
  have hunit : IsUnit (P i) := by
    obtain ⟨v, hv⟩ := surjective_smul_of_le_nonvanishingLocus hgen e
    have h' : v * P i = 1 := by
      apply hinj
      dsimp only
      rw [mul_smul, ← hs i, one_smul]
      exact hv
    exact isUnit_of_dvd_one ⟨v, h'.symm.trans (mul_comm _ _)⟩
  have hcoeff (k : Fin 3) : ψ (M.sectionRatio s i k) * P i = P k := by
    apply hinj
    dsimp only
    rw [mul_smul, ← hs i, ← hs k]
    exact M.map_sectionRatio_smul s i k hV
  have hv : P = P i • (ψ ∘ M.sectionRatio s i) := funext fun k ↦
    (hcoeff k).symm.trans (mul_comm _ _)
  exact (W.equation_smul _ hunit).mp (hv ▸ hP)

variable {R : Type u} [CommRing R]

/-- Every weighted global pole relation implies the ordinary cubic equation in the ratios
on each chart of the weight-three coordinates. This holds on arbitrary schemes. -/
theorem sectionEquation_weierstrassPoleCoordinates (c : Fin 6 → R) (φ : R →+* Γ(X, ⊤))
    (L : InvertibleSheaf X) (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤))
    (y : Γ(tensorPow L.obj 3, ⊤))
    (h : mulTensorPowSections y y = ∑ i, φ (c i) • weierstrassPoleMonomials z x y i) :
    (weierstrassCurveOfPoleRelation c).SectionEquation (L.objTensorPow 3)
      (weierstrassPoleCoordinates (φ (c 5)) z x y) φ := by
  intro i
  -- A Weierstrass equation over the sections of the chart may be checked near each point.
  refine WeierstrassCurve.Projective.equation_of_forall_exists_map_equation _ _ fun p hp ↦ ?_
  obtain ⟨V, e, a, b, d, hpV, hVU, _, hepow, ha, hb, hd⟩ :=
    exists_weierstrassPole_frame L hp z x y
  refine ⟨V, homOfLE hVU, hpV, ?_⟩
  let φV := (X.presheaf.map V.leTop.op).hom.comp φ
  have hP : ((weierstrassCurveOfPoleRelation c).toProjective.map φV).Equation
      ![φV (c 5) * b * a, φV (c 5) * d, a ^ 3] :=
    weierstrassCurveOfPoleRelation_equation c φV a b d
      (sq_eq_sum_weierstrassWeightedMonomials_of_frame L z x y c φ h e a b d
        (hepow 6 (by decide)) ha hb hd)
  -- Restricting the coefficients to the chart and then to `V` restricts them to `V`.
  rw [WeierstrassCurve.Projective.map, WeierstrassCurve.map_map, ← RingHom.comp_assoc,
    ← CommRingCat.hom_comp, Functor.map_comp_map_eq X.presheaf _ _ V.leTop.op]
  exact equation_sectionRatio_of_frame (L.objTensorPow 3) _ i hVU _ _
    (map_weierstrassPoleCoordinates_of_frame L.obj (φ (c 5)) z x y e a b d ha hb hd) _ hP

end TauCeti.AlgebraicGeometry
