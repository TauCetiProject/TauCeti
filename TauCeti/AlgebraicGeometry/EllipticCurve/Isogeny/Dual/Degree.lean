/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Add
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
-- Proof-only: `monicity!` and `field_simp`.
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp

/-!
# The degree is a quadratic form

For morphisms `f, g : W₁ → W₂` of elliptic curves over a field, the symmetric cross-composite of
duals is the polarisation of the degree:

    f̂ ∘ g + ĝ ∘ f = [deg (f + g) − deg f − deg g].

Indeed, expanding `(f + g)^ ∘ (f + g) = [deg (f + g)]` by additivity of the dual
(`TauCeti.Isogeny.Hom.dual_add`) and biadditivity of composition leaves
`[deg f] + f̂ ∘ g + ĝ ∘ f + [deg g]`. The cross-composite is additive in each variable, and
`n ↦ [n]` is injective, so the polarisation is bilinear. Together with `deg (n f) = n² deg f`
(`TauCeti.Isogeny.Hom.degree_zsmul`), this makes the degree, extended by `deg 0 = 0`, a quadratic
form on `Hom W₁ W₂`, positive definite since only the zero map has degree zero
(Silverman III.6.3). No separability or closure hypothesis is made.

## Main definitions

* `TauCeti.Isogeny.Hom.degreeForm`: the degree as a `ℤ`-valued quadratic form on `Hom W₁ W₂`.

## Main results

* `TauCeti.Isogeny.Hom.dual_comp_add_dual_comp`: `f̂ ∘ g + ĝ ∘ f` is multiplication by the degree
  polarisation.
* `TauCeti.Isogeny.Hom.polar_degree_add_left` and `TauCeti.Isogeny.Hom.polar_degree_add_right`:
  the degree polarisation is additive in each variable.
* `TauCeti.Isogeny.Hom.degreeForm_posDef`: the degree form is positive definite.
* `TauCeti.Isogeny.Hom.dual_eq_polar_smul_one_sub`: an endomorphism `f` satisfies
  `f̂ = t - f` for the integer `t = deg (f + 1) - deg f - 1`, its trace.
* `TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree`: an endomorphism `f` is a root of
  `X² - t X + deg f`.
* `TauCeti.Isogeny.Hom.mem_range_of_zsmul_mem_range`: the image of an integrally closed ring
  embedded in the endomorphism ring is saturated.
* `TauCeti.Isogeny.Hom.dual_two_nsmul_sub_polar_smul_one`: `2f - t` is anti-self-dual.
* `TauCeti.Isogeny.Hom.mul_self_eq_neg_degree_of_dual_eq_neg`: an anti-self-dual endomorphism
  squares to minus its degree.
* `TauCeti.Isogeny.Hom.dual_eq_self_iff`: the self-dual endomorphisms are the integers.
* `TauCeti.Isogeny.Hom.sq_polar_degree_le_four_mul_degree_mul_degree`: the Cauchy–Schwarz
  inequality `⟨f, g⟩² ≤ 4 deg f deg g` for the degree polarisation `⟨f, g⟩`.
* `TauCeti.Isogeny.Hom.sq_polar_degree_le_four_mul_degree` and
  `TauCeti.Isogeny.Hom.abs_polar_degree_le_two_of_degree_eq_one`: the trace `t` of an endomorphism
  `f` satisfies `t² ≤ 4 deg f`, so `|t| ≤ 2` when `f` has degree one.
* `TauCeti.Isogeny.Hom.sq_polar_degree_eq_four_mul_degree_iff`: `t² = 4 deg f` exactly when `f` is
  an integer.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.2–3 and V.1.2.
-/

public section

namespace TauCeti.Isogeny.Hom

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The symmetric dual composite is the polarisation of the degree**:
`f̂ ∘ g + ĝ ∘ f = [deg (f + g) − deg f − deg g]` (Silverman III.6.3). -/
theorem dual_comp_add_dual_comp (f g : Hom W₁ W₂) :
    f.dual.comp g + g.dual.comp f =
      QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g • id W₁ := by
  have h := (f + g).dual_comp_self
  rw [dual_add, add_comp, comp_add, comp_add, dual_comp_self, dual_comp_self] at h
  rw [QuadraticMap.polar, sub_smul, sub_smul, natCast_zsmul, natCast_zsmul, natCast_zsmul, ← h]
  abel

/-- **The degree polarisation is additive in the left variable.** -/
theorem polar_degree_add_left (f f' g : Hom W₁ W₂) :
    QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) (f + f') g =
      QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g +
        QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f' g := by
  refine zsmul_id_injective (W₁ := W₁) ?_
  simp only [add_smul, ← dual_comp_add_dual_comp, dual_add, add_comp, comp_add]
  abel

/-- **The degree polarisation is additive in the right variable.** -/
theorem polar_degree_add_right (f g g' : Hom W₁ W₂) :
    QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f (g + g') =
      QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g +
        QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g' := by
  simp only [QuadraticMap.polar_comm _ f, polar_degree_add_left]

variable (W₁ W₂) in
/-- **The degree is a quadratic form** on the morphisms `W₁ → W₂` (Silverman III.6.3), with the
zero map of degree zero. -/
noncomputable def degreeForm : QuadraticMap ℤ (Hom W₁ W₂) ℤ :=
  QuadraticMap.ofPolar (fun f ↦ (f.degree : ℤ))
    (fun n f ↦ by simp [sq])
    polar_degree_add_left
    (fun n f g ↦ by
      refine zsmul_id_injective (W₁ := W₁) ?_
      simp only [← dual_comp_add_dual_comp, smul_eq_mul, mul_smul, dual_zsmul, zsmul_comp,
        comp_zsmul, smul_add])

@[simp]
theorem degreeForm_apply (f : Hom W₁ W₂) : degreeForm W₁ W₂ f = f.degree :=
  (rfl)

/-- **The degree form is positive definite**: every nonzero morphism has positive degree. -/
theorem degreeForm_posDef : (degreeForm W₁ W₂).PosDef := fun f hf ↦ by
  simpa [Nat.pos_iff_ne_zero] using hf

/-- **The Cauchy–Schwarz inequality for the degree**: `⟨f, g⟩² ≤ 4 deg f deg g`, where
`⟨f, g⟩ = deg (f + g) - deg f - deg g` is the degree polarisation (Silverman V.1.2). -/
theorem sq_polar_degree_le_four_mul_degree_mul_degree (f g : Hom W₁ W₂) :
    QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g ^ 2 ≤
      4 * f.degree * g.degree := by
  -- Cauchy–Schwarz for the polar bilinear form of the degree form, whose diagonal is `2 deg`
  have h := LinearMap.BilinForm.apply_sq_le_of_symm (degreeForm W₁ W₂).polarBilin
    (fun h ↦ by simp [QuadraticMap.polar_self]) ⟨fun x y ↦ QuadraticMap.polar_comm _ x y⟩ f g
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, degreeForm_apply,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  have hform : ⇑(degreeForm W₁ W₂) = fun h : Hom W₁ W₂ ↦ (h.degree : ℤ) := funext degreeForm_apply
  rw [hform] at h
  linarith

section Endomorphism

variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]

/-- **The dual of an endomorphism is its trace minus itself**: `f̂ = t - f`, where the trace
`t = deg (f + 1) - deg f - 1` is the degree polarisation of `f` and `1` (Silverman III.6.2). -/
theorem dual_eq_polar_smul_one_sub (f : Hom W W) :
    f.dual = QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 • 1 - f := by
  have h := dual_comp_add_dual_comp f (id W)
  rw [comp_id, dual_id, id_comp, ← one_def] at h
  rw [← h, add_sub_cancel_right]

/-- **An endomorphism is a root of its characteristic polynomial** `X² - t X + deg f`, where `t` is
its trace: `f² = t f - deg f`, which is `f̂ ∘ f = [deg f]` with `f̂ = t - f`
(Silverman III.6.2). -/
theorem mul_self_eq_polar_smul_sub_degree (f : Hom W W) :
    f * f = QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 • f - (f.degree : ℤ) • 1 := by
  have h := f.dual_comp_self
  rw [dual_eq_polar_smul_one_sub, ← mul_def, ← one_def, ← natCast_zsmul, sub_mul, smul_mul_assoc,
    one_mul] at h
  rw [← h, sub_sub_cancel]

/-- **The image of an integrally closed ring in the endomorphism ring is saturated**: if `ι` embeds
an integrally closed ring `R` into `End(W)`, and a nonzero integer multiple `N f` of an
endomorphism `f` lies in the image of `ι`, then so does `f`. -/
theorem mem_range_of_zsmul_mem_range {R : Type*} [CommRing R] [IsIntegrallyClosed R]
    {ι : R →+* Hom W W} (hι : Function.Injective ι) {f : Hom W W} {N : ℤ} (hN : N ≠ 0)
    (hf : N • f ∈ Set.range ι) : f ∈ Set.range ι := by
  obtain ⟨z, hz⟩ := hf
  have := hι.isDomain ι
  set t := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1
  set d : ℤ := (f.degree : ℤ)
  -- `z = N f` is a root of `X² - N t X + N² d`, as `f` is a root of `X² - t X + d`
  have hz2 : z * z = (N * t : ℤ) • z - (N ^ 2 * d : ℤ) • 1 := by
    refine hι ?_
    rw [_root_.map_mul, _root_.map_sub, _root_.map_zsmul, _root_.map_zsmul, _root_.map_one, hz,
      smul_mul_smul_comm, mul_self_eq_polar_smul_sub_degree]
    module
  -- so `z / N` is a root of `X² - t X + d` in the fraction field, hence lies in `R`
  have hNR : (N : R) ≠ 0 := fun h ↦ hN <| by
    simpa using congrArg ι h
  have hNK : (N : FractionRing R) ≠ 0 := by
    rw [← _root_.map_intCast (algebraMap R (FractionRing R))]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hNR
  have hint : IsIntegral R (algebraMap R (FractionRing R) z / N) := by
    refine ⟨.X ^ 2 - .C (t : R) * .X + .C (d : R), by monicity!, ?_⟩
    have hzK := congrArg (algebraMap R (FractionRing R)) hz2
    simp only [_root_.map_mul, _root_.map_sub, zsmul_eq_mul, mul_one, _root_.map_intCast,
      _root_.map_pow, Int.cast_mul, Int.cast_pow] at hzK
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [_root_.map_intCast]
    field_simp
    linear_combination hzK
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hzy : z = N * y := IsFractionRing.injective R (FractionRing R) <| by
    rw [_root_.map_mul, hy, _root_.map_intCast, mul_div_cancel₀ _ hNK]
  refine ⟨y, smul_right_injective _ hN (?_ : N • ι y = N • f)⟩
  rw [← hz, hzy, _root_.map_mul, _root_.map_intCast, ← zsmul_eq_mul]

/-- **Twice an endomorphism minus its trace is anti-self-dual**: `(2f - t)^ = -(2f - t)`. -/
theorem dual_two_nsmul_sub_polar_smul_one (f : Hom W W) :
    (2 • f - QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 • 1).dual =
      -(2 • f - QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 • 1) := by
  rw [dual_sub, dual_nsmul, dual_zsmul, dual_eq_polar_smul_one_sub, one_def, dual_id]
  abel

/-- **An anti-self-dual endomorphism squares to minus its degree**: if `x̂ = -x`, then
`x² = -x x̂ = -deg x`. -/
theorem mul_self_eq_neg_degree_of_dual_eq_neg {x : Hom W W} (hx : x.dual = -x) :
    x * x = -((x.degree : ℤ) • 1) := by
  have h := x.comp_dual_self
  rw [hx, comp_neg, ← mul_def, ← one_def, ← natCast_zsmul] at h
  rw [← h, neg_neg]

/-- **The self-dual endomorphisms are the integers**: `f̂ = f` exactly when `f = [n]` for an integer
`n`. -/
theorem dual_eq_self_iff {f : Hom W W} :
    f.dual = f ↔ f ∈ Set.range ((↑) : ℤ → Hom W W) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- `f̂ = t - f` for the trace `t`, so `2f = t`, and the integers are saturated in `End W`
    refine mem_range_of_zsmul_mem_range (ι := Int.castRingHom (Hom W W)) Int.cast_injective
      two_ne_zero ⟨QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1, ?_⟩
    rw [two_smul, eq_sub_iff_add_eq.mp (h.symm.trans (dual_eq_polar_smul_one_sub f)), eq_intCast,
      zsmul_one]
  · rintro ⟨n, rfl⟩
    rw [← zsmul_one, dual_zsmul, one_def, dual_id]

/-- **The trace of an endomorphism is bounded by its degree**: `t² ≤ 4 deg f`, where `t` is the
trace of `f`. This is the Cauchy–Schwarz inequality for the degree at `f` and `1`
(Silverman V.1.2). -/
theorem sq_polar_degree_le_four_mul_degree (f : Hom W W) :
    QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 ^ 2 ≤ 4 * f.degree := by
  have h := sq_polar_degree_le_four_mul_degree_mul_degree f 1
  rwa [one_def, degree_id, Nat.cast_one, mul_one, ← one_def] at h

/-- **The characteristic polynomial `X² - t X + deg f` of an endomorphism has a double root exactly
for the integers**: `t² = 4 deg f`, the equality case of
`TauCeti.Isogeny.Hom.sq_polar_degree_le_four_mul_degree`, holds exactly when `f = [n]` for an
integer `n`. -/
theorem sq_polar_degree_eq_four_mul_degree_iff {f : Hom W W} :
    QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 ^ 2 = 4 * f.degree ↔
      f ∈ Set.range ((↑) : ℤ → Hom W W) := by
  -- both sides say that `f - f̂ = 2f - t`, whose square is `t² - 4 deg f`, vanishes
  have hsq : (f - f.dual) * (f - f.dual) =
      (QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 ^ 2 - 4 * f.degree) • 1 := by
    rw [dual_eq_polar_smul_one_sub]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    linear_combination (norm := module) (4 : ℤ) • mul_self_eq_polar_smul_sub_degree f
  rw [← dual_eq_self_iff, eq_comm (a := f.dual), ← sub_eq_zero (a := f), ← mul_self_eq_zero, hsq,
    smul_eq_zero_iff_left one_ne_zero, sub_eq_zero]

/-- **An endomorphism of degree one has trace of absolute value at most two**: `|t| ≤ 2`, as
`t² ≤ 4 deg f = 4`. This applies to every automorphism. -/
theorem abs_polar_degree_le_two_of_degree_eq_one {f : Hom W W} (hf : f.degree = 1) :
    |QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1| ≤ 2 := by
  have h := sq_polar_degree_le_four_mul_degree f
  rw [hf, Nat.cast_one, mul_one] at h
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Endomorphism

end TauCeti.Isogeny.Hom

end
