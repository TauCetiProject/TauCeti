/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Linearization
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Star
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic

/-!
# The commutator product is a submersion along the coprime relation set

The twisted relation set `TauCeti.relationSet r ζ g` is the fibre over `ζ • 1` of the commutator
product `(A₁, B₁, …, A_g, B_g) ↦ ⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆` on `SU(r)^{2g}`. On unitary matrices
`A⁻¹ = Aᴴ`, so the commutator product extends to all matrix tuples as the polynomial map

`y ↦ ∏ⱼ Aⱼ Bⱼ Aⱼᴴ Bⱼᴴ`

(`TauCeti.GaugeModuli.matrixCommutatorProduct`), which agrees with `TauCeti.commutatorProduct` on
`SU(r)^{2g}` (`TauCeti.GaugeModuli.matrixCommutatorProduct_coe`). This file computes its Fréchet
derivative, over `ℝ`, along the tangent space of `SU(r)^{2g}`.

The tangent space of `SU(r)` at `A` is `A 𝔰𝔲(r)`, the left translate of the Lie algebra of
trace-free skew-Hermitian matrices. In the direction `(Aⱼ ξⱼ, Bⱼ ηⱼ)` with `ξⱼ, ηⱼ`
skew-Hermitian, the derivative of the commutator product at `x` is `L_x(ξ, η) P(x)`, where `L_x` is
the linearized relation `TauCeti.commutatorProductLinearization x`
(`TauCeti.GaugeModuli.fderiv_matrixCommutatorProduct_mul`). When the trace-free centralizer of `x`
vanishes, `L_x` maps `𝔰𝔲(r)^{2g}` onto `𝔰𝔲(r)`
(`TauCeti.commutatorProductLinearizationSpecialUnitary_surjective`). Hence the derivative maps the
tangent space of `SU(r)^{2g}` at `x` onto the tangent space `𝔰𝔲(r) P(x)` of `SU(r)` at `P(x)`
(`TauCeti.GaugeModuli.range_fderiv_matrixCommutatorProduct_mul`): the commutator product is a
submersion at `x`. For a primitive `r`-th root of unity `ζ` and `x ∈ relationSet r ζ g` the
hypothesis holds by Schur's lemma and `P(x) = ζ • 1`, so the commutator product is a submersion at
every point of the coprime twisted relation set, onto the tangent space `ζ 𝔰𝔲(r)` of `SU(r)` at
`ζ • 1` (`TauCeti.GaugeModuli.range_fderiv_matrixCommutatorProduct_mul_of_mem_relationSet`). Its
kernel there, the space of first-order deformations of `x` inside the relation set, has real
dimension `(2g - 1)(r² - 1)` (`TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary`).

Matrices carry the `ℓ²` operator norm, as for the smooth structure of `SU(r)` in
`TauCeti.Geometry.Manifold.Instances.Unitary.Special`; to state or use the results,
`open scoped Matrix.Norms.L2Operator` and enable
`attribute [local instance] Matrix.l2OpNormedAlgebraReal`.

## Main definitions

* `TauCeti.GaugeModuli.matrixCommutatorProduct`: the polynomial extension
  `y ↦ ∏ⱼ Aⱼ Bⱼ Aⱼᴴ Bⱼᴴ` of the commutator product to all matrix tuples.

## Main results

* `TauCeti.GaugeModuli.contDiff_matrixCommutatorProduct`: the matrix commutator product is smooth.
* `TauCeti.GaugeModuli.fderiv_matrixCommutatorProduct_mul`: the derivative of the commutator
  product along `SU(r)^{2g}` is the linearized relation, right-translated by the commutator
  product.
* `TauCeti.GaugeModuli.range_fderiv_matrixCommutatorProduct_mul`: at a point with vanishing
  trace-free centralizer, the derivative maps the tangent space of `SU(r)^{2g}` onto the tangent
  space `𝔰𝔲(r) P(x)` of `SU(r)` at the value `P(x)`.
* `TauCeti.GaugeModuli.range_fderiv_matrixCommutatorProduct_mul_of_mem_relationSet`: at a point of
  the coprime twisted relation set, the derivative maps the tangent space of `SU(r)^{2g}` onto the
  tangent space `ζ 𝔰𝔲(r)` of `SU(r)` at `ζ • 1`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §3.
* K. Wehrheim and C. T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, §3 (Theorem 3.3.3).
-/

public section

open Matrix Module
open scoped commutatorElement Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace TauCeti.GaugeModuli

variable {r g : ℕ}

/-- The commutator product extended to all tuples of complex matrices,
`(A₁, B₁, …, A_g, B_g) ↦ ∏ⱼ Aⱼ Bⱼ Aⱼᴴ Bⱼᴴ`. On `SU(r)^{2g}`, where `Aᴴ = A⁻¹`, it is
`TauCeti.commutatorProduct` (`TauCeti.GaugeModuli.matrixCommutatorProduct_coe`). -/
def matrixCommutatorProduct (r g : ℕ)
    (y : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (List.ofFn fun j ↦ (y j).1 * (y j).2 * star (y j).1 * star (y j).2).prod

theorem matrixCommutatorProduct_apply
    (y : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
    matrixCommutatorProduct r g y =
      (List.ofFn fun j ↦ (y j).1 * (y j).2 * star (y j).1 * star (y j).2).prod :=
  (rfl)

/-- The matrix commutator product is smooth: it is a polynomial in the entries and their
conjugates. -/
theorem contDiff_matrixCommutatorProduct {n : WithTop ℕ∞} :
    ContDiff ℝ n (matrixCommutatorProduct r g) := by
  induction g with
  | zero =>
    have h0 : matrixCommutatorProduct r 0 = fun _ ↦ 1 := by
      funext y
      simp [matrixCommutatorProduct_apply]
    rw [h0]
    exact contDiff_const
  | succ g ih =>
    have hsucc : matrixCommutatorProduct r (g + 1) = fun y ↦
        (y 0).1 * (y 0).2 * star (y 0).1 * star (y 0).2 *
          matrixCommutatorProduct r g fun j ↦ y j.succ := by
      funext y
      simp [matrixCommutatorProduct_apply, List.ofFn_succ]
    have hA : ContDiff ℝ n fun y : Fin (g + 1) →
        Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ ↦ (y 0).1 :=
      (contDiff_apply ℝ (fun _ : Fin (g + 1) ↦
        Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) 0).fst
    have hB : ContDiff ℝ n fun y : Fin (g + 1) →
        Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ ↦ (y 0).2 :=
      (contDiff_apply ℝ (fun _ : Fin (g + 1) ↦
        Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) 0).snd
    have hstar := (starL' ℝ : Matrix (Fin r) (Fin r) ℂ ≃L[ℝ] Matrix (Fin r) (Fin r) ℂ).contDiff
      (n := n)
    rw [hsucc]
    exact (((hA.mul hB).mul (hstar.comp hA)).mul (hstar.comp hB)).mul
      (ih.comp (contDiff_pi.mpr fun j ↦ contDiff_apply ℝ _ j.succ))

/-- On `SU(r)^{2g}` the matrix commutator product is the commutator product. -/
@[simp]
theorem matrixCommutatorProduct_coe
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    matrixCommutatorProduct r g (fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ),
      ((x j).2 : Matrix (Fin r) (Fin r) ℂ))) = commutatorProduct r g x := by
  simp [matrixCommutatorProduct_apply, commutatorProduct_apply, List.map_ofFn, Function.comp_def,
    coe_commutatorElement]

/-- The prefix products of commutators, read as matrices. -/
private theorem coe_commutatorPrefix
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (i : ℕ) :
    (commutatorPrefix x i : Matrix (Fin r) (Fin r) ℂ) =
      (((List.finRange g).take i).map fun j ↦ ((x j).1 : Matrix (Fin r) (Fin r) ℂ) *
        (x j).2 * star ((x j).1 : Matrix (Fin r) (Fin r) ℂ) *
          star ((x j).2 : Matrix (Fin r) (Fin r) ℂ)).prod := by
  simp [commutatorPrefix_def, List.ofFn_eq_map, List.map_take,
    Function.comp_def, coe_commutatorElement]

/-- The derivative of a single commutator `(A, B) ↦ A B Aᴴ Bᴴ`. -/
private theorem hasFDerivAt_commutator (A B : Matrix (Fin r) (Fin r) ℂ) :
    ∃ D : (Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) →L[ℝ] Matrix (Fin r) (Fin r) ℂ,
      HasFDerivAt (fun y : Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ ↦
        y.1 * y.2 * star y.1 * star y.2) D (A, B) ∧
      ∀ u w, D (u, w) = u * B * star A * star B + A * w * star A * star B +
        A * B * star u * star B + A * B * star A * star w := by
  have h := ((hasFDerivAt_fst.mul' hasFDerivAt_snd).mul' hasFDerivAt_fst.star).mul'
    hasFDerivAt_snd.star (x := (A, B)) (𝕜 := ℝ)
  refine ⟨_, h, fun u w ↦ ?_⟩
  simp only [Pi.mul_apply, MulOpposite.op_star, smul_add, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
    starL'_apply, smul_eq_mul, ContinuousLinearMap.coe_fst', MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_star, MulOpposite.unop_op]
  noncomm_ring

/-- The per-commutator identity behind `TauCeti.GaugeModuli.fderiv_matrixCommutatorProduct_mul`:
for unitary `P`, `A`, `B` and skew-Hermitian `ξ`, `η`, the derivative of `A B Aᴴ Bᴴ` in the
direction `(A ξ, B η)`, left-multiplied by `P`, is the corresponding term of the linearized
relation right-multiplied by `P A B Aᴴ Bᴴ`. -/
private theorem conj_terms_mul (P A B ξ η : Matrix (Fin r) (Fin r) ℂ) (hP : star P * P = 1)
    (hA : star A * A = 1) (hA' : A * star A = 1) (hB : star B * B = 1)
    (hξ : star ξ = -ξ) (hη : star η = -η) :
    (P * A * ξ * star (P * A) - P * A * B * ξ * star (P * A * B) +
        P * A * B * η * star (P * A * B) -
        P * (A * B * star A * star B) * B * η * star (P * (A * B * star A * star B) * B)) *
      (P * (A * B * star A * star B)) =
    P * (A * ξ * B * star A * star B + A * (B * η) * star A * star B +
      A * B * star (A * ξ) * star B + A * B * star A * star (B * η)) := by
  have hP₁ (X : Matrix (Fin r) (Fin r) ℂ) : star P * (P * X) = X := by
    rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hA₁ (X : Matrix (Fin r) (Fin r) ℂ) : star A * (A * X) = X := by
    rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  have hA₂ (X : Matrix (Fin r) (Fin r) ℂ) : A * (star A * X) = X := by
    rw [← Matrix.mul_assoc, hA', Matrix.one_mul]
  have hB₁ (X : Matrix (Fin r) (Fin r) ℂ) : star B * (B * X) = X := by
    rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
  simp only [star_mul, star_star, hξ, hη, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, hP₁, hA₁, hA₂, hB₁, hB, Matrix.mul_one]
  abel

/-- **The derivative of the commutator product along `SU(r)^{2g}`.** At a tuple
`x = (A₁, B₁, …, A_g, B_g)` in `SU(r)`, in the direction `(Aⱼ ξⱼ, Bⱼ ηⱼ)` with `ξⱼ, ηⱼ`
skew-Hermitian, the derivative of the commutator product is `L_x(ξ, η) P(x)`, where `L_x` is the
linearized relation `TauCeti.commutatorProductLinearization x` and `P(x)` the commutator product. -/
theorem fderiv_matrixCommutatorProduct_mul
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    {ξ η : Fin g → Matrix (Fin r) (Fin r) ℂ} (hξ : ∀ j, star (ξ j) = -ξ j)
    (hη : ∀ j, star (η j) = -η j) :
    fderiv ℝ (matrixCommutatorProduct r g)
        (fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ), ((x j).2 : Matrix (Fin r) (Fin r) ℂ)))
        (fun j ↦ ((x j).1 * ξ j, (x j).2 * η j)) =
      commutatorProductLinearization x (fun j ↦ (ξ j, η j)) * commutatorProduct r g x := by
  set y := fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ), ((x j).2 : Matrix (Fin r) (Fin r) ℂ))
  -- The commutator product is the list product composed with the map to the commutators.
  set F := fun (z : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) (j : Fin g) ↦
    (z j).1 * (z j).2 * star (z j).1 * star (z j).2 with hF_def
  have hPF : matrixCommutatorProduct r g =
      (fun c : Fin g → Matrix (Fin r) (Fin r) ℂ ↦ ((List.finRange g).map c).prod) ∘ F := by
    funext z
    simp [matrixCommutatorProduct_apply, List.ofFn_eq_map, hF_def]
  choose D hD hDv using fun j : Fin g ↦ hasFDerivAt_commutator ((x j).1 : Matrix (Fin r) (Fin r) ℂ)
    ((x j).2 : Matrix (Fin r) (Fin r) ℂ)
  have hF : HasFDerivAt F (ContinuousLinearMap.pi fun j ↦ (D j).comp (ContinuousLinearMap.proj j))
      y := hasFDerivAt_pi.mpr fun j ↦ by
    -- Elaborate the chain rule first: against the expected type, unification cannot split the
    -- `j`-th component of `F` into the commutator map after evaluation at `j`.
    have h := (hD j).comp y (hasFDerivAt_apply (𝕜 := ℝ) j y)
    exact h
  rw [hPF, ((hasFDerivAt_list_prod_finRange' (𝕜 := ℝ)).comp y hF).fderiv,
    commutatorProductLinearization_apply, Finset.sum_mul]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Split the commutator product at the `i`-th commutator.
  have hprod : (commutatorProduct r g x : Matrix (Fin r) (Fin r) ℂ) =
      (commutatorPrefix x i : Matrix (Fin r) (Fin r) ℂ) * F y i *
        ((List.drop (i + 1) (List.finRange g)).map (F y)).prod := by
    rw [← matrixCommutatorProduct_coe, hPF, Function.comp_apply,
      ← List.prod_take_mul_prod_drop _ i, ← List.map_take, ← List.map_drop,
      List.drop_eq_getElem_cons (by simp), coe_commutatorPrefix]
    simp [hF_def, Matrix.mul_assoc, y]
  rw [hprod, commutatorPrefix_succ]
  simp only [smul_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hDv, Submonoid.coe_mul,
    coe_commutatorElement, ← coe_commutatorPrefix, hF_def, y]
  have hU (u : specialUnitaryGroup (Fin r) ℂ) : star (u : Matrix (Fin r) (Fin r) ℂ) * u = 1 :=
    Unitary.star_mul_self_of_mem (specialUnitaryGroup_le_unitaryGroup u.property)
  have hU' (u : specialUnitaryGroup (Fin r) ℂ) :
      (u : Matrix (Fin r) (Fin r) ℂ) * star (u : Matrix (Fin r) (Fin r) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem (specialUnitaryGroup_le_unitaryGroup u.property)
  rw [← Matrix.mul_assoc, ← conj_terms_mul _ _ _ _ _ (hU (commutatorPrefix x i)) (hU (x i).1)
    (hU' (x i).1) (hU (x i).2) (hξ i) (hη i)]
  simp only [Matrix.mul_assoc]

/-- **The commutator product is a submersion at a point with vanishing trace-free centralizer.**
Let `x = (A₁, B₁, …, A_g, B_g)` be a tuple in `SU(r)` such that the only trace-free matrix
commuting with every `Aⱼ` and `Bⱼ` is `0`. The derivative of the commutator product at `x` maps the
tangent space `{(Aⱼ ξⱼ, Bⱼ ηⱼ) | ξⱼ, ηⱼ ∈ 𝔰𝔲(r)}` of `SU(r)^{2g}` onto the tangent space
`𝔰𝔲(r) P(x)` of `SU(r)` at the value `P(x)`. -/
theorem range_fderiv_matrixCommutatorProduct_mul
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hcent : ∀ Y : Matrix (Fin r) (Fin r) ℂ, (∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) → Y.trace = 0 → Y = 0) :
    Set.range (fun w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r) ↦
      fderiv ℝ (matrixCommutatorProduct r g)
        (fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ), ((x j).2 : Matrix (Fin r) (Fin r) ℂ)))
        (fun j ↦ ((x j).1 * ((w j).1 : Matrix (Fin r) (Fin r) ℂ),
          (x j).2 * ((w j).2 : Matrix (Fin r) (Fin r) ℂ)))) =
      Set.range fun Z : specialUnitaryLieAlgebra (Fin r) ↦
        (Z : Matrix (Fin r) (Fin r) ℂ) * commutatorProduct r g x := by
  have hval (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :
      fderiv ℝ (matrixCommutatorProduct r g)
          (fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ), ((x j).2 : Matrix (Fin r) (Fin r) ℂ)))
          (fun j ↦ ((x j).1 * ((w j).1 : Matrix (Fin r) (Fin r) ℂ),
            (x j).2 * ((w j).2 : Matrix (Fin r) (Fin r) ℂ))) =
        (commutatorProductLinearizationSpecialUnitary x w : Matrix (Fin r) (Fin r) ℂ) *
          commutatorProduct r g x := by
    rw [fderiv_matrixCommutatorProduct_mul x (fun j ↦ star_coe_specialUnitaryLieAlgebra _)
        (fun j ↦ star_coe_specialUnitaryLieAlgebra _),
      coe_commutatorProductLinearizationSpecialUnitary_apply]
  simp only [hval]
  exact (commutatorProductLinearizationSpecialUnitary_surjective hcent).range_comp
    (fun Z : specialUnitaryLieAlgebra (Fin r) ↦
      (Z : Matrix (Fin r) (Fin r) ℂ) * commutatorProduct r g x)

/-- **The commutator product is a submersion along the coprime relation set.** Let `ζ` be a
primitive `r`-th root of unity and `x = (A₁, B₁, …, A_g, B_g)` a point of `relationSet r ζ g`. The
derivative of the commutator product at `x` maps the tangent space
`{(Aⱼ ξⱼ, Bⱼ ηⱼ) | ξⱼ, ηⱼ ∈ 𝔰𝔲(r)}` of `SU(r)^{2g}` onto the tangent space `ζ 𝔰𝔲(r)` of `SU(r)` at
the value `ζ • 1`. -/
theorem range_fderiv_matrixCommutatorProduct_mul_of_mem_relationSet {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r)
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) :
    Set.range (fun w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r) ↦
      fderiv ℝ (matrixCommutatorProduct r g)
        (fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ), ((x j).2 : Matrix (Fin r) (Fin r) ℂ)))
        (fun j ↦ ((x j).1 * ((w j).1 : Matrix (Fin r) (Fin r) ℂ),
          (x j).2 * ((w j).2 : Matrix (Fin r) (Fin r) ℂ)))) =
      Set.range fun Z : specialUnitaryLieAlgebra (Fin r) ↦ ζ • (Z : Matrix (Fin r) (Fin r) ℂ) := by
  simp only [range_fderiv_matrixCommutatorProduct_mul
    (eq_zero_of_commute_relationSet_of_trace_eq_zero hζ hx), mem_relationSet.mp hx,
    Matrix.mul_smul, Matrix.mul_one]

end TauCeti.GaugeModuli
