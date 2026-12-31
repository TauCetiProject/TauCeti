/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Commutator
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.PositiveCone
public import TauCeti.LinearAlgebra.ExteriorPower.AlmostComplexType
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.ComplexContraction.TypeShift

/-!
# The curvature commutator `[γ, Λ]` and its lower bound on `(n,q)`-forms

Let `V` be a real inner product space of dimension `2n` with an orthogonal almost complex
structure `J`, Kähler two-vector `ω` and dual Lefschetz operator `Λ`
(`TauCeti.AlmostComplexStructure.dualLefschetz`). For a two-vector `γ ∈ ⋀² V`, exterior
multiplication `L_γ = γ ∧ ·` and `Λ` have the commutator

  `[L_γ, Λ] = L_γ Λ - Λ L_γ`

on `⋀ᵏ⁺² V` (`TauCeti.AlmostComplexStructure.curvatureCommutator`). For `γ = iΘ` the curvature
form of a Hermitian line bundle, this is the zeroth-order curvature term of the Akizuki–Nakano
(Bochner–Kodaira–Nakano) identity `Δ'' = Δ' + [iΘ, Λ]` on a Kähler manifold. It is linear in `γ`,
and for `γ = ω` it is the scalar `[L, Λ] = (k + 2 - n) Id` of the Lefschetz algebra
(`TauCeti.AlmostComplexStructure.curvatureCommutator_kahlerForm`).

The main result is the pointwise **curvature lower bound**, the scalar case of the estimate behind
the Nakano and Kodaira vanishing theorems (Demailly, Chapter VII): if the real `(1,1)`-form `γ`
satisfies `γ ≥ a ω`, that is, `γ - a ω` lies in the cone of positive `(1,1)`-forms
(`TauCeti.AlmostComplexStructure.positiveCone`), then on every form `u` of type `(n,q)`,

  `⟨[γ, Λ] u, u⟩ ≥ q a |u|²`

(`TauCeti.AlmostComplexStructure.mul_sesqComplexification_le_baseChange_curvatureCommutator`).
Forms are represented by complexified multivectors through the metric, which exchanges the
types, so a form of type `(n,q)` is a complexified `(n + q)`-vector of type `(q,n)`
(`TauCeti.isOfType_complexAlternatingFormEquiv_iff`), and `⟨·, ·⟩` is the Hermitian Gram product
`LinearMap.BilinForm.sesqComplexification`, conjugate-linear in the first argument. The inequality
holds in the order of `ℂ` (`ComplexOrder`), so it also says that `⟨[γ, Λ] u, u⟩` is real. The
bound is stated for multivectors of degree at least two; when `n` and `q` are positive this covers
every degree `n + q`.

**Complex lines.** For a real vector `v`, write `ε_v` for exterior multiplication and `ι_v` for
contraction by `⟪v, ·⟫`. From `[Λ, ε_u] = ι_{J u}`
(`TauCeti.AlmostComplexStructure.dualLefschetz_comp_wedgeLeft_sub`), the commutator of a
decomposable two-vector is `[u ∧ w, Λ] = -(ε_u ι_{J w} + ι_{J u} ε_w)`
(`TauCeti.AlmostComplexStructure.curvatureCommutator_ιMulti_two`), so for the complex line
`v ∧ J v` it is

  `[v ∧ J v, Λ] = ε_v ι_v - ι_{J v} ε_{J v}`

(`TauCeti.AlmostComplexStructure.curvatureCommutator_ιMulti_two_self`). Complexify and split
`v = v^(1,0) + v^(0,1)`, with `e_θ` the wedge and `i_θ` the contraction by a complex vector. If
`e_{v^(0,1)} u = 0`, the anticommutators of wedge and contraction by the two parts of `v`
(`TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_holomorphicPart_self`
and its companions) reduce it to

  `[v ∧ J v, Λ] u = 2 e_{v^(1,0)} i_{v^(1,0)} u`

(`TauCeti.AlmostComplexStructure.baseChange_curvatureCommutator_ιMulti_two_apply_of_eq_zero`), so
`⟨[v ∧ J v, Λ] u, u⟩ = 2 |i_{v^(1,0)} u|² ≥ 0`. A complexified multivector `u` of type `(q,n)`
satisfies `e_{v^(0,1)} u = 0`, because `e_{v^(0,1)} u` has type `(q, n + 1)` and there are no
nonzero multivectors of type `(q, n + 1)` in dimension `2n`
(`exteriorPower.typeSubmodule_eq_bot_of_finrank_lt_two_mul_right`). Finally a positive
`(1,1)`-form is a nonnegative combination `(1/2) ∑ᵢ μᵢ bᵢ ∧ J bᵢ` of complex lines
(`TauCeti.AlmostComplexStructure.exists_eq_smul_sum_of_mem_positiveCone`), so
`[γ, Λ] = a [ω, Λ] + (1/2) ∑ᵢ μᵢ [bᵢ ∧ J bᵢ, Λ]`, and `[ω, Λ] = q` on type `(q,n)`.

## Main definitions

* `TauCeti.AlmostComplexStructure.curvatureCommutator J k`: the commutator `[L_γ, Λ]` on
  `⋀ᵏ⁺² V`, linear in the two-vector `γ`.

## Main results

In the namespace `TauCeti.AlmostComplexStructure`, for an orthogonal `J`:

* `curvatureCommutator_kahlerForm`: `[L, Λ] = (k + 2 - dim V / 2) Id` on `⋀ᵏ⁺² V`.
* `curvatureCommutator_ιMulti_two`: `[u ∧ w, Λ] = -(ε_u ι_{J w} + ι_{J u} ε_w)`.
* `curvatureCommutator_ιMulti_two_self`: `[v ∧ J v, Λ] = ε_v ι_v - ι_{J v} ε_{J v}`.
* `baseChange_curvatureCommutator_ιMulti_two_apply_of_eq_zero`:
  `[v ∧ J v, Λ] u = 2 e_{v^(1,0)} i_{v^(1,0)} u` when `e_{v^(0,1)} u = 0`.
* `mul_sesqComplexification_le_baseChange_curvatureCommutator`: the curvature lower bound
  `⟨[γ, Λ] u, u⟩ ≥ q a |u|²` on forms of type `(n,q)` when `γ ≥ a ω`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5 (the pointwise
  Lefschetz algebra), and Chapter VII (the Bochner–Kodaira–Nakano identity, its curvature term
  `[iΘ, Λ]` and the vanishing theorems).
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace TensorProduct ComplexOrder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti.AlmostComplexStructure

/-! ### The curvature commutator -/

variable (J : AlmostComplexStructure V)

/-- The **curvature commutator** `[L_γ, Λ] = L_γ Λ - Λ L_γ` on `⋀ᵏ⁺² V` of exterior multiplication
`L_γ = γ ∧ ·` by a two-vector `γ` with the dual Lefschetz operator `Λ`, as a linear map of `γ`.
For `γ` the curvature form `iΘ` of a Hermitian line bundle this is the curvature term of the
Akizuki–Nakano identity `Δ'' = Δ' + [iΘ, Λ]`. -/
def curvatureCommutator (k : ℕ) : ⋀[ℝ]^2 V →ₗ[ℝ] Module.End ℝ (⋀[ℝ]^(k + 2) V) where
  toFun γ := (wedge ℝ V k 2).flip γ ∘ₗ J.dualLefschetz k -
    J.dualLefschetz (k + 2) ∘ₗ (wedge ℝ V (k + 2) 2).flip γ
  map_add' γ γ' := by
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
    abel
  map_smul' c γ := by
    simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply, smul_sub]

/-- `[L_γ, Λ] x = γ ∧ Λ x - Λ (γ ∧ x)`. -/
@[simp]
theorem curvatureCommutator_apply_apply (k : ℕ) (γ : ⋀[ℝ]^2 V) (x : ⋀[ℝ]^(k + 2) V) :
    J.curvatureCommutator k γ x =
      wedge ℝ V k 2 (J.dualLefschetz k x) γ - J.dualLefschetz (k + 2) (wedge ℝ V (k + 2) 2 x γ) :=
  (rfl)

variable {J} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

/-- **`[L, Λ] = (k + 2 - n) Id` on `⋀ᵏ⁺² V`**, where `dim V = 2n`: the curvature commutator of the
Kähler two-vector is the negative of `[Λ, L] = (n - k - 2) Id`. -/
theorem curvatureCommutator_kahlerForm (k : ℕ) :
    J.curvatureCommutator k J.kahlerForm = ((k : ℝ) + 2 - finrank ℝ V / 2) • LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  have h := dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz hJ k x
  rw [lefschetz_eq_wedge, lefschetz_eq_wedge] at h
  rw [curvatureCommutator_apply_apply, ← neg_sub, h, LinearMap.smul_apply, LinearMap.id_apply,
    ← neg_smul]
  congr 1
  ring

/-- **The curvature commutator of a decomposable two-vector**: for an orthogonal `J` and vectors
`u, w`, `[u ∧ w, Λ] = -(ε_u ι_{J w} + ι_{J u} ε_w)` on `⋀ᵏ⁺² V`, where `ε_u` is exterior
multiplication by `u` and `ι_u` the contraction by `⟪u, ·⟫`. -/
theorem curvatureCommutator_ιMulti_two (k : ℕ) (u w : V) :
    J.curvatureCommutator k (ιMulti ℝ 2 ![u, w]) =
      -(ExteriorAlgebra.wedgeLeft u (k + 1) ∘ₗ koszulDifferential (innerₗ V (J w)) (k + 1) +
        koszulDifferential (innerₗ V (J u)) (k + 2) ∘ₗ ExteriorAlgebra.wedgeLeft w (k + 2)) := by
  refine LinearMap.ext fun x ↦ ?_
  -- Exterior multiplication by the even element `u ∧ w` is `ε_u ε_w`, on either side.
  have hwedge (m : ℕ) (y : ⋀[ℝ]^m V) : wedge ℝ V m 2 y (ιMulti ℝ 2 ![u, w]) =
      ExteriorAlgebra.wedgeLeft u (m + 1) (ExteriorAlgebra.wedgeLeft w m y) := by
    refine Subtype.ext ?_
    rw [coe_wedge, ExteriorAlgebra.coe_wedgeLeft_apply, ExteriorAlgebra.coe_wedgeLeft_apply,
      ← mul_assoc, ← coe_ιMulti_two, ((Subalgebra.mem_center_iff.1
        (TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even (ιMulti ℝ 2 ![u, w]).property
          even_two)) y)]
  -- `Λ (u ∧ y) = u ∧ Λ y + ι_{J u} y` with `y = w ∧ x`, and `Λ (w ∧ x) = w ∧ Λ x + ι_{J w} x`.
  have h₁ := LinearMap.congr_fun (dualLefschetz_comp_wedgeLeft_sub hJ u (k + 1))
    (ExteriorAlgebra.wedgeLeft w (k + 2) x)
  have h₂ := LinearMap.congr_fun (dualLefschetz_comp_wedgeLeft_sub hJ w k) x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h₁ h₂
  rw [curvatureCommutator_apply_apply, hwedge, hwedge,
    sub_eq_iff_eq_add.1 h₁, sub_eq_iff_eq_add.1 h₂]
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  abel

/-- **The curvature commutator of a complex line**: for an orthogonal `J` and a vector `v`,
`[v ∧ J v, Λ] = ε_v ι_v - ι_{J v} ε_{J v}` on `⋀ᵏ⁺² V`, where `ε_u` is exterior multiplication by
`u` and `ι_u` the contraction by `⟪u, ·⟫`. -/
theorem curvatureCommutator_ιMulti_two_self (k : ℕ) (v : V) :
    J.curvatureCommutator k (ιMulti ℝ 2 ![v, J v]) =
      ExteriorAlgebra.wedgeLeft v (k + 1) ∘ₗ koszulDifferential (innerₗ V v) (k + 1) -
        koszulDifferential (innerₗ V (J v)) (k + 2) ∘ₗ ExteriorAlgebra.wedgeLeft (J v) (k + 2) := by
  rw [curvatureCommutator_ιMulti_two hJ, apply_apply, map_neg, koszulDifferential_neg,
    LinearMap.comp_neg, neg_add, neg_neg, sub_eq_add_neg]

/-- **The curvature commutator of a complex line on forms of full holomorphic degree.** For an
orthogonal `J`, a vector `v` and a complexified multivector `x` with `v^(0,1) ∧ x = 0`, the
complexified commutator is `[v ∧ J v, Λ] x = 2 e_{v^(1,0)} i_{v^(1,0)} x`, where `e_θ` is exterior
multiplication and `i_θ` contraction by a complex vector. -/
theorem baseChange_curvatureCommutator_ιMulti_two_apply_of_eq_zero (k : ℕ) (v : V)
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V} (hx : complexWedgeLeft (k + 2) (J.antiholomorphicPart v) x = 0) :
    (J.curvatureCommutator k (ιMulti ℝ 2 ![v, J v])).baseChange ℂ x =
      (2 : ℂ) • complexWedgeLeft (k + 1) (J.holomorphicPart v)
        (complexContraction (k + 1) (J.holomorphicPart v) x) := by
  -- The complexified real operators, in terms of the two parts of `v` and of `J v`.
  have hv : (1 : ℂ) ⊗ₜ[ℝ] v = J.holomorphicPart v + J.antiholomorphicPart v :=
    (J.holomorphicPart_add_antiholomorphicPart v).symm
  have hJv : (1 : ℂ) ⊗ₜ[ℝ] J v =
      Complex.I • J.holomorphicPart v - Complex.I • J.antiholomorphicPart v := by
    rw [← J.holomorphicPart_add_antiholomorphicPart (J v), holomorphicPart_apply_apply,
      antiholomorphicPart_apply_apply, neg_smul, sub_eq_add_neg]
  have hwedge (n : ℕ) (u : V) :
      (ExteriorAlgebra.wedgeLeft u n).baseChange ℂ = complexWedgeLeft n ((1 : ℂ) ⊗ₜ[ℝ] u) := by
    rw [complexWedgeLeft_tmul, one_smul]
  have hcontr (n : ℕ) (u : V) :
      (koszulDifferential (innerₗ V u) n).baseChange ℂ =
        complexContraction n ((1 : ℂ) ⊗ₜ[ℝ] u) := by
    rw [complexContraction_tmul, map_one, one_smul]
  -- The anticommutators of wedge and contraction by the parts of `v`, evaluated at `x`.
  have hθθ := LinearMap.congr_fun
    (J.complexWedgeLeft_comp_complexContraction_add_holomorphicPart_self hJ (k + 1) v) x
  have hθ'θ' := LinearMap.congr_fun
    (J.complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_self hJ (k + 1) v) x
  have hθθ' := LinearMap.congr_fun
    (J.complexWedgeLeft_comp_complexContraction_add_holomorphicPart_antiholomorphicPart hJ
      (k + 1) v v) x
  have hθ'θ := LinearMap.congr_fun
    (J.complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_holomorphicPart hJ
      (k + 1) v v) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.zero_apply, hx, map_zero, add_zero] at hθθ hθ'θ' hθθ' hθ'θ
  rw [curvatureCommutator_ιMulti_two_self hJ, LinearMap.baseChange_sub, LinearMap.baseChange_comp,
    LinearMap.baseChange_comp, hwedge, hwedge, hcontr, hcontr, hv, hJv]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_add, map_sub, map_smul,
    LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, hx,
    smul_zero, sub_zero, Complex.conj_I, neg_smul, LinearMap.neg_apply, smul_neg, neg_neg,
    sub_neg_eq_add, smul_add, smul_smul, Complex.I_mul_I]
  linear_combination (norm := module) (-1 : ℂ) • hθθ + hθ'θ' + hθθ' + hθ'θ

/-- **Forms of type `(n,q)` have full holomorphic degree.** In dimension at most `2n`, for an
orthogonal `J`, exterior multiplication by the `(0,1)`-part of a vector kills the complexified
multivectors of type `(q,n)`, the metric duals of the forms of type `(n,q)`: the product would
have type `(q, n + 1)`. -/
theorem complexWedgeLeft_antiholomorphicPart_eq_zero_of_mem_typeSubmodule {n q k : ℕ}
    (hn : finrank ℝ V ≤ 2 * n) (v : V) {x : ℂ ⊗[ℝ] ⋀[ℝ]^k V}
    (hx : x ∈ typeSubmodule k J.toLinearMap q n) :
    complexWedgeLeft k (J.antiholomorphicPart v) x = 0 := by
  have hmem := complexWedgeLeft_mem_typeSubmodule_add_one_right
    (J.antiholomorphicPart_mem_eigenspace_baseChange_neg_I v) hx
  have hbot := typeSubmodule_eq_bot_of_finrank_lt_two_mul_right (k := k + 1) (p := q) (q := n + 1)
    (J := LinearMap.toContinuousLinearMap J.toLinearMap) (inner_apply_left hJ)
    (fun w ↦ apply_apply J w) (by omega)
  rw [LinearMap.coe_toContinuousLinearMap] at hbot
  rwa [hbot, Submodule.mem_bot] at hmem

/-- **The curvature lower bound on forms of type `(n,q)`**, the scalar case of the curvature
estimate behind the Nakano vanishing theorem (Demailly, Chapter VII). Let `V` have dimension `2n`
with an orthogonal `J`, and let the real `(1,1)`-form `γ` satisfy `γ ≥ a ω`, that is, `γ - a ω` is
a positive `(1,1)`-form. Then for every complexified `(k + 2)`-vector `x` of type `(q,n)`, the
metric dual of a form of type `(n,q)`,

`q a ⟨x, x⟩ ≤ ⟨[γ, Λ] x, x⟩`

for the Hermitian Gram product `⟨·, ·⟩`, in the order of `ℂ`. -/
theorem mul_sesqComplexification_le_baseChange_curvatureCommutator {γ : ⋀[ℝ]^2 V} {a : ℝ}
    (hγ : γ - a • J.kahlerForm ∈ J.positiveCone) {n q k : ℕ} (hn : finrank ℝ V = 2 * n)
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V} (hx : x ∈ typeSubmodule (k + 2) J.toLinearMap q n) :
    ((q * a : ℝ) : ℂ) * LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^(k + 2) V)) x x ≤
      LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^(k + 2) V))
        ((J.curvatureCommutator k γ).baseChange ℂ x) x := by
  -- Outside degree `q + n` there are no nonzero vectors of type `(q,n)`.
  by_cases hk : q + n = k + 2
  swap
  · rw [typeSubmodule_eq_bot hk, Submodule.mem_bot] at hx
    simp [hx]
  obtain ⟨b, μ, hμ, hκ⟩ := exists_eq_smul_sum_of_mem_positiveCone hJ hγ
  rw [sub_eq_iff_eq_add'] at hκ
  -- `[γ, Λ] x = q a x + ∑ᵢ μᵢ e_{bᵢ^(1,0)} i_{bᵢ^(1,0)} x`.
  have hω : (k : ℝ) + 2 - finrank ℝ V / 2 = q := by
    have hk' : (q : ℝ) + n = k + 2 := by exact_mod_cast hk
    rw [hn, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hline (i) := baseChange_curvatureCommutator_ιMulti_two_apply_of_eq_zero hJ k (b i)
    (complexWedgeLeft_antiholomorphicPart_eq_zero_of_mem_typeSubmodule hJ hn.le (b i) hx)
  have hr (r : ℝ) (y : ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V) : (r : ℂ) • y = r • y := algebraMap_smul ℂ r y
  have hexp : (J.curvatureCommutator k γ).baseChange ℂ x =
      ((q * a : ℝ) : ℂ) • x + ∑ i, (μ i : ℂ) • complexWedgeLeft (k + 1) (J.holomorphicPart (b i))
        (complexContraction (k + 1) (J.holomorphicPart (b i)) x) := by
    rw [hκ]
    simp only [map_add, map_smul, map_sum, curvatureCommutator_kahlerForm hJ, hω,
      LinearMap.baseChange_add, LinearMap.baseChange_smul, LinearMap.baseChange_sum,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.baseChange_id, LinearMap.id_apply, hline, smul_smul, Finset.smul_sum]
    congr 1
    · rw [hr, mul_comm]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hr, smul_smul]
      congr 1
      push_cast
      ring
  rw [hexp, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    Complex.conj_ofReal, smul_eq_mul, map_sum, LinearMap.sum_apply]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, Complex.conj_ofReal, smul_eq_mul,
    sesqComplexification_complexWedgeLeft]
  exact mul_nonneg (Complex.zero_le_real.2 (hμ i)) ((LinearMap.BilinForm.isPosSemidef_iff.2
    isPosSemidef_inner).sesqComplexification.isNonneg.nonneg _)

end TauCeti.AlmostComplexStructure
