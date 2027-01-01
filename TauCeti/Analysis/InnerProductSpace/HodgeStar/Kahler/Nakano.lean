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
import TauCeti.LinearAlgebra.SesquilinearForm.Complex.PosSemidef

/-!
# The curvature commutator `[γ, Λ]` and the Nakano lower bound on `(n,q)`-forms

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

(`baseChange_curvatureCommutator_ιMulti_two_self_apply_of_complexWedgeLeft_eq_zero`), so
`⟨[v ∧ J v, Λ] u, u⟩ = 2 |i_{v^(1,0)} u|² ≥ 0`. A complexified multivector `u` of type `(q,n)`
satisfies `e_{v^(0,1)} u = 0`, because `e_{v^(0,1)} u` has type `(q, n + 1)` and there are no
nonzero multivectors of type `(q, n + 1)` in dimension `2n`
(`exteriorPower.typeSubmodule_eq_bot_of_finrank_lt_two_mul_right`). Finally a positive
`(1,1)`-form is a nonnegative combination `(1/2) ∑ᵢ μᵢ bᵢ ∧ J bᵢ` of complex lines
(`TauCeti.AlmostComplexStructure.exists_eq_smul_sum_of_mem_positiveCone`), so
`[γ, Λ] = a [ω, Λ] + (1/2) ∑ᵢ μᵢ [bᵢ ∧ J bᵢ, Λ]`, and `[ω, Λ] = q` on type `(q,n)`.

**Bundle-valued forms.** For a Hermitian vector bundle `E`, the curvature `iΘ(E)` is a real
`(1,1)`-form with values in the Hermitian endomorphisms of `E`. Pointwise, in a unitary frame
`(e_j, J e_j)_j` of `V` and a unitary frame `(e_r)_{r : ι}` of the fibre, `E`-valued complexified
multivectors are families `u : ι → ℂ ⊗[ℝ] ⋀ᵏ V`, and
`γ = -2 i ∑ C (j, r) (l, s) e_j^(1,0) ∧ e_l^(0,1) ⊗ (e_s ↦ e_r)` for a matrix `C` indexed by
`κ × ι` (`TauCeti.AlmostComplexStructure.matrixCurvatureWedge`), the coefficient matrix of `γ` in
the unitary frames `√2 e_j^(1,0)` of `V^(1,0)` and `e_r` of `E`. The coefficient `C = 1` is
`ω ⊗ Id_E` (`TauCeti.AlmostComplexStructure.matrixCurvatureWedge_one`), and `γ ≥ a ω ⊗ Id_E` in
the sense of Nakano when `C - a 1` is positive semidefinite (Demailly, Chapter VII,
(6.1)–(6.4)); transposing `C`, which the metric identification of vectors with forms may do,
does not change this condition. On families of type `(q,n)`, the
metric duals of the `E`-valued forms of type `(n,q)`, the commutator is
`([γ, Λ] u)_r = 2 ∑ C (j, r) (l, s) e_{e_j^(1,0)} i_{e_l^(1,0)} u_s`, by the same computation as
for complex lines, so `∑ᵣ ⟨([γ, Λ] u)_r, u_r⟩` is twice the Nakano form of `γ` evaluated on the
contractions `i_{e_j^(1,0)} u_r`. Writing `C - a 1 = ∑ᵢ vᵢ vᵢᴴ` and using the holomorphic number
operator `∑ⱼ 2 e_{e_j^(1,0)} i_{e_j^(1,0)} = q` on type `(q,n)`, the **Nakano curvature bound**
`∑ᵣ ⟨([γ, Λ] u)_r, u_r⟩ ≥ q a ∑ᵣ |u_r|²` follows
(`mul_sum_sesqComplexification_le_sum_sesqComplexification_matrixCurvatureCommutator`, in the
namespace `TauCeti.AlmostComplexStructure`).

## Main definitions

* `TauCeti.AlmostComplexStructure.curvatureCommutator J k`: the commutator `[L_γ, Λ]` on
  `⋀ᵏ⁺² V`, linear in the two-vector `γ`.
* `TauCeti.AlmostComplexStructure.matrixCurvatureWedge J b C m`: exterior multiplication by the
  matrix-valued `(1,1)`-vector with coefficients `C` in the frame `b`.
* `TauCeti.AlmostComplexStructure.matrixCurvatureCommutator J b C k`: its commutator `[γ, Λ]`
  with `Λ` on families `ι → ℂ ⊗[ℝ] ⋀ᵏ⁺² V`.

## Main results

In the namespace `TauCeti.AlmostComplexStructure`, for an orthogonal `J`:

* `curvatureCommutator_kahlerForm`: `[L, Λ] = (k + 2 - dim V / 2) Id` on `⋀ᵏ⁺² V`.
* `curvatureCommutator_ιMulti_two`: `[u ∧ w, Λ] = -(ε_u ι_{J w} + ι_{J u} ε_w)`.
* `curvatureCommutator_ιMulti_two_self`: `[v ∧ J v, Λ] = ε_v ι_v - ι_{J v} ε_{J v}`.
* `baseChange_curvatureCommutator_ιMulti_two_self_apply_of_complexWedgeLeft_eq_zero`:
  `[v ∧ J v, Λ] u = 2 e_{v^(1,0)} i_{v^(1,0)} u` when `e_{v^(0,1)} u = 0`.
* `mul_sesqComplexification_le_baseChange_curvatureCommutator`: the curvature lower bound
  `⟨[γ, Λ] u, u⟩ ≥ q a |u|²` on forms of type `(n,q)` when `γ ≥ a ω`.
* `matrixCurvatureCommutator_apply_of_forall_complexWedgeLeft_eq_zero`:
  `([γ, Λ] u)_r = 2 ∑ C (j, r) (l, s) e_{b_j^(1,0)} i_{b_l^(1,0)} u_s` when every
  `e_{b_j^(0,1)} u_s` vanishes, and `sum_sesqComplexification_matrixCurvatureCommutator`, the
  resulting Hermitian pairing.
* `matrixCurvatureWedge_add`, `matrixCurvatureWedge_sub`, `matrixCurvatureWedge_smul`,
  `matrixCurvatureWedge_zero` and their `matrixCurvatureCommutator` counterparts: both operators
  are linear in the coefficient matrix `C`.
* `matrixCurvatureWedge_one`: in a unitary frame, `C = 1` is `ω ⊗ Id_E`, so `C - c 1` is the
  coefficient matrix of `γ - c ω ⊗ Id_E` (`matrixCurvatureWedge_sub_smul_one`).
* `sum_two_smul_complexWedgeLeft_complexContraction_holomorphicPart`: the holomorphic number
  operator `∑ⱼ 2 e_{e_j^(1,0)} i_{e_j^(1,0)} = q` on type `(q,n)`, in a unitary frame.
* `mul_sum_sesqComplexification_le_sum_sesqComplexification_matrixCurvatureCommutator`: the
  Nakano curvature bound `∑ᵣ ⟨([γ, Λ] u)_r, u_r⟩ ≥ q a ∑ᵣ |u_r|²` on `E`-valued forms of type
  `(n,q)` when `γ ≥ a ω ⊗ Id_E` in the sense of Nakano.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5 (the pointwise
  Lefschetz algebra), and Chapter VII (the Bochner–Kodaira–Nakano identity, its curvature term
  `[iΘ, Λ]`, Nakano positivity (6.1)–(6.4), and the vanishing theorems).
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
theorem baseChange_curvatureCommutator_ιMulti_two_self_apply_of_complexWedgeLeft_eq_zero
    (k : ℕ) (v : V) {x : ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V}
    (hx : complexWedgeLeft (k + 2) (J.antiholomorphicPart v) x = 0) :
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

omit hJ in
/-- **Forms of type `(n,q)` have full holomorphic degree.** In dimension at most `2n`, exterior
multiplication by the `(0,1)`-part of a vector kills the complexified multivectors of type
`(q,n)`, the metric duals of the forms of type `(n,q)`: the product would have type
`(q, n + 1)`. -/
theorem complexWedgeLeft_antiholomorphicPart_eq_zero_of_mem_typeSubmodule {n q k : ℕ}
    (hn : finrank ℝ V ≤ 2 * n) (v : V) {x : ℂ ⊗[ℝ] ⋀[ℝ]^k V}
    (hx : x ∈ typeSubmodule k J.toLinearMap q n) :
    complexWedgeLeft k (J.antiholomorphicPart v) x = 0 := by
  have hmem := complexWedgeLeft_mem_typeSubmodule_add_one_right
    (J.antiholomorphicPart_mem_eigenspace_baseChange_neg_I v) hx
  have hbot := typeSubmodule_eq_bot_of_finrank_lt_two_mul_right (k := k + 1) (p := q) (q := n + 1)
    (apply_apply J) (by omega)
  rwa [hbot, Submodule.mem_bot] at hmem

/-- **`[ω, Λ] = q` on forms of type `(n,q)`**: in dimension `2n`, the complexified curvature
commutator of the Kähler two-vector multiplies every complexified `(k + 2)`-vector of type `(q,n)`,
the metric dual of a form of type `(n,q)`, by `q`. -/
theorem baseChange_curvatureCommutator_kahlerForm_apply_of_mem_typeSubmodule {n q k : ℕ}
    (hn : finrank ℝ V = 2 * n) {x : ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V}
    (hx : x ∈ typeSubmodule (k + 2) J.toLinearMap q n) :
    (J.curvatureCommutator k J.kahlerForm).baseChange ℂ x = (q : ℂ) • x := by
  -- Outside degree `q + n` there are no nonzero vectors of type `(q,n)`.
  by_cases hk : q + n = k + 2
  swap
  · rw [typeSubmodule_eq_bot hk, Submodule.mem_bot] at hx
    simp [hx]
  have hω : (k : ℝ) + 2 - finrank ℝ V / 2 = q := by
    have hk' : (q : ℝ) + n = k + 2 := by exact_mod_cast hk
    rw [hn, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  rw [curvatureCommutator_kahlerForm hJ, hω, LinearMap.baseChange_smul, LinearMap.baseChange_id,
    LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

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
  obtain ⟨b, μ, hμ, hκ⟩ := exists_eq_smul_sum_of_mem_positiveCone hJ hγ
  rw [sub_eq_iff_eq_add'] at hκ
  -- `[γ, Λ] x = q a x + ∑ᵢ μᵢ e_{bᵢ^(1,0)} i_{bᵢ^(1,0)} x`.
  have hline (i) :=
    baseChange_curvatureCommutator_ιMulti_two_self_apply_of_complexWedgeLeft_eq_zero hJ k (b i)
    (complexWedgeLeft_antiholomorphicPart_eq_zero_of_mem_typeSubmodule hn.le (b i) hx)
  have hr (r : ℝ) (y : ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V) : (r : ℂ) • y = r • y := algebraMap_smul ℂ r y
  have hexp : (J.curvatureCommutator k γ).baseChange ℂ x =
      ((q * a : ℝ) : ℂ) • x + ∑ i, (μ i : ℂ) • complexWedgeLeft (k + 1) (J.holomorphicPart (b i))
        (complexContraction (k + 1) (J.holomorphicPart (b i)) x) := by
    rw [hκ]
    simp only [map_add, map_smul, map_sum, LinearMap.baseChange_add, LinearMap.baseChange_smul,
      LinearMap.baseChange_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      baseChange_curvatureCommutator_kahlerForm_apply_of_mem_typeSubmodule hJ hn hx, hline,
      smul_smul, Finset.smul_sum]
    congr 1
    · rw [← hr, smul_smul]
      congr 1
      push_cast
      ring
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

/-! ### Forms with values in a Hermitian vector space -/

namespace TauCeti.AlmostComplexStructure

open Complex

variable (J : AlmostComplexStructure V) {κ ι : Type*} [Fintype κ] [Fintype ι]

omit [FiniteDimensional ℝ V] in
/-- **Exterior multiplication by a matrix-valued `(1,1)`-vector.** Complexified multivectors with
values in a Hermitian vector space `E` with unitary frame `(e_r)_{r : ι}` are families
`u : ι → ℂ ⊗[ℝ] ⋀ᵐ V`. For real vectors `b j` and a matrix `C` indexed by `κ × ι`, this is
exterior multiplication by the `End E`-valued two-vector
`γ = -2 i ∑ C (j, r) (l, s) b_j^(1,0) ∧ b_l^(0,1) ⊗ (e_s ↦ e_r)`. When `(b j, J (b j))_j` is an
orthonormal basis, `C` is the coefficient matrix of `γ` in the unitary frames `√2 b_j^(1,0)` of
`V^(1,0)` and `e_r` of `E`, `C = 1` gives `γ = ω ⊗ Id_E`
(`TauCeti.AlmostComplexStructure.matrixCurvatureWedge_one`), and `γ ≥ a ω ⊗ Id_E` in the sense of
Nakano when `C - a 1` is positive semidefinite. -/
def matrixCurvatureWedge (b : κ → V) (C : Matrix (κ × ι) (κ × ι) ℂ) (m : ℕ) :
    (ι → ℂ ⊗[ℝ] ⋀[ℝ]^m V) →ₗ[ℂ] (ι → ℂ ⊗[ℝ] ⋀[ℝ]^(m + 2) V) :=
  LinearMap.pi fun r ↦ ∑ j, ∑ l, ∑ s, (-2 * I * C (j, r) (l, s)) •
    (complexWedgeLeft (m + 1) (J.holomorphicPart (b j)) ∘ₗ
      complexWedgeLeft m (J.antiholomorphicPart (b l))) ∘ₗ LinearMap.proj s

omit [FiniteDimensional ℝ V] in
/-- `(γ ∧ u)_r = -2 i ∑ C (j, r) (l, s) b_j^(1,0) ∧ b_l^(0,1) ∧ u_s`. -/
@[simp]
theorem matrixCurvatureWedge_apply (b : κ → V) (C : Matrix (κ × ι) (κ × ι) ℂ) (m : ℕ)
    (u : ι → ℂ ⊗[ℝ] ⋀[ℝ]^m V) (r : ι) :
    J.matrixCurvatureWedge b C m u r = ∑ j, ∑ l, ∑ s, (-2 * I * C (j, r) (l, s)) •
      complexWedgeLeft (m + 1) (J.holomorphicPart (b j))
        (complexWedgeLeft m (J.antiholomorphicPart (b l)) (u s)) := by
  simp [matrixCurvatureWedge]

omit [FiniteDimensional ℝ V] in
/-- The matrix-valued `(1,1)`-vector with coefficient matrix `0` is zero. -/
@[simp]
theorem matrixCurvatureWedge_zero (b : κ → V) (m : ℕ) :
    J.matrixCurvatureWedge b (0 : Matrix (κ × ι) (κ × ι) ℂ) m = 0 :=
  LinearMap.ext fun u ↦ funext fun r ↦ by simp

omit [FiniteDimensional ℝ V] in
/-- Exterior multiplication by a matrix-valued `(1,1)`-vector is additive in the coefficient
matrix. -/
theorem matrixCurvatureWedge_add (b : κ → V) (C D : Matrix (κ × ι) (κ × ι) ℂ) (m : ℕ) :
    J.matrixCurvatureWedge b (C + D) m =
      J.matrixCurvatureWedge b C m + J.matrixCurvatureWedge b D m :=
  LinearMap.ext fun u ↦ funext fun r ↦ by
    simp [mul_add, add_smul, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ V] in
/-- Exterior multiplication by a matrix-valued `(1,1)`-vector turns a difference of coefficient
matrices into a difference of operators. -/
theorem matrixCurvatureWedge_sub (b : κ → V) (C D : Matrix (κ × ι) (κ × ι) ℂ) (m : ℕ) :
    J.matrixCurvatureWedge b (C - D) m =
      J.matrixCurvatureWedge b C m - J.matrixCurvatureWedge b D m :=
  LinearMap.ext fun u ↦ funext fun r ↦ by
    simp only [matrixCurvatureWedge_apply, LinearMap.sub_apply, Pi.sub_apply, Matrix.sub_apply,
      mul_sub, sub_smul, Finset.sum_sub_distrib]

omit [FiniteDimensional ℝ V] in
/-- Exterior multiplication by a matrix-valued `(1,1)`-vector is homogeneous in the coefficient
matrix. -/
theorem matrixCurvatureWedge_smul (b : κ → V) (c : ℂ) (C : Matrix (κ × ι) (κ × ι) ℂ) (m : ℕ) :
    J.matrixCurvatureWedge b (c • C) m = c • J.matrixCurvatureWedge b C m :=
  LinearMap.ext fun u ↦ funext fun r ↦ by
    simp [Finset.smul_sum, smul_smul, mul_left_comm]

/-- The **matrix curvature commutator** `[γ, Λ] = γ ∧ Λ · - Λ (γ ∧ ·)` on families
`u : ι → ℂ ⊗[ℝ] ⋀ᵏ⁺² V`, with `γ` the matrix-valued `(1,1)`-vector of
`TauCeti.AlmostComplexStructure.matrixCurvatureWedge` and `Λ` acting on each component. For
`γ = iΘ(E)` the curvature of a Hermitian holomorphic bundle, this is the curvature term of the
Bochner–Kodaira–Nakano identity `Δ'' = Δ' + [iΘ(E), Λ]`. -/
def matrixCurvatureCommutator (b : κ → V) (C : Matrix (κ × ι) (κ × ι) ℂ) (k : ℕ) :
    Module.End ℂ (ι → ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V) :=
  J.matrixCurvatureWedge b C k ∘ₗ LinearMap.piMap (fun _ ↦ (J.dualLefschetz k).baseChange ℂ) -
    LinearMap.piMap (fun _ ↦ (J.dualLefschetz (k + 2)).baseChange ℂ) ∘ₗ
      J.matrixCurvatureWedge b C (k + 2)

/-- `[γ, Λ] u = γ ∧ Λ u - Λ (γ ∧ u)`, componentwise. -/
@[simp]
theorem matrixCurvatureCommutator_apply (b : κ → V) (C : Matrix (κ × ι) (κ × ι) ℂ) (k : ℕ)
    (u : ι → ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V) (r : ι) :
    J.matrixCurvatureCommutator b C k u r =
      J.matrixCurvatureWedge b C k (fun s ↦ (J.dualLefschetz k).baseChange ℂ (u s)) r -
        (J.dualLefschetz (k + 2)).baseChange ℂ (J.matrixCurvatureWedge b C (k + 2) u r) :=
  (rfl)

/-- The matrix curvature commutator with coefficient matrix `0` is zero. -/
@[simp]
theorem matrixCurvatureCommutator_zero (b : κ → V) (k : ℕ) :
    J.matrixCurvatureCommutator b (0 : Matrix (κ × ι) (κ × ι) ℂ) k = 0 := by
  simp [matrixCurvatureCommutator]

/-- The matrix curvature commutator is additive in the coefficient matrix. -/
theorem matrixCurvatureCommutator_add (b : κ → V) (C D : Matrix (κ × ι) (κ × ι) ℂ) (k : ℕ) :
    J.matrixCurvatureCommutator b (C + D) k =
      J.matrixCurvatureCommutator b C k + J.matrixCurvatureCommutator b D k := by
  simp only [matrixCurvatureCommutator, matrixCurvatureWedge_add, LinearMap.add_comp,
    LinearMap.comp_add]
  abel

/-- The matrix curvature commutator turns a difference of coefficient matrices into a difference
of operators. -/
theorem matrixCurvatureCommutator_sub (b : κ → V) (C D : Matrix (κ × ι) (κ × ι) ℂ) (k : ℕ) :
    J.matrixCurvatureCommutator b (C - D) k =
      J.matrixCurvatureCommutator b C k - J.matrixCurvatureCommutator b D k := by
  simp only [matrixCurvatureCommutator, matrixCurvatureWedge_sub, LinearMap.sub_comp,
    LinearMap.comp_sub]
  abel

/-- The matrix curvature commutator is homogeneous in the coefficient matrix. -/
theorem matrixCurvatureCommutator_smul (b : κ → V) (c : ℂ) (C : Matrix (κ × ι) (κ × ι) ℂ)
    (k : ℕ) :
    J.matrixCurvatureCommutator b (c • C) k = c • J.matrixCurvatureCommutator b C k := by
  simp only [matrixCurvatureCommutator, matrixCurvatureWedge_smul, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_sub]

section Orthogonal

variable {J} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

/-- **The commutator of `Λ` with a decomposable `(1,1)`-vector**: for an orthogonal `J`, real
vectors `v`, `w` and a complexified multivector `x` with `w^(0,1) ∧ x = 0`,
`[v^(1,0) ∧ w^(0,1), Λ] x = i e_{v^(1,0)} i_{w^(1,0)} x`. -/
private theorem complexWedgeLeft_complexWedgeLeft_commutator_of_eq_zero (k : ℕ) (v w : V)
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V}
    (hx : complexWedgeLeft (k + 2) (J.antiholomorphicPart w) x = 0) :
    complexWedgeLeft (k + 1) (J.holomorphicPart v)
          (complexWedgeLeft k (J.antiholomorphicPart w) ((J.dualLefschetz k).baseChange ℂ x)) -
        (J.dualLefschetz (k + 2)).baseChange ℂ (complexWedgeLeft (k + 2 + 1) (J.holomorphicPart v)
          (complexWedgeLeft (k + 2) (J.antiholomorphicPart w) x)) =
      I • complexWedgeLeft (k + 1) (J.holomorphicPart v)
        (complexContraction (k + 1) (J.holomorphicPart w) x) := by
  -- `Λ (w^(0,1) ∧ x) = 0`, so `[Λ, e_{w^(0,1)}] = -i i_{w^(1,0)}` gives `w^(0,1) ∧ Λ x`.
  have h := LinearMap.congr_fun
    (baseChange_dualLefschetz_comp_complexWedgeLeft_sub_antiholomorphicPart hJ w k) x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hx, map_zero,
    zero_sub, neg_smul, neg_inj] at h
  rw [hx, map_zero, map_zero, sub_zero, h, map_smul]

/-- **The matrix curvature commutator on forms of full holomorphic degree**: for an orthogonal
`J` and a family `u` with `(b j)^(0,1) ∧ u s = 0` for all `j` and `s`,
`([γ, Λ] u)_r = 2 ∑ C (j, r) (l, s) e_{(b j)^(1,0)} i_{(b l)^(1,0)} u_s`. -/
theorem matrixCurvatureCommutator_apply_of_forall_complexWedgeLeft_eq_zero (b : κ → V)
    (C : Matrix (κ × ι) (κ × ι) ℂ) (k : ℕ) {u : ι → ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V}
    (hu : ∀ s j, complexWedgeLeft (k + 2) (J.antiholomorphicPart (b j)) (u s) = 0) (r : ι) :
    J.matrixCurvatureCommutator b C k u r = ∑ j, ∑ l, ∑ s, (2 * C (j, r) (l, s)) •
      complexWedgeLeft (k + 1) (J.holomorphicPart (b j))
        (complexContraction (k + 1) (J.holomorphicPart (b l)) (u s)) := by
  simp only [matrixCurvatureCommutator_apply, matrixCurvatureWedge_apply, map_sum, map_smul,
    ← Finset.sum_sub_distrib, ← smul_sub,
    complexWedgeLeft_complexWedgeLeft_commutator_of_eq_zero hJ k _ _ (hu _ _),
    smul_smul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  linear_combination (-2 * C (j, r) (l, s)) * I_mul_I

/-- **The Hermitian pairing with the matrix curvature commutator** on forms of full holomorphic
degree: for an orthogonal `J` and a family `u` with `(b j)^(0,1) ∧ u s = 0` for all `j` and `s`,
`∑ᵣ ⟨([γ, Λ] u)_r, u_r⟩ = 2 ∑_{p, p'} conj (C p p') ⟨i_{p'} u_{p'.2}, i_p u_{p.2}⟩`, where `i_p` is
the contraction by `(b p.1)^(1,0)`. This is the Nakano form of `γ` evaluated on the contractions
of `u`. -/
theorem sum_sesqComplexification_matrixCurvatureCommutator (b : κ → V)
    (C : Matrix (κ × ι) (κ × ι) ℂ) (k : ℕ) {u : ι → ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V}
    (hu : ∀ s j, complexWedgeLeft (k + 2) (J.antiholomorphicPart (b j)) (u s) = 0) :
    ∑ r, LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^(k + 2) V))
        (J.matrixCurvatureCommutator b C k u r) (u r) =
      2 * ∑ p : κ × ι, ∑ p' : κ × ι, starRingEnd ℂ (C p p') *
        LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^(k + 1) V))
          (complexContraction (k + 1) (J.holomorphicPart (b p'.1)) (u p'.2))
          (complexContraction (k + 1) (J.holomorphicPart (b p.1)) (u p.2)) := by
  simp only [matrixCurvatureCommutator_apply_of_forall_complexWedgeLeft_eq_zero hJ b C k hu,
    map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    sesqComplexification_complexWedgeLeft, map_mul, map_ofNat, Fintype.sum_prod_type,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

end Orthogonal

section Frame

variable {J} {e : OrthonormalBasis (κ ⊕ κ) ℝ V} (he : ∀ j, e (.inr j) = J (e (.inl j)))
include he

/-- **The holomorphic number operator in a unitary frame**: if `(e_j, J e_j)_j` is an orthonormal
basis of `V` and `x` has type `(q, n)`, `n` the number of indices `j`, then
`∑ⱼ 2 e_{e_j^(1,0)} i_{e_j^(1,0)} x = q x`. On forms of type `(n,q)`, the metric duals of such `x`,
this is `[ω, Λ] = q`. -/
theorem sum_two_smul_complexWedgeLeft_complexContraction_holomorphicPart {q k : ℕ}
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V}
    (hx : x ∈ typeSubmodule (k + 2) J.toLinearMap q (Fintype.card κ)) :
    ∑ j, (2 : ℂ) • complexWedgeLeft (k + 1) (J.holomorphicPart (e (.inl j)))
        (complexContraction (k + 1) (J.holomorphicPart (e (.inl j))) x) = (q : ℂ) • x := by
  have hJ := inner_apply_apply_of_orthonormalBasis_sum he
  have hn := finrank_eq_two_mul_card_of_orthonormalBasis e
  have h := baseChange_curvatureCommutator_kahlerForm_apply_of_mem_typeSubmodule hJ hn hx
  rw [kahlerForm_eq_sum_ιMulti_of_orthonormalBasis he, map_sum, LinearMap.baseChange_sum,
    LinearMap.sum_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [baseChange_curvatureCommutator_ιMulti_two_self_apply_of_complexWedgeLeft_eq_zero hJ k _
    (complexWedgeLeft_antiholomorphicPart_eq_zero_of_mem_typeSubmodule hn.le _ hx)]

/-- **The Nakano curvature bound on forms of type `(n,q)`** (Demailly, Chapter VII). Let
`(e_j, J e_j)_j` be an orthonormal basis of `V`, and let `γ` be the
`End E`-valued `(1,1)`-vector whose Nakano form has matrix `C` in the frames `√2 e_j^(1,0)` of
`V^(1,0)` and `(e_r)_{r : ι}` of `E` (`TauCeti.AlmostComplexStructure.matrixCurvatureWedge`). If
`γ ≥ a ω ⊗ Id_E` in the sense of Nakano, that is `C - a 1` is positive semidefinite, then for every
family `u` of complexified `(k + 2)`-vectors of type `(q, n)`, the metric duals of the `E`-valued
forms of type `(n,q)`,

`q a ∑ᵣ ⟨u_r, u_r⟩ ≤ ∑ᵣ ⟨([γ, Λ] u)_r, u_r⟩`

for the Hermitian Gram products, in the order of `ℂ`. -/
theorem mul_sum_sesqComplexification_le_sum_sesqComplexification_matrixCurvatureCommutator
    [DecidableEq κ] [DecidableEq ι] {C : Matrix (κ × ι) (κ × ι) ℂ} {a : ℝ}
    (hC : (C - (a : ℂ) • 1).PosSemidef) {q k : ℕ} {u : ι → ℂ ⊗[ℝ] ⋀[ℝ]^(k + 2) V}
    (hu : ∀ r, u r ∈ typeSubmodule (k + 2) J.toLinearMap q (Fintype.card κ)) :
    ((q * a : ℝ) : ℂ) * ∑ r, LinearMap.BilinForm.sesqComplexification
        (innerₗ (⋀[ℝ]^(k + 2) V)) (u r) (u r) ≤
      ∑ r, LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^(k + 2) V))
        (J.matrixCurvatureCommutator (fun j ↦ e (.inl j)) C k u r) (u r) := by
  rw [sum_sesqComplexification_matrixCurvatureCommutator
    (inner_apply_apply_of_orthonormalBasis_sum he) _ C k fun s _ ↦
      complexWedgeLeft_antiholomorphicPart_eq_zero_of_mem_typeSubmodule
        (finrank_eq_two_mul_card_of_orthonormalBasis e).le _ (hu s)]
  -- The Nakano form is at least `a` on the contractions `i_{e_j^(1,0)} u_s`, and by the number
  -- operator `∑ⱼ |i_{e_j^(1,0)} u_s|² = (q / 2) |u_s|²`.
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((LinearMap.BilinForm.isPosSemidef_iff.2 isPosSemidef_inner).sesqComplexification.isNonneg
      |>.mul_sum_le_sum_sum_of_posSemidef hC
        fun p ↦ complexContraction (k + 1) (J.holomorphicPart (e (.inl p.1))) (u p.2))
    zero_le_two)
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h₁ := congrArg (fun z ↦ LinearMap.BilinForm.sesqComplexification
      (innerₗ (⋀[ℝ]^(k + 2) V)) z (u s))
    (sum_two_smul_complexWedgeLeft_complexContraction_holomorphicPart he (hu s))
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, sesqComplexification_complexWedgeLeft, map_ofNat, map_natCast,
    ← Finset.mul_sum] at h₁
  push_cast
  linear_combination -(a : ℂ) * h₁

/-- **`C = 1` is `ω ⊗ Id_E`**: if `(e_j, J e_j)_j` is an orthonormal basis of `V`, the
matrix-valued `(1,1)`-vector with coefficient matrix `1` acts on each component by the
complexified Lefschetz operator `L = ω ∧ ·`. So the Nakano form of `ω ⊗ Id_E` has matrix `1` in
these frames, and `C - a 1` is the matrix of the Nakano form of `γ - a ω ⊗ Id_E`. -/
theorem matrixCurvatureWedge_one [DecidableEq κ] [DecidableEq ι] (m : ℕ) :
    J.matrixCurvatureWedge (fun j ↦ e (.inl j)) 1 m =
      LinearMap.piMap fun _ : ι ↦ (J.lefschetz m).baseChange ℂ := by
  -- `e_{v^(1,0)} e_{v^(0,1)} = (i / 2) (ε_v ε_{J v})`, complexified.
  have hline (v : V) :
      complexWedgeLeft (m + 1) (J.holomorphicPart v) ∘ₗ
          complexWedgeLeft m (J.antiholomorphicPart v) =
        (I / 2) • (ExteriorAlgebra.wedgeLeft (R := ℝ) v (m + 1) ∘ₗ
          ExteriorAlgebra.wedgeLeft (J v) m).baseChange ℂ := by
    have hswap : ExteriorAlgebra.wedgeLeft (R := ℝ) (J v) (m + 1) ∘ₗ
        ExteriorAlgebra.wedgeLeft v m =
          -(ExteriorAlgebra.wedgeLeft v (m + 1) ∘ₗ ExteriorAlgebra.wedgeLeft (J v) m) :=
      LinearMap.ext fun x ↦ Subtype.ext <| by
        simp [← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (J v) v)]
    simp only [holomorphicPart_apply, antiholomorphicPart_apply, map_smul, map_sub, map_add,
      complexWedgeLeft_tmul, one_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.sub_comp, LinearMap.comp_add, ← LinearMap.baseChange_comp,
      ExteriorAlgebra.wedgeLeft_comp_wedgeLeft, LinearMap.baseChange_zero, hswap,
      LinearMap.baseChange_neg]
    module
  have hL : J.lefschetz m = ∑ j, ExteriorAlgebra.wedgeLeft (e (.inl j)) (m + 1) ∘ₗ
      ExteriorAlgebra.wedgeLeft (J (e (.inl j))) m :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      simp [kahlerForm_eq_sum_ιMulti_of_orthonormalBasis he, Finset.sum_mul,
        mul_assoc]
  refine LinearMap.ext fun u ↦ funext fun r ↦ ?_
  rw [LinearMap.coe_piMap, Pi.map_apply, matrixCurvatureWedge_apply, hL, LinearMap.baseChange_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp),
    Finset.sum_eq_single r (fun s _ hs ↦ by simp [Ne.symm hs]) (by simp)]
  simp only [and_self, ite_true]
  rw [← LinearMap.comp_apply (complexWedgeLeft (m + 1) _), hline, LinearMap.smul_apply, smul_smul]
  rw [show -2 * I * (I / 2) = -(I * I) by ring, I_mul_I, neg_neg, one_smul]

/-- **`C - c 1` is the coefficient matrix of `γ - c ω ⊗ Id_E`**: if `(e_j, J e_j)_j` is an
orthonormal basis of `V`, subtracting `c` times the identity from the coefficient matrix subtracts
`c` times the complexified Lefschetz operator `L = ω ∧ ·` from each component. -/
theorem matrixCurvatureWedge_sub_smul_one [DecidableEq κ] [DecidableEq ι]
    (C : Matrix (κ × ι) (κ × ι) ℂ) (c : ℂ) (m : ℕ) :
    J.matrixCurvatureWedge (fun j ↦ e (.inl j)) (C - c • 1) m =
      J.matrixCurvatureWedge (fun j ↦ e (.inl j)) C m -
        c • LinearMap.piMap fun _ : ι ↦ (J.lefschetz m).baseChange ℂ := by
  rw [matrixCurvatureWedge_sub, matrixCurvatureWedge_smul, matrixCurvatureWedge_one he]

end Frame

end TauCeti.AlmostComplexStructure
