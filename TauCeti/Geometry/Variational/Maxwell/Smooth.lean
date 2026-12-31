/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Derivation
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Algebra.BigOperators.Finset.Alternating

/-!
# The Maxwell term for smooth Abelian connections

Use coordinates with diagonal inverse metric `g`, for example `(1, -1, -1, -1)`.
The first variation is a derivative in a real parameter of the smooth-field expression for
`-Fᵢⱼ Fⁱʲ / 4`. The Green formula works for arbitrary real derivations. Commutation enters
only in the double divergence and in the invariance of curvature under gauge shifts.
This smooth-field calculation uses the same signs as `PolynomialJet.maxwellLagrangian` and
`PolynomialJet.euler_inl_maxwellLagrangian` in the polynomial model.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.Maxwell

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

variable (d : ι → Derivation ℝ C^∞⟮J, M; ℝ⟯ C^∞⟮J, M; ℝ⟯)
  (g : ι → ℝ) (A b : ι → C^∞⟮J, M; ℝ⟯)

/-- Components of the Abelian curvature with both indices raised. -/
def raisedFieldStrength (i j : ι) : C^∞⟮J, M; ℝ⟯ :=
  (g i * g j) • (d i (A j) - d j (A i))

theorem raisedFieldStrength_def (i j : ι) :
    raisedFieldStrength d g A i j = (g i * g j) • (d i (A j) - d j (A i)) :=
  (rfl)

@[simp]
theorem raisedFieldStrength_self (i : ι) : raisedFieldStrength d g A i i = 0 := by
  rw [raisedFieldStrength_def, sub_self, smul_zero]

@[simp]
theorem raisedFieldStrength_apply (i j : ι) (x : M) :
    raisedFieldStrength d g A i j x = g i * g j * (d i (A j) x - d j (A i) x) := by
  simp [raisedFieldStrength]

theorem raisedFieldStrength_swap (i j : ι) :
    raisedFieldStrength d g A j i = -raisedFieldStrength d g A i j := by
  rw [raisedFieldStrength, raisedFieldStrength, mul_comm, ← smul_neg, neg_sub]

variable {d} (hc : ∀ i j, Commute (d i : Module.End ℝ C^∞⟮J, M; ℝ⟯) (d j))

include hc in
private theorem deriv_commute_apply (i j : ι) (f : C^∞⟮J, M; ℝ⟯) :
    d i (d j f) = d j (d i f) := by
  simpa only [mul_apply_eq_comp, Derivation.coeFn_coe] using DFunLike.congr_fun (hc i j).eq f

include hc in
theorem raisedFieldStrength_add_derivation (ε : C^∞⟮J, M; ℝ⟯) :
    raisedFieldStrength d g (A + fun i ↦ d i ε) = raisedFieldStrength d g A := by
  funext i j
  simp [raisedFieldStrength, deriv_commute_apply hc i j ε]

variable [Fintype ι]

include hc in
/-- The alternating Maxwell flux gives a conserved current even after multiplication by
an arbitrary gauge parameter. The value one recovers the vacuum identity. -/
theorem sum_deriv_sum_deriv_mul_raisedFieldStrength (ε : C^∞⟮J, M; ℝ⟯) :
    ∑ j, d j (∑ i, d i (ε * raisedFieldStrength d g A i j)) = 0 := by
  refine Finset.sum_map_sum_map_eq_zero_of_alternating Finset.univ d
    (fun i _ j _ _ f ↦ deriv_commute_apply hc i j f)
    (U := fun i j ↦ ε * raisedFieldStrength d g A i j) ?_ (fun i _ ↦ by simp)
  intro i _ j _ _
  rw [raisedFieldStrength_swap d g A i j, mul_neg, add_neg_cancel]

variable (d)

/-- The Maxwell kinetic density in a diagonal inverse metric. -/
def maxwellDensity (x : M) : ℝ :=
  ∑ i, ∑ j, -(g i * g j) / 4 * (d i (A j) x - d j (A i) x) ^ 2

theorem maxwellDensity_apply (x : M) :
    maxwellDensity d g A x =
      ∑ i, ∑ j, -(g i * g j) / 4 * (d i (A j) x - d j (A i) x) ^ 2 :=
  (rfl)

omit [Fintype ι] in
private theorem hasDerivAt_maxwellTerm (i j : ι) (x : M) :
    HasDerivAt (fun t : ℝ ↦ -(g i * g j) / 4 *
        (d i ((A + t • b) j) x - d j ((A + t • b) i) x) ^ 2)
      (-(raisedFieldStrength d g A i j x * d i (b j) x +
        raisedFieldStrength d g A j i x * d j (b i) x) / 2) 0 := by
  have h (k l : ι) : HasDerivAt (fun t : ℝ ↦ d k ((A + t • b) l) x) (d k (b l) x) 0 := by
    simpa [Derivation.map_smul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (d k (b l) x)).const_add (d k (A l) x))
  convert (((h i j).sub (h j i)).pow 2).const_mul (-(g i * g j) / 4) using 1
  simp
  ring

private theorem maxwell_green (x : M) :
    -(∑ i, ∑ j, raisedFieldStrength d g A i j x * d i (b j) x) =
      ∑ i, ((∑ j, d j (raisedFieldStrength d g A j i)) x * b i x -
        d i (∑ j, raisedFieldStrength d g A i j * b j) x) := by
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ d j (raisedFieldStrength d g A j i) x * b i x)]
  simp_rw [show ∀ i j, b j x * d i (raisedFieldStrength d g A i j) x =
      d i (raisedFieldStrength d g A i j) x * b j x
    from fun _ _ ↦ mul_comm _ _]
  abel

/-- The first variation of the Maxwell density split into the connection equation and
the total derivative of the boundary current. -/
theorem hasDerivAt_maxwellDensity (x : M) :
    HasDerivAt (fun t : ℝ ↦ maxwellDensity d g (A + t • b) x)
      (∑ i, ((∑ j, d j (raisedFieldStrength d g A j i)) x * b i x -
        d i (∑ j, raisedFieldStrength d g A i j * b j) x)) 0 := by
  rw [← maxwell_green]
  simp only [maxwellDensity_apply]
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      hasDerivAt_maxwellTerm d g A b i j x)) using 1
  simp only [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ raisedFieldStrength d g A j i x * d j (b i) x)]
  ring

end TauCeti.Maxwell
