/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.MeasurableConvolution
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Poincaré series fixed by convolution along a subgroup

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, `G(s)` its
adelic unitary group and `Γ_V` its rational points. A Poincaré series `g ↦ ∑_{γ ∈ Γ_V} c (γ g)` is
usually not fixed term by term by right convolution `R(e)` over the real points with a kernel `e`,
but only after the terms are grouped along a subgroup `U ⊂ Γ_V`: in the applications, `c` carries a
cutoff whose sum over `U` is `1`. This file shows that the grouping suffices.

* `TauCeti.FramedHermitianSpace.exists_mem_formsOfTypeOfLevel_tsum_of_infiniteConv`: let `c` be
  measurable on `G(s)`, right invariant under an open subgroup `K` of `G_f`, with bounded sums
  `∑_{γ ∈ Γ_V} ‖c (γ g)‖`. If for every `δ ∈ Γ_V` the partial series
  `x ↦ ∑_{u ∈ U} c (u δ x)` is fixed by `R(e)` for an idempotent kernel `e`, then the Poincaré
  series of `c` is a form of type `e` and level `K`.

The statement is adapted from riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at `bc0e48a9c6`),
`src/New/Spanning/Unfolding/PoincareSeries.lean`, from the proof of
`New.Filling.Fits.exists_levelSpace_tsum_cutBessel_eq` for the Poincaré series of cut Bessel
functions.
-/

public section

open MeasureTheory NumberField

namespace TauCeti

namespace FramedHermitianSpace

open adelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} {V : FramedHermitianSpace E s} [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (adelicUnitaryGroup E s)]
  [BorelSpace (adelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsMulLeftInvariant] {e : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **A Poincaré series fixed by convolution along a subgroup is a form.** Let `c` be a measurable
function on `G(s)`, right invariant under an open subgroup `K` of `G_f`, with
`∑_{γ ∈ Γ_V} ‖c (γ g)‖ ≤ M` for all `g`, and let `U` be a subgroup of the rational points `Γ_V`.
If for an idempotent kernel `e` and every `δ ∈ Γ_V` the function `x ↦ ∑_{u ∈ U} c (u δ x)` is
fixed by right convolution `R(e)`, then `g ↦ ∑_{γ ∈ Γ_V} c (γ g)` is a form of type `e` and
level `K`. -/
theorem exists_mem_formsOfTypeOfLevel_tsum_of_infiniteConv (he : IsIdempotentKernel e μ)
    {c : adelicUnitaryGroup E s → ℂ} (hc : Measurable c) {M : NNReal}
    (hM : ∀ g, ∑' γ : V.rationalPoints, ‖c (γ * g)‖ₑ ≤ M)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ a ∈ K, ∀ g, c (g * ofFinite E s a) = c g) (U : Subgroup V.rationalPoints)
    (hfix : ∀ (δ : V.rationalPoints) g,
      infiniteConv μ e (fun x ↦ ∑' u : U, c ((u : V.rationalPoints) * (δ * x))) g =
        ∑' u : U, c ((u : V.rationalPoints) * (δ * g))) :
    ∃ F ∈ V.formsOfTypeOfLevel μ e K, ∀ g, F g = ∑' γ : V.rationalPoints, c (γ * g) := by
  have : Countable V.rationalPoints := V.rationalPoints_def ▸ Set.countable_range _
  have : Countable (V.rationalPoints ⧸ U) := inferInstanceAs (Countable (Quotient _))
  let eq : (V.rationalPoints ⧸ U) × U ≃ V.rationalPoints :=
    U.groupEquivQuotientProdSubgroup.symm.trans (Equiv.inv _)
  let W (q : V.rationalPoints ⧸ U) (g : adelicUnitaryGroup E s) : ℂ :=
    ∑' u : U, c (eq (q, u) * g)
  have h_group (g : adelicUnitaryGroup E s) :
      ∑' γ : V.rationalPoints, c (γ * g) = ∑' q, W q g := by
    rw [← eq.tsum_eq]
    exact (eq.summable_iff.2 (.of_eNorm ((hM g).trans_lt ENNReal.coe_lt_top).ne)).tsum_prod
  have hE (g : adelicUnitaryGroup E s) : ∑' q, ‖W q g‖ₑ ≤ M := calc
    ∑' q, ‖W q g‖ₑ ≤ ∑' q, ∑' u : U, ‖c (eq (q, u) * g)‖ₑ :=
      tsum_le_tsum fun _ ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' γ : V.rationalPoints, ‖c (γ * g)‖ₑ := by
      rw [← tsum_prod, eq.tsum_eq fun γ ↦ ‖c (γ * g)‖ₑ]
    _ ≤ M := hM g
  have hfin (g : adelicUnitaryGroup E s) : ∑' q, ‖W q g‖ₑ ≠ ⊤ :=
    ((hE g).trans_lt ENNReal.coe_lt_top).ne
  have hs (g : adelicUnitaryGroup E s) : Summable fun q ↦ ‖W q g‖ :=
    (ENNReal.summable_toReal (hfin g)).congr fun q ↦ toReal_eNorm _
  have hC (g : adelicUnitaryGroup E s) : ∑' q, ‖W q g‖ ≤ M := by
    simp only [← toReal_eNorm]
    rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top (hfin g))]
    exact ENNReal.toReal_le_coe_of_le_coe (hE g)
  have hW (q : V.rationalPoints ⧸ U) : Measurable (W q) :=
    Measurable.tsum fun u ↦ hc.comp (measurable_const_mul _)
  have hWq (q : V.rationalPoints ⧸ U) : W q = fun x ↦
      ∑' u : U, c ((u : V.rationalPoints) * (q.out⁻¹ * x)) := by
    funext x
    rw [← (Equiv.inv U).tsum_eq]
    simp only [W, eq, Equiv.trans_apply, Subgroup.groupEquivQuotientProdSubgroup_symm_apply,
      Equiv.inv_apply, _root_.mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc]
  have h_fix (q : V.rationalPoints ⧸ U) (g : adelicUnitaryGroup E s) :
      infiniteConv μ e (W q) g = W q g := by
    rw [hWq]
    exact hfix q.out⁻¹ g
  obtain ⟨F, hF, hFs⟩ :=
    exists_mem_formsOfTypeOfLevel_hasSum_infiniteConv_of_tsum_eq he hW hs hC K hK h_group
  refine ⟨F, hF, fun g ↦ ?_⟩
  rw [h_group, ← (hFs g).tsum_eq]
  simp only [h_fix]

end FramedHermitianSpace

end TauCeti
