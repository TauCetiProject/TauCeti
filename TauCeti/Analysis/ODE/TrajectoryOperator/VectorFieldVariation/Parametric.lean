/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.ParametricSection
public import TauCeti.Analysis.ODE.TrajectoryOperator.VectorFieldVariation
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Local parametric transversality of trajectories of a fixed-base lift

Let `π : E → F` be a surjective linear map of finite-dimensional real inner product spaces, and let
the vector field `W` on `E` lift the vector field `b` on `F`, that is `π ∘ W = b ∘ π`. Perturbing
`W` by finitely many **vertical** fields `Yᵢ`, with values in `ker π`, gives the family
`W_l = W + ∑ lᵢ Yᵢ`, `l ∈ ℝᴺ`, of fields which all lift the same base field `b`
(`TauCeti.comp_add_sum_smul_eq_comp`). So the base dynamics is never perturbed, and only the
fibre directions of the trajectories move.

This file proves that such vertical perturbations suffice for transversality near a trajectory
`γ` of `W` whose base trajectory is already regular. Suppose that the linearized operator
`D_γ ξ = ξ' - DW(γ) ξ` from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)` is Fredholm, that the linearized operator
`η ↦ η' - Db(π γ) η` of the base trajectory `π ∘ γ` is onto, and that `γ` passes through a point
`γ s₀` only once. Then for every neighbourhood `U` of `γ s₀`:

* finitely many smooth compactly supported vertical fields `Yᵢ` supported in `U` already make the
  universal linearization `(ξ, μ) ↦ D_γ ξ - ∑ μᵢ Yᵢ(γ)` onto
  (`TauCeti.exists_range_trajectoryOperator_sup_span_eq_top_of_comp_eq_comp`), since the cokernel
  of `D_γ` is finite-dimensional and the vertical variations localized in `U` fill it
  (`TauCeti.range_trajectoryOperator_sup_span_vectorFieldVariations_eq_top_of_comp_eq_comp`);
* if `W` is `Cⁿ` with `n` above Smale's threshold `max (index D_γ, 0)`, then near `(0, 0)` in
  `W^{1,2}(ℝ, E) × ℝᴺ` the parameters `l` carrying a trajectory `γ + ξ` of `W_l` whose linearized
  operator is not onto form a nowhere dense set
  (`TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_comp_eq_comp`).

The second statement is the local Sard–Smale theorem for the parametric trajectory section
(`TauCeti.WeakDerivStep.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator`)
applied to these vertical variations. It is the local step of the transversality theorem for lifts
over a fixed regular base, where only the fibre directions may be perturbed: the variations kill the
fibre component of the cokernel of `D_γ`, and the surjectivity of the base operator kills its base
component. Passing from a neighbourhood of one trajectory to all trajectories, and to residual sets
of perturbations, needs the compactness of broken trajectories and a countable cover, and is not
asserted here.

## Main results

* `TauCeti.comp_add_sum_smul_eq_comp`: vertical perturbations of a lift lift the same base field.
* `TauCeti.exists_range_trajectoryOperator_sup_span_eq_top_of_comp_eq_comp`: finitely many
  vertical fields, localized near a once-visited point, make the universal linearization onto.
* `TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_comp_eq_comp`:
  local parametric transversality of the trajectories of a lift under vertical variations.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (transversality of the universal section through the cokernel of the linearized operator).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.2 and Appendix A.3 (the universal moduli space
  and parametric transversality).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {γ : ℝ → E}

namespace TauCeti

/-! ### Vertical perturbations keep the base field -/

/-- **Vertical perturbations of a lift lift the same base field.** If `π ∘ W = b ∘ π` and the
fields `Yᵢ` take values in `ker π`, then every perturbation `W + ∑ lᵢ Yᵢ` also satisfies
`π ∘ (W + ∑ lᵢ Yᵢ) = b ∘ π`. -/
theorem comp_add_sum_smul_eq_comp {ι : Type*} [Fintype ι] {π : E →L[ℝ] F} {W : E → E}
    {b : F → F} (hlift : π ∘ W = b ∘ π) {Y : ι → E → E} (hY : ∀ i x, Y i x ∈ π.ker)
    (l : ι → ℝ) : (π ∘ fun x ↦ W x + ∑ i, l i • Y i x) = b ∘ π := by
  funext x
  have hW : π (W x) = b (π x) := congrFun hlift x
  have hY₀ (i : ι) : π (Y i x) = 0 := hY i x
  simp [hW, hY₀]

/-! ### Finitely many vertical variations -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **Finitely many vertical fields make the linearization of a lift onto.** Let `π : E → F` be
onto and let the `C¹` vector field `W` on `E` lift the `C¹` vector field `b` on `F`, that is
`π ∘ W = b ∘ π`. Along a continuous path `γ` passing through `γ s₀` only once, suppose that
`D_γ ξ = ξ' - DW(γ) ξ` has closed range of finite codimension and that the base operator
`η ↦ η' - Db(π γ) η` is onto. Then for every neighbourhood `U` of `γ s₀` there are finitely many
smooth compactly supported fields `Yᵢ` supported in `U` with values in `ker π` such that the range
of `D_γ` and the classes `gᵢ` of the paths `Yᵢ(γ)` together span `L²(ℝ, E)`. -/
theorem exists_range_trajectoryOperator_sup_span_eq_top_of_comp_eq_comp
    {π : E →L[ℝ] F} (hπ : Surjective π) {W : E → E} {b : F → F} (hW : ContDiff ℝ 1 W)
    (hb : ContDiff ℝ 1 b) (hlift : π ∘ W = b ∘ π)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ -fderiv ℝ W (γ s))
    (hclosed : IsClosed ((WeakDerivStep.trajectoryOperator (p := 2) AL).range :
      Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))
    (hcoker : (WeakDerivStep.trajectoryOperator (p := 2) AL).range.CoFG)
    {BL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hBL : BL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ -fderiv ℝ b (π (γ s)))
    (hsurj : Surjective (WeakDerivStep.trajectoryOperator (p := 2) BL))
    (hγ : Continuous γ) {s₀ : ℝ} (hvisit : comap γ (𝓝 (γ s₀)) ≤ 𝓝 s₀) {U : Set E}
    (hU : U ∈ 𝓝 (γ s₀)) :
    ∃ (N : ℕ) (Y : Fin N → E → E) (g : Fin N → Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
      (∀ i, ContDiff ℝ ∞ (Y i) ∧ HasCompactSupport (Y i) ∧ tsupport (Y i) ⊆ U ∧
        (∀ x, Y i x ∈ π.ker) ∧
        g i =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ Y i (γ s)) ∧
      (WeakDerivStep.trajectoryOperator (p := 2) AL).range ⊔ Submodule.span ℝ (range g) = ⊤ := by
  classical
  have := hcoker
  obtain ⟨t, htG, ht⟩ := Submodule.exists_finset_subset_sup_span_eq_top
    (range_trajectoryOperator_sup_span_vectorFieldVariations_eq_top_of_comp_eq_comp hπ hW hb
      hlift hAL hclosed hcoker hBL hsurj hγ hvisit hU)
  -- Each chosen class is the path of a vertical field, by the definition of the variations.
  choose! Y hY using fun g (hg : g ∈ t) ↦ mem_vectorFieldVariations.1 (htG hg)
  refine ⟨t.card, fun j ↦ Y (t.equivFin.symm j), fun j ↦ t.equivFin.symm j,
    fun j ↦ hY _ (t.equivFin.symm j).property, ?_⟩
  convert ht using 3
  exact (t.equivFin.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe

/-! ### Local parametric transversality -/

/-- **Local parametric transversality of the trajectories of a fixed-base lift.** Let `π : E → F`
be a surjective linear map of finite-dimensional real inner product spaces, and let the `Cⁿ`
vector field `W` on `E` lift the `C¹` vector field `b` on `F`, that is `π ∘ W = b ∘ π`. Let `γ` be
an integral curve of `W` with bounded range passing through `γ s₀` only once, and `U` a
neighbourhood of `γ s₀`. Suppose that the linearized operator `D_γ ξ = ξ' - DW(γ) ξ` from
`W^{1,2}(ℝ, E)` to `L²(ℝ, E)` is Fredholm, with `n` above Smale's threshold `max (index D_γ, 0)`,
and that the linearized operator `η ↦ η' - Db(π γ) η` of the base trajectory is onto.

Then there are finitely many smooth compactly supported vector fields `Yᵢ` supported in `U` with
values in `ker π`, so that every perturbation `W + ∑ lᵢ Yᵢ` still lifts `b`, a neighbourhood `Q` of
`(0, 0)` in `W^{1,2}(ℝ, E) × ℝᴺ` and a nowhere dense set `B` of parameters with the following
property: for `(ξ, l) ∈ Q` with `l ∉ B`, if `γ + ξ` is an integral curve of `W + ∑ lᵢ Yᵢ`, then its
linearized operator `ξ ↦ ξ' - D(W + ∑ lᵢ Yᵢ)(γ + ξ) ξ` is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_comp_eq_comp
    {π : E →L[ℝ] F} (hπ : Surjective π) {W : E → E} {b : F → F} {n : ℕ∞} (hW : ContDiff ℝ n W)
    (hb : ContDiff ℝ 1 b) (hlift : π ∘ W = b ∘ π) (hγW : IsIntegralCurve γ fun _ ↦ W)
    (hbdd : Bornology.IsBounded (range γ))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ -fderiv ℝ W (γ s))
    (hFred : (WeakDerivStep.trajectoryOperator (p := 2) AL).IsFredholm)
    (hindex : (WeakDerivStep.trajectoryOperator (p := 2) AL).index.toNat + 1 ≤ n)
    {BL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hBL : BL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ -fderiv ℝ b (π (γ s)))
    (hsurj : Surjective (WeakDerivStep.trajectoryOperator (p := 2) BL))
    {s₀ : ℝ} (hvisit : comap γ (𝓝 (γ s₀)) ≤ 𝓝 s₀) {U : Set E} (hU : U ∈ 𝓝 (γ s₀)) :
    ∃ (N : ℕ) (Y : Fin N → E → E),
      (∀ i, ContDiff ℝ ∞ (Y i) ∧ HasCompactSupport (Y i) ∧ tsupport (Y i) ⊆ U ∧
        ∀ x, Y i x ∈ π.ker) ∧
      ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
          (0 : Fin N → ℝ)),
        ∃ B : Set (Fin N → ℝ), IsNowhereDense B ∧ ∀ ξ l, (ξ, l) ∈ Q → l ∉ B →
          IsIntegralCurve (γ + ⇑(WeakDerivStep.toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
            (fun _ x ↦ W x + ∑ i, l i • Y i x) →
          ∀ A : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
            A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
              -(fderiv ℝ W (γ t + WeakDerivStep.toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t) +
                ∑ i, l i • fderiv ℝ (Y i)
                  (γ t + WeakDerivStep.toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t))) →
            Surjective (WeakDerivStep.trajectoryOperator (p := 2) A) := by
  have hW₁ : ContDiff ℝ 1 W := hW.of_le (by exact_mod_cast le_add_self.trans hindex)
  -- Finitely many vertical fields span the cokernel of `D_γ`.
  obtain ⟨N, Y, g, hY, hspan⟩ := exists_range_trajectoryOperator_sup_span_eq_top_of_comp_eq_comp
    hπ hW₁ hb hlift hAL hFred.isClosed_range hFred.finite_coker hBL hsurj hγW.continuous hvisit hU
  have hYγ (i : Fin N) : MemLp (fun s ↦ Y i (γ s)) 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    (Lp.memLp (g i)).ae_eq (hY i).2.2.2.2
  have hg : (fun i ↦ (hYγ i).toLp _) = g :=
    funext fun i ↦ Lp.ext (((hYγ i).coeFn_toLp).trans (hY i).2.2.2.2.symm)
  obtain ⟨Q, hQ, B, hB, hQB⟩ :=
    WeakDerivStep.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator (p := 2)
      hγW.continuous hbdd ENNReal.ofNat_ne_top hγW hYγ hW
      (fun i ↦ (hY i).1.of_le (WithTop.coe_le_coe.2 le_top)) hAL hFred (by rwa [hg]) hindex
  exact ⟨N, Y, fun i ↦ ⟨(hY i).1, (hY i).2.1, (hY i).2.2.1, (hY i).2.2.2.1⟩, Q, hQ, B, hB, hQB⟩

end TauCeti
