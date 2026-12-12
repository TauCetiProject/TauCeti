/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform.Space
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric.Conformal
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.Stabilization.Compact
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Symplectic.Floer.Perturbation.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.Topology.UniformSpace.Equicontinuity.Prod

/-!
# One finite family of Hamiltonian variations for a compact set of conformal Floer solutions

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` open with a conformal
weight `ρ`, such as the pair of pants `ℂ ∖ {0, 1}` with its cylindrical weight, `(J, K_s, K_t)`
Floer data and `w` a reference map on `U`. The Floer solutions near `w` are the zeros of the
conformal Floer section `S` around `w` (`TauCeti.SymplecticForm.floerConformalSection`), on a
complete space `X` of increments such as `W^{1,p}_0(U, V)`. Transversality perturbs `K_s` by
finitely many variations `δK₁, …, δK_N`, with classes `dᵢ`, and studies the perturbed conformal
Floer section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ`
(`TauCeti.SymplecticForm.perturbedFloerConformalSection`). Its zeros at the weights `c` in a set
where its derivative, the universal operator, is onto are regular for residually many `c`
(`mem_residual_setOf_forall_surjective_fderiv_floerConformalSection_of_contDiff`, in the namespace
`TauCeti.SymplecticForm`). Finitely many variations make the universal operator onto only near one
zero. This file chooses one finite family that works near a whole compact set of zeros. It is the
counterpart, on surfaces with cylindrical ends, of the cylinder file
`TauCeti.Geometry.Symplectic.Floer.Transversality.Cover`, which derives its general statement from
the one here (the flat weight `ρ = 1`).

* **Variations in the orthonormal frame.** For a smooth variation `δK` with compact support over
  `U`, the change `-ρ^(-1/2) X_{δK}` of the zeroth-order term `ρ^(-1/2) G` of the Floer operator
  (`TauCeti.SymplecticForm.floerConformalZerothOrder_add_apply`) is continuous on `U × V`
  (`TauCeti.SymplecticForm.continuousOn_floerConformalZerothOrder_add`), and its target derivative
  `-ρ^(-1/2) dX_{δK}` is continuous with compact support
  (`TauCeti.SymplecticForm.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField`), hence bounded
  and uniformly equicontinuous in the target. So a variation keeps the controls on the
  coefficients under which the conformal Floer section is `C¹`
  (`TauCeti.SymplecticForm.contDiff_floerConformalSection_add`). The change of the Floer operator
  in the orthonormal frame lies in every `Lᵖ` of the area measure
  (`TauCeti.SymplecticForm.memLp_inv_sqrt_smul_floerOperator_add_sub`), which gives the classes
  `d(δK)` (`TauCeti.SymplecticForm.exists_forall_ae_eq_inv_sqrt_smul_floerOperator_add_sub`).
* **One family over a compact set.** Let `𝒱` be a set of admissible variations `δ`, each with a
  class `d(δ)`, whose conformal Floer sections `S_δ` are `C¹`. Let `Z` be a compact set of
  increments such that at each `x ∈ Z` finitely many variations in `𝒱` make the universal
  operator at `(x, 0)` onto: the directions `S_δ(x) - S(x) + d(δ)` span `Lᵖ` together with the
  range of the derivative of `S` at `x`
  (`TauCeti.SymplecticForm.surjective_fderiv_perturbedFloerConformalSection_iff`). Then one finite
  family `δK₁, …, δK_N` in `𝒱` makes the universal operator onto at every `(x, c)` near `Z × {0}`
  (`exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerConformalSection`, in the namespace
  `TauCeti.SymplecticForm`).
  The directions depend continuously on `x`, and so does the derivative of `S`; near each point of
  `Z` the family of that point works, and finitely many of these neighbourhoods cover `Z`
  (`ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top`).
* **Cokernel detection at a point.** On `W^{1,p}_0(U, V)`, `2 < p < ∞`, with `U` connected and `ρ`
  of bounded geometry, let `x = (ξ, ξ_s, ξ_t)` be an increment at which `u = w + ξ` is a `C²` map
  whose linearized Floer operator `D_u` has closed range of finite codimension, as a Fredholm
  operator does. The derivative of `S` at `x` is `D_u`
  (`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator`).
  If `d(δK)` is the class of the change `ρ^(-1/2) (F(J, K_s + δK, K_t)(w) - F(J, K_s, K_t)(w))` of
  the Floer operator at `w` in the orthonormal frame, the direction `S_δ(x) - S(x) + d(δK)` is
  `-ρ^(-1/2) X_{δK}(u)`
  (`TauCeti.SymplecticForm.floerConformalSection_sub_floerConformalSection_add_ae_eq`), and
  finitely many such fields detect the cokernel of `D_u`
  (`exists_finset_subset_conformalHamiltonianVariationsOn_range_sup_span_eq_top`, in the namespace
  `TauCeti.SymplecticForm`). So finitely many smooth variations of compact support, in any
  neighbourhood of the graph of `u` over a nonempty open subset of `U`, make the universal operator
  at `(x, 0)` onto
  (`TauCeti.SymplecticForm.exists_finset_range_fderiv_floerConformalSection_sup_span_eq_top`).
* **One family of Hamiltonian variations over a compact set.** Hence, if every point of a compact
  set `Z` of increments is of this kind, one finite family of smooth variations `δKᵢ` of compact
  support, with `dᵢ` the classes of the changes of the Floer operator at `w` in the orthonormal
  frame, makes the universal operator onto near `Z × {0}` (the last of the main results below).
  These `dᵢ` are the classes for which the zeros of the perturbed section at `c` are the solutions
  of the data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` near `w`
  (`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_zero_iff`).

With `Z` a compact moduli space of Floer solutions near `w`, this neighbourhood is a set meeting the
surjectivity hypothesis of the residual theorem
(`mem_residual_setOf_forall_surjective_fderiv_floerConformalSection_of_contDiff`, in the namespace
`TauCeti.SymplecticForm`). Its Fredholm and regularity hypotheses are not supplied here. The
compactness of the moduli space, and the regularity of `u` and the closed range of finite
codimension of `D_u` at each of its points, are hypotheses.

## Main results

* `exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerConformalSection`, in the namespace
  `TauCeti.SymplecticForm`: one finite family of variations makes the universal operator onto
  near a compact set of increments at which finitely many variations do so pointwise.
* `TauCeti.SymplecticForm.exists_finset_range_fderiv_floerConformalSection_sup_span_eq_top`: at an
  increment of `W^{1,p}_0(U, V)` where `w + ξ` is a `C²` map whose linearized operator has closed
  range of finite codimension, finitely many smooth compactly supported variations make the
  universal operator onto.
* `exists_hamiltonianVariations_eventually_nhdsSet_surjective_fderiv_perturbedFloerConformalSection`
  in the namespace `TauCeti.SymplecticForm`: one finite family of smooth compactly supported
  variations makes the universal operator onto near a compact set of such increments.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space and the choice of
  finitely many perturbations over a compact moduli space) and Section 8.1 (perturbed
  pseudoholomorphic curves).
-/

public section

open MeasureTheory Filter Topology Function Set TauCeti.ConformalSobolev
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Variations in the orthonormal frame -/

section Variation

variable {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt δK : ℝ × ℝ → V → ℝ}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- `ρ^(-1/2)` is continuous on `U × V`, for a conformal weight `ρ` on `U`. -/
private theorem continuousOn_inv_sqrt_fst (hρ : IsWeight U ρ) :
    ContinuousOn (fun q : (ℝ × ℝ) × V ↦ (√(ρ q.1))⁻¹) (U ×ˢ univ) :=
  (hρ.continuousOn.comp continuousOn_fst fun _ (hq : _ ∈ U ×ˢ univ) ↦ hq.1).sqrt.inv₀
    fun _ hq ↦ (Real.sqrt_pos.2 (hρ.pos _ hq.1)).ne'

/-- **The zeroth-order term of a variation in the orthonormal frame is continuous.** For a
conformal weight `ρ` on `U`, if the zeroth-order term `ρ^(-1/2) G` of `(J, K_s, K_t)` in the
orthonormal frame is continuous on `U × V` and `K_s(z)` is differentiable, then so is the
zeroth-order term `ρ^(-1/2) (G - X_{δK})` of `(J, K_s + δK, K_t)`, for a jointly `C¹`
variation `δK`. -/
theorem continuousOn_floerConformalZerothOrder_add (hρ : IsWeight U ρ)
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ContDiff ℝ 1 (uncurry δK)) :
    ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt))
      (U ×ˢ univ) := by
  have hX : Continuous fun q : (ℝ × ℝ) × V ↦ ω.hamiltonianVectorField (δK q.1) q.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hδK)).continuous
  refine (hGc.sub ((continuousOn_inv_sqrt_fst hρ).smul hX.continuousOn)).congr fun q _ ↦ ?_
  exact ω.floerConformalZerothOrder_add_apply ρ J Kt (hKs q.1 q.2)
    (((hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) q.2)

/-- **The target derivative of the zeroth-order term of a variation in the orthonormal frame.** If
the zeroth-order term `ρ^(-1/2) G` of `(J, K_s, K_t)` in the orthonormal frame has the target
derivative `G'(y)` at every `y` and `K_s(z)` is differentiable, then for a jointly `C²` variation
`δK` the zeroth-order term of `(J, K_s + δK, K_t)` has the target derivative
`G'(y) - ρ(z)^(-1/2) dX_{δK(z)}(y)`. -/
theorem hasFDerivAt_floerConformalZerothOrder_add {G' : V → V →L[ℝ] V} {z : ℝ × ℝ}
    (hG : ∀ y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' y) y)
    (hKs : Differentiable ℝ (Ks z)) (hδK : ContDiff ℝ 2 (uncurry δK)) (y : V) :
    HasFDerivAt (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z)
      (G' y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y) y := by
  have hX := ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hδK z
  have hδKz : Differentiable ℝ (δK z) :=
    (hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  have heq : ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z =
      fun y ↦ ω.floerConformalZerothOrder ρ J Ks Kt z y -
        (√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) y :=
    funext fun y ↦ ω.floerConformalZerothOrder_add_apply ρ J Kt (hKs y) (hδKz y)
  rw [heq]
  exact (hG y).sub ((hX y).hasFDerivAt.const_smul _)

/-- **The target derivatives of a variation in the orthonormal frame are continuous.** For a
conformal weight `ρ` on `U` and a jointly `C²` family `δK` of Hamiltonians whose support lies over
`U`, the map `(z, y) ↦ ρ(z)^(-1/2) dX_{δK(z)}(y)` is continuous on all of `(ℝ × ℝ) × V`: it is
continuous over `U`, where `ρ` is positive, and vanishes off the support of `δK`. -/
theorem continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 2 (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ) :
    Continuous fun q : (ℝ × ℝ) × V ↦
      (√(ρ q.1))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK q.1)) q.2 := by
  -- The derivatives of `X_{δK}` vanish off the support of `δK`, which lies over `U`.
  have hX : tsupport (fun q : (ℝ × ℝ) × V ↦ ω.hamiltonianVectorField (δK q.1) q.2) ⊆
      tsupport (uncurry δK) := by
    simp only [hamiltonianVectorField_def]
    exact Set.Subset.trans
      (tsupport_comp_subset (g := ω.toBilinForm.toContinuousBilinearMap.inverse) (map_zero _)
        fun q : (ℝ × ℝ) × V ↦ fderiv ℝ (δK q.1) q.2)
      (tsupport_fderiv_slice_right_subset (𝕜 := ℝ) δK)
  have hsub : tsupport (fun q : (ℝ × ℝ) × V ↦
      (√(ρ q.1))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK q.1)) q.2) ⊆ U ×ˢ univ :=
    Set.Subset.trans (tsupport_smul_subset_right _ _) (Set.Subset.trans
      (tsupport_fderiv_slice_right_subset (𝕜 := ℝ) fun a ↦ ω.hamiltonianVectorField (δK a))
      (Set.Subset.trans hX hδKU))
  exact ContinuousOn.continuous_of_tsupport_subset ((continuousOn_inv_sqrt_fst hρ).smul
    (ω.continuous_fderiv_hamiltonianVectorField_uncurry hδK).continuousOn)
    (hρ.isOpen.prod isOpen_univ) hsub

/-- For a jointly `C²` family `δK` of Hamiltonians with compact support in `(z, y)`, the target
derivatives `ρ(z)^(-1/2) dX_{δK(z)}(y)` have compact support in `(z, y)`. -/
theorem hasCompactSupport_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (ρ : ℝ × ℝ → ℝ) (hδKc : HasCompactSupport (uncurry δK)) :
    HasCompactSupport fun q : (ℝ × ℝ) × V ↦
      (√(ρ q.1))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK q.1)) q.2 :=
  IsCompact.of_isClosed_subset (ω.hasCompactSupport_fderiv_hamiltonianVectorField_uncurry hδKc)
    (isClosed_tsupport _) (tsupport_smul_subset_right _ _)

/-- **A uniform bound for variations in the orthonormal frame.** For a conformal weight `ρ` on `U`
and a jointly `C²` family `δK` of Hamiltonians with compact support lying over `U`, the target
derivatives `ρ(z)^(-1/2) dX_{δK(z)}(y)` are bounded uniformly in `(z, y)`. -/
theorem exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ) :
    ∃ M : ℝ≥0, ∀ z y, ‖(√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y‖ ≤ M := by
  obtain ⟨M, hM⟩ := Continuous.bounded_above_of_compact_support
    (ω.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ hδK hδKU)
    (ω.hasCompactSupport_inv_sqrt_smul_fderiv_hamiltonianVectorField ρ hδKc)
  exact ⟨M.toNNReal, fun z y ↦ (hM (z, y)).trans (Real.le_coe_toNNReal M)⟩

/-- **Uniform equicontinuity of variations in the orthonormal frame.** For a conformal weight `ρ`
on `U` and a jointly `C²` family `δK` of Hamiltonians with compact support lying over `U`, the maps
`y ↦ ρ(z)^(-1/2) dX_{δK(z)}(y)` are uniformly equicontinuous over all `z`. -/
theorem uniformEquicontinuous_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ) :
    UniformEquicontinuous fun z y ↦ (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y :=
  UniformContinuous.uniformEquicontinuous_curry <| HasCompactSupport.uniformContinuous_of_continuous
    (ω.hasCompactSupport_inv_sqrt_smul_fderiv_hamiltonianVectorField ρ hδKc)
    (ω.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ hδK hδKU)

/-- **The zeroth-order term of a variation in the orthonormal frame is Lipschitz.** For a conformal
weight `ρ` on `U`, if the zeroth-order term `ρ^(-1/2) G` of `(J, K_s, K_t)` in the orthonormal
frame has target derivatives `G'(z, y)` bounded by `L` and `K_s(z)` is differentiable, then for a
jointly `C²` variation `δK` with compact support lying over `U` the zeroth-order terms of
`(J, K_s + δK, K_t)` are Lipschitz in the target with one constant for all `z`. -/
theorem exists_lipschitzWith_floerConformalZerothOrder_add (hρ : IsWeight U ρ)
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {L : ℝ≥0}
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ) :
    ∃ Lδ : ℝ≥0, ∀ z,
      LipschitzWith Lδ (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z) := by
  obtain ⟨M, hM⟩ := ω.exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ hδK hδKc hδKU
  exact ⟨L + M, fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le
    (hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) hδK)
    fun y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM z y))⟩

end Variation

/-! ### One finite family over a compact set -/

section Cover

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {U : Set (ℝ × ℝ)} {ω : SymplecticForm V} {ρ : ℝ × ℝ → ℝ} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- **The conformal Floer section of a variation is `C¹`.** Let the data `(J, K_s, K_t)` satisfy
the hypotheses of `TauCeti.SymplecticForm.contDiff_floerConformalSection`, for a conformal weight
`ρ` on `U` and with `K_s(z)` differentiable. Then for every jointly `C²` variation `δK` with
compact support lying over `U`, the conformal Floer section of `(J, K_s + δK, K_t)` around `w` is
`C¹`: the variation keeps the bounds and the uniform equicontinuity of the target derivative of the
zeroth-order term in the orthonormal frame. -/
theorem contDiff_floerConformalSection_add (hρU : IsWeight U ρ)
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {δK : ℝ × ℝ → V → ℝ} (hδK : ContDiff ℝ 2 (uncurry δK))
    (hδKc : HasCompactSupport (uncurry δK)) (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ) :
    ContDiff ℝ 1 (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK z y) Kt w) := by
  obtain ⟨M, hM⟩ := ω.exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK hδKc hδKU
  exact contDiff_floerConformalSection he hU hJc
    (continuousOn_floerConformalZerothOrder_add hρU hGc hKs (hδK.of_le one_le_two)) hJ'c
    (G' := fun z y ↦ G' z y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y)
    (hG'c.sub (ω.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK
      hδKU).continuousOn)
    hρ hw hwB hJC hJ hJ'K hJ'u
    (fun z ↦ hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) hδK)
    (L := L + M) (fun z y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM z y)))
    (hG'u.sub (ω.uniformEquicontinuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK hδKc
      hδKU))

/-- **One finite family of variations for a compact set of conformal Floer solutions.** Let `X` be
complete, as `W^{1,p}_0(U, V)` is, and let the data `(J, K_s, K_t)` satisfy the hypotheses of
`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_add_sum`, with a `C¹` conformal Floer
section `S` around `w`. Let `𝒱` be a set of variations `δ` of `K_s`, each differentiable in the
target, with zeroth-order term in the orthonormal frame continuous on `U × V` and Lipschitz in the
target, a `C¹` conformal Floer section `S_δ` of `(J, K_s + δ, K_t)` around `w`, and a class
`d(δ)`. Let `Z` be a compact set of increments such that at each `x ∈ Z` the range of the
derivative of `S` at `x` and the directions `S_δ(x) - S(x) + d(δ)` of finitely many `δ ∈ 𝒱`
together span `Lᵖ`.

Then there are finitely many variations `δK₁, …, δK_N` in `𝒱` such that at every increment and
weights `(x, c)` near `Z × {0}` the universal operator of the family, the derivative of the
perturbed conformal Floer section `(x, c) ↦ S_c(x) + ∑ cᵢ d(δKᵢ)`, is onto. -/
theorem exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerConformalSection
    [CompleteSpace X] (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hS : ContDiff ℝ 1 (ω.floerConformalSection ρ e J Ks Kt w))
    {𝒱 : Set (ℝ × ℝ → V → ℝ)} {d : (ℝ × ℝ → V → ℝ) → Lp V p μ}
    (hGδc : ∀ δ ∈ 𝒱, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δ z y) Kt)) (U ×ˢ univ))
    (hGδL : ∀ δ ∈ 𝒱, ∃ Lδ : ℝ≥0, ∀ z,
      LipschitzWith Lδ (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δ z y) Kt z))
    (hδ : ∀ δ ∈ 𝒱, ∀ z, Differentiable ℝ (δ z))
    (hSδ : ∀ δ ∈ 𝒱,
      ContDiff ℝ 1 (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δ z y) Kt w))
    {Z : Set X} (hZ : IsCompact Z)
    (hspan : ∀ x ∈ Z, ∃ t : Finset (ℝ × ℝ → V → ℝ), ↑t ⊆ 𝒱 ∧
      LinearMap.range (fderiv ℝ (ω.floerConformalSection ρ e J Ks Kt w) x : X →ₗ[ℝ] Lp V p μ) ⊔
        Submodule.span ℝ ((fun δ ↦
          ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δ z y) Kt w x -
            ω.floerConformalSection ρ e J Ks Kt w x + d δ) '' t) = ⊤) :
    ∃ (N : ℕ) (δK : Fin N → ℝ × ℝ → V → ℝ), (∀ i, δK i ∈ 𝒱) ∧
      ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}), Surjective
        (fderiv ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w fun i ↦ d (δK i)) xc) := by
  set S := ω.floerConformalSection ρ e J Ks Kt w
  set Sδ := fun δ : ℝ × ℝ → V → ℝ ↦
    ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δ z y) Kt w
  -- One finite set `t ⊆ 𝒱` of variations spans the cokernel of `D_x` at every `x ∈ Z`.
  obtain ⟨t, ht𝒱, htZ⟩ :=
    ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top
      (T := fderiv ℝ S) (v := fun δ x ↦ Sδ δ x - S x + d δ) hZ
      (fun x _ ↦ (hS.continuous_fderiv one_ne_zero).continuousAt)
      (fun δ hδ𝒱 x _ ↦
        (((hSδ δ hδ𝒱).continuous.sub hS.continuous).add continuous_const).continuousAt)
      hspan
  -- Enumerate `t` as `δK₁, …, δK_N`.
  set δK : Fin t.card → ℝ × ℝ → V → ℝ := fun i ↦ (t.equivFin.symm i : ℝ × ℝ → V → ℝ)
  have hδK𝒱 (i : Fin t.card) : δK i ∈ 𝒱 := ht𝒱 (t.equivFin.symm i).property
  choose! Lδ hLδ using hGδL
  set f := ω.perturbedFloerConformalSection ρ e J Ks Kt δK w fun i ↦ d (δK i)
  -- The perturbed section is affine in the weights, hence `C¹`.
  have hf_eq : f = fun xc ↦ S xc.1 + ∑ i, xc.2 i • (Sδ (δK i) xc.1 - S xc.1 + d (δK i)) :=
    funext fun xc ↦ perturbedFloerConformalSection_eq_add_sum he hU hJc hGc
      (fun i ↦ hGδc _ (hδK𝒱 i)) hρ hw hwB hJC hJL hGL (fun i ↦ hLδ _ (hδK𝒱 i)) hKs
      (fun i ↦ hδ _ (hδK𝒱 i)) xc.1 xc.2
  have hSi (i : Fin t.card) : ContDiff ℝ 1 (Sδ (δK i)) := hSδ _ (hδK𝒱 i)
  have hf : ContDiff ℝ 1 f := by
    rw [hf_eq]
    fun_prop
  -- Its derivative is onto on an open set, which contains `Z × {0}`.
  have hopen : IsOpen {xc | Surjective (fderiv ℝ f xc)} :=
    TauCeti.isOpen_setOf_surjective_of_completeSpace.preimage
      (hf.continuous_fderiv one_ne_zero)
  refine ⟨t.card, δK, hδK𝒱, hopen.mem_nhdsSet.2 ?_⟩
  rintro ⟨x, c⟩ ⟨hx, rfl : c = 0⟩
  refine (surjective_fderiv_perturbedFloerConformalSection_iff he hU hJc hGc
    (fun i ↦ hGδc _ (hδK𝒱 i)) hρ hw hwB hJC hJL hGL (fun i ↦ hLδ _ (hδK𝒱 i)) hKs
    (fun i ↦ hδ _ (hδK𝒱 i)) (hf.differentiable one_ne_zero _)).2 ?_
  have h0 : (fun z y ↦ Ks z y + ∑ i, (0 : Fin t.card → ℝ) i * δK i z y) = Ks := by
    funext z y
    simp
  have hrange : (Set.range fun i ↦ Sδ (δK i) x - S x + d (δK i)) =
      (fun δ ↦ Sδ δ x - S x + d δ) '' t := by
    rw [Set.image_eq_range]
    -- The subtypes of `t` as a finset and as a set agree: `Finset.mem_coe` is `Iff.rfl`.
    exact t.equivFin.symm.surjective.range_comp fun j : t ↦ Sδ j x - S x + d j
  rw [h0, hrange]
  exact htZ.self_of_nhdsSet x hx

end Cover

/-! ### Hamiltonian variations along the conformal Floer solutions of a compact set -/

section HamiltonianVariations

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- The change `ρ^(-1/2) (F(J, K_s + δK, K_t)(v) - F(J, K_s, K_t)(v))` of the Floer operator in the
orthonormal frame is `-ρ^(-1/2) X_{δK}(v)`. -/
private theorem inv_sqrt_smul_floerOperator_add_sub (hKs : ∀ z, Differentiable ℝ (Ks z))
    {δK : ℝ × ℝ → V → ℝ} (hδK : ContDiff ℝ 1 (uncurry δK)) (v : ℝ × ℝ → V) (z : ℝ × ℝ) :
    (√(ρ z))⁻¹ • (ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt v z -
      ω.floerOperator J Ks Kt v z) = -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) (v z)) := by
  rw [ω.floerOperator_add_sub_floerOperator J Ks Kt δK v z (hKs z (v z))
    (((hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) (v z)), smul_neg]

omit [Fact (1 ≤ p)] in
/-- **The change of the Floer operator under a variation is in every `Lᵖ` of the area measure.**
For a conformal weight `ρ` on `U`, `K_s(z)` differentiable, a jointly `C¹` variation `δK` with
compact support lying over `U` and a map `v` continuous on `U`, the change
`ρ^(-1/2) (F(J, K_s + δK, K_t)(v) - F(J, K_s, K_t)(v))` of the Floer operator in the orthonormal
frame, which is `-ρ^(-1/2) X_{δK}(v)`, lies in `Lᵖ(U, ρ ds dt; V)` for every `p`. -/
theorem memLp_inv_sqrt_smul_floerOperator_add_sub (hρ : IsWeight U ρ)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {δK : ℝ × ℝ → V → ℝ} (hδK : ContDiff ℝ 1 (uncurry δK))
    (hδKc : HasCompactSupport (uncurry δK)) (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ)
    {v : ℝ × ℝ → V} (hv : ContinuousOn v U) (q : ℝ≥0∞) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • (ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt v z -
      ω.floerOperator J Ks Kt v z)) q (areaMeasure U ρ) := by
  rw [funext (inv_sqrt_smul_floerOperator_add_sub (ρ := ρ) (ω := ω) (J := J) (Kt := Kt) hKs hδK v)]
  exact ω.memLp_inv_sqrt_smul_hamiltonianVectorField_comp hρ hδK hδKc hδKU hv q

omit [Fact (1 ≤ p)] in
/-- **Classes of the changes of the Floer operator under variations.** For a conformal weight `ρ`
on `U`, `K_s(z)` differentiable and a map `v` continuous on `U`, the changes
`ρ^(-1/2) (F(J, K_s + δK, K_t)(v) - F(J, K_s, K_t)(v))` of the Floer operator in the orthonormal
frame have classes `d(δK)` in `Lᵖ(U, ρ ds dt; V)`, chosen at once for all jointly `C¹` variations
`δK` with compact support lying over `U`. -/
theorem exists_forall_ae_eq_inv_sqrt_smul_floerOperator_add_sub (hρ : IsWeight U ρ)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {v : ℝ × ℝ → V} (hv : ContinuousOn v U) :
    ∃ d : (ℝ × ℝ → V → ℝ) → Lp V p (areaMeasure U ρ), ∀ δK : ℝ × ℝ → V → ℝ,
      ContDiff ℝ 1 (uncurry δK) → HasCompactSupport (uncurry δK) →
        tsupport (uncurry δK) ⊆ U ×ˢ univ → d δK =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ •
          (ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt v z -
            ω.floerOperator J Ks Kt v z) := by
  classical
  refine ⟨fun δK ↦ if h : MemLp (fun z ↦ (√(ρ z))⁻¹ •
      (ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt v z - ω.floerOperator J Ks Kt v z)) p
      (areaMeasure U ρ) then h.toLp _ else 0, fun δK hδK hδKc hδKU ↦ ?_⟩
  have hmem := memLp_inv_sqrt_smul_floerOperator_add_sub (ω := ω) (J := J) (Kt := Kt) hρ hKs hδK
    hδKc hδKU hv p
  simp only [hmem, ↓reduceDIte]
  exact hmem.coeFn_toLp

/-- **Hamiltonian variations detect the cokernel at a regular conformal Floer solution near `w`.**
Let `2 < p < ∞`, let `V` be uniformly convex, let `U` be connected with a weight `ρ` of bounded
geometry, and let the Floer data `(J, K_s, K_t)` and the reference map `w` satisfy the hypotheses
of `TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator`, with
`K_s(z)` differentiable. Let `x = (ξ, ξ_s, ξ_t)` be an increment in `W^{1,p}_0(U, V)` at which
`u = w + ξ` has `ρ^(-1/2) ∂t u = ρ^(-1/2) ∂t w + ξ_t` almost everywhere, essentially bounded, and
along which over `U` the map `u` and `J` are `C²`, `J² = -1`, and `K_s`, `K_t` are `C³`. Suppose
that the linearized Floer operator `D_u` on `W^{1,p}_0(U, V)` has closed range of finite
codimension, as it does when `D_u` is Fredholm. Let `W` be a neighbourhood of the graph of `u` over
a nonempty open subset `O` of `U`, and let `d(δK)` be the class of the change
`ρ^(-1/2) (F(J, K_s + δK, K_t)(w) - F(J, K_s, K_t)(w))` of the Floer operator at `w` in the
orthonormal frame, for every smooth variation `δK` of compact support over `O`.

Then finitely many smooth variations `δK` of `K_s`, of compact support in `W` over `O`, make the
derivative at `x` of the conformal Floer section `S` around `w` onto together with their directions
`S_δ(x) - S(x) + d(δK)`, where `S_δ` is the conformal Floer section of `(J, K_s + δK, K_t)` around
`w`. The derivative at `x` is `D_u`, and these directions are the changes `-ρ^(-1/2) X_{δK}(u)` of
the Floer operator at `u`, so this is the detection of the cokernel of `D_u` by Hamiltonian
variations along `u`
(`exists_finset_subset_conformalHamiltonianVariationsOn_range_sup_span_eq_top`, in the namespace
`TauCeti.SymplecticForm`), read in the universal operator of the variations around `w`. -/
theorem exists_finset_range_fderiv_floerConformalSection_sup_span_eq_top [UniformConvexSpace V]
    (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B B' C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (x : ConformalSobolev.W1p V U ρ p)
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p hρ x z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p hρ x z))
    (hx : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1) =
        (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)
    (hxB : ∀ᵐ z ∂(areaMeasure U ρ),
      ‖(√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p hρ x z))
    (hJJ : ∀ z ∈ U, J z (w z + continuousValue p hρ x z) ∘L
      J z (w z + continuousValue p hρ x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p hρ x z))
    (hKtu : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p hρ x z))
    (hu : ∀ z ∈ U, ContDiffAt ℝ 2 (w + ⇑(continuousValue p hρ x)) z)
    (hDc : IsClosed
      ((ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x))).range :
        Set (Lp V p (areaMeasure U ρ))))
    (hDf : (ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x))).range.CoFG)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p hρ x z))
    {d : (ℝ × ℝ → V → ℝ) → Lp V p (areaMeasure U ρ)}
    (hd : ∀ δK : ℝ × ℝ → V → ℝ, ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) →
      HasCompactSupport (uncurry δK) → tsupport (uncurry δK) ⊆ O ×ˢ univ →
        d δK =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ •
          (ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt w z -
            ω.floerOperator J Ks Kt w z)) :
    ∃ t : Finset (ℝ × ℝ → V → ℝ), (∀ δK ∈ t, ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) ∧
        HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∩ O ×ˢ univ) ∧
      LinearMap.range (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w) x :
          ConformalSobolev.W1p V U ρ p →ₗ[ℝ] Lp V p (areaMeasure U ρ)) ⊔
        Submodule.span ℝ ((fun δK ↦
          ω.floerConformalSection ρ (continuousValue p hρ) J (fun z y ↦ Ks z y + δK z y) Kt w x -
            ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x + d δK) '' t) = ⊤ := by
  set u := w + ⇑(continuousValue p hρ x)
  have he := fst_ae_eq_continuousValue (V := V) hρ hp hpt
  have hUae := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  -- The derivative of the conformal Floer section at `x` is `D_u`, whose coefficients are bounded.
  have hSx : fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w) x =
      ω.floerConformalW1pOperator U ρ p J Ks Kt u :=
    (hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator hρ hp hpt hJc hGc hJ'c
      hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x hXs hXt hx hxB).hasFDerivAt.fderiv
  have hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ) :=
    ω.memLp_top_floerConformalJetCoeff hUae hJc hJ'c hG'c hρ.isWeight.aemeasurable
      (hw.add (continuousValue p hρ x).continuous.aestronglyMeasurable) hJC hJ'K hG'K
      (fun z ↦ hJ z _) (fun z ↦ hG z _) hXs hXt hxB
  -- Finitely many Hamiltonian variations along `u`, in `W` over `O`, span a complement of the
  -- range of `D_u`.
  have hW' (z : ℝ × ℝ) (hz : z ∈ O) : W ∩ O ×ˢ univ ∈ 𝓝 (z, u z) :=
    inter_mem (hW z hz) (prod_mem_nhds (hO.mem_nhds hz) univ_mem)
  obtain ⟨t, ht, htop⟩ :=
    exists_finset_subset_conformalHamiltonianVariationsOn_range_sup_span_eq_top
    (ENNReal.one_lt_two.trans hp) hpt hρ.isWeight hUc hJu hJJ hKsu hKtu hu hM hDc hDf hO hOne hOU
    hW'
  choose δK hδK using fun g : t ↦ mem_conformalHamiltonianVariationsOn_iff.1 (ht g.property)
  -- The direction of the variation `δK g` at `x` is `g`.
  have hdir (g : t) :
      ω.floerConformalSection ρ (continuousValue p hρ) J (fun z y ↦ Ks z y + δK g z y) Kt w x -
        ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x + d (δK g) = g := by
    obtain ⟨hδ, hδc, hδW, hg⟩ := hδK g
    have hδ₂ : ContDiff ℝ 2 (uncurry (δK g)) := hδ.of_le (WithTop.coe_le_coe.2 le_top)
    have hδU : tsupport (uncurry (δK g)) ⊆ U ×ˢ univ :=
      hδW.trans (inter_subset_right.trans (prod_mono hOU subset_rfl))
    obtain ⟨Lδ, hLδ⟩ :=
      exists_lipschitzWith_floerConformalZerothOrder_add hρ.isWeight hG hG'K hKs hδ₂ hδc hδU
    refine Lp.ext ((floerConformalSection_sub_floerConformalSection_add_ae_eq he hUae hJc hGc
      (continuousOn_floerConformalZerothOrder_add hρ.isWeight hGc hKs (hδ₂.of_le one_le_two))
      hρ.isWeight.aemeasurable hw hwB hJC
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z))
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)) hLδ hKs
      (fun z ↦ (hδ₂.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero)
      ((hd _ hδ hδc (hδW.trans inter_subset_right)).trans (.of_forall
        (inv_sqrt_smul_floerOperator_add_sub hKs (hδ₂.of_le one_le_two) w))) x).trans ?_)
    exact hg.symm
  classical
  refine ⟨t.attach.image δK, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hδ
    exact ⟨(hδK g).1, (hδK g).2.1, (hδK g).2.2.1⟩
  · rw [hSx, eq_top_iff, ← htop]
    refine sup_le_sup_left (Submodule.span_le.2 fun g hg ↦ Submodule.subset_span ?_) _
    exact ⟨δK ⟨g, hg⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hdir _⟩

/-- **One finite family of Hamiltonian variations for a compact set of conformal Floer
solutions.** Let `2 < p < ∞`, let `V` be uniformly convex, let `U` be connected with a weight `ρ`
of bounded geometry, and let the Floer data `(J, K_s, K_t)` and the reference map `w` satisfy the
hypotheses of `TauCeti.SymplecticForm.contDiff_floerConformalSection`, with `K_s(z)`
differentiable. Let `Z` be a compact set of increments in `W^{1,p}_0(U, V)`, such as a compact
moduli space of Floer solutions near `w`, at each point `x = (ξ, ξ_s, ξ_t)` of which the map
`u = w + ξ` satisfies the hypotheses of
`TauCeti.SymplecticForm.exists_finset_range_fderiv_floerConformalSection_sup_span_eq_top`: the
Hamiltonian vector fields are differentiable along `u`, `ρ^(-1/2) ∂t u = ρ^(-1/2) ∂t w + ξ_t` almost
everywhere and is essentially bounded, over `U` the map `u` and `J` are `C²` along `u` with
`J² = -1` and `K_s`, `K_t` are `C³` along `u`, and the linearized Floer operator `D_u` on
`W^{1,p}_0(U, V)` has closed range of finite codimension, as it does when `D_u` is Fredholm. Let
`W` be a neighbourhood of the graphs of all these maps `u` over a nonempty open subset `O` of `U`.

Then there are finitely many smooth variations `δKᵢ` of `K_s`, of compact support in `W`, with
classes `dᵢ` of the changes `ρ^(-1/2) (F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w))` of the Floer
operator in the orthonormal frame, such that at every increment and weights `(x, c)` near
`Z × {0}` the universal operator of the family, the derivative of the perturbed conformal Floer
section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ`, is onto. -/
theorem
    exists_hamiltonianVariations_eventually_nhdsSet_surjective_fderiv_perturbedFloerConformalSection
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p)
    (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {Z : Set (ConformalSobolev.W1p V U ρ p)}
    (hZ : IsCompact Z)
    (hXs : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p hρ x z))
    (hXt : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p hρ x z))
    (hx : ∀ x ∈ Z, ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1) =
        (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)
    (hxB : ∀ x ∈ Z, ∃ B' : ℝ, ∀ᵐ z ∂(areaMeasure U ρ),
      ‖(√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p hρ x z))
    (hJJ : ∀ x ∈ Z, ∀ z ∈ U, J z (w z + continuousValue p hρ x z) ∘L
      J z (w z + continuousValue p hρ x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p hρ x z))
    (hKtu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p hρ x z))
    (hu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 2 (w + ⇑(continuousValue p hρ x)) z)
    (hDc : ∀ x ∈ Z, IsClosed
      ((ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x))).range :
        Set (Lp V p (areaMeasure U ρ))))
    (hDf : ∀ x ∈ Z,
      (ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x))).range.CoFG)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ x ∈ Z, ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p hρ x z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p (areaMeasure U ρ)),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∧
        d i =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ •
          (ω.floerOperator J (fun z' y ↦ Ks z' y + δK i z' y) Kt w z -
            ω.floerOperator J Ks Kt w z)) ∧
      ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}), Surjective (fderiv ℝ
        (ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d) xc) := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
    rw [empty_prod, nhdsSet_empty]
    exact eventually_bot
  -- `w` is continuous on `U`, since `w + ξ` is for `x ∈ Z`.
  have hwU : ContinuousOn w U := by
    have h : ContinuousOn (w + ⇑(continuousValue p hρ x₀)) U := fun z hz ↦
      (hu x₀ hx₀ z hz).continuousAt.continuousWithinAt
    simpa using h.sub (continuousValue p hρ x₀).continuous.continuousOn
  -- The classes `d(δK)` of the changes of the Floer operator at `w` in the orthonormal frame.
  obtain ⟨d, hd⟩ := exists_forall_ae_eq_inv_sqrt_smul_floerOperator_add_sub (p := p) (ω := ω)
    (J := J) (Kt := Kt) hρ.isWeight hKs hwU
  -- The admissible variations are the smooth ones of compact support in `W` over `O`.
  let 𝒱 : Set (ℝ × ℝ → V → ℝ) := {δK | ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) ∧
    HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∩ O ×ˢ univ}
  have h𝒱₂ (δK : ℝ × ℝ → V → ℝ) (h : δK ∈ 𝒱) : ContDiff ℝ 2 (uncurry δK) :=
    h.1.of_le (WithTop.coe_le_coe.2 le_top)
  have h𝒱U (δK : ℝ × ℝ → V → ℝ) (h : δK ∈ 𝒱) : tsupport (uncurry δK) ⊆ U ×ˢ univ :=
    h.2.2.trans (inter_subset_right.trans (prod_mono hOU subset_rfl))
  have he := fst_ae_eq_continuousValue (V := V) hρ hp hpt
  have hUae := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  -- At each point of `Z`, finitely many admissible variations detect the cokernel.
  obtain ⟨n, δK, hδK𝒱, hev⟩ :=
    exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerConformalSection he hUae hJc hGc
      hρ.isWeight.aemeasurable hw hwB hJC
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z))
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)) hKs
      (contDiff_floerConformalSection he hUae hJc hGc hJ'c hG'c hρ.isWeight.aemeasurable hw hwB
        hJC hJ hJ'K hJ'u hG hG'K hG'u)
      (𝒱 := 𝒱) (d := d)
      (fun δK h ↦ continuousOn_floerConformalZerothOrder_add hρ.isWeight hGc hKs
        ((h𝒱₂ δK h).of_le one_le_two))
      (fun δK h ↦ exists_lipschitzWith_floerConformalZerothOrder_add hρ.isWeight hG hG'K hKs
        (h𝒱₂ δK h) h.2.1 (h𝒱U δK h))
      (fun δK h z ↦
        ((h𝒱₂ δK h).comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero)
      (fun δK h ↦ contDiff_floerConformalSection_add hρ.isWeight he hUae hJc hGc hJ'c hG'c
        hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs (h𝒱₂ δK h) h.2.1
        (h𝒱U δK h))
      hZ fun x hxZ ↦ by
        obtain ⟨B', hB'⟩ := hxB x hxZ
        exact exists_finset_range_fderiv_floerConformalSection_sup_span_eq_top hρ hUc hp hpt hJc
          hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs x (hXs x hxZ) (hXt x hxZ)
          (hx x hxZ) hB' (hJu x hxZ) (hJJ x hxZ) (hKsu x hxZ) (hKtu x hxZ) (hu x hxZ) (hDc x hxZ)
          (hDf x hxZ) hO hOne hOU (hW x hxZ) fun δK hδK hδKc hδKO ↦
            hd δK (hδK.of_le (WithTop.coe_le_coe.2 le_top)) hδKc
              (hδKO.trans (prod_mono hOU subset_rfl))
  refine ⟨n, δK, fun i ↦ d (δK i), fun i ↦ ⟨(hδK𝒱 i).1, (hδK𝒱 i).2.1,
    (hδK𝒱 i).2.2.trans inter_subset_left, ?_⟩, hev⟩
  exact hd _ ((h𝒱₂ _ (hδK𝒱 i)).of_le one_le_two) (hδK𝒱 i).2.1 (h𝒱U _ (hδK𝒱 i))

end HamiltonianVariations

end TauCeti.SymplecticForm
