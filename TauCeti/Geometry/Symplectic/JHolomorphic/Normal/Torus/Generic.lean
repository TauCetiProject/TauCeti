/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Perturbation
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Fredholm.ConstantNullity
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.ZeroCount
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Generic normal operators of a torus are nondegenerate

Let `Λ` be a full lattice in `ℂ` and `D = ∂bar + ν + μ conj` a normal Cauchy–Riemann operator on
the trivial line over the torus `ℂ ⧸ Λ`, with smooth coefficients `ν μ : ℂ ⧸ Λ → ℂ`. In Taubes's
count of pseudoholomorphic curves an embedded square-zero torus is weighted through the label
`(σ, i)` read off the determinant signs of `D` twisted by the four real flat sign lines of the torus
(`TauCeti.torusTwistSign`), and these signs are labels only at *regular data*, where all four
twisted operators are nondegenerate. Those data form an open set of coefficients for the supremum
norm (`TauCeti.exists_pos_forall_torusTwistSign_eq_of_forall_ne_zero`). This file shows that they
are dense for the supremum norm: changing `ν` by a smooth function of arbitrarily small supremum
makes every twisted operator nondegenerate
(`TauCeti.exists_contMDiff_forall_norm_lt_forall_torusTwistSign_ne_zero`).

**Kernel elements vanish nowhere.** The trivial line has first Chern number `0`, so by the zero
count for real Cauchy–Riemann operators on a line bundle, whose zeros have positive orders adding
up to the first Chern number (`TauCeti.IsRealCauchyRiemannOperator.`
`toSection_ne_zero_of_evalFundamentalClass_nonpos_of_perturbedSobolevL_eq_zero`), a nonzero
solution `σ` of `D σ = 0` has no zero at all
(`TauCeti.ne_zero_of_torusCauchyRiemannOperator_eq_zero`).

**A direction off the range.** Let `w` be a nonzero element of the kernel of the realization
`W^{1,p} → Lᵖ` of `D`, `1 < p < ∞`, the Sobolev class of a smooth `σ` vanishing nowhere. The index
is `0` (`TauCeti.index_torusCauchyRiemannSobolevL_eq_zero`), so the realization is not onto, and,
its range being closed while smooth `(0,1)`-forms are dense, some smooth form `g = c dzbar` lies off
the range. For `a = c / σ`, changing `ν` to `ν + a` changes `D σ` by `a σ dzbar = g`. So the
realization of `∂bar + (ν + a) + μ conj` minus that of `D` sends `w` off the range of `D`
(`TauCeti.exists_contMDiff_torusCauchyRiemannSobolevL_sub_apply_notMem_range`): the crossing map of
the segment from `D` towards this operator is not zero.

**Density.** Along such a segment the nullity drops strictly at every small nonzero parameter
(`ContinuousLinearMap.IsFredholm.eventually_finrank_ker_add_smul_lt`), and the coefficient changes
by a small multiple of `a`. By induction on the nullity, the realization becomes injective, hence
bijective, after a change of `ν` by a smooth function of arbitrarily small supremum
(`TauCeti.exists_contMDiff_forall_norm_lt_bijective_torusCauchyRiemannSobolevL`). In the phase
frame of a sign character the twisted operator has coefficients `ν + π i (c 1 + i c i)` and
`μ e_(-2c)`, so the same change of `ν` acts on every twisted operator. Making the finitely many
twisted operators nondegenerate one at a time, each change too small to destroy the
nondegeneracy already obtained, gives the density of regular data.

Only the supremum of the change is bounded here; smallness of the change in a `Cᵏ` norm, as
needed for density in the `Cᵏ` or `C^∞` topology, is not proved here.

The changes of the coefficient made here are arbitrary smooth functions on the torus; realizing them
by changes of the almost complex structure near an embedded torus is not done here.

## Main results

* `TauCeti.ne_zero_of_torusCauchyRiemannOperator_eq_zero`: a nonzero solution of the normal
  equation of a torus vanishes nowhere.
* `TauCeti.exists_contMDiff_torusCauchyRiemannSobolevL_sub_apply_notMem_range`: a change of `ν`
  moves a given nonzero kernel element off the range.
* `TauCeti.exists_contMDiff_forall_norm_lt_bijective_torusCauchyRiemannSobolevL`: nondegenerate
  normal operators are dense for the supremum norm.
* `TauCeti.exists_contMDiff_forall_norm_lt_forall_torusTwistSign_ne_zero`: regular data, with all
  four twisted operators nondegenerate, are dense for the supremum norm.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators) and Section 3.2 (generic regularity).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Complex ComplexConjugate Filter Topology Module CategoryTheory
open scoped Manifold ContDiff ENNReal NNReal Real

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]

open SmoothAlmostComplexStructure

variable {ν μ : ℂ ⧸ Λ → ℂ}

/-- **Solutions of the normal equation of a torus vanish nowhere.** For smooth coefficients
`ν μ` on a torus `ℂ ⧸ Λ`, a `C¹` function `σ` with `∂bar σ + ν σ + μ conj σ = 0` that is not
identically zero has no zero: the trivial line has first Chern number `0`, which bounds the number
of zeros of a nonzero solution. -/
theorem ne_zero_of_torusCauchyRiemannOperator_eq_zero (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) {σ : ℂ ⧸ Λ → ℂ} (hσ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 σ)
    (hD : ∀ x, torusCauchyRiemannOperator Λ ν μ σ x = 0) (hne : σ ≠ 0) (x : ℂ ⧸ Λ) :
    σ x ≠ 0 := by
  -- Read `σ` in the kernel of the realization on `W^{1,3}`, with zero rough perturbation.
  let A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ) :=
    Classical.choice FiniteBundleAtlas.nonempty
  have : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  let s : Cₛ^((1 : ℕ) : ℕ∞ω)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯ :=
    ⟨fun x ↦ σ x, Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, hσ⟩⟩
  have hDs := contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator (Λ := Λ) le_rfl hν hμ
  have hR := isRealCauchyRiemannOperator_torusCauchyRiemannOperator (Λ := Λ) ν μ
  set ξ := SobolevSection.ofContMDiffSection A volume ((3 : ℝ≥0) : ℝ≥0∞) 1 s
  have hξ : hR.perturbedSobolevL A hDs volume (p := (3 : ℝ≥0)) (q := (3 : ℝ≥0)) (by norm_num)
      le_rfl 0 ξ = 0 := by
    rw [IsRealCauchyRiemannOperator.perturbedSobolevL_apply,
      hR.sobolevL_ofContMDiffSection_eq_zero A hDs (s := s) hD, zero_add,
      IsRealCauchyRiemannOperator.perturbationL_apply, ContinuousLinearMap.map_zero]
    exact map_zero (zeroOnePartSobolevL A volume ((3 : ℝ≥0) : ℝ≥0∞) 0)
  have hsec : SobolevSection.toSection ξ = σ := SobolevSection.toSection_ofContMDiffSection s
  have hrep : SobolevSection.HasContinuousRepresentatives A volume ((3 : ℝ≥0) : ℝ≥0∞) 1 :=
    .of_two_lt_mul (by norm_num)
  have hξne : ξ ≠ 0 := fun h ↦ hne (hsec ▸ (SobolevSection.toSection_eq_zero_iff hrep).2 h)
  have h := hR.toSection_ne_zero_of_evalFundamentalClass_nonpos_of_perturbedSobolevL_eq_zero A hDs
    (by norm_num) (by norm_num) le_rfl 0
    (by rw [lineFirstChernClass_def, complexEulerClass_trivial, map_zero, ULift.zero_down]) hξ
    (hR.finite_setOf_toSection_eq_zero_of_perturbedSobolevL_eq_zero A hDs (by norm_num)
      (by norm_num) le_rfl 0 hξ hξne) x
  rwa [hsec] at h

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **The change of `ν` on a smooth section.** For smooth `a` and `s`, and a smooth
`(0,1)`-form `g` with `g x 1 = a x * s x`, that is `g = a s dzbar`, the realization of
`∂bar + (ν + a) + μ conj` minus that of `∂bar + ν + μ conj` sends the Sobolev class of `s` to the
Sobolev class of `g`. -/
private theorem torusCauchyRiemannSobolevL_add_sub_apply_ofContMDiffSection {a : ℂ ⧸ Λ → ℂ}
    (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a) {s : ∀ x, Trivial (ℂ ⧸ Λ) ℂ x}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% s))
    (g : smoothZeroOneSections ℂ (Trivial (ℂ ⧸ Λ) ℂ)) (hg : ∀ x, g.val x (1 : ℂ) = a x * s x) :
    (torusCauchyRiemannSobolevL A (hν.add ha) hμ p - torusCauchyRiemannSobolevL A hν hμ p)
        (SobolevSection.ofContMDiffSection A volume p 1 ⟨s, hs.of_le (by simp)⟩) =
      smoothZeroOneSectionsToSobolev A p g := by
  have hR := isRealCauchyRiemannOperator_torusCauchyRiemannOperator (Λ := Λ) ν μ
  have hRa := isRealCauchyRiemannOperator_torusCauchyRiemannOperator (Λ := Λ) (ν + a) μ
  rw [sub_apply, torusCauchyRiemannSobolevL_def, torusCauchyRiemannSobolevL_def]
  -- The realizations on the smooth section are the Sobolev classes of the smooth forms.
  refine (congrArg₂ (· - ·)
    (hRa.sobolevL_ofContMDiffSection A
      (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl (hν.add ha) hμ) ⟨s, hs⟩)
    (hR.sobolevL_ofContMDiffSection A
      (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) ⟨s, hs⟩)).trans ?_
  rw [← map_sub]
  congr 1
  refine Subtype.ext (ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  -- `g` is a `(0,1)`-form, so `g v = conj v • g 1`.
  set G : ℂ →L[ℝ] ℂ := g.val x
  have hG1 : G 1 = a x * s x := hg x
  have hGx : ContinuousLinearMap.antilinearOfOneL ℂ (G 1) = G :=
    ContinuousLinearMap.antilinearOfOneL_apply_eq_of_antilinear G fun v ↦ by
      have h := isZeroOneForm_iff.1 (mem_smoothZeroOneSections_iff.1 g.property x) v
      rwa [ofComplexManifold_apply] at h
  simp only [Submodule.coe_sub, ContMDiffSection.coe_sub, Pi.sub_apply, hRa.smoothL_apply,
    hR.smoothL_apply]
  rw [sub_apply]
  -- The tangent space of the torus at `x` is `ℂ` by definition, and `g.val x` is `G`.
  change ℂ at v
  change _ = G v
  rw [← hGx, ContinuousLinearMap.antilinearOfOneL_apply_apply,
    smul_eq_mul, hG1, torusCauchyRiemannOperator_apply, torusCauchyRiemannOperator_apply,
    Pi.add_apply, ContMDiffSection.coeFn_mk]
  ring

/-- **A change of `ν` moves a kernel element off the range.** For a nonzero element `w` of the
kernel of the realization `W^{1,p} → Lᵖ` of the normal operator `D = ∂bar + ν + μ conj` of a torus,
`1 < p < ∞`, there is a smooth `a` such that the realization of `∂bar + (ν + a) + μ conj` minus that
of `D` sends `w` off the range of `D`. -/
theorem exists_contMDiff_torusCauchyRiemannSobolevL_sub_apply_notMem_range (hp : 1 < p)
    (hp_top : p ≠ ⊤) {w : SobolevSection A volume p 1}
    (hw : torusCauchyRiemannSobolevL A hν hμ p w = 0) (hw0 : w ≠ 0) :
    ∃ (a : ℂ ⧸ Λ → ℂ) (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a),
      (torusCauchyRiemannSobolevL A (hν.add ha) hμ p - torusCauchyRiemannSobolevL A hν hμ p) w ∉
        (torusCauchyRiemannSobolevL A hν hμ p).range := by
  have hF := isFredholm_torusCauchyRiemannSobolevL A hν hμ p hp hp_top
  -- The realization is not onto: its index is `0` and its kernel is not zero.
  have hrange : (torusCauchyRiemannSobolevL A hν hμ p).range ≠ ⊤ := fun htop ↦
    hw0 ((ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hF.finite_ker
      (LinearMap.range_eq_top.1 htop) (index_torusCauchyRiemannSobolevL_eq_zero A hν hμ hp hp_top)
      ).injective (hw.trans (map_zero _).symm))
  -- So some smooth `(0,1)`-form `g` is not in its closed range.
  obtain ⟨g, hg⟩ : ∃ g, smoothZeroOneSectionsToSobolev A p g ∉
      (torusCauchyRiemannSobolevL A hν hμ p).range := by
    by_contra! h
    refine hrange (eq_top_iff.2 fun y _ ↦ ?_)
    exact (hF.isClosed_range.closure_subset_iff.2 (Set.range_subset_iff.2 h))
      (denseRange_smoothZeroOneSectionsToSobolev A hp_top y)
  -- The kernel element is the Sobolev class of a smooth section `s`, which vanishes nowhere.
  have hw' := hw
  rw [torusCauchyRiemannSobolevL_def] at hw'
  obtain ⟨s, hs, rfl, hDs⟩ :=
    IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero A _ _ hp hw'
  have hσ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ (s x : ℂ) := (Trivial.contMDiff_mk_iff.1 hs).2
  have hσ0 : ∀ x, s x ≠ 0 := by
    refine ne_zero_of_torusCauchyRiemannOperator_eq_zero hν hμ (hσ.of_le (by simp)) hDs ?_
    intro h
    apply hw0
    have h0 : (⟨s, hs.of_le (by simp)⟩ : Cₛ^((1 : ℕ) : ℕ∞ω)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) = 0 :=
      ContMDiffSection.ext fun x ↦ congrFun h x
    rw [h0, map_zero]
  -- The value of `g` on `1`, divided by `s`, is the required coefficient `a`, with `g = a s dzbar`.
  have hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ g.val x (1 : ℂ) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contMDiff fun x ↦
      AddSubgroup.contMDiffAt_oneForm_quotient_iff.1 (g.val.contMDiff x)
  have hinv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ (s x : ℂ)⁻¹ := fun x ↦
    (contDiffAt_inv ℝ (hσ0 x)).comp_contMDiffAt (hσ x)
  have ha := contDiff_mul.comp_contMDiff (hG.prodMk_space hinv)
  refine ⟨_, ha, fun hmem ↦ hg ?_⟩
  rwa [torusCauchyRiemannSobolevL_add_sub_apply_ofContMDiffSection A hν hμ ha hs g
    fun x ↦ (inv_mul_cancel_right₀ (hσ0 x) _).symm] at hmem

/-- The nullity of the realization of the normal operator of a torus drops after a change of `ν`
by a smooth function of supremum less than `ε`, as long as the kernel is not zero: the change is a
small multiple of a direction moving a kernel element off the range. -/
private theorem exists_contMDiff_forall_norm_lt_finrank_ker_torusCauchyRiemannSobolevL_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hker : (torusCauchyRiemannSobolevL A hν hμ p).ker ≠ ⊥)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℂ ⧸ Λ → ℂ) (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a), (∀ x, ‖a x‖ < ε) ∧
      finrank ℝ (torusCauchyRiemannSobolevL A (hν.add ha) hμ p).ker <
        finrank ℝ (torusCauchyRiemannSobolevL A hν hμ p).ker := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨b, hb, hbw⟩ :=
    exists_contMDiff_torusCauchyRiemannSobolevL_sub_apply_notMem_range A hν hμ hp hp_top hw hw0
  have hdrop := (isFredholm_torusCauchyRiemannSobolevL A hν hμ p hp hp_top
    ).eventually_finrank_ker_add_smul_lt hw hbw
  -- `b` is bounded on the compact torus, so small multiples of it are small.
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖b x‖ ≤ C :=
    (isCompact_univ.image hb.continuous.norm).bddAbove.imp fun C hC x ↦
      hC (Set.mem_image_of_mem _ (Set.mem_univ x))
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| * C < ε := by
    have h : Tendsto (fun t : ℝ ↦ |t| * C) (𝓝 0) (𝓝 (|0| * C)) :=
      (continuous_abs.mul continuous_const).tendsto 0
    rw [abs_zero, zero_mul] at h
    exact nhdsWithin_le_nhds (h.eventually (gt_mem_nhds hε))
  obtain ⟨t, ht, htε⟩ := (hdrop.and hsmall).exists
  -- The realization with coefficient `ν + t b` is the point at `t` of the segment towards `ν + b`.
  have hta : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ (t : ℂ) * b x :=
    (contDiff_const.mul contDiff_id).contMDiff.comp hb
  refine ⟨fun x ↦ (t : ℂ) * b x, hta, fun x ↦ ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg t)).trans_lt htε
  · rwa [torusCauchyRiemannSobolevL_congr A (hν.add hta) hμ p
      (hν.add_mul_sub (hν.add hb) (t : ℂ)) (hμ.add_mul_sub hμ (t : ℂ))
      (funext fun x ↦ by simp) (funext fun x ↦ by simp),
      torusCauchyRiemannSobolevL_add_smul_sub A hν hμ p (hν.add hb) hμ t]

/-- **Nondegenerate normal operators of a torus are dense for the supremum norm.** For smooth
coefficients `ν μ` on a torus `ℂ ⧸ Λ`, `1 < p < ∞` and `ε > 0`, there is a smooth `a` with
`|a| < ε` everywhere such that the realization `W^{1,p} → Lᵖ` of `∂bar + (ν + a) + μ conj` is
bijective. Only the supremum of `a` is bounded, not its derivatives. -/
theorem exists_contMDiff_forall_norm_lt_bijective_torusCauchyRiemannSobolevL (hp : 1 < p)
    (hp_top : p ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℂ ⧸ Λ → ℂ) (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a), (∀ x, ‖a x‖ < ε) ∧
      Function.Bijective (torusCauchyRiemannSobolevL A (hν.add ha) hμ p) := by
  -- Induction on the nullity, generalizing the coefficient `ν` and the size `ε`.
  induction h : finrank ℝ (torusCauchyRiemannSobolevL A hν hμ p).ker using Nat.strong_induction_on
    generalizing ν ε with
  | _ n ih =>
    by_cases hker : (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥
    · refine ⟨fun _ ↦ 0, contMDiff_const, fun x ↦ by simpa using hε, ?_⟩
      rw [torusCauchyRiemannSobolevL_congr A (hν.add contMDiff_const) hμ p hν hμ
        (funext fun x ↦ by simp) rfl]
      exact bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot A hν hμ hp hp_top hker
    · obtain ⟨b, hb, hbε, hlt⟩ :=
        exists_contMDiff_forall_norm_lt_finrank_ker_torusCauchyRiemannSobolevL_lt A hν hμ hp
          hp_top hker (half_pos hε)
      obtain ⟨c, hc, hcε, hbij⟩ := ih _ (h ▸ hlt) (hν.add hb) (half_pos hε) rfl
      refine ⟨b + c, hb.add hc, fun x ↦ ?_, ?_⟩
      · calc ‖(b + c) x‖ ≤ ‖b x‖ + ‖c x‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hbε x) (hcε x)
          _ = ε := add_halves ε
      · rwa [torusCauchyRiemannSobolevL_congr A ((hν.add hb).add hc) hμ p (hν.add (hb.add hc)) hμ
          (add_assoc _ _ _) rfl] at hbij

/-- The twisted operators of the characters of a finite set `S` become nondegenerate after a change
of `ν` by a smooth function of supremum less than `ε`: the characters are treated one at a time,
each change too small to destroy the nondegeneracy already obtained. -/
private theorem exists_contMDiff_forall_norm_lt_forall_mem_torusTwistSign_ne_zero
    (hp : 1 < p) (hp_top : p ≠ ⊤) (S : Finset (Λ →+ ZMod 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℂ ⧸ Λ → ℂ) (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a), (∀ x, ‖a x‖ < ε) ∧
      ∀ χ ∈ S, torusTwistSign A (hν.add ha) hμ hp hp_top χ ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing ν ε with
  | empty =>
    exact ⟨fun _ ↦ 0, contMDiff_const, fun x ↦ by simpa using hε, by simp⟩
  | insert χ S hχS ih =>
    obtain ⟨a, ha, haε, hS⟩ := ih hν (half_pos hε)
    -- Below some `δ < ε / 2`, changes of `ν + a` keep the nonzero signs at the characters of `S`.
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ε / 2 ∧ ∀ χ' ∈ S, ∀ {ν' : ℂ ⧸ Λ → ℂ}
        (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν'), (∀ x, ‖ν' x - (ν + a) x‖ < δ) →
          torusTwistSign A hν' hμ hp hp_top χ' = torusTwistSign A (hν.add ha) hμ hp hp_top χ' := by
      have hδε : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ε / 2 :=
        nhdsWithin_le_nhds (gt_mem_nhds (half_pos hε))
      refine hδε.and ((Filter.eventually_all_finset S).2 fun χ' hχ' ↦ ?_)
      obtain ⟨δ, hδ, hδχ⟩ :=
        exists_pos_forall_torusTwistSign_eq A (hν.add ha) hμ hp hp_top χ' (hS χ' hχ')
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hδ)] with δ' hδ' ν' hν' hν'ν
      exact hδχ hν' hμ (fun x ↦ (hν'ν x).trans hδ') fun x ↦ by simpa using hδ
    obtain ⟨δ, ⟨hδε, hδS⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
    -- Make the operator twisted by `χ`, in the phase frame of its lift, bijective by a change of
    -- its coefficient `ν + a + π i (c 1 + i c i)` smaller than `δ`.
    set K : ℂ := π * I * (signCharacterLift χ 1 + I * signCharacterLift χ I)
    obtain ⟨c, hc, hcδ, hbij⟩ :=
      exists_contMDiff_forall_norm_lt_bijective_torusCauchyRiemannSobolevL A
        ((hν.add ha).add (contMDiff_const (c := K)))
        (contDiff_mul.comp_contMDiff
          (hμ.prodMk_space (contMDiff_torusLinearPhase (cexp_neg_two_smul_signCharacterLift χ))))
        hp hp_top hδ
    refine ⟨a + c, ha.add hc, fun x ↦ ?_, fun χ' hχ' ↦ ?_⟩
    · calc ‖(a + c) x‖ ≤ ‖a x‖ + ‖c x‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (haε x) ((hcδ x).trans hδε)
        _ = ε := add_halves ε
    rcases Finset.mem_insert.1 hχ' with rfl | hχ'
    · rw [torusTwistSign_def]
      refine fun h0 ↦ (Module.Ray.detLineSign_eq_zero_iff _).1 h0 ?_
      rwa [torusCauchyRiemannSobolevL_congr A _ _ p _ _ (funext fun x ↦ ?_) rfl] at hbij
      simp only [Pi.add_apply]
      ring
    · rw [hδS χ' hχ' (hν.add (ha.add hc)) fun x ↦ by simpa [add_assoc] using hcδ x]
      exact hS χ' hχ'

/-- **Regular data are dense for the supremum norm.** For smooth coefficients `ν μ` on a torus
`ℂ ⧸ Λ` with finitely many sign characters, `1 < p < ∞` and `ε > 0`, there is a smooth `a` with
`|a| < ε` everywhere such that the normal operator `∂bar + (ν + a) + μ conj` twisted by every sign
character is nondegenerate: all its twisted signs are nonzero, so its label `(σ, i)` is defined.
With `TauCeti.exists_pos_forall_torusTwistSign_eq_of_forall_ne_zero`, regular data are open and
dense for the supremum norm; only the supremum of `a` is bounded, not its derivatives. -/
theorem exists_contMDiff_forall_norm_lt_forall_torusTwistSign_ne_zero [Finite (Λ →+ ZMod 2)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℂ ⧸ Λ → ℂ) (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a), (∀ x, ‖a x‖ < ε) ∧
      ∀ χ, torusTwistSign A (hν.add ha) hμ hp hp_top χ ≠ 0 := by
  have := Fintype.ofFinite (Λ →+ ZMod 2)
  obtain ⟨a, ha, haε, h⟩ :=
    exists_contMDiff_forall_norm_lt_forall_mem_torusTwistSign_ne_zero A hν hμ hp hp_top
      Finset.univ hε
  exact ⟨a, ha, haε, fun χ ↦ h χ (Finset.mem_univ χ)⟩

end TauCeti
