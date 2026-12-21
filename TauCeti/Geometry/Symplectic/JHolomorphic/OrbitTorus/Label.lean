/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.TwistSign
import TauCeti.Algebra.Module.SignTwisted
import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Classification
import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Parity
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.Complex.Wirtinger.Coefficients
import TauCeti.Analysis.ODE.DysonSeries.SymmetricLoop
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.TwistSign
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Hyperbolic
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.LoopHomotopy
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.LoopInterpolation
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ModelIndex
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# The twisted signs of an orbit torus are read off its return map

Let `γ` be a closed orbit of period `d` of the suspension flow of a surface diffeomorphism and
`C = S¹ × γ` its orbit torus, the torus `ℂ ⧸ Λ` with periods `ℓ` and `d i`. In a unitary
trivialization of its normal line the normal operator of `C` is `∂s + i ∂t + S(t)`, for a
`d`-periodic loop `S` of symmetric real-linear maps of `ℂ`, that is the operator
`2 (∂bar + ν + μ conj)` with `S (Im z) w = 2 (ν z w + μ z conj w)`; every smooth periodic loop has
such smooth coefficients on `ℂ ⧸ Λ` (`TauCeti.exists_contMDiff_apply_im_eq_two_mul`), and they are
unique (`TauCeti.eq_and_eq_of_apply_im_eq_two_mul`). Conversely a loop with smooth coefficients on
`ℂ ⧸ Λ` is smooth (`TauCeti.contDiff_of_apply_im_eq_two_mul`), and `d`-periodic when `d i` is a
period (`TauCeti.periodic_of_apply_im_eq_two_mul`). The linearized return map of `γ` is
`P = Ψ(d)`, for the propagator `Ψ` of `w' = i S(t) w`.
Taubes's label `(σ, i)` of `C` is read off the four determinant signs of the normal operator twisted
by the sign characters of `Λ` (`TauCeti.torusTwistSign`); Ionel and Parker read it off the signs of
`det (1 ∓ P)` (`TauCeti.orbitTorusTwistSign`). This file proves that the two agree for every such
loop:

* **The twisted signs** (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign`). For every sign
  character `χ` the twisted determinant sign is the sign prescribed by `P`: `+` for `χ` nontrivial
  on the circle, `sgn det (1 - P)` for the trivial character and `sgn det (1 + P)` for the
  character nontrivial on the orbit only. At a degenerate twist both signs are `0`.
* **The local series** (`TauCeti.X_mul_derivative_torusWeightSeries_torusTwistSign`). If no
  iterate of `P` has the eigenvalue `1`, the local series `f_(σ, i)` of the label read off the
  twisted signs satisfies `t f' = f ∑_{k ≥ 1} sgn det (1 - P ^ k) t ^ k`: it is the local factor of
  the orbit in the zeta function of the return map.
* **Unitary frames** (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_frame`). In a unitary
  frame `Φ(t) : ℂ → V` of the normal plane `V` along the orbit, compatible with the seam map `P` of
  `V` by `P Φ(t + d) = Φ(t)`, the vertical operator `∂s + K(t) ∂t` reads as the operator of the
  loop `S` given by the connection of the frame
  (`TauCeti.orbitTorusVerticalOperator_frame_apply`). Its return map `Ψ(d)` is conjugate to `P`
  (`TauCeti.comp_dysonSeriesLeft_frameConnection_eq_comp`), so the twisted signs are those
  prescribed by `P` itself, whatever the frame. The local series of the torus is then the series
  `f_(σ, i)` of the label `(det (1 - P) > 0, [det (1 + P) < 0])` of `P`
  (`TauCeti.torusWeightSeries_torusTwistSign_eq_of_frame`), the label with which the orbit tori of
  a symplectic suspension enter Taubes's count.
* **The finite covers** (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_pow`). A finite cover of
  `C` is the torus of a lattice with a basis `k ℓ`, `a ℓ + n d i`, `k, n > 0`, the skew covers
  `a ≠ 0` included, and its normal operator has the same loop `S`. If
  `det (1 - P ^ (2 n)) ≠ 0`, every twisted determinant sign of the cover is the sign prescribed by
  the return map `P ^ n` of the orbit traversed `n` times.

The proof uses the model loops, the constant loops and the constant loops read in a rotating frame,
which carry the signs of their return maps
(`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`) and have every Conley–Zehnder
index (`TauCeti.exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq`), and the propagation of the
identification along continuous families of loops whose return maps stay nondegenerate
(`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous`).

**The proof for the trivial character.** Let `det (1 - P) ≠ 0`. Read in the basis `(1, i)`, the
propagator `t ↦ Ψ(t d)` is a path of symplectic `2 × 2` matrices from the identity
(`TauCeti.exists_path_followsPropagator`), whose Conley–Zehnder index is an integer `m`; let `S_m`
be a nondegenerate model loop of index `m`. By the Conley–Zehnder classification
(`TauCeti.GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq`), the propagators of `S_m` and of
`S` are joined by a homotopy of paths from the identity whose
endpoints stay nondegenerate. It is realized by a continuous family of smooth periodic symmetric
loops `S'_s` whose propagators are uniformly close to the paths of the homotopy
(`TauCeti.exists_continuous_loops_dysonSeriesLeft_eq_of_continuous`). Close enough, the
propagators of `S'_0` and of `S_m`, and those of `S'_1` and of `S`, are joined by segments of
invertible maps, so `S'_0` is joined to `S_m`, and `S'_1` to `S`, by loops with the same return maps
(`TauCeti.exists_loops_dysonSeriesLeft_eq_of_forall_isUnit`). Along these three families the
return maps stay nondegenerate, so the identification passes from `S_m` to `S`.

**The twist along the orbit.** Read in the frame rotating by `e^(-π t i / d)`, the loop `S`
becomes a loop `S₁` with return map `-P`, and the sign of `S` twisted along the orbit is the
untwisted sign of `S₁` (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_rotate`), which is
`sgn det (1 + P)` by the case above. The characters nontrivial on the circle carry the sign `+` on
both sides (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero`).

**The finite covers.** The cover covers the orbit torus `ℂ ⧸ (ℓ ℤ + d i ℤ)`
(`TauCeti.rectangularLattice`), and its coefficients are pulled back from those of `S` there. So
each of its twisted signs is the product of the signs of the orbit torus over the sign characters
restricting to it (`TauCeti.torusTwistSign_eq_coverTwistSign`), which are the signs prescribed by
`P`. Read on `ℤ × ℤ` through the basis `ℓ`, `d i` (`TauCeti.coverTwistSign_map_addEquiv`), these
products are the signs prescribed by `P ^ n` (`TauCeti.coverTwistSign_orbitTorusTwistSign`).

The normal operator of the orbit torus is identified with the vertical operator only in the
suspension cover (`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Slice`); its identification
with the normal operator of the embedded orbit torus in the symplectic suspension itself is not
done here.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2 (the operators of the orbit tori and the signs of `det (1 ∓ P)`).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Section 2.4 (the Conley–Zehnder index).
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate Function Set Matrix
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### The coefficients of a periodic loop on the orbit torus -/

section Coefficients

variable {S : ℝ → ℂ →L[ℝ] ℂ} {d : ℝ} {Λ : AddSubgroup ℂ}

/-- A real-linear map of `ℂ` written `w ↦ 2 (ν w + μ conj w)` is `wirtingerPartsCLM (2 ν) (2 μ)`. -/
private theorem eq_wirtingerPartsCLM_two_mul {f : ℂ →L[ℝ] ℂ} {ν μ : ℂ}
    (h : ∀ w, f w = 2 * (ν * w + μ * conj w)) : f = wirtingerPartsCLM (2 * ν) (2 * μ) :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [h, wirtingerPartsCLM_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- The coefficients of `w ↦ 2 (ν w + μ conj w)` are determined by the map
(`TauCeti.wirtingerPartsCLM_inj`). -/
private theorem coeff_eq_of_two_mul_eq {f : ℂ →L[ℝ] ℂ} {ν μ ν' μ' : ℂ}
    (h : ∀ w, f w = 2 * (ν * w + μ * conj w)) (h' : ∀ w, f w = 2 * (ν' * w + μ' * conj w)) :
    ν = ν' ∧ μ = μ' := by
  obtain ⟨hν, hμ⟩ := wirtingerPartsCLM_inj.1
    ((eq_wirtingerPartsCLM_two_mul h).symm.trans (eq_wirtingerPartsCLM_two_mul h'))
  exact ⟨mul_left_cancel₀ two_ne_zero hν, mul_left_cancel₀ two_ne_zero hμ⟩

/-- On the orbit torus with periods `e (1, 0) = ℓ` and `e (0, 1) = d i`, the imaginary part of
every period is an integer multiple of `d`. -/
private theorem exists_im_eq_intCast_mul {ℓ : ℝ} {e : ℤ × ℤ ≃+ Λ} (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) (g : Λ) : ∃ m : ℤ, (g : ℂ).im = m * d := by
  obtain ⟨⟨m, n⟩, rfl⟩ := e.surjective g
  refine ⟨n, ?_⟩
  rw [im_coe_addEquiv_of_orbitTorusCover (q := 1) (n := 1) (a := 0)
    (by rw [he₁, Nat.cast_one, one_mul]) (by rw [he₂]; push_cast; ring), Nat.cast_one, mul_one]

variable [DiscreteTopology Λ]

/-- **The coefficients of a periodic loop.** Let `Λ` be a lattice whose periods have imaginary
parts in `d ℤ`, such as the orbit torus with periods `ℓ` and `d i` or its covers
(`TauCeti.im_coe_addEquiv_of_orbitTorusCover`). Every `Cⁿ`, `d`-periodic loop `S` of real-linear
maps of `ℂ` is written `S (Im z) w = 2 (ν z w + μ z conj w)` with `Cⁿ` coefficients `ν`, `μ` on
`ℂ ⧸ Λ`, half the Wirtinger coefficients of `S (Im z)`: the normal operator `∂s + i ∂t + S(t)` of
the orbit torus is the operator `2 (∂bar + ν + μ conj)` of `TauCeti.torusTwistSign`. -/
theorem exists_contMDiff_apply_im_eq_two_mul {n : ℕ∞ω}
    (hΛ : ∀ g : Λ, ∃ m : ℤ, (g : ℂ).im = m * d) (hS : ContDiff ℝ n S) (hper : Periodic S d) :
    ∃ ν μ : ℂ ⧸ Λ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ν ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n μ ∧
      ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w) := by
  -- The coefficients on `ℂ`, which are `Λ`-periodic because `S` is `d`-periodic.
  set ν₀ : ℂ → ℂ := fun z ↦ (S z.im : ℂ →ₗ[ℝ] ℂ).complexCoeff / 2
  set μ₀ : ℂ → ℂ := fun z ↦ (S z.im : ℂ →ₗ[ℝ] ℂ).conjCoeff / 2
  have hper' (g : Λ) (z : ℂ) : S (z + Λ.subtype g).im = S z.im := by
    obtain ⟨m, hm⟩ := hΛ g
    rw [AddSubgroup.subtype_apply, Complex.add_im, hm]
    exact hper.int_mul m z.im
  have hν₀ : ν₀ ∈ signTwisted ℝ Λ.subtype 0 :=
    mem_signTwisted_zero.2 fun g z ↦ by simp only [ν₀, hper' g z]
  have hμ₀ : μ₀ ∈ signTwisted ℝ Λ.subtype 0 :=
    mem_signTwisted_zero.2 fun g z ↦ by simp only [μ₀, hper' g z]
  set ν := signTwistedZeroEquivQuotientFun ℝ Λ ⟨ν₀, hν₀⟩
  set μ := signTwistedZeroEquivQuotientFun ℝ Λ ⟨μ₀, hμ₀⟩
  have hνc : (fun z : ℂ ↦ ν z) = ν₀ := funext fun z ↦ signTwistedZeroEquivQuotientFun_apply_mk _ z
  have hμc : (fun z : ℂ ↦ μ z) = μ₀ := funext fun z ↦ signTwistedZeroEquivQuotientFun_apply_mk _ z
  -- The coefficients on `ℂ` are smooth.
  have hSim (v : ℂ) : ContDiff ℝ n fun z : ℂ ↦ S z.im v :=
    (hS.comp Complex.imCLM.contDiff).clm_apply contDiff_const
  have hq {f : ℂ ⧸ Λ → ℂ} (hf : ContDiff ℝ n fun z : ℂ ↦ f z) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n f :=
    (Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ω) le_top f).2
      (contMDiff_iff_contDiff.2 (by rwa [Function.comp_def]))
  refine ⟨ν, μ, hq ?_, hq ?_, fun z w ↦ ?_⟩
  · simp only [hνc, ν₀, LinearMap.complexCoeff_def, ContinuousLinearMap.coe_coe]
    exact (((hSim 1).sub (contDiff_const.mul (hSim I))).div_const 2).div_const 2
  · simp only [hμc, μ₀, LinearMap.conjCoeff_def, ContinuousLinearMap.coe_coe]
    exact (((hSim 1).add (contDiff_const.mul (hSim I))).div_const 2).div_const 2
  · rw [congrFun hνc z, congrFun hμc z]
    have h := DFunLike.congr_fun (LinearMap.eq_wirtingerPartsCLM (S z.im : ℂ →ₗ[ℝ] ℂ)) w
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply,
      smul_eq_mul, smul_eq_mul] at h
    rw [h]
    ring

omit [DiscreteTopology Λ] in
/-- **The coefficients of a loop are unique.** The coefficients `ν`, `μ` with
`S (Im z) w = 2 (ν z w + μ z conj w)` are determined by `S`. -/
theorem eq_and_eq_of_apply_im_eq_two_mul {ν μ ν' μ' : ℂ ⧸ Λ → ℂ}
    (h : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (h' : ∀ (z : ℂ) w, S z.im w = 2 * (ν' z * w + μ' z * conj w)) : ν = ν' ∧ μ = μ' := by
  have key (z : ℂ) := coeff_eq_of_two_mul_eq (h z) (h' z)
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  · exact (key z).1
  · exact (key z).2

/-- **A loop with `Cⁿ` coefficients is `Cⁿ`.** A loop written
`S (Im z) w = 2 (ν z w + μ z conj w)` with `Cⁿ` coefficients `ν`, `μ` on `ℂ ⧸ Λ` is `Cⁿ`: the
converse of `TauCeti.exists_contMDiff_apply_im_eq_two_mul`. -/
theorem contDiff_of_apply_im_eq_two_mul {n : ℕ∞ω} {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) : ContDiff ℝ n S := by
  have hc {f : ℂ ⧸ Λ → ℂ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n f) :
      ContDiff ℝ n fun t : ℝ ↦ 2 * f (t * I : ℂ) :=
    contDiff_const.mul ((contMDiff_iff_contDiff.1
      ((Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ω) le_top f).1 hf)).comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hS : S = fun t : ℝ ↦ (2 * ν (t * I : ℂ)) • ContinuousLinearMap.id ℝ ℂ +
      (2 * μ (t * I : ℂ)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    funext t
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h := hνμ (t * I) w
    rw [Complex.mul_I_im, Complex.ofReal_re] at h
    simp only [h, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_id',
      ContinuousLinearEquiv.coe_coe, Pi.add_apply, Pi.smul_apply, id_eq, Complex.conjCLE_apply,
      smul_eq_mul]
    ring
  rw [hS]
  exact ((hc hν).smul contDiff_const).add ((hc hμ).smul contDiff_const)

omit [DiscreteTopology Λ] in
/-- **A loop with coefficients on the torus is periodic.** A loop written
`S (Im z) w = 2 (ν z w + μ z conj w)` with coefficients `ν`, `μ` on `ℂ ⧸ Λ` is `d`-periodic when
`d i` is a period. -/
theorem periodic_of_apply_im_eq_two_mul {ν μ : ℂ ⧸ Λ → ℂ} (hdΛ : (d * I : ℂ) ∈ Λ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) : Periodic S d := fun t ↦ by
  have hz : (((t + d : ℝ) * I : ℂ) : ℂ ⧸ Λ) = ((t * I : ℂ) : ℂ ⧸ Λ) := by
    rw [ofReal_add, add_mul]
    exact QuotientAddGroup.mk_add_of_mem _ hdΛ
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have h₁ := hνμ ((t + d : ℝ) * I) w
  have h₂ := hνμ (t * I) w
  rw [mul_I_im, ofReal_re] at h₁ h₂
  rw [h₁, h₂, hz]

end Coefficients

/-! ### Auxiliary facts on loops -/

section Loops

/-- The propagator `Ψ = dysonSeriesLeft (i S)` of the loop equation `w' = i S(t) w`. -/
private abbrev prop (S : ℝ → ℂ →L[ℝ] ℂ) : ℝ → ℂ →L[ℝ] ℂ :=
  dysonSeriesLeft fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t

/-- Near the values on `[0, d]` of a continuous path of determinant-one maps of `ℂ`, all maps are
invertible, uniformly: there is `δ > 0` such that every map within `δ` of one of these values is a
unit. -/
private theorem exists_pos_forall_isUnit {Ψ : ℝ → ℂ →L[ℝ] ℂ} (hΨ : Continuous Ψ)
    (hdet : ∀ t, (Ψ t).det = 1) (d : ℝ) :
    ∃ δ > 0, ∀ t ∈ Icc 0 d, ∀ y, ‖y - Ψ t‖ < δ → IsUnit y := by
  obtain ⟨δ, hδ, h⟩ := IsCompact.exists_pos_forall_dist_lt_normalizeDet
    (isCompact_Icc.image hΨ) (by rintro _ ⟨t, -, rfl⟩; exact hdet t) one_pos
  refine ⟨δ, hδ, fun t ht y hy ↦ ContinuousLinearMap.isInvertible_iff_isUnit.1
    (ContinuousLinearMap.isInvertible_iff_det_ne_zero.2 ?_)⟩
  exact (h y _ (mem_image_of_mem Ψ ht) (by rwa [dist_eq_norm])).1.ne'

private theorem norm_add_smul_sub_sub_self_le {a b : ℂ →L[ℝ] ℂ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖a + τ • (b - a) - a‖ ≤ ‖b - a‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hτ.2

private theorem norm_add_smul_sub_sub_le {a b : ℂ →L[ℝ] ℂ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖a + τ • (b - a) - b‖ ≤ ‖b - a‖ := by
  rw [show a + τ • (b - a) - b = (1 - τ) • (a - b) by module, norm_smul,
    Real.norm_of_nonneg (by linarith [hτ.2]), norm_sub_rev]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hτ.1])

/-- Reading `t ∈ [0, d]` as the time `t / d ∈ [0, 1]` and back gives `t`. -/
private theorem projIcc_div_mul {d t : ℝ} (hd : 0 < d) (ht : t ∈ Icc 0 d) :
    ((projIcc 0 1 zero_le_one (t / d) : unitInterval) : ℝ) * d = t := by
  rw [projIcc_of_mem _ ⟨div_nonneg ht.1 hd.le, (div_le_one hd).2 ht.2⟩, div_mul_cancel₀ _ hd.ne']

/-- The loop `S` read in the frame rotating by `e^(-θ t i)`:
`w ↦ e^(-θ t i) S(t) (e^(θ t i) w) - θ w`. Read back in the frame rotating by `e^(θ t i)` it is `S`
again, in the sense of `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_rotate`. -/
private def unrotateLoop (S : ℝ → ℂ →L[ℝ] ℂ) (θ t : ℝ) : ℂ →L[ℝ] ℂ :=
  (cexp (-(θ * t * I)) • ContinuousLinearMap.id ℝ ℂ) ∘L S t ∘L
    (cexp (θ * t * I) • ContinuousLinearMap.id ℝ ℂ) - θ • ContinuousLinearMap.id ℝ ℂ

variable {S : ℝ → ℂ →L[ℝ] ℂ} {d : ℝ}

private theorem unrotateLoop_apply (θ t : ℝ) (w : ℂ) :
    unrotateLoop S θ t w = cexp (-(θ * t * I)) * S t (cexp (θ * t * I) * w) - θ * w := by
  simp [unrotateLoop, Complex.real_smul]

private theorem cexp_mul_cexp_neg (θ t : ℝ) : cexp (θ * t * I) * cexp (-(θ * t * I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem contDiff_unrotateLoop (hS : ContDiff ℝ ∞ S) (θ : ℝ) :
    ContDiff ℝ ∞ (unrotateLoop S θ) := by
  have hl : ContDiff ℝ ∞ fun t : ℝ ↦ (θ : ℂ) * t * I :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const
  have h₁ : ContDiff ℝ ∞ fun t : ℝ ↦ cexp (-(θ * t * I)) • ContinuousLinearMap.id ℝ ℂ :=
    (Complex.contDiff_exp.comp hl.neg).smul contDiff_const
  have h₂ : ContDiff ℝ ∞ fun t : ℝ ↦ cexp (θ * t * I) • ContinuousLinearMap.id ℝ ℂ :=
    (Complex.contDiff_exp.comp hl).smul contDiff_const
  exact (h₁.clm_comp (hS.clm_comp h₂)).sub contDiff_const

private theorem periodic_unrotateLoop (hper : Periodic S d) (hd : d ≠ 0) :
    Periodic (unrotateLoop S (Real.pi / d)) d := fun t ↦ by
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  have hsplit : ((Real.pi / d : ℝ) : ℂ) * ((t + d : ℝ) : ℂ) * I =
      ((Real.pi / d : ℝ) : ℂ) * t * I + Real.pi * I := by
    push_cast
    field_simp
  have h₁ : cexp (((Real.pi / d : ℝ) : ℂ) * ((t + d : ℝ) : ℂ) * I) =
      -cexp (((Real.pi / d : ℝ) : ℂ) * t * I) := by
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h₂ : cexp (-(((Real.pi / d : ℝ) : ℂ) * ((t + d : ℝ) : ℂ) * I)) =
      -cexp (-(((Real.pi / d : ℝ) : ℂ) * t * I)) := by
    rw [hsplit, neg_add, Complex.exp_add, Complex.exp_neg (Real.pi * I), Complex.exp_pi_mul_I]
    ring
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [unrotateLoop_apply, unrotateLoop_apply, h₁, h₂, hper t]
  simp only [neg_mul, map_neg, mul_neg, neg_neg]

private theorem inner_unrotateLoop (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (θ t : ℝ)
    (v w : ℂ) : ⟪unrotateLoop S θ t v, w⟫ = ⟪v, unrotateLoop S θ t w⟫ := by
  have hb : ‖cexp (θ * t * I)‖ = 1 := by
    rw [show (θ : ℂ) * t * I = ((θ * t : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set b := cexp (θ * t * I)
  set a := cexp (-(θ * t * I))
  have hba (x : ℂ) : b * (a * x) = x := by rw [← mul_assoc, cexp_mul_cexp_neg, one_mul]
  rw [unrotateLoop_apply, unrotateLoop_apply, inner_sub_left, inner_sub_right]
  congr 1
  · calc ⟪a * S t (b * v), w⟫ = ⟪b * (a * S t (b * v)), b * w⟫ :=
          (Complex.inner_mul_mul_of_norm_eq_one hb _ _).symm
      _ = ⟪b * v, b * (a * S t (b * w))⟫ := by rw [hba, hba]; exact hsym _ _ _
      _ = ⟪v, a * S t (b * w)⟫ := Complex.inner_mul_mul_of_norm_eq_one hb _ _
  · rw [← Complex.real_smul, ← Complex.real_smul, real_inner_smul_left, real_inner_smul_right]

/-- The coefficients of the loop read in the rotating frame: `ν` is shifted by `-θ / 2` and `μ` is
multiplied by `e^(-2 θ t i)`. -/
private theorem unrotateLoop_apply_im {ν μ : ℂ → ℂ}
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) (θ : ℝ) (z w : ℂ) :
    unrotateLoop S θ z.im w = 2 * ((ν z - (θ / 2 : ℝ)) * w +
      μ z * cexp (-(2 * θ * z.im * I)) * conj w) := by
  have hconj : conj (cexp (θ * z.im * I)) = cexp (-(θ * z.im * I)) := by
    rw [← Complex.exp_conj]
    simp
  have hsq : cexp (-(θ * z.im * I)) * cexp (-(θ * z.im * I)) = cexp (-(2 * θ * z.im * I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [unrotateLoop_apply, hνμ, map_mul, hconj]
  have h := cexp_mul_cexp_neg θ z.im
  push_cast
  linear_combination (2 * ν z * w) * h + (2 * μ z * conj w) * hsq

/-- The coefficients of `S` are those of the loop `S₁` read in the frame rotating by
`e^(-π t i / d)`, read back in the frame rotating by `e^(π t i / d)`: `ν = ν₁ + π / (2 d)` and
`μ = μ₁ e^(2 π i Im z / d)`, the hypotheses of
`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_rotate` for `k = 1`. -/
private theorem coeff_eq_of_unrotateLoop {Λ : AddSubgroup ℂ} {ν μ ν₁ μ₁ : ℂ ⧸ Λ → ℂ}
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hνμ₁ : ∀ (z : ℂ) w,
      unrotateLoop S (Real.pi / d) z.im w = 2 * (ν₁ z * w + μ₁ z * conj w)) (z : ℂ) :
    ν z = ν₁ z + (((1 : ℤ) : ℝ) * Real.pi / (2 * d) : ℝ) ∧
      μ z = μ₁ z * cexp (2 * ((1 : ℤ) : ℂ) * Real.pi * I * z.im / d) := by
  have hc := coeff_eq_of_two_mul_eq (hνμ₁ z)
    (unrotateLoop_apply_im (ν := fun z : ℂ ↦ ν z) (μ := fun z : ℂ ↦ μ z) hνμ (Real.pi / d) z)
  refine ⟨?_, ?_⟩
  · rw [hc.1]
    push_cast
    ring
  · rw [hc.2, mul_assoc, ← Complex.exp_add,
      show -(2 * ((Real.pi / d : ℝ) : ℂ) * z.im * I) + 2 * ((1 : ℤ) : ℂ) * Real.pi * I * z.im / d =
        0 by push_cast; ring,
      Complex.exp_zero, mul_one]

end Loops

/-! ### Comparison with the model loops -/

section Comparison

variable {ℓ d : ℝ} {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {e : ℤ × ℤ ≃+ Λ}

/-- **The identification propagates through connected families.** Along a continuous family of
smooth `d`-periodic symmetric loops over a preconnected space, whose return maps all prescribe a
nonzero sign for `χ`, the twisted sign of `χ` is the prescribed sign at every member as soon as it
is at one, whatever the smooth coefficients chosen to present the members. -/
private theorem torusTwistSign_eq_of_preconnectedSpace {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) (χ : Λ →+ ZMod 2)
    {Sf : X → ℝ → ℂ →L[ℝ] ℂ} (hcont : Continuous (uncurry Sf))
    (hsmooth : ∀ x, ContDiff ℝ ∞ (Sf x)) (hper : ∀ x, Periodic (Sf x) d)
    (hsym : ∀ x t v w, ⟪Sf x t v, w⟫ = ⟪v, Sf x t w⟫)
    (hne : ∀ x, orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((prop (Sf x) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0)
    {x₀ x : X} {ν₀ μ₀ ν μ : ℂ ⧸ Λ → ℂ} (hν₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₀)
    (hμ₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₀)
    (hνμ₀ : ∀ (z : ℂ) w, Sf x₀ z.im w = 2 * (ν₀ z * w + μ₀ z * conj w))
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, Sf x z.im w = 2 * (ν z * w + μ z * conj w))
    (h₀ : torusTwistSign A hν₀ hμ₀ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix
      basisOneI basisOneI ((prop (Sf x₀) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom)) :
    torusTwistSign A hν hμ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix
      basisOneI basisOneI ((prop (Sf x) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  choose ν' μ' hν' hμ' hνμ' using fun y ↦
    exists_contMDiff_apply_im_eq_two_mul (exists_im_eq_intCast_mul he₁ he₂) (hsmooth y) (hper y)
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_apply_im_eq_two_mul hνμ₀ (hνμ' x₀)
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_apply_im_eq_two_mul hνμ (hνμ' x)
  have key := torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous A hν' hμ' hp
    hp_top hℓ hd hsym (fun y ↦ (hsmooth y).of_le (by simp)) hper hνμ' hcont one_pos one_pos 0 e
    (by rw [he₁, Nat.cast_one, one_mul]) (by rw [he₂]; push_cast; ring) χ isPreconnected_univ
    (fun y _ ↦ by rw [pow_one]; exact hne y) (mem_univ x₀) (mem_univ x)
    (by rw [pow_one]; exact h₀)
  rwa [pow_one] at key

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- The untwisted sign prescribed by a matrix without the eigenvalue `1` is nonzero. -/
private theorem orbitTorusTwistSign_comp_zero_ne_zero {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : (1 - P).det ≠ 0) :
    orbitTorusTwistSign P ((0 : Λ →+ ZMod 2).comp e.toAddMonoidHom) ≠ 0 := by
  rwa [AddMonoidHom.zero_comp, orbitTorusTwistSign_zero, sign_ne_zero]

/-- **The model loops carry the signs of their return maps**, in any presentation
`S (Im z) w = 2 (ν z w + μ z conj w)` of the rotating model loop
`TauCeti.orbitTorusRotatingLoop k a b d` by smooth coefficients: these are the coefficients of
`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`. -/
private theorem torusTwistSign_orbitTorusRotatingLoop (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) {k : ℤ} {a b : ℝ}
    {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, orbitTorusRotatingLoop k a b d z.im w = 2 * (ν z * w + μ z * conj w))
    (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix basisOneI
      basisOneI ((prop (orbitTorusRotatingLoop k a b d) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
      (χ.comp e.toAddMonoidHom) := by
  have hc (z : ℂ) := coeff_eq_of_two_mul_eq (hνμ z) (orbitTorusRotatingLoop_apply k a b d z.im)
  obtain rfl : ν = fun _ ↦ ((a + k * Real.pi / (2 * d) : ℝ) : ℂ) := funext fun x ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hc z).1
  exact torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign A k hp hp_top hℓ hd he₁ he₂ hμ
    (fun z ↦ (hc z).2) (orbitTorusRotatingLoop_apply k a b d) χ

/-- **Joining a loop by loops with the same return map.** If two smooth `d`-periodic symmetric
loops `S₀` and `S₁` have the same return map, which prescribes a nonzero sign for `χ`, and the
segments between their propagators on `[0, d]` consist of invertible maps, then the twisted sign
of `χ` is the prescribed sign for `S₁` as soon as it is for `S₀`. -/
private theorem torusTwistSign_eq_of_forall_isUnit (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) (χ : Λ →+ ZMod 2)
    {S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ} (hS₀ : ContDiff ℝ ∞ S₀) (hS₁ : ContDiff ℝ ∞ S₁)
    (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d) (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫)
    (hsym₁ : ∀ t v w, ⟪S₁ t v, w⟫ = ⟪v, S₁ t w⟫) (hret : prop S₁ d = prop S₀ d)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, IsUnit (prop S₀ t + τ • (prop S₁ t - prop S₀ t)))
    (hne : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((prop S₀ d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0)
    {ν₀ μ₀ ν₁ μ₁ : ℂ ⧸ Λ → ℂ} (hν₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₀)
    (hμ₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₀)
    (hνμ₀ : ∀ (z : ℂ) w, S₀ z.im w = 2 * (ν₀ z * w + μ₀ z * conj w))
    (hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₁) (hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₁)
    (hνμ₁ : ∀ (z : ℂ) w, S₁ z.im w = 2 * (ν₁ z * w + μ₁ z * conj w))
    (h₀ : torusTwistSign A hν₀ hμ₀ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix
      basisOneI basisOneI ((prop S₀ d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom)) :
    torusTwistSign A hν₁ hμ₁ hp hp_top χ = orbitTorusTwistSign (LinearMap.toMatrix
      basisOneI basisOneI ((prop S₁ d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  obtain ⟨J, hJc, hJ0, hJ1, hJ⟩ := exists_loops_dysonSeriesLeft_eq_of_forall_isUnit hS₀ hS₁ hd.le
    hper₀ hper₁ hsym₀ hsym₁ hret hseg
  have h := torusTwistSign_eq_of_preconnectedSpace A hp hp_top hℓ hd he₁ he₂ χ hJc
    (fun τ ↦ (hJ τ).1) (fun τ ↦ (hJ τ).2.1) (fun τ ↦ (hJ τ).2.2.1)
    (fun τ ↦ by simp only [prop, (hJ τ).2.2.2]; exact hne) (x₀ := 0) (x := 1) hν₀ hμ₀
    (by rw [hJ0]; exact hνμ₀) hν₁ hμ₁ (by rw [hJ1]; exact hνμ₁) (by rw [hJ0]; exact h₀)
  rwa [hJ1] at h

/-- **A homotopy to a model loop.** For a continuous `d`-periodic symmetric loop `S` whose return
map has no eigenvalue `1`, there are a nondegenerate model loop
`TauCeti.orbitTorusRotatingLoop k a b d` and a continuous homotopy `G (s, t)` of paths of
determinant-one maps from the identity, from the propagator `t ↦ Ψ_m(t d)` of the model at `s = 0`
to the propagator `t ↦ Ψ(t d)` of `S` at `s = 1`, whose endpoints `G (s, 1)` have no eigenvalue
`1`: the Conley–Zehnder classification, read as real-linear maps of `ℂ`. -/
private theorem exists_homotopy_prop_orbitTorusRotatingLoop {S : ℝ → ℂ →L[ℝ] ℂ}
    (hS : Continuous S) (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (hd : 0 < d)
    (hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((prop S d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0) :
    ∃ (a b : ℝ) (k : ℤ) (G : unitInterval × unitInterval → ℂ →L[ℝ] ℂ), Continuous G ∧
      (∀ q, (G q).det = 1) ∧ (∀ s, G (s, 0) = 1) ∧
      (∀ t, G (0, t) = prop (orbitTorusRotatingLoop k a b d) (t * d)) ∧
      (∀ t, G (1, t) = prop S (t * d)) ∧
      ∀ s, (1 - LinearMap.toMatrix basisOneI basisOneI
        ((G (s, 1) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0 := by
  -- The propagator of `S` as a path of symplectic matrices, and a model loop of the same index.
  obtain ⟨B, γ, hγ⟩ := exists_path_followsPropagator hS hsym d
  have hB :
      (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det ≠ 0 := by
    have h := followsPropagator_iff.1 hγ 1
    rw [γ.target, Set.Icc.coe_one, one_mul] at h
    rwa [← det_one_sub_reindex finSumFinEquiv, h]
  obtain ⟨m, hm, -⟩ := GLSymplectic.exists_int_conleyZehnderIndex_eq_of_one γ hB
  obtain ⟨a, b, k, Bm, γm, hγm, hBm, hidx⟩ :=
    exists_orbitTorusRotatingLoop_conleyZehnderIndex_eq hd m
  -- The homotopy of the Conley–Zehnder classification, read as real-linear maps of `ℂ`.
  obtain ⟨F, hF0, hF1, hFs0, hFs1⟩ :=
    GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq γm γ hBm hB (hidx.trans hm.symm)
  refine ⟨a, b, k, fun q ↦
    (ContinuousLinearMap.toMatrixCLE basisOneISum).symm
      ((F q : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
    (ContinuousLinearMap.toMatrixCLE basisOneISum).symm.continuous.comp
      (Units.continuous_val.comp (continuous_subtypeVal.comp F.continuous)), fun q ↦ ?_,
    fun s ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_⟩
  · rw [ContinuousLinearMap.det_toMatrixCLE_symm]
    exact mem_symplecticGroup_iff_det_eq_one.1
      (GLSymplectic.mem_iff_mem_symplecticGroup.1 (F q).property)
  · simp only [hFs0, OneMemClass.coe_one, Units.val_one,
      ContinuousLinearMap.toMatrixCLE_symm_one]
  · simp only [hF0]
    exact hγm.toMatrixCLE_symm_eq t
  · simp only [hF1]
    exact hγ.toMatrixCLE_symm_eq t
  · rw [ContinuousLinearMap.toMatrix_toMatrixCLE_basisOneISum_symm, det_one_sub_reindex]
    exact hFs1 s

/-- **The untwisted sign of an orbit torus is the sign of `det (1 - P)`.** For a smooth
`d`-periodic loop `S` of symmetric maps whose return map `P` has no eigenvalue `1`, the
determinant sign of the normal operator of the orbit torus is `sgn det (1 - P)`. -/
private theorem torusTwistSign_zero_eq_of_det_ne_zero (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ContDiff ℝ ∞ S) (hper : Periodic S d)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((prop S d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0) :
    torusTwistSign A hν hμ hp hp_top 0 = orbitTorusTwistSign
      (LinearMap.toMatrix basisOneI basisOneI ((prop S d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
      ((0 : Λ →+ ZMod 2).comp e.toAddMonoidHom) := by
  -- A homotopy from the propagator of a model loop `Sm` to that of `S`.
  obtain ⟨a, b, k, G, hGc, hGdet, hG0, hGm, hGS, hGne⟩ :=
    exists_homotopy_prop_orbitTorusRotatingLoop hS.continuous hsym hd hdet
  set Sm := orbitTorusRotatingLoop k a b d
  have hSm : ContDiff ℝ ∞ Sm := contDiff_orbitTorusRotatingLoop k a b d
  have hSmper : Periodic Sm d := periodic_orbitTorusRotatingLoop k a b d
  have hSmsym : ∀ t v w, ⟪Sm t v, w⟫ = ⟪v, Sm t w⟫ := inner_orbitTorusRotatingLoop k a b d
  have hSmne : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((prop Sm d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0 := by
    have h := hGne 0
    rwa [hGm, Set.Icc.coe_one, one_mul] at h
  -- Loops `Sf s` realizing the homotopy, with propagators uniformly close to it: close enough
  -- that the segments to the propagators of `Sm` and of `S` consist of invertible maps.
  obtain ⟨δm, hδm, hδmU⟩ := exists_pos_forall_isUnit
    (continuous_dysonSeriesLeft (continuous_const.clm_comp hSm.continuous))
    (det_dysonSeriesLeft_eq_one hSm.continuous hSmsym) d
  obtain ⟨δS, hδS, hδSU⟩ := exists_pos_forall_isUnit
    (continuous_dysonSeriesLeft (continuous_const.clm_comp hS.continuous))
    (det_dysonSeriesLeft_eq_one hS.continuous hsym) d
  obtain ⟨Sf, hSfc, hSfs, hSfp, hSfsym, hSfret, hSfclose⟩ :=
    exists_continuous_loops_dysonSeriesLeft_eq_of_continuous hGc hGdet hG0 hd (lt_min hδm hδS)
  have hSfsym' (s t v w) : ⟪Sf s t v, w⟫ = ⟪v, Sf s t w⟫ := hSfsym s t v w
  have hclose (s : unitInterval) (t) (ht : t ∈ Icc 0 d) :
      ‖prop (Sf s) t - G (s, projIcc 0 1 zero_le_one (t / d))‖ < min δm δS := hSfclose s t ht
  -- The model, with its coefficients, carries the signs of its return map.
  have hΛ := exists_im_eq_intCast_mul he₁ he₂
  obtain ⟨νm, μm, hνm, hμm, hνμm⟩ := exists_contMDiff_apply_im_eq_two_mul hΛ hSm hSmper
  -- Step 1: from the model to `Sf 0`, by loops with the return map of the model.
  obtain ⟨ν₁, μ₁, hν₁, hμ₁, hνμ₁⟩ := exists_contMDiff_apply_im_eq_two_mul hΛ (hSfs 0) (hSfp 0)
  have h₁ := torusTwistSign_eq_of_forall_isUnit A hp hp_top hℓ hd he₁ he₂ 0 hSm (hSfs 0) hSmper
    (hSfp 0) hSmsym (hSfsym' 0) (by simp only [prop, hSfret 0]; rw [hGm, Set.Icc.coe_one, one_mul])
    (fun τ hτ t ht ↦ hδmU t ht _ ((norm_add_smul_sub_sub_self_le hτ).trans_lt (by
      have h := (hclose 0 t ht).trans_le (min_le_left _ _)
      rwa [hGm, projIcc_div_mul hd ht] at h)))
    (orbitTorusTwistSign_comp_zero_ne_zero hSmne) hνm hμm hνμm hν₁ hμ₁ hνμ₁
    (torusTwistSign_orbitTorusRotatingLoop A hp hp_top hℓ hd he₁ he₂ hνm hμm hνμm 0)
  -- Step 2: along the loops realizing the homotopy, whose return maps stay nondegenerate.
  obtain ⟨ν₂, μ₂, hν₂, hμ₂, hνμ₂⟩ := exists_contMDiff_apply_im_eq_two_mul hΛ (hSfs 1) (hSfp 1)
  have h₂ := torusTwistSign_eq_of_preconnectedSpace A hp hp_top hℓ hd he₁ he₂ 0 hSfc hSfs hSfp
    hSfsym' (fun s ↦ orbitTorusTwistSign_comp_zero_ne_zero (by
      simp only [prop, hSfret s]; exact hGne s)) (x₀ := 0) (x := 1) hν₁ hμ₁ hνμ₁ hν₂ hμ₂ hνμ₂ h₁
  -- Step 3: from `Sf 1` to `S`, by loops with the return map of `S`.
  exact torusTwistSign_eq_of_forall_isUnit A hp hp_top hℓ hd he₁ he₂ 0 (hSfs 1) hS (hSfp 1) hper
    (hSfsym' 1) hsym (by simp only [prop, hSfret 1]; rw [hGS, Set.Icc.coe_one, one_mul])
    (fun τ hτ t ht ↦ hδSU t ht _ ((norm_add_smul_sub_sub_le hτ).trans_lt (by
      have h := (hclose 1 t ht).trans_le (min_le_right _ _)
      rwa [hGS, projIcc_div_mul hd ht, norm_sub_rev] at h)))
    (orbitTorusTwistSign_comp_zero_ne_zero (by simp only [prop, hSfret 1]; exact hGne 1)) hν₂ hμ₂
    hνμ₂ hν hμ hνμ h₂

/-- **The sign of an orbit torus twisted along the orbit.** For the sign character `χ` trivial on
the circle and nontrivial on the orbit, the twisted sign is `sgn det (1 + P)` when this is
nonzero: in the frame rotating by `e^(-π t i / d)` the loop becomes untwisted, with return map
`-P`. -/
private theorem torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero_orbit (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ContDiff ℝ ∞ S) (hper : Periodic S d)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) {χ : Λ →+ ZMod 2}
    (h₁₀ : χ (e (1, 0)) = 0) (h₀₁ : χ (e (0, 1)) ≠ 0)
    (hχ : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  have he₁' : (e (1, 0) : ℂ) = ((1 : ℕ) : ℂ) * ℓ := by rw [he₁, Nat.cast_one, one_mul]
  have he₂' : (e (0, 1) : ℂ) = ((0 : ℤ) : ℂ) * ℓ + ((1 : ℕ) : ℂ) * d * I := by
    rw [he₂]
    push_cast
    ring
  have hχe₁ : (χ.comp e.toAddMonoidHom) (1, 0) = 0 := by
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    exact h₁₀
  have hχe₂ : (χ.comp e.toAddMonoidHom) (0, 1) ≠ 0 := by
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    exact h₀₁
  set S₁ := unrotateLoop S (Real.pi / d)
  have hS₁ : ContDiff ℝ ∞ S₁ := contDiff_unrotateLoop hS _
  have hS₁per : Periodic S₁ d := periodic_unrotateLoop hper hd.ne'
  have hS₁sym : ∀ t v w, ⟪S₁ t v, w⟫ = ⟪v, S₁ t w⟫ := inner_unrotateLoop hsym _
  obtain ⟨ν₁, μ₁, hν₁, hμ₁, hνμ₁⟩ :=
    exists_contMDiff_apply_im_eq_two_mul (exists_im_eq_intCast_mul he₁ he₂) hS₁ hS₁per
  -- `S` is `S₁` read in the frame rotating by `e^(π t i / d)`.
  have hνν₁ (z : ℂ) := (coeff_eq_of_unrotateLoop hνμ hνμ₁ z).1
  have hμμ₁ (z : ℂ) := (coeff_eq_of_unrotateLoop hνμ hνμ₁ z).2
  have hP : dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d =
      -dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₁ t) d :=
    ContinuousLinearMap.ext fun z ↦ by
      rw [dysonSeriesLeft_apply_eq_cexp_mul_of_rotate hd.ne' 1 hνν₁ hμμ₁ hS₁.continuous
        hS.continuous hνμ₁ hνμ, Int.cast_one, one_mul, Complex.exp_pi_mul_I, neg_one_mul,
        FunLike.coe_neg, Pi.neg_apply]
  have hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((prop S₁ d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0 := by
    have h := hχ
    rw [hP, orbitTorusTwistSign_def] at h
    simp only [hχe₁, hχe₂, ↓reduceIte, ne_eq, sign_eq_zero_iff] at h
    rwa [ContinuousLinearMap.toLinearMap_neg, map_neg, ← sub_eq_add_neg] at h
  -- In the rotating frame the twist along the orbit is undone.
  have hι : χ + ((1 : ℤ) * (1 : ℕ) : ℤ) •
      (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp e.symm.toAddMonoidHom = 0 := by
    have h₀₁' : χ (e (0, 1)) = 1 := by
      have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact key _ h₀₁
    exact AddMonoidHom.ext_of_addEquiv_prod_int e
      (by simp [h₁₀, prodIntAddMonoidHomEquiv_apply])
      (by simp [h₀₁', prodIntAddMonoidHomEquiv_apply, CharTwo.add_self_eq_zero])
  have h := torusTwistSign_eq_orbitTorusTwistSign_of_rotate A hν₁ hμ₁ hp hp_top hd.ne' (q := 1)
    (n := 1) 0 e he₁' he₂' 1 hν hμ hνν₁ hμμ₁ hS₁.continuous hS.continuous hνμ₁ hνμ
    (χ := χ) (by
      rw [hι, pow_one]
      exact torusTwistSign_zero_eq_of_det_ne_zero A hp hp_top hℓ hd he₁ he₂ hS₁ hS₁per hS₁sym hν₁
        hμ₁ hνμ₁ hdet)
  rwa [pow_one] at h

/-- **The twisted signs of an orbit torus are the signs of its return map.** Let `ℂ ⧸ Λ` be the
orbit torus with periods `e (1, 0) = ℓ` and `e (0, 1) = d i`, and let its normal operator
`∂bar + ν + μ conj`, with smooth coefficients, be the orbit-torus operator of a loop `S` of
symmetric real-linear maps of `ℂ`: `S (Im z) w = 2 (ν z w + μ z conj w)`, so that `S` is smooth
and `d`-periodic. Let `P` be
the matrix in the basis `(1, i)` of the return map `Ψ(d)` of the loop equation `w' = i S(t) w`.
For every sign character `χ`, the determinant sign of the operator twisted by `χ` is the sign
`TauCeti.orbitTorusTwistSign P (χ ∘ e)` prescribed by the return map: `+` for `χ` nontrivial on
the circle, `sgn det (1 - P)` for the trivial character and `sgn det (1 + P)` for the character
nontrivial on the orbit only. Both signs vanish together at a degenerate twist
(`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`).

So the label of the orbit torus is the one its return map prescribes, for every such loop. -/
theorem torusTwistSign_eq_orbitTorusTwistSign (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  have hS := contDiff_of_apply_im_eq_two_mul hν hμ hνμ
  have hper := periodic_of_apply_im_eq_two_mul (he₂ ▸ (e (0, 1)).property) hνμ
  have he₁' : (e (1, 0) : ℂ) = ((1 : ℕ) : ℂ) * ℓ := by rw [he₁, Nat.cast_one, one_mul]
  have he₂' : (e (0, 1) : ℂ) = ((0 : ℤ) : ℂ) * ℓ + ((1 : ℕ) : ℂ) * d * I := by
    rw [he₂]
    push_cast
    ring
  -- At a degenerate twist both signs vanish.
  rcases eq_or_ne (orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom)) 0 with hχ | hχ
  · have h := torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero A hν hμ hp hp_top hℓ hd hsym
      (hS.of_le (by simp)) hper hνμ one_pos one_pos 0 e he₁' he₂' χ
    rw [pow_one] at h
    rw [hχ, h.2 hχ]
  by_cases h₁₀ : χ (e (1, 0)) = 0
  swap
  · -- A character nontrivial on the circle: both signs are `+`.
    have h := torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero A hν hμ hp hp_top hℓ hd hsym
      (hS.of_le (by simp)) hper hνμ one_pos one_pos 0 e he₁' he₂' h₁₀
    rwa [pow_one] at h
  by_cases h₀₁ : χ (e (0, 1)) = 0
  · -- The trivial character.
    obtain rfl : χ = 0 := AddMonoidHom.ext_of_addEquiv_prod_int e (by simpa using h₁₀)
      (by simpa using h₀₁)
    refine torusTwistSign_zero_eq_of_det_ne_zero A hp hp_top hℓ hd he₁ he₂ hS hper hsym hν hμ hνμ ?_
    rwa [AddMonoidHom.zero_comp, orbitTorusTwistSign_zero, sign_ne_zero] at hχ
  exact torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero_orbit A hp hp_top hℓ hd he₁ he₂ hS
    hper hsym hν hμ hνμ h₁₀ h₀₁ hχ

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- Signs `s` on the sign characters of `Λ` that are those prescribed by a matrix `M`, read through
the basis `e`, have the untwisted sign and the twist label of `M`. -/
private theorem apply_zero_eq_and_twistLabel_eq_of_eq_orbitTorusTwistSign [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (hrank : Module.finrank ℤ Λ = 2) {s : (Λ →+ ZMod 2) → SignType}
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : ∀ χ, s χ = orbitTorusTwistSign M (χ.comp e.toAddMonoidHom)) :
    s 0 = orbitTorusTwistSign M 0 ∧
      twistLabel hrank s = twistLabel (by simp) (orbitTorusTwistSign M) := by
  have hs' : s = orbitTorusTwistSign M ∘ e.symm.addMonoidHomCongrLeft := funext fun χ ↦ by
    rw [Function.comp_apply, hs, AddEquiv.addMonoidHomCongrLeft_apply, AddEquiv.symm_symm,
      AddEquiv.toAddMonoidHom_eq_coe]
  refine ⟨by rw [hs', Function.comp_apply, map_zero], Fin.ext ?_⟩
  rw [val_twistLabel, val_twistLabel, hs', twistIndex_comp_addMonoidHomCongrLeft]

open PowerSeries in
/-- **The local series of an orbit torus is the local zeta factor of its orbit.** Under the
hypotheses of `TauCeti.torusTwistSign_eq_orbitTorusTwistSign`, suppose that no iterate of the return
map `P` has the eigenvalue `1`. Then the local series `f = f_(σ, i)` of the orbit torus, with its
label read off the twisted determinant signs of its normal operator, `σ` the untwisted sign and `i`
the twist label of the four signs, satisfies
`t f' = f ∑_{k ≥ 1} sgn det (1 - P ^ k) t ^ k`: it is `1 - t` for a positive hyperbolic orbit,
`1 + t` for a negative hyperbolic one and `1 / (1 - t)` for an elliptic one. -/
theorem X_mul_derivative_torusWeightSeries_torusTwistSign [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hrank : Module.finrank ℤ Λ = 2) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hP : ∀ k ≠ 0, (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ k).det ≠ 0) :
    X * d⁄dX (torusWeightSeries (decide (torusTwistSign A hν hμ hp hp_top 0 = 1))
        (twistLabel hrank (torusTwistSign A hν hμ hp hp_top))) =
      torusWeightSeries (decide (torusTwistSign A hν hμ hp hp_top 0 = 1))
          (twistLabel hrank (torusTwistSign A hν hμ hp hp_top)) *
        mk fun k ↦ if k = 0 then 0 else (SignType.sign (1 - LinearMap.toMatrix basisOneI basisOneI
          ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
            ℂ →ₗ[ℝ] ℂ) ^ k).det : ℤ) := by
  set P := LinearMap.toMatrix basisOneI basisOneI
    ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ)
  -- All four twisted signs are the signs of the return map, read through the basis `e`.
  obtain ⟨h₀, hlabel⟩ := apply_zero_eq_and_twistLabel_eq_of_eq_orbitTorusTwistSign hrank
    (torusTwistSign_eq_orbitTorusTwistSign A hp hp_top hℓ hd he₁ he₂ hsym hν hμ hνμ)
  have hdet : P.det = 1 := by
    rw [LinearMap.det_toMatrix]
    exact det_dysonSeriesLeft_eq_one (contDiff_of_apply_im_eq_two_mul hν hμ hνμ).continuous hsym d
  rw [hlabel, h₀]
  exact X_mul_derivative_torusWeightSeries_orbitTorusTwistSign hdet hP

end Comparison

/-! ### The signs in a unitary frame of the normal line -/

section Frame

variable {ℓ d : ℝ} {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {e : ℤ × ℤ ≃+ Λ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : ℝ → ℂ →L[ℝ] V}
  {σ : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}

/-- **The twisted signs of an orbit torus in a unitary frame are those of its return map.** Let
`ℂ ⧸ Λ` be the orbit torus with periods `e (1, 0) = ℓ` and `e (0, 1) = d i`, and let `Φ` be a `C¹`
frame of the normal plane `V` along the orbit, with invertible values `Φ(t) : ℂ → V`, pulling the
two-form `σ` back to `⟪i x, y⟫` and compatible with the seam map `P`, `P Φ(t + d) = Φ(t)`. Let the
coefficients `ν`, `μ` of the operator `∂bar + ν + μ conj` be smooth and present the connection
`S = TauCeti.frameConnection i Φ` of the frame: `S (Im z) w = 2 (ν z w + μ z conj w)`. For every
basis `b` of `V` and every sign character `χ`, the twisted determinant sign of this operator is the
sign `TauCeti.orbitTorusTwistSign` prescribed by the matrix of `P` in `b`: `+` for `χ` nontrivial
on the circle, `sgn det (1 - P)` for the trivial character and `sgn det (1 + P)` for the character
nontrivial on the orbit only.

When `Φ(t)` is moreover complex linear from `i` to the complex structure `K(t)` of `V`, the
operator `∂s + i ∂t + S(t)` is the vertical operator `∂s + K(t) ∂t` of the orbit torus read in the
frame (`TauCeti.orbitTorusVerticalOperator_frame_apply`); its twisted signs therefore depend only on
the seam map `P`, not on the unitary frame. -/
theorem torusTwistSign_eq_orbitTorusTwistSign_of_frame (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    (hΦ1 : ContDiff ℝ 1 Φ) (hΦ : ∀ t, (Φ t).IsInvertible)
    (hσ : ∀ t x y, σ (Φ t x) (Φ t y) = ⟪I * x, y⟫) (hseam : ∀ t, P ∘L Φ (t + d) = Φ t)
    {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, frameConnection (I • ContinuousLinearMap.id ℝ ℂ) Φ z.im w =
      2 * (ν z * w + μ z * conj w))
    (b : Module.Basis (Fin 2) ℝ V) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix b b (P : V →ₗ[ℝ] V)) (χ.comp e.toAddMonoidHom) := by
  set J₀ : ℂ →L[ℝ] ℂ := I • ContinuousLinearMap.id ℝ ℂ
  have hJ₀ (x : ℂ) : J₀ x = I * x := by simp [J₀]
  have hJ₀sq (x : ℂ) : J₀ (J₀ x) = -x := by rw [hJ₀, hJ₀, ← mul_assoc, I_mul_I, neg_one_mul]
  -- The connection of a unitary frame is symmetric.
  have hsym (t : ℝ) (v w : ℂ) : ⟪frameConnection J₀ Φ t v, w⟫ = ⟪v, frameConnection J₀ Φ t w⟫ :=
    isSymmetric_frameConnection (fun x y ↦ by simpa only [hJ₀] using real_inner_I_mul_left x y)
      ((hΦ1.differentiable one_ne_zero) t) (hΦ t) (fun t x y ↦ by rw [hσ, hJ₀]) v w
  -- The return map of the connection is conjugate to `P`, so `det (1 ∓ ·)` agree.
  have hdet (c : ℝ) : (1 + c • LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ J₀ ∘L frameConnection J₀ Φ t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)).det = (1 + c • LinearMap.toMatrix b b (P : V →ₗ[ℝ] V)).det := by
    have h := det_aeval_dysonSeriesLeft_frameConnection hΦ1 hΦ hJ₀sq hseam
      (1 + Polynomial.C c * Polynomial.X)
    -- Read both determinants through the matrices in the bases `(1, i)` and `b`.
    rw [← LinearMap.det_toMatrix basisOneI, ← LinearMap.det_toMatrix b] at h
    simpa only [map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
      LinearMap.toMatrix_one] using h
  have hsub := hdet (-1)
  have hadd := hdet 1
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hsub
  rw [one_smul, one_smul] at hadd
  rw [torusTwistSign_eq_orbitTorusTwistSign A hp hp_top hℓ hd he₁ he₂ hsym hν hμ hνμ χ,
    orbitTorusTwistSign_eq_of_sign_det_eq (congrArg SignType.sign hsub)
      (congrArg SignType.sign hadd)]

open PowerSeries in
/-- **The local series of an orbit torus in a unitary frame is that of its return map.** Under
the hypotheses of `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_frame`, the local series of
the orbit torus, of the label read off its four twisted determinant signs (the untwisted sign and
the twist label), is the series `f_(det (1 - P) > 0, [det (1 + P) < 0])` of the label that the seam
map `P` prescribes. This is the label with which the orbit tori of a symplectic suspension are
weighted in Taubes's count, see
`TauCeti.SmoothMappingTorus.configurationCount_circleCrossHom_eq_coeff_eulerProduct`. No
nondegeneracy of `P` is needed. -/
theorem torusWeightSeries_torusTwistSign_eq_of_frame [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hrank : Module.finrank ℤ Λ = 2) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) (hΦ1 : ContDiff ℝ 1 Φ)
    (hΦ : ∀ t, (Φ t).IsInvertible) (hσ : ∀ t x y, σ (Φ t x) (Φ t y) = ⟪I * x, y⟫)
    (hseam : ∀ t, P ∘L Φ (t + d) = Φ t) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, frameConnection (I • ContinuousLinearMap.id ℝ ℂ) Φ z.im w =
      2 * (ν z * w + μ z * conj w)) :
    torusWeightSeries (decide (torusTwistSign A hν hμ hp hp_top 0 = 1))
        (twistLabel hrank (torusTwistSign A hν hμ hp hp_top)) =
      torusWeightSeries (decide (0 < LinearMap.det (LinearMap.id - (P : V →ₗ[ℝ] V))))
        (if LinearMap.det (LinearMap.id + (P : V →ₗ[ℝ] V)) < 0 then 1 else 0) := by
  -- Read `P` in the basis of `V` that `Φ(0)` carries from `(1, i)`.
  obtain ⟨E, -⟩ := hΦ 0
  set b := basisOneI.map E.toLinearEquiv
  set M := LinearMap.toMatrix b b (P : V →ₗ[ℝ] V)
  obtain ⟨h₀, hlabel⟩ := apply_zero_eq_and_twistLabel_eq_of_eq_orbitTorusTwistSign hrank
    (torusTwistSign_eq_orbitTorusTwistSign_of_frame A hp hp_top hℓ hd he₁ he₂ hΦ1 hΦ hσ hseam hν
      hμ hνμ b)
  have hsub : (1 - M).det = LinearMap.det (LinearMap.id - (P : V →ₗ[ℝ] V)) := by
    rw [← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_id]
  have hadd : (1 + M).det = LinearMap.det (LinearMap.id + (P : V →ₗ[ℝ] V)) := by
    rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id]
  rw [hlabel, h₀, twistLabel_orbitTorusTwistSign, orbitTorusTwistSign_zero, hsub, hadd]
  simp only [sign_eq_one_iff]

end Frame

/-! ### The finite covers of an orbit torus -/

section Cover

variable {ℓ d : ℝ} {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {e : ℤ × ℤ ≃+ Λ}

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- The basis vectors `e (1, 0) = k ℓ` and `e (0, 1) = a ℓ + n d i` of the lattice of a finite
cover of the orbit torus are the vectors of the lattice `ℓ ℤ + d i ℤ` of the orbit torus with
coordinates `(k, 0)` and `(a, n)` in its basis `ℓ`, `d i`. -/
private theorem coe_addEquiv_eq_rectangularLatticeEquivProd_symm [Fact (0 < ℓ)] [Fact (0 < d)]
    {k n : ℕ} {a : ℤ} (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) :
    (e (1, 0) : ℂ) = (rectangularLatticeEquivProd ℓ d).symm (k, 0) ∧
      (e (0, 1) : ℂ) = (rectangularLatticeEquivProd ℓ d).symm (a, n) := by
  simp only [coe_rectangularLatticeEquivProd_symm_apply, he₁, he₂]
  push_cast
  constructor <;> ring

/-- **The twisted signs of the finite covers of an orbit torus are the signs of the iterated
return map.** Let `S` be a smooth `d`-periodic loop of symmetric real-linear maps of `ℂ`, the loop
of an orbit torus with periods `ℓ` and `d i`, and `P` the matrix in the basis `(1, i)` of the
return map `Ψ(d)` of the loop equation `w' = i S(t) w`. A finite cover of the orbit torus is the
torus `ℂ ⧸ Λ` of a lattice with a basis `e (1, 0) = k ℓ` and `e (0, 1) = a ℓ + n d i`, `k, n > 0`:
it winds `k` times around the circle and `n` times along the orbit. Its normal operator is
`∂bar + ν + μ conj`, with smooth coefficients on `ℂ ⧸ Λ` written
`S (Im z) w = 2 (ν z w + μ z conj w)`. If `det (1 - P ^ (2 n)) ≠ 0`, then for every sign
character `χ` of `Λ` the twisted determinant sign of this operator is the sign
`TauCeti.orbitTorusTwistSign (P ^ n) (χ ∘ e)` that the return map `P ^ n` of the orbit traversed
`n` times prescribes: `+` for `χ` nontrivial on `e (1, 0)`, and otherwise `sgn det (1 - P ^ n)`
or `sgn det (1 + P ^ n)` according as `χ` is trivial on `e (0, 1)` or not.

So if no iterate `P ^ j`, `1 ≤ j ≤ 2 N`, has the eigenvalue `1`, the labels of all the covers of
the orbit torus that traverse the orbit at most `N` times, the skew covers (`a ≠ 0`) included,
are the labels their return maps prescribe. For `k = n = 1` and `a = 0` this is
`TauCeti.torusTwistSign_eq_orbitTorusTwistSign`. -/
theorem torusTwistSign_eq_orbitTorusTwistSign_pow (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) {k n : ℕ} {a : ℤ} (he₁ : (e (1, 0) : ℂ) = k * ℓ)
    (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) {S : ℝ → ℂ →L[ℝ] ℂ}
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (hper : Periodic S d) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hP : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ (2 * n)).det ≠ 0) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) := by
  set P := LinearMap.toMatrix basisOneI basisOneI
    ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ)
  have hS : ContDiff ℝ ∞ S := contDiff_of_apply_im_eq_two_mul hν hμ hνμ
  have hdet : P.det = 1 := by
    rw [LinearMap.det_toMatrix]
    exact det_dysonSeriesLeft_eq_one hS.continuous hsym d
  -- The cover winds at least once around each factor: `e` is injective, and `P ^ 0 = 1`.
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk ↦ by
    have h : e (1, 0) = e 0 := Subtype.ext (by simp [he₁, hk])
    simpa using e.injective h
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn ↦ hP (by simp [hn])
  -- The twists of the cover are nondegenerate.
  have hne := torusTwistSign_ne_zero_of_det_one_sub_pow_ne_zero A hν hμ hp hp_top hℓ hd hsym
    (hS.of_le (by simp)) hper hνμ hk hn a e he₁ he₂ hP χ
  -- The cover covers the orbit torus `ℂ ⧸ Λ₀`, `Λ₀ = ℓ ℤ + d i ℤ` with the basis `e₀`, and its
  -- coefficients are pulled back from the coefficients `ν₀`, `μ₀` of `S` there.
  have : Fact (0 < ℓ) := ⟨hℓ⟩
  have : Fact (0 < d) := ⟨hd⟩
  set e₀ := (rectangularLatticeEquivProd ℓ d).symm
  have he₀₁ : (e₀ (1, 0) : ℂ) = ℓ := by simp [e₀]
  have he₀₂ : (e₀ (0, 1) : ℂ) = d * I := by simp [e₀]
  obtain ⟨ν₀, μ₀, hν₀, hμ₀, hνμ₀⟩ :=
    exists_contMDiff_apply_im_eq_two_mul (exists_im_eq_intCast_mul he₀₁ he₀₂) hS hper
  obtain ⟨h₁, h₂⟩ := coe_addEquiv_eq_rectangularLatticeEquivProd_symm he₁ he₂
  have hΛ : Λ ≤ rectangularLattice ℓ d := AddSubgroup.le_of_addEquiv_prod_int e
    (h₁ ▸ SetLike.coe_mem _) (h₂ ▸ SetLike.coe_mem _)
  -- The signs of the orbit torus are those prescribed by `P`, and those of the cover are the
  -- products of these over the sign characters restricting to `χ`.
  let A₀ : FiniteBundleAtlas ℂ (ℂ ⧸ rectangularLattice ℓ d) ℂ
      (Trivial (ℂ ⧸ rectangularLattice ℓ d) ℂ) := Classical.choice FiniteBundleAtlas.nonempty
  have hbase : torusTwistSign A₀ hν₀ hμ₀ hp hp_top =
      fun ψ ↦ orbitTorusTwistSign P (ψ.comp e₀.toAddMonoidHom) := funext fun ψ ↦
    torusTwistSign_eq_orbitTorusTwistSign A₀ hp hp_top hℓ hd he₀₁ he₀₂ hsym hν₀ hμ₀ hνμ₀ ψ
  rw [torusTwistSign_eq_coverTwistSign A₀ A hν₀ hμ₀ hν hμ hΛ
      (fun z ↦ (coeff_eq_of_two_mul_eq (hνμ z) (hνμ₀ z)).1)
      (fun z ↦ (coeff_eq_of_two_mul_eq (hνμ z) (hνμ₀ z)).2) hp hp_top hne, hbase,
    coverTwistSign_orbitTorusTwistSign_comp (k := k) (a := a) hdet e₀
      (e.trans (AddSubgroup.addSubgroupOfEquivOfLe hΛ).symm) (Subtype.ext (by rw [← h₁]; simp))
      (Subtype.ext (by rw [← h₂]; simp)) hP]
  exact congrArg _ (AddMonoidHom.ext fun v ↦ by simp)

end Cover

end TauCeti
