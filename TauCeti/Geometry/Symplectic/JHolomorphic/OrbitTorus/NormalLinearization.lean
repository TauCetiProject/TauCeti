/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Linearization
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization

/-!
# The normal linearization of an orbit torus in the suspension cover

Let `φ` be a diffeomorphism of a surface and `x` a periodic point of period `d`. In the covering
`(ℝ × ℝ) × V` of `(ℝ / ℤ) × Y_φ`, read in a chart of the fibre with model space `V`, the orbit
torus of `x` lifts to the constant section `u(s, t) = ((s, t), y₀)`. An `s`-independent block
almost complex structure is

`J'_((s, t), y)(a, b, w) = (-b, a, K(t, y) w)`,

and the source `ℝ × ℝ` carries `j(a, b) = (-b, a)`. The section `u` is `J'`-holomorphic
(`TauCeti.cauchyRiemannOperator_prodMk_const_eq_zero`), and the range of its derivative is the
horizontal subspace `ℝ × ℝ`, the kernel of the projection to `V`, so the normal fibre of the torus
is the vertical space `V`.

This file computes the normal Cauchy–Riemann linearization of `u`
(`TauCeti.normalCauchyRiemannLinearization`) on an arbitrary ambient lift `ξ` of a normal
section. The term of the linearization that differentiates `J'` vanishes, because
`J'_p(a, b, 0) = (-b, a, 0)` does not depend on the point `p`, so no differentiability of `K` in
`y` is needed. Writing `v = pr_V ∘ ξ` for the vertical part of the lift and
`D v = ∂s v + K(t, y₀) ∂t v` for the vertical operator of the torus
(`TauCeti.orbitTorusVerticalOperator`), when `K(t, y₀)` is a complex structure the linearization
at `z = (s, t)` sends a source vector
`(a, b)` to the class of the vertical vector

`-(a K(t, y₀) (D v)(z) + b (D v)(z))`

(`TauCeti.normalCauchyRiemannLinearization_prodMk_const_apply`). It only depends on the vertical
part of the lift, and it vanishes exactly when `(D v)(z) = 0`
(`TauCeti.normalCauchyRiemannLinearization_prodMk_const_eq_zero_iff`). The derivative
`TauCeti.hasDerivAt_cauchyRiemannOperator_vertical` differentiates the defect along purely
vertical deformations; here the lift is arbitrary, as in the normal Cauchy–Riemann operator of an
embedded curve, which is built from the normal class of the linearization on a lift.

Consequently the twisted kernels of the normal linearization are those of the vertical operator
(`exists_normalCauchyRiemannLinearization_eq_zero_iff_exists_orbitTorusVerticalOperator_eq_zero`).
For a plane fibre, a twisted lift whose vertical part is nonzero and whose normal linearization
vanishes everywhere exists exactly when `ε₁ = 1` and `det (ε₂ - P ^ n) = 0`, where `P` is the
linearized return map
(`TauCeti.exists_ne_zero_normalCauchyRiemannLinearization_eq_zero_iff_of_finrank_eq_two`), and the
normal linearization has no nonzero twisted kernel on a cover of degree `n` along the orbit, for all
four sign characters, exactly when `det (1 - P ^ (2 n)) ≠ 0`
(`TauCeti.forall_eq_zero_of_normalCauchyRiemannLinearization_eq_zero_iff_of_finrank_eq_two`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E. Ionel and T. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Section 3.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized Cauchy–Riemann operator).
-/

public section

noncomputable section

open ContinuousLinearMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Linearization

variable {K : ℝ → V → V →L[ℝ] V} {y₀ : V} {ξ : ℝ × ℝ → (ℝ × ℝ) × V} {z : ℝ × ℝ}

/-- A vector lies in the range of the derivative of `z ↦ (z, y₀)` exactly when its second
component vanishes. -/
private theorem mem_range_fderiv_prodMk_const_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (z : E) (y : F) (x : E × F) :
    x ∈ (fderiv ℝ (fun z => (z, y)) z).toLinearMap.range ↔ x.2 = 0 := by
  rw [(hasFDerivAt_prodMk_left z y).fderiv, coe_inl, LinearMap.range_inl, LinearMap.mem_ker,
    LinearMap.snd_apply]

/-- **The orbit torus is pseudoholomorphic in the suspension cover.** The constant section
`z ↦ (z, y₀)` is holomorphic for the block structure `(a, b, w) ↦ (-b, a, K(t, y) w)`. -/
theorem cauchyRiemannOperator_prodMk_const_eq_zero (z : ℝ × ℝ) :
    cauchyRiemannOperator ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
      (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
      (fun z => (z, y₀)) z = 0 := by
  ext <;> simp [(hasFDerivAt_prodMk_left z y₀).fderiv]

/-- **The linearization of the orbit torus.** On an ambient lift `ξ`, the Cauchy–Riemann
linearization of the constant section `z ↦ (z, y₀)` for the block structure is
`dξ ∘ j - J'(z, y₀) ∘ dξ`: the term differentiating the block structure vanishes, because the block
structure acts on horizontal vectors independently of the point. -/
theorem cauchyRiemannLinearization_prodMk_const_apply (w : ℝ × ℝ) :
    cauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z w =
      fderiv ℝ ξ z ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ) w) -
        ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K z.2 y₀) (fderiv ℝ ξ z w) := by
  set J' : (ℝ × ℝ) × V → (ℝ × ℝ) × V →L[ℝ] (ℝ × ℝ) × V :=
    fun p => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2)
  -- `J' p (w, 0)` does not depend on `p`, so the derivative of `J'` kills `(w, 0)`.
  have hJ : fderiv ℝ J' (z, y₀) (ξ z) (w, 0) = 0 := by
    by_cases hd : DifferentiableAt ℝ J' (z, y₀)
    · have hc : HasFDerivAt (fun p => J' p (w, 0)) (0 : (ℝ × ℝ) × V →L[ℝ] (ℝ × ℝ) × V)
          (z, y₀) := by
        have : (fun p => J' p (w, 0)) = fun _ => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ) w, 0) := by
          funext p
          simp [J']
        rw [this]
        exact hasFDerivAt_const _ _
      have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((w, 0) : (ℝ × ℝ) × V) (z, y₀))
      simpa using congrArg (· (ξ z)) (h.unique hc)
    · simp [fderiv_zero_of_not_differentiableAt hd]
  rw [cauchyRiemannLinearization_apply, (hasFDerivAt_prodMk_left z y₀).fderiv, inl_apply, hJ,
    sub_zero]

/-- The vertical component of the linearization of the orbit torus on a lift `ξ` differentiable
at `z` is `dv ∘ j - K(t, y₀) ∘ dv`, for the vertical part `v` of `ξ`. -/
theorem snd_cauchyRiemannLinearization_prodMk_const_apply (hξ : DifferentiableAt ℝ ξ z)
    (w : ℝ × ℝ) :
    (cauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z w).2 =
      fderiv ℝ (fun z => (ξ z).2) z ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ) w) -
        K z.2 y₀ (fderiv ℝ (fun z => (ξ z).2) z w) := by
  rw [cauchyRiemannLinearization_prodMk_const_apply, fderiv.snd hξ]
  simp

/-- **The vertical component of the linearization is the vertical operator.** If `K(t, y₀)` is a
complex structure, the vertical component of the linearization of the orbit torus on a lift `ξ`
differentiable at `z`, applied to a source vector `(a, b)`, is
`-(a K(t, y₀) (D v)(z) + b (D v)(z))`, where `D = ∂s + K(t, y₀) ∂t` is the vertical operator and
`v` the vertical part of `ξ`. -/
theorem snd_cauchyRiemannLinearization_prodMk_const_apply_eq_neg (hξ : DifferentiableAt ℝ ξ z)
    (hKsq : ∀ x, K z.2 y₀ (K z.2 y₀ x) = -x) (w : ℝ × ℝ) :
    (cauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z w).2 =
      -(w.1 • K z.2 y₀ (orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z) +
        w.2 • orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z) := by
  obtain ⟨a, b⟩ := w
  -- Expand the source vector in the basis `∂s, ∂t`.
  have hw : ((a, b) : ℝ × ℝ) = a • stdComplexLineReal + b • stdComplexLineImag := by
    ext <;> simp [stdComplexLineReal, stdComplexLineImag]
  have hjw : (-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ) (a, b) =
      a • stdComplexLineImag - b • stdComplexLineReal := by
    ext <;> simp [stdComplexLineReal, stdComplexLineImag]
  have hL : fderiv ℝ (fun z => (ξ z).2) z (a, b) =
      a • fderiv ℝ (fun z => (ξ z).2) z stdComplexLineReal +
        b • fderiv ℝ (fun z => (ξ z).2) z stdComplexLineImag := by
    rw [hw, map_add, map_smul, map_smul]
  rw [snd_cauchyRiemannLinearization_prodMk_const_apply hξ, hjw, hL,
    orbitTorusVerticalOperator_apply]
  simp only [map_sub, map_add, map_smul, hKsq]
  module

/-- **The normal linearization of the orbit torus.** If `K(t, y₀)` is a complex structure, the
normal Cauchy–Riemann linearization of the orbit torus `z ↦ (z, y₀)` on a lift `ξ` differentiable
at `z` sends a source vector `(a, b)` to the normal class of the vertical vector
`-(a K(t, y₀) (D v)(z) + b (D v)(z))`, where `D = ∂s + K(t, y₀) ∂t` is the vertical operator and
`v` the vertical part of `ξ`. In particular it only depends on the vertical part of the lift. -/
theorem normalCauchyRiemannLinearization_prodMk_const_apply (hξ : DifferentiableAt ℝ ξ z)
    (hKsq : ∀ x, K z.2 y₀ (K z.2 y₀ x) = -x) (w : ℝ × ℝ) :
    normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z w =
      Submodule.mkQ _ ((0 : ℝ × ℝ),
        -(w.1 • K z.2 y₀ (orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z) +
          w.2 • orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z)) := by
  rw [normalCauchyRiemannLinearization_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, mem_range_fderiv_prodMk_const_iff, Prod.snd_sub,
    snd_cauchyRiemannLinearization_prodMk_const_apply_eq_neg hξ hKsq, sub_self]

/-- **The normal linearization of the orbit torus vanishes exactly where the vertical operator
does.** If `K(t, y₀)` is a complex structure, the normal Cauchy–Riemann linearization of the orbit
torus `z ↦ (z, y₀)` on a lift `ξ` differentiable at `z` vanishes exactly when the vertical
operator `∂s + K(t, y₀) ∂t` vanishes at `z` on the vertical part of `ξ`. -/
theorem normalCauchyRiemannLinearization_prodMk_const_eq_zero_iff (hξ : DifferentiableAt ℝ ξ z)
    (hKsq : ∀ x, K z.2 y₀ (K z.2 y₀ x) = -x) :
    normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z = 0 ↔
      orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z = 0 := by
  constructor
  · intro h
    have h' := LinearMap.congr_fun h stdComplexLineImag
    rw [normalCauchyRiemannLinearization_prodMk_const_apply hξ hKsq, LinearMap.zero_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_range_fderiv_prodMk_const_iff] at h'
    simpa [stdComplexLineImag] using h'
  · intro h
    refine LinearMap.ext fun w => ?_
    rw [normalCauchyRiemannLinearization_prodMk_const_apply hξ hKsq, h]
    simp only [map_zero, smul_zero, add_zero, neg_zero, Prod.mk_zero_zero, LinearMap.zero_apply]

end Linearization

section Kernel

variable {K : ℝ → V → V →L[ℝ] V} {y₀ : V}

/-- **Twisted kernels of the normal linearization.** Let `K(t, y₀)` be a complex structure for
every `t`. For any condition `Q` on vertical sections, such as a twisting condition, there is a
`C²` lift `ξ` whose vertical part satisfies `Q` and on which the normal linearization of the orbit
torus `z ↦ (z, y₀)` vanishes everywhere exactly when there is a `C²` map `v` satisfying `Q` in the
kernel of the vertical operator `∂s + K(t, y₀) ∂t`. -/
theorem
    exists_normalCauchyRiemannLinearization_eq_zero_iff_exists_orbitTorusVerticalOperator_eq_zero
    (hKsq : ∀ t x, K t y₀ (K t y₀ x) = -x) (Q : (ℝ × ℝ → V) → Prop) :
    (∃ ξ : ℝ × ℝ → (ℝ × ℝ) × V, ContDiff ℝ 2 ξ ∧ Q (fun z => (ξ z).2) ∧
      ∀ z, normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z = 0) ↔
      ∃ v : ℝ × ℝ → V, ContDiff ℝ 2 v ∧ Q v ∧
        ∀ z, orbitTorusVerticalOperator (fun t => K t y₀) v z = 0 := by
  constructor
  · rintro ⟨ξ, hξ, hQ, hN⟩
    exact ⟨fun z => (ξ z).2, contDiff_snd.comp hξ, hQ, fun z =>
      (normalCauchyRiemannLinearization_prodMk_const_eq_zero_iff
        ((hξ.differentiable (by norm_num)) z) (hKsq z.2)).1 (hN z)⟩
  · rintro ⟨v, hv, hQ, hD⟩
    refine ⟨fun z => (0, v z), contDiff_const.prodMk hv, hQ, fun z => ?_⟩
    exact (normalCauchyRiemannLinearization_prodMk_const_eq_zero_iff
      (differentiableAt_const _ |>.prodMk ((hv.differentiable (by norm_num)) z))
      (hKsq z.2)).2 (hD z)

variable [FiniteDimensional ℝ V] {σ : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V} {ℓ d ε₁ ε₂ : ℝ}

/-- **Twisted kernels of the normal linearization of an orbit torus of a surface map.** Let `V`
be a real plane, and let the structures `K(t) = K(t, y₀)` along the orbit form a `C²` path of
complex structures preserving an antisymmetric form `σ` which tames `K(0)`, and let the return map
`P` preserve `σ` and satisfy the seam identity `P K(t + d) = K(t) P`, with `d > 0`. On the cover
with deck group spanned by `(k ℓ, 0)` and `(a ℓ, n d)`, `k, n ≥ 1`, there is a `C²` lift whose
vertical part is nonzero, twisted by `ε₁` along `(k ℓ, 0)` and by `ε₂` along `(a ℓ, n d)` through
`P`, and on which the normal linearization of the orbit torus vanishes everywhere, exactly when
`ε₁ = 1` and `det (ε₂ - P ^ n) = 0`. -/
theorem exists_ne_zero_normalCauchyRiemannLinearization_eq_zero_iff_of_finrank_eq_two
    (hV : Module.finrank ℝ V = 2) (hK2 : ContDiff ℝ 2 fun t => K t y₀)
    (hKsq : ∀ t x, K t y₀ (K t y₀ x) = -x) (hσ : ∀ x y, σ x y = -σ y x)
    (hσK : ∀ t x y, σ (K t y₀ x) (K t y₀ y) = σ x y)
    (htame : ∀ x, x ≠ 0 → 0 < σ x (K 0 y₀ x)) (hPσ : ∀ x y, σ (P x) (P y) = σ x y)
    (hPK : ∀ t, P ∘L K (t + d) y₀ = K t y₀ ∘L P) (hℓ : 0 < ℓ) (hd : 0 < d) (hε₁ : ε₁ ^ 2 = 1)
    (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    (∃ ξ : ℝ × ℝ → (ℝ × ℝ) × V, ContDiff ℝ 2 ξ ∧ (fun z => (ξ z).2) ≠ 0 ∧
      (∀ s t, (ξ (s + k * ℓ, t)).2 = ε₁ • (ξ (s, t)).2) ∧
      (∀ s t, (P ^ n) (ξ (s + a * ℓ, t + n * d)).2 = ε₂ • (ξ (s, t)).2) ∧
      ∀ z, normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z = 0) ↔
      ε₁ = 1 ∧ LinearMap.det ((ε₂ • 1 - P ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V) = 0 := by
  rw [← exists_ne_zero_orbitTorusVerticalOperator_eq_zero_iff_of_finrank_eq_two hV hK2 hKsq hσ
    hσK htame hPσ hPK hℓ hd hε₁ hε₂ hk hn a]
  have h :=
    exists_normalCauchyRiemannLinearization_eq_zero_iff_exists_orbitTorusVerticalOperator_eq_zero
      hKsq fun v => v ≠ 0 ∧ (∀ s t, v (s + k * ℓ, t) = ε₁ • v (s, t)) ∧
        ∀ s t, (P ^ n) (v (s + a * ℓ, t + n * d)) = ε₂ • v (s, t)
  simpa only [and_assoc] using h

/-- **Nondegeneracy of the normal linearization of an orbit torus of a surface map through twice
the period.** Under the hypotheses of
`TauCeti.exists_ne_zero_normalCauchyRiemannLinearization_eq_zero_iff_of_finrank_eq_two`, every
`C²` lift whose vertical part is twisted by one of the four real sign characters of the cover with
deck group spanned by `(k ℓ, 0)` and `(a ℓ, n d)`, and on which the normal linearization of the
orbit torus vanishes everywhere, has zero vertical part, exactly when `det (1 - P ^ (2 n)) ≠ 0`. -/
theorem forall_eq_zero_of_normalCauchyRiemannLinearization_eq_zero_iff_of_finrank_eq_two
    (hV : Module.finrank ℝ V = 2) (hK2 : ContDiff ℝ 2 fun t => K t y₀)
    (hKsq : ∀ t x, K t y₀ (K t y₀ x) = -x) (hσ : ∀ x y, σ x y = -σ y x)
    (hσK : ∀ t x y, σ (K t y₀ x) (K t y₀ y) = σ x y)
    (htame : ∀ x, x ≠ 0 → 0 < σ x (K 0 y₀ x)) (hPσ : ∀ x y, σ (P x) (P y) = σ x y)
    (hPK : ∀ t, P ∘L K (t + d) y₀ = K t y₀ ∘L P) (hℓ : 0 < ℓ) (hd : 0 < d) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    (∀ ε₁ ε₂ : ℝ, ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 → ∀ ξ : ℝ × ℝ → (ℝ × ℝ) × V, ContDiff ℝ 2 ξ →
      (∀ s t, (ξ (s + k * ℓ, t)).2 = ε₁ • (ξ (s, t)).2) →
      (∀ s t, (P ^ n) (ξ (s + a * ℓ, t + n * d)).2 = ε₂ • (ξ (s, t)).2) →
      (∀ z, normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z = 0) → (fun z => (ξ z).2) = 0) ↔
      LinearMap.det ((1 - P ^ (2 * n) : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0 := by
  rw [← forall_eq_zero_of_orbitTorusVerticalOperator_eq_zero_iff_of_finrank_eq_two hV hK2 hKsq
    hσ hσK htame hPσ hPK hℓ hd hk hn a]
  refine forall₂_congr fun ε₁ ε₂ => forall₂_congr fun _ _ => ?_
  have h :=
    exists_normalCauchyRiemannLinearization_eq_zero_iff_exists_orbitTorusVerticalOperator_eq_zero
      hKsq fun v => v ≠ 0 ∧ (∀ s t, v (s + k * ℓ, t) = ε₁ • v (s, t)) ∧
        ∀ s t, (P ^ n) (v (s + a * ℓ, t + n * d)) = ε₂ • v (s, t)
  -- Both sides say that the corresponding existential statement fails.
  constructor
  · intro hξ v hv hs ht hD
    by_contra hne
    obtain ⟨ξ, hξ2, ⟨hξne, hξs, hξt⟩, hN⟩ := h.2 ⟨v, hv, ⟨hne, hs, ht⟩, hD⟩
    exact hξne (hξ ξ hξ2 hξs hξt hN)
  · intro hv ξ hξ hs ht hN
    by_contra hne
    obtain ⟨v, hv2, ⟨hvne, hvs, hvt⟩, hD⟩ := h.1 ⟨ξ, hξ, ⟨hne, hs, ht⟩, hN⟩
    exact hvne (hv v hv2 hvs hvt hD)

end Kernel

end TauCeti
