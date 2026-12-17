/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Complex
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# The Hermitian pairing of complex-valued forms through the conjugate Hodge star

Let `M` be an oriented Riemannian manifold of dimension `m = k + l`, and let `h` be the pointwise
Hermitian Gram product of complex-valued `k`-forms (`TauCeti.complexAlternatingFormInner`),
conjugate-linear in its first argument. For the wedge of complex-valued forms given by complex
multiplication and the conjugate Hodge star `barStar β = ⋆(conj β)`
(`TauCeti.SmoothForm.barHodgeStar`),

`α ∧ barStar β = h(β, α) vol`

at every point (`TauCeti.SmoothForm.wedgeWith_mul_barHodgeStar_apply`), where `vol` is the
Riemannian volume form. This is the manifold form of
`Orientation.complexWedgePairing_barHodgeStar` and the complex counterpart of the real identity
`α ∧ ⋆β = ⟨α, β⟩ vol` (`TauCeti.RoughForm.wedge_hodgeStar_apply`). Writing `α = a + i b` and
`β = c + i d` with real-valued forms, `barStar β = ⋆c - i ⋆d`, so the real and imaginary parts of
`α ∧ barStar β` are `a ∧ ⋆c + b ∧ ⋆d` and `b ∧ ⋆c - a ∧ ⋆d`, and the identity follows from the
real one.

For `β = α` the pairing is the real, nonnegative top form `|α|² vol`: the imaginary part of
`α ∧ barStar α` vanishes, and a nonzero compactly supported form has `∫_M Re (α ∧ barStar α) > 0`
in positive dimension. So the wedge pairing of complex-valued forms is nondegenerate, the
conjugate star of a form being a partner it pairs nontrivially with; this is the nondegeneracy
on which the Serre duality pairing of complementary bidegrees rests.

## Main results

* `TauCeti.SmoothForm.mapCoeff_reCLM_wedgeWith_mul_barHodgeStar`,
  `TauCeti.SmoothForm.mapCoeff_imCLM_wedgeWith_mul_barHodgeStar`: the real and imaginary parts of
  `α ∧ barStar β`.
* `TauCeti.SmoothForm.wedgeWith_mul_barHodgeStar_apply`: `α ∧ barStar β = h(β, α) vol` at every
  point.
* `TauCeti.SmoothForm.inner_smul_riemannianVolumeForm_eq_wedgeWith_mul_barHodgeStar`: the same
  identity of top forms.
* `TauCeti.SmoothForm.mapCoeff_imCLM_wedgeWith_mul_barHodgeStar_self`: `α ∧ barStar α` is
  real-valued.
* `TauCeti.SmoothForm.integralTopForm_mapCoeff_reCLM_wedgeWith_mul_barHodgeStar_self_pos`:
  `∫_M α ∧ barStar α > 0` for a nonzero compactly supported form `α`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5, (5.2)–(5.3) (the
  conjugate star `#` of a Hermitian manifold and its pairing with the wedge product).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- **The real part of `α ∧ barStar β`**: for `α = a + i b` and `β = c + i d`,
`Re (α ∧ barStar β) = a ∧ ⋆c + b ∧ ⋆d`. -/
theorem mapCoeff_reCLM_wedgeWith_mul_barHodgeStar (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α β : SmoothForm I M ℂ k) :
    mapCoeff Complex.reCLM
        (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (barHodgeStar o hkl β)) =
      wedge (mapCoeff Complex.reCLM α) (hodgeStar o hkl (mapCoeff Complex.reCLM β)) +
        wedge (mapCoeff Complex.imCLM α) (hodgeStar o hkl (mapCoeff Complex.imCLM β)) := by
  rw [mapCoeff_reCLM_wedgeWith_mul, mapCoeff_reCLM_barHodgeStar, mapCoeff_imCLM_barHodgeStar,
    map_neg, sub_neg_eq_add]

/-- **The imaginary part of `α ∧ barStar β`**: for `α = a + i b` and `β = c + i d`,
`Im (α ∧ barStar β) = b ∧ ⋆c - a ∧ ⋆d`. -/
theorem mapCoeff_imCLM_wedgeWith_mul_barHodgeStar (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α β : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM
        (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (barHodgeStar o hkl β)) =
      wedge (mapCoeff Complex.imCLM α) (hodgeStar o hkl (mapCoeff Complex.reCLM β)) -
        wedge (mapCoeff Complex.reCLM α) (hodgeStar o hkl (mapCoeff Complex.imCLM β)) := by
  rw [mapCoeff_imCLM_wedgeWith_mul, mapCoeff_reCLM_barHodgeStar, mapCoeff_imCLM_barHodgeStar,
    map_neg, neg_add_eq_sub]

/-- **The wedge characterization of the conjugate Hodge star**: `α ∧ barStar β = h(β, α) vol` at
every point, where `h` is the Hermitian Gram product of complex-valued forms, conjugate-linear in
its first argument, and `vol` the Riemannian volume form, read in degree `k + l = m`. -/
theorem wedgeWith_mul_barHodgeStar_apply (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α β : SmoothForm I M ℂ k) (x : M) (v : Fin (k + l) → TangentSpace I x) :
    (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (barHodgeStar o hkl β)).val x v =
      complexAlternatingFormInner (TangentSpace I x) k (β.val x) (α.val x) *
        riemannianVolumeForm o x (v ∘ finCongr hkl.symm) := by
  have hL (L : ℂ →L[ℝ] ℝ) (φ : RoughForm I M ℂ k) :
      RoughForm.mapCoeff L φ x = L.compContinuousAlternatingMap (φ x) :=
    ContinuousAlternatingMap.ext fun v ↦ by simp
  have hre := congrArg (fun φ : SmoothForm I M ℝ (k + l) ↦ φ.val x v)
    (mapCoeff_reCLM_wedgeWith_mul_barHodgeStar o hkl α β)
  have him := congrArg (fun φ : SmoothForm I M ℝ (k + l) ↦ φ.val x v)
    (mapCoeff_imCLM_wedgeWith_mul_barHodgeStar o hkl α β)
  simp only [coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply, add_apply, sub_apply,
    coe_wedge_apply, coe_hodgeStar, RoughForm.wedge_hodgeStar_apply] at hre him
  simp only [hL] at hre him
  set a := Complex.reCLM.compContinuousAlternatingMap (α.val x)
  set b := Complex.imCLM.compContinuousAlternatingMap (α.val x)
  set c := Complex.reCLM.compContinuousAlternatingMap (β.val x)
  set d := Complex.imCLM.compContinuousAlternatingMap (β.val x)
  rw [complexAlternatingFormInner_eq, alternatingFormInner_comm c a, alternatingFormInner_comm d b,
    alternatingFormInner_comm c b, alternatingFormInner_comm d a]
  apply Complex.ext <;> simp only [hre, him, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

/-- **The wedge characterization of the conjugate Hodge star, as top forms**: the complex-valued
top form `h(β, α) vol` is the degree transport of the smooth form `α ∧ barStar β`. -/
theorem inner_smul_riemannianVolumeForm_eq_wedgeWith_mul_barHodgeStar
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α β : SmoothForm I M ℂ k) :
    (fun x ↦ complexAlternatingFormInner (TangentSpace I x) k (β.val x) (α.val x) •
        RoughForm.mapCoeff Complex.ofRealCLM (riemannianVolumeForm o) x) =
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℂ q) hkl
        (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (barHodgeStar o hkl β)) :
          RoughForm I M ℂ m) := by
  subst m
  funext x
  ext v
  rw [LinearEquiv.cast_refl, LinearEquiv.refl_apply, wedgeWith_mul_barHodgeStar_apply]
  simp

/-- **The conjugate Hodge star pairs a form with itself to a real form**: `α ∧ barStar α` is the
real top form `|α|² vol`, so its imaginary part vanishes. This is not a simp lemma: `simp`
absorbs the imaginary part into the pairing through `mapCoeff_wedgeWith_eq_postcomp`. -/
theorem mapCoeff_imCLM_wedgeWith_mul_barHodgeStar_self (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM
      (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (barHodgeStar o hkl α)) = 0 := by
  ext x v
  rw [coe_mapCoeff, RoughForm.mapCoeff_apply, wedgeWith_mul_barHodgeStar_apply,
    complexAlternatingFormInner_self]
  simp

/-- **A nonzero form pairs nontrivially with its conjugate Hodge star**: on an oriented
Riemannian manifold of positive dimension `m = k + l`, a nonzero compactly supported complex-valued
smooth `k`-form `α` satisfies `∫_M α ∧ barStar α = ∫_M |α|² vol > 0`. The integral is that of the
real part, the imaginary part vanishing by
`TauCeti.SmoothForm.mapCoeff_imCLM_wedgeWith_mul_barHodgeStar_self`. -/
theorem integralTopForm_mapCoeff_reCLM_wedgeWith_mul_barHodgeStar_self_pos [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) {α : SmoothForm I M ℂ k}
    (hα : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) α.val)) (hα₀ : α ≠ 0) :
    0 < integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl
      (mapCoeff Complex.reCLM
        (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α (barHodgeStar o hkl α))) :
          RoughForm I M ℝ m) := by
  subst m
  -- The real and imaginary parts `a`, `b` of `α` are compactly supported real forms.
  -- `mapCoeff L α` is `α` followed by postcomposition with `L`, which sends `0` to `0`, so its
  -- topological support lies in that of `α` (`tsupport_comp_subset`).
  have hcs (L : ℂ →L[ℝ] ℝ) : mapCoeff L α ∈ compactlySupportedForms I M k := by
    have hL : (mapCoeff L α).val = fun x ↦ L.compContinuousAlternatingMap (α.val x) := by
      funext x; ext v; simp
    have h0 : L.compContinuousAlternatingMap (0 : E [⋀^Fin k]→L[ℝ] ℂ) = 0 := by ext; simp
    rw [mem_compactlySupportedForms, hL]
    exact hα.of_isClosed_subset (_root_.isClosed_tsupport _) (tsupport_comp_subset h0 α.val)
  set a := mapCoeff Complex.reCLM α
  set b := mapCoeff Complex.imCLM α
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hα₀ (by rw [← ofReal_realPart_add_I_smul_ofReal_imaginaryPart α]; simp [a, b, h.1, h.2])
  -- `Re (α ∧ barStar α) = a ∧ ⋆a + b ∧ ⋆b = |a|² vol + |b|² vol`, integrated term by term.
  have hsplit := congrArg (fun φ : SmoothForm I M ℝ (k + l) ↦ (φ : RoughForm I M ℝ (k + l)))
    (mapCoeff_reCLM_wedgeWith_mul_barHodgeStar o rfl α α)
  simp only [Submodule.coe_add] at hsplit
  simp only [LinearEquiv.cast_refl, LinearEquiv.refl_apply, hsplit]
  have hc (γ : SmoothForm I M ℝ k) (hγ : γ ∈ compactlySupportedForms I M k) :
      IsCompact (_root_.tsupport (α := E [⋀^Fin (k + l)]→L[ℝ] ℝ)
        (wedge γ (hodgeStar o rfl γ)).val) := by
    simpa only [coe_wedge, coe_hodgeStar] using RoughForm.isCompact_tsupport_wedge_hodgeStar o rfl
      γ.val γ.val (.inl ((mem_compactlySupportedForms I).1 hγ))
  rw [integralTopForm_add o ((wedge a (hodgeStar o rfl a)).isSmoothForm.of_le bot_le)
      ((wedge b (hodgeStar o rfl b)).isSmoothForm.of_le bot_le) (hc a (hcs _)) (hc b (hcs _))]
  have hint (γ : SmoothForm I M ℝ k) := congrArg (integralTopForm o)
    (inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o rfl γ γ)
  simp only [LinearEquiv.cast_refl, LinearEquiv.refl_apply] at hint
  rw [← hint a, ← hint b]
  have ha := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o a.val
  have hb := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o b.val
  rcases hab with hab | hab
  · exact add_pos_of_pos_of_nonneg (ha.lt_of_ne' (mt
      (integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o rfl (hcs _)).1 hab)) hb
  · exact add_pos_of_nonneg_of_pos ha (hb.lt_of_ne' (mt
      (integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o rfl (hcs _)).1 hab))

end TauCeti.SmoothForm
