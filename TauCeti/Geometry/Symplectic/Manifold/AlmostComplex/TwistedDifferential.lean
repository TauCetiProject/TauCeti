/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ByParts
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.TangentEndomorphism
import TauCeti.Geometry.Symplectic.AlmostComplex.Determinant
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# The twisted differential on an almost complex manifold

Let `J` be a smooth almost complex structure on a manifold `M`. The **twisted differential** of a
real function `g` is the one-form

`d^c_J g = -(1 / 2) dg ∘ J`

(`TauCeti.SmoothAlmostComplexStructure.twistedDifferential`), the manifold form of
`TauCeti.AlmostComplexStructure.twistedDifferential` on a vector space. It is a real one-form;
the complex-linear operator
`TauCeti.SmoothAlmostComplexStructure.dC` on smooth complex-valued forms has the normalization
`dᶜ g = -dg ∘ J` on functions instead.

Its main property is an integration by parts that moves the derivative off `g`. Precomposing a
top-degree form with `J` multiplies it by `det J = 1`, so `(dg ∘ J) ∧ β = dg ∧ (-J)^* β`, where
`((-J)^* β)(x) = β(x)(-J x ·, …, -J x ·)` precomposes each value of `β` with the inverse `-J x` of
`J x` (`TauCeti.SmoothAlmostComplexStructure.twistedDifferential_wedge_apply`). Stokes's theorem
then gives, on an oriented boundaryless manifold of dimension `m + 1`, for a `C¹` function `g` and
a compactly supported `C¹` `m`-form `β`,

`∫ d^c_J g ∧ β = (1 / 2) ∫ g d((-J)^* β)`

(`TauCeti.SmoothAlmostComplexStructure.integralTopForm_twistedDifferential_wedge_eq`). The right
side involves `g` but not its derivative, so it is small when `g` is small in `L¹`, however large
the derivative of `g` is. In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic
curves this is how the cutoff current is compared with the curvature current: `g` is the modulus
potential of the section, which is small in `L¹` while its derivative is not.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- The **twisted differential** `d^c_J g = -(1 / 2) dg ∘ J` of a real function `g` on an almost
complex manifold. -/
def twistedDifferential (g : M → ℝ) : RoughForm I M ℝ 1 :=
  fun x ↦ (-2⁻¹ : ℝ) •
    (mextDeriv (RoughForm.ofFunction I g) x).compContinuousLinearMap (J.toEndomorphism x)

/-- The twisted differential evaluated on a vector. -/
@[simp]
theorem twistedDifferential_apply (g : M → ℝ) (x : M) (v : Fin 1 → TangentSpace I x) :
    J.twistedDifferential g x v = -2⁻¹ * mvfderiv I g x (J x (v 0)) := by
  simp [twistedDifferential, mextDeriv_ofFunction]

/-- The twisted differential of a constant function vanishes. -/
@[simp]
theorem twistedDifferential_fun_const (c : ℝ) : J.twistedDifferential (fun _ ↦ c) = 0 := by
  funext x
  ext v
  simp [mvfderiv_const]

/-- The twisted differential of a constant function vanishes. -/
@[simp]
theorem twistedDifferential_const (c : ℝ) : J.twistedDifferential (Function.const M c) = 0 :=
  J.twistedDifferential_fun_const c

/-- The twisted differential of the zero function vanishes. -/
@[simp]
theorem twistedDifferential_zero : J.twistedDifferential (0 : M → ℝ) = 0 :=
  J.twistedDifferential_fun_const 0

/-- **Chain rule for the twisted differential.** If `H` has derivative `h'` at `g x`, then
`d^c_J (H ∘ g) = h' • d^c_J g` at `x`. -/
theorem twistedDifferential_comp {H : ℝ → ℝ} {h' : ℝ} {g : M → ℝ} {x : M}
    (hH : HasDerivAt H h' (g x)) (hg : MDiffAt g x) :
    J.twistedDifferential (H ∘ g) x = h' • J.twistedDifferential g x := by
  ext v
  simp [mvfderiv_comp_apply_of_differentiableAt hH.differentiableAt hg, hH.hasFDerivAt.fderiv]
  ring

/-- The twisted differential is additive on functions differentiable at the point. -/
theorem twistedDifferential_add {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x) :
    J.twistedDifferential (f + g) x = J.twistedDifferential f x + J.twistedDifferential g x := by
  ext v
  simp [mvfderiv_add hf hg]
  ring

/-- The twisted differential commutes with scalar multiplication. -/
theorem twistedDifferential_const_smul (c : ℝ) (g : M → ℝ) (x : M) :
    J.twistedDifferential (c • g) x = c • J.twistedDifferential g x := by
  ext v
  simp [_root_.mvfderiv_const_smul]
  ring

/-- The form `(-J)^* β`, precomposing each value of `β` with `-J`, is `C^n` when `β` is. -/
theorem isSmoothForm_compContinuousLinearMap_neg {k : ℕ} {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {β : RoughForm I M ℝ k} (hβ : IsSmoothForm I n β) :
    IsSmoothForm I n (fun y ↦ (β y).compContinuousLinearMap (-J.toEndomorphism y)) :=
  hβ.compContinuousLinearMap ((-J.toEndomorphism).contMDiff.of_le hn)

/-- The twisted differential of a `C^p` function is a `C^n` one-form when `n + 1 ≤ p`. -/
theorem isSmoothForm_twistedDifferential_of_le {n p : WithTop ℕ∞} (hn : n ≤ ∞) (hnp : n + 1 ≤ p)
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) p g) : IsSmoothForm I n (J.twistedDifferential g) :=
  ((isSmoothForm_mextDeriv (isSmoothForm_ofFunction_iff.2 hg) hnp).compContinuousLinearMap
    (J.toEndomorphism.contMDiff.of_le hn)).smul (-2⁻¹)

/-- The twisted differential of a `C¹` function is a continuous one-form. -/
theorem isSmoothForm_twistedDifferential {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 1 g) :
    IsSmoothForm I 0 (J.twistedDifferential g) :=
  J.isSmoothForm_twistedDifferential_of_le (by simp) (by simp) hg

/-- **The twisted differential against a top-degree form.** On a manifold of dimension `1 + m`,
`d^c_J g ∧ β = -(1 / 2) dg ∧ (-J)^* β`: precomposing with `J` moves `J` from `dg` onto `β` at the
cost of `det J = 1`. -/
theorem twistedDifferential_wedge_apply [FiniteDimensional ℝ E] {m : ℕ}
    (hE : Module.finrank ℝ E = 1 + m) (g : M → ℝ) (β : RoughForm I M ℝ m) (x : M) :
    (J.twistedDifferential g).wedge β x = (-2⁻¹ : ℝ) •
      (mextDeriv (RoughForm.ofFunction I g)).wedge
        (fun y ↦ (β y).compContinuousLinearMap (-J.toEndomorphism y)) x := by
  set A := J.toEndomorphism x
  set dg : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ := mextDeriv (RoughForm.ofFunction I g) x
  set βx : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ := β x
  set β' : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ := βx.compContinuousLinearMap (-A)
  -- `β = β' ∘ J`, since `(-J) ∘ J = 1`.
  have hβ : βx = β'.compContinuousLinearMap A := by
    ext v
    simp only [β', ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    have h := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x ↦ B (v i)) (J.square_neg x)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h
    simp [A, h]
  have hdet : (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x).det = 1 := by
    have := (J.almostComplexStructureAt x).det_toLinearMap
    rwa [almostComplexStructureAt_toLinearMap] at this
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hE
  rw [RoughForm.wedge_def, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    RoughForm.wedgeWith_apply']
  -- Unfold the twisted differential at `x` and read the values of the forms, which take values in
  -- the fibre `Bundle.Trivial M ℝ x`, as real-valued alternating maps.
  change ContinuousAlternatingMap.pairedWedge _ _ ((-2⁻¹ : ℝ) • dg.compContinuousLinearMap A) βx =
    (-2⁻¹ : ℝ) • ContinuousAlternatingMap.pairedWedge _ _ dg β'
  rw [hβ, ContinuousAlternatingMap.pairedWedge_smul_left,
    ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_eq_det_smul b, hdet, one_smul]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

/-- **Integration by parts for the twisted differential.** On an oriented boundaryless manifold of
dimension `m + 1`, a `C¹` function `g` and a compactly supported `C¹` `m`-form `β` satisfy

`∫ d^c_J g ∧ β = (1 / 2) ∫ g d((-J)^* β)`,

where `((-J)^* β)(x) = β(x)(-J x ·, …, -J x ·)`. The wedge has degree `1 + m`, and is integrated
against the orientation reindexed to that degree. -/
theorem integralTopForm_twistedDifferential_wedge_eq {m : ℕ}
    (o : Manifold.Orientation I M (Fin (m + 1))) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 1 g)
    {β : RoughForm I M ℝ m} (hβ : IsSmoothForm I 1 β)
    (hβc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) β)) :
    integralTopForm (o.reindex (finCongr (Nat.add_comm m 1))) ((J.twistedDifferential g).wedge β) =
      2⁻¹ * integralTopForm o (fun x ↦ g x •
        mextDeriv (fun y ↦ (β y).compContinuousLinearMap (-J.toEndomorphism y)) x) := by
  set β' : RoughForm I M ℝ m := fun y ↦ (β y).compContinuousLinearMap (-J.toEndomorphism y)
  have hE : Module.finrank ℝ E = 1 + m := by simpa [Nat.add_comm] using o.card_eq.symm
  have hβ'c : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) β') :=
    hβc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun y hy h ↦ hy (by
      -- `β' y` is `β y` precomposed with `-J y` by definition.
      change (β y).compContinuousLinearMap _ = 0
      ext v
      simp [show β y = 0 from h]))
  -- Integration by parts of the function `g` against the compactly supported form `β'`.
  have hibp := integralTopForm_wedge_mextDeriv (j := 0) (k := m)
    (o.reindex (finCongr (Nat.zero_add (m + 1)).symm))
    (isSmoothForm_ofFunction_iff.2 hg) (J.isSmoothForm_compContinuousLinearMap_neg (by simp) hβ)
    hβ'c
  set dg := mextDeriv (RoughForm.ofFunction I g)
  -- Pointwise, `d^c_J g ∧ β = -(1 / 2) dg ∧ β'`.
  have hpt : (J.twistedDifferential g).wedge β =
      (-2⁻¹ : ℝ) • (dg.wedge β' : RoughForm I M ℝ (1 + m)) :=
    funext fun x ↦ J.twistedDifferential_wedge_apply hE g β x
  rw [hpt, integralTopForm_smul, integralTopForm_reindex_finCongr]
  rw [integralTopForm_reindex_finCongr, integralTopForm_reindex_finCongr,
    integralTopForm_reindex_finCongr] at hibp
  -- Both sides of the integration by parts are read in degree `m + 1` against `o`.
  have e₁ : LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q)
      (Nat.zero_add (m + 1)).symm.symm ((RoughForm.ofFunction I g).wedge (mextDeriv β')) =
        fun x ↦ g x • mextDeriv β' x := by
    funext x
    ext v
    rw [RoughForm.cast_apply, RoughForm.ofFunction_wedge_apply]
    -- The two index casts compose to the identity of `Fin (m + 1)`.
    rfl
  have e₂ : LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q)
      (Nat.zero_add (m + 1)).symm.symm (LinearEquiv.cast (R := ℝ)
        (M := fun q ↦ RoughForm I M ℝ q) (show 0 + (m + 1) = 0 + 1 + m by omega).symm
          (dg.wedge β')) =
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q) (Nat.add_comm m 1).symm
        (dg.wedge β' : RoughForm I M ℝ (1 + m)) := by
    funext x
    ext v
    simp only [RoughForm.cast_apply]
    -- Both sides evaluate `dg ∧ β'` on `v` reindexed by casts between equal degrees.
    rfl
  rw [e₁, e₂] at hibp
  linear_combination (-2⁻¹ : ℝ) * hibp

end TauCeti.SmoothAlmostComplexStructure
