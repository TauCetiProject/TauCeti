/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing

/-!
# Nondegeneracy of the integrated pairing of tensorial forms

Let `P → B` be a smooth principal `G`-bundle over an oriented manifold `B` of dimension `m`, and
let `κ` be a nondegenerate bilinear form on the Lie algebra `𝔤`, invariant under the adjoint
action. Tensorial forms of type `Ad` are the forms on `B` with values in the adjoint bundle
`ad P`, and `κ` pairs a tensorial `k`-form `η` and a tensorial `l`-form `η'` to the real form
`κ(η ∧ η')_B` on the base (`TauCeti.PrincipalBundle.adPairing`). This file proves that the
integrated pairing `(η, η') ↦ ∫_B κ(η ∧ η')_B` is nondegenerate for `k + l = m`: every nonzero
tensorial `k`-form `η` has a tensorial `l`-form `η'` with `∫_B κ(η ∧ η')_B ≠ 0`
(`TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_ne_zero`). This is the nondegeneracy
behind the Atiyah–Bott form of the connections of a principal bundle and behind the
identification of the zero level of its curvature moment map with the flat connections.

The test forms are products `(π^* c) ξ` of real forms `c` on the base with sections `ξ` of `ad P`
(`TauCeti.PrincipalBundle.baseFormSMul`), for which

`κ(η ∧ (π^* c) ξ)_B = κ(η, ξ)_B ∧ c`

(`TauCeti.PrincipalBundle.adPairing_baseFormSMul`). If `η` takes a nonzero value `w` at a point
`x` of the total space, choose `z ∈ 𝔤` with `κ(w, z) ≠ 0` and a section `ξ` of `ad P` with
`ξ(x) = z` and compact support on the base
(`TauCeti.PrincipalBundle.exists_adTensorialForms_zero_apply_eq`). Then the real `k`-form
`κ(η, ξ)_B` on the base is nonzero and compactly supported, so by the nondegeneracy of the
integrated wedge of real forms (`TauCeti.SmoothForm.exists_integralTopForm_wedge_ne_zero`) some
real `l`-form `c` has `∫_B κ(η, ξ)_B ∧ c ≠ 0`, and `η' = (π^* c) ξ` works. No compactness of the
base is needed.

## Main results

* `TauCeti.PrincipalBundle.adPairing_baseFormSMul`: the pairing with a product `(π^* c) ξ`.
* `TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_ne_zero`: the integrated pairing of
  tensorial forms of complementary degrees is nondegenerate.
* `TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_zero_right_ne_zero`: every nonzero
  section of `ad P` pairs nontrivially, in the right slot, with some tensorial top form.
* `eq_zero_of_integralTopFormₗ_adPairing_baseFormSMul_self_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle`: for a positive definite `κ` and a positive volume form `vol` on a
  closed manifold, a section `ξ` of `ad P` with `∫_B κ(ξ, ξ) vol = 0` vanishes.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the invariant pairing of `ad P`-valued forms and
  the nondegeneracy of the symplectic form on the space of connections).
-/

public section

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless]
  {k l : ℕ} {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  {hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v}

/-- **The pairing with a product by a form on the base**: for a tensorial form `η`, a real form
`c` on the base and a section `ξ` of the adjoint bundle, `κ(η ∧ (π^* c) ξ)_B = κ(η, ξ)_B ∧ c`. -/
theorem adPairing_baseFormSMul (η : adTensorialForms G P IB IG k) (c : SmoothForm IB B ℝ l)
    (ξ : adTensorialForms G P IB IG 0) :
    adPairing κ hκ η (baseFormSMul c ξ) = SmoothForm.wedge (adPairing κ hκ η ξ) c := by
  refine (eq_adPairing_iff.2 ?_).symm
  have hp : SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
      (adPairing κ hκ η ξ) = SmoothForm.wedgeWith κ (η : SmoothForm _ _ EG k) ξ :=
    mpullback_proj_adPairing
  rw [SmoothForm.mpullback_wedge, hp, coe_baseFormSMul]
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  simp only [SmoothForm.wedge_def, SmoothForm.wedgeWith_apply,
    SmoothForm.wedgeWith_apply_zero_right, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.lsmul_apply, map_smul, smul_eq_mul, mul_comm]

/-- **The pairing of a product by a form on the base with a section**, pointwise, with the product
in the left slot: for a real form `c` on the base and sections `ξ`, `ξ'` of the adjoint bundle,
`κ((π^* c) ξ ∧ ξ')_B` takes the value `c(w) κ(ξ(x), ξ'(x))` on vectors `w` at `π x`. -/
theorem adPairing_baseFormSMul_left_apply (c : SmoothForm IB B ℝ l)
    (ξ ξ' : adTensorialForms G P IB IG 0) (x : ManifoldTotalSpace G P)
    (w : Fin l → TangentSpace IB (proj G P x)) :
    (adPairing κ hκ (baseFormSMul c ξ) ξ').val (proj G P x) w =
      c.val (proj G P x) w *
        κ ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
          ((ξ' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
  -- Every family of tangent vectors at the base point lifts along the derivative of `π`.
  choose v hv using fun i ↦
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) x (w i)
  rw [show w = fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i) from funext fun i ↦ (hv i).symm]
  refine (adPairing_apply_mfderiv (κ := κ) (hκ := hκ) (η := baseFormSMul c ξ) (η' := ξ') x
    v).trans ?_
  rw [SmoothForm.wedgeWith_apply_zero_right, baseFormSMul_apply, map_smul,
    _root_.smul_apply, smul_eq_mul]

/-- **The pairing of a product by a form on the base with a section, for a constant pairing of the
sections**, with the product in the left slot: if `κ(ξ, ξ') = a` over the support of a real form `c`
on the base, for a constant `a`, then `κ((π^* c) ξ ∧ ξ')_B = a c`. -/
theorem adPairing_baseFormSMul_left_eq_smul (c : SmoothForm IB B ℝ l)
    (ξ ξ' : adTensorialForms G P IB IG 0) {a : ℝ}
    (h : ∀ x, proj G P x ∈ tsupport (α := EB [⋀^Fin l]→L[ℝ] ℝ) c.val →
      κ ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
        ((ξ' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) = a) :
    adPairing κ hκ (baseFormSMul c ξ) ξ' = a • c := by
  refine SmoothBundleForm.ext fun b w ↦ ?_
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  refine (adPairing_baseFormSMul_left_apply (hκ := hκ) c ξ ξ' x w).trans ?_
  rw [Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply, smul_eq_mul, mul_comm a]
  by_cases hx : proj G P x ∈ tsupport (α := EB [⋀^Fin l]→L[ℝ] ℝ) c.val
  · rw [h x hx]
  · have h0 : c.val (proj G P x) w = 0 := by
      rw [image_eq_zero_of_notMem_tsupport hx]
      -- The zero map is read on the tangent space of the base, which is `EB`, so `zero_apply`
      -- does not match.
      rfl
    rw [h0, zero_mul, zero_mul]

/-- **The integrated pairing of tensorial forms is nondegenerate.** Over an oriented manifold `B`
of positive dimension `m = k + l`, for a nondegenerate bilinear form `κ` on the Lie algebra
invariant under the adjoint action, every nonzero tensorial `k`-form `η` pairs nontrivially with
some tensorial `l`-form `η'`: `∫_B κ(η ∧ η')_B ≠ 0`. -/
theorem exists_integralTopForm_adPairing_ne_zero [FiniteDimensional ℝ EB] [T2Space B]
    [SigmaCompactSpace B] {m : ℕ} [NeZero m] (o : Manifold.Orientation IB B (Fin m))
    (hkl : k + l = m) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) {η : adTensorialForms G P IB IG k}
    (hη : η ≠ 0) :
    ∃ η' : adTensorialForms G P IB IG l, integralTopForm o
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B ℝ q) hkl
        (adPairing κ hκ η η') : RoughForm IB B ℝ m) ≠ 0 := by
  -- The form `η` takes a nonzero value `w` somewhere, and `κ(w, z) ≠ 0` for some `z`.
  obtain ⟨x, v, hxv⟩ :
      ∃ x v, (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v ≠ 0 := by
    by_contra! h
    exact hη (Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext (h x))))
  obtain ⟨z, hz⟩ :
      ∃ z, κ ((η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v) z ≠ 0 := by
    by_contra! h
    exact hxv (hκ' _ h)
  -- A section `ξ` of `ad P` with `ξ(x) = z`, compactly supported on the base.
  obtain ⟨ξ, K, hK, hξx, hξK⟩ := exists_adTensorialForms_zero_apply_eq (IB := IB) (IG := IG) x z
  have hα : adPairing κ hκ η ξ ≠ 0 := by
    intro h0
    have h := adPairing_apply_mfderiv (κ := κ) (hκ := hκ) (η := η) (η' := ξ) x v
    rw [h0, SmoothForm.wedgeWith_apply_zero_right, hξx] at h
    exact hz h.symm
  have hαc : adPairing κ hκ η ξ ∈ compactlySupportedForms IB B (k + 0) := by
    rw [mem_compactlySupportedForms]
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun b hb ↦ ?_)
      hK.isClosed)
    by_contra hbK
    exact hb (adPairing_val_eq_zero fun y hy ↦ .inr (ContinuousAlternatingMap.ext fun v ↦ by
      rw [Subsingleton.elim v 0, hξK y (hy ▸ hbK), zero_apply]))
  obtain ⟨c, hc⟩ := SmoothForm.exists_integralTopForm_wedge_ne_zero o hkl hαc hα
  exact ⟨baseFormSMul c ξ, by rwa [adPairing_baseFormSMul]⟩

/-- **Every nonzero section of the adjoint bundle pairs nontrivially with a tensorial top form**:
over an oriented manifold `B` of positive dimension `m`, for a symmetric nondegenerate invariant
`κ` and a section `ξ ≠ 0` of `ad P`, some tensorial `m`-form `c` has `∫_B κ(c, ξ) ≠ 0`. This is
`TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_ne_zero` with the section in the right
slot. -/
theorem exists_integralTopForm_adPairing_zero_right_ne_zero [FiniteDimensional ℝ EB] [T2Space B]
    [SigmaCompactSpace B] {m : ℕ} [NeZero m] (o : Manifold.Orientation IB B (Fin m))
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ≠ 0) :
    ∃ c : adTensorialForms G P IB IG m, integralTopForm o (adPairing κ hκ c ξ).val ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_integralTopForm_adPairing_ne_zero (hκ := hκ) o (zero_add m) hκ' hξ
  refine ⟨c, ?_⟩
  rw [adPairing_swap_zero hκs] at hc
  simpa only [Nat.add_zero, LinearEquiv.cast_apply, cast_cast, cast_eq] using hc

/-- **Positivity of the `L²` pairing of sections**: for a positive definite `Ad`-invariant `κ` and a
volume form `vol` on a closed manifold of dimension `n + 1`, positive on the positively oriented
bases, a section `ξ` of the adjoint bundle with `∫_B κ(vol ξ, ξ) = ∫_B κ(ξ, ξ) vol = 0`
vanishes. -/
theorem eq_zero_of_integralTopFormₗ_adPairing_baseFormSMul_self_eq_zero
    [FiniteDimensional ℝ EB] [CompactSpace B] {n : ℕ} (hκpos : ∀ a, a ≠ 0 → 0 < κ a a)
    (o : Manifold.Orientation IB B (Fin (n + 1)))
    {vol : SmoothForm IB B ℝ (n + 1)}
    (hvol : ∀ b (c : Module.Basis (Fin (n + 1)) ℝ (TangentSpace IB b)),
      c.orientation = o.orientationAt b → 0 < vol.val b c)
    {ξ : adTensorialForms G P IB IG 0}
    (hint : SmoothForm.integralTopFormₗ o (adPairing κ hκ (baseFormSMul vol ξ) ξ) = 0) :
    ξ = 0 := by
  have hB : Module.finrank ℝ EB = n + 1 := by simpa using o.card_eq.symm
  by_contra hne
  -- The section takes a nonzero value `ξ(x₀)` at some point `x₀` of the total space.
  obtain ⟨x₀, hx₀⟩ :
      ∃ x, (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 ≠ 0 := by
    by_contra! h0
    exact hne (adTensorialForms_ext fun x v ↦ by rw [Subsingleton.elim v 0, h0]; simp)
  have hκnn (z : EG) : 0 ≤ κ z z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · exact (hκpos z hz).le
  rw [SmoothForm.integralTopFormₗ_apply] at hint
  -- `κ(vol ξ ∧ ξ)_B = κ(ξ, ξ) vol` is a nonnegative top form, positive over `x₀`.
  refine (integralTopForm_pos o ((adPairing κ hκ (baseFormSMul vol ξ) ξ).isSmoothForm.of_le
    (by simp)) (isClosed_tsupport _).isCompact (fun b c hc ↦ ?_) ?_).ne' hint
  · obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
    rw [adPairing_baseFormSMul_left_apply]
    exact mul_nonneg (hvol _ c hc).le (hκnn _)
  · let c : Module.Basis (Fin (n + 1)) ℝ (TangentSpace IB (proj G P x₀)) :=
      Module.Basis.adjustToOrientation (R := ℝ) (M := EB) (Module.finBasisOfFinrankEq ℝ EB hB)
        (o.orientationAt (proj G P x₀))
    have hc : c.orientation = o.orientationAt (proj G P x₀) :=
      Module.Basis.orientation_adjustToOrientation (R := ℝ) (M := EB) _ _
    refine ⟨proj G P x₀, c, hc, ?_⟩
    rw [adPairing_baseFormSMul_left_apply]
    exact mul_pos (hvol _ c hc) (hκpos _ hx₀)

end TauCeti.PrincipalBundle
