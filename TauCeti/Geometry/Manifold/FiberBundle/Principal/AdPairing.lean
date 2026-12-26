/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm
public import TauCeti.Geometry.Manifold.FiberBundle.Submersion

/-!
# Invariant pairings of tensorial forms

Let `P → B` be a smooth principal `G`-bundle with Lie algebra `𝔤`, and let
`κ : 𝔤 × 𝔤 → ℝ` be a bilinear form invariant under the adjoint action,
`κ(Ad_g u, Ad_g v) = κ(u, v)`, such as an `Ad`-invariant inner product of a compact group. The
tensorial forms of type `Ad` on the total space (`TauCeti.PrincipalBundle.IsAdTensorialForm`)
correspond to the forms on `B` with values in the adjoint bundle `ad P`, and `κ` pairs them to real
forms on `B`.
This file constructs that pairing without building `ad P`: for tensorial forms `η` and `η'` of
degrees `k` and `l`, the real `(k + l)`-form `κ(η ∧ η')` on the total space
(`TauCeti.SmoothForm.wedgeWith`) is basic for the bundle projection `π`
(`TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic_wedgeWith`). It vanishes on vertical vectors,
because each factor does, and it is invariant under the right action, because
`R_g^* η = Ad(g⁻¹) ∘ η`, `R_g^* η' = Ad(g⁻¹) ∘ η'` and `κ` is invariant. So it is the pullback
`π^* κ(η ∧ η')_B` of exactly one smooth form on the base
(`TauCeti.PrincipalBundle.adPairing`, `TauCeti.PrincipalBundle.eq_adPairing_iff`), and the
pairing is bilinear.

The gauge group acts on tensorial forms by pullback along the automorphisms
`Φ_u : x ↦ x · u(x)` (`TauCeti.PrincipalBundle.gaugePullback u`). The pairing is gauge invariant,
`κ(Φ_u^* η ∧ Φ_u^* η')_B = κ(η ∧ η')_B`
(`TauCeti.PrincipalBundle.adPairing_gaugePullback`): pulled back to the total space the left side
is `Φ_u^* π^* κ(η ∧ η')_B = (π ∘ Φ_u)^* κ(η ∧ η')_B`, and `π ∘ Φ_u = π`.

For a symmetric `κ` and one-forms the pairing is antisymmetric
(`TauCeti.PrincipalBundle.adPairing_swap`); integrated over a closed oriented surface it is the
Atiyah–Bott form of the space of connections of `P`. A section of `ad P` commutes with every
tensorial form under the pairing (`TauCeti.PrincipalBundle.adPairing_swap_zero`).

## Main definitions

* `TauCeti.PrincipalBundle.adPairing κ hκ`: the bilinear pairing `(η, η') ↦ κ(η ∧ η')_B` of
  tensorial forms into forms on the base.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic_wedgeWith`: the pairing of two tensorial forms
  by an invariant bilinear form is basic for the bundle projection.
* `TauCeti.PrincipalBundle.eq_adPairing_iff`: `κ(η ∧ η')_B` is the unique form on the base pulling
  back to `κ(η ∧ η')`.
* `TauCeti.PrincipalBundle.adPairing_gaugePullback`: the pairing is gauge invariant.
* `TauCeti.PrincipalBundle.adPairing_eq_wedgeWith_adTensorialFormsEquiv`: for a commutative
  structure group, the pairing is the paired wedge of the `𝔤`-valued forms on the base.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms of type `Ad` as forms with values in the adjoint bundle).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the invariant pairing of `ad P`-valued forms).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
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
  {k l : ℕ} {κ : EG →L[ℝ] EG →L[ℝ] ℝ}

/-! ### Invariant pairings of tensorial forms are basic -/

namespace IsAdTensorialForm

variable {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}
  {η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG l}

/-- **Paired wedges of tensorial forms are horizontal.** For any bilinear map `μ` on the Lie
algebra, `μ(η ∧ η')` vanishes as soon as one of its arguments is vertical: in every term of the
wedge that argument is an argument of `η` or of `η'`. -/
theorem wedgeWith_apply_eq_zero_of_mfderiv_proj_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : EG →L[ℝ] EG →L[ℝ] F) (hη : IsAdTensorialForm η)
    (hη' : IsAdTensorialForm η') {x : ManifoldTotalSpace G P}
    (v : Fin (k + l) → TangentSpace (IB.prod IG) x) {j : Fin (k + l)}
    (hj : mfderiv (IB.prod IG) IB (proj G P) x (v j) = 0) :
    (SmoothForm.wedgeWith μ η η').val x v = 0 := by
  rw [SmoothForm.wedgeWith_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ : (∃ i, σ (Fin.castAdd l i) = j) ∨ (∃ i, σ (Fin.natAdd k i) = j) := by
    induction h : σ.symm j using Fin.addCases with
    | left i => exact .inl ⟨i, by rw [← h, Equiv.apply_symm_apply]⟩
    | right i => exact .inr ⟨i, by rw [← h, Equiv.apply_symm_apply]⟩
  · rw [hη.apply_eq_zero_of_mfderiv_proj_eq_zero _ (j := i) (by rwa [hi])]
    simp
  · rw [hη'.apply_eq_zero_of_mfderiv_proj_eq_zero _ (j := i) (by rwa [hi]), map_zero, smul_zero]

/-- **Invariant pairings of tensorial forms are basic.** For a bilinear form `κ` on the Lie algebra
invariant under the adjoint action, the real form `κ(η ∧ η')` of two tensorial forms of type `Ad` is
basic for the bundle projection: it vanishes on vertical vectors and is invariant under the right
action. -/
theorem isBasic_wedgeWith
    (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
    (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η') :
    RoughForm.IsBasic (V := ℝ) IB (proj G P) (SmoothForm.wedgeWith κ η η').val := by
  refine isBasic_proj_of_mpullback_eq
    (fun _ v _ hj ↦ wedgeWith_apply_eq_zero_of_mfderiv_proj_eq_zero κ hη hη' v hj) fun g ↦ ?_
  -- Right translation by `g` transforms both factors by `Ad(g⁻¹)`, which `κ` does not see.
  refine funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply, SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
  simp only [hη.apply_mfderiv_op_smul, hη'.apply_mfderiv_op_smul, hκ]

end IsAdTensorialForm

/-! ### The pairing on the base -/

section Pairing

variable [IB.Boundaryless] [IG.Boundaryless]

/-- The form `κ(η ∧ η')_B` on the base of two tensorial forms: the descent of the basic form
`κ(η ∧ η')` along the bundle projection. -/
private def adPairingForm
    (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
    (η : adTensorialForms G P IB IG k) (η' : adTensorialForms G P IB IG l) :
    SmoothForm IB B ℝ (k + l) :=
  SmoothForm.descendedForm (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG)
    (ManifoldTotalSpace.proj_surjective G P) (SmoothForm.wedgeWith κ (η : SmoothForm _ _ EG k) η')
    ((mem_adTensorialForms.1 η.property).isBasic_wedgeWith hκ (mem_adTensorialForms.1 η'.property))

private theorem eq_adPairingForm_iff
    {hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v}
    {η : adTensorialForms G P IB IG k} {η' : adTensorialForms G P IB IG l}
    {β : SmoothForm IB B ℝ (k + l)} :
    β = adPairingForm hκ η η' ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) β =
        SmoothForm.wedgeWith κ (η : SmoothForm _ _ EG k) η' :=
  SmoothForm.eq_descendedForm_iff

variable (κ) in
/-- The **invariant pairing of tensorial forms**, `(η, η') ↦ κ(η ∧ η')_B`, for a bilinear form `κ`
on the Lie algebra invariant under the adjoint action: the unique form on the base whose pullback
along the bundle projection is `κ(η ∧ η')` (`TauCeti.PrincipalBundle.eq_adPairing_iff`). Reading
tensorial forms as forms with values in the adjoint bundle `ad P`, it is the wedge product paired by
the fibrewise bilinear pairing that `κ` induces on `ad P`. -/
def adPairing
    (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v) :
    adTensorialForms G P IB IG k →ₗ[ℝ] adTensorialForms G P IB IG l →ₗ[ℝ]
      SmoothForm IB B ℝ (k + l) :=
  LinearMap.mk₂ ℝ (adPairingForm hκ)
    (fun η₁ η₂ η' ↦ (eq_adPairingForm_iff.2 (by
      rw [map_add, (eq_adPairingForm_iff.1 rfl), (eq_adPairingForm_iff.1 rfl),
        Submodule.coe_add, map_add, LinearMap.add_apply])).symm)
    (fun c η η' ↦ (eq_adPairingForm_iff.2 (by
      rw [map_smul, (eq_adPairingForm_iff.1 rfl), Submodule.coe_smul, map_smul,
        LinearMap.smul_apply])).symm)
    (fun η η'₁ η'₂ ↦ (eq_adPairingForm_iff.2 (by
      rw [map_add, (eq_adPairingForm_iff.1 rfl), (eq_adPairingForm_iff.1 rfl),
        Submodule.coe_add, map_add])).symm)
    (fun c η η' ↦ (eq_adPairingForm_iff.2 (by
      rw [map_smul, (eq_adPairingForm_iff.1 rfl), Submodule.coe_smul, map_smul])).symm)

variable {hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v}
  {η : adTensorialForms G P IB IG k} {η' : adTensorialForms G P IB IG l}

/-- The bundled pairing evaluates to the descended form `adPairingForm`. -/
private theorem adPairing_apply : adPairing κ hκ η η' = adPairingForm hκ η η' :=
  LinearMap.mk₂_apply ..

/-- **The characterization of the pairing**: `κ(η ∧ η')_B` is the unique form on the base whose
pullback along the bundle projection is `κ(η ∧ η')`. -/
theorem eq_adPairing_iff {β : SmoothForm IB B ℝ (k + l)} :
    β = adPairing κ hκ η η' ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) β =
        SmoothForm.wedgeWith κ (η : SmoothForm _ _ EG k) η' := by
  rw [adPairing_apply]
  exact eq_adPairingForm_iff

/-- The pullback of the pairing `κ(η ∧ η')_B` along the bundle projection is `κ(η ∧ η')`. -/
@[simp]
theorem mpullback_proj_adPairing :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (adPairing κ hκ η η') =
      SmoothForm.wedgeWith κ (η : SmoothForm _ _ EG k) η' :=
  eq_adPairing_iff.1 rfl

/-- The pairing evaluates on images under the derivative of the projection as `κ(η ∧ η')`. -/
theorem adPairing_apply_mfderiv (x : ManifoldTotalSpace G P)
    (v : Fin (k + l) → TangentSpace (IB.prod IG) x) :
    (adPairing κ hκ η η').val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) =
      (SmoothForm.wedgeWith κ (η : SmoothForm _ _ EG k) η').val x v := by
  rw [adPairing_apply, adPairingForm]
  exact SmoothForm.descendedForm_apply_mfderiv x v

/-- The pairing `κ(η ∧ η')_B` vanishes at a base point `b` if at every point over `b` one of the
tensorial forms `η`, `η'` vanishes. -/
theorem adPairing_val_eq_zero {b : B}
    (h : ∀ x, proj G P x = b →
      (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x = 0 ∨
        (η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG l).val x = 0) :
    (adPairing κ hκ η η').val b = 0 := by
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  -- Every family of tangent vectors at the base point lifts along the derivative of `π`.
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  choose v hv using fun i ↦
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) x (w i)
  rw [show w = fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i) from funext fun i ↦ (hv i).symm,
    adPairing_apply_mfderiv, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', zero_apply]
  obtain h | h := h x rfl
  · rw [h, ContinuousAlternatingMap.pairedWedge_zero_left, zero_apply]
  · rw [h, ContinuousAlternatingMap.pairedWedge_zero_right, zero_apply]

/-- The pairing of two sections `ξ`, `ξ'` of the adjoint bundle is the function
`κ(ξ, ξ')_B` on the base, taking the value `κ(ξ(x), ξ'(x))` at `π x`. -/
theorem adPairing_apply_zero_zero (ξ ξ' : adTensorialForms G P IB IG 0)
    (x : ManifoldTotalSpace G P) (w : Fin (0 + 0) → TangentSpace IB (proj G P x)) :
    (adPairing κ hκ ξ ξ').val (proj G P x) w =
      κ ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
        ((ξ' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
  -- There are no tangent vectors to evaluate on (`Fin (0 + 0)` is `Fin 0`), so `w` is the image
  -- of the empty family.
  rw [show w = fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x
    ((0 : Fin (0 + 0) → TangentSpace (IB.prod IG) x) i) from funext fun i ↦ Fin.elim0 i]
  exact (adPairing_apply_mfderiv x 0).trans (SmoothForm.wedgeWith_apply_zero_right _ _ _ x 0)

/-- For a symmetric `κ`, the pairing of two tensorial one-forms is antisymmetric. -/
theorem adPairing_swap (hκs : ∀ u v, κ u v = κ v u) (η η' : adTensorialForms G P IB IG 1) :
    adPairing κ hκ η' η = -adPairing κ hκ η η' := by
  refine (eq_adPairing_iff.2 ?_).symm
  rw [map_neg, mpullback_proj_adPairing, SmoothForm.wedgeWith_comm_one_one κ hκs, neg_neg]

/-- For a symmetric `κ`, a section `ξ` of the adjoint bundle may be moved past any tensorial form
`η` in the pairing: `κ(ξ ∧ η)_B = κ(η ∧ ξ)_B`, up to the identification of the degrees
`0 + k = k`. -/
theorem adPairing_swap_zero (hκs : ∀ u v, κ u v = κ v u) (ξ : adTensorialForms G P IB IG 0)
    (η : adTensorialForms G P IB IG k) :
    adPairing κ hκ ξ η =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B ℝ q) (Nat.zero_add k).symm
        (adPairing κ hκ η ξ) := by
  refine (eq_adPairing_iff.2 ?_).symm
  -- Naming `η` and `ξ` fixes the degree `k + 0` of the lemma, so that `rw` can match it against
  -- the degree `k` of the goal.
  rw [SmoothForm.mpullback_cast, mpullback_proj_adPairing (η := η) (η' := ξ)]
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [SmoothForm.cast_apply, SmoothForm.wedgeWith_comm κ hκs _ _ x v, zero_mul, pow_zero,
    one_smul]

/-- **For a commutative structure group the pairing is the wedge of the forms on the base**:
`κ(η ∧ η')_B = κ(a ∧ a')` for the `𝔤`-valued forms `a`, `a'` on the base to which `η`, `η'`
descend (`TauCeti.PrincipalBundle.adTensorialFormsEquiv`). -/
theorem adPairing_eq_wedgeWith_adTensorialFormsEquiv [IsMulCommutative G] :
    adPairing κ hκ η η' =
      SmoothForm.wedgeWith κ (adTensorialFormsEquiv G P IB IG k η)
        (adTensorialFormsEquiv G P IB IG l η') :=
  (eq_adPairing_iff.2 (by
    rw [SmoothForm.mpullback_wedgeWith, mpullback_proj_adTensorialFormsEquiv,
      mpullback_proj_adTensorialFormsEquiv])).symm

end Pairing

/-! ### Gauge invariance -/

/-- **The invariant pairing is gauge invariant**: `κ(Φ_u^* η ∧ Φ_u^* η')_B = κ(η ∧ η')_B`. Pulled
back to the total space, the left side is `Φ_u^* κ(η ∧ η')`, the pullback of `κ(η ∧ η')_B` along
`π ∘ Φ_u = π`. -/
theorem adPairing_gaugePullback [IB.Boundaryless] [IG.Boundaryless]
    {hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v}
    (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG k)
    (η' : adTensorialForms G P IB IG l) :
    adPairing κ hκ (gaugePullback u η) (gaugePullback u η') = adPairing κ hκ η η' := by
  refine (eq_adPairing_iff.2 ?_).symm
  rw [coe_gaugePullback, coe_gaugePullback, ← SmoothForm.mpullback_wedgeWith,
    ← mpullback_proj_adPairing (hκ := hκ), SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext (proj_gaugeMap _)).symm _

end TauCeti.PrincipalBundle
