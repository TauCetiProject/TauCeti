/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Invertible
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# The automorphy line bundle

Let `Γ ≤ PSL(2, ℝ)` be discrete, let `Γ' ≤ SL(2, ℝ)` have image `Γ`, and let `k` be even or
`-1 ∉ Γ'`, so that the ineffective stabilizer acts trivially. This file constructs the weight-`k`
automorphy line bundle on the compactified quotient `X(Γ)`
(`Subgroup.CompactifiedQuotient.automorphyBundleCore`), a holomorphic line bundle whose sheaf of
holomorphic sections is the automorphy sheaf of local weight-`k` automorphic forms
(`Subgroup.CompactifiedQuotient.automorphyBundleSheafIso`). When `-1 ∈ Γ'` and `k` is odd the
automorphy sheaf is zero, and no line bundle is attached to it.

The bundle is glued from local frames of the automorphy sheaf. About each point `x` of `X(Γ)` a
local frame `automorphyFrameAt hΓ hk x` over an open set `automorphyFrameDomain hΓ hk x` is chosen
(`Subgroup.CompactifiedQuotient.exists_isAutomorphyFrame`): one of the frames of the invertibility
proof, the automorphic extension of `(τ - conj z) ^ (-k) * u ^ r` in the disc coordinate `u` near
the orbit of `z ∈ ℍ`, and of `denom s τ ^ (-k) * q₂ ^ r` in the width parameter `q₂` near a cusp,
so that sections have order `1 / 2` plus the order of their coefficient at an irregular cusp in odd
weight. Write `π τ` for the image of `τ ∈ ℍ` in `X(Γ)`. The fibres of a vector bundle core are `ℂ`
by definition, and `show ℂ from v` reads a vector `v` of a fibre as a complex number.

* **Coefficients.** On the preimage of `U ⊓ automorphyFrameDomain hΓ hk y`, a local section `G`
  over `U` is a unique holomorphic function `automorphyCoeff hΓ hk hG y` times the frame at `y`.
* **Transitions.** On the overlap of the domains of the frames at `x` and `y`, the frame at `x` is
  the frame at `y` times the holomorphic function `automorphyTransition hΓ hk x y`, the coefficient
  of the frame at `x` in the frame at `y`. By uniqueness of coefficients the transitions satisfy
  the cocycle law `automorphyTransition y z * automorphyTransition x y = automorphyTransition x z`
  on triple overlaps.
* **The bundle.** `automorphyBundleCore hΓ hk` is the vector bundle core indexed by the points of
  `X(Γ)` whose chart at `x` has as base set the domain of the frame at `x`, with coordinate changes
  the multiplications by the transitions. It is holomorphic. A vector `v` of the fibre over `z`
  stands for `v` times the frame at `z`.
* **Sections.** A holomorphic section `s` over `U` gives the local automorphic form
  `τ ↦ s (π τ) * automorphyFrameAt hΓ hk (π τ) τ`, and every local automorphic form over `U` comes
  from exactly one holomorphic section, whose value at `y` is the coefficient at `y` of the form in
  the frame at `y` (`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv`).

## Main definitions

* `Subgroup.CompactifiedQuotient.automorphyTransition`: the transition functions.
* `Subgroup.CompactifiedQuotient.automorphyBundleCore`: the automorphy line bundle.
* `Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv`: its holomorphic sections over an
  open set are the local automorphic forms over the open set.
* `Subgroup.CompactifiedQuotient.automorphyBundleSheafIso`: its sheaf of holomorphic sections is
  the automorphy sheaf.

## Main results

* `Subgroup.CompactifiedQuotient.automorphyTransition_mul_automorphyTransition`: the cocycle law of
  the transition functions.
* `Subgroup.CompactifiedQuotient.automorphyBundleCore.isContMDiff`: the automorphy line bundle is
  holomorphic.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §§3.1–3.6, with the corrected irregular-cusp order convention
  of the errata to pp. 74–75.
-/

public noncomputable section

open Bundle CategoryTheory Filter MulAction Opposite Set TopologicalSpace Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups
open TauCeti (extendSectionByZero holomorphicBundleSections holomorphicSectionSheaf)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] {Γ' : _root_.Subgroup SL(2, ℝ)} {k : ℤ}

/-! ### Coefficients in a local frame -/

namespace IsAutomorphyFrame

variable {U V : Opens Γ.CompactifiedQuotient} {F G : ℍ → ℂ}

/-- The coefficient of a local section `G` over an open `V ⊆ U` in a local frame `F` over `U`: a
function on the compactified quotient, holomorphic on `V`, whose product with `F` is `G` on the
preimage of `V`. Its values on `V` are unique
(`Subgroup.CompactifiedQuotient.IsAutomorphyFrame.eqOn_of_mul_eq`). -/
def coeff (hF : IsAutomorphyFrame Γ' k U F) (hVU : V ≤ U)
    (hG : IsAutomorphySection Γ' k (V : Set Γ.CompactifiedQuotient) G) :
    Γ.CompactifiedQuotient → ℂ :=
  (hF.exists_eq_mul V hVU G hG).choose

/-- The coefficient of a local section in a local frame is holomorphic on the domain of the
section. -/
theorem mdifferentiableAt_coeff (hF : IsAutomorphyFrame Γ' k U F) (hVU : V ≤ U)
    (hG : IsAutomorphySection Γ' k (V : Set Γ.CompactifiedQuotient) G)
    {y : Γ.CompactifiedQuotient} (hy : y ∈ V) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (hF.coeff hVU hG) y :=
  (hF.exists_eq_mul V hVU G hG).choose_spec.1 y hy

/-- On the preimage of its domain, a local section is its coefficient times the local frame. -/
theorem eq_coeff_mul (hF : IsAutomorphyFrame Γ' k U F) (hVU : V ≤ U)
    (hG : IsAutomorphySection Γ' k (V : Set Γ.CompactifiedQuotient) G) {τ : ℍ}
    (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ V) :
    G τ = hF.coeff hVU hG (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) * F τ :=
  (hF.exists_eq_mul V hVU G hG).choose_spec.2 τ hτ

end IsAutomorphyFrame

/-! ### The chosen local frames -/

variable (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ)
  (hk : -1 ∈ Γ' → Even k)

/-- The domain of the local frame of the automorphy sheaf chosen about `x`
(`Subgroup.CompactifiedQuotient.exists_isAutomorphyFrame`), an open neighbourhood of `x`. -/
def automorphyFrameDomain (x : Γ.CompactifiedQuotient) : Opens Γ.CompactifiedQuotient :=
  (exists_isAutomorphyFrame hΓ hk x).choose

/-- The local frame of the automorphy sheaf chosen about `x`, a local frame over
`Subgroup.CompactifiedQuotient.automorphyFrameDomain hΓ hk x`. -/
def automorphyFrameAt (x : Γ.CompactifiedQuotient) : ℍ → ℂ :=
  (exists_isAutomorphyFrame hΓ hk x).choose_spec.choose

/-- The domain of the local frame chosen about `x` contains `x`. -/
theorem mem_automorphyFrameDomain (x : Γ.CompactifiedQuotient) :
    x ∈ automorphyFrameDomain hΓ hk x :=
  (exists_isAutomorphyFrame hΓ hk x).choose_spec.choose_spec.1

/-- The local frame chosen about `x` is a local frame over its domain. -/
theorem isAutomorphyFrame_automorphyFrameAt (x : Γ.CompactifiedQuotient) :
    IsAutomorphyFrame Γ' k (automorphyFrameDomain hΓ hk x) (automorphyFrameAt hΓ hk x) :=
  (exists_isAutomorphyFrame hΓ hk x).choose_spec.choose_spec.2

variable {U : Opens Γ.CompactifiedQuotient} {G : ℍ → ℂ}

/-- The coefficient of a local section `G` over `U` in the local frame chosen about `y`, on the
overlap of `U` with the domain of that frame. -/
def automorphyCoeff (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    (y : Γ.CompactifiedQuotient) : Γ.CompactifiedQuotient → ℂ :=
  (isAutomorphyFrame_automorphyFrameAt hΓ hk y).coeff inf_le_right
    (hG.indicator hΓ.le (U ⊓ automorphyFrameDomain hΓ hk y).isOpen inter_subset_left)

/-- The coefficient of a local section in the frame chosen about `y` is holomorphic on the overlap
of its domain with the domain of the frame. -/
theorem mdifferentiableAt_automorphyCoeff
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {y p : Γ.CompactifiedQuotient} (hpU : p ∈ U) (hpy : p ∈ automorphyFrameDomain hΓ hk y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (automorphyCoeff hΓ hk hG y) p :=
  IsAutomorphyFrame.mdifferentiableAt_coeff _ _ _ ⟨hpU, hpy⟩

/-- On the overlap of its domain with the domain of the frame chosen about `y`, a local section is
its coefficient times that frame. -/
theorem eq_automorphyCoeff_mul
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {y : Γ.CompactifiedQuotient} {τ : ℍ} (hτU : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U)
    (hτy : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ automorphyFrameDomain hΓ hk y) :
    G τ = automorphyCoeff hΓ hk hG y (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) *
      automorphyFrameAt hΓ hk y τ := by
  have h := IsAutomorphyFrame.eq_coeff_mul (isAutomorphyFrame_automorphyFrameAt hΓ hk y)
    inf_le_right
    (hG.indicator hΓ.le (U ⊓ automorphyFrameDomain hΓ hk y).isOpen inter_subset_left)
    (τ := τ) ⟨hτU, hτy⟩
  rwa [indicator_of_mem (show τ ∈ (fun σ : ℍ ↦ ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ)) ⁻¹'
    ((U ⊓ automorphyFrameDomain hΓ hk y : Opens Γ.CompactifiedQuotient) :
      Set Γ.CompactifiedQuotient) from ⟨hτU, hτy⟩)] at h

/-- **Uniqueness of coefficients.** A function continuous on an open `W` inside the overlap, whose
product with the frame chosen about `y` is the local section `G` on the preimage of `W`, is the
coefficient of `G` on `W`. -/
theorem eqOn_automorphyCoeff
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {y : Γ.CompactifiedQuotient} {W : Opens Γ.CompactifiedQuotient} (hWU : W ≤ U)
    (hWy : W ≤ automorphyFrameDomain hΓ hk y) {c : Γ.CompactifiedQuotient → ℂ}
    (hc : ∀ p ∈ W, ContinuousAt c p)
    (h : ∀ τ : ℍ, ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ W →
      G τ = c (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) * automorphyFrameAt hΓ hk y τ) :
    EqOn (automorphyCoeff hΓ hk hG y) c W :=
  (isAutomorphyFrame_automorphyFrameAt hΓ hk y).eqOn_of_mul_eq hWy
    (fun _ hp ↦ (mdifferentiableAt_automorphyCoeff hΓ hk hG (hWU hp) (hWy hp)).continuousAt) hc
    fun τ hτ ↦ (eq_automorphyCoeff_mul hΓ hk hG (hWU hτ) (hWy hτ)).symm.trans (h τ hτ)

/-! ### The transition functions -/

/-- **The transition functions of the automorphy line bundle.** On the overlap of the domains of
the frames chosen about `x` and `y`, `automorphyTransition hΓ hk x y` is the coefficient of the
frame at `x` in the frame at `y`, a holomorphic function. -/
def automorphyTransition (x y : Γ.CompactifiedQuotient) : Γ.CompactifiedQuotient → ℂ :=
  automorphyCoeff hΓ hk (isAutomorphyFrame_automorphyFrameAt hΓ hk x).isAutomorphySection y

/-- On the overlap of their domains, the frame chosen about `x` is the frame chosen about `y` times
the transition function. -/
theorem automorphyFrameAt_eq_automorphyTransition_mul {x y : Γ.CompactifiedQuotient} {τ : ℍ}
    (hx : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ automorphyFrameDomain hΓ hk x)
    (hy : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ automorphyFrameDomain hΓ hk y) :
    automorphyFrameAt hΓ hk x τ = automorphyTransition hΓ hk x y
      (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) * automorphyFrameAt hΓ hk y τ :=
  eq_automorphyCoeff_mul hΓ hk _ hx hy

/-- The transition functions are holomorphic on the overlaps. -/
theorem mdifferentiableAt_automorphyTransition {x y p : Γ.CompactifiedQuotient}
    (hx : p ∈ automorphyFrameDomain hΓ hk x) (hy : p ∈ automorphyFrameDomain hΓ hk y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (automorphyTransition hΓ hk x y) p :=
  mdifferentiableAt_automorphyCoeff hΓ hk _ hx hy

/-- The transition functions are analytic on the overlaps. -/
theorem contMDiffOn_automorphyTransition (x y : Γ.CompactifiedQuotient) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (automorphyTransition hΓ hk x y)
      (automorphyFrameDomain hΓ hk x ∩ automorphyFrameDomain hΓ hk y) :=
  MDifferentiableOn.contMDiffOn (fun _ hp ↦
    (mdifferentiableAt_automorphyTransition hΓ hk hp.1 hp.2).mdifferentiableWithinAt)
    ((automorphyFrameDomain hΓ hk x).isOpen.inter (automorphyFrameDomain hΓ hk y).isOpen)

/-- The transition function from a chart to itself is `1`. -/
theorem automorphyTransition_self {x p : Γ.CompactifiedQuotient}
    (hp : p ∈ automorphyFrameDomain hΓ hk x) : automorphyTransition hΓ hk x x p = 1 :=
  eqOn_automorphyCoeff hΓ hk _ le_rfl le_rfl (c := 1) (fun _ _ ↦ continuousAt_const)
    (fun _ _ ↦ (one_mul _).symm) hp

/-- **The cocycle law.** On the triple overlap of the domains of the frames chosen about `x`, `y`
and `z`, the transition from `x` to `z` is the transition from `x` to `y` followed by the
transition from `y` to `z`. -/
theorem automorphyTransition_mul_automorphyTransition {x y z p : Γ.CompactifiedQuotient}
    (hx : p ∈ automorphyFrameDomain hΓ hk x) (hy : p ∈ automorphyFrameDomain hΓ hk y)
    (hz : p ∈ automorphyFrameDomain hΓ hk z) :
    automorphyTransition hΓ hk y z p * automorphyTransition hΓ hk x y p =
      automorphyTransition hΓ hk x z p := by
  refine (eqOn_automorphyCoeff hΓ hk _ (W := automorphyFrameDomain hΓ hk x ⊓
    automorphyFrameDomain hΓ hk y ⊓ automorphyFrameDomain hΓ hk z)
    (inf_le_left.trans inf_le_left) inf_le_right
    (c := fun q ↦ automorphyTransition hΓ hk y z q * automorphyTransition hΓ hk x y q)
    (fun q hq ↦ (mdifferentiableAt_automorphyTransition hΓ hk hq.1.2 hq.2).continuousAt.mul
      (mdifferentiableAt_automorphyTransition hΓ hk hq.1.1 hq.1.2).continuousAt)
    (fun τ hτ ↦ ?_) ⟨⟨hx, hy⟩, hz⟩).symm
  rw [automorphyFrameAt_eq_automorphyTransition_mul hΓ hk hτ.1.1 hτ.1.2,
    automorphyFrameAt_eq_automorphyTransition_mul hΓ hk hτ.1.2 hτ.2]
  ring

/-! ### The line bundle -/

/-- **The weight-`k` automorphy line bundle** on the compactified quotient, as a vector bundle core
indexed by the points of `X(Γ)`. Its chart at `x` has as base set the domain of the frame chosen
about `x`, and a vector `v` of the fibre over `z` stands for `v` times the frame chosen about `z`,
so that the coordinate change from the chart at `x` to the chart at `y` is multiplication by
`automorphyTransition hΓ hk x y`. -/
def automorphyBundleCore :
    VectorBundleCore ℂ Γ.CompactifiedQuotient ℂ Γ.CompactifiedQuotient where
  baseSet x := automorphyFrameDomain hΓ hk x
  isOpen_baseSet x := (automorphyFrameDomain hΓ hk x).isOpen
  indexAt := id
  mem_baseSet_at := mem_automorphyFrameDomain hΓ hk
  coordChange x y p := automorphyTransition hΓ hk x y p • ContinuousLinearMap.id ℂ ℂ
  coordChange_self x p hp v := by
    simp only [ContinuousLinearMap.id_apply, automorphyTransition_self hΓ hk hp, one_smul]
  continuousOn_coordChange x y :=
    (contMDiffOn_automorphyTransition hΓ hk x y).continuousOn.smul continuousOn_const
  coordChange_comp x y z p hp v := by
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [automorphyTransition_mul_automorphyTransition hΓ hk hp.1.1 hp.1.2 hp.2]

/-- **The automorphy line bundle is holomorphic**: its coordinate changes are analytic. -/
instance automorphyBundleCore.isContMDiff :
    (automorphyBundleCore hΓ hk).IsContMDiff 𝓘(ℂ) ω where
  contMDiffOn_coordChange x y :=
    (contMDiffOn_automorphyTransition hΓ hk x y).smul contMDiffOn_const

/-- In the chart at `x`, a vector `v` of the fibre over `z` reads as the transition from `z` to
`x` at `z` times `v`. -/
theorem automorphyBundleCore_trivializationAt_apply (x z : Γ.CompactifiedQuotient)
    (v : (automorphyBundleCore hΓ hk).Fiber z) :
    (trivializationAt ℂ (automorphyBundleCore hΓ hk).Fiber x ⟨z, v⟩).2 =
      automorphyTransition hΓ hk z x z * (show ℂ from v) :=
  (rfl)

/-! ### Holomorphic sections -/

/-- The reading in the chart at `x` of a holomorphic section over `U` is holomorphic on the overlap
of `U` with the base set of the chart. -/
private theorem mdifferentiableAt_reading
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {x p : Γ.CompactifiedQuotient} (hpU : p ∈ U) (hpx : p ∈ automorphyFrameDomain hΓ hk x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun z ↦ automorphyTransition hΓ hk z x z * (show ℂ from extendSectionByZero ⇑s z)) p := by
  have h := (TauCeti.contMDiffAt_mk_subtype_iff_extendSectionByZero ⇑s ⟨p, hpU⟩).1
    (TauCeti.holomorphicSectionSheaf.contMDiff s ⟨p, hpU⟩)
  rw [Trivialization.contMDiffAt_section_iff
    (trivializationAt ℂ (automorphyBundleCore hΓ hk).Fiber x) hpx] at h
  exact h.mdifferentiableAt (by simp)

/-- On the base set of the chart at `x`, the automorphic form of a section is its reading in that
chart times the frame chosen about `x`. -/
private theorem form_eq_mul (s : (z : U) → (automorphyBundleCore hΓ hk).Fiber z)
    {x : Γ.CompactifiedQuotient} {τ : ℍ}
    (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ automorphyFrameDomain hΓ hk x) :
    (show ℂ from extendSectionByZero s (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) *
        automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) τ =
      automorphyTransition hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) x
        (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) *
          (show ℂ from extendSectionByZero s (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) *
        automorphyFrameAt hΓ hk x τ := by
  rw [automorphyFrameAt_eq_automorphyTransition_mul hΓ hk (mem_automorphyFrameDomain hΓ hk _) hτ]
  ring

/-- The automorphic form of a holomorphic section over `U` is a local section of the automorphy
sheaf over `U`: near each point it is a holomorphic function times a frame. -/
private theorem isAutomorphySection_form
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U)) :
    IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) fun τ ↦
      (show ℂ from extendSectionByZero ⇑s (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) *
        automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) τ := by
  refine IsAutomorphySection.of_forall_exists hΓ.le (fun τ hτ ↦ by
    rw [TauCeti.extendSectionByZero_of_notMem (⇑s) hτ]
    exact zero_mul _) fun x hx ↦ ?_
  refine ⟨_, (U ⊓ automorphyFrameDomain hΓ hk x).isOpen.mem_nhds
    ⟨hx, mem_automorphyFrameDomain hΓ hk x⟩, _,
    ((isAutomorphyFrame_automorphyFrameAt hΓ hk x).isAutomorphySection.indicator hΓ.le
      (U ⊓ automorphyFrameDomain hΓ hk x).isOpen inter_subset_right).comp_mul hΓ.le
        (fun p hp ↦ mdifferentiableAt_reading hΓ hk s hp.1 hp.2), fun τ hτ ↦ ?_⟩
  rw [indicator_of_mem (show τ ∈ (fun σ : ℍ ↦ ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ)) ⁻¹'
    ((U ⊓ automorphyFrameDomain hΓ hk x : Opens Γ.CompactifiedQuotient) :
      Set Γ.CompactifiedQuotient) from hτ)]
  exact form_eq_mul hΓ hk (⇑s) hτ.2

/-- The coefficients of a local section in the frames chosen about two points differ by the
transition function. -/
theorem automorphyCoeff_eq_automorphyTransition_mul
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {z p : Γ.CompactifiedQuotient} (hzU : z ∈ U) (hzp : z ∈ automorphyFrameDomain hΓ hk p) :
    automorphyCoeff hΓ hk hG p z =
      automorphyTransition hΓ hk z p z * automorphyCoeff hΓ hk hG z z := by
  refine eqOn_automorphyCoeff hΓ hk hG
    (W := U ⊓ automorphyFrameDomain hΓ hk z ⊓ automorphyFrameDomain hΓ hk p)
    (inf_le_left.trans inf_le_left) inf_le_right
    (c := fun w ↦ automorphyTransition hΓ hk z p w * automorphyCoeff hΓ hk hG z w)
    (fun q hq ↦ (mdifferentiableAt_automorphyTransition hΓ hk hq.1.2 hq.2).continuousAt.mul
      (mdifferentiableAt_automorphyCoeff hΓ hk hG hq.1.1 hq.1.2).continuousAt)
    (fun τ hτ ↦ ?_) ⟨⟨hzU, mem_automorphyFrameDomain hΓ hk z⟩, hzp⟩
  rw [eq_automorphyCoeff_mul hΓ hk hG hτ.1.1 hτ.1.2,
    automorphyFrameAt_eq_automorphyTransition_mul hΓ hk hτ.1.2 hτ.2]
  ring

/-- The section of the automorphy line bundle whose value at each point of `U` is the coefficient
there of a local section in the frame chosen about the point is holomorphic: in the chart at `p` it
reads as the coefficient in the frame at `p`. -/
private theorem contMDiff_automorphyCoeff
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ)) ω fun y : U ↦
      TotalSpace.mk' ℂ (E := (automorphyBundleCore hΓ hk).Fiber) (y : Γ.CompactifiedQuotient)
        (automorphyCoeff hΓ hk hG y y) := by
  refine (TauCeti.holomorphicSectionSheaf.contMDiff_mk_iff_extendSection _).2 fun p ↦ ?_
  have hp : (p : Γ.CompactifiedQuotient) ∈ U ⊓ automorphyFrameDomain hΓ hk p :=
    ⟨p.property, mem_automorphyFrameDomain hΓ hk p⟩
  rw [Bundle.contMDiffAt_section_iff]
  refine ContMDiffAt.congr_of_eventuallyEq (f := automorphyCoeff hΓ hk hG p)
    ((TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2 ?_) ?_
  · filter_upwards [(U ⊓ automorphyFrameDomain hΓ hk p).isOpen.mem_nhds hp] with z hz
    exact mdifferentiableAt_automorphyCoeff hΓ hk hG hz.1 hz.2
  · filter_upwards [(U ⊓ automorphyFrameDomain hΓ hk p).isOpen.mem_nhds hp] with z hz
    rw [TauCeti.extendSectionByZero_of_mem (V := (automorphyBundleCore hΓ hk).Fiber)
      (fun y : U ↦ automorphyCoeff hΓ hk hG y y) hz.1]
    exact (automorphyCoeff_eq_automorphyTransition_mul hΓ hk hG hz.1 hz.2).symm

/-- The local automorphic form of a holomorphic section over `U`. -/
private def toAutomorphySection
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U)) :
    automorphySections Γ' k (U : Set Γ.CompactifiedQuotient) :=
  ⟨fun τ ↦ (show ℂ from extendSectionByZero ⇑s (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) *
      automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) τ,
    mem_automorphySections_iff.mpr (isAutomorphySection_form hΓ hk s)⟩

/-- Over a point of `U`, the local automorphic form of `s` is the value of `s` times the frame. -/
private theorem toAutomorphySection_apply_of_mem
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) :
    (toAutomorphySection hΓ hk s : ℍ → ℂ) τ =
      (show ℂ from s ⟨_, h⟩) *
        automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) τ :=
  congrArg (fun v : ℂ ↦ v * _) (TauCeti.extendSectionByZero_of_mem (⇑s) h)

/-- Off the preimage of `U`, the local automorphic form of a section over `U` vanishes. -/
private theorem toAutomorphySection_apply_of_notMem
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∉ U) :
    (toAutomorphySection hΓ hk s : ℍ → ℂ) τ = 0 :=
  (congrArg (fun v : ℂ ↦ v * _) (TauCeti.extendSectionByZero_of_notMem (⇑s) h)).trans
    (zero_mul _)

/-- The holomorphic section over `U` of a local automorphic form over `U`. -/
private def ofAutomorphySection (G : automorphySections Γ' k (U : Set Γ.CompactifiedQuotient)) :
    (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U) :=
  TauCeti.holomorphicSectionSheaf.ofContMDiff _
    (contMDiff_automorphyCoeff hΓ hk (mem_automorphySections_iff.mp G.property))

/-- The holomorphic section of `G` takes at `y` the coefficient of `G` in the frame about `y`. -/
private theorem ofAutomorphySection_apply
    (G : automorphySections Γ' k (U : Set Γ.CompactifiedQuotient)) (y : U) :
    ofAutomorphySection hΓ hk G y =
      automorphyCoeff hΓ hk (mem_automorphySections_iff.mp G.property) y y :=
  TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ y

variable (U) in
/-- **The holomorphic sections of the automorphy line bundle are the local automorphic forms.**
A holomorphic section `s` over an open set `U` gives the local weight-`k` automorphic form
`τ ↦ s (π τ) * automorphyFrameAt hΓ hk (π τ) τ` over `U`
(`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv_apply_of_mem`), and every local
automorphic form `G` over `U` comes from exactly one holomorphic section, whose value at `y` is the
coefficient of `G` at `y` in the frame chosen about `y`
(`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv_symm_apply`). -/
def automorphyBundleSectionsEquiv :
    (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U) ≃ₗ[ℂ]
      automorphySections Γ' k (U : Set Γ.CompactifiedQuotient) where
  toFun := toAutomorphySection hΓ hk
  map_add' s t := Subtype.ext <| funext fun τ ↦ by
    by_cases h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U
    · simp only [Submodule.coe_add, Pi.add_apply, toAutomorphySection_apply_of_mem hΓ hk _ h,
        TauCeti.holomorphicSectionSheaf.add_apply]
      exact add_mul (show ℂ from s ⟨_, h⟩) (show ℂ from t ⟨_, h⟩) _
    · simp only [Submodule.coe_add, Pi.add_apply, toAutomorphySection_apply_of_notMem hΓ hk _ h,
        add_zero]
  map_smul' c s := Subtype.ext <| funext fun τ ↦ by
    by_cases h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U
    · simp only [SetLike.val_smul, Pi.smul_apply, toAutomorphySection_apply_of_mem hΓ hk _ h,
        TauCeti.holomorphicSectionSheaf.smul_apply, RingHom.id_apply, smul_eq_mul]
      exact mul_assoc c (show ℂ from s ⟨_, h⟩) _
    · simp only [SetLike.val_smul, Pi.smul_apply, toAutomorphySection_apply_of_notMem hΓ hk _ h,
        RingHom.id_apply, smul_zero]
  invFun := ofAutomorphySection hΓ hk
  left_inv s := TauCeti.holomorphicSectionSheaf.ext fun y ↦ by
    -- the coefficient of the form in the frame at `y` is the reading of `s` in the chart at `y`
    have h := eqOn_automorphyCoeff hΓ hk
      (mem_automorphySections_iff.mp (toAutomorphySection hΓ hk s).property)
      (W := U ⊓ automorphyFrameDomain hΓ hk y) inf_le_left inf_le_right
      (c := fun z ↦ automorphyTransition hΓ hk z y z * (show ℂ from extendSectionByZero ⇑s z))
      (fun p hp ↦ (mdifferentiableAt_reading hΓ hk s hp.1 hp.2).continuousAt)
      (fun τ hτ ↦ form_eq_mul hΓ hk (⇑s) hτ.2) (show (y : Γ.CompactifiedQuotient) ∈
        U ⊓ automorphyFrameDomain hΓ hk y from ⟨y.property, mem_automorphyFrameDomain hΓ hk y⟩)
    simp only [TauCeti.extendSectionByZero_apply_coe,
      automorphyTransition_self hΓ hk (mem_automorphyFrameDomain hΓ hk y)] at h
    rw [ofAutomorphySection_apply]
    exact h.trans (one_mul _)
  right_inv G := Subtype.ext <| funext fun τ ↦ by
    by_cases h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U
    · rw [toAutomorphySection_apply_of_mem hΓ hk _ h, ofAutomorphySection_apply]
      exact (eq_automorphyCoeff_mul hΓ hk (mem_automorphySections_iff.mp G.property) h
        (mem_automorphyFrameDomain hΓ hk _)).symm
    · rw [toAutomorphySection_apply_of_notMem hΓ hk _ h]
      exact ((mem_automorphySections_iff.mp G.property).eq_zero_of_notMem τ h).symm

/-- The local automorphic form of a holomorphic section `s` takes at `τ` over a point of `U` the
value of `s` there times the frame chosen about that point. -/
theorem automorphyBundleSectionsEquiv_apply_of_mem
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) :
    (automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ) τ =
      (show ℂ from s ⟨_, h⟩) *
        automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) τ :=
  toAutomorphySection_apply_of_mem hΓ hk s h

/-- The local automorphic form of a holomorphic section over `U` vanishes off the preimage of
`U`. -/
theorem automorphyBundleSectionsEquiv_apply_of_notMem
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∉ U) :
    (automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ) τ = 0 :=
  toAutomorphySection_apply_of_notMem hΓ hk s h

/-- The holomorphic section of a local automorphic form takes at `y` the coefficient of the form at
`y` in the frame chosen about `y`. -/
@[simp]
theorem automorphyBundleSectionsEquiv_symm_apply
    (G : automorphySections Γ' k (U : Set Γ.CompactifiedQuotient)) (y : U) :
    (automorphyBundleSectionsEquiv hΓ hk U).symm G y =
      automorphyCoeff hΓ hk (mem_automorphySections_iff.mp G.property) y y :=
  ofAutomorphySection_apply hΓ hk G y

/-- **The sheaf of holomorphic sections of the automorphy line bundle is the automorphy sheaf**, by
`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv` on each open set. -/
def automorphyBundleSheafIso :
    holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber ≅
      automorphySheaf hΓ.le k :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun U ↦ ((automorphyBundleSectionsEquiv hΓ hk U.unop).trans
      (automorphySheafSectionsEquiv hΓ.le k U.unop).symm).toModuleIso) fun {U W} h ↦ by
      obtain ⟨U⟩ := U
      obtain ⟨W⟩ := W
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      -- Erase the sheaf-to-presheaf and `ModuleCat` compositions.
      change (automorphyBundleSectionsEquiv hΓ hk W).trans
          (automorphySheafSectionsEquiv hΓ.le k W).symm
            ((holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.map h s) =
        (automorphySheaf hΓ.le k).obj.map h.unop.op ((automorphyBundleSectionsEquiv hΓ hk U).trans
          (automorphySheafSectionsEquiv hΓ.le k U).symm s)
      apply (automorphySheafSectionsEquiv hΓ.le k W).injective
      refine Subtype.ext (funext fun τ ↦ ?_)
      rw [automorphySheafSectionsEquiv_map, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      by_cases hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ W
      · rw [indicator_of_mem (s := (fun σ : ℍ ↦ ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ)) ⁻¹'
          (W : Set Γ.CompactifiedQuotient)) hτ,
          automorphyBundleSectionsEquiv_apply_of_mem hΓ hk _ hτ,
          automorphyBundleSectionsEquiv_apply_of_mem hΓ hk _ (leOfHom h.unop hτ),
          TauCeti.holomorphicSectionSheaf.map_apply]
      · rw [indicator_of_notMem (s := (fun σ : ℍ ↦ ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ)) ⁻¹'
          (W : Set Γ.CompactifiedQuotient)) hτ,
          automorphyBundleSectionsEquiv_apply_of_notMem hΓ hk _ hτ]

end Subgroup.CompactifiedQuotient
