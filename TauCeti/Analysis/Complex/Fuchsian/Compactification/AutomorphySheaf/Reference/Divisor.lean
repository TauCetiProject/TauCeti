/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Divisor
import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.MeromorphicSection
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.NumberTheory.ModularForms.BoundedAtCusp
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# Automorphy sections of any weight as sections of a divisor

Let `Γ ≤ PSL(2, ℝ)` be discrete with compact compactified quotient `X(Γ)`, let `Γ' ≤ SL(2, ℝ)`
have image `Γ`, and let `ω` be a `1`-form on `X(Γ)`, meromorphic and of finite order everywhere,
with `π^* ω = f(τ) dτ` on `ℍ`. In even weight `2 n` the global sections are the global sections of
`𝒪(D_{2 n})`, by `F ↦ F / f ^ n`
(`Subgroup.CompactifiedQuotient.automorphySectionsEquivDivisorSections`). In odd weight there is
no such reference section built from `ω`. Instead, take a *meromorphic reference section* `r` of
weight `k` (`Subgroup.CompactifiedQuotient.IsMeromorphicReference`): a nonzero local section over
an open set containing the cusps that is meromorphic on `ℍ`. One exists whenever `k` is even or
`-1 ∉ Γ'` (`Subgroup.CompactifiedQuotient.exists_isMeromorphicReference`), and in odd weight one
exists only if `-1 ∉ Γ'` (`Subgroup.CompactifiedQuotient.IsMeromorphicReference.neg_one_notMem`).

The square `r ^ 2` has weight `2 k`, so `r ^ 2 / f ^ k` descends to a nonzero meromorphic function
`ψ` on `X(Γ)` (`Subgroup.CompactifiedQuotient.IsMeromorphicReference.referenceFunction`). A global
section `F` of weight `k` goes to the meromorphic function `F / r`: the descent of `F r / f ^ k`
divided by `ψ`, whose pullback times `r` is `F`
(`Subgroup.CompactifiedQuotient.IsMeromorphicReference.comap_automorphySectionsToMeromorphic_mul`).
Since `(F / r) ^ 2 ψ = F ^ 2 / f ^ k` and `F ^ 2` is a global section of weight `2 k`, the bound
`ord_x (F ^ 2 / f ^ k) ≥ -D_{2 k}(x)` of the even weight reads `2 ord_x (F / r) ≥ -s(x)` for
`s = div ψ + D_{2 k}`, that is `ord_x (F / r) ≥ -⌊s(x) / 2⌋`. Conversely, a meromorphic function
`φ` with this bound has `φ ^ 2 ψ = G / f ^ k` for a global section `G` of weight `2 k`, and
`(φ ∘ π) r` is a square root of `G`: it has no poles, it satisfies the weight-`k` transformation
law, and it is bounded at the cusps because its square is. So the global sections of weight `k`
are the global sections of `𝒪(D_k)` for

`D_k = ⌊(div ψ + D_{2 k}) / 2⌋`

(`Subgroup.CompactifiedQuotient.IsMeromorphicReference.automorphySectionsEquivDivisorSections`).

## Main declarations

* `Subgroup.CompactifiedQuotient.IsMeromorphicReference`: a meromorphic reference section.
* `Subgroup.CompactifiedQuotient.IsMeromorphicReference.referenceFunction`: the function `ψ`.
* `Subgroup.CompactifiedQuotient.IsMeromorphicReference.referenceDivisor`: the divisor `D_k`.
* `Subgroup.CompactifiedQuotient.IsMeromorphicReference.automorphySectionsEquivDivisorSections`:
  the global sections of weight `k` are the global sections of `𝒪(D_k)`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §3.6.
-/

public noncomputable section

open Filter Function MulAction Set TauCeti UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm OnePoint Topology
open TauCeti.RiemannSurface
open TauCeti.AlgebraicGeometry (WeilDivisor)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] {Γ' : _root_.Subgroup SL(2, ℝ)} {k : ℕ}
  {V : TopologicalSpace.Opens Γ.CompactifiedQuotient} {r : ℍ → ℂ}

variable (Γ' k V r) in
/-- A **meromorphic reference section** of weight `k`: a nonzero local section `r` of weight `k`
over an open set `V` containing the cusps that is meromorphic on `ℍ`. Dividing by `r` identifies
the global sections of weight `k` with the global sections of a divisor
(`Subgroup.CompactifiedQuotient.IsMeromorphicReference.automorphySectionsEquivDivisorSections`). -/
structure IsMeromorphicReference : Prop where
  /-- The open set contains every cusp. -/
  ofCusp_mem : ∀ C : Γ.CuspOrbit, ofCusp C ∈ V
  /-- The reference section is a local section of weight `k` over `V`. -/
  isAutomorphySection : IsAutomorphySection Γ' k (V : Set Γ.CompactifiedQuotient) r
  /-- The reference section is meromorphic on `ℍ`. -/
  meromorphicAt : ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt r τ
  /-- The reference section is not zero. -/
  ne_zero : r ≠ 0

/-- **A meromorphic reference section exists** in every weight `k` that is even or with
`-1 ∉ Γ'`: a nonzero section over the complement of a point of `Γ \ ℍ`, meromorphic at that point
(`Subgroup.CompactifiedQuotient.exists_ne_zero_isAutomorphySection_compl_singleton`). -/
theorem exists_isMeromorphicReference [CompactSpace Γ.CompactifiedQuotient]
    (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ)
    (hk : -1 ∈ Γ' → Even (k : ℤ)) :
    ∃ (V : TopologicalSpace.Opens Γ.CompactifiedQuotient) (r : ℍ → ℂ),
      IsMeromorphicReference Γ' k V r := by
  obtain ⟨r, hr, hr0, -, hrm⟩ := exists_ne_zero_isAutomorphySection_compl_singleton hΓ hk
    (ofQuotient (Quotient.mk _ UpperHalfPlane.I))
  exact ⟨⟨_, isOpen_compl_singleton⟩, r, ⟨fun C ↦ by simp, hr, hrm, hr0⟩⟩

namespace IsMeromorphicReference

variable (ω : OneForm Γ.CompactifiedQuotient)
  (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ)
  (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)
  (hr : IsMeromorphicReference Γ' k V r) {U : Set Γ.CompactifiedQuotient} {F : ℍ → ℂ}

include hr in
/-- The product of a local section of weight `k` over `U ⊇ V` with the reference section is a
local section of weight `2 k` over `V`. -/
theorem isAutomorphySection_mul (hF : IsAutomorphySection Γ' k U F)
    (hVU : (V : Set Γ.CompactifiedQuotient) ⊆ U) :
    IsAutomorphySection Γ' (2 * k) (V : Set Γ.CompactifiedQuotient) (F * r) := by
  rw [two_mul]
  exact hF.mul hr.isAutomorphySection hVU

/-- The reference section, as a meromorphic function on `ℍ`, is not zero: it is continuous on the
preimage of `V`, where it is holomorphic, and it vanishes elsewhere. -/
theorem ofMeromorphic_ne_zero : MeromorphicFunction.ofMeromorphic hr.meromorphicAt ≠ 0 := by
  intro h
  refine hr.ne_zero (funext fun τ ↦ ?_)
  by_cases hτ : ofQuotient (Quotient.mk _ τ) ∈ (V : Set Γ.CompactifiedQuotient)
  · have h1 := MeromorphicFunction.ofMeromorphic_apply_of_continuousAt hr.meromorphicAt
      (hr.isAutomorphySection.mdifferentiableAt τ hτ).continuousAt
    rw [h, MeromorphicFunction.coe_zero] at h1
    exact (OnePoint.coe_injective h1).symm
  · exact hr.isAutomorphySection.eq_zero_of_notMem τ hτ

include hr in
/-- **A reference section of odd weight forces `-1 ∉ Γ'`**: for `-1 ∈ Γ'` every local section of
odd weight vanishes, but `r ≠ 0`. -/
theorem neg_one_notMem (hk : Odd k) : -1 ∉ Γ' := fun h ↦
  hr.ne_zero (hr.isAutomorphySection.eq_zero_of_neg_one_mem h ((Int.odd_natCast k).mpr hk))

/-- **The descent of `F r / f ^ k`**, a meromorphic function on `X(Γ)`, for a local section `F`
of weight `k` over `U ⊇ V`, meromorphic on `ℍ`. -/
def descendMul (hF : IsAutomorphySection Γ' k U F) (hVU : (V : Set Γ.CompactifiedQuotient) ⊆ U)
    (hFm : ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt F τ) :
    MeromorphicFunction Γ.CompactifiedQuotient :=
  MeromorphicFunction.ofMeromorphic (meromorphicAt_descend_div ω hΓ hω hr.ofCusp_mem
    (hr.isAutomorphySection_mul hF hVU) fun τ ↦ (hFm τ).mul (hr.meromorphicAt τ))

include hω₀ in
/-- The pullback of the descent of `F r / f ^ k`, times `f ^ k`, is `F r`. -/
theorem comap_descendMul_mul (hF : IsAutomorphySection Γ' k U F)
    (hVU : (V : Set Γ.CompactifiedQuotient) ⊆ U)
    (hFm : ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt F τ) :
    compactifiedQuotientUpperHalfPlaneComap Γ (hr.descendMul ω hΓ hω hF hVU hFm) *
        pullbackCoeffPow ω hω k =
      MeromorphicFunction.ofMeromorphic hFm *
        MeromorphicFunction.ofMeromorphic hr.meromorphicAt := by
  rw [descendMul, comap_ofMeromorphic_descend_mul ω hΓ hω hω₀ hr.ofCusp_mem
    (hr.isAutomorphySection_mul hF hVU) fun τ ↦ (hFm τ).mul (hr.meromorphicAt τ),
    MeromorphicFunction.ofMeromorphic_mul]

/-- **The reference function** `ψ` on `X(Γ)`, the descent of `r ^ 2 / f ^ k`. -/
def referenceFunction : MeromorphicFunction Γ.CompactifiedQuotient :=
  hr.descendMul ω hΓ hω hr.isAutomorphySection le_rfl hr.meromorphicAt

include hω₀ in
/-- The pullback of `ψ`, times `f ^ k`, is `r ^ 2`. -/
theorem comap_referenceFunction_mul :
    compactifiedQuotientUpperHalfPlaneComap Γ (hr.referenceFunction ω hΓ hω) *
        pullbackCoeffPow ω hω k =
      MeromorphicFunction.ofMeromorphic hr.meromorphicAt *
        MeromorphicFunction.ofMeromorphic hr.meromorphicAt :=
  hr.comap_descendMul_mul ω hΓ hω hω₀ _ _ _

include hω₀ in
/-- The reference function is not zero, since `r` is not. -/
theorem referenceFunction_ne_zero : hr.referenceFunction ω hΓ hω ≠ 0 := by
  intro h
  have h1 := hr.comap_referenceFunction_mul ω hΓ hω hω₀
  rw [h, map_zero, zero_mul] at h1
  exact mul_self_ne_zero.mpr hr.ofMeromorphic_ne_zero h1.symm

include hω₀ in
/-- The pullback of the descent of `F r / f ^ k` divided by `ψ`, times `r`, is `F`. -/
theorem comap_descendMul_mul_inv_mul (hF : IsAutomorphySection Γ' k U F)
    (hVU : (V : Set Γ.CompactifiedQuotient) ⊆ U)
    (hFm : ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt F τ) :
    compactifiedQuotientUpperHalfPlaneComap Γ
        (hr.descendMul ω hΓ hω hF hVU hFm * (hr.referenceFunction ω hΓ hω)⁻¹) *
        MeromorphicFunction.ofMeromorphic hr.meromorphicAt =
      MeromorphicFunction.ofMeromorphic hFm := by
  have hP := pullbackCoeffPow_ne_zero ω hω hω₀ k
  have hR := hr.ofMeromorphic_ne_zero
  rw [map_mul, map_inv₀, eq_div_of_mul_eq hP (hr.comap_descendMul_mul ω hΓ hω hω₀ hF hVU hFm),
    eq_div_of_mul_eq hP (hr.comap_referenceFunction_mul ω hΓ hω hω₀)]
  field_simp

include hω₀ in
/-- The descent of `F r / f ^ k` divided by `ψ` is the meromorphic function `φ` on `X(Γ)` with
`(φ ∘ π) r = F`. -/
theorem descendMul_mul_inv_eq_iff (hF : IsAutomorphySection Γ' k U F)
    (hVU : (V : Set Γ.CompactifiedQuotient) ⊆ U)
    (hFm : ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt F τ)
    {φ : MeromorphicFunction Γ.CompactifiedQuotient} :
    hr.descendMul ω hΓ hω hF hVU hFm * (hr.referenceFunction ω hΓ hω)⁻¹ = φ ↔
      compactifiedQuotientUpperHalfPlaneComap Γ φ *
          MeromorphicFunction.ofMeromorphic hr.meromorphicAt =
        MeromorphicFunction.ofMeromorphic hFm := by
  rw [← hr.comap_descendMul_mul_inv_mul ω hΓ hω hω₀ hF hVU hFm]
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  exact ((compactifiedQuotientUpperHalfPlaneComap Γ).toRingHom.injective
    (mul_right_cancel₀ hr.ofMeromorphic_ne_zero h)).symm

/-! ### Global sections of weight `k` as meromorphic functions -/

/-- **Global sections of weight `k` as meromorphic functions on `X(Γ)`**: a global section `F`
goes to the meromorphic function `F / r`, the descent of `F r / f ^ k` divided by `ψ`. -/
def automorphySectionsToMeromorphic :
    automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient) →ₗ[ℂ]
      MeromorphicFunction Γ.CompactifiedQuotient where
  toFun F := hr.descendMul ω hΓ hω (isAutomorphySection_coe F) (subset_univ _)
    (meromorphicAt_coe_automorphySections F) * (hr.referenceFunction ω hΓ hω)⁻¹
  map_add' F G := by
    refine (hr.descendMul_mul_inv_eq_iff ω hΓ hω hω₀ (isAutomorphySection_coe (F + G))
      (subset_univ _) (meromorphicAt_coe_automorphySections _)).mpr ?_
    rw [map_add, add_mul, hr.comap_descendMul_mul_inv_mul ω hΓ hω hω₀ (isAutomorphySection_coe F)
      (subset_univ _) (meromorphicAt_coe_automorphySections F),
      hr.comap_descendMul_mul_inv_mul ω hΓ hω hω₀ (isAutomorphySection_coe G) (subset_univ _)
        (meromorphicAt_coe_automorphySections G), ← MeromorphicFunction.ofMeromorphic_add]
  map_smul' c F := by
    refine (hr.descendMul_mul_inv_eq_iff ω hΓ hω hω₀ (isAutomorphySection_coe (c • F))
      (subset_univ _) (meromorphicAt_coe_automorphySections _)).mpr ?_
    rw [RingHom.id_apply, (compactifiedQuotientUpperHalfPlaneComap Γ).map_smul_of_tower,
      smul_mul_assoc,
      hr.comap_descendMul_mul_inv_mul ω hΓ hω hω₀ (isAutomorphySection_coe F) (subset_univ _)
        (meromorphicAt_coe_automorphySections F), Algebra.smul_def,
      ← MeromorphicFunction.ofMeromorphic_const, ← MeromorphicFunction.ofMeromorphic_mul]

/-- **The defining identity**: the pullback of the meromorphic function of `F`, times `r`, is
`F`. -/
theorem comap_automorphySectionsToMeromorphic_mul
    (F : automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient)) :
    compactifiedQuotientUpperHalfPlaneComap Γ
        (hr.automorphySectionsToMeromorphic ω hΓ hω hω₀ F) *
        MeromorphicFunction.ofMeromorphic hr.meromorphicAt =
      MeromorphicFunction.ofMeromorphic (meromorphicAt_coe_automorphySections F) :=
  hr.comap_descendMul_mul_inv_mul ω hΓ hω hω₀ (isAutomorphySection_coe F) (subset_univ _)
    (meromorphicAt_coe_automorphySections F)

/-- The meromorphic function of `F` is the meromorphic function `φ` on `X(Γ)` with
`(φ ∘ π) r = F`. -/
theorem automorphySectionsToMeromorphic_eq_iff
    (F : automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient))
    {φ : MeromorphicFunction Γ.CompactifiedQuotient} :
    hr.automorphySectionsToMeromorphic ω hΓ hω hω₀ F = φ ↔
      compactifiedQuotientUpperHalfPlaneComap Γ φ *
          MeromorphicFunction.ofMeromorphic hr.meromorphicAt =
        MeromorphicFunction.ofMeromorphic (meromorphicAt_coe_automorphySections F) :=
  hr.descendMul_mul_inv_eq_iff ω hΓ hω hω₀ (isAutomorphySection_coe F) (subset_univ _)
    (meromorphicAt_coe_automorphySections F)

/-- **The map to meromorphic functions is injective.** -/
theorem automorphySectionsToMeromorphic_injective :
    Function.Injective (hr.automorphySectionsToMeromorphic ω hΓ hω hω₀) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro F hF0
  have h := hr.comap_automorphySectionsToMeromorphic_mul ω hΓ hω hω₀ F
  rw [hF0, map_zero, zero_mul] at h
  exact eq_zero_of_ofMeromorphic_eq_zero h.symm

/-- **The square of a section.** For a global section `F` of weight `k` with meromorphic function
`φ = F / r`, the meromorphic function `F ^ 2 / f ^ k` of the global section `F ^ 2` of weight
`2 k` is `φ ^ 2 ψ`. -/
theorem automorphySectionsToMeromorphic_mul_self
    (F : automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient)) :
    CompactifiedQuotient.automorphySectionsToMeromorphic ω hΓ hω hω₀
        ⟨F * F, mem_automorphySections_iff.mpr (isAutomorphySection_coe F).mul_self⟩ =
      hr.automorphySectionsToMeromorphic ω hΓ hω hω₀ F ^ 2 * hr.referenceFunction ω hΓ hω := by
  rw [automorphySectionsToMeromorphic_apply]
  refine (ofMeromorphic_descend_div_eq_iff ω hΓ hω hω₀ (V := ⊤) (fun _ ↦ trivial)
    (isAutomorphySection_coe F).mul_self fun τ ↦ (meromorphicAt_coe_automorphySections F τ).mul
      (meromorphicAt_coe_automorphySections F τ)).mpr ?_
  rw [map_mul, map_pow, mul_assoc, hr.comap_referenceFunction_mul ω hΓ hω hω₀, sq,
    mul_mul_mul_comm, hr.comap_automorphySectionsToMeromorphic_mul ω hΓ hω hω₀ F,
    ← MeromorphicFunction.ofMeromorphic_mul]

/-! ### The lift against the reference section -/

/-- **The lift of a meromorphic function `φ` on `X(Γ)` against the reference section**: the finite
part of `(φ ∘ π) r` on `ℍ`. When `φ` satisfies the bound of `D_k` it is a global section of weight
`k` (`Subgroup.CompactifiedQuotient.IsMeromorphicReference.isAutomorphySection_referenceLift`). -/
def referenceLift (φ : MeromorphicFunction Γ.CompactifiedQuotient) : ℍ → ℂ :=
  (compactifiedQuotientUpperHalfPlaneComap Γ φ *
    MeromorphicFunction.ofMeromorphic hr.meromorphicAt).finitePart

/-- Away from the poles of `φ ∘ π` and the discontinuities of `r`, the lift is `φ(π σ) r(σ)`. -/
theorem referenceLift_apply {φ : MeromorphicFunction Γ.CompactifiedQuotient} {σ : ℍ}
    (h1 : φ (ofQuotient (Quotient.mk _ σ)) ≠ ∞) (h2 : ContinuousAt r σ) :
    hr.referenceLift φ σ = φ.finitePart (ofQuotient (Quotient.mk _ σ)) * r σ := by
  have hc : compactifiedQuotientUpperHalfPlaneComap Γ φ σ =
      ↑(φ.finitePart (ofQuotient (Quotient.mk _ σ))) := by
    rw [compactifiedQuotientUpperHalfPlaneComap_apply, MeromorphicFunction.coe_finitePart h1]
  exact MeromorphicFunction.finitePart_of_eq_coe (MeromorphicFunction.mul_apply_of_eq_coe hc
    (MeromorphicFunction.ofMeromorphic_apply_of_continuousAt hr.meromorphicAt h2))

/-- **A global section is the lift of its meromorphic function** `F / r`. -/
@[simp]
theorem referenceLift_automorphySectionsToMeromorphic
    (F : automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient)) :
    hr.referenceLift (hr.automorphySectionsToMeromorphic ω hΓ hω hω₀ F) = F := by
  funext τ
  rw [referenceLift, hr.comap_automorphySectionsToMeromorphic_mul ω hΓ hω hω₀ F]
  exact MeromorphicFunction.finitePart_of_eq_coe
    (MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
      ((isAutomorphySection_coe F).mdifferentiableAt τ trivial).continuousAt)

include hω₀ in
/-- The square of `(φ ∘ π) r` is `(φ ^ 2 ψ ∘ π) f ^ k`. -/
theorem comap_mul_ofMeromorphic_sq (φ : MeromorphicFunction Γ.CompactifiedQuotient) :
    (compactifiedQuotientUpperHalfPlaneComap Γ φ *
        MeromorphicFunction.ofMeromorphic hr.meromorphicAt) ^ 2 =
      compactifiedQuotientUpperHalfPlaneComap Γ (φ ^ 2 * hr.referenceFunction ω hΓ hω) *
        pullbackCoeffPow ω hω k := by
  rw [mul_pow, map_mul, map_pow, mul_assoc, hr.comap_referenceFunction_mul ω hΓ hω hω₀]
  ring

/-! ### The divisor of weight `k` -/

section Divisor

variable [CompactSpace Γ.CompactifiedQuotient]

/-- The divisor `div ψ` of the reference function. -/
def referenceFunctionDivisor : WeilDivisor Γ.CompactifiedQuotient :=
  (MeromorphicFunction.orderSystem Γ.CompactifiedQuotient).principalDivisor
    (Additive.ofMul (Units.mk0 _ (hr.referenceFunction_ne_zero ω hΓ hω hω₀)))

/-- The coefficient of `div ψ` at `x` is the order of `ψ` at `x`. -/
theorem coe_referenceFunctionDivisor_apply (x : Γ.CompactifiedQuotient) :
    (hr.referenceFunctionDivisor ω hΓ hω hω₀ x : WithTop ℤ) =
      MeromorphicFunction.order x (hr.referenceFunction ω hΓ hω) :=
  (MeromorphicFunction.order_eq_principalDivisor_mk0 _ x).symm

/-- `div ψ` is principal: adding it to a divisor gives a linearly equivalent divisor. -/
theorem linearlyEquivalent_add_referenceFunctionDivisor
    (D : WeilDivisor Γ.CompactifiedQuotient) :
    (MeromorphicFunction.orderSystem Γ.CompactifiedQuotient).LinearlyEquivalent
      (D + hr.referenceFunctionDivisor ω hΓ hω hω₀) D :=
  (MeromorphicFunction.orderSystem _).linearlyEquivalent_add_principalDivisor D _

/-- `div ψ` has degree `0`, as a principal divisor. -/
@[simp]
theorem degree_referenceFunctionDivisor :
    WeilDivisor.degree (hr.referenceFunctionDivisor ω hΓ hω hω₀) = 0 :=
  MeromorphicFunction.degree_principalDivisor _

include hω₀ in
/-- **The order of `ψ` at a cusp.** If `s` lifts the scaling of a cusp datum `D`, then `ord ψ` at
the cusp orbit of `D` is the order at `q = 0` of the coefficient of `r ^ 2` in the frame of weight
`2 k` and exponent `0`, minus `D_{2 k}` there. -/
theorem order_ofCusp_referenceFunction (D : Γ.CuspDatum) {s : SL(2, ℝ)}
    (hs : (s : PSL(2, ℝ)) = D.scaling) :
    MeromorphicFunction.order (ofCusp D.cuspOrbit) (hr.referenceFunction ω hΓ hω) =
      _root_.meromorphicOrderAt
          (TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * k) 0 (r * r)) 0 +
        ((-automorphyDivisor ω k (ofCusp D.cuspOrbit) : ℤ) : WithTop ℤ) :=
  order_ofCusp_ofMeromorphic_descend_div ω hΓ hω hω₀ hr.ofCusp_mem
    (hr.isAutomorphySection_mul hr.isAutomorphySection le_rfl)
    (fun τ ↦ (hr.meromorphicAt τ).mul (hr.meromorphicAt τ)) D hs

/-- **The divisor of weight `k`** attached to the reference section:
`D_k(x) = ⌊(ord_x ψ + D_{2 k}(x)) / 2⌋`. -/
def referenceDivisor : WeilDivisor Γ.CompactifiedQuotient :=
  Finsupp.mapRange (· / 2) (Int.zero_ediv 2)
    (hr.referenceFunctionDivisor ω hΓ hω hω₀ + automorphyDivisor ω k)

/-- The coefficient of `D_k` at `x` is `⌊(ord_x ψ + D_{2 k}(x)) / 2⌋`. -/
@[simp]
theorem referenceDivisor_apply (x : Γ.CompactifiedQuotient) :
    hr.referenceDivisor ω hΓ hω hω₀ x =
      (hr.referenceFunctionDivisor ω hΓ hω hω₀ x + automorphyDivisor ω k x) / 2 := by
  rw [referenceDivisor, Finsupp.mapRange_apply, Finsupp.add_apply]

/-- **The bound of `D_k` is the bound of `D_{2 k}` for the square.** A meromorphic function `φ`
satisfies `ord_x φ ≥ -D_k(x)` exactly when `ord_x (φ ^ 2 ψ) ≥ -D_{2 k}(x)`. -/
theorem neg_referenceDivisor_le_order_iff (x : Γ.CompactifiedQuotient)
    (φ : MeromorphicFunction Γ.CompactifiedQuotient) :
    ((-hr.referenceDivisor ω hΓ hω hω₀ x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x φ ↔
      ((-automorphyDivisor ω k x : ℤ) : WithTop ℤ) ≤
        MeromorphicFunction.order x (φ ^ 2 * hr.referenceFunction ω hΓ hω) := by
  rw [sq, AddValuation.map_mul, AddValuation.map_mul,
    ← hr.coe_referenceFunctionDivisor_apply ω hΓ hω hω₀, hr.referenceDivisor_apply]
  generalize MeromorphicFunction.order x φ = a
  induction a with
  | top => simp only [WithTop.top_add, le_top]
  | coe a =>
    norm_cast
    omega

section Lift

variable {φ : MeromorphicFunction Γ.CompactifiedQuotient}
  (hφ : ∀ x, ((-hr.referenceDivisor ω hΓ hω hω₀ x : ℤ) : WithTop ℤ) ≤
    MeromorphicFunction.order x φ)

include hφ in
/-- Under the bound of `D_k`, `(φ ∘ π) r` is a square root of the meromorphic function of the
lift `(φ ^ 2 ψ ∘ π) f ^ k`, a global section of weight `2 k`. -/
theorem comap_mul_ofMeromorphic_sq_eq :
    (compactifiedQuotientUpperHalfPlaneComap Γ φ *
        MeromorphicFunction.ofMeromorphic hr.meromorphicAt) ^ 2 =
      MeromorphicFunction.ofMeromorphic fun _ ↦ meromorphicAt_of_eventually_mdifferentiableAt
        (.of_forall (mdifferentiable_meromorphicLift ω hω hω₀
          fun x ↦ (hr.neg_referenceDivisor_le_order_iff ω hΓ hω hω₀ x φ).mp (hφ x))) := by
  rw [hr.comap_mul_ofMeromorphic_sq ω hΓ hω hω₀, ofMeromorphic_meromorphicLift]

include hφ in
/-- Under the bound of `D_k`, `(φ ∘ π) r` has no poles: twice its order is the order of a
holomorphic function. -/
theorem comap_mul_ofMeromorphic_ne_infty (τ : ℍ) :
    (compactifiedQuotientUpperHalfPlaneComap Γ φ *
      MeromorphicFunction.ofMeromorphic hr.meromorphicAt) τ ≠ ∞ := by
  have hG := mdifferentiable_meromorphicLift ω hω hω₀
    fun x ↦ (hr.neg_referenceDivisor_le_order_iff ω hΓ hω hω₀ x φ).mp (hφ x)
  have h0 := MeromorphicFunction.order_nonneg_iff.mpr <|
    (MeromorphicFunction.ofMeromorphic_apply_of_continuousAt
      (fun _ ↦ meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hG))
      (hG τ).continuousAt).trans_ne (OnePoint.coe_ne_infty _)
  rw [← hr.comap_mul_ofMeromorphic_sq_eq ω hΓ hω hω₀ hφ, sq, AddValuation.map_mul] at h0
  rw [← MeromorphicFunction.order_nonneg_iff]
  generalize MeromorphicFunction.order τ _ = a at h0 ⊢
  induction a with
  | top => exact le_top
  | coe a =>
    norm_cast at h0 ⊢
    omega

include hφ in
/-- Under the bound of `D_k`, the lift `(φ ∘ π) r` is holomorphic on `ℍ`. -/
theorem mdifferentiable_referenceLift : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (hr.referenceLift φ) :=
  fun τ ↦ MeromorphicFunction.mdifferentiableAt_finitePart
    (hr.comap_mul_ofMeromorphic_ne_infty ω hΓ hω hω₀ hφ τ)

include hφ in
/-- **The square of the lift** is the lift `(φ ^ 2 ψ ∘ π) f ^ k`, a global section of weight
`2 k`. -/
theorem referenceLift_mul_self :
    hr.referenceLift φ * hr.referenceLift φ =
      meromorphicLift ω hω k (φ ^ 2 * hr.referenceFunction ω hΓ hω) := by
  have hG := mdifferentiable_meromorphicLift ω hω hω₀
    fun x ↦ (hr.neg_referenceDivisor_le_order_iff ω hΓ hω hω₀ x φ).mp (hφ x)
  funext τ
  have h1 := (MeromorphicFunction.coe_finitePart
    (hr.comap_mul_ofMeromorphic_ne_infty ω hΓ hω hω₀ hφ τ)).symm
  have h2 := MeromorphicFunction.mul_apply_of_eq_coe h1 h1
  rw [← sq, hr.comap_mul_ofMeromorphic_sq_eq ω hΓ hω hω₀ hφ,
    MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ (hG τ).continuousAt] at h2
  exact (OnePoint.coe_injective h2).symm

include hΓ hφ in
/-- **The transformation law of the lift**, from those of `φ ∘ π` and of `r`, at the points of a
punctured neighbourhood where both are finite and continuous, and by continuity everywhere
(`UpperHalfPlane.apply_smul_of_eventually_nhdsNE`). -/
theorem referenceLift_smul {g : SL(2, ℝ)} (hg : g ∈ Γ') (τ : ℍ) :
    hr.referenceLift φ (g • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (k : ℤ) * hr.referenceLift φ τ := by
  have htr : Tendsto (fun σ : ℍ ↦ g • σ) (𝓝[≠] τ) (𝓝[≠] (g • τ)) := (punctured_nhds_smul g τ).ge
  refine apply_smul_of_eventually_nhdsNE
    (hr.mdifferentiable_referenceLift ω hΓ hω hω₀ hφ).continuous ?_
  filter_upwards [(compactifiedQuotientUpperHalfPlaneComap Γ φ).eventually_ne_infty τ,
    (hr.meromorphicAt τ).eventually_contMDiffAt,
    htr.eventually (hr.meromorphicAt (g • τ)).eventually_contMDiffAt] with σ h1 h2 h3
  rw [compactifiedQuotientUpperHalfPlaneComap_apply] at h1
  have hσ := ofQuotient_quotientMk_smul hΓ.le hg σ
  have h1' : φ (ofQuotient (Quotient.mk _ (g • σ))) ≠ ∞ := by rwa [hσ]
  rw [hr.referenceLift_apply h1' h3.continuousAt, hr.referenceLift_apply h1 h2.continuousAt, hσ,
    hr.isAutomorphySection.apply_smul g hg σ]
  ring

include hφ in
/-- **The lift is bounded at every cusp**, since its square is. -/
theorem isBoundedAt_referenceLift (D : Γ.CuspDatum) :
    OnePoint.IsBoundedAt D.cusp (hr.referenceLift φ) k := by
  rw [← OnePoint.isBoundedAt_mul_self_iff, hr.referenceLift_mul_self ω hΓ hω hω₀ hφ]
  exact isBoundedAt_meromorphicLift ω hΓ hω hω₀
    (fun x ↦ (hr.neg_referenceDivisor_le_order_iff ω hΓ hω hω₀ x φ).mp (hφ x)) D

include hΓ hφ in
/-- **The lift is a global section of weight `k`.** -/
theorem isAutomorphySection_referenceLift :
    IsAutomorphySection Γ' k (univ : Set Γ.CompactifiedQuotient) (hr.referenceLift φ) :=
  isAutomorphySection_univ_iff.mpr ⟨fun _ hg τ ↦ hr.referenceLift_smul ω hΓ hω hω₀ hφ hg τ,
    hr.mdifferentiable_referenceLift ω hΓ hω hω₀ hφ,
    hr.isBoundedAt_referenceLift ω hΓ hω hω₀ hφ⟩

/-- **The lift of `φ` is sent back to `φ`.** -/
theorem automorphySectionsToMeromorphic_referenceLift :
    hr.automorphySectionsToMeromorphic ω hΓ hω hω₀ ⟨hr.referenceLift φ,
      mem_automorphySections_iff.mpr (hr.isAutomorphySection_referenceLift ω hΓ hω hω₀ hφ)⟩ = φ :=
  (hr.automorphySectionsToMeromorphic_eq_iff ω hΓ hω hω₀ _).mpr
    (MeromorphicFunction.ofMeromorphic_finitePart _).symm

end Lift

/-- **The image of the global sections of weight `k`** is the image of the global sections of
`𝒪(D_k)`: the meromorphic functions `φ` with `ord_x φ ≥ -D_k(x)` everywhere. -/
theorem range_automorphySectionsToMeromorphic :
    LinearMap.range (hr.automorphySectionsToMeromorphic ω hΓ hω hω₀) =
      LinearMap.range (divisorSections.toMeromorphic (hr.referenceDivisor ω hΓ hω hω₀)) := by
  ext φ
  rw [divisorSections.mem_range_toMeromorphic_iff]
  refine ⟨?_, fun hφ ↦ ⟨_, hr.automorphySectionsToMeromorphic_referenceLift ω hΓ hω hω₀ hφ⟩⟩
  rintro ⟨F, rfl⟩ x
  rw [hr.neg_referenceDivisor_le_order_iff, ← hr.automorphySectionsToMeromorphic_mul_self]
  have h := LinearMap.mem_range_self (CompactifiedQuotient.automorphySectionsToMeromorphic ω hΓ hω
    hω₀) ⟨F * F, mem_automorphySections_iff.mpr (isAutomorphySection_coe F).mul_self⟩
  rw [CompactifiedQuotient.range_automorphySectionsToMeromorphic] at h
  exact (divisorSections.mem_range_toMeromorphic_iff _).mp h x

/-- **The global sections of weight `k` are the global sections of `𝒪(D_k)`**, by `F ↦ F / r`. -/
def automorphySectionsEquivDivisorSections :
    automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient) ≃ₗ[ℂ]
      divisorSections (hr.referenceDivisor ω hΓ hω hω₀) ⊤ :=
  (LinearEquiv.ofInjective _ (hr.automorphySectionsToMeromorphic_injective ω hΓ hω hω₀)).trans
    ((LinearEquiv.ofEq _ _ (hr.range_automorphySectionsToMeromorphic ω hΓ hω hω₀)).trans
      (LinearEquiv.ofInjective _ (divisorSections.toMeromorphic_injective _)).symm)

/-- The global section of `𝒪(D_k)` attached to `F` is, as a meromorphic function on `X(Γ)`, the
meromorphic function `F / r`. -/
@[simp]
theorem toMeromorphic_automorphySectionsEquivDivisorSections
    (F : automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient)) :
    divisorSections.toMeromorphic _ (hr.automorphySectionsEquivDivisorSections ω hΓ hω hω₀ F) =
      hr.automorphySectionsToMeromorphic ω hΓ hω hω₀ F := by
  simp only [automorphySectionsEquivDivisorSections, LinearEquiv.trans_apply,
    LinearEquiv.ofInjective_symm_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]

/-- The global section of weight `k` attached to a global section of `𝒪(D_k)` is the lift of its
meromorphic function against the reference section. -/
@[simp]
theorem coe_automorphySectionsEquivDivisorSections_symm_apply
    (φ : divisorSections (hr.referenceDivisor ω hΓ hω hω₀) ⊤) :
    ((hr.automorphySectionsEquivDivisorSections ω hΓ hω hω₀).symm φ : ℍ → ℂ) =
      hr.referenceLift (divisorSections.toMeromorphic _ φ) := by
  obtain ⟨F, rfl⟩ := (hr.automorphySectionsEquivDivisorSections ω hΓ hω hω₀).surjective φ
  rw [LinearEquiv.symm_apply_apply, toMeromorphic_automorphySectionsEquivDivisorSections,
    referenceLift_automorphySectionsToMeromorphic]

end Divisor

end IsMeromorphicReference

end Subgroup.CompactifiedQuotient
