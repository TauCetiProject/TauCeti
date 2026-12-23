/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.InvariantDistribution
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.LocallyConstant.Distribution.Basic

/-!
# Eigendistributions of a smooth character are unique up to a scalar

Let `G` be a Hausdorff topological group acting on the test functions `C_c^∞(G, k)` by left
translation, `(g • f)(x) = f(g⁻¹ x)`, and let `χ : G →* kˣ` be a smooth character. A
**`χ`-eigendistribution** is a linear form `T` on `C_c^∞(G, k)` in the `χ`-eigensubmodule of the
contragredient, that is with `T(g • f) = χ(g)⁻¹ T(f)` for all `g` and `f`
(`Representation.mem_charEigenspace_dual_iff`). Over any commutative ring `k`, multiplying test
functions by the values of `χ` identifies the `χ`-eigendistributions with the invariant ones
(`TauCeti.charEigenspaceDualEquivInvariants`), and these are the Haar measures
(`TauCeti.HaarMeasureWithValues.equivDualInvariants`), unique up to a scalar when `G` has a
compact open subgroup whose pro-order is invertible in `k`. Hence the `χ`-eigendistributions form a
line (`TauCeti.finrank_charEigenspace_dual_compactlySupportedRep`), spanned, when `k` is a field,
by any nonzero one (`TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span`).

Over `ℂ`, with `ν` a Haar measure on a weakly locally compact nonarchimedean group `G` (a locally
profinite group, such as the multiplicative group of a nonarchimedean local field) and
`ω : G →ₜ* ℂˣ` a continuous character, the line is spanned by integration against `ω dν`,

`f ↦ ∫ f(x) ω(x) dν(x)`

(`TauCeti.charIntegral ν ω`), an `ω⁻¹`-eigendistribution for the contragredient
(`TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral`). Continuity of `ω`
already forces it to be smooth, as `ℂˣ` has no small subgroups
(`ContinuousMonoidHom.isSmoothCharacter`). In Tate's thesis, for the multiplicative group of a
nonarchimedean local field, this says that the distributions on `C_c^∞(Fˣ)` transforming
by `ω` under scaling are the multiples of `ω(x) d^×x`.

## Main definitions

* `TauCeti.charEigenspaceDualEquivInvariants`: twisting by a smooth character `χ` identifies the
  `χ`-eigendistributions with the invariant distributions.
* `TauCeti.charIntegral ν ω`: the distribution `f ↦ ∫ f(x) ω(x) dν(x)` on `C_c^∞(G, ℂ)`.

## Main results

* `TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span`: a nonzero `χ`-eigendistribution
  spans all of them, when `G` has a compact open subgroup of pro-order invertible in `k`.
* `TauCeti.finrank_charEigenspace_dual_compactlySupportedRep`: the `χ`-eigendistributions have
  rank one over a nontrivial commutative ring `k`, under the same hypothesis.
* `TauCeti.charIntegral_mem_charEigenspace`: for a left-invariant `ν`, `f ↦ ∫ f ω dν` is an
  `ω⁻¹`-eigendistribution for the contragredient, that is `T(g • f) = ω(g) T(f)`.
* `TauCeti.charIntegral_ne_zero`: it is nonzero for a Haar measure `ν`.
* `TauCeti.charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral`: the
  `ω⁻¹`-eigendistributions are the multiples of `f ↦ ∫ f ω dν`.

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, pp. 112–115.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.1, for the uniqueness of invariant linear
  functionals on locally constant functions with compact support.
-/

public section

noncomputable section

open LocallyConstant LocallyConstant.compactlySupported MeasureTheory Representation

namespace TauCeti

variable {G : Type*} [TopologicalSpace G]

section Twist

variable {k : Type*} [CommRing k]

/-- Multiplying the test functions by a locally constant `w`, read on linear forms: the action
`T ↦ w • T` of `LocallyConstant G k` on `TauCeti.LocallyConstantDistribution k G k`, transported
along `TauCeti.LocallyConstantDistribution.equivLinearMap`. -/
private def twist (w : LocallyConstant G k) (T : Module.Dual k (compactlySupported k G k)) :
    Module.Dual k (compactlySupported k G k) :=
  LocallyConstantDistribution.equivLinearMap k G k
    (w • (LocallyConstantDistribution.equivLinearMap k G k).symm T)

/-- The twist by `w` evaluates `T` on `f w`. -/
private theorem twist_apply (w : LocallyConstant G k) (T : Module.Dual k (compactlySupported k G k))
    (f : compactlySupported k G k) : twist w T f = T (smulLocallyConstant f w) := by
  simp [twist]

/-- Twisting sends the zero distribution to `0`. -/
private theorem twist_zero (w : LocallyConstant G k) : twist w 0 = 0 := by
  simp [twist]

/-- Twisting is additive. -/
private theorem twist_add (w : LocallyConstant G k)
    (T T' : Module.Dual k (compactlySupported k G k)) :
    twist w (T + T') = twist w T + twist w T' := by
  simp [twist]

/-- Twisting commutes with scalars of `k`. -/
private theorem twist_smul (w : LocallyConstant G k) (c : k)
    (T : Module.Dual k (compactlySupported k G k)) : twist w (c • T) = c • twist w T := by
  simp [twist, smul_comm w c]

end Twist

variable [Group G]

section CommRing

variable [SeparatelyContinuousMul G] {k : Type*} [CommRing k] {χ : G →* kˣ}

/-- Twisting by `χ` undoes twisting by `χ⁻¹`. -/
private theorem twist_toLocallyConstant_inv (hχ : IsSmoothCharacter χ)
    (T : Module.Dual k (compactlySupported k G k)) :
    twist hχ.toLocallyConstant (twist hχ.inv.toLocallyConstant T) = T := by
  have h : hχ.toLocallyConstant * hχ.inv.toLocallyConstant = 1 := LocallyConstant.ext fun g ↦ by
    simp
  simp [twist, smul_smul, h]

/-- Twisting by `χ⁻¹` undoes twisting by `χ`. -/
private theorem twist_inv_toLocallyConstant (hχ : IsSmoothCharacter χ)
    (T : Module.Dual k (compactlySupported k G k)) :
    twist hχ.inv.toLocallyConstant (twist hχ.toLocallyConstant T) = T := by
  have h : hχ.inv.toLocallyConstant * hχ.toLocallyConstant = 1 := LocallyConstant.ext fun g ↦ by
    simp
  simp [twist, smul_smul, h]

/-- Multiplying by the values of `χ` turns the translate `g • f` into `χ(g)` times the translate of
the product: `χ · (g • f) = χ(g) (g • (χ · f))`. -/
private theorem smulLocallyConstant_compactlySupportedRep (hχ : IsSmoothCharacter χ) (g : G)
    (f : compactlySupported k G k) :
    smulLocallyConstant (compactlySupportedRep k G G k g f) hχ.toLocallyConstant =
      (χ g : k) • compactlySupportedRep k G G k g (smulLocallyConstant f hχ.toLocallyConstant) := by
  ext x
  simp only [smulLocallyConstant_apply, compactlySupportedRep_apply_coe,
    IsSmoothCharacter.coe_toLocallyConstant, smul_eq_mul, SetLike.val_smul, FunLike.coe_smul,
    Pi.smul_apply, map_mul, map_inv, Units.val_mul]
  rw [mul_left_comm, ← mul_assoc (χ g : k), Units.mul_inv, one_mul]

/-- Twisting a `χ`-eigendistribution by `χ` gives an invariant distribution. -/
private theorem twist_mem_invariants (hχ : IsSmoothCharacter χ)
    {T : Module.Dual k (compactlySupported k G k)}
    (hT : T ∈ (compactlySupportedRep k G G k).dual.charEigenspace χ) :
    twist hχ.toLocallyConstant T ∈ (compactlySupportedRep k G G k).dual.invariants := by
  refine Representation.mem_invariants_dual_iff.2 fun g f ↦ ?_
  rw [twist_apply, twist_apply, smulLocallyConstant_compactlySupportedRep hχ, map_smul,
    (mem_charEigenspace_dual_iff _ _).1 hT, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]

/-- Twisting an invariant distribution by `χ⁻¹` gives a `χ`-eigendistribution. -/
private theorem twist_inv_mem_charEigenspace (hχ : IsSmoothCharacter χ)
    {S : Module.Dual k (compactlySupported k G k)}
    (hS : S ∈ (compactlySupportedRep k G G k).dual.invariants) :
    twist hχ.inv.toLocallyConstant S ∈ (compactlySupportedRep k G G k).dual.charEigenspace χ := by
  refine (mem_charEigenspace_dual_iff _ _).2 fun g f ↦ ?_
  rw [twist_apply, twist_apply, smulLocallyConstant_compactlySupportedRep hχ.inv, map_smul,
    Representation.apply_of_mem_invariants_dual hS, smul_eq_mul, _root_.inv_apply]

/-- **Eigendistributions are twisted invariant distributions.** For a smooth character `χ`,
multiplying the test functions by the values of `χ`, `T ↦ (f ↦ T(f χ))`, is an isomorphism from
the `χ`-eigendistributions for the contragredient of left translation on `C_c^∞(G, k)` to the
invariant distributions, with inverse multiplication by the values of `χ⁻¹`. -/
def charEigenspaceDualEquivInvariants (hχ : IsSmoothCharacter χ) :
    (compactlySupportedRep k G G k).dual.charEigenspace χ ≃ₗ[k]
      (compactlySupportedRep k G G k).dual.invariants where
  toFun T := ⟨twist hχ.toLocallyConstant T, twist_mem_invariants hχ T.property⟩
  invFun S := ⟨twist hχ.inv.toLocallyConstant S, twist_inv_mem_charEigenspace hχ S.property⟩
  map_add' T T' := Subtype.ext <| by simp only [Submodule.coe_add, twist_add]
  map_smul' c T := Subtype.ext <| by simp only [Submodule.coe_smul, RingHom.id_apply, twist_smul]
  left_inv T := Subtype.ext (twist_inv_toLocallyConstant hχ T)
  right_inv S := Subtype.ext (twist_toLocallyConstant_inv hχ S)

/-- The invariant distribution attached to a `χ`-eigendistribution `T` evaluates `T` on `f χ`. -/
@[simp]
theorem charEigenspaceDualEquivInvariants_apply_apply (hχ : IsSmoothCharacter χ)
    (T : (compactlySupportedRep k G G k).dual.charEigenspace χ) (f : compactlySupported k G k) :
    (charEigenspaceDualEquivInvariants hχ T : Module.Dual k (compactlySupported k G k)) f =
      (T : Module.Dual k (compactlySupported k G k)) (smulLocallyConstant f hχ.toLocallyConstant) :=
  twist_apply _ _ f

/-- The `χ`-eigendistribution attached to an invariant distribution `S` evaluates `S` on
`f χ⁻¹`. -/
@[simp]
theorem charEigenspaceDualEquivInvariants_symm_apply_apply (hχ : IsSmoothCharacter χ)
    (S : (compactlySupportedRep k G G k).dual.invariants) (f : compactlySupported k G k) :
    ((charEigenspaceDualEquivInvariants hχ).symm S : Module.Dual k (compactlySupported k G k)) f =
      (S : Module.Dual k (compactlySupported k G k))
        (smulLocallyConstant f hχ.inv.toLocallyConstant) :=
  twist_apply _ _ f

end CommRing

section TopologicalGroup

variable [IsTopologicalGroup G] {k : Type*} [CommRing k] {χ : G →* kˣ}

/-- **The eigendistributions of a smooth character form a line.** If `G` has a compact open
subgroup of pro-order invertible in the nontrivial commutative ring `k`, the
`χ`-eigendistributions for the contragredient of left translation on `C_c^∞(G, k)` have
`Module.finrank` one over `k`. -/
theorem finrank_charEigenspace_dual_compactlySupportedRep [T2Space G] [Nontrivial k]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder k U₀)
    (hχ : IsSmoothCharacter χ) :
    Module.finrank k ((compactlySupportedRep k G G k).dual.charEigenspace χ) = 1 := by
  rw [(charEigenspaceDualEquivInvariants hχ).finrank_eq,
    ← (HaarMeasureWithValues.equivDualInvariants k G).finrank_eq,
    HaarMeasureWithValues.finrank_eq_one hU₀ h]

end TopologicalGroup

section Field

variable [IsTopologicalGroup G] {k : Type*} [Field k] {χ : G →* kˣ} {U₀ : OpenSubgroup G}

/-- **Uniqueness of eigendistributions.** If `G` has a compact open subgroup `U₀` of pro-order
invertible in the field `k` and `χ` is a smooth character, every `χ`-eigendistribution for the
contragredient of left translation on `C_c^∞(G, k)` is a multiple of any nonzero one. -/
theorem charEigenspace_dual_compactlySupportedRep_eq_span [T2Space G]
    (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder k U₀) (hχ : IsSmoothCharacter χ)
    {T₀ : Module.Dual k (compactlySupported k G k)}
    (hT₀ : T₀ ∈ (compactlySupportedRep k G G k).dual.charEigenspace χ) (h0 : T₀ ≠ 0) :
    (compactlySupportedRep k G G k).dual.charEigenspace χ = k ∙ T₀ := by
  refine le_antisymm (fun T hT ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hT₀)
  -- Multiplication by `χ` carries both `T` and `T₀` to invariant distributions, which are
  -- multiples of the normalised Haar integral.
  have hΦ := Function.LeftInverse.injective (twist_inv_toLocallyConstant hχ)
  obtain ⟨a, ha⟩ : ∃ a : k, twist hχ.toLocallyConstant T =
      a • (HaarMeasureWithValues.normalized k U₀ hU₀ h).integral :=
    ⟨_, HaarMeasureWithValues.eq_smul_integral_normalized_of_mem_invariants_dual hU₀ h
      (twist_mem_invariants hχ hT)⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : k, twist hχ.toLocallyConstant T₀ =
      a₀ • (HaarMeasureWithValues.normalized k U₀ hU₀ h).integral :=
    ⟨_, HaarMeasureWithValues.eq_smul_integral_normalized_of_mem_invariants_dual hU₀ h
      (twist_mem_invariants hχ hT₀)⟩
  have hne : a₀ ≠ 0 := by
    rintro rfl
    exact h0 (hΦ (by rw [ha₀, zero_smul, twist_zero]))
  refine Submodule.mem_span_singleton.2 ⟨a / a₀, hΦ ?_⟩
  rw [twist_smul, ha, ha₀, smul_smul, div_mul_cancel₀ _ hne]

end Field

/-! ### Integration against `ω dν` -/

section Integral

variable [MeasurableSpace G] [BorelSpace G]

/-- **Integration against `ω dν`**: the distribution `f ↦ ∫ f(x) ω(x) dν(x)` on the test functions
`C_c^∞(G, ℂ)`, for a measure `ν` that is finite on compact sets and a continuous character
`ω : G →ₜ* ℂˣ`. -/
def charIntegral (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (ω : G →ₜ* ℂˣ) :
    Module.Dual ℂ (compactlySupported ℂ G ℂ) where
  toFun f := ∫ x, (f : LocallyConstant G ℂ) x * ω x ∂ν
  map_add' f f' := by
    have hint (f : compactlySupported ℂ G ℂ) :
        Integrable (fun x ↦ (f : LocallyConstant G ℂ) x * ω x) ν :=
      ((f : LocallyConstant G ℂ).continuous.mul (Units.continuous_val.comp ω.continuous))
        |>.integrable_of_hasCompactSupport (mem_compactlySupported.1 f.property).mul_right
    simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, add_mul]
    exact integral_add (hint f) (hint f')
  map_smul' c f := by
    simp only [SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply]
    exact integral_const_mul c _

variable (ν : Measure G) (ω : G →ₜ* ℂˣ)

section FiniteMeasureOnCompacts

variable [IsFiniteMeasureOnCompacts ν]

@[simp]
theorem charIntegral_apply (f : compactlySupported ℂ G ℂ) :
    charIntegral ν ω f = ∫ x, (f : LocallyConstant G ℂ) x * ω x ∂ν :=
  (rfl)

/-- For the trivial character, `charIntegral` is integration against `ν`. -/
theorem charIntegral_one_apply (f : compactlySupported ℂ G ℂ) :
    charIntegral ν 1 f = ∫ x, (f : LocallyConstant G ℂ) x ∂ν := by
  simp

/-- Rescaling the measure by `c` rescales `charIntegral` by `c`. -/
theorem charIntegral_smul_measure (c : NNReal) :
    charIntegral (c • ν) ω = (c : ℂ) • charIntegral ν ω :=
  LinearMap.ext fun f ↦ by
    simp [integral_smul_nnreal_measure, NNReal.smul_def]

/-- **`ω dν` is an eigendistribution.** For a left-invariant `ν`,
`∫ f(g⁻¹ x) ω(x) dν(x) = ω(g) ∫ f(x) ω(x) dν(x)`: integration against `ω dν` is an
`ω⁻¹`-eigendistribution for the contragredient of left translation. -/
theorem charIntegral_mem_charEigenspace [ContinuousMul G] [ν.IsMulLeftInvariant] :
    charIntegral ν ω ∈
      (compactlySupportedRep ℂ G G ℂ).dual.charEigenspace (ω : G →* ℂˣ)⁻¹ := by
  refine (mem_charEigenspace_dual_iff _ _).2 fun g f ↦ ?_
  rw [_root_.inv_apply, inv_inv, charIntegral_apply, charIntegral_apply,
    ← integral_mul_left_eq_self _ g, ← integral_const_mul]
  congr 1
  ext x
  simp only [compactlySupportedRep_apply_coe, smul_eq_mul, inv_mul_cancel_left, map_mul,
    Units.val_mul, MonoidHom.coe_ofClass]
  ring

end FiniteMeasureOnCompacts

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [T2Space G]

/-- **`ω dν` is nonzero** for a Haar measure `ν`: it gives the indicator of a compact open subgroup
`U` on which `ω` is trivial the value `ν(U) > 0`. -/
theorem charIntegral_ne_zero [ν.IsHaarMeasure] : charIntegral ν ω ≠ 0 := by
  obtain ⟨U, hU, hUω⟩ :=
    (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := G)).mem_iff.1
      ((isSmoothCharacter_iff.1 ω.isSmoothCharacter).mem_nhds (Subgroup.one_mem _))
  intro h0
  have h := LinearMap.congr_fun h0 ⟨compactOpenIndicator (U.toCompactOpens hU) 1,
    compactOpenIndicator_mem_compactlySupported _ 1⟩
  have hint : (fun x ↦ (compactOpenIndicator (U.toCompactOpens hU) (1 : ℂ) : G → ℂ) x * ω x) =
      (U : Set G).indicator fun _ ↦ 1 := by
    ext x
    by_cases hx : x ∈ U
    · have hωx : ω x = 1 := MonoidHom.mem_ker.1 (hUω hx)
      rw [Set.indicator_of_mem hx, compactOpenIndicator_of_mem (by simpa using hx), hωx]
      simp
    · rw [Set.indicator_of_notMem hx, compactOpenIndicator_of_notMem (by simpa using hx),
        zero_mul]
  rw [charIntegral_apply, hint, integral_indicator_const _ U.isOpen.measurableSet] at h
  simp only [LinearMap.zero_apply, smul_eq_zero, one_ne_zero, or_false,
    measureReal_eq_zero_iff hU.measure_lt_top.ne] at h
  exact U.isOpen.measure_ne_zero ν ⟨1, U.one_mem⟩ h

/-- **The eigendistributions of `ω⁻¹` are the multiples of `ω dν`.** On a weakly locally compact
nonarchimedean group with Haar measure `ν`, the linear forms `T` on `C_c^∞(G, ℂ)` with
`T(f(g⁻¹ ·)) = ω(g) T(f)` for every `g` form the line spanned by `f ↦ ∫ f(x) ω(x) dν(x)`. -/
theorem charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral [ν.IsHaarMeasure] :
    (compactlySupportedRep ℂ G G ℂ).dual.charEigenspace (ω : G →* ℂˣ)⁻¹ =
      ℂ ∙ charIntegral ν ω := by
  obtain ⟨U₀, hU₀, -⟩ :=
    (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := G)).mem_iff.1
      Filter.univ_mem
  have : CompactSpace U₀ := isCompact_iff_compactSpace.1 hU₀
  exact charEigenspace_dual_compactlySupportedRep_eq_span hU₀ (hasUnitProOrder_of_algebra ℂ)
    ω.isSmoothCharacter.inv (charIntegral_mem_charEigenspace ν ω)
    (charIntegral_ne_zero ν ω)

end Integral

end TauCeti
