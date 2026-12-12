/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Hyperfunction.CompactSupport
public import TauCeti.Analysis.Complex.Germ.CauchyKernel
public import TauCeti.Topology.Sets.Compacts
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Complex.SeparationOfSingularities

/-!
# Köthe duality: analytic functionals on a compact subset of the plane

Let `K ⊆ ℂ` be compact. The space `A[K]` of germs along `K` of holomorphic functions
(`TauCeti.HolomorphicGermSpace K`) carries its inductive-limit topology, and its continuous linear
functionals are the *analytic functionals* carried by `K`. This file identifies them with the space
`O₀(ℂ ∖ K)` of holomorphic functions on `ℂ ∖ K` vanishing at infinity
(`TauCeti.Hyperfunction.zeroAtInftyHolomorphicSections K`), by the contour pairing

`⟨h, φ⟩ = ∮_Γ h(z) φ(z) dz`,

where `φ` is holomorphic on an open neighbourhood `U` of `K` and `Γ` is a cycle in `U ∖ K`,
null-homologous in `U` and winding once around every point of `K`; by Cauchy's theorem the integral
depends neither on the representative `φ` nor on the cycle `Γ`.

* `TauCeti.Hyperfunction.zeroAtInftyToGermDual K` is the pairing, as a complex-linear map
  `O₀(ℂ ∖ K) → A[K]′`, with its contour-integral formula
  `TauCeti.Hyperfunction.zeroAtInftyToGermDual_apply`.
* **Fantappiè inversion**: pairing `h` with the germ of the Cauchy kernel `z ↦ (w - z)⁻¹`
  (`TauCeti.HolomorphicGermSpace.cauchyKernel`) gives `2πi h(w)`
  (`TauCeti.Hyperfunction.zeroAtInftyToGermDual_cauchyKernel`), so the Fantappiè transform of the
  pairing with `h` is `h` (`TauCeti.Hyperfunction.fantappieTransform_zeroAtInftyToGermDual`). Hence
  the pairing is injective.
* Conversely, the **Fantappiè transform** `w ↦ (2πi)⁻¹ T((w - ·)⁻¹)` of an analytic functional
  `T` (`TauCeti.Hyperfunction.fantappieTransform`) is holomorphic off `K` and vanishes at infinity,
  and its pairing is `T`. Writing a germ as an `H^∞`-valued Cauchy integral of Cauchy kernels
  (`TauCeti.BoundedHolomorphicFunctions.eqOn_extend_integral_smul_cauchyKernel`) moves `T` inside
  the integral.
* `TauCeti.Hyperfunction.zeroAtInftyEquivGermDual K : O₀(ℂ ∖ K) ≃ₗ[ℂ] A[K]′` is the resulting
  **Köthe duality**, and `TauCeti.Hyperfunction.quotientEquivGermDual` composes it with
  `O₀(ℂ ∖ K) ≃ O(V ∖ K) / O(V)` (`TauCeti.Hyperfunction.zeroAtInftyEquiv`): the dual of `A[K]` is
  the space of singular parts along `K`, paired by the same contour integral
  (`TauCeti.Hyperfunction.quotientEquivGermDual_mk_apply`).
* The duality is natural: restricting singular parts to a smaller neighbourhood `V' ⊆ V` of `K`
  does not change their functionals (`TauCeti.Hyperfunction.quotientEquivGermDual_mapQ`), and for
  compact `K ⊆ L ⊆ V` the map `O(V ∖ K) / O(V) → O(V ∖ L) / O(V)` restricting to `V ∖ L` is the
  transpose of the restriction of germs `A[L] → A[K]`
  (`TauCeti.Hyperfunction.quotientEquivGermDual_mk_holomorphicRestrict`).

For `K` contained in the real line, `O₀(ℂ ∖ K)` is the space of one-dimensional hyperfunctions
supported in `K` (`TauCeti.Hyperfunction.zeroAtInftyEquivSupported`), so this is the
one-dimensional case of the duality between hyperfunctions with compact support and analytic
functionals. With this normalization the class of `z^(-k-1)` pairs with the germ of `z^m` to
`2πi δ_(km)` when `K = {0}`.

## References

* G. Köthe, *Dualität in der Funktionentheorie*, J. Reine Angew. Math. **191** (1953), 30–49.
* H. Komatsu, *An introduction to the theory of hyperfunctions*, in *Hyperfunctions and
  pseudo-differential equations*, Lecture Notes in Mathematics 287 (1973), 3–40, §1.
* A. Kaneko, *Introduction to hyperfunctions*, Chapter 1.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace TauCeti.Contour
open scoped Interval Real

namespace TauCeti

namespace Hyperfunction

open HolomorphicGermSpace

variable {K : Compacts ℂ}

/-- A representative of a germ along `K`: a function `f` holomorphic on an open neighbourhood `U` of
`K` with germ `g`, together with a cycle `Γ` in `U ∖ K`, null-homologous in `U` and winding once
around every point of `K`. -/
private structure GermData (K : Compacts ℂ) (g : HolomorphicGermSpace (K : Set ℂ)) where
  /-- The open neighbourhood of `K` on which the representative is defined. -/
  U : Set ℂ
  /-- The representative function. -/
  f : ℂ → ℂ
  /-- The cycle around `K`. -/
  Γ : Cycle
  isOpen : IsOpen U
  subset : (K : Set ℂ) ⊆ U
  differentiableOn : DifferentiableOn ℂ f U
  toGerm_eq : toGerm g = (f : Germ (𝓝ˢ (K : Set ℂ)) ℂ)
  isIn : Γ.IsIn (U \ K)
  isNullHomologous : Γ.IsNullHomologous U
  windingNumber_eq : ∀ z ∈ (K : Set ℂ), Cycle.windingNumber z Γ = 1

/-- A representative of a germ on an open neighbourhood of `K`, completed by a cycle. -/
private def GermData.ofOpen {g : HolomorphicGermSpace (K : Set ℂ)} {U : Set ℂ} (hU : IsOpen U)
    (hKU : (K : Set ℂ) ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hfg : toGerm g = f) :
    GermData K g :=
  have hΓ := K.isCompact.exists_cycle_windingNumber_eq_one hU hKU
  { U := U, f := f, Γ := hΓ.choose, isOpen := hU, subset := hKU, differentiableOn := hf,
    toGerm_eq := hfg, isIn := hΓ.choose_spec.1, isNullHomologous := hΓ.choose_spec.2.1,
    windingNumber_eq := hΓ.choose_spec.2.2 }

private theorem nonempty_germData (g : HolomorphicGermSpace (K : Set ℂ)) :
    Nonempty (GermData K g) := by
  obtain ⟨U, f, hU, hKU, hf, hfg⟩ :=
    mem_holomorphicGerms_iff_exists_open.1 (equivHolomorphicGerms g).property
  exact ⟨.ofOpen hU hKU hf (by rw [← coe_equivHolomorphicGerms, hfg])⟩

/-- **Independence of the representative and of the cycle.** For `h` holomorphic off `K`, the
contour integral `∮_Γ h f` is the same for all representatives `(U, f, Γ)` of a germ along `K`. -/
private theorem integral_mul_eq_of_germData {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (K : Set ℂ)ᶜ) {g : HolomorphicGermSpace (K : Set ℂ)}
    (p q : GermData K g) :
    Cycle.integral (fun z ↦ h z * p.f z) p.Γ = Cycle.integral (fun z ↦ h z * q.f z) q.Γ := by
  obtain ⟨W, hW, hKW, hWf⟩ :=
    mem_nhdsSet_iff_exists.1 (Germ.coe_eq.1 (p.toGerm_eq.symm.trans q.toGerm_eq))
  -- A common cycle in `U₁ ∩ U₂ ∩ W`, where the two representatives agree.
  obtain ⟨Γ, hΓ, hΓU, hΓK⟩ := K.isCompact.exists_cycle_windingNumber_eq_one
    ((p.isOpen.inter q.isOpen).inter hW) (subset_inter (subset_inter p.subset q.subset) hKW)
  have step : ∀ r : GermData K g, p.U ∩ q.U ∩ W ⊆ r.U →
      Cycle.integral (fun z ↦ h z * r.f z) r.Γ = Cycle.integral (fun z ↦ h z * r.f z) Γ :=
    fun r hsub ↦ Cycle.integral_eq_of_windingNumber_eq r.isOpen K.isCompact.isClosed
      ((hh.mono (sdiff_subset_compl _ _)).mul (r.differentiableOn.mono sdiff_subset)) r.isIn
      (hΓ.mono (sdiff_subset_sdiff_left hsub)) r.isNullHomologous (hΓU.mono hsub)
      fun z hz ↦ (r.windingNumber_eq z hz).trans (hΓK z hz).symm
  rw [step p (inter_subset_left.trans inter_subset_left),
    step q (inter_subset_left.trans inter_subset_right)]
  exact Cycle.integral_congr fun z hz ↦ by
    rw [hWf ((Cycle.isIn_iff.1 hΓ hz).1.2 : z ∈ W)]

/-- The pairing of `h` with a germ along `K`, computed on a chosen representative. -/
private def pairing (K : Compacts ℂ) (h : ℂ → ℂ) (g : HolomorphicGermSpace (K : Set ℂ)) : ℂ :=
  Cycle.integral (fun z ↦ h z * (nonempty_germData g).some.f z) (nonempty_germData g).some.Γ

private theorem pairing_eq {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (K : Set ℂ)ᶜ)
    {g : HolomorphicGermSpace (K : Set ℂ)} (p : GermData K g) :
    pairing K h g = Cycle.integral (fun z ↦ h z * p.f z) p.Γ :=
  integral_mul_eq_of_germData hh _ p

/-- Off `K` an element of `O₀(ℂ ∖ K)` is holomorphic. -/
private theorem differentiableOn_compl (h : zeroAtInftyHolomorphicSections K) :
    DifferentiableOn ℂ (h : ℂ → ℂ) (K : Set ℂ)ᶜ :=
  (mem_zeroAtInftyHolomorphicSections_iff_differentiableOn.1 h.property).1

/-- On the trace of a cycle off `K`, the product of `h` with a representative is continuous. -/
private theorem continuousOn_mul_of_germData (h : zeroAtInftyHolomorphicSections K)
    {g : HolomorphicGermSpace (K : Set ℂ)} (p : GermData K g) :
    ContinuousOn (fun z ↦ (h : ℂ → ℂ) z * p.f z) (Cycle.trace p.Γ) :=
  have htr := Cycle.isIn_iff.1 p.isIn
  ((differentiableOn_compl h).continuousOn.mono fun _ hz ↦ (htr hz).2).mul
    (p.differentiableOn.continuousOn.mono fun _ hz ↦ (htr hz).1)

private theorem pairing_add (h : zeroAtInftyHolomorphicSections K)
    (g₁ g₂ : HolomorphicGermSpace (K : Set ℂ)) :
    pairing K h (g₁ + g₂) = pairing K h g₁ + pairing K h g₂ := by
  obtain ⟨p₁⟩ := nonempty_germData g₁
  obtain ⟨p₂⟩ := nonempty_germData g₂
  let p : GermData K (g₁ + g₂) := .ofOpen (p₁.isOpen.inter p₂.isOpen)
    (subset_inter p₁.subset p₂.subset)
    ((p₁.differentiableOn.mono inter_subset_left).add (p₂.differentiableOn.mono inter_subset_right))
    (by rw [map_add, p₁.toGerm_eq, p₂.toGerm_eq, Germ.coe_add])
  -- Both summands, represented on the common neighbourhood and cycle of `p`.
  let q₁ : GermData K g₁ :=
    { p with
      f := p₁.f
      differentiableOn := p₁.differentiableOn.mono inter_subset_left
      toGerm_eq := p₁.toGerm_eq }
  let q₂ : GermData K g₂ :=
    { p with
      f := p₂.f
      differentiableOn := p₂.differentiableOn.mono inter_subset_right
      toGerm_eq := p₂.toGerm_eq }
  have hh := differentiableOn_compl h
  rw [pairing_eq hh p, pairing_eq hh q₁, pairing_eq hh q₂,
    ← Cycle.integral_add (continuousOn_mul_of_germData h q₁) (continuousOn_mul_of_germData h q₂)]
  exact Cycle.integral_congr fun z _ ↦ mul_add _ _ _

private theorem pairing_smul (h : zeroAtInftyHolomorphicSections K) (c : ℂ)
    (g : HolomorphicGermSpace (K : Set ℂ)) : pairing K h (c • g) = c • pairing K h g := by
  obtain ⟨p⟩ := nonempty_germData g
  let q : GermData K (c • g) :=
    { p with
      f := c • p.f
      differentiableOn := p.differentiableOn.const_smul c
      toGerm_eq := by rw [map_smul, p.toGerm_eq, Germ.coe_smul] }
  have hh := differentiableOn_compl h
  rw [pairing_eq hh q, pairing_eq hh p, ← Cycle.integral_smul]
  exact Cycle.integral_congr fun z _ ↦ mul_left_comm _ c _

/-- The pairing with `h`, as a linear functional on `A[K]`. -/
private def pairingₗ (h : zeroAtInftyHolomorphicSections K) :
    HolomorphicGermSpace (K : Set ℂ) →ₗ[ℂ] ℂ where
  toFun := pairing K h
  map_add' := pairing_add h
  map_smul' := pairing_smul h

private theorem pairingₗ_apply (h : zeroAtInftyHolomorphicSections K)
    (g : HolomorphicGermSpace (K : Set ℂ)) : pairingₗ h g = pairing K h g :=
  (rfl)

/-- The pairing with `h` is continuous for the inductive-limit topology: on each stage `H^∞(U)` it
is bounded by the length of a fixed cycle times the supremum of `|h|` on it. -/
private theorem continuous_pairingₗ (h : zeroAtInftyHolomorphicSections K) :
    Continuous (pairingₗ h) := by
  refine (continuous_iff_continuous_comp_ofBounded _).2 fun U hKU ↦ ?_
  obtain ⟨Γ, hΓ, hΓU, hΓK⟩ := K.isCompact.exists_cycle_windingNumber_eq_one U.isOpen hKU
  have htr := Cycle.isIn_iff.1 hΓ
  obtain ⟨M, hM⟩ := (Cycle.isCompact_trace Γ).exists_bound_of_continuousOn
    ((differentiableOn_compl h).continuousOn.mono fun _ hz ↦ (htr hz).2)
  refine AddMonoidHomClass.continuous_of_bound ((pairingₗ h).comp (ofBounded hKU).toLinearMap)
    ((∑ γ ∈ FreeAddCommGroup.support Γ, |(FreeAddCommGroup.coeff γ Γ : ℝ)| *
      ∫ t in Ι γ.a γ.b, ‖deriv γ t‖) * M) fun f ↦ ?_
  let p : GermData K (ofBounded hKU f) :=
    ⟨U, BoundedHolomorphicFunctions.extend f, Γ, U.isOpen, hKU,
      BoundedHolomorphicFunctions.differentiableOn_extend f, toGerm_ofBounded hKU f, hΓ, hΓU, hΓK⟩
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, mul_assoc, pairingₗ_apply,
    pairing_eq (differentiableOn_compl h) p]
  refine Cycle.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (hM z hz) (BoundedHolomorphicFunctions.norm_extend_apply_le f z) (norm_nonneg _)
    ((norm_nonneg _).trans (hM z hz))

private theorem pairing_add_left (h₁ h₂ : zeroAtInftyHolomorphicSections K)
    (g : HolomorphicGermSpace (K : Set ℂ)) :
    pairing K (↑(h₁ + h₂) : ℂ → ℂ) g = pairing K h₁ g + pairing K h₂ g := by
  obtain ⟨p⟩ := nonempty_germData g
  rw [pairing_eq (differentiableOn_compl (h₁ + h₂)) p, pairing_eq (differentiableOn_compl h₁) p,
    pairing_eq (differentiableOn_compl h₂) p, ← Cycle.integral_add
    (continuousOn_mul_of_germData h₁ p) (continuousOn_mul_of_germData h₂ p)]
  simp only [Submodule.coe_add, Pi.add_apply, add_mul]

private theorem pairing_smul_left (c : ℂ) (h : zeroAtInftyHolomorphicSections K)
    (g : HolomorphicGermSpace (K : Set ℂ)) :
    pairing K (↑(c • h) : ℂ → ℂ) g = c • pairing K h g := by
  obtain ⟨p⟩ := nonempty_germData g
  rw [pairing_eq (differentiableOn_compl (c • h)) p, pairing_eq (differentiableOn_compl h) p,
    ← Cycle.integral_smul]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **The analytic functional of a holomorphic function vanishing at infinity.** For compact
`K ⊆ ℂ` and `h ∈ O₀(ℂ ∖ K)`, the continuous linear functional on `A[K]` sending the germ of `f`,
holomorphic on an open neighbourhood `U` of `K`, to `∮_Γ h(z) f(z) dz`, for any cycle `Γ` in
`U ∖ K` that is null-homologous in `U` and winds once around every point of `K`
(`TauCeti.Hyperfunction.zeroAtInftyToGermDual_apply`). -/
def zeroAtInftyToGermDual (K : Compacts ℂ) :
    zeroAtInftyHolomorphicSections K →ₗ[ℂ] StrongDual ℂ (HolomorphicGermSpace (K : Set ℂ)) where
  toFun h := ⟨pairingₗ h, continuous_pairingₗ h⟩
  map_add' h₁ h₂ := ContinuousLinearMap.ext (pairing_add_left h₁ h₂)
  map_smul' c h := ContinuousLinearMap.ext (pairing_smul_left c h)

/-- **The pairing is a contour integral.** If `f` is holomorphic on an open neighbourhood `U` of
`K` and has germ `g` along `K`, and `Γ` is a cycle in `U ∖ K`, null-homologous in `U` and winding
once around every point of `K`, then `⟨h, g⟩ = ∮_Γ h(z) f(z) dz`. -/
theorem zeroAtInftyToGermDual_apply (h : zeroAtInftyHolomorphicSections K)
    {g : HolomorphicGermSpace (K : Set ℂ)} {U : Set ℂ} (hU : IsOpen U) (hKU : (K : Set ℂ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hfg : toGerm g = f) {Γ : Cycle}
    (hΓ : Γ.IsIn (U \ K)) (hΓU : Γ.IsNullHomologous U)
    (hΓK : ∀ z ∈ (K : Set ℂ), Cycle.windingNumber z Γ = 1) :
    zeroAtInftyToGermDual K h g = Cycle.integral (fun z ↦ (h : ℂ → ℂ) z * f z) Γ :=
  pairing_eq (differentiableOn_compl h) ⟨U, f, Γ, hU, hKU, hf, hfg, hΓ, hΓU, hΓK⟩

/-- **Fantappiè inversion.** Pairing `h ∈ O₀(ℂ ∖ K)` with the germ of the Cauchy kernel
`z ↦ (w - z)⁻¹` gives `2πi h(w)`. For `w ∈ K` both sides vanish. -/
@[simp]
theorem zeroAtInftyToGermDual_cauchyKernel (h : zeroAtInftyHolomorphicSections K) (w : ℂ) :
    zeroAtInftyToGermDual K h (cauchyKernel K w) = 2 * π * I * (h : ℂ → ℂ) w := by
  obtain ⟨hd, hK, hlim⟩ := mem_zeroAtInftyHolomorphicSections_iff_differentiableOn.1 h.property
  by_cases hw : w ∈ (K : Set ℂ)
  · rw [cauchyKernel_of_mem hw, map_zero, hK w hw, mul_zero]
  have hKU : (K : Set ℂ) ⊆ {w}ᶜ := fun z hz hzw ↦ hw (hzw ▸ hz)
  obtain ⟨Γ, hΓ, hΓU, hΓK⟩ :=
    K.isCompact.exists_cycle_windingNumber_eq_one isOpen_compl_singleton hKU
  have hwΓ : w ∉ Cycle.trace Γ := fun hwΓ ↦ (Cycle.isIn_iff.1 hΓ hwΓ).1 rfl
  rw [zeroAtInftyToGermDual_apply h isOpen_compl_singleton hKU (f := fun z ↦ (w - z)⁻¹)
    (analyticOnNhd_sub_inv_iff.2 (by simp)).differentiableOn
    (toGerm_cauchyKernel hw) hΓ hΓU hΓK]
  have hneg : (fun z ↦ (h : ℂ → ℂ) z * (w - z)⁻¹) = fun z ↦ (-1 : ℂ) • ((h : ℂ → ℂ) z / (z - w)) :=
    funext fun z ↦ by rw [← neg_sub z w, inv_neg, div_eq_mul_inv]; simp
  rw [hneg, Cycle.integral_smul, K.isCompact.isClosed.integral_div_sub_eq_of_windingNumber_eq_zero
    isOpen_compl_singleton (g := fun _ ↦ 0) (differentiableOn_const 0) hd hlim
    (fun z _ ↦ by simp) hΓ hΓU hΓK hwΓ (Cycle.isNullHomologous_iff.1 hΓU w (by simp))]
  simp

/-- The pairing `O₀(ℂ ∖ K) → A[K]′` is injective: by Fantappiè inversion, `h` is recovered from
its values on the germs of Cauchy kernels. -/
theorem zeroAtInftyToGermDual_injective (K : Compacts ℂ) :
    Function.Injective (zeroAtInftyToGermDual K) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh ↦ Subtype.ext (funext fun w ↦ ?_)
  have := zeroAtInftyToGermDual_cauchyKernel h w
  rw [hh] at this
  simpa [Real.pi_ne_zero, I_ne_zero, eq_comm] using this

/-- The **Fantappiè transform** `w ↦ (2πi)⁻¹ T((w - ·)⁻¹)` of an analytic functional `T` carried by
`K`: `(2πi)⁻¹` times the value of `T` on the germ of the Cauchy kernel with pole `w`. It vanishes on
`K`. -/
def fantappieTransform (K : Set ℂ) (T : StrongDual ℂ (HolomorphicGermSpace K)) (w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * T (cauchyKernel K w)

theorem fantappieTransform_def (K : Set ℂ) (T : StrongDual ℂ (HolomorphicGermSpace K)) (w : ℂ) :
    fantappieTransform K T w = (2 * π * I)⁻¹ * T (cauchyKernel K w) :=
  (rfl)

/-- The Fantappiè transform vanishes on `K`. -/
@[simp]
theorem fantappieTransform_of_mem {K : Set ℂ} (T : StrongDual ℂ (HolomorphicGermSpace K)) {w : ℂ}
    (hw : w ∈ K) : fantappieTransform K T w = 0 := by
  rw [fantappieTransform, cauchyKernel_of_mem hw, map_zero, mul_zero]

/-- **Fantappiè inversion.** The Fantappiè transform of the contour pairing with
`h ∈ O₀(ℂ ∖ K)` is `h`. -/
@[simp]
theorem fantappieTransform_zeroAtInftyToGermDual (h : zeroAtInftyHolomorphicSections K) :
    fantappieTransform K (zeroAtInftyToGermDual K h) = h := by
  ext w
  rw [fantappieTransform_def, zeroAtInftyToGermDual_cauchyKernel, ← mul_assoc,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), one_mul]

/-- On a neighbourhood `U` of `K`, the Fantappiè transform is computed by the bounded Cauchy
kernel on `U`. -/
private theorem fantappieTransform_eq_ofBounded {K : Set ℂ}
    (T : StrongDual ℂ (HolomorphicGermSpace K)) {U : Opens ℂ} (hKU : K ⊆ U)
    {w : ℂ} (hw : w ∉ closure (U : Set ℂ)) :
    fantappieTransform K T w =
      (2 * π * I)⁻¹ * T (ofBounded hKU (BoundedHolomorphicFunctions.cauchyKernel U w)) := by
  rw [fantappieTransform, ofBounded_cauchyKernel hKU hw]

/-- The Fantappiè transform of an analytic functional carried by a closed set `K` is holomorphic
off `K`. -/
theorem differentiableOn_fantappieTransform {K : Set ℂ} (hK : IsClosed K)
    (T : StrongDual ℂ (HolomorphicGermSpace K)) :
    DifferentiableOn ℂ (fantappieTransform K T) Kᶜ := by
  intro w₀ hw₀
  obtain ⟨r, hr, hrK⟩ := nhds_basis_closedBall.mem_iff.1 (hK.isOpen_compl.mem_nhds hw₀)
  -- Near `w₀`, the transform is `T` applied to the bounded Cauchy kernel on the complement of a
  -- closed disc about `w₀`.
  let U : Opens ℂ := ⟨(closedBall w₀ r)ᶜ, isClosed_closedBall.isOpen_compl⟩
  have hKU : K ⊆ U := fun z hz hzr ↦ hrK hzr hz
  have hcl : ∀ w ∈ ball w₀ r, w ∉ closure (U : Set ℂ) := fun w hw hcl ↦
    (closure_minimal (compl_subset_compl.2 ball_subset_closedBall) isOpen_ball.isClosed_compl
      hcl) hw
  have hdiff : DifferentiableAt ℂ (fun w ↦ (2 * π * I)⁻¹ *
      T (ofBounded hKU (BoundedHolomorphicFunctions.cauchyKernel U w))) w₀ :=
    ((T.comp (ofBounded hKU)).differentiableAt.comp w₀
      (BoundedHolomorphicFunctions.differentiableAt_cauchyKernel
        (hcl w₀ (mem_ball_self hr)))).const_mul _
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds w₀ hr] with w hw
  exact fantappieTransform_eq_ofBounded T hKU (hcl w hw)

/-- The Fantappiè transform of an analytic functional carried by a bounded set `K` vanishes at
infinity. -/
theorem tendsto_fantappieTransform_cocompact {K : Set ℂ} (hK : Bornology.IsBounded K)
    (T : StrongDual ℂ (HolomorphicGermSpace K)) :
    Tendsto (fantappieTransform K T) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hK.subset_ball 0
  let U : Opens ℂ := ⟨ball 0 (max R 1), isOpen_ball⟩
  have hKU : K ⊆ U := hR.trans (ball_subset_ball (le_max_left _ _))
  set L := T.comp (ofBounded hKU)
  set ρ := max R 1
  -- For `‖w‖ > ρ`, the bounded Cauchy kernel on the disc `U` has norm at most `(‖w‖ - ρ)⁻¹`.
  have hbound : ∀ w : ℂ, ρ < ‖w‖ → ‖fantappieTransform K T w‖ ≤
      ‖(2 * π * I)⁻¹‖ * (‖L‖ * (‖w‖ - ρ)⁻¹) := fun w hw ↦ by
    have hcl : w ∉ closure (U : Set ℂ) := fun hcl ↦ by
      have := closure_ball_subset_closedBall hcl
      rw [mem_closedBall_zero_iff] at this
      linarith
    have hinf : ‖w‖ - ρ ≤ infDist w (U : Set ℂ) :=
      (le_infDist ⟨0, mem_ball_self (by positivity)⟩).2 fun z hz ↦ by
        have := norm_sub_norm_le w z
        rw [mem_ball_zero_iff] at hz
        rw [dist_eq_norm]
        linarith
    rw [fantappieTransform_eq_ofBounded T hKU hcl, norm_mul]
    refine mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((BoundedHolomorphicFunctions.norm_cauchyKernel_le U w).trans
        (inv_anti₀ (sub_pos.2 hw) hinf)) (norm_nonneg _))) (norm_nonneg _)
  refine squeeze_zero_norm' ?_ (by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-ρ)
      (tendsto_norm_cocompact_atTop))).const_mul ‖L‖ |>.const_mul ‖(2 * π * I)⁻¹‖)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop ρ] with w hw
  simpa [sub_eq_add_neg] using hbound w hw

/-- The Fantappiè transform of an analytic functional carried by `K` lies in `O₀(ℂ ∖ K)`. -/
theorem fantappieTransform_mem (K : Compacts ℂ)
    (T : StrongDual ℂ (HolomorphicGermSpace (K : Set ℂ))) :
    fantappieTransform K T ∈ zeroAtInftyHolomorphicSections K :=
  mem_zeroAtInftyHolomorphicSections_iff_differentiableOn.2
    ⟨differentiableOn_fantappieTransform K.isCompact.isClosed T,
      fun _ hw ↦ fantappieTransform_of_mem T hw,
      tendsto_fantappieTransform_cocompact K.isCompact.isBounded T⟩

/-- An analytic functional applied to the germ of an `H^∞`-valued Cauchy integral is the contour
integral of its Fantappiè transform against the integrand. -/
private theorem apply_ofBounded_integral_eq {K : Set ℂ}
    (T : StrongDual ℂ (HolomorphicGermSpace K)) {V : Opens ℂ} (hKV : K ⊆ V) {f : ℂ → ℂ}
    {Γ : Cycle} (hf : ContinuousOn f (Cycle.trace Γ))
    (hΓ : Cycle.trace Γ ⊆ (closure (V : Set ℂ))ᶜ) :
    T (ofBounded hKV ((2 * π * I)⁻¹ •
      Cycle.integral (fun ζ ↦ f ζ • BoundedHolomorphicFunctions.cauchyKernel V ζ) Γ)) =
      Cycle.integral (fun ζ ↦ fantappieTransform K T ζ * f ζ) Γ := by
  have hcont : ContinuousOn (fun ζ ↦ f ζ • BoundedHolomorphicFunctions.cauchyKernel V ζ)
      (Cycle.trace Γ) :=
    hf.smul ((BoundedHolomorphicFunctions.differentiableOn_cauchyKernel V).continuousOn.mono hΓ)
  -- `T ∘ ofBounded` is a continuous linear functional on the Banach space `H^∞(V)`.
  have hcomm : T (ofBounded hKV
      (Cycle.integral (fun ζ ↦ f ζ • BoundedHolomorphicFunctions.cauchyKernel V ζ) Γ)) =
      Cycle.integral
        (fun ζ ↦ T (ofBounded hKV (f ζ • BoundedHolomorphicFunctions.cauchyKernel V ζ))) Γ :=
    (Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
      (T.comp (ofBounded hKV))).symm
  have hcongr : Cycle.integral
      (fun ζ ↦ T (ofBounded hKV (f ζ • BoundedHolomorphicFunctions.cauchyKernel V ζ))) Γ =
      Cycle.integral (fun ζ ↦ (2 * π * I) • (fantappieTransform K T ζ * f ζ)) Γ :=
    Cycle.integral_congr fun ζ hζ ↦ by
      rw [map_smul, map_smul, fantappieTransform_eq_ofBounded T hKV (hΓ hζ), smul_eq_mul,
        smul_eq_mul]
      field_simp
  rw [map_smul, map_smul, hcomm, hcongr, Cycle.integral_smul,
    inv_smul_smul₀ (by simp [Real.pi_ne_zero, I_ne_zero])]

/-- **Every analytic functional is a contour pairing.** The pairing of the Fantappiè transform of
an analytic functional `T` carried by `K` is `T`. -/
theorem zeroAtInftyToGermDual_fantappieTransform (K : Compacts ℂ)
    (T : StrongDual ℂ (HolomorphicGermSpace (K : Set ℂ))) :
    zeroAtInftyToGermDual K ⟨_, fantappieTransform_mem K T⟩ = T := by
  ext g
  obtain ⟨U, f, hU, hKU, hf, hfg⟩ :=
    mem_holomorphicGerms_iff_exists_open.1 (equivHolomorphicGerms g).property
  rw [coe_equivHolomorphicGerms] at hfg
  -- Shrink to a relatively compact neighbourhood `V` of `K` and a cycle around its closure.
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure K.isCompact hU hKU
  obtain ⟨Γ, hΓ, hΓU, hΓK⟩ := hVc.exists_cycle_windingNumber_eq_one hU hVU
  have htr := Cycle.isIn_iff.1 hΓ
  -- The germ `g` is the germ of the `H^∞(V)`-valued Cauchy integral of `f`.
  have hgF : g = ofBounded (U := ⟨V, hV⟩) hKV ((2 * π * I)⁻¹ • Cycle.integral
      (fun ζ ↦ f ζ • BoundedHolomorphicFunctions.cauchyKernel ⟨V, hV⟩ ζ) Γ) := by
    ext1
    rw [toGerm_ofBounded, ← hfg, Germ.coe_eq]
    exact eventuallyEq_of_mem (hV.mem_nhdsSet.2 hKV)
      (BoundedHolomorphicFunctions.eqOn_extend_integral_smul_cauchyKernel hU hf hΓ hΓU
        fun z hz ↦ hΓK z (subset_closure hz)).symm
  rw [zeroAtInftyToGermDual_apply _ hU hKU hf hfg.symm
    (hΓ.mono (sdiff_subset_sdiff_right (hKV.trans subset_closure))) hΓU
    fun z hz ↦ hΓK z (subset_closure (hKV hz)), hgF,
    apply_ofBounded_integral_eq T _ (hf.continuousOn.mono fun ζ hζ ↦ (htr hζ).1)
      fun ζ hζ ↦ (htr hζ).2]

/-- **Köthe duality.** For compact `K ⊆ ℂ`, the contour pairing identifies the space `O₀(ℂ ∖ K)`
of holomorphic functions on `ℂ ∖ K` vanishing at infinity with the space of analytic functionals
carried by `K`, the continuous dual of `A[K]`. Its inverse is the Fantappiè transform
(`TauCeti.Hyperfunction.coe_zeroAtInftyEquivGermDual_symm_apply`). -/
def zeroAtInftyEquivGermDual (K : Compacts ℂ) :
    zeroAtInftyHolomorphicSections K ≃ₗ[ℂ] StrongDual ℂ (HolomorphicGermSpace (K : Set ℂ)) :=
  LinearEquiv.ofBijective (zeroAtInftyToGermDual K)
    ⟨zeroAtInftyToGermDual_injective K, fun T ↦ ⟨_, zeroAtInftyToGermDual_fantappieTransform K T⟩⟩

@[simp]
theorem zeroAtInftyEquivGermDual_apply (h : zeroAtInftyHolomorphicSections K) :
    zeroAtInftyEquivGermDual K h = zeroAtInftyToGermDual K h :=
  (rfl)

@[simp]
theorem coe_zeroAtInftyEquivGermDual_symm_apply
    (T : StrongDual ℂ (HolomorphicGermSpace (K : Set ℂ))) :
    ((zeroAtInftyEquivGermDual K).symm T : ℂ → ℂ) = fantappieTransform K T := by
  exact congrArg Subtype.val ((LinearEquiv.symm_apply_eq (zeroAtInftyEquivGermDual K)).2
    (zeroAtInftyToGermDual_fantappieTransform K T).symm)

/-- **Cauchy duality for singular parts.** For compact `K` contained in an open `V ⊆ ℂ`, the
quotient `O(V ∖ K) / O(V)` of holomorphic functions on `V ∖ K` by those extending across `K` is
the space of analytic functionals carried by `K`, by the contour pairing
(`TauCeti.Hyperfunction.quotientEquivGermDual_mk_apply`). -/
def quotientEquivGermDual {V : Opens ℂ} (hKV : (K : Set ℂ) ⊆ V) :
    (holomorphicSections (V ⊓ K.toCloseds.compl) ⧸ throughCompact K V) ≃ₗ[ℂ]
      StrongDual ℂ (HolomorphicGermSpace (K : Set ℂ)) :=
  (zeroAtInftyEquiv hKV).symm.trans (zeroAtInftyEquivGermDual K)

/-- The singular part corresponding to an analytic functional `T` is the class of the restriction
to `V ∖ K` of its Fantappiè transform. -/
theorem quotientEquivGermDual_symm_apply {V : Opens ℂ} (hKV : (K : Set ℂ) ⊆ V)
    (T : StrongDual ℂ (HolomorphicGermSpace (K : Set ℂ))) :
    (quotientEquivGermDual hKV).symm T =
      zeroAtInftyToQuotient K V ⟨fantappieTransform K T, fantappieTransform_mem K T⟩ := by
  rw [quotientEquivGermDual, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    zeroAtInftyEquiv_apply]
  congr 1
  exact Subtype.ext (coe_zeroAtInftyEquivGermDual_symm_apply T)

/-- The pairing of the class of `f ∈ O(V ∖ K)` with the germ of `φ`, holomorphic on an open
neighbourhood `U` of `K`, is `∮_Γ f(z) φ(z) dz` for any cycle `Γ` in `(U ∩ V) ∖ K`,
null-homologous in `U ∩ V` and winding once around every point of `K`. -/
theorem quotientEquivGermDual_mk_apply {V : Opens ℂ} (hKV : (K : Set ℂ) ⊆ V)
    (f : holomorphicSections (V ⊓ K.toCloseds.compl)) {g : HolomorphicGermSpace (K : Set ℂ)}
    {U : Set ℂ} (hU : IsOpen U) (hKU : (K : Set ℂ) ⊆ U) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hφg : toGerm g = φ) {Γ : Cycle}
    (hΓ : Γ.IsIn ((U ∩ V) \ K)) (hΓU : Γ.IsNullHomologous (U ∩ V))
    (hΓK : ∀ z ∈ (K : Set ℂ), Cycle.windingNumber z Γ = 1) :
    quotientEquivGermDual hKV (Submodule.Quotient.mk f) g =
      Cycle.integral (fun z ↦ (f : ℂ → ℂ) z * φ z) Γ := by
  set h := (zeroAtInftyEquiv hKV).symm (Submodule.Quotient.mk f)
  -- `f = h - g₀` on `V ∖ K`, with `g₀` holomorphic on `V`.
  have hq : zeroAtInftyToQuotient K V h = Submodule.Quotient.mk f := by
    rw [← zeroAtInftyEquiv_apply hKV]
    exact (zeroAtInftyEquiv hKV).apply_symm_apply _
  rw [zeroAtInftyToQuotient_apply, Submodule.Quotient.eq, mem_throughCompact_iff] at hq
  obtain ⟨g₀, hg₀, hg₀f⟩ := hq
  have hg₀d : DifferentiableOn ℂ g₀ V := (mem_holomorphicSections_iff.mp hg₀).1
  have htr := Cycle.isIn_iff.1 hΓ
  have hUV : IsOpen (U ∩ V) := hU.inter V.isOpen
  have hf : Cycle.integral (fun z ↦ (f : ℂ → ℂ) z * φ z) Γ =
      Cycle.integral (fun z ↦ (h : ℂ → ℂ) z * φ z - g₀ z * φ z) Γ :=
    Cycle.integral_congr fun z hz ↦ by
      have hz' : z ∈ (V : Set ℂ) \ K := ⟨(htr hz).1.2, (htr hz).2⟩
      have := hg₀f hz'
      rw [Submodule.coe_sub, Pi.sub_apply, holomorphicRestrict_apply_of_mem _ _
        (Compacts.mem_inf_compl_toCloseds.mpr hz')] at this
      linear_combination φ z * this
  -- The regular part contributes nothing, by Cauchy's theorem on `U ∩ V`.
  have h₀ : Cycle.integral (fun z ↦ g₀ z * φ z) Γ = 0 :=
    Cycle.homologyCauchyTheorem hUV (hΓ.mono sdiff_subset)
      ((hg₀d.mono inter_subset_right).mul (hφ.mono inter_subset_left)) hΓU
  have hφc : ContinuousOn φ (Cycle.trace Γ) := hφ.continuousOn.mono fun z hz ↦ (htr hz).1.1
  have c₁ : ContinuousOn (fun z ↦ (h : ℂ → ℂ) z * φ z) (Cycle.trace Γ) :=
    ((differentiableOn_compl h).continuousOn.mono fun z hz ↦ (htr hz).2).mul hφc
  have c₂ : ContinuousOn (fun z ↦ g₀ z * φ z) (Cycle.trace Γ) :=
    (hg₀d.continuousOn.mono fun z hz ↦ (htr hz).1.2).mul hφc
  rw [quotientEquivGermDual, LinearEquiv.trans_apply, zeroAtInftyEquivGermDual_apply,
    zeroAtInftyToGermDual_apply h hUV (subset_inter hKU hKV) (hφ.mono inter_subset_left) hφg hΓ
      hΓU hΓK, hf, Cycle.integral_sub c₁ c₂, h₀, sub_zero]

/-- **Naturality in `V`.** For compact `K ⊆ V' ⊆ V`, restricting singular parts from `V ∖ K` to
`V' ∖ K` does not change the analytic functionals they define. -/
theorem quotientEquivGermDual_mapQ {V' V : Opens ℂ} (hKV' : (K : Set ℂ) ⊆ V') (h : V' ≤ V)
    (q : holomorphicSections (V ⊓ K.toCloseds.compl) ⧸ throughCompact K V) :
    quotientEquivGermDual hKV' ((throughCompact K V).mapQ (throughCompact K V')
        (holomorphicRestrict (inf_le_inf_right _ h)) (throughCompact_le_comap h) q) =
      quotientEquivGermDual (hKV'.trans h) q := by
  obtain ⟨p, rfl⟩ := (zeroAtInftyEquiv (hKV'.trans h)).surjective q
  rw [mapQ_zeroAtInftyEquiv hKV' h p, quotientEquivGermDual, quotientEquivGermDual,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- **Naturality in `K`: the support map is the transpose of restriction of germs.** For compact
`K ⊆ L ⊆ V` and `f` holomorphic on `V ∖ K`, the analytic functional on `A[L]` defined by the class
of the restriction of `f` to `V ∖ L` is the functional on `A[K]` defined by the class of `f`,
composed with the restriction of germs `A[L] → A[K]`. -/
theorem quotientEquivGermDual_mk_holomorphicRestrict {L : Compacts ℂ} {V : Opens ℂ}
    (hKL : (K : Set ℂ) ⊆ L) (hLV : (L : Set ℂ) ⊆ V)
    (f : holomorphicSections (V ⊓ K.toCloseds.compl)) :
    quotientEquivGermDual hLV (Submodule.Quotient.mk (holomorphicRestrict (inf_le_inf_left V
        (show L.toCloseds.compl ≤ K.toCloseds.compl from
          (Closeds.complOrderIso ℂ).monotone (Compacts.toCloseds_mono hKL))) f)) =
      (quotientEquivGermDual (hKL.trans hLV) (Submodule.Quotient.mk f)).comp
        (restrict hKL) := by
  ext g
  -- represent `g` by a function `φ` holomorphic on the open set `U` where it is analytic, and
  -- pair both sides along one cycle in `(U ∩ V) ∖ L` winding once around `L`
  obtain ⟨φ, hφ, hφg⟩ := holomorphicGerms.exists_ofFun_eq (equivHolomorphicGerms g)
  have hφg' : toGerm g = φ := by
    rw [← coe_equivHolomorphicGerms, ← hφg, holomorphicGerms.coe_ofFun]
  have hU : IsOpen {z | AnalyticAt ℂ φ z} := isOpen_analyticAt ℂ φ
  have hφd : DifferentiableOn ℂ φ {z | AnalyticAt ℂ φ z} :=
    fun z hz ↦ hz.differentiableAt.differentiableWithinAt
  obtain ⟨Γ, hΓ, hΓU, hΓL⟩ :=
    L.isCompact.exists_cycle_windingNumber_eq_one (hU.inter V.isOpen) (subset_inter hφ hLV)
  rw [ContinuousLinearMap.comp_apply,
    quotientEquivGermDual_mk_apply hLV _ hU hφ hφd hφg' hΓ hΓU hΓL,
    quotientEquivGermDual_mk_apply (hKL.trans hLV) f hU (hKL.trans hφ) hφd
      (toGerm_restrict_of_toGerm_eq hKL hφg') (hΓ.mono (sdiff_subset_sdiff_right hKL)) hΓU
      fun z hz ↦ hΓL z (hKL hz)]
  refine Cycle.integral_congr fun z hz ↦ ?_
  have hz' := Cycle.isIn_iff.1 hΓ hz
  rw [holomorphicRestrict_apply_of_mem _ _
    (Compacts.mem_inf_compl_toCloseds.mpr ⟨hz'.1.2, hz'.2⟩)]

end Hyperfunction

end TauCeti
