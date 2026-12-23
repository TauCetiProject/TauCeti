/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum.Products

/-!
# The finite datum of a local datum

The local datum of a locally constant function `Ψ` on `Fⁿ` and a Fock vector `v` is the real
insertion of `v` into the finite datum `(Ψ ∘ π)·vac`, the vacuum named by `x ↦ Ψ (π ∘ x)`
(`WeilData.localFiniteDatum`). This file computes finite data of products and of functions that
are constant on the integral points.

* `WeilData.boxProd_localFiniteDatum`: along a splitting of the coordinates compatible with the
  signs, the product of the finite data of `Ψ₁` and `Ψ₂` is the finite datum of `Ψ₁ ⊠ Ψ₂`.
* `WeilData.localFiniteDatum_eq_smul_dataVacuum`: the finite datum of `c` on `Oⁿ` and `0`
  elsewhere is `c` times the vacuum.
* `WeilData.localFiniteDatum_eq_smul_boxProd`: splitting off the vacuum in the first coordinates.

These are the finite-vector steps of `New.Exchange.namedVector_det_fromCols_eq_boxProd` in
`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The proofs here are independent.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂] {F : Type*} [Ring F] [TopologicalSpace F]
  {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}

section

variable (s : n → ℤˣ) (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
  (h : ReadsAt O A π)

/-- The **finite datum** `(Ψ ∘ π)·vac` of a local datum: the vacuum named by `x ↦ Ψ (π ∘ x)`. The
local datum of `Ψ` and a Fock vector `v` is the real insertion of `v` into it. -/
def localFiniteDatum (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ) : W.spaceOfData s :=
  W.schrodingerOp s hc ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
    (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
      (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩ (W.dataVacuum s)

/-- The local datum of `Ψ` and `v` is the real insertion of `v` into the finite datum of `Ψ`. -/
theorem localDatum_eq_realIntegrated_localFiniteDatum [DecidableEq (InfinitePlace E)]
    (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h Ψ v = W.realIntegrated s v (W.localFiniteDatum s hc h Ψ) :=
  W.localDatum_def s hc h Ψ v

end

variable (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n}
  (hs : s ∘ e = Sum.elim s₁ s₂)

/-- **Products of finite data.** Along a splitting `e : n₁ ⊕ n₂ ≃ n` compatible with the signs, the
product of the finite data of `Ψ₁` and `Ψ₂` is the finite datum of `Ψ(x) = Ψ₁(x₁) Ψ₂(x₂)`. -/
theorem boxProd_localFiniteDatum {Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ}
    {Ψ₁ : LocallyConstant.compactlySupported ℂ (n₁ → F) ℂ}
    {Ψ₂ : LocallyConstant.compactlySupported ℂ (n₂ → F) ℂ}
    (hΨ : ∀ x, Ψ.val x = Ψ₁.val (x ∘ e ∘ Sum.inl) * Ψ₂.val (x ∘ e ∘ Sum.inr)) :
    W.boxProd hs (W.localFiniteDatum s₁ hc h Ψ₁) (W.localFiniteDatum s₂ hc h Ψ₂) =
      W.localFiniteDatum s hc h Ψ := by
  rw [localFiniteDatum, localFiniteDatum, localFiniteDatum,
    W.boxProd_schrodingerOp hs hc _ _ ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
      (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
        (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩ (fun x ↦ hΨ (π ∘ x)),
    boxProd_dataVacuum]

open scoped Classical in
/-- **The finite datum of the integral points.** If `Ψ` is `c` on `Oⁿ` and `0` elsewhere, its
finite datum is `c` times the vacuum. -/
theorem localFiniteDatum_eq_smul_dataVacuum {c : ℂ}
    {Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ}
    (hΨ : ∀ x, Ψ.val x = if ∀ i, x i ∈ O then c else 0) :
    W.localFiniteDatum s hc h Ψ = c • W.dataVacuum s := by
  have h_box : (integralBox (K := E) (ι := n) A : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ)) ∈
      LinearMap.range (W.schrodingerCombination A) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using
      W.mem_range_schrodingerCombination hc (isSchwartzBruhatAbove_integralBox (K := E) (ι := n) _)
  have hx (x : n → 𝔸ᶠ[E]) : x ∈ integralBox (K := E) A ↔ ∀ i, π (x i) ∈ O := by
    simp only [mem_integralBox_iff, h.mem_iff, projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul]
  -- The function on finite adelic vectors is `c` times the indicator function of the box above `A`.
  have h_name : (⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
      (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
        (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) A)) = c • ⟨_, h_box⟩ :=
    Subtype.ext (funext fun x ↦ by simp [hΨ, Set.indicator_apply, hx])
  rw [localFiniteDatum, h_name, map_smul, _root_.smul_apply, schrodingerOp_indicator,
    projOn_dataVacuum]

open scoped Classical in
/-- **Splitting off the vacuum.** If `Ψ(x)` is `c Ψ₂(x₂)` when `x₁` is integral and `0` otherwise,
the finite datum of `Ψ` is `c` times the product of the vacuum with the finite datum of `Ψ₂`. -/
theorem localFiniteDatum_eq_smul_boxProd {c : ℂ}
    {Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ}
    {Ψ₂ : LocallyConstant.compactlySupported ℂ (n₂ → F) ℂ}
    (hΨ : ∀ x, Ψ.val x = if ∀ i, x (e (.inl i)) ∈ O then c * Ψ₂.val (x ∘ e ∘ Sum.inr) else 0) :
    W.localFiniteDatum s hc h Ψ =
      c • W.boxProd hs (W.dataVacuum s₁) (W.localFiniteDatum s₂ hc h Ψ₂) := by
  have := h.isTopologicalAddGroup
  -- The function `c` on `O^n₁` and `0` elsewhere is locally constant with compact support.
  have hU : IsClopen (Set.pi Set.univ fun _ : n₁ ↦ (O : Set F)) :=
    ⟨isClosed_set_pi fun _ _ ↦ O.toAddSubgroup.isClosed_of_isOpen h.isOpen,
      isOpen_set_pi Set.finite_univ fun _ _ ↦ h.isOpen⟩
  let Ψ₁ : LocallyConstant.compactlySupported ℂ (n₁ → F) ℂ :=
    ⟨(LocallyConstant.const _ c).indicator hU, LocallyConstant.indicator_mem_compactlySupported _ hU
      (isCompact_univ_pi fun _ ↦ h.isCompact)⟩
  have hΨ₁ (x : n₁ → F) : Ψ₁.val x = if ∀ i, x i ∈ O then c else 0 := by
    simp [Ψ₁, LocallyConstant.indicator_apply, Set.indicator_apply]
  have hΨ_mul (x : n → F) : Ψ.val x = Ψ₁.val (x ∘ e ∘ Sum.inl) * Ψ₂.val (x ∘ e ∘ Sum.inr) := by
    simp only [hΨ, hΨ₁, Function.comp_apply, ite_mul, zero_mul]
  rw [← W.boxProd_localFiniteDatum hc h hs hΨ_mul,
    W.localFiniteDatum_eq_smul_dataVacuum hc h hΨ₁, map_smul, _root_.smul_apply]

end TauCeti.WeilData
