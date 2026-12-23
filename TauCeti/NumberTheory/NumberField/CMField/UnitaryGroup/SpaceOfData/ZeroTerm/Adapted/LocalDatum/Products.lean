/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Products
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum

/-!
# Products of local data

Let `E` be a CM field with Weil data, `A` a set of finite places disjoint from its conjugate, and
`π : 𝔸_f → F` a ring homomorphism reading `A`, with ring of integers `O ⊆ F`. The local datum
`v ⊗ (Ψ ∘ π)·vac` (`TauCeti.WeilData.localDatum`) has a Fock vector `v` as real part and a locally
constant function `Ψ` with compact support on `Fⁿ` as finite part. For a splitting `n₁ ⊕ n₂ ≃ n` of
the coordinates compatible with the signs, this file computes products of such data
(`TauCeti.WeilData.boxProd`): they are the local data of the products `Ψ₁(x₁) Ψ₂(x₂)`.

The local datum of the indicator function of `Oⁿ` is `v ⊗ vac`
(`TauCeti.WeilData.localDatum_eq_smul_realIntegrated_dataVacuum`). So if `Ψ` depends on `x₁` only
through its integrality, the local datum of `Ψ` is a product with the vacuum in the coordinates
`x₁`.

## Main results

* `TauCeti.WeilData.boxProd_localDatum`: products of local data are local data.
* `TauCeti.WeilData.localDatum_boxProd_eq_smul_boxProd`: the local datum of a function which is
  `c Ψ₂(x₂)` if `x₁` is integral, and `0` otherwise.

## References

Adapted from `New.Exchange.namedVector_det_fromCols_eq_boxProd` in
`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There `Ψ` is
the inverse of a character at a determinant; here `Ψ` is arbitrary.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂] [DecidableEq (InfinitePlace E)] {F : Type*} [Ring F] [TopologicalSpace F]
  {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)

variable {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n}
  (hs : s ∘ e = Sum.elim s₁ s₂)

/-- **Products of local data.** Along a splitting `e : n₁ ⊕ n₂ ≃ n` compatible with the signs, the
product of the local data of `(Ψ₁, v₁)` and `(Ψ₂, v₂)` is the local datum of
`Ψ(x) = Ψ₁(x₁) Ψ₂(x₂)` and of the external product of the Fock vectors `v₁` and `v₂`. -/
theorem boxProd_localDatum {Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ}
    {Ψ₁ : LocallyConstant.compactlySupported ℂ (n₁ → F) ℂ}
    {Ψ₂ : LocallyConstant.compactlySupported ℂ (n₂ → F) ℂ}
    (hΨ : ∀ x, Ψ.val x = Ψ₁.val (x ∘ e ∘ Sum.inl) * Ψ₂.val (x ∘ e ∘ Sum.inr))
    (v₁ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁))
    (v₂ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₂)) :
    W.boxProd hs (W.localDatum s₁ hc h Ψ₁ v₁) (W.localDatum s₂ hc h Ψ₂ v₂) =
      W.localDatum s hc h Ψ (Fock.boxProd (Fock.blockSign_comp_blockSplitEquiv _ hs) v₁ v₂) := by
  rw [localDatum_def, localDatum_def, localDatum_def, boxProd_realIntegrated,
    W.boxProd_schrodingerOp hs hc _ _ ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
      (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
        (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩ (fun x ↦ hΨ (π ∘ x)),
    boxProd_dataVacuum]

open scoped Classical in
/-- **Splitting off the vacuum.** If `Ψ(x)` is `c Ψ₂(x₂)` when `x₁` is integral and `0` otherwise,
the local datum of `Ψ` at the product of two Fock vectors is `c` times the product of `v₁ ⊗ vac`
with the local datum of `(Ψ₂, v₂)`. -/
theorem localDatum_boxProd_eq_smul_boxProd {c : ℂ}
    {Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ}
    {Ψ₂ : LocallyConstant.compactlySupported ℂ (n₂ → F) ℂ}
    (hΨ : ∀ x, Ψ.val x = if ∀ i, x (e (.inl i)) ∈ O then c * Ψ₂.val (x ∘ e ∘ Sum.inr) else 0)
    (v₁ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁))
    (v₂ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₂)) :
    W.localDatum s hc h Ψ (Fock.boxProd (Fock.blockSign_comp_blockSplitEquiv _ hs) v₁ v₂) =
      c • W.boxProd hs (W.realIntegrated s₁ v₁ (W.dataVacuum s₁)) (W.localDatum s₂ hc h Ψ₂ v₂) := by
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
  rw [← W.boxProd_localDatum hc h hs hΨ_mul,
    W.localDatum_eq_smul_realIntegrated_dataVacuum s₁ hc h hΨ₁, map_smul, _root_.smul_apply]

end TauCeti.WeilData
