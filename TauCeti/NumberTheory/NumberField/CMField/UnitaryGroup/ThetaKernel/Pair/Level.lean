/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

/-!
# The integral level of the kernel modulo an ideal

For a CM field `E` with Weil data `W`, sign vectors `s`, `s′`, characters `a`, `b` of `U(1)` and a
conjugation-free modulus `𝔪`, let `θ^{a,b}[Ψ, P]` be the kernel modulo `𝔪`
(`TauCeti.WeilData.modKernel`), with `Ψ` a function of residues modulo `𝔪 Ô` on `n′ × n`. For
`k ∈ K₀` write `[k]` for its reduction modulo `𝔪 Ô` (`TauCeti.integralAdelicUnitaryReduction`).

Integral finite points act on the datum modulo `𝔪` through `Ψ`: for `k ∈ K₀(n)`, `k′ ∈ K₀(n′)`,
the pair `((1, k), (1, k′))` sends `v ⊗ (lift Ψ · vac)` to `a(det k′) b(det k)⁻¹` times
`v ⊗ (lift Ψ′ · vac)` with `Ψ′(x) = Ψ([k′]⁻¹ x [k])`. The pair `x ↦ k′ x k⁻¹` is integral, so it
preserves the box above `𝔪`, commutes with reduction, and fixes the vacuum; no unramifiedness is
needed. Here `x ↦ [k′]⁻¹ x [k]` is the Kronecker matrix `[k′]⁻¹ ⊗ [k]ᵀ`, as in
`TauCeti.adelicUnitaryGroup.onHom`. Hence, by equivariance:

* `θ^{a,b}[Ψ, P](g (1, k), h) = θ^{a,b}[b(det k)⁻¹ Ψ(· [k]), P](g, h)` for `k ∈ K₀(n)`;
* `θ^{a,b}[Ψ, P](g, h (1, k)) = θ^{a,b}[a(det k) Ψ([k]⁻¹ ·), P](g, h)` for `k ∈ K₀(n′)`.

## Main results

* `TauCeti.WeilData.dataWeilRep_onHom_ofFinite_dataVacuum`: an integral pair fixes the vacuum.
* `TauCeti.WeilData.pairWeilRep_ofFinite_modDatum`: `K₀` acts on the datum modulo `𝔪` through `Ψ`.
* `TauCeti.WeilData.modKernel_mul_ofFinite_left`, `TauCeti.WeilData.modKernel_mul_ofFinite_right`:
  right translation by `K₀` in either variable.

## Attribution

Adapted from `New.pairWeil_modDatum_stdLevel`, `New.modKernel_mul_stdLevel_left` and
`New.modKernel_mul_stdLevel_right` in `grh/src/Lib/Weil/DualPair/KernelLaws.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

open ReproducingModel adelicUnitaryGroup

section Integral

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {𝔪 : Modulus E}

/-- For integral `k`, `k′`, the inverse of `x ↦ k′ x k⁻¹` is the integral matrix whose reduction
modulo `𝔪 Ô` is `[k′]⁻¹ ⊗ [k]ᵀ`, that is `x ↦ [k′]⁻¹ x [k]`. -/
private theorem adelicUnitaryGroup.exists_integralGL_eq_inv_finitePart_onHom
    {k : finiteAdelicUnitaryGroup E n} (hk : k ∈ integralAdelicUnitaryGroup E n)
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ integralAdelicUnitaryGroup E n') :
    ∃ g : GL (n' × n) (integralAdeles (𝓞 E) E),
      integralGL E (n' × n) g =
        ((adelicUnitaryGroup.finitePart E (pairSigns s' s)
          (onHom E s s' (ofFinite E s k, ofFinite E s' k')))⁻¹ :
            finiteAdelicUnitaryGroup E (n' × n)) ∧
      (g : Matrix _ _ _).map (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart)) =
        (((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k', hk'⟩)⁻¹ : GL n' _) :
          Matrix n' n' _) ⊗ₖ
          ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ : GL n _) : Matrix n n _)ᵀ := by
  obtain ⟨g, hg⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1
    (inv_mem (finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup (s := s) (s' := s') hk
      hk'))
  refine ⟨g, hg, Matrix.ext fun i j ↦ ?_⟩
  -- The entries of `g` are those of `k′⁻¹ ⊗ kᵀ`, the finite part of `onHom` at the inverse pair.
  have hgij : (g : Matrix _ _ (integralAdeles (𝓞 E) E)) i j =
      ⟨(((k'⁻¹ : finiteAdelicUnitaryGroup E n') : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) i.1 j.1,
        mem_integralAdelicUnitaryGroup_iff.1 (inv_mem hk') _ _⟩ *
      ⟨((k : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) j.2 i.2,
        mem_integralAdelicUnitaryGroup_iff.1 hk _ _⟩ := by
    refine Subtype.ext ?_
    rw [← integralGL_apply, hg, ← map_inv, ← map_inv, Prod.inv_mk, ← map_inv, ← map_inv,
      coe_finitePart, coe_onHom_snd]
    simp only [map_inv, InvMemClass.coe_inv, coe_ofFinite, Prod.inv_mk, inv_one, coe_units_inv,
      inv_inv, kroneckerMap_apply, transpose_apply, MulMemClass.mk_mul_mk]
  rw [map_apply, hgij, map_mul, kronecker_apply, transpose_apply, ← map_inv,
    integralAdelicUnitaryReduction_apply_apply, integralAdelicUnitaryReduction_apply_apply]
  -- `↑(⟨k′, hk′⟩⁻¹) = k′⁻¹` inside the dependent residues.
  simp only [InvMemClass.coe_inv, coe_units_inv]

end Integral

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- An integral pair `x ↦ k′ x k⁻¹` fixes the vacuum. -/
theorem dataWeilRep_onHom_ofFinite_dataVacuum {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n) {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ integralAdelicUnitaryGroup E n') :
    W.dataWeilRep (pairSigns s' s) h₄ h₇ (onHom E s s' (ofFinite E s k, ofFinite E s' k'))
      (W.dataVacuum _) = W.dataVacuum _ := by
  rw [← ofFinite_finitePart_onHom_ofFinite]
  exact W.dataWeilRep_ofFinite_eq_self h₄ h₇ (S := Set.univ)
    (by simp only [Set.preimage_univ, Set.union_self,
      finiteAdelicUnitaryGroup.supportedOn_univ, Subgroup.mem_top])
    (finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup hk hk') W.projOn_dataVacuum

variable [DecidableEq (InfinitePlace E)]

/-- **Integral finite points act on the datum modulo `𝔪` through `Ψ`**: for `k ∈ K₀(n)` and
`k′ ∈ K₀(n′)`, `ω_{a,b}((1, k), (1, k′))(v ⊗ (lift Ψ · vac))` is `a(det k′) b(det k)⁻¹` times
`v ⊗ (lift Ψ′ · vac)`, with `Ψ′(x) = Ψ(([k′]⁻¹ ⊗ [k]ᵀ) x)`, that is `Ψ([k′]⁻¹ x [k])`. -/
theorem pairWeilRep_ofFinite_modDatum {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n) {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ integralAdelicUnitaryGroup E n')
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ v) =
      (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) •
        W.modDatum (ε := pairSigns s' s) h𝔪 (fun r ↦ Ψ
          ((((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k', hk'⟩)⁻¹ : GL n' _) :
            Matrix n' n' _) ⊗ₖ
            ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ : GL n _) :
              Matrix n n _)ᵀ *ᵥ r)) v := by
  set u := adelicUnitaryGroup.finitePart E (pairSigns s' s)
    (onHom E s s' (ofFinite E s k, ofFinite E s' k')) with hu_def
  set S := (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  obtain ⟨g, hg, hgbar⟩ :=
    adelicUnitaryGroup.exists_integralGL_eq_inv_finitePart_onHom (𝔪 := 𝔪) (s := s) (s' := s') hk hk'
  have hsmul (y : n' × n → 𝔸ᶠ[E]) : u⁻¹ • y =
      (g : Matrix _ _ _).map (integralAdeles (𝓞 E) E).val.toRingHom *ᵥ y := by
    rw [← coe_integralGL, hg, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
  -- `u` preserves the box above `𝔪`: apply `integralBoxResidueLift_map_mulVec` to `1` and `g⁻¹`.
  have hbox (y : n' × n → 𝔸ᶠ[E]) :
      (integralBox (K := E) (ι := n' × n) S : Set (n' × n → 𝔸ᶠ[E])).indicator
        (fun _ ↦ (1 : ℂ)) (u • y) =
          (integralBox (K := E) (ι := n' × n) S : Set _).indicator (fun _ ↦ 1) y := by
    have h := integralBoxResidueLift_map_mulVec S 𝔪.finitePart g⁻¹ 1 y
    have hy : u • y = ((g⁻¹ : GL _ _) : Matrix _ _ _).map
        (integralAdeles (𝓞 E) E).val.toRingHom *ᵥ y := by
      rw [← coe_integralGL, map_inv, hg, ← Subgroup.coe_inv, inv_inv, Subgroup.smul_def,
        Units.smul_def, Matrix.smul_eq_mulVec]
    have e := congrFun (integralBoxResidueLift_one (K := E) (ι := n' × n) S 𝔪.finitePart)
    rw [← hy] at h
    simpa only [Pi.one_def] using (e (u • y)).symm.trans (h.trans (e y))
  -- `u` moves the lift of `Ψ` to the lift of `Ψ′`.
  have hlift (y : n' × n → 𝔸ᶠ[E]) : integralBoxResidueLift S 𝔪.finitePart Ψ (u⁻¹ • y) =
      integralBoxResidueLift S 𝔪.finitePart (fun r ↦ Ψ
          ((((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k', hk'⟩)⁻¹ : GL n' _) :
            Matrix n' n' _) ⊗ₖ
            ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ : GL n _) :
              Matrix n n _)ᵀ *ᵥ r)) y := by
    rw [hsmul, integralBoxResidueLift_map_mulVec, hgbar]
  rw [modDatum_eq_realIntegrated, modDatum_eq_realIntegrated,
    pairWeilRep_ofFinite_realIntegrated, pairWeilRep_apply,
    W.dataWeilRep_schrodingerOp h₄ h₇ _
      (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ), map_smul, ← hu_def]
  -- The box indicator names the vacuum projection, and the lift of `Ψ` moves to that of `Ψ′`.
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  have hname {f₁ f₂ : (n' × n → 𝔸ᶠ[E]) → ℂ}
      (h₁ : f₁ ∈ LinearMap.range (W.schrodingerCombination S))
      (h₂ : f₂ ∈ LinearMap.range (W.schrodingerCombination S)) (h : f₁ = f₂) :
      W.schrodingerOp (pairSigns s' s) hc ⟨f₁, h₁⟩ = W.schrodingerOp (pairSigns s' s) hc ⟨f₂, h₂⟩ :=
    congrArg _ (Subtype.ext h)
  rw [hname _ (W.mem_range_schrodingerCombination hc (by
      simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S))
      (funext hbox), schrodingerOp_indicator, projOn_dataVacuum,
    dataWeilRep_onHom_ofFinite_dataVacuum W h₄ h₇ hk hk',
    hname _ (W.mem_range_schrodingerCombination hc
      (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot _)) (funext hlift)]

variable (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- **Right translation by `K₀` in the first variable**: for `k ∈ K₀(n)`,
`θ^{a,b}[Ψ, P](p · ((1, k), 1)) = θ^{a,b}[b(det k)⁻¹ Ψ′, P](p)` with `Ψ′(x) = Ψ((1 ⊗ [k]ᵀ) x)`,
that is `Ψ(x [k])`. -/
theorem modKernel_mul_ofFinite_left {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (p * (ofFinite E s k, 1)) =
      W.modKernel a b h₄ h₇ θ h𝔪 ((b.val (det E s (ofFinite E s k)) : ℂ)⁻¹ • fun r ↦ Ψ
        (((1 : Matrix n' n' _) ⊗ₖ
          ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ : GL n _) : Matrix n n _)ᵀ) *ᵥ
            r)) P p := by
  have hone : (⟨1, one_mem _⟩ : integralAdelicUnitaryGroup E n') = 1 := rfl
  rw [← map_one (ofFinite E s'), modKernel_mul,
    W.pairWeilRep_ofFinite_modDatum a b h₄ h₇ h𝔪 hk (one_mem _), pairTheta_smul,
    ← modKernel_apply, modKernel_smul_left, hone,
    map_one (integralAdelicUnitaryReduction E n' 𝔪.finitePart), inv_one, pairCharacter_apply]
  -- The trivial factor contributes `a(det 1) = 1`, `b(det 1) = 1` and `[1] = 1`.
  simp only [map_one, Units.val_one, one_mul, Units.val_inv_eq_inv_val]

/-- **Right translation by `K₀` in the second variable**: for `k ∈ K₀(n′)`,
`θ^{a,b}[Ψ, P](p · (1, (1, k))) = θ^{a,b}[a(det k) Ψ′, P](p)` with `Ψ′(x) = Ψ(([k]⁻¹ ⊗ 1) x)`,
that is `Ψ([k]⁻¹ x)`. -/
theorem modKernel_mul_ofFinite_right {k : finiteAdelicUnitaryGroup E n'}
    (hk : k ∈ integralAdelicUnitaryGroup E n')
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (p * (1, ofFinite E s' k)) =
      W.modKernel a b h₄ h₇ θ h𝔪 ((a.val (det E s' (ofFinite E s' k)) : ℂ) • fun r ↦ Ψ
        ((((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k, hk⟩)⁻¹ : GL n' _) :
          Matrix n' n' _) ⊗ₖ (1 : Matrix n n _) *ᵥ r)) P p := by
  have hone : (⟨1, one_mem _⟩ : integralAdelicUnitaryGroup E n) = 1 := rfl
  rw [← map_one (ofFinite E s), modKernel_mul,
    W.pairWeilRep_ofFinite_modDatum a b h₄ h₇ h𝔪 (one_mem _) hk, pairTheta_smul,
    ← modKernel_apply, modKernel_smul_left, hone,
    map_one (integralAdelicUnitaryReduction E n 𝔪.finitePart), pairCharacter_apply]
  -- The trivial factor contributes `a(det 1) = 1`, `b(det 1) = 1` and `[1] = 1`.
  simp only [map_one, Units.val_one, inv_one, mul_one, transpose_one]

end WeilData

end TauCeti
