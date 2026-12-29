/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ReadsAt
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum

/-!
# Local data under the flip of a dual pair

Let `E` be a CM field with Weil data `(j, α, υ)`, `u` and `s` signs on `b` and `n`, `c` a unit of
`Ô` with `conj c · c = -1`, and `D` the transport of data along the flip
(`TauCeti.WeilData.pairFlip`), from the pair of signs `(s, u)` to the pair of signs `(-u, s)`.

The finite part `y ↦ c · y*` of `D` exchanges a set of places `S` disjoint from its conjugate with
its conjugate. For the local datum `v ⊗ (Ψ ∘ π)·vac` of a Fock vector `v` and a function `Ψ` of the
`n × b` matrices over `E_S` (`TauCeti.WeilData.localDatum`), `D` gives the local datum of the
flipped vector and of `y ↦ Ψ(c · y*)`, read at the conjugates of `S`. When `Ψ` is the column partner
of a function on the complementary rows, the scalar `c` comes out as `χ(ε)^{#b}` for a unit `ε` of
`∏_{w ∈ S} 𝒪_w` (`Subring.AreMatrixPartners.col_eq_pow_mul_col_smul`), and the remaining function
is the transpose of `Ψ`.

## Main results

* `TauCeti.WeilData.exists_localDatum_pairFlip_eq_smul_map`: the local datum for the signs `(-u, s)`
  at the flipped vector and the transposed column partner is `χ(ε)^{#b}` times the flip of the
  local datum for the signs `(s, u)`.

## Attribution

Adapted from `New.Exchange.exists_localDatum_adjointDatum_eq_smul` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
datum is the adjoint datum of the exchange identity; here it is any local datum with a column
partner.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField MeasureTheory TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ)
  {n a b : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b]
  [DecidableEq b] {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)

/-- **Local data under the flip**: let `S` be a finite set of places disjoint from its conjugate,
and `Ψ₀` a function of the `n × b` matrices over `E_S` that is a column partner once `n` is
identified with `b ⊕ a` by `σ`. The flip carries the local datum for the signs `(s, u)` at `y` and
`Ψ₀`, read at `S`, to the local datum for the signs `(-u, s)` at the flipped vector and the
transpose of `Ψ₀`, read at the conjugates of `S`, up to `χ(ε)^{#b}` for a unit `ε` of
`∏_{w ∈ S} 𝒪_w` that does not depend on `Ψ₀`
(community `New.Exchange.exists_localDatum_adjointDatum_eq_smul`). -/
theorem exists_localDatum_pairFlip_eq_smul_map (u : b → ℤˣ) (s : n → ℤˣ)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSf : S.Finite)
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (σ : b ⊕ a ≃ n) (χ : MulChar (piIntegers E S) ℂ)
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s u))) :
    ∃ ε : (piIntegers E S)ˣ, ∀ (Φ₀ : Matrix a (b ⊕ a) (∀ w : S, w.val.adicCompletion E) → ℂ)
      (Ψ₀ : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ),
      (piIntegers E S).AreMatrixPartners χ Φ₀ (fun z ↦ Ψ₀.val fun i ↦ z (σ.symm i.1) i.2) →
      W.localDatum (pairSigns (-u) s) (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS)
          (readsAt_restrictAt hSf).comp_star
          (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
            (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
              (Equiv.prodComm n b)) Ψ₀) ((W.pairFlip hc u s).realMap y) =
        χ ε ^ Fintype.card b • (W.pairFlip hc u s).map
          (W.localDatum (pairSigns s u) hS (readsAt_restrictAt hSf) Ψ₀ y) := by
  let f : integralAdeles (𝓞 E) E →+* piIntegers E S :=
    ((restrictAt E S).comp (integralAdeles (𝓞 E) E).val.toRingHom).codRestrict _ fun x ↦
      (readsAt_restrictAt hSf).map_mem_of_mem x.property
  -- The unit `ε` is the unit `c` of the flip, read at `S`.
  have hf : (((Units.map f.toMonoidHom c : (piIntegers E S)ˣ) : piIntegers E S) :
      ∀ w : S, w.val.adicCompletion E) =
        restrictAt E S ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) := by
    simp only [f, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, Units.coe_map,
      MonoidHom.coe_ofClass, RingHom.codRestrict_apply, RingHom.coe_comp, RingHom.coe_coe,
      Subalgebra.coe_val, Function.comp_apply]
  refine ⟨Units.map f.toMonoidHom c, fun Φ₀ Ψ₀ hm ↦ ?_⟩
  rw [localDatum_def, localDatum_def, CoordChange.map_realIntegrated, ← map_smul]
  congr 1
  rw [W.pairFlip_map_schrodingerOp hc u s hS _
    ⟨_, W.comp_pairFlip_finEquiv_mem_range_schrodingerCombination hc u s
      (W.mem_range_schrodingerCombination hS ((readsAt_restrictAt hSf).isSchwartzBruhatAbove_comp
        Ψ₀.val.isLocallyConstant (LocallyConstant.mem_compactlySupported.1 Ψ₀.property)))⟩
    (fun y ↦ congrArg (fun z ↦ Ψ₀.val (restrictAt E S ∘ z))
      (funext fun p ↦ W.pairFlip_finEquiv_apply hc u s y p)),
    CoordChange.map_dataVacuum, ← _root_.smul_apply, ← map_smul]
  congr 2
  refine Subtype.ext (funext fun x ↦ ?_)
  have key := hm.col_eq_pow_mul_col_smul (Units.map f.toMonoidHom c)
    (Matrix.of fun r j ↦ restrictAt E S (star (x (j, σ r))))
  simp only [Matrix.smul_apply, Equiv.apply_symm_apply, Matrix.of_apply, hf, smul_eq_mul] at key
  simpa only [LocallyConstant.compactlySupported.congrLeftₗ_apply,
    Homeomorph.piCongrLeft_symm_apply, Equiv.prodComm_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul, Function.comp_def, RingHom.comp_apply, starRingEnd_apply,
    pairFlip_finEquiv_apply, map_mul, Prod.swap, LocallyConstant.toFun_eq_coe] using key

end TauCeti.WeilData
