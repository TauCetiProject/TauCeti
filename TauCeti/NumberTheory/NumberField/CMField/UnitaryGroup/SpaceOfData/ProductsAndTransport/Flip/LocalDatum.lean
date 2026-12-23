/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Flip
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ReadsAt
public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum

/-!
# Local data under the flip of a dual pair

Let `E` be a CM field with Weil data `(j, α, υ)`, `u` and `s` signs on `b` and `n`, `c` a unit of
`Ô` with `conj c · c = -1`, and `D` the transport of data along the flip
(`TauCeti.WeilData.pairFlip`), from the pair of signs `(s, u)` to the pair of signs `(-u, s)`.

The real part of `D` is the adjoint of the real coordinates, which keeps the sup norm and the
Gaussian, so it keeps finite moments. The finite part `y ↦ c · y*` exchanges a set of places `S`
disjoint from its conjugate with its conjugate. For the local datum `v ⊗ (Ψ ∘ π)·vac` of a Fock
vector `v` and a function `Ψ` of the `n × b` matrices over `E_S`
(`TauCeti.WeilData.localDatum`), `D` gives the local datum of the flipped vector and of
`y ↦ Ψ(c · y*)`, read at the conjugates of `S`. When `Ψ` is the column partner of a function on
the complementary rows, the scalar `c` comes out as `χ(ε)^{#b}` for a unit `ε` of
`∏_{w ∈ S} 𝒪_w` (`Subring.AreMatrixPartners.apply_eq_pow_mul_apply_smul`), and the remaining
function is the transpose of `Ψ`.

## Main results

* `TauCeti.WeilData.HasFiniteMoments.pairFlip_realMap`: the real part of the flip keeps finite
  moments.
* `TauCeti.WeilData.exists_localDatum_pairFlip_eq_smul_map`: the local datum of `(X, U⁻)` at the
  flipped vector and the transposed column partner is `χ(ε)^{#b}` times the flip of the local
  datum of `(U, X)`.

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

/-- The real part of the flip keeps finite moments. -/
theorem HasFiniteMoments.pairFlip_realMap (u : b → ℤˣ) (s : n → ℤˣ)
    {y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s u))}
    (hy : Fock.HasFiniteMoments y) :
    Fock.HasFiniteMoments ((W.pairFlip hc u s).realMap y) := by
  refine Fock.hasFiniteMoments_iff.2 fun N ↦ ?_
  have h_mp := ReproducingModel.measurePreserving_of_vacuum
    (β := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) (pairSigns s u)))
    (β' := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) (pairSigns (-u) s)))
    (Fock.measure (InfinitePlace E × n × b)) (Fock.measure (InfinitePlace E × b × n))
    (W.pairFlip hc u s).gaussian_realEquiv
  have h_eq : Fock.moment N ((W.pairFlip hc u s).realMap y) = Fock.moment N y := by
    rw [Fock.moment_eq_lintegral_ofReal, Fock.moment_eq_lintegral_ofReal]
    simp only [CoordChange.realMap_apply, RingHom.id_apply]
    have h_norm (x : InfinitePlace E × b × n → ℂ) :
        ‖x‖ = ‖(W.pairFlip hc u s).realEquiv x‖ := by
      rw [pairFlip_realEquiv_apply, Fock.norm_pairFlipCoords]
    simp only [h_norm]
    exact h_mp.lintegral_comp_emb
      (W.pairFlip hc u s).realEquiv.toHomeomorph.measurableEmbedding
      fun x ↦ ENNReal.ofReal ((1 + ‖x‖) ^ N * ‖y x‖)
  rw [h_eq]
  exact hy.moment_ne_top N

/-- The flip carries the local datum of `(U, X)` at `y` and a column partner `Ψ₀` read at `S`
to the local datum of `(X, U⁻)` at the flipped vector and the transpose of `Ψ₀` read at the
conjugates of `S`, up to `χ(ε)^{#b}` for a unit `ε` of `∏_{w ∈ S} 𝒪_w` that does not depend on
`Ψ₀` (community `New.Exchange.exists_localDatum_adjointDatum_eq_smul`). -/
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
  let f : integralAdeles (𝓞 E) E →* piIntegers E S :=
    { toFun := fun x ↦ ⟨restrictAt E S x, (readsAt_restrictAt hSf).map_mem_of_mem x.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _) }
  refine ⟨Units.map f c, fun Φ₀ Ψ₀ hm ↦ ?_⟩
  rw [localDatum_def, localDatum_def, CoordChange.map_realIntegrated, ← map_smul]
  congr 1
  rw [W.pairFlip_map_schrodingerOp hc u s hS _
    ⟨_, W.comp_pairFlip_finEquiv_mem_range_schrodingerCombination hc u s
      (W.mem_range_schrodingerCombination hS ((readsAt_restrictAt hSf).isSchwartzBruhatAbove_comp
        Ψ₀.val.isLocallyConstant (LocallyConstant.mem_compactlySupported.1 Ψ₀.property)))⟩
    (fun y ↦ congrArg (fun z ↦ Ψ₀.val (restrictAt E S ∘ z))
      (funext fun p ↦ W.pairFlip_finEquiv_apply hc u s y p)),
    CoordChange.map_dataVacuum]
  have h_smul (T : W.spaceOfData (pairSigns (-u) s) →L[ℂ] W.spaceOfData (pairSigns (-u) s))
      (v : W.spaceOfData (pairSigns (-u) s)) (k : ℂ) : k • T v = (k • T) v := rfl
  rw [h_smul, ← map_smul]
  congr 2
  refine Subtype.ext (funext fun x ↦ ?_)
  have key := hm.apply_eq_pow_mul_apply_smul (Units.map f c)
    (Matrix.of fun r j ↦ restrictAt E S (star (x (j, σ r))))
  simp only [Equiv.apply_symm_apply, Matrix.of_apply] at key
  simp only [LocallyConstant.compactlySupported.congrLeftₗ_apply, Homeomorph.piCongrLeft_symm_apply,
    Equiv.prodComm_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    Function.comp_def, RingHom.comp_apply, starRingEnd_apply, pairFlip_finEquiv_apply, map_mul]
  refine key.trans (congrArg (fun g ↦ χ ((Units.map f) c) ^ Fintype.card b * Ψ₀.val g)
    (funext fun i ↦ ?_))
  rfl

end TauCeti.WeilData
