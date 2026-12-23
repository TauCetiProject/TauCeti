/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.LinearAlgebra.Matrix.MapLeftInverse
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SupportCondition

/-!
# Invariant maps on local data of full rank

Let `E` be a CM field with Weil data `W`, and let `π : 𝔸_f → F` read a set `A` of finite places
disjoint from its conjugate. The local datum `v ⊗ (Ψ ∘ π)·vac` of a Fock vector `v` and a locally
constant function `Ψ` on the `b × n` matrices over `F` (`TauCeti.WeilData.localDatum`) is killed by
every linear map `ℓ` that is invariant under the Heisenberg translations by the adelic matrices
`X ξ Z`, for a fixed `X ∈ GL_b(𝔸)` and a fixed nonzero rational `b × p` matrix `ξ`, as soon as `Ψ`
lives on matrices `w` of full rank (`L wᵀ = 1` for some `L`): such a `w` pairs nontrivially with
the column space of `X ξ`. The same holds for the Weil translates of these local data.

## Main results

* `TauCeti.WeilData.apply_localDatum_eq_zero_of_mul_map_mul_invariant`: a linear map invariant
  under the translations by `X ξ Z` kills the local data of full rank.
* `TauCeti.WeilData.apply_pairWeilRep_localDatum_eq_zero_of_mul_map_mul_invariant`: the same for
  the Weil translates `ω_{a,c}(q)(v ⊗ (Ψ ∘ π)·vac)`.

## Attribution

Adapted from `New.Exchange.theta_zeroTerm_stdColDatum_eq_zero` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the function is the standard column
datum of a split tame character and the invariant map is a theta functional along a splitting of
the target space; here `Ψ` is any function of full rank and the map is any invariant linear map.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [Ring F] [Nontrivial F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {Φ : CMType E} (W : WeilData Φ) {b n p : Type*} [Fintype b] [DecidableEq b] [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq (InfinitePlace E)]
  {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **Invariant maps kill local data of full rank.** Let `X ∈ GL_b(𝔸)`, let `ξ ≠ 0` be a rational
`b × p` matrix, and let `ℓ` be a linear map on the space of data of signs `s` on `b × n`, invariant
under the Heisenberg translations by the adelic `b × n` matrices `X ξ Z`. If `Ψ` vanishes off the
matrices `w` over `F` with `L wᵀ = 1` for some `L`, then `ℓ` kills the local datum
`v ⊗ (Ψ ∘ π)·vac`. -/
theorem apply_localDatum_eq_zero_of_mul_map_mul_invariant {s : b × n → ℤˣ}
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    (X : GL b (InfiniteAdeleRing E) × GL b 𝔸ᶠ[E]) {ξ : Matrix b p E} (hξ : ξ ≠ 0)
    {ℓ : W.spaceOfData s →ₗ[ℂ] M}
    (hℓ : ∀ (Z : Matrix p n (InfiniteAdeleRing E) × Matrix p n 𝔸ᶠ[E]) f,
      ℓ (W.dataHeisenbergRep s (adelicUncurry E b n
        ((X.1 : Matrix b b _) * ξ.map (algebraMap E _) * Z.1,
          (X.2 : Matrix b b _) * ξ.map (algebraMap E _) * Z.2)) f) = ℓ f)
    {Ψ : LocallyConstant.compactlySupported ℂ (b × n → F) ℂ}
    (hΨ : ∀ w, Ψ.val w ≠ 0 → ∃ L : Matrix b n F, L * (of (Function.curry w))ᵀ = 1)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    ℓ (W.localDatum s hc h Ψ v) = 0 := by
  classical
  -- The adelic matrix `X ξ`, with entries in the ring `𝔸[E]` of pairs.
  let Y : Matrix b p 𝔸[E] := of fun i j ↦
    (((X.1 : Matrix b b (InfiniteAdeleRing E)) * ξ.map (algebraMap E (InfiniteAdeleRing E)) :
        Matrix b p (InfiniteAdeleRing E)) i j,
      ((X.2 : Matrix b b 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E]) : Matrix b p 𝔸ᶠ[E]) i j)
  rw [localDatum_def, realIntegrated_schrodingerOp]
  refine W.map_schrodingerOp_eq_zero_of_mul_mul_invariant hc
    (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
      (LocallyConstant.mem_compactlySupported.1 Ψ.property)) Y (1 : Matrix n n 𝔸[E])
    (fun z f ↦ ?_) (fun y hy ↦ ?_) _
  · have hvec : ((adelicVectorEquiv (𝓞 E) E (b × n)).symm fun x ↦
          (Y * z * (1 : Matrix n n 𝔸[E])) x.1 x.2) =
        adelicUncurry E b n
          ((X.1 : Matrix b b _) * ξ.map (algebraMap E _) * z.map Prod.fst,
            (X.2 : Matrix b b _) * ξ.map (algebraMap E _) * z.map Prod.snd) := by
      rw [Matrix.mul_one]
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
        simp [Y, Matrix.mul_apply, vec, mul_comm]
    rw [hvec]
    exact hℓ (z.map Prod.fst, z.map Prod.snd) f
  · -- A nonzero column of `ξ` pairs nontrivially with a matrix of full rank.
    obtain ⟨i, j, hij⟩ : ∃ i j, ξ i j ≠ 0 := by
      by_contra! h0
      exact hξ (Matrix.ext h0)
    obtain ⟨L, hL⟩ := hΨ _ hy
    have h_col := π.conjTranspose_mul_mul_ne_zero_of_transpose X.2 (d := fun i ↦ ξ i j)
      (Function.ne_iff.2 ⟨i, hij⟩) (U := of (Function.curry y)) 1 ⟨L, hL⟩
    refine fun h0 ↦ h_col (Matrix.ext fun u k ↦ ?_)
    simpa [Y, Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun h0 j) k

variable (a c : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Invariant maps kill Weil translates of local data of full rank.** Under the hypotheses of
`TauCeti.WeilData.apply_localDatum_eq_zero_of_mul_map_mul_invariant` for the signs of the pair of
`s` on `n` and `u` on `b`, `ℓ` also kills `ω_{a,c}(q)(v ⊗ (Ψ ∘ π)·vac)` for every point `q` of
`G(s) × G(u)`. -/
theorem apply_pairWeilRep_localDatum_eq_zero_of_mul_map_mul_invariant {s : n → ℤˣ} {u : b → ℤˣ}
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    (X : GL b (InfiniteAdeleRing E) × GL b 𝔸ᶠ[E]) {ξ : Matrix b p E} (hξ : ξ ≠ 0)
    {ℓ : W.spaceOfData (pairSigns u s) →ₗ[ℂ] M}
    (hℓ : ∀ (Z : Matrix p n (InfiniteAdeleRing E) × Matrix p n 𝔸ᶠ[E]) f,
      ℓ (W.dataHeisenbergRep (pairSigns u s) (adelicUncurry E b n
        ((X.1 : Matrix b b _) * ξ.map (algebraMap E _) * Z.1,
          (X.2 : Matrix b b _) * ξ.map (algebraMap E _) * Z.2)) f) = ℓ f)
    {Ψ : LocallyConstant.compactlySupported ℂ (b × n → F) ℂ}
    (hΨ : ∀ w, Ψ.val w ≠ 0 → ∃ L : Matrix b n F, L * (of (Function.curry w))ᵀ = 1)
    (q : adelicUnitaryGroup E s × adelicUnitaryGroup E u)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s))) :
    ℓ (W.pairWeilRep s u a c h₄ h₇ q (W.localDatum (pairSigns u s) hc h Ψ v)) = 0 := by
  -- `ℓ ∘ ω(q)` is invariant along `q₂⁻¹ X ξ`.
  refine W.apply_localDatum_eq_zero_of_mul_map_mul_invariant hc h
    ((q.2 : GL b (InfiniteAdeleRing E) × GL b 𝔸ᶠ[E])⁻¹ * X) hξ
    (ℓ := ℓ ∘ₗ (W.pairWeilRep s u a c h₄ h₇ q :
      W.spaceOfData (pairSigns u s) →ₗ[ℂ] W.spaceOfData (pairSigns u s))) (fun Z f ↦ ?_) hΨ v
  have h_inv := hℓ (Z.1 * (((q.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) :
      Matrix n n _), Z.2 * (((q.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) :
      Matrix n n _)) (W.pairWeilRep s u a c h₄ h₇ q f)
  simp only [LinearMap.comp_apply]
  rw [pairWeilRep_dataHeisenbergRep_adelicUncurry, ← h_inv]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Units.val_mul,
    ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

end WeilData

end TauCeti
