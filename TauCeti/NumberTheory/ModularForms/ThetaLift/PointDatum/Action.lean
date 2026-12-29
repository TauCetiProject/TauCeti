/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.PointDatum.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Basic

/-!
# The finite action on the point datum of a row of a theta-lift chain

The lift from one node of a theta-lift chain to the next is the theta lift with the datum modulo a
modulus `𝔪` (`TauCeti.WeilData.modDatum`) of the point datum `TauCeti.ThetaLift.pointDatum f` of a
map `f : n → n′` (in a chain, the inclusion of columns). This file records how the finite unitary
group moves that datum. Write `M = (1).submatrix id f` for the matrix of `f`. An integral pair
`(k, k′)` of `K₀(n) × K₀(n′)` whose reductions `[k]`, `[k′]` modulo `𝔪 Ô` satisfy `[k′] M = M [k]`
multiplies the datum by the character `TauCeti.WeilData.pairCharacter`, and hence multiplies the
kernel modulo `𝔪` of the point datum by the same character.

## Main results

* `TauCeti.WeilData.pairWeilRep_ofFinite_modDatum_pointDatum`: the finite Weil representation of
  such a pair `(k, k′)` sends the datum modulo `𝔪` of the point datum to `a(det k′) b(det k)⁻¹`
  times itself.
* `TauCeti.WeilData.modKernel_mul_ofFinite_pointDatum`: hence right translation by
  `(k, k′)` multiplies the kernel modulo `𝔪` of the point datum by `a(det k′) b(det k)⁻¹`.

## Attribution

Adapted from the per-place datum law in `New.Data.thetaKernelY_omega_pointDatumY_eq_smul` in
`src/New/UpperBound/Objects/Rows.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC); there the
reductions satisfy `g′ ι = ι g` for the inclusion matrix `ι`, and the character is a product over
the level places.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

open ReproducingModel adelicUnitaryGroup

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- **The finite action on the point datum of a row.** Let `f : n → n′` and let `k ∈ K₀(n)`,
`k′ ∈ K₀(n′)` be integral finite points whose reductions `[k]`, `[k′]` modulo `𝔪 Ô` satisfy
`[k′] M = M [k]`, for `M = (1).submatrix id f` the matrix of `f`. Then `ω_{a,b}((1, k), (1, k′))`
sends `v ⊗ (lift (pointDatum f) · vac)` to `a(det k′) b(det k)⁻¹` times itself. -/
theorem pairWeilRep_ofFinite_modDatum_pointDatum {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n) {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ integralAdelicUnitaryGroup E n') (f : n → n')
    (hcomm : ((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k', hk'⟩ :
          GL n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)) : Matrix n' n' _) *
          (1 : Matrix n' n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)).submatrix
            id f =
        (1 : Matrix n' n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)).submatrix
            id f *
          ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ :
            GL n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)) : Matrix n n _))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (W.modDatum (ε := pairSigns s' s) h𝔪 (ThetaLift.pointDatum _ f) v) =
      (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) •
        W.modDatum (ε := pairSigns s' s) h𝔪 (ThetaLift.pointDatum _ f) v := by
  rw [W.pairWeilRep_ofFinite_modDatum a b h₄ h₇ h𝔪 hk hk' (ThetaLift.pointDatum _ f) v]
  simp only [ThetaLift.pointDatum_kronecker_mulVec f hcomm]

/-- **Right translation by an integral pair on the kernel of the point datum.** Let `f : n → n′`
have matrix `M = (1).submatrix id f`. For integral `k ∈ K₀(n)`, `k′ ∈ K₀(n′)` whose reductions
modulo `𝔪 Ô` satisfy `[k′] M = M [k]`, and a polynomial `P` in the real coordinates,
`θ_{a,b}[pointDatum f, P](p · ((1, k), (1, k′)))` is `a(det k′) b(det k)⁻¹` times
`θ_{a,b}[pointDatum f, P](p)`. -/
theorem modKernel_mul_ofFinite_pointDatum (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
    {k : finiteAdelicUnitaryGroup E n} (hk : k ∈ integralAdelicUnitaryGroup E n)
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ integralAdelicUnitaryGroup E n') (f : n → n')
    (hcomm : ((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k', hk'⟩ :
          GL n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)) : Matrix n' n' _) *
          (1 : Matrix n' n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)).submatrix
            id f =
        (1 : Matrix n' n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)).submatrix
            id f *
          ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ :
            GL n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)) : Matrix n n _))
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 (ThetaLift.pointDatum _ f) P
        (p * (ofFinite E s k, ofFinite E s' k')) =
      (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) *
        W.modKernel a b h₄ h₇ θ h𝔪 (ThetaLift.pointDatum _ f) P p := by
  rw [modKernel_mul, W.pairWeilRep_ofFinite_modDatum_pointDatum a b h₄ h₇ h𝔪 hk hk' f hcomm,
    pairTheta_smul, ← modKernel_apply]

end WeilData

end TauCeti
