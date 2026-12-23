/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Equivariant

/-!
# The unipotent characters of two gradings and the string map between them

Let `S` and `T` be hermitian spaces with adelic frames over a CM field `E`, with gradings `Y` and
`Y'` whose strings have lengths `m + 1` and `m`, for the same self-adjoint constants `N ≠ 0` and
`c`. Let `T₀ : S → T` be the string map (`Matrix.Grading.stringMap`), let `t ∈ E` be skew-adjoint,
and let `ψ` be the standard character of the adeles.

Since `T₀†T₀` is the shift of `Y`, the adelic Heisenberg datum of `Hom(S, T)` pairs `T₀ g` with `T₀`
to `ψ_U(g)`, the unipotent character of `Y` for `ψ(t ·)`. Since `T₀T₀†` is the shift of `Y'`, it
pairs `h T₀` with `T₀` to the unipotent character of `Y'` at `h`. For `t = j / 2` this datum is that
of the Weil representation, and the two identities compare the phase by which a unipotent element
moves the constant term of a theta value at `T₀` with the characters of Bessel periods.

## Main results

* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_stringMap_eq_besselUnipotentChar_source`:
  the unipotent character of the source.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_stringMap_eq_besselUnipotentChar_target`:
  the unipotent character of the target.

## References

Adapted from the proofs of `New.Grading.IsEquivariant.unipotent_mul_constTerm` and
`New.Grading.isEquivariant_unfoldStep` in `src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
  (t : E) (ht : t ∈ skewAdjoint E) {X X' : Type*} [DecidableEq X] [DecidableEq X'] {m : ℕ} {N c : E}
  (Y : S.gram.Grading X (m + 1) N c) (Y' : T.gram.Grading X' m N c)

/-- **The unipotent character of the source as an adelic datum**: for the string map `T₀ : S → T` of
two gradings with the same self-adjoint constants and `N ≠ 0`, the datum of `T₀ g` and `T₀` is
`ψ_U(g)` for the character `ψ(t ·)`, because `T₀†T₀` is the shift of the source. -/
theorem adelicHeisenbergDatum_stringMap_eq_besselUnipotentChar_source [Fintype X] (hN : N ≠ 0)
    (hN' : star N = N) (hc : star c = c) (g : adelicUnitaryGroup E s) :
    adelicHeisenbergDatum (n' × n) t ht (pairSigns s' s)
        (adelicUnitaryGroup.onHom E s s' (g⁻¹, 1) •
          (S.hom T).rationalVectors (vec (Y.stringMap Y')ᵀ))
        ((S.hom T).rationalVectors (vec (Y.stringMap Y')ᵀ)) =
      S.besselUnipotentChar Y ((adeleAddChar E).mulShift (algebraMap E 𝔸[E] t)) g := by
  rw [adelicHeisenbergDatum_onHom_smul_rationalVectors,
    besselUnipotentChar_eq_matrixProdTracePairing_shift,
    AddChar.mulShift_apply, ← matrixProdTracePairing_smul,
    ← Y.formAdjoint_stringMap_mul_stringMap Y' hN.isUnit hN' hc, ← Matrix.smul_mul,
    ← matrixProdTracePairing_map_mul]
  simp only [inv_inv, map_one, Prod.fst_one, Prod.snd_one, Matrix.one_mul]

/-- **The unipotent character of the target as an adelic datum**: for the string map `T₀ : S → T` of
two gradings with the same self-adjoint constants and `N ≠ 0`, the datum of `h T₀` and `T₀` is
`ψ_U(h)` for the character `ψ(t ·)`, because `T₀T₀†` is the shift of the target. -/
theorem adelicHeisenbergDatum_stringMap_eq_besselUnipotentChar_target [Fintype X'] (hN : N ≠ 0)
    (hN' : star N = N) (hc : star c = c) (h : adelicUnitaryGroup E s') :
    adelicHeisenbergDatum (n' × n) t ht (pairSigns s' s)
        (adelicUnitaryGroup.onHom E s s' (1, h) •
          (S.hom T).rationalVectors (vec (Y.stringMap Y')ᵀ))
        ((S.hom T).rationalVectors (vec (Y.stringMap Y')ᵀ)) =
      T.besselUnipotentChar Y' ((adeleAddChar E).mulShift (algebraMap E 𝔸[E] t)) h := by
  rw [adelicHeisenbergDatum_onHom_smul_rationalVectors,
    besselUnipotentChar_eq_matrixProdTracePairing_shift,
    AddChar.mulShift_apply, ← matrixProdTracePairing_smul,
    ← Y.stringMap_mul_formAdjoint_stringMap Y' hN.isUnit hN' hc, ← Matrix.mul_smul,
    ← matrixProdTracePairing_mul_map]
  simp only [inv_one, map_one, Prod.fst_one, Prod.snd_one, Matrix.mul_one]

end TauCeti.FramedHermitianSpace
