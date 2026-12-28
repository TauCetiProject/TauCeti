/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.Completion
public import TauCeti.Algebra.Lie.UniversalEnveloping.BaseChange
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.FilteredAlgebra.ExtendedIdeal.BaseChange

/-!
# Completed enveloping algebras under finite extension of scalars

Let `I` be a finitely generated ideal of a commutative ring `R`, let `L` be an `R`-Lie algebra and
let `S` be a commutative `R`-algebra that is finite and projective as an `R`-module. Write
`Û(L) = I.envelopingAdicCompletion L` for the integral completed enveloping algebra. Then
`Ideal.envelopingAdicCompletionBaseChangeEquiv` is an isomorphism of `S`-algebras

  `S ⊗[R] Û(L) ≃ Û(S ⊗[R] L)`,

the right side completed along the ideal `I S` of `S`. It is the completion of the isomorphism
`S ⊗[R] U(L) ≃ U(S ⊗[R] L)` (`UniversalEnvelopingAlgebra.baseChangeAlgEquiv`), and it sends
`s ⊗ u` to `s • baseChangeRingHom u` for `u` in the image of `U(L)`. Neither freeness of `L`
nor completeness of `R` is needed.

For a complete discrete valuation ring `R` with uniformiser `π`, fraction field `K` and `I = (π)`,
let `K'/K` be a finite extension whose ring of integers `R'` is finite and free over `R`.
Inverting `π` gives `Ideal.envelopingAdicBaseChangeExtendScalarsEquiv`,

  `K' ⊗[K] Û(h)_K ≃ Û(R' ⊗[R] h)_{K'}`,

the base change of the `K`-Banach algebra `Û(h)_K = K ⊗[R] Û(h)` of Ardakov and Wadsley along
`K'/K`, compatibly with the maps from `U(h)`. The completion on the right is along `π R'`, which is
the `π'`-adic completion for a uniformiser `π'` of `R'`, since `π R' = π' ^ e R'` for the
ramification index `e`. The equivalence holds for every Lie lattice `h`, in particular for `πⁿ h`.

Finiteness of `R'` over `R` is needed: the `π`-adic completion does not commute with an infinite
base change such as `R[X]`.

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.9, Lemma (c).
-/

public section

noncomputable section

open TensorProduct TauCeti

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) (L : Type*) [LieRing L] [LieAlgebra R L]
  (S : Type*) [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Projective R S]

/-- **Finite projective base change of the completed enveloping algebra.** For a finitely generated
ideal `I` of `R` and a commutative `R`-algebra `S` that is finite and projective as an `R`-module,
`S ⊗[R] Û(L)` is the completed enveloping algebra of `S ⊗[R] L` along `I S`: the completion of
`S ⊗[R] U(L) ≃ U(S ⊗[R] L)`. -/
def envelopingAdicCompletionBaseChangeEquiv (hI : I.FG) :
    S ⊗[R] I.envelopingAdicCompletion L ≃ₐ[S]
      (I.map (algebraMap R S)).envelopingAdicCompletion (S ⊗[R] L) :=
  (I.extendedIdealCompletionBaseChangeEquiv S hI).trans
    ((I.map (algebraMap R S)).extendedIdealCompletionCongr
      (UniversalEnvelopingAlgebra.baseChangeAlgEquiv R S L))

/-- The base change isomorphism sends `s ⊗ u` to `s • baseChangeRingHom u`, for `u` in the image
of `U(L)`. -/
@[simp]
theorem envelopingAdicCompletionBaseChangeEquiv_tmul_toCompletion (hI : I.FG) (s : S)
    (u : UniversalEnvelopingAlgebra R L) :
    I.envelopingAdicCompletionBaseChangeEquiv L S hI
        (s ⊗ₜ (I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
          u) =
      ((I.map (algebraMap R S)).map
          (algebraMap S (UniversalEnvelopingAlgebra S (S ⊗[R] L)))).algFiltration.toCompletion
        (s • UniversalEnvelopingAlgebra.baseChangeRingHom R S L u) := by
  rw [envelopingAdicCompletionBaseChangeEquiv, AlgEquiv.trans_apply,
    extendedIdealCompletionBaseChangeEquiv_tmul_toCompletion,
    extendedIdealCompletionCongr_toCompletion, UniversalEnvelopingAlgebra.baseChangeAlgEquiv_tmul]

/-- The inverse of the base change isomorphism sends the generator `ι (s ⊗ x)` to `s ⊗ ι x`. -/
theorem envelopingAdicCompletionBaseChangeEquiv_symm_toCompletion_ι_tmul (hI : I.FG) (s : S)
    (x : L) :
    (I.envelopingAdicCompletionBaseChangeEquiv L S hI).symm
        (((I.map (algebraMap R S)).map
            (algebraMap S (UniversalEnvelopingAlgebra S (S ⊗[R] L)))).algFiltration.toCompletion
          (UniversalEnvelopingAlgebra.ι S (s ⊗ₜ[R] x))) =
      s ⊗ₜ (I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
        (UniversalEnvelopingAlgebra.ι R x) := by
  rw [envelopingAdicCompletionBaseChangeEquiv, AlgEquiv.symm_trans_apply,
    extendedIdealCompletionCongr_symm, extendedIdealCompletionCongr_toCompletion,
    UniversalEnvelopingAlgebra.baseChangeAlgEquiv_symm_ι_tmul,
    extendedIdealCompletionBaseChangeEquiv_symm_toCompletion_tmul]

/-- The `simp`-normal form of `envelopingAdicCompletionBaseChangeEquiv_symm_toCompletion_ι_tmul`,
stated for the canonical generators as `simp` writes them. -/
@[simp]
theorem envelopingAdicCompletionBaseChangeEquiv_symm_toCompletion_ι_tmul' (hI : I.FG) (s : S)
    (x : L) :
    (I.envelopingAdicCompletionBaseChangeEquiv L S hI).symm
        (((I.map (algebraMap R S)).map
            (algebraMap S (UniversalEnvelopingAlgebra S (S ⊗[R] L)))).algFiltration.toCompletion
          (UniversalEnvelopingAlgebra.mkAlgHom S (S ⊗[R] L) (TensorAlgebra.ι S (s ⊗ₜ[R] x)))) =
      s ⊗ₜ (I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
        (UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) :=
  I.envelopingAdicCompletionBaseChangeEquiv_symm_toCompletion_ι_tmul L S hI s x

variable (K K' : Type*) [CommRing K] [Algebra R K] [CommRing K'] [Algebra R K'] [Algebra K K']
  [IsScalarTower R K K'] [Algebra S K'] [IsScalarTower R S K']

/-- **Base change of `Û(L)_K` along a finite extension.** For `R → K` and `R → S → K'` with `K'`
a `K`-algebra, and `S` finite and projective over `R`, extending the scalars of
`Û(L)_K = K ⊗[R] Û(L)` from `K` to `K'` gives `Û(S ⊗[R] L)_{K'} = K' ⊗[S] Û(S ⊗[R] L)`, completed
along `I S`. For `R` a complete discrete valuation ring with fraction field `K`, `I = (π)`, and
`K'/K` a finite extension whose ring of integers `S` is finite and free over `R`, this is
`K' ⊗[K] Û(h)_K ≃ Û(S ⊗[R] h)_{K'}`. -/
def envelopingAdicBaseChangeExtendScalarsEquiv (hI : I.FG) :
    K' ⊗[K] (K ⊗[R] I.envelopingAdicCompletion L) ≃ₐ[K']
      K' ⊗[S] (I.map (algebraMap R S)).envelopingAdicCompletion (S ⊗[R] L) :=
  (Algebra.TensorProduct.baseChangeTowerAlgEquiv R K _ K').trans <|
    (Algebra.TensorProduct.baseChangeTowerAlgEquiv R S _ K').symm.trans <|
      Algebra.TensorProduct.congr AlgEquiv.refl (I.envelopingAdicCompletionBaseChangeEquiv L S hI)

/-- The base change isomorphism of `Û(L)_K` is compatible with the maps from `U(L)`: it sends
`a ⊗ (b ⊗ u)` to `(b • a) ⊗ baseChangeRingHom u`, for `u` in the image of `U(L)`. -/
@[simp]
theorem envelopingAdicBaseChangeExtendScalarsEquiv_tmul_tmul_toCompletion (hI : I.FG) (a : K')
    (b : K) (u : UniversalEnvelopingAlgebra R L) :
    I.envelopingAdicBaseChangeExtendScalarsEquiv L S K K' hI
        (a ⊗ₜ (b ⊗ₜ
          (I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion u)) =
      (b • a) ⊗ₜ ((I.map (algebraMap R S)).map
          (algebraMap S (UniversalEnvelopingAlgebra S (S ⊗[R] L)))).algFiltration.toCompletion
        (UniversalEnvelopingAlgebra.baseChangeRingHom R S L u) := by
  simp [envelopingAdicBaseChangeExtendScalarsEquiv]

/-- The inverse of the base change isomorphism of `Û(L)_K` sends `a ⊗ ι (s ⊗ x)` to
`(s • a) ⊗ (1 ⊗ ι x)`. -/
theorem envelopingAdicBaseChangeExtendScalarsEquiv_symm_tmul_toCompletion_ι_tmul (hI : I.FG)
    (a : K') (s : S) (x : L) :
    (I.envelopingAdicBaseChangeExtendScalarsEquiv L S K K' hI).symm
        (a ⊗ₜ ((I.map (algebraMap R S)).map
            (algebraMap S (UniversalEnvelopingAlgebra S (S ⊗[R] L)))).algFiltration.toCompletion
          (UniversalEnvelopingAlgebra.ι S (s ⊗ₜ[R] x))) =
      (s • a) ⊗ₜ ((1 : K) ⊗ₜ
        (I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
          (UniversalEnvelopingAlgebra.ι R x)) := by
  simp [envelopingAdicBaseChangeExtendScalarsEquiv]

/-- The `simp`-normal form of
`envelopingAdicBaseChangeExtendScalarsEquiv_symm_tmul_toCompletion_ι_tmul`, stated for the
canonical generators as `simp` writes them. -/
@[simp]
theorem envelopingAdicBaseChangeExtendScalarsEquiv_symm_tmul_toCompletion_ι_tmul' (hI : I.FG)
    (a : K') (s : S) (x : L) :
    (I.envelopingAdicBaseChangeExtendScalarsEquiv L S K K' hI).symm
        (a ⊗ₜ ((I.map (algebraMap R S)).map
            (algebraMap S (UniversalEnvelopingAlgebra S (S ⊗[R] L)))).algFiltration.toCompletion
          (UniversalEnvelopingAlgebra.mkAlgHom S (S ⊗[R] L) (TensorAlgebra.ι S (s ⊗ₜ[R] x)))) =
      (s • a) ⊗ₜ ((1 : K) ⊗ₜ
        (I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
          (UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x))) :=
  I.envelopingAdicBaseChangeExtendScalarsEquiv_symm_tmul_toCompletion_ι_tmul L S K K' hI a s x

end Ideal
