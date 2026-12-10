/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InvariantForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.LocalRep

/-!
# Invariant forms, Hecke polynomials and parahoric types at a split place

Let `E` be a CM field, `G_f` its finite adelic unitary group, `ρ` a representation of `G_f` on `W`,
and `w` a split finite place of `E`, with local representation `ρ.atSplitPlace w hw` of
`GL_n(E_w)`. Write `𝒪_w` for the valuation ring of `E_w` and `k_w` for its residue field.

This file reads three notions in the local representation:

* a sesquilinear form invariant under `G_f` is invariant under `GL_n(E_w)`; in particular the
  positive definite pairing on algebraic modular forms is;
* the Hecke polynomial of `v` at `w` is the statement that `GL_n(𝒪_w)` fixes `v` and that the
  double coset operators of `GL_n(𝒪_w) diag(ϖ 1_j, 1_{n-j}) GL_n(𝒪_w)` of the local representation
  scale `v` by the coefficients;
* a **parahoric type** `(ψ, χ, F)` of `v` for blocks `b : Fin n → Fin (s + 1)`, with block `0`
  numbered by `e : r ↪ Fin n`: an integral matrix `k` whose reduction is block upper triangular
  for `b`, with block `0` equal to `x`, sends `v` to `∏ l, χ l (det k_{l+1}) • ψ (det x) • F x`.

## Main definitions

* `Representation.HasParahoricType`: `v` has the parahoric type `(ψ, χ, F)` for the blocks `b`
  numbered by `e`.

## Main results

* `Representation.IsInvariantSesqForm.atSplitPlace`: an invariant sesquilinear form of `ρ` is
  invariant for `ρ.atSplitPlace w hw`.
* `TauCeti.FramedHermitianSpace.isInvariantSesqForm_algebraicModularFormsPairing_atSplitPlace`:
  the invariant pairing on algebraic modular forms is invariant under `GL_n(E_w)`.
* `Representation.mem_splitSphericalVectors_iff_atSplitPlace`: `v` is spherical at `w` exactly
  when every `k ∈ GL_n(𝒪_w)` fixes it in the local representation.
* `Representation.hasSplitHeckePolynomialAt_iff_atSplitPlace`: the Hecke polynomial at `w` read
  in the local representation.
* `Representation.HasParahoricType.apply_eq_self_of_map_residue_eq_one`: a vector with a parahoric
  type is fixed by the integral matrices with trivial reduction.
* `Representation.hasParahoricType_one_iff`: `v` has the trivial type `(1, ∅, fun _ ↦ v)` for the
  one-block decomposition exactly when `v` is spherical at `w`.

## References

Adapted from `New.isUnitary_localFormRep`, `New.hasHeckePolyAt_iff_localFormRep` and
`New.HasParahoricType` (with the step `h_ker` of `New.HasParahoricType.hasProductLabel`) in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC). There the representation is right translation on
forms on a definite hermitian space; here it is an arbitrary representation of `G_f`.
-/

public section

open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing Matrix Polynomial
open TauCeti TauCeti.finiteAdelicUnitaryGroup HeckeRing.GLn

namespace Representation

variable {E A W : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

section Invariant

variable [CommSemiring A] [StarRing A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {B : W →ₗ⋆[A] W →ₗ[A] A}

/-- A sesquilinear form invariant under `G_f` is invariant under `GL_n(E_w)` acting through the
local representation at a split place `w`. -/
theorem IsInvariantSesqForm.atSplitPlace (hB : IsInvariantSesqForm ρ B)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    IsInvariantSesqForm (ρ.atSplitPlace w hw) B :=
  isInvariantSesqForm_iff.mpr fun g x y ↦ by
    rw [atSplitPlace_apply]
    exact hB.apply _ x y

end Invariant

section Spherical

variable [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {w : HeightOneSpectrum (𝓞 E)}

/-- A vector is spherical at the split place `w` exactly when every `k ∈ GL_n(𝒪_w)` fixes it in
the local representation at `w`. -/
theorem mem_splitSphericalVectors_iff_atSplitPlace (hw : w.conjPlace ≠ w) {v : W} :
    v ∈ ρ.splitSphericalVectors w hw ↔
      ∀ k : GL (Fin n) (w.adicCompletionIntegers E),
        ρ.atSplitPlace w hw (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) k) v =
          v := by
  rw [mem_splitSphericalVectors_iff_mem_weightSpace, mem_weightSpace]
  refine ⟨fun h k ↦ by simpa using h ⟨_, k, rfl⟩, ?_⟩
  rintro h ⟨_, k, rfl⟩
  simpa using h k

end Spherical

section HeckePolynomial

variable [CommRing A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}

/-- At a split place `w` with uniformizer `ϖ` of image `π` in `E_w`, `v` has Hecke polynomial `P`
exactly when, in the local representation of `GL_n(E_w)`, every `k ∈ GL_n(𝒪_w)` fixes `v`, the
double coset operator of `diag(π 1_j, 1_{n-j})` scales `v` by `t j`, and `P` is the Hecke
polynomial with coefficients `t`. -/
theorem hasSplitHeckePolynomialAt_iff_atSplitPlace {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {v : W} {P : A[X]} :
    ρ.HasSplitHeckePolynomialAt w hw v P ↔
      (∀ k : GL (Fin n) (w.adicCompletionIntegers E),
        ρ.atSplitPlace w hw (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) k) v =
          v) ∧
      ∃ t : Fin (n + 1) → A,
        P = glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
        ∀ j : Fin (n + 1), doubleCosetOperator (ρ.atSplitPlace w hw)
          (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
          (minusculeDiag π n j) v = t j • v := by
  have hloc : ρ.atSplitPlace w hw = ρ.comp (ofSplitPlace E (Fin n) w hw) :=
    MonoidHom.ext fun g ↦ atSplitPlace_apply ρ w hw g
  rw [hasSplitHeckePolynomialAt_iff, mem_splitSphericalVectors_iff_atSplitPlace]
  simp only [hloc, splitHeckeOperator_eq (ρ := ρ) hw hϖ hπ]

end HeckePolynomial

section ParahoricType

variable [CommSemiring A] [AddCommMonoid W] [Module A W]
  {w : HeightOneSpectrum (𝓞 E)} {r : Type*} [Fintype r] [DecidableEq r] {s : ℕ}

/-- `v` has the **parahoric type** `(ψ, χ, F)` at the split place `w`. The function `b` cuts the
indices into blocks `0, …, s`, and `e` numbers block `0`. An integral matrix `k` whose reduction
modulo `w` is block upper triangular for `b`, with block `0` equal to `x`, sends `v` to
`∏ l, χ l (det k_{l+1})` times `ψ (det x)` times `F x`, where `k_{l+1}` is the reduction of the
diagonal block `l + 1` of `k`. -/
def HasParahoricType (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (hw : w.conjPlace ≠ w) (v : W) (e : r ↪ Fin n) (b : Fin n → Fin (s + 1))
    (ψ : MulChar (ResidueField (w.adicCompletionIntegers E)) A)
    (χ : Fin s → MulChar (ResidueField (w.adicCompletionIntegers E)) A)
    (F : GL r (ResidueField (w.adicCompletionIntegers E)) → W) : Prop :=
  (∀ i, b i = 0 ↔ i ∈ Set.range e) ∧
  ∀ (k : GL (Fin n) (w.adicCompletionIntegers E))
    (x : GL r (ResidueField (w.adicCompletionIntegers E)))
    (hk : GeneralLinearGroup.map (residue _) k ∈ blockTriangularGroup _ b),
    (GeneralLinearGroup.map (residue _) k : Matrix (Fin n) (Fin n) _).submatrix e e = x.val →
    ρ.atSplitPlace w hw (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) k) v =
      (∏ l : Fin s, χ l (BlockTriangularGroup.diagBlock b l.succ ⟨_, hk⟩).det.val) •
        ψ x.det.val • F x

variable {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {hw : w.conjPlace ≠ w}
  {v : W} {e : r ↪ Fin n} {b : Fin n → Fin (s + 1)}
  {ψ : MulChar (ResidueField (w.adicCompletionIntegers E)) A}
  {χ : Fin s → MulChar (ResidueField (w.adicCompletionIntegers E)) A}
  {F : GL r (ResidueField (w.adicCompletionIntegers E)) → W}

/-- For a vector with a parahoric type, an integral matrix with trivial reduction sends `v` to
`F 1`. -/
private theorem HasParahoricType.apply_eq_of_map_residue_eq_one
    (h : ρ.HasParahoricType hw v e b ψ χ F) {k : GL (Fin n) (w.adicCompletionIntegers E)}
    (hk : GeneralLinearGroup.map (residue _) k = 1) :
    ρ.atSplitPlace w hw (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) k) v =
      F 1 := by
  have hk' : GeneralLinearGroup.map (residue _) k ∈ blockTriangularGroup _ b :=
    hk ▸ one_mem _
  rw [h.2 k 1 hk' (by simp [hk])]
  have hone : (⟨_, hk'⟩ : blockTriangularGroup _ b) = 1 := Subtype.ext hk
  simp [hone]

/-- A vector with a parahoric type is fixed by every integral matrix whose reduction modulo `w`
is trivial. -/
theorem HasParahoricType.apply_eq_self_of_map_residue_eq_one
    (h : ρ.HasParahoricType hw v e b ψ χ F) {k : GL (Fin n) (w.adicCompletionIntegers E)}
    (hk : GeneralLinearGroup.map (residue _) k = 1) :
    ρ.atSplitPlace w hw (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) k) v = v := by
  rw [h.apply_eq_of_map_residue_eq_one hk, ← h.apply_eq_of_map_residue_eq_one (k := 1) (by simp)]
  simp

/-- `v` has the trivial parahoric type `(1, ∅, fun _ ↦ v)` for the one-block decomposition of the
indices exactly when `v` is spherical at `w`. -/
theorem hasParahoricType_one_iff :
    ρ.HasParahoricType hw v (Function.Embedding.refl (Fin n)) (fun _ ↦ (0 : Fin 1)) 1
        Fin.elim0 (fun _ ↦ v) ↔
      v ∈ ρ.splitSphericalVectors w hw := by
  rw [mem_splitSphericalVectors_iff_atSplitPlace]
  have hb (k : GL (Fin n) (w.adicCompletionIntegers E)) :
      GeneralLinearGroup.map (residue _) k ∈ blockTriangularGroup _ (fun _ ↦ (0 : Fin 1)) := by
    simp [mem_blockTriangularGroup_iff, BlockTriangular]
  refine ⟨fun h k ↦ ?_, fun h ↦ ⟨by simp, fun k x _ _ ↦ ?_⟩⟩
  · have hk := h.2 k (GeneralLinearGroup.map (residue _) k) (hb k) rfl
    rw [MulChar.one_apply_coe] at hk
    simpa using hk
  · rw [h k]
    simp [MulChar.one_apply (isUnits_det_units x)]

end ParahoricType

end Representation

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝕜 W : Type*} [CommRing 𝕜]
  [StarRing 𝕜] [Module ℚ 𝕜] [AddCommMonoid W] [Module 𝕜 W]
  {V : FramedHermitianSpace E (1 : Fin n → ℤˣ)}
  {ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) W}
  {B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜}

/-- The `G_f`-invariant pairing on algebraic modular forms is invariant under `GL_n(E_w)` acting
through the local representation at a split place `w`. -/
theorem isInvariantSesqForm_algebraicModularFormsPairing_atSplitPlace
    (hB : Representation.IsInvariantSesqForm (V.coefficientRep ρ) B)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    Representation.IsInvariantSesqForm
      ((V.algebraicModularForms ρ).toRepresentation.atSplitPlace w hw)
      (V.algebraicModularFormsPairing ρ B hB) :=
  (isInvariantSesqForm_algebraicModularFormsPairing hB).atSplitPlace w hw

end TauCeti.FramedHermitianSpace
