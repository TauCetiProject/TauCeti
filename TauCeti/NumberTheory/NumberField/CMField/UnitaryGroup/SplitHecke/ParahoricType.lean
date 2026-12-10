/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.LocalRep

/-!
# Parahoric types at a split place

Let `E` be a CM field, `G_f` its finite adelic unitary group, `ρ` a representation of `G_f` on `W`,
and `w` a split finite place of `E`, with local representation `ρ.atSplitPlace w hw` of
`GL_n(E_w)`. Write `𝒪_w` for the valuation ring of `E_w` and `k_w` for its residue field.

A vector `v` has the **parahoric type** `(ψ, χ, F)` for blocks `b : Fin n → Fin (s + 1)`, with
block `0` numbered by `e : r ↪ Fin n`, when every integral matrix `k` whose reduction modulo `w`
is block upper triangular for `b`, with block `0` equal to `x`, sends `v` to
`∏ l, χ l (det k_{l+1}) • ψ (det x) • F x`. Such `k` form the parahoric subgroup
`parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal 𝒪_w)`, by
`TauCeti.comap_generalLinearGroupMap_residue_blockTriangularGroup`.

## Main definitions

* `Representation.HasParahoricType`: `v` has the parahoric type `(ψ, χ, F)` for the blocks `b`
  numbered by `e`.

## Main results

* `Representation.HasParahoricType.apply_eq_of_map_residue_eq_one`: an integral matrix with
  trivial reduction sends a vector with a parahoric type to `F 1`.
* `Representation.HasParahoricType.apply_eq_self_of_map_residue_eq_one`: a vector with a parahoric
  type is fixed by the integral matrices with trivial reduction.
* `Representation.hasParahoricType_one_iff`: `v` has the trivial type `(1, ∅, fun _ ↦ v)` for the
  one-block decomposition exactly when `v` is spherical at `w`.

## References

Adapted from `New.HasParahoricType` (with the step `h_ker` of
`New.HasParahoricType.hasProductLabel`) in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC). There the representation is right translation on
forms on a definite hermitian space; here it is an arbitrary representation of `G_f`.
-/

public section

open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing Matrix
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E A W : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  [CommSemiring A] [AddCommMonoid W] [Module A W] {r : Type*} [Fintype r] [DecidableEq r] {s : ℕ}

/-- `v` has the **parahoric type** `(ψ, χ, F)` at the split place `w`. The function `b` cuts the
indices into blocks `0, …, s`, and `e` numbers block `0`. An integral matrix `k` whose reduction
modulo `w` is block upper triangular for `b` (that is, `k` lies in the parahoric subgroup
`parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal _)`), with block `0` equal to `x`, sends
`v` to `∏ l, χ l (det k_{l+1})` times `ψ (det x)` times `F x`, where `k_{l+1}` is the reduction
of the diagonal block `l + 1` of `k`. -/
structure HasParahoricType (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) (v : W) (e : r ↪ Fin n)
    (b : Fin n → Fin (s + 1)) (ψ : MulChar (ResidueField (w.adicCompletionIntegers E)) A)
    (χ : Fin s → MulChar (ResidueField (w.adicCompletionIntegers E)) A)
    (F : GL r (ResidueField (w.adicCompletionIntegers E)) → W) : Prop where
  /-- Block `0` is the image of `e`. -/
  range_eq : ∀ i, b i = 0 ↔ i ∈ Set.range e
  /-- An integral matrix with block upper triangular reduction and block `0` equal to `x` acts
  on `v` through the characters `χ l` of the other blocks, `ψ` and `F x`. -/
  apply_eq : ∀ (k : GL (Fin n) (w.adicCompletionIntegers E))
    (x : GL r (ResidueField (w.adicCompletionIntegers E)))
    (hk : GeneralLinearGroup.map (residue _) k ∈ blockTriangularGroup _ b),
    (GeneralLinearGroup.map (residue _) k : Matrix (Fin n) (Fin n) _).submatrix e e = x.val →
    ρ.atSplitPlace w hw (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) k) v =
      (∏ l : Fin s, χ l (BlockTriangularGroup.diagBlock b l.succ ⟨_, hk⟩).det.val) •
        ψ x.det.val • F x

variable {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w}
  {v : W} {e : r ↪ Fin n} {b : Fin n → Fin (s + 1)}
  {ψ : MulChar (ResidueField (w.adicCompletionIntegers E)) A}
  {χ : Fin s → MulChar (ResidueField (w.adicCompletionIntegers E)) A}
  {F : GL r (ResidueField (w.adicCompletionIntegers E)) → W}

/-- For a vector `v` with a parahoric type `(ψ, χ, F)`, an integral matrix whose reduction modulo
`w` is trivial sends `v` to `F 1`. -/
theorem HasParahoricType.apply_eq_of_map_residue_eq_one
    (h : ρ.HasParahoricType w hw v e b ψ χ F) {k : GL (Fin n) (w.adicCompletionIntegers E)}
    (hk : GeneralLinearGroup.map (residue _) k = 1) :
    ρ.atSplitPlace w hw (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) k) v =
      F 1 := by
  have hk' : GeneralLinearGroup.map (residue _) k ∈ blockTriangularGroup _ b :=
    hk ▸ one_mem _
  rw [h.apply_eq k 1 hk' (by simp [hk])]
  have hone : (⟨_, hk'⟩ : blockTriangularGroup _ b) = 1 := Subtype.ext hk
  simp [hone]

/-- A vector with a parahoric type is fixed by every integral matrix whose reduction modulo `w`
is trivial. -/
theorem HasParahoricType.apply_eq_self_of_map_residue_eq_one
    (h : ρ.HasParahoricType w hw v e b ψ χ F) {k : GL (Fin n) (w.adicCompletionIntegers E)}
    (hk : GeneralLinearGroup.map (residue _) k = 1) :
    ρ.atSplitPlace w hw (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) k) v = v := by
  rw [h.apply_eq_of_map_residue_eq_one hk, ← h.apply_eq_of_map_residue_eq_one (k := 1) (by simp)]
  simp

/-- `v` has the trivial parahoric type `(1, ∅, fun _ ↦ v)` for the one-block decomposition of the
indices exactly when `v` is spherical at `w`. -/
theorem hasParahoricType_one_iff :
    ρ.HasParahoricType w hw v (Function.Embedding.refl (Fin n)) (fun _ ↦ (0 : Fin 1)) 1
        Fin.elim0 (fun _ ↦ v) ↔
      v ∈ ρ.splitSphericalVectors w hw := by
  rw [mem_splitSphericalVectors_iff_atSplitPlace]
  have hb (k : GL (Fin n) (w.adicCompletionIntegers E)) :
      GeneralLinearGroup.map (residue _) k ∈ blockTriangularGroup _ (fun _ ↦ (0 : Fin 1)) := by
    simp [mem_blockTriangularGroup_iff, BlockTriangular]
  refine ⟨fun h k ↦ ?_, fun h ↦ ⟨by simp, fun k x _ _ ↦ ?_⟩⟩
  · have hk := h.apply_eq k (GeneralLinearGroup.map (residue _) k) (hb k) rfl
    rw [MulChar.one_apply_coe] at hk
    simpa using hk
  · rw [h k]
    simp [MulChar.one_apply (isUnits_det_units x)]

end Representation
