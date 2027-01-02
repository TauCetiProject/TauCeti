/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Pairs
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.DoubleLiftGluing
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Translations
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces

/-!
# Plain and glued tensors of a chain of double lifts

Let `W` be Weil data for a CM field `E`, let `X : ℕ → Type*` be a chain of finite index types
`X_0, X_1, …`, and let `s_j` be signatures of `Hom(X_j, X_{j+1})`. Grouping the chain into `p`
double lifts `X_{2i} → X_{2i+1} → X_{2i+2}`, the tensor space of data for the chain is
`⨂_{i : Fin p} (𝒮(Hom(X_{2i}, X_{2i+1})) ⊗ 𝒮(Hom(X_{2i+1}, X_{2i+2})))`
(`TauCeti.WeilData.ChainTensor`), the `PiTensorProduct` of pairs of full data spaces.

For a translation `x` (`TauCeti.WeilData.ChainTranslation`) with translates
`v_j(x) = ϱ_f(x_j) vac°` (`TauCeti.WeilData.chainTranslate`), the *plain vacuum* of `x` is the
pure tensor `⨂_i (v_{2i}(x) ⊗ v_{2i+1}(x))` (`TauCeti.WeilData.plainVacuum`); flattening the pairs
along `TauCeti.PiTensorProduct.ofPairsMap` gives `⨂_{k : Fin (2 * p)} v_k(x)`. The *chain gluing
operator* (`TauCeti.WeilData.chainGluing`) is `⨂_i Glue_i`, where `Glue_i` is the double-lift
gluing `TauCeti.WeilData.doubleLiftGluing` of the `i`-th double lift with distinguished basis
vectors `last i` and `last (i + 1)`. The *glued vacuum* of `x` is
`⨂_i Glue_i(v_{2i}(x) ⊗ v_{2i+1}(x))` (`TauCeti.WeilData.gluedVacuum`), the image of the plain
vacuum under the chain gluing operator. For a finitely supported coefficient function `Ψ` on
translations, the *plain tensor* and the *glued tensor* are `∑_x Ψ(x) • plainVacuum(x)` and
`∑_x Ψ(x) • gluedVacuum(x)` (`TauCeti.WeilData.plainTensor`, `TauCeti.WeilData.gluedTensor`).

## Main definitions

* `TauCeti.WeilData.ChainTensor`: the tensor space of data for `p` double lifts.
* `TauCeti.WeilData.plainVacuum`, `TauCeti.WeilData.plainTensor`: the unglued vacuum and plain
  tensor of a finitely supported coefficient function on translations.
* `TauCeti.WeilData.chainGluing`, `TauCeti.WeilData.gluedVacuum`, `TauCeti.WeilData.gluedTensor`:
  the chain gluing operator, the glued vacuum of a translation, and the glued tensor.
* `TauCeti.WeilData.ChainTranslation.gluingShift`: the residue shifts of the translations.

## Main results

* `TauCeti.WeilData.ofPairsMap_plainVacuum`, `TauCeti.WeilData.ofPairsMap_plainTensor`:
  flattening the paired plain vacuum and plain tensor recovers `⨂_k v_k(x)` and its sum.
* `TauCeti.WeilData.gluedVacuum_eq_chainGluing_plainVacuum`,
  `TauCeti.WeilData.gluedTensor_eq_chainGluing_comp_plainTensor`: the glued vacuum and glued
  tensor are the images of the plain vacuum and plain tensor under `chainGluing`.
* `TauCeti.WeilData.gluedVacuum_eq_sum`: expanding the glued vacuum over tuples of residue classes.
* `TauCeti.WeilData.ChainTranslation.gluingShift_def`,
  `TauCeti.WeilData.ChainTranslation.gluingShift_two_mul`,
  `TauCeti.WeilData.ChainTranslation.gluingShift_two_mul_add_one`,
  `TauCeti.WeilData.ChainTranslation.gluingShift_of_ge`: the residue shift interleaves pole
  columns and rows within the chain and vanishes beyond it.
* `TauCeti.WeilData.ChainTranslation.isSupportedOn_gluingShift`: the residue shift is supported
  at the gluing places and their conjugates.
* `TauCeti.WeilData.gluedVacuum_eq_sum_plainVacuum`: the glued vacuum is a residue sum of shifted
  plain vacua when the original translation pairs integrally with each shift at each step.
* `TauCeti.WeilData.gluedTensor_eq_sum_plainVacuum`: the same expansion for a coefficient function
  supported on translations that vanish at the gluing places and their conjugates in the chain.
* `TauCeti.WeilData.gluedVacuum_empty`: with no places to glue at, the glued vacuum is the plain
  vacuum.
* `TauCeti.WeilData.isBoundedCombination_tprod_gluedVacuum`: a pure tensor of double-lift data
  as a bounded combination of glued vacua from factor-wise glued-vacuum combinations.

## Provenance

Adapted from `New.Data.ChainTensor`, `New.Data.gluedDoubleLiftDatum`, `New.Data.gluedVacuum`,
`New.Data.plainTensor` and `New.Data.gluedTensor` in `src/New/UpperBound/Objects/Columns.lean`
(and `New.Data.ungluedVacuum` in `src/New/UpperBound/Divisibility/ChainDatumExpansion.lean`) of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the chain and the scale are fields of a fixed
datum, and tensors are built on a custom `TensorChain` of finite parts; here they are parameters,
and the tensor space is Mathlib's `PiTensorProduct` of pairs of full data spaces.

## References

* The residue-shift identity follows `New.Data.IsChainDatum.gluedTensor_eq_sum_translates` in
  `grh/src/New/UpperBound/Divisibility/ChainDatumExpansion.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) at `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open Matrix NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

namespace WeilData

namespace ChainTranslation

variable {X : ℕ → Type*} [∀ i : ℕ, DecidableEq (X (2 * i))]
  (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ)

/-- The shift attached to the residue choices of the double lifts. The even steps use the pole
columns and the odd steps use pole rows with conjugated residues. -/
noncomputable def gluingShift (last : ∀ i, X (2 * i)) {p : ℕ}
    (y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N) : ChainTranslation E X :=
  ofPairs fun i ↦
    (poleColumn P N (last i) (y i),
      poleRow (c := X (2 * ((i : ℕ) + 1))) P N (last ((i : ℕ) + 1)) (y i))

/-- The residue shift is the chain translation formed by interleaving its pole columns and rows. -/
theorem gluingShift_def (last : ∀ i, X (2 * i)) {p : ℕ}
    (y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N) : gluingShift P N last y =
      ofPairs fun i ↦
        (poleColumn P N (last i) (y i),
          poleRow (c := X (2 * ((i : ℕ) + 1))) P N (last ((i : ℕ) + 1)) (y i)) :=
  (rfl)

/-- The residue shift at the even step of a double lift is its pole column. -/
@[simp]
theorem gluingShift_two_mul (last : ∀ i, X (2 * i)) {p : ℕ}
    (y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N) (i : Fin p) :
    gluingShift P N last y (2 * (i : ℕ)) = poleColumn P N (last i) (y i) := by
  simp only [gluingShift_def, ofPairs_two_mul]

/-- The residue shift at the odd step of a double lift is its pole row. -/
@[simp]
theorem gluingShift_two_mul_add_one (last : ∀ i, X (2 * i)) {p : ℕ}
    (y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N) (i : Fin p) :
    gluingShift P N last y (2 * (i : ℕ) + 1) =
      poleRow P N (last ((i : ℕ) + 1)) (y i) := by
  simp only [gluingShift_def, ofPairs_two_mul_add_one]

/-- The residue shift vanishes at every step from position `2 * p` onward. -/
@[simp]
theorem gluingShift_of_ge (last : ∀ i, X (2 * i)) {p : ℕ}
    (y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N) {j : ℕ} (hj : 2 * p ≤ j) :
    gluingShift P N last y j = 0 := by
  simp only [gluingShift_def, ofPairs_of_ge _ hj]

/-- The residue shift is supported at the gluing places and their conjugates. -/
theorem isSupportedOn_gluingShift (last : ∀ i, X (2 * i)) {p : ℕ}
    (y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N) :
    IsSupportedOn ((P : Set _) ∪ conjPlace ⁻¹' (P : Set _)) (gluingShift P N last y) := by
  refine isSupportedOn_iff_forall.2 fun j a v hv ↦ ?_
  by_cases hj : 2 * p ≤ j
  · rw [gluingShift_of_ge P N last y hj, Pi.zero_apply, FiniteAdeleRing.zero_apply]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · let i' : Fin p := ⟨i, by omega⟩
    rw [gluingShift_two_mul P N last y i']
    exact poleColumn_apply_of_notMem (last i') (y i') a (fun h ↦ hv (Or.inl h))
  · let i' : Fin p := ⟨i, by omega⟩
    rw [gluingShift_two_mul_add_one P N last y i']
    exact poleRow_apply_of_notMem (c := X (2 * ((i' : ℕ) + 1)))
      (last ((i' : ℕ) + 1)) (y i') a (fun h ↦ hv (Or.inr h))

end ChainTranslation

variable {X : ℕ → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

/-- The tensor space `⨂_{i : Fin p} (𝒮(Hom(X_{2i}, X_{2i+1})) ⊗ 𝒮(Hom(X_{2i+1}, X_{2i+2})))`
of data for a chain of `p` double lifts `X_0 → X_1 → ⋯ → X_{2p}` with signatures `s`. -/
abbrev ChainTensor (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ) : Type _ :=
  ⨂[ℂ] i : Fin p, (W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1)))

/-- The **plain vacuum** (unglued tensor) of a translation `x` for `p` double lifts:
`⨂_{i : Fin p} (v_{2i}(x) ⊗ v_{2i+1}(x))`. -/
noncomputable def plainVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (x : ChainTranslation E X) : W.ChainTensor s p :=
  PiTensorProduct.tprod ℂ fun i : Fin p ↦
    W.chainTranslate c s x (2 * i) ⊗ₜ[ℂ] W.chainTranslate c s x (2 * i + 1)

/-- The plain vacuum of `x` is the pure tensor of `v_{2i}(x) ⊗ v_{2i+1}(x)`. -/
theorem plainVacuum_def (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (x : ChainTranslation E X) :
    W.plainVacuum c s p x =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.chainTranslate c s x (2 * i) ⊗ₜ[ℂ] W.chainTranslate c s x (2 * i + 1) :=
  (rfl)

/-- The plain vacuum of a translation whose first `2 * p` matrices are integral is the tensor of
the integral vacua. -/
theorem plainVacuum_of_mem_piIntegralAdeles (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    {x : ChainTranslation E X}
    (hx : ∀ j < 2 * p, x j ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j)) :
    W.plainVacuum c s p x =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.integralVacuum c (s (2 * i)) ⊗ₜ[ℂ] W.integralVacuum c (s (2 * i + 1)) := by
  rw [plainVacuum_def]
  congr 1
  ext i
  rw [W.chainTranslate_of_mem_piIntegralAdeles c s (hx (2 * i) (by omega)),
    W.chainTranslate_of_mem_piIntegralAdeles c s (hx (2 * i + 1) (by omega))]

/-- The plain vacuum of the zero translation is the tensor of the integral vacua. -/
@[simp]
theorem plainVacuum_zero (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ) :
    W.plainVacuum c s p 0 =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.integralVacuum c (s (2 * i)) ⊗ₜ[ℂ] W.integralVacuum c (s (2 * i + 1)) :=
  W.plainVacuum_of_mem_piIntegralAdeles c s p fun _ _ ↦ zero_mem _

/-- Flattening the paired plain vacuum along `TauCeti.PiTensorProduct.ofPairsMap` recovers
`⨂_{k : Fin (2 * p)} v_k(x)`. -/
@[simp]
theorem ofPairsMap_plainVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (x : ChainTranslation E X) :
    TauCeti.PiTensorProduct.ofPairsMap ℂ (fun j ↦ W.spaceOfData (s j)) p
        (W.plainVacuum c s p x) =
      PiTensorProduct.tprod ℂ fun k : Fin (2 * p) ↦ W.chainTranslate c s x k :=
  TauCeti.PiTensorProduct.ofPairsMap_tprod_tmul (fun j ↦ W.chainTranslate c s x j) p

/-- The **plain tensor** of a finitely supported coefficient function `Ψ` on translations:
`∑_x Ψ(x) • ⨂_i (v_{2i}(x) ⊗ v_{2i+1}(x))`. -/
noncomputable def plainTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ) :
    (ChainTranslation E X →₀ ℂ) →ₗ[ℂ] W.ChainTensor s p :=
  Finsupp.linearCombination ℂ (W.plainVacuum c s p)

/-- The plain tensor of `Ψ` is `∑_x Ψ(x) • plainVacuum(x)`. -/
theorem plainTensor_apply (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (Ψ : ChainTranslation E X →₀ ℂ) :
    W.plainTensor c s p Ψ = Ψ.sum fun x a ↦ a • W.plainVacuum c s p x :=
  Finsupp.linearCombination_apply _ _

/-- The plain tensor of a single coefficient `a` at `x` is `a • plainVacuum(x)`. -/
@[simp]
theorem plainTensor_single (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (x : ChainTranslation E X) (a : ℂ) :
    W.plainTensor c s p (Finsupp.single x a) = a • W.plainVacuum c s p x :=
  Finsupp.linearCombination_single _ _ _

/-- Flattening the plain tensor of `Ψ` along `TauCeti.PiTensorProduct.ofPairsMap` gives
`∑_x Ψ(x) • ⨂_{k : Fin (2 * p)} v_k(x)`. -/
theorem ofPairsMap_plainTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    (Ψ : ChainTranslation E X →₀ ℂ) :
    TauCeti.PiTensorProduct.ofPairsMap ℂ (fun j ↦ W.spaceOfData (s j)) p
        (W.plainTensor c s p Ψ) =
      Ψ.sum fun x a ↦
        a • PiTensorProduct.tprod ℂ fun k : Fin (2 * p) ↦ W.chainTranslate c s x k := by
  rw [plainTensor_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, ofPairsMap_plainVacuum]

variable (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) [NeZero N]

/-- The **gluing operator** on a chain of `p` double lifts `X_0 → X_1 → ⋯ → X_{2p}`:
`⨂_{i : Fin p} Glue_i`, where `Glue_i` is `doubleLiftGluing` for the `i`-th double lift
`X_{2i} → X_{2i+1} → X_{2i+2}` with distinguished basis vectors `last i` and `last (i + 1)`. -/
noncomputable def chainGluing (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i)) (p : ℕ) :
    Module.End ℂ (W.ChainTensor s p) :=
  PiTensorProduct.map fun i : Fin p ↦
    W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1))

/-- The chain gluing operator is the tensor product of the double-lift gluings `Glue_i`. -/
theorem chainGluing_def (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i)) (p : ℕ) :
    W.chainGluing P N s last p =
      PiTensorProduct.map fun i : Fin p ↦
        W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1)) :=
  (rfl)

/-- Applying `chainGluing` to a pure tensor applies `doubleLiftGluing` to each double lift. -/
@[simp]
theorem chainGluing_tprod (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i)) (p : ℕ)
    (f : ∀ i : Fin p, W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1))) :
    W.chainGluing P N s last p (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1)) (f i) :=
  PiTensorProduct.map_tprod _ f

/-- The **glued vacuum** of a translation `x` for `p` double lifts:
`⨂_{i : Fin p} Glue_i(v_{2i}(x) ⊗ v_{2i+1}(x))`. -/
noncomputable def gluedVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) : W.ChainTensor s p :=
  PiTensorProduct.tprod ℂ fun i : Fin p ↦
    W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1))
      (W.chainTranslate c s x (2 * i) ⊗ₜ[ℂ] W.chainTranslate c s x (2 * i + 1))

/-- The glued vacuum of `x` is `⨂_{i : Fin p} Glue_i(v_{2i}(x) ⊗ v_{2i+1}(x))`. -/
theorem gluedVacuum_def (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) :
    W.gluedVacuum P N c s last p x =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦
        W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1))
          (W.chainTranslate c s x (2 * i) ⊗ₜ[ℂ] W.chainTranslate c s x (2 * i + 1)) :=
  (rfl)

/-- The glued vacuum of `x` is the image of the plain vacuum of `x` under `chainGluing`. -/
theorem gluedVacuum_eq_chainGluing_plainVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (last : ∀ i, X (2 * i)) (p : ℕ) (x : ChainTranslation E X) :
    W.gluedVacuum P N c s last p x = W.chainGluing P N s last p (W.plainVacuum c s p x) :=
  (W.chainGluing_tprod P N s last p _).symm

open scoped Classical in
/-- Expanding the glued vacuum over tuples of residue classes `y` for the `p` double lifts. -/
theorem gluedVacuum_eq_sum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) :
    W.gluedVacuum P N c s last p x =
      ∑ y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N,
        PiTensorProduct.tprod ℂ fun i : Fin p ↦
          W.finHeisenbergOp (s (2 * i)) (poleColumn P N (last i) (y i))
              (W.chainTranslate c s x (2 * i)) ⊗ₜ[ℂ]
            W.finHeisenbergOp (s (2 * i + 1)) (poleRow P N (last ((i : ℕ) + 1)) (y i))
              (W.chainTranslate c s x (2 * i + 1)) := by
  simp_rw [gluedVacuum_def, doubleLiftGluing_tmul]
  rw [MultilinearMap.map_sum_finset]
  simp only [Fintype.piFinset_univ]

open scoped Classical in
/-- If `x` pairs integrally with each residue shift at every step of the chain, the glued vacuum
is the sum of the plain vacua at `x` plus those shifts. -/
theorem gluedVacuum_eq_sum_plainVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (last : ∀ i, X (2 * i)) (p : ℕ) (x : ChainTranslation E X)
    (hpair : ∀ (y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N) j, j < 2 * p →
      star (x j) ⬝ᵥ ChainTranslation.gluingShift P N last y j ∈ integralAdeles (𝓞 E) E) :
    W.gluedVacuum P N c s last p x =
      ∑ y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N,
        W.plainVacuum c s p (x + ChainTranslation.gluingShift P N last y) := by
  rw [gluedVacuum_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let z := ChainTranslation.gluingShift P N last y
  have htranslate (j : ℕ) (hj : j < 2 * p) :
      W.finHeisenbergOp (s j) (z j) (W.chainTranslate c s x j) =
        W.chainTranslate c s (x + z) j := by
    rw [chainTranslate_def, chainTranslate_def, Pi.add_apply, add_comm (x j)]
    simpa only [z] using
      W.finHeisenbergOp_finHeisenbergOp_of_star_dotProduct_mem (s j) (hpair y j hj) _
  rw [plainVacuum_def]
  congr 1
  funext i
  rw [← htranslate (2 * (i : ℕ)) (by omega), ← htranslate (2 * (i : ℕ) + 1) (by omega)]
  simp only [z, ChainTranslation.gluingShift_two_mul, ChainTranslation.gluingShift_two_mul_add_one]

/-- With no places to glue at, the glued vacuum of a translation is its plain vacuum. -/
@[simp]
theorem gluedVacuum_empty (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) :
    W.gluedVacuum ∅ N c s last p x = W.plainVacuum c s p x := by
  simp_rw [gluedVacuum_def, plainVacuum_def, doubleLiftGluing_tmul]
  congr 1
  funext i
  rw [Fintype.sum_subsingleton _ 0]
  have hC : poleColumn ∅ N (last i)
      (0 : X (2 * i + 1) → (∅ : Finset (HeightOneSpectrum (𝓞 E))) → ZMod N) = 0 :=
    funext fun q ↦ by simp [poleColumn_apply, residueOverN_zero]
  have hR : poleRow ∅ N (last ((i : ℕ) + 1))
      (0 : X (2 * i + 1) → (∅ : Finset (HeightOneSpectrum (𝓞 E))) → ZMod N) = 0 :=
    funext fun q ↦ by simp [poleRow_apply, residueOverN_zero]
  rw [hC, hR, finHeisenbergOp_zero, finHeisenbergOp_zero, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

/-- The **glued tensor** of a finitely supported coefficient function `Ψ` on translations:
`Glue(Ψ) = ∑_x Ψ(x) • gluedVacuum(x)`. -/
noncomputable def gluedTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) : (ChainTranslation E X →₀ ℂ) →ₗ[ℂ] W.ChainTensor s p :=
  Finsupp.linearCombination ℂ (W.gluedVacuum P N c s last p)

/-- The glued tensor of `Ψ` is `∑_x Ψ(x) • gluedVacuum(x)`. -/
theorem gluedTensor_apply (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (Ψ : ChainTranslation E X →₀ ℂ) :
    W.gluedTensor P N c s last p Ψ = Ψ.sum fun x a ↦ a • W.gluedVacuum P N c s last p x :=
  Finsupp.linearCombination_apply _ _

open scoped Classical in
/-- If each translation in the support of `Ψ` vanishes at the gluing places and their conjugates
in the chain, the glued tensor is the coefficient-weighted sum of the plain vacua shifted by the
middle residue vectors. -/
theorem gluedTensor_eq_sum_plainVacuum (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (last : ∀ i, X (2 * i)) (p : ℕ) (Ψ : ChainTranslation E X →₀ ℂ)
    (hΨ : ∀ x ∈ Ψ.support, ∀ j < 2 * p,
      projectPlaces ((P : Set _) ∪ conjPlace ⁻¹' (P : Set _)) (x j) = 0) :
    W.gluedTensor P N c s last p Ψ =
      Ψ.sum fun x a ↦ a • ∑ y : ∀ i : Fin p, X (2 * (i : ℕ) + 1) → P → ZMod N,
        W.plainVacuum c s p (x + ChainTranslation.gluingShift P N last y) := by
  simp only [gluedTensor_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun x hx ↦ congrArg (Ψ x • ·) ?_
  refine W.gluedVacuum_eq_sum_plainVacuum P N c s last p x fun y j hj ↦ ?_
  let T : Set (HeightOneSpectrum (𝓞 E)) := (P : Set _) ∪ conjPlace ⁻¹' (P : Set _)
  let z := ChainTranslation.gluingShift P N last y
  have hcompl : projectPlaces Tᶜ (z j) = 0 := by
    simpa only [T, z] using
      ChainTranslation.isSupportedOn_iff.1 (ChainTranslation.isSupportedOn_gluingShift P N last y) j
  have hproj : projectPlaces T (z j) = z j := by
    simpa only [hcompl, add_zero] using projectPlaces_add_projectPlaces_compl T (z j)
  have hmem : star (x j) ⬝ᵥ z j ∈ integralAdeles (𝓞 E) E := by
    rw [← hproj]
    simp only [T, star_dotProduct_projectPlaces, hΨ x hx j hj, star_zero, zero_dotProduct, zero_mem]
  simpa only [z] using hmem

/-- The glued tensor of a single coefficient `a` at `x` is `a • gluedVacuum(x)`. -/
@[simp]
theorem gluedTensor_single (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) (a : ℂ) :
    W.gluedTensor P N c s last p (Finsupp.single x a) = a • W.gluedVacuum P N c s last p x :=
  Finsupp.linearCombination_single _ _ _

/-- The glued tensor map is the composite of `chainGluing` with `plainTensor`. -/
theorem gluedTensor_eq_chainGluing_comp_plainTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (last : ∀ i, X (2 * i)) (p : ℕ) :
    W.gluedTensor P N c s last p = (W.chainGluing P N s last p).comp (W.plainTensor c s p) := by
  ext x
  simp [gluedVacuum_eq_chainGluing_plainVacuum]

/-- The glued tensor of `Ψ` is the image of the plain tensor of `Ψ` under `chainGluing`. -/
theorem gluedTensor_eq_chainGluing_plainTensor (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (last : ∀ i, X (2 * i)) (p : ℕ) (Ψ : ChainTranslation E X →₀ ℂ) :
    W.gluedTensor P N c s last p Ψ = W.chainGluing P N s last p (W.plainTensor c s p Ψ) :=
  LinearMap.congr_fun (W.gluedTensor_eq_chainGluing_comp_plainTensor P N c s last p) Ψ

/-- **Factor-wise glued-vacuum expansion of a pure tensor.** If each double-lift datum `f i` is a
bounded combination of scaled glued double-lift vacua with scalar `C i`, denominator `d i` and
bound `B i`, then `PiTensorProduct.tprod ℂ f` is a bounded combination of
`(∏ i, C i) • W.gluedVacuum P N c_vac s last p x` over
`ChainTranslation.ofPairs '' Set.univ.pi A_pair`, with denominator `∏ i, d i` and bound
`∏ i, B i`. -/
theorem isBoundedCombination_tprod_gluedVacuum
    (c_vac : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i)) (p : ℕ)
    {κ : Type*} (R : Subring ℂ) (τ : κ → ℂ ≃+* ℂ)
    (f : ∀ i : Fin p, W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1)))
    (C d : Fin p → ℂ) (B : Fin p → ℝ)
    (A_pair : ∀ i : Fin p,
      Set ((X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ)) → 𝔸ᶠ[E]) ×
        (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1) → 𝔸ᶠ[E])))
    (hf : ∀ i : Fin p,
      IsBoundedCombination R (Complex.autSeminorm ∘ τ)
        (fun z : (X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ)) → 𝔸ᶠ[E]) ×
            (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1) → 𝔸ᶠ[E]) ↦
          C i • W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1))
            (W.finHeisenbergOp (s (2 * i)) z.1 (W.integralVacuum c_vac (s (2 * i))) ⊗ₜ[ℂ]
              W.finHeisenbergOp (s (2 * i + 1)) z.2 (W.integralVacuum c_vac (s (2 * i + 1)))))
        (A_pair i) (d i) (B i) (f i)) :
    IsBoundedCombination R (Complex.autSeminorm ∘ τ)
      (fun x : ChainTranslation E X ↦
        (∏ i : Fin p, C i) • W.gluedVacuum P N c_vac s last p x)
      (ChainTranslation.ofPairs '' Set.univ.pi A_pair) (∏ i, d i) (∏ i, B i)
      (PiTensorProduct.tprod ℂ f) := by
  have h1 : ∀ k : κ, (Complex.autSeminorm ∘ τ) k 1 ≤ 1 := fun k ↦ by simp
  have hmul := (PiTensorProduct.tprod ℂ).isBoundedCombination h1 hf
  refine hmul.of_eq_smul fun z hz ↦ ⟨1, R.one_mem, h1, ChainTranslation.ofPairs z, ⟨z, hz, rfl⟩, ?_⟩
  rw [one_smul, MultilinearMap.map_smul_univ, gluedVacuum_def]
  congr 1
  congr 1
  ext i
  simp only [chainTranslate_def, ChainTranslation.ofPairs_two_mul,
    ChainTranslation.ofPairs_two_mul_add_one]

end WeilData

end TauCeti
