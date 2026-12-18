/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Pairs
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.DoubleLiftGluing
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralAfter
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic


/-!
# Translations of the integral vacuum along a chain of spaces

Let `E` be a CM field with finite adeles `𝔸_f`, let `X : ℕ → Type*` be a chain of index types
(the bases of the spaces `X_0, X_1, …` of a chain of theta lifts), and let `W` be Weil data.
A *translation* is a family `x = (x_j)_{j ≥ 0}` of finite adelic matrices `x_j` of shape
`X_{j+1} × X_j`, that is, of finite adelic vectors on `Hom(X_j, X_{j+1})`
(`TauCeti.WeilData.ChainTranslation`). For a scale `c` and signatures `s_j` of
`Hom(X_j, X_{j+1})`, the translate of the integral vacuum by `x` in position `j` is
`v_j(x) = ϱ_f(x_j) vac°` (`TauCeti.WeilData.chainTranslate`), a vacuum combination of size `1`
(`TauCeti.WeilData.IsVacuumCombination.finHeisenbergOp_integralVacuum` after
`TauCeti.WeilData.chainTranslate_def`), and the translate by `0` is `vac°`
(`TauCeti.WeilData.chainTranslate_zero`). Only `chainTranslate` and its lemmas need finiteness,
as `Fintype` and `DecidableEq` for the single position `X_{j+1} × X_j`.

A translation is *admissible for* a set of finite places `S` and a finite adele `a` if every
`a • x_j` is integral at every place outside `S`
(`TauCeti.WeilData.ChainTranslation.IsAdmissible`), stated with the projection onto the places
outside `S` and the integral vectors `IsDedekindDomain.FiniteAdeleRing.piIntegralAdeles`
(`TauCeti.WeilData.ChainTranslation.isAdmissible_iff_projectPlaces`); when every
`X_{j+1} × X_j` is finite it is membership in the integral box
`IsDedekindDomain.FiniteAdeleRing.integralBox Sᶜ`. It is *supported on* `S` if the projection of
every `x_j` onto the places outside `S` is `0`
(`TauCeti.WeilData.ChainTranslation.IsSupportedOn`), stated with the projection
`IsDedekindDomain.FiniteAdeleRing.projectPlaces`.
In the application, `a` is the image in `𝔸_f` of a fixed integer of `E`, and `S` is the set of
places dividing a level. The glued tensor of a chain is a sum of the translates `v_j(x)` against a
finitely supported coefficient function on translations. A chain datum for a tame character `ϑ`
then asks every translation with nonzero coefficient to be admissible for `q_ϑ` and supported at
`M q_ϑ`. For a
scalar `a` coming from `𝓞 E`, admissibility in each position is the `δ`-integrality
`IsDedekindDomain.FiniteAdeleRing.integralAfter` used by the standard data
(`TauCeti.WeilData.ChainTranslation.isAdmissible_algebraMap_iff`).

## Main definitions

* `TauCeti.WeilData.ChainTranslation`: the translations of a chain.
* `TauCeti.WeilData.chainTranslate`: the translate `v_j(x) = ϱ_f(x_j) vac°`.
* `TauCeti.WeilData.ChainTranslation.IsAdmissible`,
  `TauCeti.WeilData.ChainTranslation.IsSupportedOn`: admissibility and support.
* `TauCeti.WeilData.ChainTensor`: the tensor space of data for `p` double lifts.
* `TauCeti.WeilData.plainVacuum`, `TauCeti.WeilData.plainTensor`: the unglued vacuum and plain
  tensor of a finitely supported coefficient function on translations.
* `TauCeti.WeilData.chainGluing`, `TauCeti.WeilData.gluedVacuum`, `TauCeti.WeilData.gluedTensor`:
  the chain gluing operator, the glued vacuum of a translation, and the glued tensor.

## Main results

* `TauCeti.WeilData.ChainTranslation.isAdmissible_iff_projectPlaces`: admissibility, unfolded.
* `TauCeti.WeilData.ChainTranslation.isAdmissible_iff`: when every `X_{j+1} × X_j` is finite,
  admissibility is membership in the integral box.
* `TauCeti.WeilData.ChainTranslation.isSupportedOn_iff`: support, unfolded, and
  `TauCeti.WeilData.ChainTranslation.isAdmissible_iff_forall`,
  `TauCeti.WeilData.ChainTranslation.isSupportedOn_iff_forall`: their coordinate forms.
* `TauCeti.WeilData.ChainTranslation.isAdmissible_algebraMap_iff`: for a scalar from `𝓞 E`,
  admissibility is membership of every `x_j` in `integralAfter`.
* `TauCeti.WeilData.ChainTranslation.IsAdmissible.mono`,
  `TauCeti.WeilData.ChainTranslation.IsSupportedOn.mono`: both conditions pass to larger sets of
  places.
* `TauCeti.WeilData.ChainTranslation.IsSupportedOn.isAdmissible`: a translation supported on `S`
  is admissible for `S` and every `a`; in particular the zero translation is both.
* `TauCeti.WeilData.chainTranslate_of_mem_piIntegralAdeles`, `TauCeti.WeilData.chainTranslate_zero`:
  the translate by an integral `x_j`, in particular by the zero translation, is `vac°`.
* `TauCeti.WeilData.ofPairsMap_plainVacuum`, `TauCeti.WeilData.ofPairsMap_plainTensor`:
  flattening the paired plain vacuum and plain tensor recovers `⨂_k v_k(x)` and its sum.
* `TauCeti.WeilData.gluedVacuum_eq_chainGluing_plainVacuum`,
  `TauCeti.WeilData.gluedTensor_eq_chainGluing_comp_plainTensor`: the glued vacuum and glued
  tensor are the images of the plain vacuum and plain tensor under `chainGluing`.
* `TauCeti.WeilData.gluedVacuum_eq_sum`: expanding the glued vacuum over tuples of residue classes.

## Provenance

Adapted from `New.Data.Translations`, `New.Data.translateDatum`,
`New.Data.admissibleTranslations`, `New.Data.supportedTranslations`, `New.Data.ChainTensor`,
`New.Data.gluedDoubleLiftDatum`, `New.Data.gluedVacuum`, `New.Data.plainTensor` and
`New.Data.gluedTensor` in `src/New/UpperBound/Objects/Columns.lean` (and `New.Data.ungluedVacuum`
in `src/New/UpperBound/Divisibility/ChainDatumExpansion.lean`) of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the chain, the scale and the levels are fields
of a fixed datum, and tensors are built on a custom `TensorChain` of finite parts; here they are
parameters, the levels `q`, `q′` are replaced by arbitrary sets of finite places, and the tensor
space is Mathlib's `PiTensorProduct` of pairs of full data spaces.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

namespace WeilData

variable (E) in
/-- The **translations** of a chain `X_0, X_1, …` of index types: families
`x = (x_j)_{j ≥ 0}` of finite adelic matrices of shape `X_{j+1} × X_j`, read as finite adelic
vectors on `Hom(X_j, X_{j+1})`. -/
abbrev ChainTranslation (X : ℕ → Type*) : Type _ :=
  ∀ j : ℕ, X (j + 1) × X j → 𝔸ᶠ[E]

variable {X : ℕ → Type*}

namespace ChainTranslation

/-- A translation `x` is **supported on** a set `S` of finite places if the projection of every
`x_j` onto the places outside `S` is `0`, that is, every `x_j` vanishes at every finite place
outside `S` (`TauCeti.WeilData.ChainTranslation.isSupportedOn_iff_forall`). -/
def IsSupportedOn (S : Set (HeightOneSpectrum (𝓞 E))) (x : ChainTranslation E X) : Prop :=
  ∀ j, projectPlaces Sᶜ (x j) = 0

variable {a : 𝔸ᶠ[E]} {S S' : Set (HeightOneSpectrum (𝓞 E))} {x : ChainTranslation E X}

/-- Support on `S` is the vanishing of every `x_j` after projecting onto the places outside
`S`. -/
theorem isSupportedOn_iff : IsSupportedOn S x ↔ ∀ j, projectPlaces Sᶜ (x j) = 0 :=
  Iff.rfl

/-- Support in coordinates: every `x_j` vanishes at every finite place outside `S`. -/
theorem isSupportedOn_iff_forall : IsSupportedOn S x ↔ ∀ j k, ∀ v ∉ S, x j k v = 0 := by
  simp only [isSupportedOn_iff, funext_iff, FiniteAdeleRing.ext_iff, projectPlaces_apply,
    Pi.zero_apply, FiniteAdeleRing.zero_apply, ite_eq_right_iff, Set.mem_compl_iff]

/-- Support passes to a larger set of places. -/
theorem IsSupportedOn.mono (hx : IsSupportedOn S x) (hS : S ⊆ S') : IsSupportedOn S' x :=
  isSupportedOn_iff_forall.2 fun j k v hv ↦ isSupportedOn_iff_forall.1 hx j k v fun h ↦ hv (hS h)

/-- The zero translation is supported on every set of places. -/
@[simp]
theorem isSupportedOn_zero : IsSupportedOn S (0 : ChainTranslation E X) :=
  fun _ ↦ projectPlaces_zero _

/-- Every translation is supported on the set of all finite places. -/
@[simp]
theorem isSupportedOn_univ : IsSupportedOn Set.univ x := fun _ ↦ by
  rw [Set.compl_univ, projectPlaces_empty]

/-- A translation is supported on no place exactly when it is zero. -/
@[simp]
theorem isSupportedOn_empty_iff : IsSupportedOn ∅ x ↔ x = 0 := by
  simp only [isSupportedOn_iff, Set.compl_empty, projectPlaces_univ, funext_iff, Pi.zero_apply]

/-- A translation `x` is **admissible** for a finite adele `a` and a set `S` of finite places if
the projection of every `a • x_j` onto the places outside `S` is integral, that is, every entry of
every `a * x_j` is integral at every finite place outside `S`
(`TauCeti.WeilData.ChainTranslation.isAdmissible_iff_forall`). When every `X_{j+1} × X_j` is
finite this is membership of every `a • x_j` in the integral box `integralBox Sᶜ`
(`TauCeti.WeilData.ChainTranslation.isAdmissible_iff`). -/
def IsAdmissible (a : 𝔸ᶠ[E]) (S : Set (HeightOneSpectrum (𝓞 E))) (x : ChainTranslation E X) :
    Prop :=
  ∀ j, projectPlaces Sᶜ (a • x j) ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j)

/-- Admissibility is integrality of the projection of every `a • x_j` onto the places outside
`S`. -/
theorem isAdmissible_iff_projectPlaces :
    IsAdmissible a S x ↔
      ∀ j, projectPlaces Sᶜ (a • x j) ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j) :=
  Iff.rfl

/-- When every matrix index type `X_{j+1} × X_j` is finite, admissibility is membership of every
scaled matrix `a • x_j` in the integral box over the places outside `S`. -/
theorem isAdmissible_iff [∀ j, Finite (X (j + 1) × X j)] :
    IsAdmissible a S x ↔ ∀ j, a • x j ∈ integralBox (R := 𝓞 E) (K := E) Sᶜ :=
  forall_congr' fun j ↦ (mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ (a • x j)).symm

/-- Admissibility in coordinates: every entry of every `a * x_j` is integral at every finite place
outside `S`. -/
theorem isAdmissible_iff_forall :
    IsAdmissible a S x ↔ ∀ j k, ∀ v ∉ S, (a * x j k) v ∈ v.adicCompletionIntegers E := by
  simp only [IsAdmissible, mem_piIntegralAdeles, projectPlaces_eq_smul, Pi.smul_apply,
    smul_eq_mul, indicatorOne_mul_mem_integralAdeles_iff, Set.mem_compl_iff]

/-- For a scalar `δ` of `𝓞 E`, admissibility for `δ` and `S` is membership of every `x_j` in
`integralAfter`, the vectors `δ`-integral outside `S` used by the standard data. -/
theorem isAdmissible_algebraMap_iff {δ : 𝓞 E} :
    IsAdmissible (algebraMap (𝓞 E) 𝔸ᶠ[E] δ) S x ↔
      ∀ j, x j ∈ integralAfter (𝓞 E) E (X (j + 1) × X j) δ S := by
  simp only [isAdmissible_iff_forall, mem_integralAfter, mem_sIntegralAdeles]
  -- The two sides differ only in the `𝓞 E`-algebra structure on `𝔸ᶠ[E]` behind `algebraMap`:
  -- `RingOfIntegers.instAlgebra` (through the `E`-algebra structure) on the left and
  -- `FiniteAdeleRing.instAlgebra_1` on the right. They agree definitionally.
  exact Iff.rfl

/-- Admissibility passes to a larger set of places. -/
theorem IsAdmissible.mono (hx : IsAdmissible a S x) (hS : S ⊆ S') : IsAdmissible a S' x :=
  isAdmissible_iff_forall.2 fun j k v hv ↦ isAdmissible_iff_forall.1 hx j k v fun h ↦ hv (hS h)

/-- A translation supported on `S` is admissible for `S` and every finite adele `a`: outside `S`
the projection of `a • x_j` is `a` times that of `x_j`, which is `0`. -/
theorem IsSupportedOn.isAdmissible (hx : IsSupportedOn S x) (a : 𝔸ᶠ[E]) : IsAdmissible a S x :=
  isAdmissible_iff_forall.2 fun j k v hv ↦ by
    rw [FiniteAdeleRing.mul_apply, isSupportedOn_iff_forall.1 hx j k v hv, mul_zero]
    exact zero_mem _

/-- The zero translation is admissible for every finite adele and every set of places. -/
@[simp]
theorem isAdmissible_zero : IsAdmissible a S (0 : ChainTranslation E X) :=
  isSupportedOn_zero.isAdmissible a

/-- Every translation is admissible for the zero adele and every set of places. -/
@[simp]
theorem isAdmissible_zero_left : IsAdmissible 0 S x := by
  simp only [IsAdmissible, zero_smul, projectPlaces_zero, zero_mem, implies_true]

/-- Every translation is admissible for the set of all finite places. -/
@[simp]
theorem isAdmissible_univ : IsAdmissible a Set.univ x :=
  isSupportedOn_univ.isAdmissible a

/-- Admissibility for the empty set of places asks every scaled translation matrix `a • x j` to
be integral at all finite places. -/
@[simp]
theorem isAdmissible_empty_iff :
    IsAdmissible a ∅ x ↔ ∀ j, a • x j ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j) := by
  simp only [IsAdmissible, Set.compl_empty, projectPlaces_univ]

end ChainTranslation

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- The **translate of the integral vacuum** in position `j`: `v_j(x) = ϱ_f(x_j) vac°`, for the
integral vacuum `vac°` of scale `c` on `Hom(X_j, X_{j+1})` with signature `s j`. -/
noncomputable def chainTranslate (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (x : ChainTranslation E X) (j : ℕ) [Fintype (X (j + 1) × X j)]
    [DecidableEq (X (j + 1) × X j)] : W.spaceOfData (s j) :=
  W.finHeisenbergOp (s j) (x j) (W.integralVacuum c (s j))

/-- The translate `v_j(x)` is `ϱ_f(x_j) vac°`. -/
theorem chainTranslate_def (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (x : ChainTranslation E X)
    (j : ℕ) [Fintype (X (j + 1) × X j)] [DecidableEq (X (j + 1) × X j)] :
    W.chainTranslate c s x j = W.finHeisenbergOp (s j) (x j) (W.integralVacuum c (s j)) :=
  (rfl)

/-- The translate by a translation whose matrix `x_j` is integral is the integral vacuum
`vac°`. -/
theorem chainTranslate_of_mem_piIntegralAdeles (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    {x : ChainTranslation E X} {j : ℕ} [Fintype (X (j + 1) × X j)]
    [DecidableEq (X (j + 1) × X j)] (hx : x j ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j)) :
    W.chainTranslate c s x j = W.integralVacuum c (s j) := by
  rw [chainTranslate_def, integralVacuum_def, map_smul, W.finHeisenbergOp_dataVacuum (s j) hx]

/-- The translate by the zero translation is the integral vacuum `vac°`. -/
@[simp]
theorem chainTranslate_zero (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (j : ℕ)
    [Fintype (X (j + 1) × X j)] [DecidableEq (X (j + 1) × X j)] :
    W.chainTranslate c s 0 j = W.integralVacuum c (s j) :=
  W.chainTranslate_of_mem_piIntegralAdeles c s (zero_mem _)

/-! ### Plain and glued tensors of a chain of double lifts -/

section ChainTensor

open scoped TensorProduct

variable [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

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

end ChainTensor

end WeilData

end TauCeti
