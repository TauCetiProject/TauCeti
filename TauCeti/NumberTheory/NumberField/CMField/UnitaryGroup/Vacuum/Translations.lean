/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Sum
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
* `TauCeti.WeilData.ChainTranslation.ofPairs`: pack `p` pairs of double-lift translation matrices
  into a `ChainTranslation E X`, zero from position `2 * p` on.
* `TauCeti.WeilData.chainTranslate`: the translate `v_j(x) = ϱ_f(x_j) vac°`.
* `TauCeti.WeilData.ChainTranslation.IsAdmissible`,
  `TauCeti.WeilData.ChainTranslation.IsSupportedOn`: admissibility and support.

## Main results

* `TauCeti.WeilData.ChainTranslation.ofPairs_two_mul`,
  `TauCeti.WeilData.ChainTranslation.ofPairs_two_mul_add_one`,
  `TauCeti.WeilData.ChainTranslation.ofPairs_of_ge`,
  `TauCeti.WeilData.ChainTranslation.isAdmissible_ofPairs_iff`: evaluation and admissibility of
  `ChainTranslation.ofPairs`.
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

## Provenance

Adapted from `New.Data.Translations`, `New.Data.translateDatum`,
`New.Data.admissibleTranslations` and `New.Data.supportedTranslations` in
`src/New/UpperBound/Objects/Columns.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
chain, the scale and the levels are fields of a fixed datum; here they are parameters, and the
levels `q`, `q′` are replaced by arbitrary sets of finite places.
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

/-- Pack `p` pairs of finite adelic matrices for `p` double lifts into a `ChainTranslation E X`,
placing `(z i).1` in position `2 * i`, `(z i).2` in position `2 * i + 1`, and `0` in positions
`j ≥ 2 * p`. -/
noncomputable def ofPairs {p : ℕ}
    (z : ∀ i : Fin p,
      (X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ)) → 𝔸ᶠ[E]) ×
      (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1) → 𝔸ᶠ[E])) :
    ChainTranslation E X := fun j ↦
  if hj : j < 2 * p then
    Equiv.piCongrLeft (fun k : Fin (2 * p) ↦ X (k + 1) × X k → 𝔸ᶠ[E])
      (finSumFinInterleaveEquiv p)
      ((Equiv.sumPiEquivProdPi fun t ↦
        X ((finSumFinInterleaveEquiv p t : ℕ) + 1) ×
          X (finSumFinInterleaveEquiv p t : ℕ) → 𝔸ᶠ[E]).symm
        (fun i ↦ cast (by simp) (z i).1, fun i ↦ cast (by simp) (z i).2))
      ⟨j, hj⟩
  else
    0

/-- At an even position `2 * i` (`i : Fin p`), `ChainTranslation.ofPairs z` is `(z i).1`. -/
@[simp]
theorem ofPairs_two_mul {p : ℕ}
    (z : ∀ i : Fin p,
      (X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ)) → 𝔸ᶠ[E]) ×
      (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1) → 𝔸ᶠ[E]))
    (i : Fin p) :
    ofPairs z (2 * (i : ℕ)) = (z i).1 := by
  have hlt : 2 * (i : ℕ) < 2 * p := by omega
  have h := Equiv.piCongrLeft_sumInl (fun k : Fin (2 * p) ↦ X (k + 1) × X k → 𝔸ᶠ[E])
    (finSumFinInterleaveEquiv p)
    (fun i ↦ cast (by simp) (z i).1) (fun i ↦ cast (by simp) (z i).2) i
  simp only [ofPairs, hlt, ↓reduceDIte]
  refine eq_of_heq ((congr_arg_heq _ (finSumFinInterleaveEquiv_inl_eq i).symm).trans ?_)
  exact (heq_of_eq h).trans (cast_heq _ _)

/-- At an odd position `2 * i + 1` (`i : Fin p`), `ChainTranslation.ofPairs z` is `(z i).2`. -/
@[simp]
theorem ofPairs_two_mul_add_one {p : ℕ}
    (z : ∀ i : Fin p,
      (X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ)) → 𝔸ᶠ[E]) ×
      (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1) → 𝔸ᶠ[E]))
    (i : Fin p) :
    ofPairs z (2 * (i : ℕ) + 1) = (z i).2 := by
  have hlt : 2 * (i : ℕ) + 1 < 2 * p := by omega
  have h := Equiv.piCongrLeft_sumInr (fun k : Fin (2 * p) ↦ X (k + 1) × X k → 𝔸ᶠ[E])
    (finSumFinInterleaveEquiv p)
    (fun i ↦ cast (by simp) (z i).1) (fun i ↦ cast (by simp) (z i).2) i
  simp only [ofPairs, hlt, ↓reduceDIte]
  refine eq_of_heq ((congr_arg_heq _ (finSumFinInterleaveEquiv_inr_eq i).symm).trans ?_)
  exact (heq_of_eq h).trans (cast_heq _ _)

/-- From position `2 * p` on, `ChainTranslation.ofPairs z` vanishes. -/
@[simp]
theorem ofPairs_of_ge {p : ℕ}
    (z : ∀ i : Fin p,
      (X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ)) → 𝔸ᶠ[E]) ×
      (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1) → 𝔸ᶠ[E]))
    {j : ℕ} (hj : 2 * p ≤ j) :
    ofPairs z j = 0 := by
  simp only [ofPairs, not_lt.mpr hj, ↓reduceDIte]

/-- `ChainTranslation.ofPairs z` is admissible for `a` and `S` if and only if both entries of
each pair `z i` have `a`-multiples integral outside `S`. -/
theorem isAdmissible_ofPairs_iff {p : ℕ}
    (a : 𝔸ᶠ[E]) (S : Set (HeightOneSpectrum (𝓞 E)))
    (z : ∀ i : Fin p,
      (X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ)) → 𝔸ᶠ[E]) ×
      (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1) → 𝔸ᶠ[E])) :
    IsAdmissible a S (ofPairs z) ↔
      ∀ i : Fin p,
        projectPlaces Sᶜ (a • (z i).1) ∈
            piIntegralAdeles (𝓞 E) E (X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ))) ∧
          projectPlaces Sᶜ (a • (z i).2) ∈
            piIntegralAdeles (𝓞 E) E (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1)) := by
  rw [isAdmissible_iff_projectPlaces]
  refine ⟨fun h i ↦ ⟨?_, ?_⟩, fun h j ↦ ?_⟩
  · simpa only [ofPairs_two_mul] using h (2 * (i : ℕ))
  · simpa only [ofPairs_two_mul_add_one] using h (2 * (i : ℕ) + 1)
  · by_cases hj : j < 2 * p
    · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
      · simpa only [ofPairs_two_mul z ⟨k, by omega⟩] using (h ⟨k, by omega⟩).1
      · simpa only [ofPairs_two_mul_add_one z ⟨k, by omega⟩] using (h ⟨k, by omega⟩).2
    · rw [ofPairs_of_ge z (not_lt.mp hj), smul_zero, projectPlaces_zero]
      exact zero_mem _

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

end WeilData

end TauCeti
