/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import TauCeti.NumberTheory.NumberField.DirichletDensityBounds
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimesAbove

/-!
# Stable and persistent sets of primes

Let `K` be a number field, `S` a set of primes of `K` and `𝓛 / K` an extension, possibly infinite.
Many theorems about Galois groups with restricted ramification need `S` to have density one, or at
least a large density. Ivanov's stable sets replace this by a condition on how the density of `S`
varies in the finite subextensions of `𝓛 / K`. Such a set can have arbitrarily small density.

Write `δ_L(S)` for the density of the primes of `L` above `S`. A finite subextension `L₀` of `𝓛 / K`
is

* *`r`-stabilizing* for `S` if some `S₀ ⊆ S` and `a > 0` satisfy `a ≤ δ_L(S₀) < r a` for every
  finite `L` between `L₀` and `𝓛`;
* *persisting* for `S` if some `S₀ ⊆ S` has the same positive density `δ_L(S₀)` for every such `L`.

The set `S` is *stable*, or *persistent*, for `𝓛 / K` if it has a stabilizing, or a persisting,
field. No density is assumed to exist in the first definition: the inequalities are lower and upper
density bounds.

The main theorem says that `S` is stable exactly when the density of `S` stays away from zero, that
is, when one `ε > 0` is a lower bound for `δ_L(S)` for all finite subextensions `L` of `𝓛 / K`. In
particular the field `K` itself is then stabilizing, at the cost of a larger `r`, and the condition
passes to smaller `𝓛`.

A finite subextension `L` of `𝓛 / K` is an intermediate field `L ≤ 𝓛` which is a number field.

## Main definitions

* `NumberField.Set.IsStabilizing`, `NumberField.Set.IsPersisting`: stabilizing and persisting
  fields.
* `NumberField.Set.IsStableWith`, `NumberField.Set.IsStable`, `NumberField.Set.IsPersistent`:
  `r`-stable, stable and persistent sets of primes.

## Main results

* `NumberField.Set.isStable_iff_exists_isLowerDirichletDensityBound`: a set is stable if and only if
  its densities in the finite subextensions have a common positive lower bound.
* `NumberField.Set.isStabilizing_bot_of_forall_isLowerDirichletDensityBound`: a common lower bound
  `ε > 0` for these densities makes `K` a `(1 + 1 / ε)`-stabilizing field.
* `NumberField.Set.isStable_iff_exists_isStabilizing_bot`: a stable set has `K` as a stabilizing
  field.
* `NumberField.Set.IsPersistent.isStableWith`: a persistent set is `r`-stable for every `r > 1`.
* `NumberField.Set.HasDirichletDensity.isPersisting_bot`: a set of density one is persistent.
* `NumberField.Set.IsStabilizing.of_sdiff`, `NumberField.Set.IsPersisting.of_sdiff`: both notions
  pass to a larger set, and ignore sets of density zero.

## References

* A. Ivanov, *Stable sets of primes in number fields*, Algebra & Number Theory 10 (2016),
  Definition 2.4, Lemma 2.6 and Proposition 2.8.
-/

public section

open IsDedekindDomain NumberField IntermediateField
open scoped symmDiff

namespace NumberField.Set

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

section Definitions

variable (S : Set (HeightOneSpectrum (𝓞 K))) (𝓛 L₀ : IntermediateField K Ω)

/-- The finite subextension `L₀` of `𝓛 / K` is *`r`-stabilizing* for the set of primes `S` if there
are `S₀ ⊆ S` and `a > 0` such that, for every finite `L` between `L₀` and `𝓛`, the density of the
primes of `L` above `S₀` is at least `a` and less than `r * a`. The two inequalities are read
through lower and upper density bounds, so the density need not exist. Necessarily `a ≤ 1` and
`1 < r`. -/
structure IsStabilizing (r : ℝ) : Prop where
  /-- A stabilizing field lies in the extension. -/
  le : L₀ ≤ 𝓛
  /-- A stabilizing field is finite over `K`. -/
  numberField : NumberField L₀
  /-- Some part of `S` has density in `[a, r * a)` over every finite field between `L₀` and `𝓛`. -/
  exists_bounds : ∃ S₀ ⊆ S, ∃ a > 0, ∀ L : IntermediateField K Ω, L₀ ≤ L → L ≤ 𝓛 →
    ∀ [NumberField L],
      IsLowerDirichletDensityBound (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S₀) a ∧
        ∃ b < r * a,
          IsUpperDirichletDensityBound (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S₀) b

/-- The finite subextension `L₀` of `𝓛 / K` is *persisting* for the set of primes `S` if there are
`S₀ ⊆ S` and `d > 0` such that, for every finite `L` between `L₀` and `𝓛`, the primes of `L` above
`S₀` have density `d`. -/
structure IsPersisting : Prop where
  /-- A persisting field lies in the extension. -/
  le : L₀ ≤ 𝓛
  /-- A persisting field is finite over `K`. -/
  numberField : NumberField L₀
  /-- Some part of `S` has the same positive density over every finite field between `L₀` and
  `𝓛`. -/
  exists_density : ∃ S₀ ⊆ S, ∃ d > 0, ∀ L : IntermediateField K Ω, L₀ ≤ L → L ≤ 𝓛 →
    ∀ [NumberField L], (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S₀).HasDirichletDensity d

/-- The set of primes `S` is *`r`-stable* for `𝓛 / K` if it has an `r`-stabilizing field. -/
def IsStableWith (r : ℝ) : Prop :=
  ∃ L₀, S.IsStabilizing 𝓛 L₀ r

/-- The set of primes `S` is *stable* for `𝓛 / K` if it is `r`-stable for some `r > 1`. -/
def IsStable : Prop :=
  ∃ r > 1, S.IsStableWith 𝓛 r

/-- The set of primes `S` is *persistent* for `𝓛 / K` if it has a persisting field. -/
def IsPersistent : Prop :=
  ∃ L₀, S.IsPersisting 𝓛 L₀

end Definitions

variable {S T : Set (HeightOneSpectrum (𝓞 K))} {𝓛 𝓛' L₀ L₁ : IntermediateField K Ω} {r r' : ℝ}

/-- A set is `r`-stable if and only if it has an `r`-stabilizing field. -/
theorem isStableWith_iff : S.IsStableWith 𝓛 r ↔ ∃ L₀, S.IsStabilizing 𝓛 L₀ r := Iff.rfl

/-- A set is stable if and only if it is `r`-stable for some `r > 1`. -/
theorem isStable_iff : S.IsStable 𝓛 ↔ ∃ r > 1, S.IsStableWith 𝓛 r := Iff.rfl

/-- A set is persistent if and only if it has a persisting field. -/
theorem isPersistent_iff : S.IsPersistent 𝓛 ↔ ∃ L₀, S.IsPersisting 𝓛 L₀ := Iff.rfl

/-! ### Stabilizing and persisting fields -/

/-- A field can only be `r`-stabilizing for `r > 1`, because a lower density bound is at most an
upper one. -/
theorem IsStabilizing.one_lt (h : S.IsStabilizing 𝓛 L₀ r) : 1 < r := by
  obtain ⟨hle, _, S₀, -, a, ha, H⟩ := h
  obtain ⟨hlow, b, hb, hup⟩ := H L₀ le_rfl hle
  have := hlow.le_of_isUpperDirichletDensityBound hup
  by_contra! hr
  nlinarith

/-- An `r`-stabilizing field is `r'`-stabilizing for every `r' ≥ r`. -/
theorem IsStabilizing.mono (h : S.IsStabilizing 𝓛 L₀ r) (hr : r ≤ r') :
    S.IsStabilizing 𝓛 L₀ r' := by
  obtain ⟨hle, hL₀, S₀, hS₀, a, ha, H⟩ := h
  refine ⟨hle, hL₀, S₀, hS₀, a, ha, fun L h₀ h₁ _ ↦ ?_⟩
  obtain ⟨hlow, b, hb, hup⟩ := H L h₀ h₁
  exact ⟨hlow, b, hb.trans_le (by gcongr), hup⟩

/-- A field that is `r`-stabilizing for `S` is `r`-stabilizing for every `T ⊇ S`. -/
theorem IsStabilizing.mono_set (h : S.IsStabilizing 𝓛 L₀ r) (hST : S ⊆ T) :
    T.IsStabilizing 𝓛 L₀ r := by
  obtain ⟨hle, hL₀, S₀, hS₀, H⟩ := h
  exact ⟨hle, hL₀, S₀, hS₀.trans hST, H⟩

/-- A field that is persisting for `S` is persisting for every `T ⊇ S`. -/
theorem IsPersisting.mono_set (h : S.IsPersisting 𝓛 L₀) (hST : S ⊆ T) : T.IsPersisting 𝓛 L₀ := by
  obtain ⟨hle, hL₀, S₀, hS₀, H⟩ := h
  exact ⟨hle, hL₀, S₀, hS₀.trans hST, H⟩

/-- A finite subextension containing a stabilizing field is stabilizing. -/
theorem IsStabilizing.of_le (h : S.IsStabilizing 𝓛 L₀ r) (h₀ : L₀ ≤ L₁) (h₁ : L₁ ≤ 𝓛)
    [NumberField L₁] : S.IsStabilizing 𝓛 L₁ r := by
  obtain ⟨-, -, S₀, hS₀, a, ha, H⟩ := h
  exact ⟨h₁, inferInstance, S₀, hS₀, a, ha, fun L hL hL' _ ↦ H L (h₀.trans hL) hL'⟩

/-- A finite subextension containing a persisting field is persisting. -/
theorem IsPersisting.of_le (h : S.IsPersisting 𝓛 L₀) (h₀ : L₀ ≤ L₁) (h₁ : L₁ ≤ 𝓛)
    [NumberField L₁] : S.IsPersisting 𝓛 L₁ := by
  obtain ⟨-, -, S₀, hS₀, d, hd, H⟩ := h
  exact ⟨h₁, inferInstance, S₀, hS₀, d, hd, fun L hL hL' _ ↦ H L (h₀.trans hL) hL'⟩

/-- A persisting field is `r`-stabilizing for every `r > 1`. -/
theorem IsPersisting.isStabilizing (h : S.IsPersisting 𝓛 L₀) (hr : 1 < r) :
    S.IsStabilizing 𝓛 L₀ r := by
  obtain ⟨hle, hL₀, S₀, hS₀, d, hd, H⟩ := h
  exact ⟨hle, hL₀, S₀, hS₀, d, hd, fun L h₀ h₁ _ ↦
    ⟨(H L h₀ h₁).isLowerDirichletDensityBound, d, by nlinarith,
      (H L h₀ h₁).isUpperDirichletDensityBound⟩⟩

section NumberField

variable [NumberField K]

/-- If `S \ T` has density zero, then for `S₀ ⊆ S` the primes of a finite extension `L` above
`S₀ ∩ T` and those above `S₀` differ by a set of density zero. -/
private theorem hasDirichletDensity_symmDiff_primesAbove_inter (L : IntermediateField K Ω)
    [NumberField L] {S₀ : Set (HeightOneSpectrum (𝓞 K))} (hS₀ : S₀ ⊆ S)
    (hST : (S \ T).HasDirichletDensity 0) :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) (S₀ ∩ T) ∆
      HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S₀).HasDirichletDensity 0 := by
  refine HasDirichletDensity.primesAbove_symmDiff L (hST.zero_of_subset ?_)
  rw [symmDiff_of_le Set.inter_subset_left, Set.sdiff_self_inter]
  exact Set.sdiff_subset_sdiff_left hS₀

/-- A field that is `r`-stabilizing for `S` is `r`-stabilizing for every `T` that contains `S` up to
a set of density zero. -/
theorem IsStabilizing.of_sdiff (h : S.IsStabilizing 𝓛 L₀ r)
    (hST : (S \ T).HasDirichletDensity 0) : T.IsStabilizing 𝓛 L₀ r := by
  obtain ⟨hle, hL₀, S₀, hS₀, a, ha, H⟩ := h
  refine ⟨hle, hL₀, S₀ ∩ T, Set.inter_subset_right, a, ha, fun L h₀ h₁ _ ↦ ?_⟩
  have hnull := (hasDirichletDensity_symmDiff_primesAbove_inter L hS₀
    hST).isUpperDirichletDensityBound
  obtain ⟨hlow, b, hb, hup⟩ := H L h₀ h₁
  exact ⟨hlow.of_symmDiff hnull, b, hb, hup.of_symmDiff hnull⟩

/-- A field that is persisting for `S` is persisting for every `T` that contains `S` up to a set of
density zero. -/
theorem IsPersisting.of_sdiff (h : S.IsPersisting 𝓛 L₀) (hST : (S \ T).HasDirichletDensity 0) :
    T.IsPersisting 𝓛 L₀ := by
  obtain ⟨hle, hL₀, S₀, hS₀, d, hd, H⟩ := h
  exact ⟨hle, hL₀, S₀ ∩ T, Set.inter_subset_right, d, hd, fun L h₀ h₁ _ ↦
    (H L h₀ h₁).of_symmDiff (hasDirichletDensity_symmDiff_primesAbove_inter L hS₀ hST)⟩

/-- For a set of primes of density one, `K` is a persisting field in every extension. -/
theorem HasDirichletDensity.isPersisting_bot (h : S.HasDirichletDensity 1)
    (𝓛 : IntermediateField K Ω) : S.IsPersisting 𝓛 ⊥ :=
  ⟨bot_le, .of_module_finite K _, S, subset_rfl, 1, one_pos, fun L _ _ _ ↦ h.primesAbove_one L⟩

end NumberField

/-! ### Stable and persistent sets -/

/-- An `r`-stable set is `r'`-stable for every `r' ≥ r`. -/
theorem IsStableWith.mono (h : S.IsStableWith 𝓛 r) (hr : r ≤ r') : S.IsStableWith 𝓛 r' :=
  h.imp fun _ hL₀ ↦ hL₀.mono hr

/-- If `S` is `r`-stable, so is every `T ⊇ S`. -/
theorem IsStableWith.mono_set (h : S.IsStableWith 𝓛 r) (hST : S ⊆ T) : T.IsStableWith 𝓛 r :=
  h.imp fun _ hL₀ ↦ hL₀.mono_set hST

/-- If `S` is stable, so is every `T ⊇ S`. -/
theorem IsStable.mono_set (h : S.IsStable 𝓛) (hST : S ⊆ T) : T.IsStable 𝓛 :=
  h.imp fun _ hr ↦ ⟨hr.1, hr.2.mono_set hST⟩

/-- If `S` is persistent, so is every `T ⊇ S`. -/
theorem IsPersistent.mono_set (h : S.IsPersistent 𝓛) (hST : S ⊆ T) : T.IsPersistent 𝓛 :=
  h.imp fun _ hL₀ ↦ hL₀.mono_set hST

/-- A set with an `r`-stabilizing field is stable. -/
theorem IsStabilizing.isStable (h : S.IsStabilizing 𝓛 L₀ r) : S.IsStable 𝓛 :=
  ⟨r, h.one_lt, L₀, h⟩

/-- A set with a persisting field is persistent. -/
theorem IsPersisting.isPersistent (h : S.IsPersisting 𝓛 L₀) : S.IsPersistent 𝓛 :=
  ⟨L₀, h⟩

/-- An `r`-stable set is stable. -/
theorem IsStableWith.isStable (h : S.IsStableWith 𝓛 r) : S.IsStable 𝓛 :=
  h.elim fun _ hL₀ ↦ hL₀.isStable

/-- A persistent set is `r`-stable for every `r > 1`. -/
theorem IsPersistent.isStableWith (h : S.IsPersistent 𝓛) (hr : 1 < r) : S.IsStableWith 𝓛 r :=
  h.imp fun _ hL₀ ↦ hL₀.isStabilizing hr

/-- A persistent set is stable. -/
theorem IsPersistent.isStable (h : S.IsPersistent 𝓛) : S.IsStable 𝓛 :=
  (h.isStableWith one_lt_two).isStable

section NumberField

variable [NumberField K]

/-- If `S` is `r`-stable, so is every `T` that contains `S` up to a set of density zero. -/
theorem IsStableWith.of_sdiff (h : S.IsStableWith 𝓛 r) (hST : (S \ T).HasDirichletDensity 0) :
    T.IsStableWith 𝓛 r :=
  h.imp fun _ hL₀ ↦ hL₀.of_sdiff hST

/-- If `S` is stable, so is every `T` that contains `S` up to a set of density zero. -/
theorem IsStable.of_sdiff (h : S.IsStable 𝓛) (hST : (S \ T).HasDirichletDensity 0) :
    T.IsStable 𝓛 :=
  h.imp fun _ hr ↦ ⟨hr.1, hr.2.of_sdiff hST⟩

/-- If `S` is persistent, so is every `T` that contains `S` up to a set of density zero. -/
theorem IsPersistent.of_sdiff (h : S.IsPersistent 𝓛) (hST : (S \ T).HasDirichletDensity 0) :
    T.IsPersistent 𝓛 :=
  h.imp fun _ hL₀ ↦ hL₀.of_sdiff hST

/-! ### Stability is a uniform lower bound for the densities -/

/-- If `ε > 0` is a lower density bound for the primes of `L` above `S`, for every finite
subextension `L` of `𝓛 / K`, then `K` is a `(1 + 1 / ε)`-stabilizing field for `S` (Ivanov,
Proposition 2.8). -/
theorem isStabilizing_bot_of_forall_isLowerDirichletDensityBound {ε : ℝ} (hε : 0 < ε)
    (H : ∀ L ≤ 𝓛, ∀ [NumberField L],
      IsLowerDirichletDensityBound (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S) ε) :
    S.IsStabilizing 𝓛 ⊥ (1 + 1 / ε) :=
  ⟨bot_le, .of_module_finite K _, S, subset_rfl, ε, hε, fun L _ hL _ ↦
    ⟨H L hL, 1, by field_simp; linarith, isUpperDirichletDensityBound_one _⟩⟩

/-- **Stability is a uniform lower density bound** (Ivanov, Proposition 2.8). The set of primes `S`
is stable for `𝓛 / K` if and only if some `ε > 0` is a lower density bound for the primes of `L`
above `S`, for every finite subextension `L` of `𝓛 / K`. -/
theorem isStable_iff_exists_isLowerDirichletDensityBound :
    S.IsStable 𝓛 ↔ ∃ ε > 0, ∀ L ≤ 𝓛, ∀ [NumberField L],
      IsLowerDirichletDensityBound (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S) ε := by
  refine ⟨?_, fun ⟨ε, hε, H⟩ ↦
    (isStabilizing_bot_of_forall_isLowerDirichletDensityBound hε H).isStable⟩
  rintro ⟨r, -, L₀, hle, hL₀, S₀, hS₀, a, ha, H⟩
  refine ⟨a / Module.finrank K L₀, div_pos ha (mod_cast Module.finrank_pos), fun L hL _ ↦ ?_⟩
  have := FiniteDimensional.right ℚ K L
  have := FiniteDimensional.right ℚ K L₀
  have : NumberField ↥(L ⊔ L₀) := .of_module_finite K _
  exact (H _ le_sup_right (sup_le hL hle)).1.of_primesAbove_sup.mono_set
    (HeightOneSpectrum.primesAbove_mono _ _ hS₀)

/-- **A stable set has `K` as a stabilizing field** (Ivanov, Proposition 2.8), usually for a larger
constant than the one it is stable for. -/
theorem isStable_iff_exists_isStabilizing_bot : S.IsStable 𝓛 ↔ ∃ r, S.IsStabilizing 𝓛 ⊥ r := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ hr.isStable⟩
  obtain ⟨ε, hε, H⟩ := isStable_iff_exists_isLowerDirichletDensityBound.mp h
  exact ⟨_, isStabilizing_bot_of_forall_isLowerDirichletDensityBound hε H⟩

/-- A stable set for `𝓛 / K` is stable for every subextension `𝓛' / K`. -/
theorem IsStable.anti (h : S.IsStable 𝓛) (h𝓛 : 𝓛' ≤ 𝓛) : S.IsStable 𝓛' := by
  obtain ⟨ε, hε, H⟩ := isStable_iff_exists_isLowerDirichletDensityBound.mp h
  exact isStable_iff_exists_isLowerDirichletDensityBound.mpr
    ⟨ε, hε, fun L hL _ ↦ H L (hL.trans h𝓛)⟩

/-- If `S` is stable for `𝓛 / K` and the primes above `S` in a finite subextension have a density,
this density is positive. -/
theorem IsStable.pos_of_hasDirichletDensity (h : S.IsStable 𝓛) {L : IntermediateField K Ω}
    [NumberField L] (hL : L ≤ 𝓛) {δ : ℝ}
    (hδ : (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S).HasDirichletDensity δ) : 0 < δ := by
  obtain ⟨ε, hε, H⟩ := isStable_iff_exists_isLowerDirichletDensityBound.mp h
  exact hε.trans_le
    ((H L hL).le_of_isUpperDirichletDensityBound hδ.isUpperDirichletDensityBound)

/-- A set of primes of density zero, for instance the empty set, is not stable for any
extension. -/
theorem HasDirichletDensity.not_isStable (h : S.HasDirichletDensity 0)
    (𝓛 : IntermediateField K Ω) : ¬ S.IsStable 𝓛 := fun hS ↦
  have : NumberField (⊥ : IntermediateField K Ω) := .of_module_finite K _
  (hS.pos_of_hasDirichletDensity bot_le (h.primesAbove_zero _)).false

end NumberField

end NumberField.Set
