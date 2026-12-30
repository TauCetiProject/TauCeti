/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.KrullDimension.LocalRing
public import TauCeti.RingTheory.LocalRing.Spectrum
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Sets.Closeds

/-!
# Punctured spectra of local rings

The punctured spectrum is the complement of the closed point of a local spectrum. Studying
finite étale covers of it, as in purity of the branch locus, needs the puncture to be controlled
by finitely many basic opens, so that covers can be described and glued chart by chart.

## Main definitions

* `TauCeti.IsLocalRing.puncturedSpectrum`: the open subscheme `Spec R ∖ {𝔪}`.
* `TauCeti.IsLocalRing.closedPointCloseds`: the closed point `{𝔪}` as a closed subset of `Spec R`,
  the complement of the punctured spectrum.

## Main results

* `TauCeti.IsLocalRing.mem_preimage_puncturedSpectrum_iff`: the primes of an `R`-algebra `B` in
  the preimage of the punctured spectrum are those not lying over `𝔪`.
* `TauCeti.IsLocalRing.dense_puncturedSpectrum_iff`: the punctured spectrum is dense if and only if
  `0 < ringKrullDim R`.
* `TauCeti.IsLocalRing.nonempty_puncturedSpectrum_iff`: the punctured spectrum is nonempty if and
  only if `0 < ringKrullDim R`.
* `TauCeti.IsLocalRing.puncturedSpectrum_eq_iSup_basicOpen`: if some set `s` generates an ideal
  whose radical is the maximal ideal, the puncture is the union of the basic opens `D(x)` for
  `x ∈ s`.
* `TauCeti.IsLocalRing.puncturedSpectrum_eq_basicOpen`: the case of a single generator.
* `TauCeti.IsLocalRing.exists_puncturedSpectrum_eq_basicOpen`: in a local domain of dimension at
  most one, the puncture is a single basic open `D(t)`.
* `AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_puncturedSpectrum`: the punctured spectrum of
  `𝒪_{X,x}` is the preimage of any open of `X` which contains the proper generizations of `x` but
  not `x`.
* `TauCeti.IsLocalRing.isCompact_puncturedSpectrum`: the puncture is quasi-compact whenever the
  maximal ideal is the radical of a finitely generated ideal.
* `TauCeti.IsLocalRing.isCompact_puncturedSpectrum_of_fg_maximalIdeal`: the special case of a
  finitely generated maximal ideal, in particular of a Noetherian local ring.
* `TauCeti.IsLocalRing.compactSpace_puncturedSpectrum`: the punctured spectrum of a Noetherian
  local ring is quasi-compact, as an instance.
* `TauCeti.IsLocalRing.preimage_puncturedSpectrum`: for an algebra `A'` over `A` whose closed
  point is the only point over the closed point of `Spec A`, the punctured spectrum of `A'` is the
  preimage of that of `A`.
* `TauCeti.IsLocalRing.preimage_puncturedSpectrum_of_map_eq`: the special case where the maximal
  ideal of `A` generates that of `A'`.

## References

* The Stacks Project, Section 58.20 (Tag 0BM7).
* Ported from Taylor Dupuy, Thomas Tucker and Zhuoran Wang, pcfawd-formalization at commit
  `9a20b3f` (Apache 2.0), `Pcf/Stacks/Purity/PuncturedSpectrum.lean`.
-/

public section

open AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- The complement of the closed point in the spectrum of a local ring. -/
@[stacks 0BM7 "the punctured spectrum"]
def puncturedSpectrum : (Spec (.of R)).Opens :=
  -- `Spec (.of R)` has `PrimeSpectrum R` as its underlying topological space by definition.
  show TopologicalSpace.Opens (PrimeSpectrum R) from
    { carrier := {IsLocalRing.closedPoint R}ᶜ
      is_open' := (IsLocalRing.isClosed_singleton_closedPoint R).isOpen_compl }

/-- The points of the punctured spectrum are those of `Spec R` other than the closed point. -/
@[simp]
theorem coe_puncturedSpectrum :
    (SetLike.coe (puncturedSpectrum R) : Set (PrimeSpectrum R)) = {IsLocalRing.closedPoint R}ᶜ := by
  unfold puncturedSpectrum
  rfl

/-- A point lies in the punctured spectrum exactly when it differs from the closed point. -/
@[simp]
theorem mem_puncturedSpectrum_iff (x : PrimeSpectrum R) :
    x ∈ puncturedSpectrum R ↔ x ≠ IsLocalRing.closedPoint R := by
  -- `Spec (.of R)` and `PrimeSpectrum R` are only definitionally equal, so `rw` with
  -- `coe_puncturedSpectrum` cannot see the membership; `change` crosses that boundary.
  change x ∈ ({IsLocalRing.closedPoint R}ᶜ : Set (PrimeSpectrum R)) ↔ _
  simp

/-- A prime of an `R`-algebra `B` lies in the preimage of the punctured spectrum of `R` exactly
when it does not lie over the maximal ideal of `R`. -/
@[simp]
theorem mem_preimage_puncturedSpectrum_iff {B : Type u} [CommRing B] [Algebra R B]
    (q : PrimeSpectrum B) :
    q ∈ Spec.map (CommRingCat.ofHom (algebraMap R B)) ⁻¹ᵁ puncturedSpectrum R ↔
      q.asIdeal.under R ≠ IsLocalRing.maximalIdeal R := by
  -- The base map of `Spec.map` is `PrimeSpectrum.comap`, by definition.
  change PrimeSpectrum.comap (algebraMap R B) q ∈ puncturedSpectrum R ↔ _
  rw [mem_puncturedSpectrum_iff, Ne, Ne, PrimeSpectrum.ext_iff, PrimeSpectrum.comap_asIdeal]
  -- The ideal of `closedPoint R` is `maximalIdeal R`, by definition.
  rfl

/-- The deleted closed point lies outside the punctured spectrum. -/
theorem closedPoint_notMem_puncturedSpectrum :
    IsLocalRing.closedPoint R ∉ puncturedSpectrum R := by
  simp

/-- The closed point of the spectrum of a local ring, as a closed subset. -/
def closedPointCloseds : Closeds (Spec (.of R)) :=
  ⟨{IsLocalRing.closedPoint R}, IsLocalRing.isClosed_singleton_closedPoint R⟩

@[simp]
theorem coe_closedPointCloseds :
    (closedPointCloseds R : Set (Spec (.of R))) = {IsLocalRing.closedPoint R} :=
  (rfl)

/-- The only point of `closedPointCloseds R` is the closed point. -/
@[simp]
theorem mem_closedPointCloseds_iff (x : PrimeSpectrum R) :
    x ∈ closedPointCloseds R ↔ x = IsLocalRing.closedPoint R := by
  -- `Spec (.of R)` and `PrimeSpectrum R` are only definitionally equal, so `rw` with
  -- `coe_closedPointCloseds` cannot see the membership; `change` crosses that boundary.
  change x ∈ ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) ↔ _
  exact Set.mem_singleton_iff

/-- The complement of the closed point is the punctured spectrum. -/
@[simp]
theorem compl_closedPointCloseds : (closedPointCloseds R).compl = puncturedSpectrum R :=
  Opens.ext <| (Closeds.coe_compl _).trans <|
    (congrArg Set.compl (coe_closedPointCloseds R)).trans (coe_puncturedSpectrum R).symm

/-- The punctured spectrum of a local ring is dense if and only if the ring has positive Krull
dimension. -/
theorem dense_puncturedSpectrum_iff :
    Dense (puncturedSpectrum R : Set (Spec (.of R))) ↔ 0 < ringKrullDim R := by
  rw [← dense_compl_singleton_closedPoint_iff, ← coe_puncturedSpectrum]
  -- the topological space `Spec (.of R)` is `PrimeSpectrum R` by definition
  rfl

/-- The punctured spectrum of a local ring is nonempty if and only if the ring has positive Krull
dimension. -/
theorem nonempty_puncturedSpectrum_iff :
    Nonempty (puncturedSpectrum R) ↔ 0 < ringKrullDim R := by
  refine ⟨fun ⟨⟨x, hx⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · -- In dimension zero the closed point is the only point.
    by_contra hdim
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (not_lt.mp hdim)
    have := Ring.KrullDimLE.subsingleton_primeSpectrum R
    exact (mem_puncturedSpectrum_iff R x).mp hx (Subsingleton.elim _ _)
  · obtain ⟨x, hx⟩ := ((dense_puncturedSpectrum_iff R).mpr h).nonempty
    exact ⟨⟨x, hx⟩⟩

/-- The closed point is all of `Spec R` if and only if `R` has Krull dimension zero. -/
theorem closedPointCloseds_eq_top_iff : closedPointCloseds R = ⊤ ↔ ringKrullDim R = 0 := by
  have htop (x : Spec (.of R)) : x ∈ (⊤ : Closeds (Spec (.of R))) := by
    rw [← SetLike.mem_coe, Closeds.coe_top]
    exact Set.mem_univ x
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hdim
    obtain ⟨x, hx⟩ := (nonempty_puncturedSpectrum_iff R).2
      (ringKrullDim_nonneg_of_nontrivial.lt_of_ne' hdim)
    exact (mem_puncturedSpectrum_iff R x).1 hx
      ((mem_closedPointCloseds_iff R x).1 (h ▸ htop x))
  · have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr h.le
    have := Ring.KrullDimLE.subsingleton_primeSpectrum R
    refine SetLike.ext fun x ↦ iff_of_true ?_ (htop x)
    -- a point of `Spec (.of R)` is a point of `PrimeSpectrum R` by definition
    exact (mem_closedPointCloseds_iff R x).2 (Subsingleton.elim (α := PrimeSpectrum R) x _)

/-- The punctured spectrum is the union of basic opens when their generators have maximal
radical. -/
theorem puncturedSpectrum_eq_iSup_basicOpen {s : Set R}
    (hs : (Ideal.span s).radical = IsLocalRing.maximalIdeal R) :
    puncturedSpectrum R = ⨆ x : s, PrimeSpectrum.basicOpen x.val := by
  rw [PrimeSpectrum.iSup_basicOpen_eq_compl_zeroLocus]
  apply SetLike.ext'
  exact (coe_puncturedSpectrum R).trans
    (congrArg Set.compl (zeroLocus_eq_singleton_closedPoint hs)).symm

/-- The punctured spectrum is the basic open `D(t)` when the radical of the ideal generated by `t`
is the maximal ideal. -/
theorem puncturedSpectrum_eq_basicOpen {t : R}
    (ht : (Ideal.span {t}).radical = IsLocalRing.maximalIdeal R) :
    puncturedSpectrum R = PrimeSpectrum.basicOpen t := by
  simpa using puncturedSpectrum_eq_iSup_basicOpen R ht

/-- The punctured spectrum of a local domain of dimension at most one is a single basic open
`D(t)`, for some `t` in the maximal ideal such that every nonzero element of `R` divides a power of
`t`: for a field `t = 0` and the puncture is empty, and otherwise any nonzero `t` in the maximal
ideal works.
The divisibility says that `R_t` is the fraction field of `R` when `t ≠ 0`. -/
theorem exists_puncturedSpectrum_eq_basicOpen [IsDomain R] (hdim : ringKrullDim R ≤ 1) :
    ∃ t ∈ IsLocalRing.maximalIdeal R, puncturedSpectrum R = PrimeSpectrum.basicOpen t ∧
      ∀ a : R, a ≠ 0 → ∃ n : ℕ, a ∣ t ^ n := by
  by_cases h : IsLocalRing.maximalIdeal R = ⊥
  · refine ⟨0, zero_mem _, puncturedSpectrum_eq_basicOpen R ?_, fun a ha ↦ ⟨0, ?_⟩⟩
    · rw [h, Set.singleton_zero, Ideal.span_zero, Ideal.radical_bot_of_isReduced]
    · by_contra hu
      exact ha (by simpa [h] using (IsLocalRing.mem_maximalIdeal a).mpr fun h' ↦ hu h'.dvd)
  · obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ⟨t, ht, puncturedSpectrum_eq_basicOpen R
      (radical_span_singleton_eq_maximalIdeal_of_ringKrullDim_le_one hdim ht
        (mem_nonZeroDivisors_of_ne_zero ht0)), fun a ha ↦
      exists_dvd_pow_of_ringKrullDim_le_one hdim (mem_nonZeroDivisors_of_ne_zero ha) ht⟩

/-- If a point `x` of a scheme `X` lies outside an open `W` which contains all its proper
generizations, then the preimage of `W` in the local scheme `Spec 𝒪_{X,x}` is the punctured
spectrum. -/
theorem _root_.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_puncturedSpectrum
    {X : Scheme.{u}} {W : X.Opens} {x : X} (hxW : x ∉ W)
    (hgen : ∀ y : X, y ∉ W → y ⤳ x → y = x) :
    X.fromSpecStalk x ⁻¹ᵁ W = puncturedSpectrum (X.presheaf.stalk x) := by
  ext p
  rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage]
  refine Iff.trans ?_ (mem_puncturedSpectrum_iff _ p).symm
  constructor
  · rintro hp rfl
    exact hxW (by rwa [Scheme.fromSpecStalk_closedPoint] at hp)
  · intro hp
    by_contra hpW
    have hsp : X.fromSpecStalk x p ⤳ x := by
      have : X.fromSpecStalk x p ∈ Set.range (X.fromSpecStalk x) := ⟨p, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    refine hp ((X.fromSpecStalk x).isEmbedding.injective ?_)
    rw [hgen _ hpW hsp, Scheme.fromSpecStalk_closedPoint]

/-- The punctured spectrum is quasi-compact when the maximal ideal is the radical of a finitely
generated ideal. -/
theorem isCompact_puncturedSpectrum {J : Ideal R} (hfg : J.FG)
    (hrad : J.radical = IsLocalRing.maximalIdeal R) :
    IsCompact (SetLike.coe (puncturedSpectrum R) : Set (PrimeSpectrum R)) := by
  have h := (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg hfg).isCompact
  have hs : (Ideal.span (J : Set R)).radical = IsLocalRing.maximalIdeal R := by
    rwa [Ideal.span_eq]
  rw [zeroLocus_eq_singleton_closedPoint hs] at h
  -- The carrier of the puncture is the complement of the closed point.
  simpa using h

/-- A finitely generated maximal ideal gives a quasi-compact punctured spectrum, including
the case of a Noetherian local ring. -/
theorem isCompact_puncturedSpectrum_of_fg_maximalIdeal
    (hfg : (IsLocalRing.maximalIdeal R).FG) :
    IsCompact (SetLike.coe (puncturedSpectrum R) : Set (PrimeSpectrum R)) :=
  isCompact_puncturedSpectrum R hfg (IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical

/-- The punctured spectrum of a Noetherian local ring is quasi-compact. -/
instance compactSpace_puncturedSpectrum [IsNoetherianRing R] :
    CompactSpace (puncturedSpectrum R).toScheme :=
  isCompact_iff_compactSpace.mp
    (isCompact_puncturedSpectrum_of_fg_maximalIdeal R (IsNoetherian.noetherian _))

section

variable {A A' : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']
  [Algebra A A']

/-- If the closed point of `Spec A'` is the only point over the closed point of `Spec A`, the
punctured spectrum of `A'` is the preimage of the punctured spectrum of `A`. -/
theorem preimage_puncturedSpectrum
    (h : ((IsLocalRing.maximalIdeal A).map (algebraMap A A')).radical =
      IsLocalRing.maximalIdeal A') :
    Spec.map (CommRingCat.ofHom (algebraMap A A')) ⁻¹ᵁ puncturedSpectrum A =
      puncturedSpectrum A' := by
  have : IsLocalHom (algebraMap A A') :=
    ((IsLocalRing.local_hom_tfae (algebraMap A A')).out 1 3).mpr (h ▸ Ideal.le_radical)
  -- A point `x` of `Spec A'` maps to the point `PrimeSpectrum.comap (algebraMap A A') x`.
  have key (x : PrimeSpectrum A') : PrimeSpectrum.comap (algebraMap A A') x =
      IsLocalRing.closedPoint A ↔ x = IsLocalRing.closedPoint A' := by
    refine ⟨fun hx ↦ PrimeSpectrum.ext (le_antisymm
      (IsLocalRing.le_maximalIdeal x.isPrime.ne_top)
      (?_ : IsLocalRing.maximalIdeal A' ≤ x.asIdeal)),
      fun hx ↦ hx ▸ IsLocalRing.comap_closedPoint _⟩
    rw [← h, x.isPrime.radical_le_iff, Ideal.map_le_iff_le_comap]
    exact (congrArg PrimeSpectrum.asIdeal hx).ge
  ext x
  exact ((mem_puncturedSpectrum_iff A _).trans (key x).not).trans
    (mem_puncturedSpectrum_iff A' x).symm

/-- If the maximal ideal of `A` generates that of `A'`, the punctured spectrum of `A'` is the
preimage of the punctured spectrum of `A`. -/
theorem preimage_puncturedSpectrum_of_map_eq
    (h : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A') :
    Spec.map (CommRingCat.ofHom (algebraMap A A')) ⁻¹ᵁ puncturedSpectrum A =
      puncturedSpectrum A' :=
  preimage_puncturedSpectrum (h ▸ (IsLocalRing.maximalIdeal.isMaximal A').isPrime.radical)

end

end TauCeti.IsLocalRing
