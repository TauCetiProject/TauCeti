/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Extension.Basic
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Archimedean
public import TauCeti.NumberTheory.NumberField.PlacesOver.InfinitePlace.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.FieldTheory.Separable.GeometricallyReduced

/-!
# The places of a finite extension of a generalized global field

Let `K` be a generalized global field and `L / K` a finite extension. This file builds the family
of absolute values of `L` that extends the one of `K`, and proves its product formula, giving
`Height.GeneralizedGlobalField.extendAbsValues K L : Height.AdmissibleAbsValues L`
(Conrad, §8). Every place `v` of `K` is replaced by
the places `w ∣ v` of `L`, and each `w` carries the local degree `[L_w : K_v]`: an archimedean `w`
restricts to `v` itself on `K` and is counted with multiplicity `[L_w : K_v]`, while a
nonarchimedean `w` is normalized so that its restriction to `K` is `v ^ [L_w : K_v]`:

* An archimedean member `v` of `archAbsVal` is a power `v₀ ^ t` of an infinite place `v₀` of `K`
  (`AbsoluteValue.apply_eq_infinitePlace_rpow`). Above it, `L` gets the absolute values
  `w ^ t` for the infinite places `w ∣ v₀` (`AbsoluteValue.archExtension`), which restrict to `v`
  itself. The local degree `[L_w : K_v] = m_w / m_{v₀}` is instead recorded as a multiplicity
  (`Height.GeneralizedGlobalField.extendArch`, `Height.GeneralizedGlobalField.count_extendArch`),
  as for the archimedean places of a number field: a complex place `w` above a real `v₀` is
  counted twice.
* A nonarchimedean member `v` of `nonarchAbsVal` has one place of `L` above it for each maximal
  ideal `P` of `K_v ⊗[K] L`, normalized as the absolute value of the local norm,
  `|y|_w = |N_{L_P / K_v} y|_v` (`AbsoluteValue.normalizedExtension`,
  `Height.GeneralizedGlobalField.extendNonarch`). Different pairs `(v, P)` give inequivalent
  absolute values, because the nonarchimedean members of `K` are pairwise inequivalent and
  nontrivial (`Height.GeneralizedGlobalField.eq_of_isEquiv_extendNonarch`).

The product formula over `L` follows from the one over `K` applied to the norm `N_{L/K} y`: the
places above `v` multiply to `v (N_{L/K} y)`. At an archimedean `v` this is the norm formula
`AbsoluteValue.prod_archExtension_pow_mult`. At a nonarchimedean `v` it is the local norm formula
`AbsoluteValue.prod_normalizedExtension`, which needs `K_v ⊗[K] L` to be reduced; this is where the
separability of the completions of a generalized global field, its excellence, is used. Only
finitely many places of `L` differ from `1` at a nonzero `y`, because at all but finitely many `v`
the minimal polynomials of `y` and `y⁻¹` have `v`-integral coefficients
(`AbsoluteValue.extension_apply_le_one_of_coeff_minpoly`).

The archimedean multiplicities above `v` add up to `[L : K]`
(`Height.GeneralizedGlobalField.card_extendArch`), so the total weight of `L` is `[L : K]` times
that of `K` (`Height.GeneralizedGlobalField.totalWeight_extendAbsValues`).

## Main definitions

* `Height.GeneralizedGlobalField.extendArch L v`: the archimedean absolute values of `L` above
  `v`, with their local degrees as multiplicities.
* `Height.GeneralizedGlobalField.extendNonarch L i`: the normalized nonarchimedean absolute value
  of `L` attached to a nonarchimedean member `v` of the family of `K` and a maximal ideal of
  `K_v ⊗[K] L`.
* `Height.GeneralizedGlobalField.extendAbsValues K L`: the admissible family of absolute values of
  `L` formed by these.

## Main results

* `Height.GeneralizedGlobalField.prod_map_extendArch`,
  `Height.GeneralizedGlobalField.finprod_extendNonarch`: the places of `L` above the archimedean,
  respectively nonarchimedean, members of the family of `K` multiply to the corresponding product
  over `K` at the norm.
* `Height.GeneralizedGlobalField.liesOver_of_mem_extendArch`,
  `Height.GeneralizedGlobalField.extendNonarch_algebraMap`: on `K`, an archimedean member of the
  family of `L` is the member of `K` below it, and a nonarchimedean one is the member below it
  raised to the local degree.
* `Height.GeneralizedGlobalField.mem_archAbsVal_extendAbsValues`: the archimedean members of the
  family of `L` are the absolute values whose restriction to `K` is an archimedean member of the
  family of `K`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §8, pp. 27–29.
-/

public section

noncomputable section

namespace Height.GeneralizedGlobalField

open AdmissibleAbsValues AbsoluteValue NumberField Module Function

open scoped TensorProduct

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]

/-! ### Archimedean places -/

open Classical in
/-- The archimedean absolute values of `L` above an absolute value `v` of `K`, each counted with its
local degree. If `v` is archimedean, with infinite place `v₀` (`AbsoluteValue.infinitePlace`), these
are the absolute values `AbsoluteValue.archExtension hv w` for the infinite places `w ∣ v₀` of `L`,
each with multiplicity `m_w / m_{v₀}`: two for a complex place above a real one, and one otherwise.
If `v` is nonarchimedean there are none. -/
def extendArch (v : AbsoluteValue K ℝ) : Multiset (AbsoluteValue L ℝ) :=
  if hv : IsNonarchimedean v then 0 else
    (InfinitePlace.finite_placesOver (F := L) (v.infinitePlace hv)).toFinset.val.bind fun w ↦
      Multiset.replicate (w.mult / (v.infinitePlace hv).mult) (archExtension hv w)

theorem extendArch_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) :
    extendArch L v = 0 := by
  simp [extendArch, hv]

theorem extendArch_of_not_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) :
    extendArch L v =
      (InfinitePlace.finite_placesOver (F := L) (v.infinitePlace hv)).toFinset.val.bind fun w ↦
        Multiset.replicate (w.mult / (v.infinitePlace hv).mult) (archExtension hv w) := by
  simp only [extendArch, hv, dite_false]

/-- The absolute values of `L` above an archimedean `v` are the `AbsoluteValue.archExtension hv w`
with `w` an infinite place of `L` above the infinite place of `v`. -/
theorem mem_extendArch_iff {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v)
    {u : AbsoluteValue L ℝ} :
    u ∈ extendArch L v ↔ ∃ w : InfinitePlace L, w.LiesOver (v.infinitePlace hv) ∧
      archExtension hv w = u := by
  simp only [extendArch_of_not_isNonarchimedean L hv, Multiset.mem_bind, Finset.mem_val,
    Set.Finite.mem_toFinset, InfinitePlace.mem_placesOver, Multiset.mem_replicate, ne_eq,
    Nat.div_eq_zero_iff, not_or, not_lt]
  refine ⟨fun ⟨w, hw, _, hu⟩ ↦ ⟨w, hw, hu.symm⟩, fun ⟨w, hw, hu⟩ ↦
    ⟨w, hw, ⟨InfinitePlace.mult_ne_zero, ?_⟩, hu.symm⟩⟩
  exact Nat.le_of_dvd InfinitePlace.mult_pos (InfinitePlace.mult_dvd_mult_of_liesOver w _)

/-- Every absolute value of `L` above `v` in `extendArch L v` lies over `v`; in particular it agrees
with `v` on `K`. -/
theorem liesOver_of_mem_extendArch {v : AbsoluteValue K ℝ} {u : AbsoluteValue L ℝ}
    (hu : u ∈ extendArch L v) : u.LiesOver v := by
  by_cases hv : IsNonarchimedean v
  · simp [extendArch_of_isNonarchimedean L hv] at hu
  obtain ⟨w, hw, rfl⟩ := (mem_extendArch_iff L hv).mp hu
  infer_instance

/-- For an infinite place `w` of `L` above the infinite place `v₀` of an archimedean `v`, the
absolute value `AbsoluteValue.archExtension hv w` occurs in `extendArch L v` with multiplicity the
local degree `m_w / m_{v₀}`. -/
theorem count_extendArch [DecidableEq (AbsoluteValue L ℝ)] {v : AbsoluteValue K ℝ}
    (hv : ¬ IsNonarchimedean v) (w : InfinitePlace L) [w.LiesOver (v.infinitePlace hv)] :
    (extendArch L v).count (archExtension hv w) = w.mult / (v.infinitePlace hv).mult := by
  rw [extendArch_of_not_isNonarchimedean L hv, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
  classical
  simp [Multiset.count_replicate, Finset.sum_ite_eq', ‹w.LiesOver (v.infinitePlace hv)›]

/-- The absolute values of `L` in `Height.GeneralizedGlobalField.extendArch L v` are those lying
over `v`, if `v` is archimedean. -/
theorem mem_extendArch_iff_liesOver {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v)
    {u : AbsoluteValue L ℝ} : u ∈ extendArch L v ↔ u.LiesOver v :=
  ⟨liesOver_of_mem_extendArch L, fun _ ↦
    (mem_extendArch_iff L hv).mpr (exists_archExtension_eq hv u)⟩

variable {L} in
/-- An absolute value `u` of `L` lying over an archimedean absolute value `v` of `K` occurs in
`Height.GeneralizedGlobalField.extendArch L v` with multiplicity the local degree, the quotient of
the multiplicities of the infinite places of `u` and `v`. -/
theorem count_extendArch_of_liesOver [DecidableEq (AbsoluteValue L ℝ)] {v : AbsoluteValue K ℝ}
    (hv : ¬ IsNonarchimedean v) {u : AbsoluteValue L ℝ} (hu : ¬ IsNonarchimedean u) [u.LiesOver v] :
    (extendArch L v).count u = (u.infinitePlace hu).mult / (v.infinitePlace hv).mult := by
  obtain ⟨w, _, rfl⟩ := exists_archExtension_eq hv u
  rw [count_extendArch, infinitePlace_archExtension hu]

/-- The local degrees `m_w / m_{v₀}` of the infinite places `w` above the infinite place `v₀` of an
archimedean `v` add up to `[L : K]`. -/
theorem card_extendArch {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) :
    Multiset.card (extendArch L v) = finrank K L := by
  let v₀ := v.infinitePlace hv
  let := (InfinitePlace.finite_placesOver (F := L) v₀).fintype
  rw [extendArch_of_not_isNonarchimedean L hv]
  simp only [Multiset.card_bind, Function.comp_def, Multiset.card_replicate,
    ← Finset.sum_eq_multiset_sum]
  refine Nat.eq_of_mul_eq_mul_left (InfinitePlace.mult_pos (w := v₀)) ?_
  rw [Finset.mul_sum, ← InfinitePlace.sum_mult_eq_mult_mul_finrank L v₀]
  exact Finset.sum_congr rfl fun w hw ↦ by
    have : w.LiesOver v₀ := by simpa using hw
    exact InfinitePlace.mult_mul_div_mult_of_liesOver w v₀

/-- **The norm formula at an archimedean place.** The absolute values of `L` above an archimedean
`v`, counted with their local degrees, multiply at `y` to `v (N_{L/K} y)`. -/
theorem prod_map_extendArch {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) (y : L) :
    ((extendArch L v).map (· y)).prod = v (Algebra.norm K y) := by
  let v₀ := v.infinitePlace hv
  let := (InfinitePlace.finite_placesOver (F := L) v₀).fintype
  -- Raising both sides to the power `m_{v₀}` gives the norm formula at `v`.
  have hnn : 0 ≤ ((extendArch L v).map (· y)).prod := Multiset.prod_nonneg fun a ha ↦ by
    obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp ha
    exact u.nonneg y
  refine (pow_left_inj₀ hnn (v.nonneg _) (InfinitePlace.mult_ne_zero (w := v₀))).mp ?_
  rw [← prod_archExtension_pow_mult hv y, extendArch_of_not_isNonarchimedean L hv,
    Multiset.map_bind, Multiset.prod_bind]
  simp only [Multiset.map_replicate, Multiset.prod_replicate]
  rw [← Finset.prod_eq_multiset_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  have : w.LiesOver v₀ := by simpa using hw
  rw [← pow_mul, mul_comm, InfinitePlace.mult_mul_div_mult_of_liesOver w v₀]

/-! ### Nonarchimedean places -/

variable {L} in
/-- The normalized nonarchimedean absolute value of `L` attached to a nonarchimedean member `v` of
an admissible family of `K` and a maximal ideal `P` of `v.Completion ⊗[K] L`: the absolute value
`|N_{L_P / K_v} ·|_v` (`AbsoluteValue.normalizedExtension`). -/
def extendNonarch [AdmissibleAbsValues K]
    (i : Σ v : ↥(nonarchAbsVal : Set (AbsoluteValue K ℝ)),
      MaximalSpectrum (v.val.Completion ⊗[K] L)) :
    AbsoluteValue L ℝ :=
  normalizedExtension (isNonarchimedean _ i.fst.property) i.snd

section AdmissibleAbsValues

variable [AdmissibleAbsValues K]

/-- `Height.GeneralizedGlobalField.extendNonarch L ⟨v, P⟩` is the normalized extension of `v`
attached to `P`. -/
@[simp]
theorem extendNonarch_apply
    (i : Σ v : ↥(nonarchAbsVal : Set (AbsoluteValue K ℝ)),
      MaximalSpectrum (v.val.Completion ⊗[K] L))
    (y : L) :
    extendNonarch i y = normalizedExtension (isNonarchimedean _ i.fst.property) i.snd y :=
  (rfl)

variable {L} in
/-- `Height.GeneralizedGlobalField.extendNonarch_apply` as an equality of absolute values. -/
theorem extendNonarch_mk (v : ↥(nonarchAbsVal : Set (AbsoluteValue K ℝ)))
    (P : MaximalSpectrum (v.val.Completion ⊗[K] L)) :
    extendNonarch ⟨v, P⟩ = normalizedExtension (isNonarchimedean _ v.property) P :=
  (rfl)

/-- `Height.GeneralizedGlobalField.extendNonarch L ⟨v, P⟩` restricts on `K` to `v` raised to the
local degree `[L_P : K_v]`. -/
theorem extendNonarch_algebraMap
    (i : Σ v : ↥(nonarchAbsVal : Set (AbsoluteValue K ℝ)),
      MaximalSpectrum (v.val.Completion ⊗[K] L))
    (a : K) :
    extendNonarch i (algebraMap K L a) =
      i.fst.val a ^ finrank i.fst.val.Completion (i.fst.val.Completion ⊗[K] L ⧸ i.snd.asIdeal) :=
  normalizedExtension_algebraMap _ _ a

/-- At a nonzero `y ∈ L`, only finitely many of the absolute values
`Height.GeneralizedGlobalField.extendNonarch L i` differ from `1`. -/
theorem finite_mulSupport_extendNonarch {y : L} (hy : y ≠ 0) :
    (mulSupport fun i ↦ extendNonarch (K := K) i y).Finite := by
  -- The members `v` of `K` at which some coefficient of a polynomial `r` exceeds `1`.
  have hbad (r : Polynomial K) :
      {v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)) | ∃ n, 1 < v.val (r.coeff n)}.Finite := by
    refine (r.support.finite_toSet.biUnion fun n hn ↦
      hasFiniteMulSupport (Polynomial.mem_support_iff.mp hn)).subset ?_
    rintro v ⟨n, hn⟩
    have hc : r.coeff n ≠ 0 := fun hc ↦ by
      rw [hc, map_zero] at hn
      exact absurd hn (by norm_num)
    exact Set.mem_biUnion (Polynomial.mem_support_iff.mpr hc) hn.ne'
  refine (((hbad (minpoly K y)).union (hbad (minpoly K y⁻¹))).preimage' (f := Sigma.fst)
    fun v _ ↦ ?_).subset ?_
  · have : IsArtinianRing (v.val.Completion ⊗[K] L) := .of_finite v.val.Completion _
    refine (Set.finite_range (Sigma.mk v)).subset ?_
    rintro ⟨v', P⟩ h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨P, rfl⟩
  -- Away from these members, every place of `L` above `v` is at most `1` at `y` and at `y⁻¹`.
  rintro ⟨v, P⟩ hne
  by_contra hgood
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists,
    not_lt] at hgood
  have hv := isNonarchimedean _ v.property
  have h1 := extension_apply_le_one_of_coeff_minpoly hv P y hgood.left
  have h2 := extension_apply_le_one_of_coeff_minpoly hv P y⁻¹ hgood.right
  rw [map_inv₀, inv_le_one₀ ((extension hv P).pos hy)] at h2
  refine hne ?_
  simp only [extendNonarch_apply, normalizedExtension_apply, le_antisymm h1 h2, one_pow]

end AdmissibleAbsValues

variable [GeneralizedGlobalField K]

variable {L} in
/-- Different pairs `(v, P)` give inequivalent nonarchimedean absolute values of `L`. -/
theorem eq_of_isEquiv_extendNonarch
    {i j : Σ v : ↥(nonarchAbsVal : Set (AbsoluteValue K ℝ)),
      MaximalSpectrum (v.val.Completion ⊗[K] L)}
    (h : (extendNonarch i).IsEquiv (extendNonarch j)) : i = j := by
  obtain ⟨v, P⟩ := i
  obtain ⟨v', P'⟩ := j
  rw [extendNonarch_mk, extendNonarch_mk] at h
  -- The underlying extensions of `v` and `v'` are equivalent, so `v` and `v'` are.
  have hv := isNonarchimedean _ v.property
  have hE : (extension hv P).IsEquiv (extension (isNonarchimedean _ v'.property) P') :=
    (isEquiv_normalizedExtension _ P).trans (h.trans (isEquiv_normalizedExtension _ P').symm)
  obtain rfl : v = v' := Subtype.ext <|
    eq_of_mem_nonarchAbsVal_of_isEquiv v.property v'.property fun a b ↦ by
      simpa only [extension_algebraMap] using hE (algebraMap K L a) (algebraMap K L b)
  rw [extension_injective hv (hE.eq_of_liesOver (isNontrivial_of_mem_nonarchAbsVal v.property))]

/-- Different pairs `(v, P)` give different nonarchimedean absolute values of `L`. -/
theorem extendNonarch_injective : Injective (extendNonarch (K := K) (L := L)) :=
  fun _ _ h ↦ eq_of_isEquiv_extendNonarch (h ▸ .rfl)

/-- **The norm formula at the nonarchimedean places.** At a nonzero `y ∈ L`, the product of the
nonarchimedean absolute values `Height.GeneralizedGlobalField.extendNonarch L i` is the product of
the nonarchimedean members of the family of `K` at `N_{L/K} y`. -/
theorem finprod_extendNonarch {y : L} (hy : y ≠ 0) :
    ∏ᶠ i, extendNonarch (K := K) i y =
      ∏ᶠ v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)), v.val (Algebra.norm K y) := by
  rw [TauCeti.finprod_sigma _ (finite_mulSupport_extendNonarch L hy)]
  refine finprod_congr fun v ↦ ?_
  have : IsArtinianRing (v.val.Completion ⊗[K] L) := .of_finite v.val.Completion _
  have := Fintype.ofFinite (MaximalSpectrum (v.val.Completion ⊗[K] L))
  have := isGeometricallyReduced_completion v.property
  have : IsReduced (v.val.Completion ⊗[K] L) :=
    TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced L
  rw [finprod_eq_prod_of_fintype]
  exact prod_normalizedExtension (isNonarchimedean _ v.property) y

/-! ### The admissible family -/

variable (K) in
/-- **The places of a finite extension.** For a generalized global field `K` and a finite extension
`L / K`, the admissible family of absolute values of `L` whose archimedean members are those above
the archimedean members of `K`, with their local degrees as multiplicities
(`Height.GeneralizedGlobalField.extendArch`), and whose nonarchimedean members are the normalized
absolute values above the nonarchimedean members of `K`
(`Height.GeneralizedGlobalField.extendNonarch`). -/
@[instance_reducible]
def extendAbsValues : AdmissibleAbsValues L where
  archAbsVal := (archAbsVal : Multiset (AbsoluteValue K ℝ)).bind (extendArch L)
  nonarchAbsVal := Set.range (extendNonarch (K := K) (L := L))
  isNonarchimedean := by
    rintro _ ⟨i, rfl⟩
    exact isNonarchimedean_normalizedExtension _ _
  hasFiniteMulSupport {y} hy := by
    let e := Equiv.ofInjective _ (extendNonarch_injective (K := K) L)
    refine Set.Finite.of_preimage ?_ e.surjective
    rw [← mulSupport_comp_eq_preimage]
    simpa only [Function.comp_def, e, Equiv.ofInjective_apply] using
      finite_mulSupport_extendNonarch L hy
  product_formula {y} hy := by
    let e := Equiv.ofInjective _ (extendNonarch_injective (K := K) L)
    have hN : Algebra.norm K y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
    rw [Multiset.map_bind, Multiset.prod_bind,
      Multiset.map_congr rfl fun v hv ↦ prod_map_extendArch L
        (not_isNonarchimedean_of_mem_archAbsVal hv) y,
      ← finprod_comp_equiv e]
    simp only [e, Equiv.ofInjective_apply]
    rw [finprod_extendNonarch L hy]
    exact product_formula hN

@[simp]
theorem archAbsVal_extendAbsValues :
    (extendAbsValues K L).archAbsVal = (archAbsVal : Multiset (AbsoluteValue K ℝ)).bind
      (extendArch L) :=
  (rfl)

@[simp]
theorem nonarchAbsVal_extendAbsValues :
    (extendAbsValues K L).nonarchAbsVal = Set.range (extendNonarch (K := K) (L := L)) :=
  (rfl)

/-- The archimedean members of the family of `L` extending the one of `K` are the absolute values
of `L` whose restriction to `K` is an archimedean member of the family of `K`. -/
theorem mem_archAbsVal_extendAbsValues {u : AbsoluteValue L ℝ} :
    u ∈ (extendAbsValues K L).archAbsVal ↔
      u.under K ∈ (archAbsVal : Multiset (AbsoluteValue K ℝ)) := by
  rw [archAbsVal_extendAbsValues, Multiset.mem_bind]
  refine ⟨fun ⟨v, hv, hu⟩ ↦ ?_, fun hu ↦ ⟨_, hu, ?_⟩⟩
  · have := liesOver_of_mem_extendArch L hu
    rwa [LiesOver.under_eq u v]
  · exact (mem_extendArch_iff_liesOver L (not_isNonarchimedean_of_mem_archAbsVal hu)).mpr
      inferInstance

/-- Group a finitely supported product over the extended nonarchimedean places by
the place of `K` below each one. -/
theorem finprod_nonarchAbsVal_extendAbsValues {M : Type*} [CommMonoid M]
    (f : AbsoluteValue L ℝ → M)
    (hf : (fun w : (extendAbsValues K L).nonarchAbsVal ↦ f w.val).HasFiniteMulSupport) :
    (∏ᶠ w : (extendAbsValues K L).nonarchAbsVal, f w.val) =
      ∏ᶠ v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)),
        ∏ᶠ P : MaximalSpectrum (v.val.Completion ⊗[K] L), f (extendNonarch ⟨v, P⟩) := by
  rw [nonarchAbsVal_extendAbsValues] at hf ⊢
  let e := Equiv.ofInjective _ (extendNonarch_injective (K := K) L)
  rw [← finprod_comp_equiv e]
  have hs := hf.comp_of_injective e.injective
  exact TauCeti.finprod_sigma _ hs

/-- The total weight of the extended family is `[L : K]` times the total weight of `K`: the
archimedean places of `L` above each archimedean member of `K` have local degrees adding up to
`[L : K]`. -/
theorem totalWeight_extendAbsValues :
    @totalWeight L _ (extendAbsValues K L) = finrank K L * totalWeight K := by
  have h : ∀ v ∈ (archAbsVal : Multiset (AbsoluteValue K ℝ)),
      Multiset.card (extendArch L v) = finrank K L := fun v hv ↦
    card_extendArch L (not_isNonarchimedean_of_mem_archAbsVal hv)
  simp [totalWeight, Multiset.card_bind, Multiset.map_congr rfl h, mul_comm]

end Height.GeneralizedGlobalField
