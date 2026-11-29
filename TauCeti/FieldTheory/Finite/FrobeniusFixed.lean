/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.Algebra.GroupWithZero.Units.Finite

/-!
# The fixed points of the `q`-power map over a finite field

For a finite field `K` with `q` elements and any commutative domain `L` that is a `K`-algebra, an
element of `L` is fixed by the `q`-power map exactly when it comes from `K`:

`a ^ q = a ↔ a ∈ Set.range (algebraMap K L)`.

So an element outside `K` is moved by the map, and for any such domain `L` it stays outside `K`.
In a quadratic extension, and more generally in any reduced `K`-algebra of dimension at most two,
the map is moreover an involution, and in a quadratic extension it therefore exchanges the two
roots of the minimal polynomial of an element outside `K`. Those
statements are what the elliptic conjugacy classes of `GL₂(𝔽_q)` are read off from.

## Main results

* `TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`: the criterion above, with
  `TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap` its `Nat.card` spelling.
* `TauCeti.algebraMap_bijective_of_pow_card_eq_self`: its immediate global consequence, that a
  domain over `K` *all* of whose elements are fixed by the `q`-power map is `K` itself.
* `Ideal.exists_natCast_sub_mem_of_pow_sub_self_mem`: its case `K = 𝔽_p` read modulo a prime
  ideal `I` with `R ⧸ I` of characteristic `p`: if `x ^ p - x ∈ I`, then `x` is congruent modulo
  `I` to a natural number.
* `TauCeti.FiniteField.pow_natCard_pow_natCard`: in a reduced `K`-algebra of dimension at most
  two, such as a quadratic extension, the `q`-power map is an involution.
  `TauCeti.FiniteField.pow_natCard_ne` and
  `TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap` say that an element outside `K` is
  moved by the map and stays outside `K`; neither needs a dimension hypothesis.
* `TauCeti.FiniteField.pow_card_eq_neg_sub_of_notMem_range_algebraMap`: the `q`-power map sends a
  root outside `K` of a monic quadratic over `K` to the other root, and
  `TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root` its form for a monic quadratic over
  `K` that has no root in `K`.
* `TauCeti.FiniteField.units_map_algebraMap_pow_natCard` and
  `TauCeti.FiniteField.units_pow_natCard_pow_natCard`: the fixed-point and involution statements
  as equalities of units, the form in which a character of `Lˣ` consumes them, with
  `TauCeti.FiniteField.units_powMonoidHom_comp_powMonoidHom` the involution as an equality of
  monoid homomorphisms.

Mathlib has the easy direction (`FiniteField.pow_card`) but not the equivalence.
`IsGalois.mem_range_algebraMap_iff_fixed` characterises the base field of a Galois extension by
being fixed, but it needs `[FiniteDimensional F E]` and quantifies over the whole Galois group
rather than the single `q`-power map.

`L` need not be a field: a commutative domain is enough, which covers polynomial rings over `K`,
and the coordinate ring of an integral affine curve such as a Weierstrass curve, as well as field
extensions. Nor need `L` be algebraically closed, which is the only case the source states.

This is the elementary field-theoretic input to the Silverman V.1 route to the Hasse bound: it says
that the `K`-rational coordinates are exactly the Frobenius-fixed ones.

## Provenance

Ported from the AINTLIB `HasseWeil` project (`github.com/CBirkbeck/AINTLIB`, Apache-2.0,
`dev/hasse-weil @ 513e83879e2f`),
`HasseWeil/Curves/FrobeniusFixedLocus.lean`, declaration `frobenius_fixed_iff_mem_baseField`.

Changes from the source. It is stated there only for `L = AlgebraicClosure K`; here `L` is an
arbitrary commutative domain over `K`, since nothing in the argument uses algebraic closedness or
inverses. The source builds the root-set transport by hand, through a separability argument and a
finset count; here it is Mathlib's `Polynomial.Splits.mem_range_of_isRoot` (a root in `L` of a
nonzero polynomial that splits over `K` comes from `K`), applied to `X ^ q - X`, which splits
over `K` by `FiniteField.isSplittingField_sub`. And the source's other public theorem is stated
in terms of its own `private` finsets, so it cannot be applied from outside; it is not
reproduced. Nine declarations become one.
-/

public section

open Polynomial

namespace TauCeti

namespace FiniteField

/-- **An element of a domain over a finite field is fixed by the `q`-power map exactly when it
comes from the base field**, where `q` is the cardinality of the base. -/
@[simp]
theorem pow_card_eq_self_iff_mem_range_algebraMap {K L : Type*} [Field K] [Fintype K]
    [CommRing L] [IsDomain L] [Algebra K L] (a : L) :
    a ^ Fintype.card K = a ↔ a ∈ Set.range (algebraMap K L) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- `a` is a root of `X ^ q - X`, which splits over `K`, so `a` comes from `K`
    -- (`Splits.mem_range_of_isRoot`)
    have hsplits : (X ^ Fintype.card K - X : K[X]).Splits := by
      -- `K` is a splitting field of `X ^ q - X` over itself
      have := IsSplittingField.splits (L := K) (X ^ Fintype.card K - X : K[X])
      rwa [Algebra.algebraMap_self, Polynomial.map_id] at this
    have hroot : ((X ^ Fintype.card K - X : K[X]).map (algebraMap K L)).IsRoot a := by
      simp [h]
    rw [← RingHom.coe_range]
    exact hsplits.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) hroot
  · rintro ⟨c, rfl⟩
    rw [← map_pow, _root_.FiniteField.pow_card]

section Finite

variable {K L : Type*} [Field K] [Finite K] [CommRing L] [IsDomain L] [Algebra K L]

/-- **The `Nat.card` spelling of
`TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`**, for a base field given as
`Finite` rather than as a `Fintype`.

This is deliberately not a simp lemma: after synthesizing a `Fintype K` instance, simp rewrites
`Nat.card K` to `Fintype.card K` and applies the preceding criterion, making this rule redundant. -/
theorem pow_natCard_eq_self_iff_mem_range_algebraMap (a : L) :
    a ^ Nat.card K = a ↔ a ∈ Set.range (algebraMap K L) := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_self_iff_mem_range_algebraMap a

/-- **The `q`-th power of an element outside the base field is again outside it**, for any
commutative domain `L` over a finite field `K` with `q` elements; no quadratic hypothesis on `L`
is needed. -/
theorem pow_natCard_notMem_range_algebraMap {a : L}
    (ha : a ∉ Set.range (algebraMap K L)) : a ^ Nat.card K ∉ Set.range (algebraMap K L) := by
  -- If `a ^ q = c` came from `K` then `c ^ q = c`, so `(a ^ q) ^ q = a ^ q`; the `q`-power map,
  -- a power of the Frobenius endomorphism, is injective.
  intro hmem
  have h1 := (pow_natCard_eq_self_iff_mem_range_algebraMap _).mpr hmem
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨p, _, n, hp, hn⟩ := _root_.FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap' K p
  have hinj : Function.Injective (fun x : L ↦ x ^ Nat.card K) := by
    rw [Nat.card_eq_fintype_card, hn]
    exact iterateFrobenius_inj L p n
  exact ha ((pow_natCard_eq_self_iff_mem_range_algebraMap a).mp (hinj h1))

omit [Finite K] in
/-- **An element outside the base field is not fixed by the `q`-power map.** (For an infinite base
field `Nat.card K = 0`, and `a ^ 0 = 1` lies in the base field.) -/
theorem pow_natCard_ne {a : L} (ha : a ∉ Set.range (algebraMap K L)) : a ^ Nat.card K ≠ a := by
  by_cases hK : Finite K
  · exact fun h => ha ((pow_natCard_eq_self_iff_mem_range_algebraMap a).mp h)
  · rw [not_finite_iff_infinite] at hK
    rw [Nat.card_eq_zero_of_infinite, pow_zero]
    exact fun h => ha ⟨1, by rw [map_one, h]⟩

end Finite

/-- **A unit of the base field is fixed by the `q`-power map**, as an equality in `Lˣ`. The base
need only be a finite semifield and `L` any semiring over it. -/
theorem units_map_algebraMap_pow_natCard {K L : Type*} [Semifield K] [Finite K] [Semiring L]
    [Algebra K L] (a : Kˣ) :
    Units.map (algebraMap K L : K →* L) a ^ Nat.card K = Units.map (algebraMap K L : K →* L) a := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, ← map_pow, TauCeti.pow_natCard]

/-! ### Algebras of dimension at most two -/

section RankTwo

variable {K L : Type*} [Field K] [Finite K]

section Ring

variable [Ring L] [IsReduced L] [Algebra K L] [Module.Finite K L]

/-- **In a reduced algebra of dimension at most two over a field with `q` elements the `q`-power
map is an involution**: `a ^ (q²) = a`. This covers a quadratic extension, which has `q²`
elements, and also the split algebra `K × K`.

The minimal polynomial of `a` over `K` has degree at most two, and it is squarefree because `L` is
reduced (`minpoly.isRadical`). Each irreducible polynomial of degree one or two divides
`X ^ (q²) - X`, so the minimal polynomial does too.

This is deliberately not a simp lemma: in a context with a `Fintype K` instance, `Nat.card K`
is not in simp normal form. -/
theorem pow_natCard_pow_natCard (h : Module.finrank K L ≤ 2) (a : L) :
    (a ^ Nat.card K) ^ Nat.card K = a := by
  nontriviality L
  have hirr : ∀ f : K[X], Irreducible f → f.natDegree ≤ 2 →
      f ∣ X ^ Nat.card K ^ 2 - X := fun f hf hdeg ↦ by
    refine hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp ?_
    have := hf.natDegree_pos
    interval_cases f.natDegree <;> norm_num
  have hdeg : (minpoly K a).natDegree ≤ 2 := (minpoly.natDegree_le a).trans h
  have hdvd : minpoly K a ∣ X ^ Nat.card K ^ 2 - X := by
    by_cases hi : Irreducible (minpoly K a)
    · exact hirr _ hi hdeg
    -- A reducible minimal polynomial of degree at most two is a product of two linear factors,
    -- and it divides the square of `X ^ (q²) - X`, hence `X ^ (q²) - X` itself.
    have hmon := minpoly.monic (IsIntegral.of_finite K a)
    obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g : K[X], minpoly K a = f * g ∧ ¬IsUnit f ∧ ¬IsUnit g := by
      simp only [irreducible_iff, not_and, not_forall, not_or, exists_prop] at hi
      simpa [and_assoc] using hi (minpoly.not_isUnit K a)
    have hf1 := natDegree_pos_of_not_isUnit_of_dvd_monic hmon hf (hfg ▸ dvd_mul_right f g)
    have hg1 := natDegree_pos_of_not_isUnit_of_dvd_monic hmon hg (hfg ▸ dvd_mul_left g f)
    rw [hfg, natDegree_mul (left_ne_zero_of_mul (hfg ▸ hmon.ne_zero))
      (right_ne_zero_of_mul (hfg ▸ hmon.ne_zero))] at hdeg
    have hlin : ∀ e : K[X], e.natDegree = 1 → e ∣ X ^ Nat.card K ^ 2 - X := fun e he ↦
      hirr e (irreducible_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr he))
        (by omega)
    refine minpoly.isRadical K a 2 _ ?_
    rw [hfg, pow_two]
    exact mul_dvd_mul (hlin f (by omega)) (hlin g (by omega))
  have := (minpoly.dvd_iff (A := K) (x := a)).mp hdvd
  rwa [map_sub, map_pow, aeval_X, sub_eq_zero, pow_two, pow_mul] at this

/-- **In a reduced algebra of dimension at most two the `q`-power map is an involution on units**,
the units-level form of `TauCeti.FiniteField.pow_natCard_pow_natCard`. -/
theorem units_pow_natCard_pow_natCard (h : Module.finrank K L ≤ 2) (a : Lˣ) :
    (a ^ Nat.card K) ^ Nat.card K = a :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact pow_natCard_pow_natCard h (a : L))

end Ring

variable [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

/-- **In a reduced commutative algebra of dimension at most two the `q`-power map on units is an
involution**, as an equality of monoid homomorphisms `Lˣ →* Lˣ`.  This is
`TauCeti.FiniteField.units_pow_natCard_pow_natCard` read at the level of the maps themselves,
the form in which it cancels against a character `Lˣ →* M` precomposed with the `q`-power map.

As for its pointwise forms, this is deliberately not a simp lemma: in a context with a `Fintype K`
instance, `Nat.card K` is not in simp normal form, so the exponent on the left-hand side here never
survives simp normalization. -/
theorem units_powMonoidHom_comp_powMonoidHom (h : Module.finrank K L ≤ 2) :
    (powMonoidHom (Nat.card K) : Lˣ →* Lˣ).comp (powMonoidHom (Nat.card K)) = MonoidHom.id Lˣ :=
  MonoidHom.ext fun a => units_pow_natCard_pow_natCard h a

end RankTwo

/-- **A `K`-algebra homomorphism commutes with the finite-base-field Frobenius.** Applying the
homomorphism and raising to the `#K`-th power can be done in either order, a ring homomorphism
carrying `q`-th powers to `q`-th powers. -/
@[simp]
theorem _root_.AlgHom.frobeniusAlgHom_comm {K L Ω : Type*} [Field K] [Fintype K] [CommRing L]
    [Algebra K L] [CommRing Ω] [Algebra K Ω] (σ : L →ₐ[K] Ω) :
    σ.comp (_root_.FiniteField.frobeniusAlgHom K L) =
      (_root_.FiniteField.frobeniusAlgHom K Ω).comp σ := by
  ext x
  simp [_root_.FiniteField.coe_frobeniusAlgHom]

/-- **The `q`-power map sends a root outside `K` of a monic quadratic over `K` to the other
root.** If `α` is a root of `t ^ 2 + b * t + c` in a domain `L` over the field `K` with `q` elements
and `α` does not come from `K`, then `α ^ q = -b - α`. -/
theorem pow_card_eq_neg_sub_of_notMem_range_algebraMap {K L : Type*} [Field K] [Fintype K]
    [CommRing L] [IsDomain L] [Algebra K L] {b c : K} {α : L}
    (hαK : α ∉ Set.range (algebraMap K L))
    (hα : α ^ 2 + algebraMap K L b * α + algebraMap K L c = 0) :
    α ^ Fintype.card K = -algebraMap K L b - α := by
  -- `α ^ q` is again a root, being the image of `α` under the `q`-power `K`-algebra
  -- endomorphism, which fixes the coefficients (`AlgHom.commutes`)
  have hroot : (α ^ Fintype.card K) ^ 2 + algebraMap K L b * α ^ Fintype.card K +
      algebraMap K L c = 0 := by
    have := congrArg (_root_.FiniteField.frobeniusAlgHom K L) hα
    simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, AlgHom.commutes,
      _root_.map_zero] at this
    simpa only [_root_.FiniteField.frobeniusAlgHom_apply] using this
  -- and it is not `α`, which does not come from `K`
  have hne : α ^ Fintype.card K - α ≠ 0 := sub_ne_zero.2 fun h' ↦
    hαK ((pow_card_eq_self_iff_mem_range_algebraMap α).1 h')
  have : (α ^ Fintype.card K - α) * (α ^ Fintype.card K - (-algebraMap K L b - α)) = 0 := by
    linear_combination hroot - hα
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne)

/-- **The `q`-power map exchanges the two roots of a monic quadratic over `K` without a root in
`K`.** If `t ^ 2 + b * t + c` has no root in the field `K` with `q` elements, then every root `α`
of it in an extension `L` of `K` satisfies `α ^ q = -b - α`, the other root. -/
theorem pow_card_eq_neg_sub_of_not_exists_root {K L : Type*} [Field K] [Fintype K]
    [CommRing L] [IsDomain L] [Algebra K L] {b c : K}
    (hno : ¬ ∃ t : K, t ^ 2 + b * t + c = 0) {α : L}
    (hα : α ^ 2 + algebraMap K L b * α + algebraMap K L c = 0) :
    α ^ Fintype.card K = -algebraMap K L b - α := by
  -- `α` does not come from `K`, since the quadratic has no root there
  refine pow_card_eq_neg_sub_of_notMem_range_algebraMap ?_ hα
  rintro ⟨t, rfl⟩
  refine hno ⟨t, (algebraMap K L).injective ?_⟩
  simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, _root_.map_zero]
  exact hα

end FiniteField

/-- **A domain over `K` all of whose elements satisfy `x ^ |K| = x` is `K` itself.** Every element
is then in the range of the algebra map by
`TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`, which is injective. -/
theorem algebraMap_bijective_of_pow_card_eq_self {K L : Type*} [Field K] [Fintype K] [CommRing L]
    [IsDomain L] [Algebra K L] (h : ∀ x : L, x ^ Fintype.card K = x) :
    Function.Bijective (algebraMap K L) :=
  ⟨(algebraMap K L).injective,
    fun x => (FiniteField.pow_card_eq_self_iff_mem_range_algebraMap x).mp (h x)⟩

/-- **The roots of `X ^ p - X` modulo a prime ideal are the integers.** If `I` is a prime ideal
of `R` such that `R ⧸ I` has prime characteristic `p` and `x ^ p - x ∈ I`, then `x` is congruent
modulo `I` to a natural number: in the domain `R ⧸ I` the roots of `X ^ p - X` form `𝔽_p`
(`TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`). -/
theorem _root_.Ideal.exists_natCast_sub_mem_of_pow_sub_self_mem {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] {I : Ideal R} [I.IsPrime] [CharP (R ⧸ I) p] {x : R}
    (hx : x ^ p - x ∈ I) : ∃ d : ℕ, x - d ∈ I := by
  let := ZMod.algebra (R ⧸ I) p
  obtain ⟨e, he⟩ := (FiniteField.pow_card_eq_self_iff_mem_range_algebraMap
    (K := ZMod p) (Ideal.Quotient.mk I x)).mp (by rwa [ZMod.card, ← map_pow, Ideal.Quotient.eq])
  refine ⟨e.val, Ideal.Quotient.eq.mp ?_⟩
  rw [map_natCast, ← he, ← map_natCast (algebraMap (ZMod p) (R ⧸ I)), ZMod.natCast_zmod_val]

end TauCeti
