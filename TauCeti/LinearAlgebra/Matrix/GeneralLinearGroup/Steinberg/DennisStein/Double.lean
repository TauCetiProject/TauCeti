/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DennisStein.Relative
public import TauCeti.RingTheory.DennisStein.Double

import TauCeti.RingTheory.DennisStein.LiftChange

/-!
# The relative Dennis–Stein generator map through the double

Let `I` be an ideal in the Jacobson radical of a commutative ring `R`, and let `B = R ⊕ I` be the
double. Both sides of the relative generator map `D(R, I) →+ K₂(R, I)` are quotients of the
corresponding groups of the pair `(B, 0 ⊕ I)`, which is split by the diagonal `R → B`:

* `D(R, I)` is `D(B, 0 ⊕ I)` modulo the cross symbols `⟨(0, u), (v, -v)⟩`, `u, v ∈ I`
  (`TauCeti.RelativeDennisSteinGroup.doubleQuotientEquiv`);
* `K₂(R, I)` is `K₂'(R, I) = ker (K₂(B) → K₂(R))` modulo the cross commutators
  (`TauCeti.idealAlgebraicK2.quotientEquiv`).

This file constructs the generator map `D(B, 0 ⊕ I) →+ K₂'(R, I)` of the split pair and shows that
it carries the first subgroup onto the second. Hence the kernel of `D(R, I) →+ K₂(R, I)` is the
image of the kernel of `D(B, 0 ⊕ I) →+ K₂'(R, I)`, and the former map is injective exactly when the
kernel of the latter consists of sums of cross symbols.

Maazen and Stienstra proved that the generator map of a split radical pair, such as `(B, 0 ⊕ I)`, is
injective. Keune's theorem, that `D(R, I) →+ K₂(R, I)` is an isomorphism, follows from this
criterion and their theorem. Neither theorem is proved here.

## Main definitions

* `TauCeti.RelativeDennisSteinGroup.toKerFst`: the generator map `D(R ⊕ I, 0 ⊕ I) →+ K₂'(R, I)`.

## Main results

* `TauCeti.RelativeDennisSteinGroup.toIdealAlgebraicK2_ofDouble`: the generator maps of
  `(R ⊕ I, 0 ⊕ I)` and of `(R, I)` are compatible.
* `TauCeti.RelativeDennisSteinGroup.map_toKerFst_cross`: the cross symbols generate the kernel of
  `K₂'(R, I) → K₂(R, I)`.
* `TauCeti.RelativeDennisSteinGroup.ker_toIdealAlgebraicK2`: the kernel of `D(R, I) →+ K₂(R, I)` is
  the image of the kernel of `D(R ⊕ I, 0 ⊕ I) →+ K₂'(R, I)`.
* `TauCeti.RelativeDennisSteinGroup.toIdealAlgebraicK2_injective_iff`: the first generator map is
  injective exactly when the kernel of the second one consists of sums of cross symbols.

## References

* F. Keune, *The relativization of K₂*, J. Algebra 54 (1978), 159–177, Theorem 15.
* H. Maazen, J. Stienstra, *A presentation for K₂ of split radical pairs*, J. Pure Appl. Algebra 10
  (1977), 271–294.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, 5.7 and 5.11.
-/

public section

noncomputable section

open TwoSidedIdeal

namespace TauCeti

namespace RelativeDennisSteinGroup

universe u

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- The generator map `D(R ⊕ I, 0 ⊕ I) →+ K₂(R ⊕ I)` takes values in `K₂'(R, I)`. -/
private theorem toAlgebraicK2_toDennisSteinGroup_mem_kerFst (hI : I ≤ Ring.jacobson R)
    (x : RelativeDennisSteinGroup (RingHom.ker I.toTwoSided.doubleFst)) :
    (DennisSteinGroup.toAlgebraicK2 _ (toDennisSteinGroup
      (I.toTwoSided.ker_doubleFst_le_jacobson (by simpa using hI)) x)).toMul ∈
        idealAlgebraicK2.kerFst I.toTwoSided := by
  rw [idealAlgebraicK2.mem_kerFst_iff, ← ofMul_eq_zero, DennisSteinGroup.map_toAlgebraicK2,
    (DennisSteinGroup.exact_toDennisSteinGroup_map I.toTwoSided.doubleFst_surjective
      _).apply_apply_eq_zero, map_zero]

/-- For `I` in the Jacobson radical of `R`, the **generator map of the split pair**
`(R ⊕ I, 0 ⊕ I)`: the homomorphism `D(R ⊕ I, 0 ⊕ I) →+ K₂'(R, I)`, written additively, that sends
`⟨a, b⟩` to the Dennis–Stein symbol `⟨a, b⟩ ∈ K₂(R ⊕ I)`. -/
def toKerFst (hI : I ≤ Ring.jacobson R) :
    RelativeDennisSteinGroup (RingHom.ker I.toTwoSided.doubleFst) →+
      Additive (idealAlgebraicK2.kerFst I.toTwoSided) :=
  ((((DennisSteinGroup.toAlgebraicK2 _).comp (toDennisSteinGroup
    (I.toTwoSided.ker_doubleFst_le_jacobson (by simpa using hI)))).toMultiplicativeLeft).codRestrict
      _ fun x ↦ toAlgebraicK2_toDennisSteinGroup_mem_kerFst hI x.toAdd).toAdditiveRight

/-- The generator map of the split pair `(R ⊕ I, 0 ⊕ I)` is the map `D(R ⊕ I, 0 ⊕ I) →+ D(R ⊕ I)`
followed by the absolute generator map. -/
theorem ofMul_coe_toKerFst (hI : I ≤ Ring.jacobson R)
    (x : RelativeDennisSteinGroup (RingHom.ker I.toTwoSided.doubleFst)) :
    Additive.ofMul ((toKerFst hI x).toMul : AlgebraicK2 I.toTwoSided.double) =
      DennisSteinGroup.toAlgebraicK2 _ (toDennisSteinGroup
        (I.toTwoSided.ker_doubleFst_le_jacobson (by simpa using hI)) x) :=
  (rfl)

/-- The generator map of the split pair `(R ⊕ I, 0 ⊕ I)` sends `⟨a, b⟩` to the Dennis–Stein symbol
`⟨a, b⟩`, for `a` or `b` in the kernel of the projection, that is, with first coordinate `0` in the
fibre product. -/
@[simp]
theorem toKerFst_symbol (hI : I ≤ Ring.jacobson R) {a b : I.toTwoSided.double}
    (h : (a : R × R).1 = 0 ∨ (b : R × R).1 = 0) :
    toKerFst hI (symbol _ a b) =
      .ofMul ⟨_, idealAlgebraicK2.dennisSteinSymbol_mem_kerFst (.all a b)
        (Ideal.isUnit_one_sub_mul_of_le_jacobson
          (I.toTwoSided.ker_doubleFst_le_jacobson (by simpa using hI)) (by simpa using h))
        (by simpa using h)⟩ := by
  have h' : a ∈ RingHom.ker I.toTwoSided.doubleFst ∨ b ∈ RingHom.ker I.toTwoSided.doubleFst := by
    simpa using h
  have hJ := I.toTwoSided.ker_doubleFst_le_jacobson (by simpa using hI)
  refine Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective ?_))
  rw [ofMul_coe_toKerFst hI, toDennisSteinGroup_symbol hJ h',
    DennisSteinGroup.toAlgebraicK2_symbol (Ideal.isUnit_one_sub_mul_of_le_jacobson hJ h'),
    toMul_ofMul]

/-- **The generator maps of `(R ⊕ I, 0 ⊕ I)` and `(R, I)` are compatible**: the square formed by
`D(R ⊕ I, 0 ⊕ I) →+ D(R, I)`, `K₂'(R, I) → K₂(R, I)` and the two generator maps commutes. -/
theorem toIdealAlgebraicK2_ofDouble (hI : I ≤ Ring.jacobson R)
    (x : RelativeDennisSteinGroup (RingHom.ker I.toTwoSided.doubleFst)) :
    toIdealAlgebraicK2 hI (ofDouble I x) =
      .ofMul (idealAlgebraicK2.ofKerFst I.toTwoSided (toKerFst hI x).toMul) := by
  suffices h : (toIdealAlgebraicK2 hI).comp (ofDouble I) =
      (idealAlgebraicK2.ofKerFst I.toTwoSided).toAdditive.comp (toKerFst hI) from
    DFunLike.congr_fun h x
  refine hom_ext fun a b h ↦ ?_
  have h' : (a : R × R).1 = 0 ∨ (b : R × R).1 = 0 := by simpa using h
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ofDouble_symbol h',
    toIdealAlgebraicK2_symbol hI (doubleSnd_mem_or_doubleSnd_mem h), toKerFst_symbol hI h',
    MonoidHom.toAdditive_apply_apply,
    toMul_ofMul, idealAlgebraicK2.ofKerFst_dennisSteinSymbol]
  simpa only [RingHom.mem_ker] using h

/-- The generator map of the split pair `(R ⊕ I, 0 ⊕ I)` carries the subgroup generated by the cross
symbols onto the kernel of `K₂'(R, I) → K₂(R, I)`. -/
theorem map_toKerFst_cross (hI : I ≤ Ring.jacobson R) :
    (cross I).map (toKerFst hI) =
      (idealAlgebraicK2.ofKerFst I.toTwoSided).ker.toAddSubgroup := by
  refine le_antisymm (AddSubgroup.map_le_iff_le_comap.2 (cross_le_iff.2 fun u v hu hv ↦ ?_)) ?_
  · rw [AddSubgroup.mem_comap, toKerFst_symbol hI (by simp),
      Additive.mem_toAddSubgroup, toMul_ofMul, MonoidHom.mem_ker]
    exact idealAlgebraicK2.ofKerFst_dennisSteinSymbol_doubleInr_doubleInl_eq_one hu hv _ _
  · rw [idealAlgebraicK2.ker_ofKerFst_eq_closure_dennisSteinSymbol, Subgroup.toAddSubgroup_closure,
      AddSubgroup.closure_le]
    rintro z ⟨u, v, hu, hv, hz⟩
    refine ⟨_, symbol_doubleInr_doubleInl_mem_cross hu hv, ?_⟩
    rw [toKerFst_symbol hI (by simp), hz, ofMul_toMul]

/-- **The kernel of the relative generator map.** For an ideal `I` in the Jacobson radical of a
commutative ring `R`, the kernel of `D(R, I) →+ K₂(R, I)` is the image of the kernel of the
generator map `D(R ⊕ I, 0 ⊕ I) →+ K₂'(R, I)` of the split pair `(R ⊕ I, 0 ⊕ I)`. -/
theorem ker_toIdealAlgebraicK2 (hI : I ≤ Ring.jacobson R) :
    (toIdealAlgebraicK2 hI).ker = (toKerFst hI).ker.map (ofDouble I) := by
  refine le_antisymm (fun y hy ↦ ?_) (AddSubgroup.map_le_iff_le_comap.2 fun x hx ↦ ?_)
  · obtain ⟨x, rfl⟩ := ofDouble_surjective y
    -- The image of `x` in `K₂'(R, I)` is that of a sum `c` of cross symbols; take `x - c`.
    have hx : toKerFst hI x ∈ (cross I).map (toKerFst hI) := by
      rw [map_toKerFst_cross, Additive.mem_toAddSubgroup, MonoidHom.mem_ker, ← ofMul_eq_zero,
        ← toIdealAlgebraicK2_ofDouble]
      exact hy
    obtain ⟨c, hc, hcx⟩ := hx
    rw [SetLike.mem_coe, ← ker_ofDouble, AddMonoidHom.mem_ker] at hc
    exact ⟨x - c, by simp [hcx], by rw [map_sub, hc, sub_zero]⟩
  · rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, toIdealAlgebraicK2_ofDouble,
      AddMonoidHom.mem_ker.1 hx, toMul_zero, map_one, ofMul_one]

/-- **Injectivity of the relative generator map, in terms of the split pair `(R ⊕ I, 0 ⊕ I)`.** The
generator map `D(R, I) →+ K₂(R, I)` is injective exactly when the kernel of the generator map
`D(R ⊕ I, 0 ⊕ I) →+ K₂'(R, I)` consists of sums of cross symbols. In particular it is injective if
the latter map is. -/
theorem toIdealAlgebraicK2_injective_iff (hI : I ≤ Ring.jacobson R) :
    Function.Injective (toIdealAlgebraicK2 hI) ↔ (toKerFst hI).ker ≤ cross I := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ker_toIdealAlgebraicK2, AddSubgroup.map_eq_bot_iff,
    ker_ofDouble]

end RelativeDennisSteinGroup

end TauCeti
