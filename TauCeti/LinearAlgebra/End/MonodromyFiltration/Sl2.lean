/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.AssociatedGraded
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Decomposition
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.DirectSum.Shift
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.Morozov

/-!
# Monodromy filtrations and `𝔰𝔩₂`

Let `F` be a monodromy filtration, centred at `c`, of an endomorphism `N` of a module over a ring,
and let `gr = ⨁ a, gr_a` be its associated graded module. The endomorphism `Y` of `gr` induced by
`N` lowers the degree by two, and the weight operator `H` acts on `gr_a` by `a - c`. This file
constructs the raising operator `X`, of degree two, and proves the `𝔰𝔩₂` relations

```text
X Y - Y X = H,   H X - X H = 2 X,   H Y - Y H = -2 Y,
```

so that `gr` becomes a representation of `sl (Fin 2) R` in which the induced `N` is the lowering
operator and the degree, centred at `c`, is the weight (Deligne, *Weil II*, §1.6). This is the
structure that organizes the graded pieces of the monodromy filtration into `𝔰𝔩₂`-strings, as in
the Picard–Lefschetz formula and the weight-monodromy conjecture.

The raising operator is defined on the primitive decomposition
`Module.End.IsMonodromyFiltration.isInternal_map_comap_primitivePart`: on the `N`-string
`u, N u, …, N ^ r u` through a class `u ∈ gr_{c + r}` killed by `N ^ (r + 1)`, it sends `u` to
zero and `N ^ (k + 1) u` to `(k + 1) (r - k) N ^ k u`. These are the values of the raising
operator on an irreducible `𝔰𝔩₂`-module of dimension `r + 1` (Humphreys, §7.2); in characteristic
zero the `𝔰𝔩₂` relations force them (`Module.End.IsMonodromyFiltration.eq_associatedGradedRaise`),
but in positive characteristic they need not (see below). The coefficients are integers, so the
construction and the relations hold over every commutative ring.

The lowering operator `Y`, `Module.End.associatedGradedMap`, with the relation
`H Y - Y H = -2 Y`, is in `TauCeti.LinearAlgebra.End.MonodromyFiltration.AssociatedGraded`, and
the weight operator `H`, `TauCeti.associatedGradedWeight`, is in
`TauCeti.Algebra.Module.Filtration.AssociatedGraded`.

Conversely, let the lowering element `f` of a triple `(h, e, f)` act on a finite-dimensional module
over a field of characteristic zero as `N`. Then `N ^ k` maps the eigenspace of `h` at `k`
isomorphically onto the eigenspace at `-k`, so the monodromy filtration of `N` is the filtration by
the eigenvalues of `h`, `TauCeti.weightFiltration`.

## Main definitions

* `Module.End.IsMonodromyFiltration.gradedPieceRaise`: the raising map `gr_a → gr_{a + 2}`.
* `Module.End.IsMonodromyFiltration.associatedGradedRaise`: the raising operator `X` on
  `⨁ a, gr_a`.
* `Module.End.IsMonodromyFiltration.sl2Hom`: the Lie algebra homomorphism
  `sl (Fin 2) R →ₗ⁅R⁆ Module.End R (⨁ a, gr_a)` sending `E₀₁`, `E₁₀` and `E₀₀ - E₁₁` to `X`, `Y`
  and `H`.

## Main results

* `Module.End.IsMonodromyFiltration.gradedPieceRaise_gradedPiecePowMap_succ` and
  `Module.End.IsMonodromyFiltration.gradedPieceRaise_eq_zero`: the values of `X` along an
  `N`-string.
* `Module.End.IsMonodromyFiltration.associatedGradedRaise_mul_associatedGradedMap_sub_mul` and
  `Module.End.IsMonodromyFiltration.associatedGradedWeight_mul_associatedGradedRaise_sub_mul`: the
  two `𝔰𝔩₂` relations involving `X`.
* `Module.End.IsMonodromyFiltration.isSl2TripleOrZero`: the three relations, as a zero-inclusive
  `𝔰𝔩₂` triple `(H, X, Y)` for the commutator bracket.
* `Module.End.IsMonodromyFiltration.sl2Hom_def`: `sl2Hom` is the homomorphism
  `TauCeti.IsSl2TripleOrZero.toLieHom` of this triple.
* `Module.End.IsMonodromyFiltration.isSl2Triple_iff`: over a field in which `2 ≠ 0`, `(H, X, Y)`
  is an `sl₂` triple in Mathlib's sense, which requires `H ≠ 0`, exactly when `N ≠ 0`.
* `Module.End.IsMonodromyFiltration.eq_associatedGradedRaise` and
  `Module.End.IsMonodromyFiltration.eq_sl2Hom`: in characteristic zero, `X` is the only
  endomorphism satisfying the relations with the given `Y` and `H`, so the `𝔰𝔩₂`-action is the
  only one with lowering operator `Y` and weight operator `H`.
* `TauCeti.IsSl2TripleOrZero.isMonodromyGrading_toEnd_f`: the eigenspaces of the neutral element of
  a triple are a monodromy grading of its lowering operator. For triples of endomorphisms, this is
  `TauCeti.IsSl2TripleOrZero.isMonodromyGrading_eigenspace`.
* `TauCeti.IsSl2TripleOrZero.monodromyFiltration_toEnd_f`: the monodromy filtration of the lowering
  operator of a triple is the weight filtration of its neutral element.
* `TauCeti.exists_isSl2Triple_of_isMonodromyGrading_ad`: for `f ≠ 0` in a finite-dimensional
  Lie algebra over a field of characteristic zero, a monodromy grading of `ad f` centred at `0` with
  `f` in degree `-2` comes with an `sl₂` triple `(h, e, f)` whose neutral element is fixed by the
  Lie algebra endomorphisms that preserve the part of degree `2` and scale `f` by a nonzero scalar.

## Implementation notes

Maps between graded pieces take the equation between their degrees as a hypothesis, as
`Module.End.gradedPiecePowMap` does, so that compositions never need to transport a class along
an equality of degrees. The raising operator on `⨁ a, gr_a` is the shift
`DirectSum.shiftLinearMap` by `2`, and its components are described the same way
(`Module.End.IsMonodromyFiltration.associatedGradedRaise_apply`, like
`Module.End.associatedGradedMap_apply`).

The relations are stated with the ring commutator of `Module.End`, so that they can be used
without a Lie ring structure on the endomorphisms; as in Mathlib, that structure
(`LieRing.ofAssociativeRing`) is a local instance where the homomorphism out of `sl (Fin 2) R` is
built.

Uniqueness of `X` fails in positive characteristic. In characteristic `3`, on the sum of a
Jordan block of length two and a trivial line, both centred at `0`, the map `D` sending the top
`u ∈ gr_1` of the block to the line `gr_0` and killing everything else commutes with `Y` and
satisfies `H D - D H = 2 D`, since `0 - 1 = 2` in characteristic `3`; so `X + D` satisfies the
same relations as `X`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7.2.
-/

public section

open Submodule TauCeti DirectSum

namespace Module.End

variable {R V : Type*}

section Ring

variable [Ring R] [AddCommGroup V] [Module R V] {N : Module.End R V} {F : ℤ → Submodule R V}

namespace IsMonodromyFiltration

variable {c : ℤ} (hF : N.IsMonodromyFiltration c F)

/-- The summand `N ^ k (N ^ r)⁻¹ P_{c - r}` of the primitive decomposition of `gr_a`, for
`p = (r, k)` with `r - 2 k = a - c`. -/
private noncomputable abbrev summand (a : ℤ) (p : {p : ℕ × ℕ // (p.1 : ℤ) - 2 * p.2 = a - c}) :
    Submodule R (GradedPiece F a) :=
  ((N.primitivePart hF.map_le (c - p.val.1)).comap
    (N.gradedPiecePowMap hF.map_le p.val.1 (a := c + p.val.1) (by ring))).map
    (N.gradedPiecePowMap hF.map_le p.val.2 (a := c + p.val.1) (b := a)
      (by have := p.property; omega))

/-- The raising operator of the `𝔰𝔩₂`-action, as a map `gr_a → gr_b` for `b = a + 2`. On the
`N`-string through a class `u ∈ gr_{c + r}` killed by `N ^ (r + 1)`, it sends `N ^ (k + 1) u`
to `(k + 1) (r - k) N ^ k u` and the top `u` of the string to zero
(`Module.End.IsMonodromyFiltration.gradedPieceRaise_gradedPiecePowMap_succ` and
`Module.End.IsMonodromyFiltration.gradedPieceRaise_eq_zero`). It is defined on each summand of
the primitive decomposition `Module.End.IsMonodromyFiltration.isInternal_map_comap_primitivePart`.
-/
noncomputable def gradedPieceRaise {a b : ℤ} (hab : a + 2 = b) :
    GradedPiece F a →ₗ[R] GradedPiece F b :=
  toModule R _ (GradedPiece F b) (fun p => if h : 0 < p.val.2 ∧ p.val.2 ≤ p.val.1 then
      (p.val.2 * (p.val.1 + 1 - p.val.2)) •
        (N.gradedPiecePowMap hF.map_le (p.val.2 - 1) (a := c + p.val.1) (b := b)
          (by have := p.property; omega) ∘ₗ Submodule.subtype _ ∘ₗ
          (Submodule.equivMapOfInjective _
            (hF.gradedPiecePowMap_injective _ (by omega)) _).symm.toLinearMap)
    else (0 : hF.summand a p →ₗ[R] GradedPiece F b)) ∘ₗ
    (LinearEquiv.ofBijective (coeLinearMap (hF.summand a))
      (hF.isInternal_map_comap_primitivePart a)).symm.toLinearMap

/-- The raising operator sends the vector `N ^ (k + 1) u` of the `N`-string through a class
`u ∈ gr_{c + r}` killed by `N ^ (r + 1)` to `(k + 1) (r - k) N ^ k u`, as on an irreducible
`𝔰𝔩₂`-module of dimension `r + 1`. -/
theorem gradedPieceRaise_gradedPiecePowMap_succ {r k : ℕ} {u : GradedPiece F (c + r)}
    (hu : N.gradedPiecePowMap hF.map_le (r + 1) (b := c - r - 2) (by push_cast; ring) u = 0)
    {a b : ℤ} (ha : c + r - 2 * (k + 1 : ℕ) = a) (hab : a + 2 = b) (hb : c + r - 2 * k = b) :
    hF.gradedPieceRaise hab (N.gradedPiecePowMap hF.map_le (k + 1) ha u) =
      ((k + 1) * (r - k)) • N.gradedPiecePowMap hF.map_le k hb u := by
  have hu' := (mem_comap_gradedPiecePowMap_primitivePart_iff hF.map_le r (by ring)).2 hu
  let p : {p : ℕ × ℕ // (p.1 : ℤ) - 2 * p.2 = a - c} := ⟨(r, k + 1), by push_cast; omega⟩
  have hv : N.gradedPiecePowMap hF.map_le (k + 1) ha u ∈ hF.summand a p := ⟨u, hu', rfl⟩
  rw [gradedPieceRaise, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    (hF.isInternal_map_comap_primitivePart a).ofBijective_coeLinearMap_symm_eq_lof hv, toModule_lof]
  by_cases hkr : k + 1 ≤ r
  · rw [dite_eq_left ⟨k.succ_pos, hkr⟩, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (Submodule.coe_equivMapOfInjective_apply _
        (hF.gradedPiecePowMap_injective ha (by omega)) _ ⟨u, hu'⟩).symm),
      Nat.add_sub_add_right r 1 k]
    -- The remaining exponent `k + 1 - 1` is `k` by evaluation.
    rfl
  · rw [dite_eq_right fun h => hkr h.2, LinearMap.zero_apply, show r - k = 0 by omega, mul_zero,
      zero_smul]

/-- The raising operator kills the top `u ∈ gr_{c + r}` of an `N`-string of length `r + 1`. -/
theorem gradedPieceRaise_eq_zero {r : ℕ} {u : GradedPiece F (c + r)}
    (hu : N.gradedPiecePowMap hF.map_le (r + 1) (b := c - r - 2) (by push_cast; ring) u = 0)
    {b : ℤ} (hab : c + r + 2 = b) : hF.gradedPieceRaise hab u = 0 := by
  let p : {p : ℕ × ℕ // (p.1 : ℤ) - 2 * p.2 = c + r - c} := ⟨(r, 0), by simp⟩
  have hv : u ∈ hF.summand (c + r) p :=
    ⟨u, (mem_comap_gradedPiecePowMap_primitivePart_iff hF.map_le r (by ring)).2 hu,
      LinearMap.congr_fun (gradedPiecePowMap_zero hF.map_le) u⟩
  rw [gradedPieceRaise, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    (hF.isInternal_map_comap_primitivePart (c + r)).ofBijective_coeLinearMap_symm_eq_lof hv,
    toModule_lof, dite_eq_right fun h => (lt_irrefl 0 h.1),
    LinearMap.zero_apply]

/-- **The `𝔰𝔩₂` commutation relation `[X, Y] = H` on `gr_a`.** For the raising operator `X` and
the map `Y` induced by `N`, `X Y - Y X` acts on `gr_a` as multiplication by the weight `a - c`.
-/
theorem gradedPieceRaise_comp_gradedPiecePowMap_sub_comp {a b d : ℤ} (hb : b + 2 = a)
    (hd : a + 2 = d) :
    hF.gradedPieceRaise hb ∘ₗ N.gradedPiecePowMap hF.map_le 1 (b := b) (by omega) -
      N.gradedPiecePowMap hF.map_le 1 (a := d) (b := a) (by omega) ∘ₗ hF.gradedPieceRaise hd =
      (a - c) • LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  induction z using (hF.isInternal_map_comap_primitivePart a).induction with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mem p v hv =>
    obtain ⟨⟨r, k⟩, hp⟩ := p
    obtain ⟨u, hu, rfl⟩ := hv
    have hu' := (mem_comap_gradedPiecePowMap_primitivePart_iff hF.map_le r _).1 hu
    dsimp only at hp u hu hu' ⊢
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    rcases k with _ | k
    · -- The top `u` of the string, in degree `a = c + r`: `X Y u = r u` and `X u = 0`.
      obtain rfl : a = c + r := by omega
      rw [gradedPiecePowMap_zero hF.map_le, LinearMap.id_apply, hF.gradedPieceRaise_eq_zero hu' hd,
        map_zero, sub_zero, hF.gradedPieceRaise_gradedPiecePowMap_succ (k := 0) hu' _ hb (by simp)]
      simp
    · -- The vector `w = N ^ (k + 1) u`: `X Y w = (k + 2) (r - k - 1) w` and
      -- `Y X w = (k + 1) (r - k) w`.
      rw [gradedPiecePowMap_apply_gradedPiecePowMap hF.map_le (k := k + 1) (l := 1)
          (m := k + 1 + 1) (a := c + r) (b := a) (d := b) (by omega) _ _ (by push_cast; omega),
        hF.gradedPieceRaise_gradedPiecePowMap_succ (k := k + 1) hu' _ hb (by push_cast; omega),
        hF.gradedPieceRaise_gradedPiecePowMap_succ (k := k) hu' _ hd (by omega),
        map_nsmul, gradedPiecePowMap_apply_gradedPiecePowMap hF.map_le (k := k) (l := 1)
          (m := k + 1) (a := c + r) (b := d) (d := a) (by omega) _ _ (by push_cast; omega)]
      by_cases hkr : k + 1 ≤ r
      · rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul]
        congr 1
        push_cast [Nat.cast_sub hkr, Nat.cast_sub (by omega : k ≤ r)] at hp ⊢
        linear_combination hp
      · -- The string is shorter than `k + 2`, so `w = N ^ (k - r) (N ^ (r + 1) u) = 0`.
        have hw : N.gradedPiecePowMap hF.map_le (k + 1) (a := c + r) (b := a) (by push_cast; omega)
            u = 0 := by
          rw [← gradedPiecePowMap_apply_gradedPiecePowMap hF.map_le (k := r + 1) (l := k - r)
            (m := k + 1) (a := c + r) (b := c - r - 2) (d := a) (by omega) (by push_cast; ring)
            (by rw [Nat.cast_sub (by omega)]; omega), hu', map_zero]
        simp only [hw, smul_zero, sub_zero]

section AssociatedGraded

/-- The raising operator of the `𝔰𝔩₂`-action on the associated graded module `⨁ a, gr_a` of a
monodromy filtration: it sends `gr_a` to `gr_{a + 2}` by
`Module.End.IsMonodromyFiltration.gradedPieceRaise`. -/
noncomputable def associatedGradedRaise : Module.End R (⨁ a, GradedPiece F a) :=
  shiftLinearMap 2 fun _ => hF.gradedPieceRaise rfl

/-- The raising operator sends the summand `gr_a` to `gr_{a + 2}`. -/
@[simp]
theorem associatedGradedRaise_lof (a : ℤ) (z : GradedPiece F a) :
    hF.associatedGradedRaise (lof R ℤ (fun b => GradedPiece F b) a z) =
      lof R ℤ (fun b => GradedPiece F b) (a + 2) (hF.gradedPieceRaise rfl z) :=
  shiftLinearMap_lof 2 _ a z

/-- The component in degree `b` of the raising operator is the raising map applied to the
component in degree `a = b - 2`. -/
theorem associatedGradedRaise_apply (g : ⨁ a, GradedPiece F a) {a b : ℤ} (hab : a + 2 = b) :
    hF.associatedGradedRaise g b = hF.gradedPieceRaise hab (g a) := by
  subst hab
  exact shiftLinearMap_apply_add 2 _ g a

/-- **The `𝔰𝔩₂` relation `[X, Y] = H` on the associated graded.** The commutator of the raising
operator and the endomorphism induced by `N` is the weight operator. -/
theorem associatedGradedRaise_mul_associatedGradedMap_sub_mul :
    hF.associatedGradedRaise * N.associatedGradedMap hF.map_le -
      N.associatedGradedMap hF.map_le * hF.associatedGradedRaise = associatedGradedWeight F c := by
  refine LinearMap.ext fun g => DirectSum.ext fun a => ?_
  rw [LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, DirectSum.sub_apply,
    hF.associatedGradedRaise_apply _ (a := a - 2) (by ring),
    N.associatedGradedMap_apply hF.map_le _ (a := a) (b := a - 2) (by ring),
    N.associatedGradedMap_apply hF.map_le _ (a := a + 2) (b := a) (by ring),
    hF.associatedGradedRaise_apply _ (a := a) rfl, associatedGradedWeight_apply]
  exact LinearMap.congr_fun (hF.gradedPieceRaise_comp_gradedPiecePowMap_sub_comp (by ring) rfl) _

/-- **The `𝔰𝔩₂` relation `[H, X] = 2 X` on the associated graded**: the raising operator raises
the weight by two. -/
theorem associatedGradedWeight_mul_associatedGradedRaise_sub_mul :
    associatedGradedWeight F c * hF.associatedGradedRaise -
      hF.associatedGradedRaise * associatedGradedWeight F c = 2 • hF.associatedGradedRaise := by
  refine DirectSum.linearMap_ext R fun a => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    _root_.mul_apply_eq_comp, associatedGradedRaise_lof, associatedGradedWeight_lof, map_zsmul]
  module

end AssociatedGraded

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The `𝔰𝔩₂` relations on the associated graded.** For the commutator bracket of `Module.End`,
the weight operator, the raising operator and the endomorphism induced by `N` form a
zero-inclusive `𝔰𝔩₂` triple. -/
theorem isSl2TripleOrZero :
    IsSl2TripleOrZero (associatedGradedWeight F c) hF.associatedGradedRaise
      (N.associatedGradedMap hF.map_le) where
  lie_e_f := hF.associatedGradedRaise_mul_associatedGradedMap_sub_mul
  lie_h_e_nsmul := hF.associatedGradedWeight_mul_associatedGradedRaise_sub_mul
  lie_h_f_nsmul := associatedGradedWeight_mul_associatedGradedMap_sub_mul hF.map_le c

end Lie

end IsMonodromyFiltration

end Ring

section CommRing

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable [CommRing R] [AddCommGroup V] [Module R V] {N : Module.End R V} {F : ℤ → Submodule R V}
  {c : ℤ} (hF : N.IsMonodromyFiltration c F)

namespace IsMonodromyFiltration

/-- **The `𝔰𝔩₂`-action on the associated graded of a monodromy filtration** (Deligne,
*Weil II*, §1.6). The Lie algebra homomorphism from `sl (Fin 2) R` to the endomorphisms
of `⨁ a, gr_a` sending the raising element `E₀₁` to the raising operator
`Module.End.IsMonodromyFiltration.associatedGradedRaise`, the lowering element `E₁₀` to the
endomorphism `Module.End.associatedGradedMap` induced by `N`, and `E₀₀ - E₁₁` to the weight
operator `TauCeti.associatedGradedWeight F c`, which acts on `gr_a` by `a - c`. It is the
homomorphism `TauCeti.IsSl2TripleOrZero.toLieHom` of the triple
`Module.End.IsMonodromyFiltration.isSl2TripleOrZero`, whose values on the standard basis are
computed by `TauCeti.IsSl2TripleOrZero.toLieHom_single_zero_one`,
`TauCeti.IsSl2TripleOrZero.toLieHom_single_one_zero` and
`TauCeti.IsSl2TripleOrZero.toLieHom_singleSubSingle`. -/
noncomputable def sl2Hom :
    SpecialLinear.sl (Fin 2) R →ₗ⁅R⁆ Module.End R (⨁ a, GradedPiece F a) :=
  hF.isSl2TripleOrZero.toLieHom R

/-- The `𝔰𝔩₂`-action is the homomorphism `TauCeti.IsSl2TripleOrZero.toLieHom` of the triple
`Module.End.IsMonodromyFiltration.isSl2TripleOrZero`, so that its values are computed by the
evaluation lemmas of `TauCeti.IsSl2TripleOrZero.toLieHom`. -/
theorem sl2Hom_def : hF.sl2Hom = hF.isSl2TripleOrZero.toLieHom R :=
  (rfl)

end IsMonodromyFiltration

end CommRing

section Field

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [AddCommGroup V] [Module K V] {N : Module.End K V}
  {F : ℤ → Submodule K V} {c : ℤ} (hF : N.IsMonodromyFiltration c F)

namespace IsMonodromyFiltration

/-- **The weight, raising and lowering operators form an `𝔰𝔩₂`-triple exactly when `N ≠ 0`**, over
a field in which `2 ≠ 0`. Mathlib's `IsSl2Triple` asks for a nonzero weight operator; for `N = 0`
the action is trivial and the weight operator vanishes. In characteristic `2` the statement fails:
a Jordan block of length three has weights `2, 0, -2`, all zero. -/
theorem isSl2Triple_iff [NeZero (2 : K)] :
    IsSl2Triple (associatedGradedWeight F c) hF.associatedGradedRaise
      (N.associatedGradedMap hF.map_le) ↔ N ≠ 0 := by
  constructor
  · intro t hN
    exact t.f_ne_zero ((hF.associatedGradedMap_eq_zero_iff).2 hN)
  · intro hN
    refine hF.isSl2TripleOrZero.isSl2Triple fun hW => hN ((hF.associatedGradedMap_eq_zero_iff).1 ?_)
    -- If the weight operator vanishes, then `0 = ⁅0, Y⁆ = -2Y`, so `Y = 0` as `2 ≠ 0`.
    simpa [hW, NeZero.ne (2 : K)] using (hF.isSl2TripleOrZero.lie_lie_smul_f K).symm

/-- In characteristic zero, an endomorphism `D` of the associated graded which commutes with `Y`
and raises the weight by two kills the top `u ∈ gr_{c + r}` of each `N`-string. -/
private theorem apply_lof_eq_zero_of_commute [CharZero K] {D : Module.End K (⨁ a, GradedPiece F a)}
    (hDY : Commute D (N.associatedGradedMap hF.map_le))
    (hWD : associatedGradedWeight F c * D - D * associatedGradedWeight F c = 2 • D) {r : ℕ}
    {u : GradedPiece F (c + r)}
    (hu : N.gradedPiecePowMap hF.map_le (r + 1) (b := c - r - 2) (by push_cast; ring) u = 0) :
    D (lof K ℤ (fun b => GradedPiece F b) (c + r) u) = 0 := by
  set w := D (lof K ℤ (fun b => GradedPiece F b) (c + r) u) with hw_def
  -- In characteristic zero, `w` lies in `gr_{c + r + 2}`: its other components vanish.
  have hcomp : ∀ b, b ≠ c + r + 2 → w b = 0 := by
    intro b hb
    have h := LinearMap.congr_fun hWD (lof K ℤ (fun b => GradedPiece F b) (c + r) u)
    rw [LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
      associatedGradedWeight_lof, map_zsmul, map_zsmul, two_nsmul, LinearMap.add_apply,
      ← hw_def] at h
    have h' := congrArg (DirectSum.component K ℤ (fun b => GradedPiece F b) b) h
    simp only [map_sub, map_add, map_zsmul, ← DirectSum.apply_eq_component,
      associatedGradedWeight_apply] at h'
    have h0 : ((b - c - (c + r - c) - 2 : ℤ) : K) • w b = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      linear_combination (norm := module) h'
    exact (smul_eq_zero.1 h0).resolve_left (Int.cast_ne_zero.2 (by omega))
  have hw : w = lof K ℤ (fun b => GradedPiece F b) (c + r + 2) (w (c + r + 2)) := by
    refine DirectSum.ext fun b => ?_
    by_cases hb : b = c + r + 2
    · subst hb
      rw [lof_apply]
    · rw [hcomp b hb, lof_eq_of, of_eq_of_ne _ _ _ hb]
  -- `N ^ (r + 1)` kills `w`, and is injective on `gr_{c + r + 2}`.
  have hY : (N.associatedGradedMap hF.map_le ^ (r + 1)) w = 0 := by
    rw [hw_def, ← _root_.mul_apply_eq_comp, ← (hDY.pow_right (r + 1)).eq, _root_.mul_apply_eq_comp,
      associatedGradedMap_pow_lof hF.map_le (r + 1) (b := c - r - 2) (by push_cast; ring), hu,
      map_zero, map_zero]
  rw [hw, associatedGradedMap_pow_lof hF.map_le (r + 1) (b := c - r) (by push_cast; ring),
    lof_eq_of, ← (of _ (c - r)).map_zero, (of_injective (c - r)).eq_iff,
    ← map_zero (N.gradedPiecePowMap hF.map_le (r + 1) (a := c + r + 2) (b := c - r)
      (by push_cast; ring))] at hY
  rw [hw, hF.gradedPiecePowMap_injective _ (by push_cast; omega) hY, map_zero]

/-- **Uniqueness of the raising operator.** Over a field of
characteristic zero, an endomorphism `X'` of the associated graded obeying the `𝔰𝔩₂` relations
`[X', Y] = H` and `[H, X'] = 2 X'` with the endomorphism `Y` induced by `N` and the weight
operator `H` is the raising operator. -/
theorem eq_associatedGradedRaise [CharZero K] {X' : Module.End K (⨁ a, GradedPiece F a)}
    (h₁ : X' * N.associatedGradedMap hF.map_le - N.associatedGradedMap hF.map_le * X' =
      associatedGradedWeight F c)
    (h₂ : associatedGradedWeight F c * X' - X' * associatedGradedWeight F c = 2 • X') :
    X' = hF.associatedGradedRaise := by
  rw [← sub_eq_zero]
  set D := X' - hF.associatedGradedRaise with hD
  have hDY : Commute D (N.associatedGradedMap hF.map_le) := LinearMap.ext fun g => by
    have := LinearMap.congr_fun
      (h₁.trans hF.associatedGradedRaise_mul_associatedGradedMap_sub_mul.symm) g
    simp only [LinearMap.sub_apply, _root_.mul_apply_eq_comp, map_sub, hD] at this ⊢
    exact sub_eq_sub_iff_sub_eq_sub.1 this
  have hWD : associatedGradedWeight F c * D - D * associatedGradedWeight F c = 2 • D :=
    LinearMap.ext fun g => by
      have h := LinearMap.congr_fun h₂ g
      have h' := LinearMap.congr_fun hF.associatedGradedWeight_mul_associatedGradedRaise_sub_mul g
      simp only [LinearMap.sub_apply, _root_.mul_apply_eq_comp, map_sub, LinearMap.smul_apply,
        hD] at h h' ⊢
      rw [smul_sub, ← h, ← h']
      abel
  -- `D` kills the summands `N ^ k (N ^ r)⁻¹ P_{c - r}` of the primitive decomposition.
  refine DirectSum.linearMap_ext K fun a => LinearMap.ext fun z => ?_
  rw [LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply]
  induction z using (hF.isInternal_map_comap_primitivePart a).induction with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mem p v hv =>
    obtain ⟨⟨r, k⟩, hp⟩ := p
    obtain ⟨u, hu, rfl⟩ := hv
    dsimp only at hp u hu ⊢
    rw [← associatedGradedMap_pow_lof hF.map_le k _ u, ← _root_.mul_apply_eq_comp,
      (hDY.pow_right k).eq, _root_.mul_apply_eq_comp,
      apply_lof_eq_zero_of_commute hF hDY hWD
        ((mem_comap_gradedPiecePowMap_primitivePart_iff hF.map_le r _).1 hu), map_zero]

/-- **Uniqueness of the `𝔰𝔩₂`-action.** Over a field of
characteristic zero, a Lie algebra homomorphism `sl (Fin 2) K → End (⨁ a, gr_a)` sending the
lowering element `E₁₀` to the endomorphism induced by `N` and `E₀₀ - E₁₁` to the weight operator
is `Module.End.IsMonodromyFiltration.sl2Hom`. -/
theorem eq_sl2Hom [CharZero K]
    (ρ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K (⨁ a, GradedPiece F a))
    (hf : ρ (SpecialLinear.single 1 0 one_ne_zero 1) = N.associatedGradedMap hF.map_le)
    (hh : ρ (SpecialLinear.singleSubSingle 0 1 1) = associatedGradedWeight F c) :
    ρ = hF.sl2Hom := by
  rw [sl2Hom_def]
  refine lieHom_ext_slFinTwo ?_ (by rw [hf, IsSl2TripleOrZero.toLieHom_single_one_zero])
  rw [IsSl2TripleOrZero.toLieHom_single_zero_one]
  refine hF.eq_associatedGradedRaise ?_ ?_
  · have := ρ.map_lie (SpecialLinear.single 0 1 zero_ne_one 1)
      (SpecialLinear.single 1 0 one_ne_zero 1)
    rw [lie_single_single_eq_singleSubSingle, hf, hh] at this
    exact this.symm
  · have := ρ.map_lie (SpecialLinear.singleSubSingle 0 1 1)
      (SpecialLinear.single 0 1 zero_ne_one 1)
    rw [lie_singleSubSingle_single, map_smul, two_smul, ← two_nsmul, hh] at this
    exact this.symm

end IsMonodromyFiltration

end Field

end Module.End

namespace TauCeti.IsSl2TripleOrZero

open Module LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L}

/-- If the lowering element `f` of a zero-inclusive `𝔰𝔩₂` triple acts on `M` as `N`, then the
eigenspaces of the neutral element `h` at the integers are a monodromy grading of `N` centred at
`0`. -/
theorem isMonodromyGrading_toEnd_f (t : IsSl2TripleOrZero h e f) :
    (toEnd K L M f).IsMonodromyGrading 0
      fun j : ℤ ↦ (toEnd K L M h).eigenspace (j : K) := by
  have hbij (j : ℕ) := t.bijOn_toEnd_f_pow_eigenspace (K := K) (M := M) j
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((toEnd K L M h).eigenspaces_iSupIndep.comp Int.cast_injective)
    t.iSup_eigenspace_toEnd_intCast_eq_top, fun k ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using t.lie_mem_eigenspace_sub_two hx
  · rw [← SetLike.coe_subset_coe, Submodule.map_coe]
    simpa using (hbij j).image_eq.ge
  · rw [Submodule.disjoint_def]
    intro x hx hx0
    exact (hbij j).injOn (by simpa using hx) (zero_mem _) (by simpa using hx0)

/-- For a zero-inclusive `𝔰𝔩₂` triple `(h, e, f)` of endomorphisms, the eigenspaces of `h` at the
integers are a monodromy grading of `f` centred at `0`. -/
theorem isMonodromyGrading_eigenspace {h e f : Module.End K M} (t : IsSl2TripleOrZero h e f) :
    f.IsMonodromyGrading 0 fun j : ℤ ↦ h.eigenspace (j : K) := by
  simpa only [LieModule.toEnd_module_end, LieHom.id_apply] using
    t.isMonodromyGrading_toEnd_f (K := K) (M := M)

/-- **The monodromy filtration is the weight filtration.** If the lowering element `f` of a
zero-inclusive `𝔰𝔩₂` triple acts on `M` as `N`, then the step `a` of the monodromy filtration of `N`
is the sum of the eigenspaces of the neutral element `h` at the integers `j ≤ a`. -/
theorem monodromyFiltration_toEnd_f (t : IsSl2TripleOrZero h e f) :
    (toEnd K L M f).monodromyFiltration = weightFiltration K h M := by
  funext a
  rw [t.isMonodromyGrading_toEnd_f.monodromyFiltration_eq_biSup_le, zero_add, weightFiltration_def]

end TauCeti.IsSl2TripleOrZero

namespace TauCeti

open _root_.LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  {f : L} {G : ℤ → Submodule K L}

/-- **An `sl₂` triple from a monodromy grading of `ad f`.** Let `f ≠ 0` have degree `-2` for a
monodromy grading `G` of `ad f` centred at `0`. Then `f` is the lowering element of an `sl₂` triple
`(h, e, f)` such that every Lie algebra endomorphism that preserves `G 2` and scales `f` by a
nonzero scalar fixes `h`. The grading `G` is not assumed to be compatible with the bracket. -/
theorem exists_isSl2Triple_of_isMonodromyGrading_ad [Module.Finite K L]
    (hG : (ad K L f).IsMonodromyGrading 0 G) (hf : f ∈ G (-2)) (hf0 : f ≠ 0) :
    ∃ h e : L, IsSl2Triple h e f ∧ ∀ (σ : L →ₗ⁅K⁆ L) (c : K), c ≠ 0 → σ f = c • f →
      (∀ x ∈ G 2, σ x ∈ G 2) → σ h = h := by
  -- `(ad f)²` maps `G 2` isomorphically onto `G (-2)`, so `⁅f, ⁅f, e₀⁆⁆ = f` for a unique `e₀` of
  -- degree `2`. The neutral element will be `h = 2 ⁅f, e₀⁆`.
  obtain ⟨e₀, he₀, hfe⟩ := hG.le_map_pow 2 (by simpa using hf)
  have hinj {x : L} (hx : x ∈ G 2) (h : ⁅f, ⁅f, x⁆⁆ = 0) : x = 0 :=
    hG.eq_zero_of_pow_apply_eq_zero (r := 2) le_rfl (by simpa using hx) (by simpa [pow_two] using h)
  replace he₀ : e₀ ∈ G 2 := by simpa using he₀
  replace hfe : ⁅f, ⁅f, e₀⁆⁆ = f := by simpa [pow_two] using hfe
  have hh : ⁅(2 : ℕ) • ⁅f, e₀⁆, f⁆ = -(2 • f) := by
    rw [nsmul_lie, ← lie_skew, hfe, smul_neg]
  have hh0 : -(2 • ⁅f, e₀⁆) ≠ 0 := fun h0 ↦ hf0 <| by
    rw [neg_eq_zero.1 h0, zero_lie, zero_eq_neg, ← ofNat_smul_eq_nsmul K] at hh
    exact (smul_eq_zero.1 hh).resolve_left two_ne_zero
  -- Morozov's lemma completes `f` and `-2 ⁅f, e₀⁆` to a triple.
  obtain ⟨e, t, -⟩ := existsUnique_isSl2Triple_of_isNilpotent_ad (K := K)
    hG.isMonodromyFiltration.isNilpotent (by rw [neg_lie, hh, neg_neg]) ⟨-(2 • e₀), by simp⟩ hh0
  refine ⟨_, e, by simpa using t.symm, fun σ c hc hσf hσ ↦ ?_⟩
  -- `c • σ e₀` and `e₀` lie in `G 2` and have the same image under `(ad f)²`.
  have key : c • σ e₀ - e₀ = 0 := hinj (sub_mem (Submodule.smul_mem _ _ (hσ _ he₀)) he₀) <| by
    have h := congrArg σ hfe
    rw [LieHom.map_lie, LieHom.map_lie, hσf, smul_lie, smul_lie, lie_smul] at h
    simp only [lie_sub, lie_smul, hfe]
    exact sub_eq_zero.2 (smul_right_injective _ hc (by simpa using h))
  rw [map_nsmul, LieHom.map_lie, hσf, smul_lie, ← lie_smul, sub_eq_zero.1 key]

end TauCeti
