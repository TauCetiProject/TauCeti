/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Decomposition
import TauCeti.Algebra.DirectSum.Internal

/-!
# The `𝔰𝔩₂`-action on the associated graded of a monodromy filtration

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
zero and `N ^ (k + 1) u` to `(k + 1) (r - k) N ^ k u`. These are the values that the `𝔰𝔩₂`
relations force on a string of length `r + 1`, as for the irreducible `𝔰𝔩₂`-modules (Humphreys,
§7.2). The coefficients are integers, so the construction and the relations hold over every
commutative ring.

## Main definitions

* `Module.End.associatedGradedMap`: the endomorphism `Y` of `⨁ a, gr_a` induced by an
  endomorphism `N` lowering a filtration by two steps.
* `TauCeti.associatedGradedWeight`: the weight operator `H`, acting on `gr_a` by `a - c`.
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
* `Module.End.IsMonodromyFiltration.associatedGradedRaise_mul_associatedGradedMap_sub_mul`,
  `Module.End.IsMonodromyFiltration.associatedGradedWeight_mul_associatedGradedRaise_sub_mul` and
  `Module.End.IsMonodromyFiltration.associatedGradedWeight_mul_associatedGradedMap_sub_mul`: the
  three `𝔰𝔩₂` relations.
* `Module.End.IsMonodromyFiltration.associatedGradedMap_eq_zero_iff`: the induced `Y` vanishes
  only when `N` does.
* `Module.End.IsMonodromyFiltration.isSl2Triple_iff`: over a field in which `2 ≠ 0`, `(H, X, Y)`
  is an `sl₂` triple in Mathlib's sense, which requires `H ≠ 0`, exactly when `N ≠ 0`.
* `Module.End.IsMonodromyFiltration.eq_associatedGradedRaise` and
  `Module.End.IsMonodromyFiltration.eq_sl2Hom`: in characteristic zero, `X` is the only
  endomorphism satisfying the relations with the given `Y` and `H`, so the `𝔰𝔩₂`-action is the
  only one with lowering operator `Y` and weight operator `H`.

## Implementation notes

Maps between graded pieces take the equation between their degrees as a hypothesis, as
`Module.End.gradedPiecePowMap` does, so that compositions never need to transport a class along
an equality of degrees. The components of the operators on `⨁ a, gr_a` are described the same way
(`Module.End.associatedGradedMap_apply`,
`Module.End.IsMonodromyFiltration.associatedGradedRaise_apply`).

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

namespace TauCeti

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- The weight operator on the associated graded module `⨁ a, gr_a` of a filtration `F`,
relative to a centre `c`: it acts on `gr_a` as multiplication by the weight `a - c`. -/
noncomputable def associatedGradedWeight (F : ℤ → Submodule R V) (c : ℤ) :
    Module.End R (⨁ a, GradedPiece F a) :=
  lmap fun a => (a - c) • LinearMap.id

variable {F : ℤ → Submodule R V} {c : ℤ}

/-- The weight operator multiplies the component in degree `a` by `a - c`. -/
@[simp]
theorem associatedGradedWeight_apply (g : ⨁ a, GradedPiece F a) (a : ℤ) :
    associatedGradedWeight F c g a = (a - c) • g a :=
  (rfl)

/-- The weight operator acts on the summand `gr_a` as multiplication by `a - c`. -/
@[simp]
theorem associatedGradedWeight_lof (a : ℤ) (z : GradedPiece F a) :
    associatedGradedWeight F c (lof R ℤ (fun b => GradedPiece F b) a z) =
      lof R ℤ (fun b => GradedPiece F b) a ((a - c) • z) := by
  rw [associatedGradedWeight, lmap_lof, LinearMap.smul_apply, LinearMap.id_apply]

end TauCeti

namespace Module.End

variable {R V : Type*}

section Ring

variable [Ring R] [AddCommGroup V] [Module R V] {N : Module.End R V} {F : ℤ → Submodule R V}

/-- The composite of the maps induced by `N ^ k` and `N ^ l` on graded pieces is the map induced
by `N ^ m`, for `m = l + k`. -/
private theorem gradedPiecePowMap_apply_gradedPiecePowMap (hF : ∀ a, (F a).map N ≤ F (a - 2))
    {k l m : ℕ} (hm : l + k = m) {a b d : ℤ} (hab : a - 2 * k = b) (hbd : b - 2 * l = d)
    (had : a - 2 * m = d) (z : GradedPiece F a) :
    N.gradedPiecePowMap hF l hbd (N.gradedPiecePowMap hF k hab z) =
      N.gradedPiecePowMap hF m had z := by
  subst hm
  rw [← LinearMap.comp_apply, gradedPiecePowMap_comp]

section AssociatedGraded

variable (N) in
/-- The endomorphism of the associated graded module `⨁ a, gr_a` of a filtration `F` induced by
an endomorphism `N` lowering `F` by two steps: it sends `gr_a` to `gr_{a - 2}` by
`Module.End.gradedPieceMap`. -/
noncomputable def associatedGradedMap (hF : ∀ a, (F a).map N ≤ F (a - 2)) :
    Module.End R (⨁ a, GradedPiece F a) :=
  toModule R ℤ _ fun a => lof R ℤ (fun b => GradedPiece F b) (a - 2) ∘ₗ N.gradedPieceMap hF a

variable (hF : ∀ a, (F a).map N ≤ F (a - 2))

/-- The induced endomorphism of the associated graded sends the summand `gr_a` to `gr_{a - 2}`
by `Module.End.gradedPieceMap`. -/
@[simp]
theorem associatedGradedMap_lof (a : ℤ) (z : GradedPiece F a) :
    N.associatedGradedMap hF (lof R ℤ (fun b => GradedPiece F b) a z) =
      lof R ℤ (fun b => GradedPiece F b) (a - 2) (N.gradedPieceMap hF a z) :=
  toModule_lof R a z

/-- The component in degree `b` of the induced endomorphism of the associated graded is the map
induced by `N` on the component in degree `a = b + 2`. -/
theorem associatedGradedMap_apply (g : ⨁ a, GradedPiece F a) {a b : ℤ} (hab : a - 2 * 1 = b) :
    N.associatedGradedMap hF g b = N.gradedPiecePowMap hF 1 hab (g a) := by
  induction g using DirectSum.induction_on generalizing a b with
  | zero => simp
  | of i z =>
    rw [← lof_eq_of R, associatedGradedMap_lof]
    by_cases h : i = a
    · subst h
      obtain rfl : b = i - 2 := by omega
      rw [lof_apply, lof_apply, gradedPiecePowMap_one]
    · rw [lof_eq_of, lof_eq_of, of_eq_of_ne _ _ _ (by omega), of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero]
  | add g g' hg hg' =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hg hab, hg' hab, map_add]

/-- The powers of the endomorphism of the associated graded induced by `N` are induced by the
powers of `N`: `Y ^ k` sends the summand `gr_a` to `gr_{a - 2 k}` by
`Module.End.gradedPiecePowMap`. -/
theorem associatedGradedMap_pow_lof (k : ℕ) {a b : ℤ} (hab : a - 2 * k = b) (z : GradedPiece F a) :
    (N.associatedGradedMap hF ^ k) (lof R ℤ (fun b => GradedPiece F b) a z) =
      lof R ℤ (fun b => GradedPiece F b) b (N.gradedPiecePowMap hF k hab z) := by
  induction k generalizing b with
  | zero =>
    obtain rfl : b = a := by simpa using hab.symm
    rw [pow_zero, _root_.one_apply_eq_self, gradedPiecePowMap_zero, LinearMap.id_apply]
  | succ k ih =>
    obtain rfl : b = a - 2 * k - 2 := by push_cast at hab; omega
    rw [pow_succ', _root_.mul_apply_eq_comp, ih rfl, associatedGradedMap_lof,
      ← gradedPiecePowMap_one hF,
      gradedPiecePowMap_apply_gradedPiecePowMap hF (add_comm 1 k) _ _ hab]

end AssociatedGraded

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

/-- A class `u ∈ gr_{c + r}` killed by `N ^ (r + 1)` lies in the preimage of the primitive part
`P_{c - r}` under `N ^ r`. -/
private theorem mem_comap_primitivePart_iff {r : ℕ} {u : GradedPiece F (c + r)} :
    u ∈ (N.primitivePart hF.map_le (c - r)).comap
      (N.gradedPiecePowMap hF.map_le r (a := c + r) (b := c - r) (by ring)) ↔
    N.gradedPiecePowMap hF.map_le (r + 1) (b := c - r - 2) (by push_cast; ring) u = 0 := by
  rw [comap_gradedPiecePowMap_primitivePart]
  exact LinearMap.mem_ker

/-- The raising operator sends the vector `N ^ (k + 1) u` of the `N`-string through a class
`u ∈ gr_{c + r}` killed by `N ^ (r + 1)` to `(k + 1) (r - k) N ^ k u`. These are the values that
the `𝔰𝔩₂` relations force on a string of length `r + 1`. -/
theorem gradedPieceRaise_gradedPiecePowMap_succ {r k : ℕ} {u : GradedPiece F (c + r)}
    (hu : N.gradedPiecePowMap hF.map_le (r + 1) (b := c - r - 2) (by push_cast; ring) u = 0)
    {a b : ℤ} (ha : c + r - 2 * (k + 1 : ℕ) = a) (hab : a + 2 = b) (hb : c + r - 2 * k = b) :
    hF.gradedPieceRaise hab (N.gradedPiecePowMap hF.map_le (k + 1) ha u) =
      ((k + 1) * (r - k)) • N.gradedPiecePowMap hF.map_le k hb u := by
  have hu' := hF.mem_comap_primitivePart_iff.2 hu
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
  have hv : u ∈ hF.summand (c + r) p := ⟨u, hF.mem_comap_primitivePart_iff.2 hu,
    LinearMap.congr_fun (gradedPiecePowMap_zero hF.map_le) u⟩
  rw [gradedPieceRaise, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    (hF.isInternal_map_comap_primitivePart (c + r)).ofBijective_coeLinearMap_symm_eq_lof hv,
    toModule_lof, dite_eq_right fun h => (lt_irrefl 0 h.1),
    LinearMap.zero_apply]

/-- **The `𝔰𝔩₂` commutation relation `[X, Y] = H` on `gr_a`.** For the raising operator `X` and
the map `Y` induced by `N`, `X Y - Y X` acts on `gr_a` as multiplication by the weight `a - c`.
-/
theorem gradedPieceRaise_comp_sub_comp_gradedPieceRaise {a b d : ℤ} (hb : b + 2 = a)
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
    have hu' := hF.mem_comap_primitivePart_iff.1 hu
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
  toModule R ℤ _ fun a => lof R ℤ (fun b => GradedPiece F b) (a + 2) ∘ₗ hF.gradedPieceRaise rfl

/-- The raising operator sends the summand `gr_a` to `gr_{a + 2}`. -/
@[simp]
theorem associatedGradedRaise_lof (a : ℤ) (z : GradedPiece F a) :
    hF.associatedGradedRaise (lof R ℤ (fun b => GradedPiece F b) a z) =
      lof R ℤ (fun b => GradedPiece F b) (a + 2) (hF.gradedPieceRaise rfl z) :=
  toModule_lof R a z

/-- The component in degree `b` of the raising operator is the raising map applied to the
component in degree `a = b - 2`. -/
theorem associatedGradedRaise_apply (g : ⨁ a, GradedPiece F a) {a b : ℤ} (hab : a + 2 = b) :
    hF.associatedGradedRaise g b = hF.gradedPieceRaise hab (g a) := by
  induction g using DirectSum.induction_on generalizing a b with
  | zero => simp
  | of i z =>
    rw [← lof_eq_of R, associatedGradedRaise_lof]
    by_cases h : i = a
    · subst h hab
      rw [lof_apply, lof_apply]
    · rw [lof_eq_of, lof_eq_of, of_eq_of_ne _ _ _ (by omega), of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero]
  | add g g' hg hg' =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hg hab, hg' hab, map_add]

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
  exact LinearMap.congr_fun (hF.gradedPieceRaise_comp_sub_comp_gradedPieceRaise (by ring) rfl) _

/-- **The `𝔰𝔩₂` relation `[H, X] = 2 X` on the associated graded**: the raising operator raises
the weight by two. -/
theorem associatedGradedWeight_mul_associatedGradedRaise_sub_mul :
    associatedGradedWeight F c * hF.associatedGradedRaise -
      hF.associatedGradedRaise * associatedGradedWeight F c = 2 • hF.associatedGradedRaise := by
  refine LinearMap.ext fun g => DirectSum.ext fun b => ?_
  rw [LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, DirectSum.sub_apply,
    associatedGradedWeight_apply, hF.associatedGradedRaise_apply _ (a := b - 2) (by ring),
    hF.associatedGradedRaise_apply _ (a := b - 2) (by ring), associatedGradedWeight_apply,
    map_zsmul, ← sub_smul, LinearMap.smul_apply, show b - c - (b - 2 - c) = 2 by ring,
    ← hF.associatedGradedRaise_apply _ (by ring)]
  simp [two_smul]

/-- **The `𝔰𝔩₂` relation `[H, Y] = -2 Y` on the associated graded**: the endomorphism induced by
`N` lowers the weight by two. -/
theorem associatedGradedWeight_mul_associatedGradedMap_sub_mul :
    associatedGradedWeight F c * N.associatedGradedMap hF.map_le -
      N.associatedGradedMap hF.map_le * associatedGradedWeight F c =
        -(2 • N.associatedGradedMap hF.map_le) := by
  refine DirectSum.linearMap_ext R fun a => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    _root_.mul_apply_eq_comp, associatedGradedMap_lof, associatedGradedWeight_lof,
    associatedGradedWeight_lof, associatedGradedMap_lof, map_zsmul (N.gradedPieceMap _ a),
    ← map_sub, ← sub_smul, show a - 2 - c - (a - c) = -2 by ring, LinearMap.neg_apply,
    LinearMap.smul_apply, associatedGradedMap_lof, ← map_nsmul, ← map_neg, neg_smul, two_zsmul,
    two_nsmul]

/-- If `F a ≤ F (a - 1)` in every degree `a ≠ c`, so that the only nonzero graded piece of the
monodromy filtration is `gr_c`, then the filtration jumps from `⊥` to `⊤` at the centre. -/
private theorem eq_bot_and_eq_top_of_le (hF : N.IsMonodromyFiltration c F)
    (h : ∀ a, a ≠ c → F a ≤ F (a - 1)) :
    F (c - 1) = ⊥ ∧ F c = ⊤ := by
  obtain ⟨B, hB⟩ := hF.exists_eq_top_and_eq_bot
  have hup : ∀ n : ℕ, F (c + n) ≤ F c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ((h _ (by omega)).trans_eq (by push_cast; ring_nf)).trans ih
  have hdown : ∀ n : ℕ, F (c - 1) ≤ F (c - 1 - n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans ((h _ (by omega)).trans_eq (by push_cast; ring_nf))
  exact ⟨eq_bot_iff.2 ((hdown B).trans_eq ((hB _).2 (by omega))),
    eq_top_iff.2 (((hB _).1 le_rfl).ge.trans (hup B))⟩

/-- The endomorphism of the associated graded induced by `N` vanishes only when `N` does. -/
theorem associatedGradedMap_eq_zero_iff : N.associatedGradedMap hF.map_le = 0 ↔ N = 0 := by
  constructor
  · intro hY
    -- `N` lowers the filtration by three steps, so every graded piece other than `gr_c`
    -- vanishes, the filtration jumps from `⊥` to `⊤` at the centre, and `N` kills everything.
    have h3 : ∀ a, ∀ x ∈ F a, N x ∈ F (a - 3) := by
      intro a x hx
      have := LinearMap.congr_fun hY (lof R ℤ (fun b => GradedPiece F b) a
        (Submodule.Quotient.mk ⟨x, hx⟩))
      rw [associatedGradedMap_lof, LinearMap.zero_apply, lof_eq_of, ← (of _ (a - 2)).map_zero,
        (of_injective (a - 2)).eq_iff, gradedPieceMap_mk,
        Submodule.Subquotient.mk_eq_zero_iff] at this
      simpa [show a - 2 - 1 = a - 3 by ring] using this
    obtain ⟨hbot, htop⟩ := hF.eq_bot_and_eq_top_of_le fun a ha => by
      rcases lt_or_gt_of_ne ha with ha | ha
      · rw [← hF.map_sup_of_lt ha]
        exact sup_le (map_le_iff_le_comap.2 fun x hx => by
          simpa [show a + 2 - 3 = a - 1 by ring] using h3 _ x hx) le_rfl
      · rw [← hF.inf_comap_of_lt ha]
        exact le_inf le_rfl fun x hx => h3 a x hx
    refine LinearMap.ext fun x => ?_
    have hx : N x ∈ F (c - 2) := hF.map_le c (mem_map_of_mem (htop ▸ mem_top))
    rw [LinearMap.zero_apply, ← mem_bot R, ← hbot]
    exact hF.monotone (by omega) hx
  · rintro rfl
    refine DirectSum.linearMap_ext R fun a => LinearMap.ext fun z => ?_
    induction z using Submodule.Quotient.induction_on with | _ x
    rw [LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply, associatedGradedMap_lof,
      gradedPieceMap_mk, (Submodule.Subquotient.mk_eq_zero_iff _).2 (by simp), map_zero]

end AssociatedGraded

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
operator `TauCeti.associatedGradedWeight F c`, which acts on `gr_a` by `a - c`. -/
noncomputable def sl2Hom :
    SpecialLinear.sl (Fin 2) R →ₗ⁅R⁆ Module.End R (⨁ a, GradedPiece F a) :=
  lieHomOfSl2Basis (slFinTwoBasis R) (lie_slFinTwoBasis_zero_one R) (lie_slFinTwoBasis_two_zero R)
    (lie_slFinTwoBasis_two_one R) hF.associatedGradedRaise (N.associatedGradedMap hF.map_le)
    (associatedGradedWeight F c) hF.associatedGradedRaise_mul_associatedGradedMap_sub_mul
    (by
      rw [LieRing.of_associative_ring_bracket, two_smul, ← two_nsmul]
      exact hF.associatedGradedWeight_mul_associatedGradedRaise_sub_mul)
    (by
      rw [LieRing.of_associative_ring_bracket, two_smul, ← two_nsmul]
      exact hF.associatedGradedWeight_mul_associatedGradedMap_sub_mul)

/-- The `𝔰𝔩₂`-action sends the raising element `E₀₁` to the raising operator. -/
@[simp]
theorem sl2Hom_single_zero_one :
    hF.sl2Hom (SpecialLinear.single 0 1 zero_ne_one 1) = hF.associatedGradedRaise := by
  rw [← slFinTwoBasis_zero, sl2Hom, lieHomOfSl2Basis_apply]
  rfl

/-- The `𝔰𝔩₂`-action sends the lowering element `E₁₀` to the endomorphism induced by `N`. -/
@[simp]
theorem sl2Hom_single_one_zero :
    hF.sl2Hom (SpecialLinear.single 1 0 one_ne_zero 1) = N.associatedGradedMap hF.map_le := by
  rw [← slFinTwoBasis_one, sl2Hom, lieHomOfSl2Basis_apply]
  rfl

/-- The `𝔰𝔩₂`-action sends `E₀₀ - E₁₁` to the weight operator. -/
@[simp]
theorem sl2Hom_singleSubSingle :
    hF.sl2Hom (SpecialLinear.singleSubSingle 0 1 1) = associatedGradedWeight F c := by
  rw [← slFinTwoBasis_two, sl2Hom, lieHomOfSl2Basis_apply]
  rfl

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
    refine ⟨fun hW => hN ((hF.associatedGradedMap_eq_zero_iff).1 ?_),
      hF.associatedGradedRaise_mul_associatedGradedMap_sub_mul,
      hF.associatedGradedWeight_mul_associatedGradedRaise_sub_mul,
      hF.associatedGradedWeight_mul_associatedGradedMap_sub_mul⟩
    -- If the weight operator vanishes, then on `gr_a` both `a - c` and `a - 2 - c` kill the
    -- image of `N`, hence so does their difference `2`.
    have hkill : ∀ (a : ℤ) (z : GradedPiece F a), (a - c) • z = 0 := fun a z => by
      have := LinearMap.congr_fun hW (lof K ℤ (fun b => GradedPiece F b) a z)
      rwa [associatedGradedWeight_lof, LinearMap.zero_apply, lof_eq_of,
        ← (of _ a).map_zero, (of_injective a).eq_iff] at this
    refine DirectSum.linearMap_ext K fun a => LinearMap.ext fun z => ?_
    rw [LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply, associatedGradedMap_lof]
    have h2 : (2 : K) • N.gradedPieceMap hF.map_le a z = 0 := by
      have := congrArg₂ (· - ·) (congrArg (N.gradedPieceMap hF.map_le a) (hkill a z))
        (hkill (a - 2) (N.gradedPieceMap hF.map_le a z))
      simp only [map_zsmul, map_zero, sub_zero, ← sub_smul, show a - c - (a - 2 - c) = 2 by ring]
        at this
      rwa [← Int.cast_smul_eq_zsmul K, Int.cast_ofNat] at this
    rw [smul_eq_zero, or_iff_right (NeZero.ne _)] at h2
    rw [h2, map_zero]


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
      apply_lof_eq_zero_of_commute hF hDY hWD (hF.mem_comap_primitivePart_iff.1 hu), map_zero]

/-- **Uniqueness of the `𝔰𝔩₂`-action.** Over a field of
characteristic zero, a Lie algebra homomorphism `sl (Fin 2) K → End (⨁ a, gr_a)` sending the
lowering element `E₁₀` to the endomorphism induced by `N` and `E₀₀ - E₁₁` to the weight operator
is `Module.End.IsMonodromyFiltration.sl2Hom`. -/
theorem eq_sl2Hom [CharZero K]
    (ρ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K (⨁ a, GradedPiece F a))
    (hf : ρ (SpecialLinear.single 1 0 one_ne_zero 1) = N.associatedGradedMap hF.map_le)
    (hh : ρ (SpecialLinear.singleSubSingle 0 1 1) = associatedGradedWeight F c) :
    ρ = hF.sl2Hom := by
  refine lieHom_ext_slFinTwo ?_ (by rw [hf, sl2Hom_single_one_zero])
  rw [sl2Hom_single_zero_one]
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
