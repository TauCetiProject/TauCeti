/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.Algebra.Polynomial.Indecomposable
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.FieldTheory.GaloisGroups.Blocks
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.RatFunc.Basic
import TauCeti.FieldTheory.RatFunc.Polynomial.Luroth
import TauCeti.FieldTheory.RatFunc.Polynomial.Separated

/-!
# The monodromy group of a polynomial

Let `f` be a polynomial over a field `L`. The Galois group of `f(Y) - t` over the field `L(t)` of
rational functions, acting on the roots, is the monodromy group of `f`. The polynomial `f(Y) - t` is
irreducible for nonconstant `f`, and separable if moreover `f' ≠ 0`. If `x` is a root of it, then
`f(x) = t`, and the fields between `L(t)` and `L(t, x)` correspond to the fields between `L(f)` and
`L(X)`. These correspond to the decompositions `f = g ∘ h` by Lüroth's theorem. Hence for
`deg f ≥ 2` and `f' ≠ 0` the monodromy group is primitive exactly when `f` is indecomposable.

For `f = X`, the group acts on one point and is primitive, but `X` is not indecomposable. If
`f' = 0`, the action does not determine whether `f` is indecomposable: in characteristic `2`, the
polynomials `Y ^ 2 - t` and `Y ^ 4 - t` both have a single root.

## Main definitions

* `Polynomial.monodromyPoly`: the polynomial `f(Y) - t` over `L(t)`.

## Main results

* `Polynomial.irreducible_monodromyPoly_iff`: `f(Y) - t` is irreducible exactly when `f` is not
  constant.
* `Polynomial.separable_monodromyPoly_iff`: `f(Y) - t` is separable exactly when `f` is constant or
  `f' ≠ 0`.
* `Polynomial.isAtom_adjoin_simple_iff_indecomposable`: if `f(x) = t`, then `L(t, x)` is a minimal
  extension of `L(t)` exactly when `f` is indecomposable.
* `Polynomial.isPreprimitive_gal_monodromyPoly_iff`: for `deg f ≥ 2` and `f' ≠ 0`, the monodromy
  group is primitive exactly when `f` is indecomposable.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.5, Lemma 4, p. 55.

The embedding of `L(X)` in an extension of `L(t)` and the proof that the group is primitive for
indecomposable `f` are adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), file `POLY/Composition/Monodromy.lean`.
-/

public section

open scoped IntermediateField

namespace Polynomial

variable {L : Type*} [Field L]

/-- The polynomial `f(Y) - t` over the field `L(t)` of rational functions. For `f' ≠ 0` its Galois
group, acting on its roots, is the **monodromy group** of `f`. For constant `f` it is a nonzero
constant. -/
noncomputable def monodromyPoly (f : L[X]) : (RatFunc L)[X] :=
  f.map (algebraMap L (RatFunc L)) - C RatFunc.X

theorem monodromyPoly_def (f : L[X]) :
    monodromyPoly f = f.map (algebraMap L (RatFunc L)) - C RatFunc.X :=
  (rfl)

@[simp]
theorem natDegree_monodromyPoly (f : L[X]) : (monodromyPoly f).natDegree = f.natDegree := by
  rw [monodromyPoly_def, natDegree_sub_C, natDegree_map]

@[simp]
theorem derivative_monodromyPoly (f : L[X]) :
    derivative (monodromyPoly f) = (derivative f).map (algebraMap L (RatFunc L)) := by
  rw [monodromyPoly_def, derivative_sub, derivative_C, sub_zero, derivative_map]

section Algebra

variable {A : Type*} [Ring A] [Algebra L A] [Algebra (RatFunc L) A]
  [IsScalarTower L (RatFunc L) A]

/-- The value of `f(Y) - t` at `y` is `f(y) - t`. -/
@[simp]
theorem aeval_monodromyPoly (f : L[X]) (y : A) :
    aeval y (monodromyPoly f) = aeval y f - algebraMap (RatFunc L) A RatFunc.X := by
  rw [monodromyPoly_def, map_sub, aeval_map_algebraMap, aeval_C]

end Algebra

/-- The polynomial `f(Y) - t` is irreducible over `L(t)` exactly when `f` is not constant. -/
theorem irreducible_monodromyPoly_iff {f : L[X]} :
    Irreducible (monodromyPoly f) ↔ 0 < f.natDegree := by
  refine ⟨fun h ↦ natDegree_monodromyPoly f ▸ h.natDegree_pos, fun hf ↦ ?_⟩
  -- it is irreducible over `L[t]`, and Gauss's lemma applies
  have hirr : Irreducible (f.map C - C X) :=
    irreducible_map_C_sub_C (by rw [natDegree_X]; exact Nat.coprime_one_right _)
  have hprim : (f.map C - C X).IsPrimitive :=
    hirr.isPrimitive (by rwa [natDegree_sub_C, natDegree_map, ← Nat.pos_iff_ne_zero])
  have hmap : (f.map C - C X).map (algebraMap L[X] (RatFunc L)) = monodromyPoly f := by
    rw [monodromyPoly_def, Polynomial.map_sub, Polynomial.map_map, map_C, RatFunc.algebraMap_X,
      ← algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  exact hmap ▸ hprim.irreducible_iff_irreducible_map_fraction_map.1 hirr

/-- The polynomial `f(Y) - t` is separable over `L(t)` exactly when `f` is constant or `f' ≠ 0`. -/
theorem separable_monodromyPoly_iff {f : L[X]} :
    (monodromyPoly f).Separable ↔ f.natDegree = 0 ∨ derivative f ≠ 0 := by
  rcases Nat.eq_zero_or_pos f.natDegree with hf | hf
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hf
    have hc : (RatFunc.C c - RatFunc.X : RatFunc L) ≠ 0 := by
      rw [← neg_ne_zero, neg_sub]
      exact TauCeti.RatFunc.X_sub_C_ne_zero c
    rw [monodromyPoly_def, map_C, ← C_sub, RatFunc.algebraMap_eq_C, separable_C, isUnit_iff_ne_zero]
    exact iff_of_true hc (.inl (natDegree_C c))
  · rw [separable_iff_derivative_ne_zero (irreducible_monodromyPoly_iff.2 hf),
      derivative_monodromyPoly, Ne, Polynomial.map_eq_zero]
    simp [hf.ne']

section Atom

variable {E : Type*} [Field E] [Algebra L E] [Algebra (RatFunc L) E] [IsScalarTower L (RatFunc L) E]

/-- If `f(x) = t` in an extension of `L(t)`, then `f(x)` is transcendental over `L`. -/
private theorem transcendental_aeval_of_eq_X {f : L[X]} {x : E}
    (hx : aeval x f = algebraMap (RatFunc L) E RatFunc.X) : Transcendental L (aeval x f) := by
  rw [hx, transcendental_algebraMap_iff (algebraMap (RatFunc L) E).injective]
  exact RatFunc.transcendental_X

/-- Let `x` be an element of an extension `E` of `L(t)` with `f(x) = t`. An embedding `ψ` of `L(X)`
in `E` with `ψ X = x` maps `L(f)` onto `L(t)` and `L(X)` onto `L(t, x)`. -/
private theorem exists_algHom_map_eq {f : L[X]} {x : E}
    (hx : aeval x f = algebraMap (RatFunc L) E RatFunc.X) :
    ∃ ψ : RatFunc L →ₐ[L] E,
      L⟮algebraMap L[X] (RatFunc L) f⟯.map ψ =
          (⊥ : IntermediateField (RatFunc L) E).restrictScalars L ∧
        (⊤ : IntermediateField L (RatFunc L)).map ψ = (RatFunc L)⟮x⟯.restrictScalars L := by
  have hx₀ : Transcendental L x :=
    (transcendental_aeval_iff.1 (transcendental_aeval_of_eq_X hx)).1
  let ψ : RatFunc L →ₐ[L] E := L⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx₀).toAlgHom
  have hψX : ψ RatFunc.X = x := by simp [ψ]
  have hψf : ψ (algebraMap L[X] (RatFunc L) f) = algebraMap (RatFunc L) E RatFunc.X := by
    rw [← hx, ← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algHom_apply, hψX]
  have hbot : (⊥ : IntermediateField (RatFunc L) E).restrictScalars L =
      L⟮algebraMap (RatFunc L) E RatFunc.X⟯ := by
    have h : (⊥ : IntermediateField (RatFunc L) E).restrictScalars L =
        (IsScalarTower.toAlgHom L (RatFunc L) E).fieldRange := by
      ext y
      simp only [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot, Set.mem_range,
        AlgHom.mem_fieldRange, IsScalarTower.coe_toAlgHom']
    rw [h, AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
      Set.image_singleton, IsScalarTower.coe_toAlgHom']
  refine ⟨ψ, by rw [hbot, IntermediateField.adjoin_map, Set.image_singleton, hψf], ?_⟩
  rw [← RatFunc.adjoin_X, IntermediateField.adjoin_map, Set.image_singleton, hψX]
  refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
    (IntermediateField.mem_adjoin_simple_self (RatFunc L) x)) ?_
  -- `L(x)` contains `t = f(x)`, so it is an extension of `L(t)`
  have hle : (⊥ : IntermediateField (RatFunc L) E).restrictScalars L ≤ L⟮x⟯ := by
    rw [hbot, IntermediateField.adjoin_simple_le_iff, ← hx]
    exact IntermediateField.algebra_adjoin_le_adjoin L _ (aeval_mem_adjoin_singleton L x)
  let M : IntermediateField (RatFunc L) E := L⟮x⟯.toSubfield.toIntermediateField
    fun r ↦ hle (IntermediateField.algebraMap_mem ⊥ r)
  have hM : (RatFunc L)⟮x⟯ ≤ M :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self L x)
  exact fun y hy ↦ hM hy

/-- Let `x` be an element of an extension of `L(t)` with `f(x) = t`. Then `L(t, x)` is a minimal
extension of `L(t)` exactly when `f` is indecomposable. -/
theorem isAtom_adjoin_simple_iff_indecomposable {f : L[X]} {x : E}
    (hx : aeval x f = algebraMap (RatFunc L) E RatFunc.X) :
    IsAtom (RatFunc L)⟮x⟯ ↔ Indecomposable f := by
  have hf : 0 < f.natDegree := by
    refine Nat.pos_of_ne_zero fun hf ↦ transcendental_aeval_of_eq_X hx ?_
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hf
    exact aeval_C x c ▸ isAlgebraic_algebraMap c
  have hbot : (RatFunc L)⟮x⟯ = ⊥ ↔ f.natDegree = 1 := by
    rw [TauCeti.IntermediateField.adjoin_simple_eq_bot_iff_natDegree_eq_one
      (irreducible_monodromyPoly_iff.2 hf) (by rw [aeval_monodromyPoly, hx, sub_self]),
      natDegree_monodromyPoly]
  rcases Nat.eq_or_lt_of_le hf with hf₁ | hf₂
  · exact iff_of_false (fun h ↦ h.ne_bot (hbot.2 hf₁.symm))
      fun h ↦ absurd h.two_le_natDegree (by omega)
  -- the fields between `L(f)` and `L(X)` correspond to those between `L(t)` and `L(t, x)`
  obtain ⟨ψ, hψbot, hψtop⟩ := exists_algHom_map_eq hx
  rw [indecomposable_iff_forall_le hf₂]
  constructor
  · intro h K hK
    have hKbot : (⊥ : IntermediateField (RatFunc L) E).restrictScalars L ≤ K.map ψ :=
      hψbot ▸ IntermediateField.map_mono ψ hK
    let M : IntermediateField (RatFunc L) E := (K.map ψ).toSubfield.toIntermediateField
      fun r ↦ hKbot (IntermediateField.algebraMap_mem ⊥ r)
    have hM : M.restrictScalars L = K.map ψ := SetLike.coe_injective rfl
    have hMx : M ≤ (RatFunc L)⟮x⟯ := by
      have hle : M.restrictScalars L ≤ (RatFunc L)⟮x⟯.restrictScalars L := by
        rw [hM, ← hψtop]
        exact IntermediateField.map_mono ψ le_top
      exact fun y hy ↦ hle hy
    refine (h.le_iff.1 hMx).imp (fun h' ↦ ?_) fun h' ↦ ?_ <;>
      apply IntermediateField.map_injective ψ
    · rw [← hM, h', hψbot]
    · rw [← hM, h', hψtop]
  · intro h
    refine ⟨fun h' ↦ by have := hbot.1 h'; omega, fun M hM ↦ ?_⟩
    have hmap : ((M.restrictScalars L).comap ψ).map ψ = M.restrictScalars L := by
      apply IntermediateField.map_comap_eq_self
      rw [AlgHom.fieldRange_eq_map, hψtop]
      exact hM.le
    have hle : L⟮algebraMap L[X] (RatFunc L) f⟯ ≤ (M.restrictScalars L).comap ψ := by
      rw [← IntermediateField.map_le_iff_le_comap, hψbot]
      exact (bot_le : ⊥ ≤ M)
    apply IntermediateField.restrictScalars_injective L
    rcases h _ hle with h' | h'
    · rw [← hmap, h', hψbot]
    · refine absurd (IntermediateField.restrictScalars_injective L ?_) hM.ne
      rw [← hmap, h', hψtop]

end Atom

/-- **The monodromy group of a polynomial is primitive exactly when the polynomial is
indecomposable**, for `deg f ≥ 2` and `f' ≠ 0`. -/
theorem isPreprimitive_gal_monodromyPoly_iff {f : L[X]} (hf : 2 ≤ f.natDegree)
    (hsep : derivative f ≠ 0) :
    MulAction.IsPreprimitive (monodromyPoly f).Gal
        ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) ↔
      Indecomposable f := by
  have hirr : Irreducible (monodromyPoly f) := irreducible_monodromyPoly_iff.2 (by omega)
  have hdeg : 1 < (monodromyPoly f).natDegree := by rwa [natDegree_monodromyPoly]
  obtain ⟨x, hx⟩ := (SplittingField.splits (monodromyPoly f)).exists_eval_eq_zero
    (by rw [degree_map]; exact (natDegree_pos_iff_degree_pos.1 (by omega)).ne')
  rw [eval_map_algebraMap] at hx
  rw [TauCeti.isPreprimitive_iff_isAtom_adjoin_simple hirr
    (separable_monodromyPoly_iff.2 (.inr hsep)) hdeg ⟨x, mem_rootSet.2 ⟨hirr.ne_zero, hx⟩⟩]
  rw [aeval_monodromyPoly, sub_eq_zero] at hx
  exact isAtom_adjoin_simple_iff_indecomposable hx

end Polynomial
