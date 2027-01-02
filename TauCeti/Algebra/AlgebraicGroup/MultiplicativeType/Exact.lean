/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.GroupLike.Exact
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree
import TauCeti.LinearAlgebra.Exact

/-!
# Short exact sequences of groups of multiplicative type

Let `N → G → Q` be morphisms of groups of multiplicative type over a field `k`. They form a short
exact sequence `1 → N → G → Q → 1` of affine groups if and only if the sequence
`0 → X^*(Q) → X^*(G) → X^*(N) → 0` of geometric character groups is exact. The kernel is
scheme-theoretic, and the groups need not be smooth.

Over an algebraic closure the coordinate algebras are spanned by characters, where this is
`TauCeti.DiagonalizableGroup.isShortExact_iff_mapGroupLike`. Exactness descends to `k` by
`TauCeti.CommHopfAlgCat.isShortExact_baseChangeMap_iff`.

## Main results

* `TauCeti.multiplicativeTypeCommHopfAlgProperty.isShortExact_iff_additiveCharacterMap`: the
  criterion.
* `TauCeti.CommHopfAlgCat.IsShortExact.injective_exact_surjective_cocharacterMap`: if `G` splits
  over `M` and `N` is a torus, the sequence `0 → X_*(N) → X_*(G) → X_*(Q) → 0` of groups of
  cocharacters over `M` is exact.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorems 12.9 and 12.23.
-/

public section

namespace TauCeti.multiplicativeTypeCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] {Q G N : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Morphisms `N → G → Q` of groups of multiplicative type form a short exact sequence of affine
groups exactly when the geometric characters form a short exact sequence
`0 → X^*(Q) → X^*(G) → X^*(N) → 0`. -/
theorem isShortExact_iff_additiveCharacterMap
    (hQ : multiplicativeTypeCommHopfAlgProperty k Q)
    (hG : multiplicativeTypeCommHopfAlgProperty k G)
    (hN : multiplicativeTypeCommHopfAlgProperty k N) (p : Q.obj ⟶ G.obj) (i : G.obj ⟶ N.obj) :
    CommHopfAlgCat.IsShortExact p i ↔
      Function.Injective (CommHopfAlgCat.additiveCharacterMap p) ∧
        Function.Exact (CommHopfAlgCat.additiveCharacterMap p)
          (CommHopfAlgCat.additiveCharacterMap i) ∧
        Function.Surjective (CommHopfAlgCat.additiveCharacterMap i) := by
  rw [← CommHopfAlgCat.isShortExact_baseChangeMap_iff (S := AlgebraicClosure k),
    DiagonalizableGroup.isShortExact_iff_mapGroupLike hQ.span_groupLike_algebraicClosure_eq_top
      hG.span_groupLike_algebraicClosure_eq_top hN.span_groupLike_algebraicClosure_eq_top,
    ← CommHopfAlgCat.geometricCharacterMap_eq_mapGroupLike,
    ← CommHopfAlgCat.geometricCharacterMap_eq_mapGroupLike]
  -- The maps on the two sides differ only by passing from multiplicative to additive notation.
  have hcoe {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (f : H.obj ⟶ K.obj) :
      ⇑(CommHopfAlgCat.additiveCharacterMap f) =
        Additive.ofMul ∘ CommHopfAlgCat.geometricCharacterMap f ∘ Additive.toMul :=
    funext fun x ↦ CommHopfAlgCat.toMul_additiveCharacterMap f x
  have hexact : (CommHopfAlgCat.geometricCharacterMap p).range =
      (CommHopfAlgCat.geometricCharacterMap i).ker ↔
        Function.Exact (CommHopfAlgCat.additiveCharacterMap p)
          (CommHopfAlgCat.additiveCharacterMap i) := by
    rw [eq_comm, SetLike.ext_iff, hcoe, hcoe]
    refine Additive.ofMul.forall_congr fun x ↦ ?_
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range, Function.comp_apply, toMul_ofMul,
      ofMul_eq_zero, Set.mem_range, Additive.ofMul.injective.eq_iff,
      Additive.toMul.exists_congr_left, Equiv.apply_symm_apply]
  rw [hexact, and_comm (a := Function.Surjective _)]
  refine and_congr ?_ (and_congr .rfl ?_)
  · rw [hcoe, Equiv.comp_injective, Equiv.injective_comp]
  · rw [hcoe, Equiv.comp_surjective, Equiv.surjective_comp]

end TauCeti.multiplicativeTypeCommHopfAlgProperty

namespace TauCeti.CommHopfAlgCat.IsShortExact

open MultiplicativeType
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {Q G N : _root_.CommHopfAlgCat.{u} k} {p : Q ⟶ G} {i : G ⟶ N}

/-- **Exactness of cocharacters over a splitting field.** Let `1 → N → G → Q → 1` be a short exact
sequence of affine groups over `k` such that `G` splits over `M` and the characters of `N` over `M`
are finitely generated and torsion-free, for instance because `N` is a torus. Then the cocharacters
over `M` form a short exact sequence `0 → X_*(N) → X_*(G) → X_*(Q) → 0`. -/
theorem injective_exact_surjective_cocharacterMap (h : IsShortExact p i) {M : Type u} [Field M]
    [Algebra k M] (hG : SplitsOver k M G) [Group.FG (CharacterGroup k M N)]
    [IsMulTorsionFree (CharacterGroup k M N)] :
    Function.Injective (cocharacterMap M i.hom) ∧
      Function.Exact (cocharacterMap M i.hom) (cocharacterMap M p.hom) ∧
        Function.Surjective (cocharacterMap M p.hom) := by
  have hQ : SplitsOver k M Q := hG.of_injective p.hom h.faithfullyFlat.injective
  have hN : SplitsOver k M N := hG.of_surjective i.hom h.surjective
  have hex := (DiagonalizableGroup.isShortExact_iff_mapGroupLike
    (Q := CommHopfAlgCat.baseChange (K := M) Q) (G := CommHopfAlgCat.baseChange (K := M) G)
    (N := CommHopfAlgCat.baseChange (K := M) N) hQ hG hN _ _).1 (h.baseChange M)
  simp only [hom_baseChangeMap, ← characterMap_def] at hex
  obtain ⟨hinj, hsurj, hrange⟩ := hex
  have hexact : Function.Exact (characterMap M p.hom).toAdditive.toIntLinearMap
      (characterMap M i.hom).toAdditive.toIntLinearMap := fun x ↦ by
    obtain ⟨x, rfl⟩ := Additive.ofMul.surjective x
    have hx := SetLike.ext_iff.1 hrange x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker] at hx
    simpa [Additive.exists] using hx.symm
  have : Module.Free ℤ (Additive (CharacterGroup k M N)) := Module.free_int_of_isAddTorsionFree _
  rw [cocharacterMap_def, cocharacterMap_def]
  exact ⟨LinearMap.dualMap_injective_of_surjective hsurj,
    by simpa only [LinearMap.dualMap_eq_lcomp] using hexact.lcomp_of_surjective ℤ hsurj,
    by simpa only [LinearMap.dualMap_eq_lcomp] using
      LinearMap.lcomp_surjective_of_exact_of_projective ℤ hinj hexact hsurj⟩

end TauCeti.CommHopfAlgCat.IsShortExact
