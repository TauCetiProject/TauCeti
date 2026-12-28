/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.KernelQuotient
import TauCeti.Algebra.Module.Torsion.Cokernel
import TauCeti.GroupTheory.Finiteness

/-!
# Gabber's bound for the torsion in the homology of a based complex

Let `K` be a complex of abelian groups and let `d : K.X i → K.X j` be the differential into degree
`j`. Suppose that `K.X i` and `K.X j` are free of finite rank with chosen bases, and that the
boundary of every basis element of `K.X i` has Euclidean norm at most `b ≥ 1` in the coordinates of
the basis of `K.X j`. Then the torsion subgroup of the homology `H_j(K)` has at most `b ^ a`
elements, where `a` is the smaller of the ranks of `K.X i` and `K.X j`. This bounds the torsion of
the homology of a complex, for instance the cellular complex of a finite CW complex, from the number
of cells and the size of the incidence numbers alone.

The homology `H_j(K)` is a subgroup of the cokernel of `d`, so its torsion is at most that of the
cokernel, which `Module.Basis.natCard_torsion_quotient_span_le_pow_finrank` bounds by `b ^ r` for
`r` the rank of the image of `d`. No condition on the differential out of `K.X j` is needed.

## Main results

* `HomologicalComplex.natCard_torsion_homology_le`: the torsion subgroup of the homology of a
  complex of modules has at most as many elements as the torsion subgroup of the cokernel of the
  incoming differential, if the latter is finite.
* `HomologicalComplex.natCard_torsion_homology_le_pow`: **Gabber's lemma**, the bound `b ^ a`.

## References

* C. Soulé, *Perfect forms and the Vandiver conjecture*, J. reine angew. Math. 517 (1999),
  209–221, Proposition 3 (p. 6 of arXiv:math/9812171v1), where the bound is attributed to
  O. Gabber.
-/

public section

open CategoryTheory Module

universe u w

namespace HomologicalComplex

/-- The torsion subgroup of the homology of a complex of modules in degree `j` has at most as many
elements as the torsion subgroup of the cokernel of the differential into degree `j`, if the latter
is finite: the homology is a submodule of that cokernel. -/
theorem natCard_torsion_homology_le {R : Type u} [Ring R] {α : Type*} {c : ComplexShape α}
    (K : HomologicalComplex (ModuleCat.{w} R) c) {i j : α} (hi : c.prev j = i)
    [Finite (AddCommGroup.torsion (K.X j ⧸ LinearMap.range (K.d i j).hom))] :
    Nat.card (AddCommGroup.torsion (K.homology j)) ≤
      Nat.card (AddCommGroup.torsion (K.X j ⧸ LinearMap.range (K.d i j).hom)) := by
  let f := (Submodule.subtype _ ∘ₗ (K.homologyLinearEquiv hi rfl).toLinearMap).toAddMonoidHom
  have hf : Function.Injective f :=
    (Submodule.subtype_injective _).comp (K.homologyLinearEquiv hi rfl).injective
  rw [← AddCommGroup.comap_torsion_of_injective hf]
  exact Nat.card_le_card_of_injective _ (f.addSubgroupComap_injective _ hf)

/-- **Gabber's lemma.** Let `K` be a complex of abelian groups and `d` its differential from degree
`i` to degree `j`, where `i` is the degree before `j`. If `B` and `E` are finite bases of `K.X j`
and `K.X i`, and the coordinates in `B` of the boundary of every element of `E` have Euclidean norm
at most `b ≥ 1`, then the torsion subgroup of the homology in degree `j` has at most `b ^ a`
elements, where `a` is the smaller of the ranks of `K.X j` and `K.X i`. That torsion subgroup is
finite, as is the torsion of any finitely generated abelian group. -/
theorem natCard_torsion_homology_le_pow {α : Type*} {c : ComplexShape α}
    (K : HomologicalComplex (ModuleCat.{w} ℤ) c) {i j : α} (hi : c.prev j = i)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Basis ι ℤ (K.X j)) (E : Basis κ ℤ (K.X i))
    {b : ℝ} (hb : 1 ≤ b)
    (hd : ∀ k, ‖WithLp.toLp 2 fun l ↦ (B.repr ((K.d i j).hom (E k)) l : ℝ)‖ ≤ b) :
    (Nat.card (AddCommGroup.torsion (K.homology j)) : ℝ) ≤
      b ^ min (Fintype.card ι) (Fintype.card κ) := by
  have hfin : Module.Finite ℤ (K.X j) := .of_basis B
  have hrange : LinearMap.range (K.d i j).hom =
      Submodule.span ℤ (Set.range ((K.d i j).hom ∘ E)) := by
    rw [Set.range_comp, ← Submodule.map_span, E.span_eq, LinearMap.range_eq_map]
  have : AddGroup.FG (K.X j ⧸ LinearMap.range (K.d i j).hom) :=
    AddGroup.fg_of_surjective
      (f := (Submodule.mkQ _ ∘ₗ B.equivFun.symm.toLinearMap).toAddMonoidHom)
      ((Submodule.mkQ_surjective _).comp B.equivFun.symm.surjective)
  have := TauCeti.AddCommGroup.finite_torsion_of_fg (K.X j ⧸ LinearMap.range (K.d i j).hom)
  refine (Nat.cast_le.mpr (K.natCard_torsion_homology_le hi)).trans ?_
  rw [hrange]
  refine (B.natCard_torsion_quotient_span_le_pow_finrank (Set.forall_mem_range.mpr hd)).trans
    (pow_le_pow_right₀ hb (le_min ?_ ?_))
  · exact (Submodule.finrank_le _).trans_eq (finrank_eq_card_basis B)
  · exact finrank_range_le_card _

end HomologicalComplex
