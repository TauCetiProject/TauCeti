/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.Coalgebra.Subcomodule.Noetherian

/-!
# Finitely generated covers inside cofree comodules

Let `C` be a flat coalgebra over a noetherian ring `R`, let `M` be a finitely generated comodule
and let `p : F → M` be a surjective linear map. The elements of the cofree comodule `F ⊗ C` whose
image under `p ⊗ id` is the coaction of an element of `M` form a subcomodule which maps onto `M`.
A finitely generated subcomodule of it still maps onto `M`.

## Main statements

* `TauCeti.Comodule.exists_finite_subcomodule_cofree_surjective`: a finitely generated comodule `M`
  is a quotient of a finitely generated subcomodule of `F ⊗ C`, for every module `F` with a
  surjection onto `M`.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §2.2, Proposition 3.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w x

variable {R : Type u} [CommRing R]
variable {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]

namespace Comodule

attribute [local instance] cofree

/-- Let `C` be a flat coalgebra over a noetherian ring, `M` a finitely generated comodule and
`p : F → M` a surjective linear map. Then there are a finitely generated subcomodule `Q` of the
cofree comodule `F ⊗ C` and a surjective comodule morphism `f : Q → M`, such that `p ⊗ id` sends
each `q` in `Q` to the coaction of `f q`. The module `F` need not be finitely generated. -/
theorem exists_finite_subcomodule_cofree_surjective [IsNoetherianRing R] [Module.Flat R C]
    [Module.Finite R M] {F : Type x} [AddCommMonoid F] [Module R F] (p : F →ₗ[R] M)
    (hp : Function.Surjective p) :
    ∃ (Q : Subcomodule R C (F ⊗[R] C)) (f : Hom R C Q M), Module.Finite R Q ∧
      Function.Surjective f ∧
      ∀ q, coact (R := R) (C := C) (f q) = p.rTensor C (q : F ⊗[R] C) := by
  -- `P` consists of the elements that `p ⊗ id` sends to the coaction of an element of `M`.
  let P := (Hom.cofreeUnit (R := R) (C := C) M).range.comap (Hom.cofreeMap (C := C) p)
  let g : Hom R C P M := ((Hom.cofreeMap (C := C) p).comp P.subtype).codRestrictOfInjective
    (Hom.cofreeUnit M) coact_injective fun x ↦ by simpa using Subcomodule.mem_comap.mp x.property
  have hg (x : P) : coact (R := R) (C := C) (g x) = p.rTensor C (x : F ⊗[R] C) := by
    simpa using Hom.codRestrictOfInjective_comp_apply
      ((Hom.cofreeMap (C := C) p).comp P.subtype) (Hom.cofreeUnit M) coact_injective _ x
  have hgs : Function.Surjective g := fun m ↦ by
    obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective C hp (coact (R := R) (C := C) m)
    exact ⟨⟨x, Subcomodule.mem_comap.mpr (Hom.mem_range.mpr ⟨m, by simp [hx]⟩)⟩,
      coact_injective ((hg _).trans hx)⟩
  -- Lift finitely many generators of `M` to `P`, and enclose the lifts in a finite subcomodule.
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g.toLinearMap φ hgs
  obtain ⟨N, hN, hlN⟩ := Subcomodule.exists_finite_subcomodule_of_fg_of_flat (C := C)
    (LinearMap.range l) (Module.Finite.iff_fg.mp inferInstance)
  have hNP : N.map P.subtype ≤ P := Subcomodule.map_le_iff.mpr fun x _ ↦ by simp
  refine ⟨N.map P.subtype, g.comp (Subcomodule.inclusion hNP),
    ?_, fun m ↦ ?_, fun q ↦ by simp [hg]⟩
  · have := Subcomodule.map_finite P.subtype N
    exact Module.Finite.equiv (N.map P.subtype).toSubmoduleEquiv.symm
  obtain ⟨y, rfl⟩ := hφ m
  have hy : (l y : F ⊗[R] C) ∈ N.map P.subtype := by
    simpa using Subcomodule.mem_map_of_mem P.subtype (hlN ⟨y, rfl⟩)
  have hly : Subcomodule.inclusion hNP ⟨l y, hy⟩ = l y := Subtype.ext (by simp)
  exact ⟨⟨l y, hy⟩, by rw [Hom.comp_apply, hly]; simpa using LinearMap.congr_fun hl y⟩

end Comodule

end TauCeti
