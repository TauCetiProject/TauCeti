/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Subcomodule.Noetherian
import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.PruferDomain.Projective

/-!
# Finite comodules over Dedekind domains

Let `C` be a flat coalgebra over a Dedekind domain `R`. Every finitely generated `C`-comodule `M`
has a resolution `0 → K → P → M → 0` by comodules whose underlying modules are finitely generated
and projective. For the coordinate Hopf algebra of a flat affine group scheme over `R`, this says
that every representation on a finitely generated module is a quotient of a representation on a
finitely generated projective module.

The cover `P` is a subcomodule of a cofree comodule `F ⊗ C`, where `F` is a free module with a
surjection `p : F → M`: the elements of `F ⊗ C` whose image under `p ⊗ id` is the coaction of an
element of `M` form a subcomodule which maps onto `M`, and a finitely generated subcomodule of it
still maps onto `M`. This step needs only that `R` is noetherian. Over a Dedekind domain, `P` and
the kernel are projective because they are finitely generated and torsion-free.

For example, let `R = ℤ` and `C = ℤ[t] / (t² - 1)` with `t` group-like, and let `M = ℤ / 2` with
coaction `m ↦ m ⊗ t`. For `F = ℤ` the subcomodule is `P = 2ℤ ⊕ ℤ t`, the map `P → M` sends `a + b t`
to `b` modulo `2`, and the kernel is `2ℤ ⊕ 2ℤ t`.

## Main statements

* `TauCeti.Comodule.exists_finite_subcomodule_cofree_surjective`: over a noetherian ring, a finitely
  generated comodule `M` is a quotient of a finitely generated subcomodule of `F ⊗ C`, for every
  module `F` with a surjection onto `M`.
* `TauCeti.Comodule.exists_projective_subcomodule_cofree_surjective`: over a Dedekind domain, a
  finitely generated comodule is a quotient of a finitely generated projective one, with finitely
  generated projective kernel.
* `TauCeti.Subcomodule.exists_finite_projective_subcomodule_of_fg`: over a Dedekind domain, every
  finitely generated submodule of a torsion-free comodule, for example of `C` itself, lies in a
  finitely generated projective subcomodule.
* `TauCeti.Subcomodule.mem_finiteSubcomodules_iff_finite_projective`: the finitely generated
  subcomodules of a torsion-free comodule over a Prüfer domain are the finitely generated projective
  ones.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5 and §2.2, Proposition 3 and its Corollary.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w x

variable {R : Type u} [CommRing R]
variable {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]

namespace Subcomodule

/-- Over a Prüfer domain, a subcomodule of a torsion-free comodule is finitely generated exactly
when it is finitely generated and projective. So `directedOn_finiteSubcomodules` and
`sSup_finiteSubcomodules_eq_top_of_flat` are also statements about the finitely generated projective
subcomodules. -/
theorem mem_finiteSubcomodules_iff_finite_projective [IsDomain R] [IsPruferDomain R]
    [Module.IsTorsionFree R M] {N : Subcomodule R C M} :
    N ∈ finiteSubcomodules (R := R) (C := C) (M := M) ↔
      Module.Finite R N.toSubmodule ∧ Module.Projective R N.toSubmodule :=
  mem_finiteSubcomodules.trans ⟨fun h ↦ ⟨h, inferInstance⟩, And.left⟩

/-- Over a Dedekind domain, every finitely generated submodule of a torsion-free comodule over a
flat coalgebra lies in a subcomodule that is finitely generated and projective as a module. In
particular this holds for the submodules of the regular comodule `C`. -/
theorem exists_finite_projective_subcomodule_of_fg [IsDedekindDomain R] [Module.Flat R C]
    [Module.IsTorsionFree R M] (E : Submodule R M) (hE : E.FG) :
    ∃ N : Subcomodule R C M, Module.Finite R N.toSubmodule ∧ Module.Projective R N.toSubmodule ∧
      E ≤ N.toSubmodule := by
  obtain ⟨N, hN, hEN⟩ := exists_finite_subcomodule_of_fg_of_flat (C := C) E hE
  obtain ⟨hfin, hproj⟩ :=
    mem_finiteSubcomodules_iff_finite_projective.mp (mem_finiteSubcomodules.mpr hN)
  exact ⟨N, hfin, hproj, hEN⟩

end Subcomodule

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
    Subcomodule.map_finite P.subtype N, fun m ↦ ?_, fun q ↦ by simp [hg]⟩
  obtain ⟨y, rfl⟩ := hφ m
  have hy : (l y : F ⊗[R] C) ∈ N.map P.subtype := by
    simpa using Subcomodule.mem_map_of_mem P.subtype (hlN ⟨y, rfl⟩)
  have hly : Subcomodule.inclusion hNP ⟨l y, hy⟩ = l y := Subtype.ext (by simp)
  exact ⟨⟨l y, hy⟩, by rw [Hom.comp_apply, hly]; simpa using LinearMap.congr_fun hl y⟩

/-- **Resolutions by finite projective comodules over a Dedekind domain.** Let `C` be a flat
coalgebra over a Dedekind domain. Every finitely generated comodule `M` is the quotient of a
comodule `P` whose underlying module is finitely generated and projective, and the kernel of
`P → M` is again finitely generated and projective. The comodule `P` is a subcomodule of a cofree
comodule `Rⁿ ⊗ C`. -/
theorem exists_projective_subcomodule_cofree_surjective [IsDedekindDomain R] [Module.Flat R C]
    [Module.Finite R M] :
    ∃ (n : ℕ) (P : Subcomodule R C ((Fin n → R) ⊗[R] C)) (f : Hom R C P M),
      Module.Finite R P ∧ Module.Projective R P ∧ Function.Surjective f ∧
      Module.Finite R f.ker ∧ Module.Projective R f.ker := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨P, f, hP, hf, -⟩ := exists_finite_subcomodule_cofree_surjective (C := C) p hp
  -- A subcomodule and its underlying submodule have the same elements and module structure.
  have : Module.IsTorsionFree R P := inferInstanceAs (Module.IsTorsionFree R P.toSubmodule)
  have : Module.IsTorsionFree R f.ker := inferInstanceAs (Module.IsTorsionFree R f.ker.toSubmodule)
  -- Finite modules over the noetherian ring `R` are noetherian once `P` is an additive group.
  let : AddCommGroup P := Module.addCommMonoidToAddCommGroup R
  have : Module.Finite R f.ker := f.ker_finite
  exact ⟨n, P, f, hP, inferInstance, hf, this, inferInstance⟩

end Comodule

end TauCeti
