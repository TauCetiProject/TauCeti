/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Noetherian
import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.PruferDomain.Projective

/-!
# Finite comodules over Dedekind domains

Let `C` be a flat coalgebra over a Dedekind domain `R`. Every finitely generated `C`-comodule `M`
has a resolution `0 → K → P → M → 0` by comodules whose underlying modules are finitely generated
and projective. For the coordinate Hopf algebra of a flat affine group scheme over `R`, this says
that every representation on a finitely generated module is a quotient of a representation on a
finitely generated projective module.

The cover `P` is a finitely generated subcomodule of a cofree comodule `Rⁿ ⊗ C`, given by
`LinearMap.exists_finite_subcomodule_cofree_surjective`. Over a Dedekind domain, `P` and the
kernel are projective because they are finitely generated and torsion-free.

In the same way, a finitely generated submodule of a torsion-free comodule, for example of `C`
itself, lies in a finitely generated projective subcomodule: apply
`TauCeti.Subcomodule.exists_finite_subcomodule_of_fg_of_flat`, and projectivity is the instance
`TauCeti.projective_of_isPruferDomain`. So `TauCeti.Subcomodule.directedOn_finiteSubcomodules` and
`TauCeti.Subcomodule.sSup_finiteSubcomodules_eq_top_of_flat` are also statements about the finitely
generated projective subcomodules.

For example, let `R = ℤ` and `C = ℤ[t] / (t² - 1)` with `t` group-like, and let `M = ℤ / 2` with
coaction `m ↦ m ⊗ t`. For `F = ℤ` the elements of `F ⊗ C` that map to coactions form the subcomodule
`P = 2ℤ ⊕ ℤ t`, the map `P → M` sends `a + b t` to `b` modulo `2`, and the kernel is `2ℤ ⊕ 2ℤ t`.

## Main statements

* `TauCeti.Comodule.exists_finite_projective_subcomodule_cofree_surjective`: a finitely generated
  comodule is a quotient of a finitely generated projective one, with finitely generated projective
  kernel.
* `TauCeti.FGComoduleCat.isProjective_of_hom_injective`: over a Prüfer domain, a finitely generated
  comodule that embeds into a torsion-free coalgebra has a projective underlying module.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5 and §2.2, Proposition 3 and its Corollary.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

variable {R : Type u} [CommRing R]
variable {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]

namespace Comodule

attribute [local instance] cofree

/-- **Resolutions by finite projective comodules over a Dedekind domain.** Let `C` be a flat
coalgebra over a Dedekind domain. Every finitely generated comodule `M` is the quotient of a
comodule `P` whose underlying module is finitely generated and projective, and the kernel of
`P → M` is again finitely generated and projective. The comodule `P` is a subcomodule of a cofree
comodule `Rⁿ ⊗ C`. -/
theorem exists_finite_projective_subcomodule_cofree_surjective [IsDedekindDomain R]
    [Module.Flat R C] [Module.Finite R M] :
    ∃ (n : ℕ) (P : Subcomodule R C ((Fin n → R) ⊗[R] C)) (f : Hom R C P M),
      Module.Finite R P ∧ Module.Projective R P ∧ Function.Surjective f ∧
      Module.Finite R f.ker ∧ Module.Projective R f.ker := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨P, f, hP, hf, -⟩ := p.exists_finite_subcomodule_cofree_surjective (C := C) hp
  have : Module.IsTorsionFree R P := inferInstanceAs (Module.IsTorsionFree R P.toSubmodule)
  have : Module.IsTorsionFree R f.ker :=
    inferInstanceAs (Module.IsTorsionFree R f.ker.toSubmodule)
  -- Finite modules over the noetherian ring `R` are noetherian once `P` is an additive group.
  let : AddCommGroup P := Module.addCommMonoidToAddCommGroup R
  have := f.ker_finite
  exact ⟨n, P, f, hP, inferInstance, hf, inferInstance, inferInstance⟩

end Comodule

namespace FGComoduleCat

/-- Over a Prüfer domain, for example a Dedekind domain, a finitely generated comodule that embeds
into a torsion-free coalgebra has a projective underlying module. -/
theorem isProjective_of_hom_injective [IsDomain R] [IsPruferDomain R] [Module.IsTorsionFree R C]
    (U : FGComoduleCat.{u, v, w} R C) (i : Comodule.Hom R C U C) (hi : Function.Injective i) :
    isProjective.{u, v, w} R C U := by
  have : Module.IsTorsionFree R U := Function.Injective.moduleIsTorsionFree i hi (map_smul i)
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup R
  exact (isProjective_iff U).mpr inferInstance

end FGComoduleCat

end TauCeti
