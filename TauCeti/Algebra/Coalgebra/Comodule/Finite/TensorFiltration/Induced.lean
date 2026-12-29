/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorFiltration.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.MonoidalComp
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Surjective

/-!
# Induced tensor filtrations

Let `f : H → K` be a homomorphism of bialgebras over a field `k`. A finite comodule over `H` is one
over `K` by corestriction, so a tensor filtration over `K` induces one over `H`
(`TauCeti.TensorFiltration.induced`). For coordinate rings, a homomorphism of affine groups
`K → G` sends filtrations of the representations of `K` to filtrations of the representations of
`G`, by restricting representations of `G` to `K`.

If `f` is surjective, for instance if `K` is a closed subgroup of `G`, then a tensor filtration over
`K` is determined by the induced one (`TauCeti.TensorFiltration.induced_injective`). Indeed every
finite comodule over `K` is a subquotient of the corestriction of one over `H`, and by strictness
the steps on a subobject are preimages, and those on a quotient are images, of the steps on the
whole comodule.

## Main definitions

* `TauCeti.TensorFiltration.induced`: the tensor filtration induced along a bialgebra homomorphism.

## Main results

* `TauCeti.TensorFiltration.induced_id` and `TauCeti.TensorFiltration.induced_comp`: induction is
  functorial.
* `TauCeti.TensorFiltration.induced_injective`: induction along a surjective homomorphism is
  injective.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  arXiv:2004.09046v5, Definition 5.41 and Lemma 5.42, for the inclusion of the identity component
  of a group with reductive identity component in characteristic 0.
-/

public section
open CategoryTheory MonoidalCategory

namespace TauCeti.TensorFiltration

universe u v w x

variable {k : Type u} {H : Type v} {K : Type w} {L : Type x} [Field k] [Semiring H]
  [Bialgebra k H] [Semiring K] [Bialgebra k K] [Semiring L] [Bialgebra k L]

/-- The tensor filtration over `H` induced by a tensor filtration over `K` along `f : H → K`. The
filtration of a finite comodule over `H` is that of its corestriction to `K`. -/
noncomputable def induced (F : TensorFiltration k K) (f : H →ₐc[k] K) : TensorFiltration k H where
  -- Corestriction keeps the module and the linear maps by definition
  -- (`FGComoduleCat.corestrict_obj_coe`, `FGComoduleCat.corestrict_map_toLinearMap`).
  step M := F.step ((FGComoduleCat.corestrict f.toCoalgHom).obj M)
  step_antitone _ := F.step_antitone _
  iSup_step _ := F.iSup_step _
  iInf_step _ := F.iInf_step _
  isStrict g := F.isStrict ((FGComoduleCat.corestrict f.toCoalgHom).map g)
  step_tensorObj M N a := by
    have h := F.map_step_of_epi
      (Functor.LaxMonoidal.μ (FGComoduleCat.corestrict f.toCoalgHom) M N) a
    rw [FGComoduleCat.corestrict_μ_toLinearMap, F.step_tensorObj] at h
    -- Corestriction keeps the carrier only by unfolding, so `map_id` is given as a term.
    exact h.symm.trans (Submodule.map_id _)

/-- The steps of the induced tensor filtration. -/
@[simp]
theorem step_induced (F : TensorFiltration k K) (f : H →ₐc[k] K) (M : FGComoduleCat.{u, v, u} k H)
    (a : ℤ) : (F.induced f).step M a = F.step ((FGComoduleCat.corestrict f.toCoalgHom).obj M) a :=
  (rfl)

/-- The identity induces the same tensor filtration. -/
@[simp]
theorem induced_id (F : TensorFiltration k K) : F.induced (BialgHom.id k K) = F := by
  ext1
  funext M a
  have h := F.map_step_of_epi ((FGComoduleCat.corestrictBialgHomId k K).hom.app M) a
  rw [FGComoduleCat.corestrictBialgHomId_hom_app_toLinearMap] at h
  -- Corestriction keeps the carrier only by unfolding, so `map_id` is given as a term.
  exact (Submodule.map_id _).symm.trans h

/-- Induction along a composite is the composite of the inductions. -/
theorem induced_comp (F : TensorFiltration k L) (g : K →ₐc[k] L) (f : H →ₐc[k] K) :
    F.induced (g.comp f) = (F.induced g).induced f := by
  ext1
  funext M a
  have h := F.map_step_of_epi ((f.corestrictCompIso g).hom.app M) a
  rw [BialgHom.corestrictCompIso_hom_app_toLinearMap] at h
  -- Corestriction keeps the carrier only by unfolding, so `map_id` is given as a term.
  exact (Submodule.map_id _).symm.trans h

/-- **A tensor filtration over a quotient bialgebra is determined by the induced one.** In
particular, for a closed subgroup `K` of an affine group `G`, two tensor filtrations for `K` are
equal if they agree on the restrictions to `K` of the finite representations of `G`. -/
theorem induced_injective {f : H →ₐc[k] K} (hf : Function.Surjective f) :
    Function.Injective fun F : TensorFiltration k K ↦ F.induced f := by
  -- As vector spaces over `k`, the bialgebras `H` and `K` are additive groups.
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  let _ : AddCommGroup K := Module.addCommMonoidToAddCommGroup k
  intro F F' h
  ext1
  funext N a
  -- `N` is a quotient of a subobject `Z` of the corestriction of a comodule `Y` over `H`.
  obtain ⟨Y, Z, i, p, hi, hp⟩ :=
    CoalgHom.exists_mono_epi_of_surjective.{u, v, w, u} f.toCoalgHom hf N
  have hY : F.step ((FGComoduleCat.corestrict f.toCoalgHom).obj Y) a =
      F'.step ((FGComoduleCat.corestrict f.toCoalgHom).obj Y) a := by
    have := congrArg (fun E ↦ E.step Y a) h
    rwa [step_induced, step_induced] at this
  rw [← F.map_step_of_epi p, ← F'.map_step_of_epi p, ← F.comap_step_of_mono i,
    ← F'.comap_step_of_mono i, hY]

end TauCeti.TensorFiltration
