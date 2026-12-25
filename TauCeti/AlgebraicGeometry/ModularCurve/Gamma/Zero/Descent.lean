/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Descent
import TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Descent for the moduli problem `[Γ₀(N)]`

A `[Γ₀(N)]`-structure on an elliptic curve `E/S` is a cyclic subgroup of `E` of order `N`, that is,
an ideal sheaf on `E` with a certain property. Ideal sheaves descend along flat coverings, and so
does the property of cutting out a cyclic subgroup. No hypothesis is placed on `N`, which need not
be invertible on the base.

* Two cyclic subgroups of `E` are equal if they agree after flat base changes whose images cover `S`
  (`ModuliProblem.gammaZero_ext_of_forall_exists_flat`). So the presheaf `T ↦ [Γ₀(N)](E_T/T)` on
  schemes over `S` is separated for the fpqc topology
  (`ModuliProblem.isSeparated_fibre_gammaZero`).
* Let `X ⟶ Y` be an arrow of `Ell/B` whose morphism of bases is surjective, flat, quasi-compact and
  locally of finite presentation. A cyclic subgroup over `X` whose pull-backs along any two arrows
  `Z ⇉ X` equalised by `X ⟶ Y` agree comes from a unique cyclic subgroup over `Y`
  (`ModuliProblem.isSheafFor_gammaZero`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §§1 and 5.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.4 (the moduli problem
  `[Γ₀(N)]`).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}

/-- **Cyclic subgroups are determined on a flat covering of the base.** Two `[Γ₀(N)]`-structures on
`X = (E/S)` are equal if every point of `S` lies in the image of an arrow of `Ell/B` with flat
morphism of bases along which their pull-backs agree. -/
theorem gammaZero_ext_of_forall_exists_flat {X : EllObj B} {a b : (gammaZero B N).obj (op X)}
    (h : ∀ s : X.base, ∃ (Y : EllObj B) (f : Y ⟶ X), Flat f.base ∧ s ∈ Set.range f.base ∧
      (gammaZero B N).map f.op a = (gammaZero B N).map f.op b) : a = b := by
  apply (gammaZeroEquiv X).injective
  apply Subtype.ext
  refine Scheme.IdealSheafData.ext_of_forall_exists_flat_comap_eq fun e ↦ ?_
  obtain ⟨Y, f, hf, ⟨s, hs⟩, hab⟩ := h (X.curve.structureMap e)
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback f.isPullback e s hs.symm
  exact ⟨_, f.total, MorphismProperty.of_isPullback f.isPullback.flip hf, ⟨z, hz⟩, by
    rw [← gammaZeroEquiv_map, hab, gammaZeroEquiv_map]⟩

/-- For an object `(E/S)` of `Ell/B`, the presheaf `T ↦ [Γ₀(N)](E_T/T)` on schemes over `S` is
separated for the fpqc topology, and hence for every coarser one. -/
theorem isSeparated_fibre_gammaZero (X : EllObj B) :
    Presieve.IsSeparated (Scheme.fpqcTopology.over X.base) ((gammaZero B N).fibre X) := by
  refine fun T R hR x a b ha hb ↦ gammaZero_ext_of_forall_exists_flat
    (X := X.baseChangeFunctor.obj T) fun t ↦ ?_
  obtain ⟨U, k, hk, hRk, ht⟩ := Scheme.exists_flat_mem_range_of_mem_fpqcTopology
    ((GrothendieckTopology.mem_over_iff _ _).1 hR) t
  rw [Sieve.overEquiv_iff] at hRk
  exact ⟨_, X.baseChangeFunctor.map (Over.homMk k : Over.mk (k ≫ T.hom) ⟶ T),
    by rwa [EllObj.baseChangeFunctor_map_base], by rwa [EllObj.baseChangeFunctor_map_base],
    (ha _ hRk).trans (hb _ hRk).symm⟩

/-- **Cyclic subgroups descend along flat coverings.** The moduli problem `[Γ₀(N)]` satisfies the
sheaf condition for every arrow of `Ell/B` whose morphism of bases is surjective, flat,
quasi-compact and locally of finite presentation. -/
theorem isSheafFor_gammaZero {X Y : EllObj B} (f : X ⟶ Y) [Surjective f.base] [Flat f.base]
    [LocallyOfFinitePresentation f.base] [QuasiCompact f.base] :
    Presieve.IsSheafFor (gammaZero B N) (.singleton f) := by
  have : Surjective f.total := MorphismProperty.of_isPullback f.isPullback.flip ‹_›
  have : Flat f.total := MorphismProperty.of_isPullback f.isPullback.flip ‹_›
  have : QuasiCompact f.total := MorphismProperty.of_isPullback f.isPullback.flip ‹_›
  rw [Presieve.isSheafFor_singleton]
  intro c hc
  -- the kernel pair of `f` in `Ell/B`
  let w := Y.baseChangeFunctorHom (Over.mk (pullback.fst f.base f.base ≫ f.base))
  let p₁ := EllObj.Hom.lift f w (pullback.fst _ _) (EllObj.baseChangeFunctorHom_base _).symm
  let p₂ := EllObj.Hom.lift f w (pullback.snd _ _)
    (pullback.condition.symm.trans (Y.baseChangeFunctorHom_base (Over.mk _)).symm)
  have hp : p₁ ≫ f = p₂ ≫ f := (EllObj.Hom.lift_comp ..).trans (EllObj.Hom.lift_comp ..).symm
  have H : IsPullback p₁.total p₂.total f.total f.total := by
    have hb : IsPullback p₁.base p₂.base f.base f.base := by
      rw [show p₁.base = pullback.fst f.base f.base from EllObj.Hom.lift_base ..,
        show p₂.base = pullback.snd f.base f.base from EllObj.Hom.lift_base ..]
      exact .of_hasPullback f.base f.base
    have h₁ := p₁.isPullback.paste_vert hb
    refine .of_bot (h₁₁ := p₁.total) ?_ (congrArg EllObj.Hom.total hp) f.isPullback
    rw [f.total_structureMap, p₂.total_structureMap]
    exact h₁
  obtain ⟨I, hI⟩ := (Scheme.IdealSheafData.exists_comap_eq_iff_of_isPullback f.total H
    (J := (gammaZeroEquiv X c).val)).2 <| by
      rw [← gammaZeroEquiv_map p₁, ← gammaZeroEquiv_map p₂, hc p₁ p₂ hp]
  have hIc : Y.curve.IsCyclicSubgroup I N :=
    (EllipticCurveGeom.isCyclicSubgroup_comap_iff f.isPullback f.zero_total).1
      (hI ▸ (gammaZeroEquiv X c).property)
  refine ⟨(gammaZeroEquiv Y).symm ⟨I, hIc⟩, ?_, fun d hd ↦ ?_⟩
  · apply (gammaZeroEquiv X).injective
    apply Subtype.ext
    simpa using hI
  · apply (gammaZeroEquiv Y).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, ← Scheme.IdealSheafData.comap_inj_of_flat_of_surjective f.total, hI,
      ← gammaZeroEquiv_map, hd]

end TauCeti.AlgebraicGeometry.ModuliProblem
