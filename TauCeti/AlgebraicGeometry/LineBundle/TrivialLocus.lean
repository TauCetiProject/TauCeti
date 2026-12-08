/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The locus where a line bundle is trivial on the fibres

Let `R` be a Noetherian ring and `X` a scheme proper over `Spec R` whose fibres
`X_p = X ×_R κ(p)` are integral, and let `L` be a line bundle on `X` that is flat over `R`, as
every line bundle is when `X` is flat over `R`. The set of primes `p` of `R` at which the
restriction of `L` to the fibre `X_p` is trivial is closed in `Spec R`
(`TauCeti.AlgebraicGeometry.isClosed_setOf_pullback_mk_eq_one`). This is the first half of the
seesaw theorem.

The proof combines two facts. On an integral scheme proper over a field, a line bundle is
trivial exactly when both it and its dual have a nonzero global section
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField`): the
product of the two sections is a nonzero, hence invertible, constant. So the locus is the
intersection of the loci where `H⁰(X_p, L_p)` and `H⁰(X_p, L_p^∨)` are nonzero, and both are
closed by the semicontinuity theorem
(`TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber`).

For a geometrically integral morphism every fibre is integral, which gives the form
`TauCeti.AlgebraicGeometry.isClosed_setOf_pullback_mk_eq_one_of_geometricallyIntegral`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.flat_base_stalk_of_isInvertible_of_flat`: flatness over the
  base of the stalk of one invertible sheaf passes to every other invertible sheaf;
* `TauCeti.AlgebraicGeometry.isClosed_setOf_pullback_mk_eq_one`: the trivial locus of a line
  bundle on the fibres of a proper family with integral fibres is closed;
* `TauCeti.AlgebraicGeometry.isClosed_setOf_pullback_mk_eq_one_of_geometricallyIntegral`: the
  same for a geometrically integral family.

## References

* D. Mumford, *Abelian Varieties*, §5, Corollary 6 (the seesaw theorem).
* J. S. Milne, *Abelian Varieties* (2008), I, §5, the seesaw principle.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The stalks of two invertible sheaves at a point are isomorphic modules over the local ring,
so one of them is flat over the base ring exactly when the other is. -/
theorem flat_base_stalk_of_isInvertible_of_flat (M N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] (x : X)
    [Module.Flat R (M.presheaf.stalk x)] : Module.Flat R (N.presheaf.stalk x) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible M x
  obtain ⟨e'⟩ := nonempty_linearEquiv_stalk_of_isInvertible N x
  exact Module.Flat.of_linearEquiv ((e.symm.trans e').restrictScalars R).symm

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **The trivial locus is closed.** Let `R` be a Noetherian ring and `X` a scheme proper over
`Spec R` whose fibres `X_p = X ×_R κ(p)` are integral. For a line bundle `L` on `X` flat over
`R`, the set of primes `p` such that the restriction of `L` to `X_p` is trivial is closed in
`Spec R`. -/
theorem isClosed_setOf_pullback_mk_eq_one [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))]
    (hX : ∀ p : PrimeSpectrum R, IsIntegral (pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))))
    (L : InvertibleSheaf X) (hL : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x)) :
    IsClosed {p : PrimeSpectrum R | LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        (LineBundleClass.mk L) = 1} := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have hdual (x : X) : Module.Flat R ((InvertibleSheaf.dual L).obj.presheaf.stalk x) :=
    have := hL x
    flat_base_stalk_of_isInvertible_of_flat L.obj _ x
  -- The loci where `H⁰` of `L` and of its dual are nonzero on the fibre are closed.
  have h₁ := upperSemicontinuous_finrank_cohomology_fiber L.obj hL
    (finite_cohomology_of_isProper R L.obj) 0
  have h₂ := upperSemicontinuous_finrank_cohomology_fiber (InvertibleSheaf.dual L).obj hdual
    (finite_cohomology_of_isProper R _) 0
  convert (UpperSemicontinuous.isClosed_preimage h₁ 1).inter
    (UpperSemicontinuous.isClosed_preimage h₂ 1) using 1
  -- On each fibre, triviality is the nonvanishing of both spaces of sections.
  ext p
  let K := p.asIdeal.ResidueField
  let g := pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  have := hX p
  have : IsProper (pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R K)))
      ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.snd _ _))
  have hK := Scheme.isField_globalSections_of_isReduced_of_connectedSpace
    (pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R K)))) K
  have hinv : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L) *
      LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (InvertibleSheaf.dual L)) = 1 := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mul, ← LineBundleClass.inv_mk, mul_inv_cancel,
      LineBundleClass.pullback_one]
  simp only [Set.mem_ofPred_eq, LineBundleClass.pullback_mk, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_Ici, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero]
  exact (InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField hK hinv).trans
    (and_congr (finrank_cohomology_zero_pos_iff_of_isProper K _).symm
      (finrank_cohomology_zero_pos_iff_of_isProper K _).symm)

/-- **The trivial locus is closed, geometrically integral form.** For a scheme `X` proper and
geometrically integral over the spectrum of a Noetherian ring `R` and a line bundle `L` on `X`
flat over `R`, the set of primes `p` such that the restriction of `L` to the fibre
`X ×_R κ(p)` is trivial is closed in `Spec R`. -/
theorem isClosed_setOf_pullback_mk_eq_one_of_geometricallyIntegral [IsNoetherianRing R]
    [IsProper (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x)) :
    IsClosed {p : PrimeSpectrum R | LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        (LineBundleClass.mk L) = 1} :=
  isClosed_setOf_pullback_mk_eq_one
    (fun _ ↦ GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)) L hL

end TauCeti.AlgebraicGeometry
