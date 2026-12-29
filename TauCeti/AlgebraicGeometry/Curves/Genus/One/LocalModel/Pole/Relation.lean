/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation
public import TauCeti.AlgebraicGeometry.Curves.Genus.One.SectionPowers

/-!
# Lifting weighted equations from the closed fibre of a genus-one family

Over a Noetherian local ring, use the line bundle `𝒪(s)` of the marked section `s`.
If the six weight-six monomials form a basis on the closed fibre, cohomology and base change
lift this basis and give a unique global equation for the square of the weight-three section.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  (hg : fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj (X ↘ Spec (.of R)) 1
    (IsLocalRing.closedPoint R) = 1)

include hg

/-- Over a Noetherian local ring, if the six weighted monomials restrict to a basis on
the closed fibre, they form a basis over the base ring and the square of the weight-three
section has a unique expansion in this basis. -/
theorem exists_basis_and_existsUnique_weierstrassPoleRelation
    {Y : Scheme.{u}} [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of (IsLocalRing.ResidueField R))) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (z : Γ((sectionDivisorLineBundle hs 1).obj, ⊤))
    (x : Γ(tensorPow (sectionDivisorLineBundle hs 1).obj 2, ⊤))
    (y : Γ(tensorPow (sectionDivisorLineBundle hs 1).obj 3, ⊤)) :
    let M : X.Modules := tensorPow (sectionDivisorLineBundle hs 1).obj 6
    let v (i : Fin 6) := (cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i)
    ∀ (b : Module.Basis (Fin 6) (IsLocalRing.ResidueField R)
      (Cohomology ((Scheme.Modules.pullback g).obj M) 0)),
      (∀ i, g.cohomologyPullback M 0 (v i) = b i) →
      (∃ B : Module.Basis (Fin 6) R (Cohomology M 0), ∀ i, B i = v i) ∧
        ∃! c : Fin 6 → R, mulTensorPowSections y y = ∑ i,
          baseRingToGlobalSections R X (c i) • weierstrassPoleMonomials z x y i := by
  intro M v b hb
  let y' := (cohomologyZeroEquiv M).symm (mulTensorPowSections y y)
  obtain ⟨_, _, _, _, hbc⟩ :=
    finite_and_projective_and_subsingleton_cohomology_sectionDivisorLineBundle_of_genus_eq_one
      hs (fun p hp ↦ by
        have he : p = IsLocalRing.closedPoint R :=
          PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hp)
        rwa [he]) 6 (by decide)
  obtain ⟨e⟩ := nonempty_iso_sectionDivisorLineBundle_tensorPow hs 6
  let f := cohomologyBaseLinearEquivOfIso R e 0
  have : Module.Finite R (Cohomology (X := X) M 0) := Module.Finite.equiv f
  have : Module.Projective R (Cohomology (X := X) M 0) := Module.Projective.of_equiv' f
  have hf := bijective_cohomologyBaseChange_of_iso _ e 0 (hbc _ Y g H)
  obtain ⟨b', hb'⟩ := exists_basis_of_cohomology_closedFiber _ M 0 hf.1 v b hb
  let σ := cohomologyZeroBaseLinearEquiv R X M
  have hσ (i : Fin 6) : σ (b' i) = weierstrassPoleMonomials z x y i := by
    rw [hb' i]
    exact (cohomologyZeroBaseLinearEquiv_apply R X M _).trans
      ((cohomologyZeroEquiv M).apply_symm_apply _)
  let c (i : Fin 6) := b'.repr y' i
  have hsum (d : Fin 6 → R) : σ (∑ i, d i • b' i) =
      ∑ i, baseRingToGlobalSections R X (d i) • weierstrassPoleMonomials z x y i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [σ.map_smul, base_smul_globalSections, hσ]
  have hy : σ y' = mulTensorPowSections y y :=
    (cohomologyZeroBaseLinearEquiv_apply R X M _).trans
      ((cohomologyZeroEquiv M).apply_symm_apply _)
  refine ⟨⟨b', hb'⟩, c, ?_, ?_⟩
  · exact (hy.symm.trans (congrArg σ (b'.sum_repr y')).symm).trans (hsum c)
  · intro d hd
    have h : ∑ i, d i • b' i = y' := σ.injective ((hsum d).trans (hd.symm.trans hy.symm))
    funext i
    simp only [c, ← h, b'.repr_sum_self]

end TauCeti.AlgebraicGeometry
