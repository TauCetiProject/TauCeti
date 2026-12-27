/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Sections

/-!
# Lifting weighted equations from the closed fibre of a subgroup quotient

We identify the line bundle of the multiple `n[0]` with a tensor power of the pole line bundle.
If the six weight-six monomials form a basis on the closed fibre, cohomology and base change
lift this basis and give a unique global equation for the square of the weight-three section.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

/-- The two realizations of a multiple of the origin, as the dual ideal of the
thickening and as the tensor power used to multiply sections, are isomorphic. -/
theorem nonempty_iso_zeroDivisorLineBundle_tensorPow {S : Scheme.{u}}
    {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I)
    (n : ℕ) :
    Nonempty ((Q.zeroDivisorLineBundle n).obj ≅
      tensorPow (C := Q.carrier.Modules) (Q.zeroDivisorLineBundle 1).obj n) := by
  let L := Q.zeroDivisorLineBundle 1
  exact LineBundleClass.mk_eq_mk_iff.mp ((mk_sectionDivisorLineBundle Q.zero_structureMap n).trans
    (LineBundleClass.mk_objTensorPow L n).symm)

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {E : EllipticCurveGeom (Spec (.of R))} {I : E.carrier.IdealSheafData}
  (Q : E.SubgroupQuotient I) [IsNoetherianRing R]

/-- If the six weighted pole monomials restrict to a basis on the closed fibre, the
global weighted square of the degree-three section has a unique expansion in them.
The expansion is an actual equality of global sections over the base ring. -/
theorem exists_weighted_pole_relation
    {Y : Scheme.{u}} [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))] {g : Y ⟶ Q.carrier}
    (H : IsPullback g (Y ↘ Spec (.of (IsLocalRing.ResidueField R))) Q.structureMap
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (z : Γ((Q.zeroDivisorLineBundle 1).obj, ⊤))
    (x : Γ(tensorPow (Q.zeroDivisorLineBundle 1).obj 2, ⊤))
    (y : Γ(tensorPow (Q.zeroDivisorLineBundle 1).obj 3, ⊤)) :
    letI : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
    let M : Q.carrier.Modules := tensorPow (Q.zeroDivisorLineBundle 1).obj 6
    let v (i : Fin 6) := (cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i)
    ∀ (b : Module.Basis (Fin 6) (IsLocalRing.ResidueField R)
      (Cohomology ((Scheme.Modules.pullback g).obj M) 0)),
      (∀ i, g.cohomologyPullback M 0 (v i) = b i) →
      ∃! c : Fin 6 → R, mulTensorPowSections y y = ∑ i,
        baseRingToGlobalSections R Q.carrier (c i) • weierstrassPoleMonomials z x y i := by
  let : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
  intro M v b hb
  let y' := (cohomologyZeroEquiv M).symm (mulTensorPowSections y y)
  obtain ⟨_, _, _, _, hbc⟩ := Q.cohomology_zeroDivisorLineBundle 6 (by decide)
  obtain ⟨e⟩ := Q.nonempty_iso_zeroDivisorLineBundle_tensorPow 6
  let f := cohomologyBaseLinearEquivOfIso R e 0
  have : Module.Finite R (Cohomology (X := Q.carrier) M 0) := Module.Finite.equiv f
  have : Module.Projective R (Cohomology (X := Q.carrier) M 0) := Module.Projective.of_equiv' f
  have hf := bijective_cohomologyBaseChange_of_iso _ e 0 (hbc _ Y g H)
  obtain ⟨b', hb'⟩ := exists_basis_of_cohomology_closedFiber _ M 0 hf.1 v b hb
  let σ := cohomologyZeroBaseLinearEquiv R Q.carrier M
  have hσ (i : Fin 6) : σ (b' i) = weierstrassPoleMonomials z x y i := by
    rw [hb' i]
    exact (cohomologyZeroBaseLinearEquiv_apply R Q.carrier M _).trans
      ((cohomologyZeroEquiv M).apply_symm_apply _)
  let c (i : Fin 6) := b'.repr y' i
  have hsum (d : Fin 6 → R) : σ (∑ i, d i • b' i) =
      ∑ i, baseRingToGlobalSections R Q.carrier (d i) • weierstrassPoleMonomials z x y i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [σ.map_smul, base_smul_globalSections, hσ]
  have hy : σ y' = mulTensorPowSections y y :=
    (cohomologyZeroBaseLinearEquiv_apply R Q.carrier M _).trans
      ((cohomologyZeroEquiv M).apply_symm_apply _)
  refine ⟨c, ?_, ?_⟩
  · exact (hy.symm.trans (congrArg σ (b'.sum_repr y')).symm).trans (hsum c)
  · intro d hd
    have h : ∑ i, d i • b' i = y' := σ.injective ((hsum d).trans (hd.symm.trans hy.symm))
    have h' : b'.equivFun.symm d = y' := (b'.equivFun_symm_apply d).trans h
    exact (b'.equivFun.apply_symm_apply d).symm.trans
      ((congrArg b'.equivFun h').trans (b'.equivFun_apply y'))

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
