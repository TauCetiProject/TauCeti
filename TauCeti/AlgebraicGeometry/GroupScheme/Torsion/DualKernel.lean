/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic

/-!
# Torsion and the kernel of the factorisation dual

For a degree `n` isogeny `f : A ⟶ B` of commutative group schemes, the restriction
`A[n] ⟶ ker f̂` is a base change of `f`. In particular, a section of the dual kernel
lifts fpqc-locally to an `n`-torsion section, with ambiguity exactly `ker f`.
This allows identities of pairings on the dual kernel to be tested on torsion sections
even when the degree is not invertible on the base.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}} {A B : CommGrp (Over S)}
  (f : A ⟶ B) [LocallyOfFinitePresentation f.hom.hom.hom.left] {n : ℕ}
  (hf : IsogenyOfDegree f.hom n)

/-- The restriction of an isogeny to torsion at its degree, valued in the dual kernel. -/
noncomputable def torsionToFactorisationDualKernel :
    torsion A n ⟶ kernel (factorisationDual f hf).hom :=
  kernel.lift _ (Grp.homMk (torsionι A n) ≫ f.hom) (by
    rw [Category.assoc, ← CommGrp.comp_hom, comp_factorisationDual]
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom, Grp.homMk_hom_hom, CommGrp.natCast_hom_hom_hom,
      MonObj.comp_pow, Category.comp_id]
    simpa [CategoryTheory.Hom.one_def] using torsionι_zpow A n)

/-- On the ambient group schemes the restriction acts by the original isogeny. -/
@[reassoc (attr := simp)]
theorem torsionToFactorisationDualKernel_ι :
    (torsionToFactorisationDualKernel f hf).hom.hom ≫
      (kernel.ι (factorisationDual f hf).hom).hom.hom = torsionι A n ≫ f.hom.hom.hom := by
  rw [← Grp.comp_hom_hom, torsionToFactorisationDualKernel, kernel.lift_ι,
    Grp.comp_hom_hom, Grp.homMk_hom_hom]

/-- The inverse image of the dual kernel under a degree `n` isogeny is `A[n]`. -/
theorem isPullback_torsionToFactorisationDualKernel :
    IsPullback (torsionι A n) (torsionToFactorisationDualKernel f hf).hom.hom
      f.hom.hom.hom (kernel.ι (factorisationDual f hf).hom).hom.hom := by
  refine (IsPullback.of_right ?_ (torsionToFactorisationDualKernel_ι f hf)
    (isPullback_kernel_hom (factorisationDual f hf).hom).flip).flip
  rw [← Grp.comp_hom_hom, ← CommGrp.comp_hom, comp_factorisationDual,
    CommGrp.natCast_hom_hom_hom]
  simpa using (isPullback_torsionι A n).flip

/-- The ambiguity in lifting a dual kernel section to torsion is the original kernel. -/
theorem isPullback_torsionLift_kernel_ι :
    IsPullback (torsionLift (n := n) (kernel.ι f.hom).hom.hom
      (by simpa using hf.kernel_ι_pow_eq_one)) (toUnit _)
      (torsionToFactorisationDualKernel f hf).hom.hom
      η[(kernel (factorisationDual f hf).hom).X] := by
  refine IsPullback.of_right ?_ ?_ (isPullback_torsionToFactorisationDualKernel f hf)
  · simpa using isPullback_kernel_hom f.hom
  · apply kernel_hom_ext
    simp [kernel_ι_comp_hom, CategoryTheory.Hom.one_def]

/-- The restriction to torsion is itself an isogeny of the same degree. -/
theorem isogenyOfDegree_torsionToFactorisationDualKernel :
    IsogenyOfDegree (torsionToFactorisationDualKernel f hf) n := by
  have h := (isPullback_torsionToFactorisationDualKernel f hf).map (Over.forget S)
  simp only [Over.forget_map] at h
  have := hf.isIsogeny.isFinite
  have := hf.isIsogeny.flat
  have := hf.isIsogeny.surjective
  have hq : IsIsogeny (torsionToFactorisationDualKernel f hf) :=
    (isIsogeny_iff _).mpr ⟨MorphismProperty.of_isPullback h inferInstance,
      MorphismProperty.of_isPullback h inferInstance,
      MorphismProperty.of_isPullback h inferInstance⟩
  refine ⟨hq, fun s ↦ ?_⟩
  have := hq.isFinite
  have := hq.flat
  rw [degree_eq_finrank, Scheme.Hom.finrank_of_isPullback _ _ _ _ h, finrank_hom_hom_left,
    hf.degree_eq]

/-- Restricting to torsion commutes with arbitrary base change under the canonical
comparisons for torsion and the kernel of the factorisation dual. -/
@[reassoc]
theorem torsionBaseChangeIso_hom_comp_torsionToFactorisationDualKernel
    {T : Scheme.{u}} (s : T ⟶ S)
    [LocallyOfFinitePresentation ((Over.pullback s).mapCommGrp.map f).hom.hom.hom.left] :
    (torsionBaseChangeIso A s n).hom ≫
        torsionToFactorisationDualKernel ((Over.pullback s).mapCommGrp.map f) (hf.baseChange s) =
      (Over.pullback s).mapGrp.map (torsionToFactorisationDualKernel f hf) ≫
        (kernelBaseChangeIso s (factorisationDual f hf).hom).hom ≫
        (kernelIsoOfEq (congrArg (fun k ↦ k.hom)
          (pullback_mapCommGrp_map_factorisationDual f s hf (hf.baseChange s)))).hom := by
  apply (cancel_mono (kernel.ι _)).mp
  -- The two functors on group objects agree on underlying arrows by definition.
  -- Reassociate explicitly across their different presentations of the dual kernel.
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (_ ≫= ((Category.assoc _ _ _).trans
    ((_ ≫= kernelIsoOfEq_hom_comp_ι _).trans (kernelBaseChangeIso_hom_comp_ι s _)))).symm
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom,
    torsionToFactorisationDualKernel_ι ((Over.pullback s).mapCommGrp.map f) (hf.baseChange s),
    torsionBaseChangeIso_hom_hom_hom_torsionι_assoc, Grp.comp_hom_hom]
  exact ((Over.pullback s).map_comp _ _).symm.trans <|
    (congrArg (Over.pullback s).map (torsionToFactorisationDualKernel_ι f hf).symm).trans
      ((Over.pullback s).map_comp _ _)

end TauCeti.GroupScheme
