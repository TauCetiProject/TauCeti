/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
-- Use the kernel presentations of torsion and its base-change comparison in the proofs below.
import all TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic

/-!
# Torsion and the kernel of the factorisation dual

For a degree `n` isogeny `f : A ⟶ B` of commutative group schemes, the restriction
`A[n] ⟶ ker f̂` is a base change of `f`. In particular, a section of the dual kernel
lifts fpqc-locally to an `n`-torsion section, with ambiguity exactly `ker f`.
This allows identities of pairings on the dual kernel to be tested on torsion sections
even when the degree is not invertible on the base.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.8.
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
  kernel.map ((n : ℤ) : End A).asHom.hom
    (factorisationDual f hf).hom f.hom (𝟙 _) (by
      rw [Category.comp_id, ← CommGrp.comp_hom, comp_factorisationDual, Int.cast_natCast])

/-- On the ambient group schemes the restriction acts by the original isogeny. -/
@[reassoc (attr := simp)]
theorem torsionToFactorisationDualKernel_ι :
    (torsionToFactorisationDualKernel f hf).hom.hom ≫
      (kernel.ι (factorisationDual f hf).hom).hom.hom = torsionι A n ≫ f.hom.hom.hom := by
  -- In torsionι, applying forget₂Grp to multiplication by n gives its underlying
  -- group homomorphism by definition, so the two kernel inclusions coincide.
  erw [← Grp.comp_hom_hom, torsionToFactorisationDualKernel, kernel.map, kernel.lift_ι,
    Grp.comp_hom_hom]
  rfl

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
    IsogenyOfDegree (torsionToFactorisationDualKernel f hf) n :=
  hf.of_isPullback (isPullback_torsionToFactorisationDualKernel f hf)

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
  unfold torsionBaseChangeIso torsionToFactorisationDualKernel
  refine (Category.assoc _ _ _).trans ((Iso.eq_inv_comp _).mp ?_)
  refine Eq.trans ?_ (kernelMap_comp_kernelBaseChangeIso_inv_assoc s ((n : ℤ) : End A).asHom.hom
    (factorisationDual f hf).hom f.hom (𝟙 _) _ _)
  refine Eq.trans ?_ (_ ≫= (Iso.inv_hom_id_assoc _ _).symm)
  -- Both functors pull back the same underlying group homomorphism.
  have hmap : ((Over.pullback s).mapCommGrp.map f).hom =
      (Over.pullback s).mapGrp.map f.hom := rfl
  apply (cancel_mono (kernel.ι _)).mp
  erw [Category.assoc, kernel.lift_ι, kernelIsoOfEq_hom_comp_ι_assoc, Category.assoc,
    kernelIsoOfEq_hom_comp_ι, kernel.lift_ι, hmap]
  -- As for torsionι, forget₂Grp.map on multiplication by n reduces to .hom.
  rfl

end TauCeti.GroupScheme
