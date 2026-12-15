/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel

/-!
# Quotients by kernels of homomorphisms of abelian varieties

A surjective homomorphism `f : A ⟶ B` of abelian varieties over a field exhibits `B` as the
quotient of `A` by the scheme-theoretic kernel of `f`: a homomorphism out of `A` factors uniquely
through `f` exactly when it vanishes on that kernel
(`TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero`). This
holds even when the kernel is not reduced.

The proof applies the cokernel property of quasi-compact faithfully flat homomorphisms of group
schemes, `TauCeti.GroupScheme.isColimitKernelCofork`, through the fully faithful functor from
abelian varieties to group schemes over `Spec K`
(`TauCeti.GroupScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero_of_fullyFaithful`). The
homomorphism `f` is proper, hence quasi-compact, and it is flat because it is surjective
(`TauCeti.AlgebraicGeometry.AbelianVariety.flat_of_surjective`). The counterpart for faithfully
flat homomorphisms of abelian schemes is
`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4, for quotients of group
  schemes by kernels of faithfully flat homomorphisms.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-- **Factorization through a surjective homomorphism.** A homomorphism `g : A ⟶ C` of abelian
varieties factors through a surjective homomorphism `f : A ⟶ B` if and only if it vanishes on the
scheme-theoretic kernel of `f`; the factorization is then unique. Thus `B` is the quotient of `A`
by the scheme-theoretic kernel of `f`, even when that kernel is not reduced. The counterpart for
abelian schemes is
`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero`. -/
theorem existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero (f : A ⟶ B) (g : A ⟶ C)
    [Surjective (Hom.toSchemeHom f)] :
    (∃! h : B ⟶ C, f ≫ h = g) ↔ kernel.ι f.hom.hom ≫ g.hom.hom = 0 := by
  -- The fully faithful functor to group schemes over `Spec K`; it sends `f` to `f.hom.hom`.
  let F := inducedFunctor (fun A : AbelianVariety K ↦ CommGrp.mk A.toOver) ⋙
    CommGrp.forget₂Grp _
  have hF {X Y : AbelianVariety K} (u : X ⟶ Y) : F.map u = u.hom.hom := Grp.hom_ext _ _ <| by
    simp only [F, Functor.comp_map, inducedFunctor_map, CommGrp.forget₂Grp_map_hom]
  have : Flat (F.map f).hom.hom.left := by
    rw [hF, ← toSchemeHom_eq_hom_hom_hom_hom_left]
    exact flat_of_surjective f
  have : IsProper (F.map f).hom.hom.left := by
    rw [hF, ← toSchemeHom_eq_hom_hom_hom_hom_left]
    exact isProper_toSchemeHom f
  have : Surjective (F.map f).hom.hom.left := by
    rwa [hF, ← toSchemeHom_eq_hom_hom_hom_hom_left]
  rw [GroupScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero_of_fullyFaithful (F := F)
    ((fullyFaithfulInducedFunctor _).comp (CommGrp.fullyFaithfulForget₂Grp _)) f g]
  -- After rewriting the morphisms, the two sides differ only in how the objects are written:
  -- `F.obj X` is by definition `X` viewed as a group scheme.
  rw [hF, hF]
  exact Iff.rfl

end TauCeti.AlgebraicGeometry.AbelianVariety
