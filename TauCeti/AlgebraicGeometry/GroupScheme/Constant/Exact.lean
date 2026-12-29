/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Sections
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel

/-!
# Kernels and power maps of constant group schemes over a base

Let `S` be a scheme. The constant group scheme `G_S` of a finite group `G` is a left exact functor
of `G`: if `i : K →* G` is injective with image the kernel of `φ : G →* H`, then
`i_S : K_S ⟶ G_S` is a kernel of `φ_S : G_S ⟶ H_S` in the category of group schemes over `S`
(`TauCeti.GroupScheme.isKernelConstantMapOfRangeEqKer`). Over `Spec ℤ` this is
`TauCeti.ConstantGroup.isPullback_groupSchemeMap_of_range_eq_ker`, and base change along
`S ⟶ Spec ℤ` preserves finite limits.

For a finite commutative group `G`, the `n`-th power map `g ↦ gⁿ` of `G` induces the `n`-th power
map of `G_S` (`TauCeti.GroupScheme.constantMap_zpowGroupHom`): both agree on the section at every
element of `G`. Hence the `n`-torsion of `G_S`, the fibre of its `n`-th power map over the unit
section, is the constant group scheme of the `n`-torsion of `G`
(`TauCeti.GroupScheme.isPullback_constantMap_zpow_of_range_eq_ker`). For `ℤ/p^v ⊂ ℤ/p^{v+1}` this
says that `(ℤ/p^v)_S` is the `p^v`-torsion of `(ℤ/p^{v+1})_S`, the levels of the constant
`p`-divisible group `ℚ_p/ℤ_p`.

## Main declarations

* `TauCeti.GroupScheme.constantMap_comp_constantMap_eq_zero`: `i_S ≫ φ_S` is trivial when
  `φ ∘ i` is.
* `TauCeti.GroupScheme.isKernelConstantMapOfRangeEqKer`: `i_S` is a kernel of `φ_S`.
* `TauCeti.GroupScheme.constantMap_zpowGroupHom`: the power maps of `G` induce those of `G_S`.
* `TauCeti.GroupScheme.isPullback_constantMap_zpow_of_range_eq_ker`: the `n`-torsion of `G_S`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. I, 4.1: constant group
  schemes over a base.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) {G H K : Type u} [Group G] [Finite G] [Group H] [Finite H]
  [Group K] [Finite K]

/-- For `i : K →* G` injective with image `ker φ`, the square formed by `i_S`, `φ_S` and the unit
section of `H_S` is a pullback of group schemes over `S`: it is the base change of the square
over `Spec ℤ`, whose corner is the base change of the trivial group, a zero object. -/
private theorem isPullback_constantMap_of_range_eq_ker {i : K →* G} {φ : G →* H}
    (hi : Function.Injective i) (h : i.range = φ.ker) :
    IsPullback (constantMap S i)
      (0 : constant S K ⟶ (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
        (Grp.trivial _))
      (constantMap S φ)
      (0 : (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj (Grp.trivial _) ⟶
        constant S H) := by
  have hsq := (ConstantGroup.isPullback_groupSchemeMap_of_range_eq_ker (ULift.{u} ℤ) hi h).map
    (Over.pullback (specULiftZIsTerminal.from S)).mapGrp
  rw [Functor.map_zero, Functor.map_zero] at hsq
  rwa [constantMap_def, constantMap_def]

/-- If `φ ∘ i` is trivial, then `i_S ≫ φ_S : K_S ⟶ H_S` is the trivial homomorphism. -/
theorem constantMap_comp_constantMap_eq_zero {i : K →* G} {φ : G →* H} (h : φ.comp i = 1) :
    constantMap S i ≫ constantMap S φ = 0 := by
  -- `i` factors through the inclusion of `ker φ`, whose constant group scheme is the kernel
  have hi : i = φ.ker.subtype.comp (i.codRestrict φ.ker fun k ↦ DFunLike.congr_fun h k) :=
    MonoidHom.ext fun _ ↦ rfl
  rw [hi, constantMap_comp, Category.assoc,
    (isPullback_constantMap_of_range_eq_ker S φ.ker.subtype_injective φ.ker.range_subtype).w,
    zero_comp, comp_zero]

/-- **The kernel of a homomorphism of constant group schemes.** For `i : K →* G` injective with
image the kernel of `φ : G →* H`, the homomorphism `i_S : K_S ⟶ G_S` is a kernel of
`φ_S : G_S ⟶ H_S` in the category of group schemes over `S`. -/
noncomputable def isKernelConstantMapOfRangeEqKer {i : K →* G} {φ : G →* H}
    (hi : Function.Injective i) (h : i.range = φ.ker) :
    IsLimit (KernelFork.ofι (constantMap S i)
      (constantMap_comp_constantMap_eq_zero S (MonoidHom.ext fun k ↦
        (MonoidHom.mem_ker).1 (h ▸ MonoidHom.mem_range.2 ⟨k, rfl⟩)))) :=
  (isPullback_constantMap_of_range_eq_ker S hi h).isLimitKernelForkOfIsZero
    (Functor.map_isZero _ (Grp.isZero_trivial _))

/-- **The `n`-th power map of `G` induces the `n`-th power map of `G_S`**, for a finite commutative
group `G` and any integer `n`. -/
theorem constantMap_zpowGroupHom {G : Type u} [CommGroup G] [Finite G] (n : ℤ) :
    (constantMap S (zpowGroupHom n : G →* G)).hom.hom = 𝟙 (constant S G).X ^ n :=
  constant_hom_ext fun g ↦ by
    rw [constantSection_comp_constantMap, zpowGroupHom_apply, map_zpow, GrpObj.comp_zpow,
      Category.comp_id]

/-- **The `n`-torsion of a constant group scheme.** For a finite commutative group `G` and an
injective `i : K →* G` whose image is the kernel of `g ↦ gⁿ`, the homomorphism `i_S : K_S ⟶ G_S`
is the fibre of the `n`-th power map of `G_S` over its unit section, as a square of schemes over
`S`. -/
theorem isPullback_constantMap_zpow_of_range_eq_ker {G : Type u} [CommGroup G] [Finite G]
    {i : K →* G} (hi : Function.Injective i) {n : ℤ} (h : i.range = (zpowGroupHom n : G →* G).ker) :
    IsPullback (constantMap S i).hom.hom (CartesianMonoidalCategory.toUnit (constant S K).X)
      (𝟙 (constant S G).X ^ n) η[(constant S G).X] := by
  -- `i_S` is a kernel of the `n`-th power map; compare it with the categorical kernel, which is
  -- the fibre over the unit section
  have hk := isKernelConstantMapOfRangeEqKer S hi h
  let e := hk.conePointUniqueUpToIso (kernelIsKernel (constantMap S (zpowGroupHom n : G →* G)))
  have he : e.inv ≫ constantMap S i = kernel.ι _ := by
    rw [Iso.inv_comp_eq]
    exact (hk.conePointUniqueUpToIso_hom_comp _ WalkingParallelPair.zero).symm
  rw [← constantMap_zpowGroupHom]
  exact (isPullback_kernel_hom _).of_iso ((Grp.forget _).mapIso e.symm) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simpa using (congrArg (fun f ↦ f.hom.hom) he).symm) (by simp) (by simp)
    (by simp)

end TauCeti.GroupScheme
