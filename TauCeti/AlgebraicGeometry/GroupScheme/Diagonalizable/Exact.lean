/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Finiteness
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Exact
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Power
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel

/-!
# Exactness of diagonalizable group schemes over a base

The diagonalizable group scheme `D_S(M)` of `TauCeti.GroupScheme.diagonalizable` is a
contravariant exact functor of the finitely generated abelian group `M`, over every base scheme
`S`:

* for `φ : N →+ M` injective, `D(φ) : D_S(M) ⟶ D_S(N)` is flat and surjective, that is,
  faithfully flat;
* for `N → M → P → 0` exact, `D(ψ) : D_S(P) ⟶ D_S(M)` is the kernel of `D(φ)` in the category of
  group schemes over `S`; in particular the kernel of `D(φ)` is `D_S(M ⧸ φ.range)`, embedded by
  the quotient map.

So a short exact sequence `0 → L → M → P → 0` gives a kernel `D(P) ⟶ D(M)` of the faithfully
flat `D(M) ⟶ D(L)`. For the multiplication by `n ≠ 0` on `ℤ`, this says that `t ↦ tⁿ` is a
faithfully flat endomorphism of `𝔾_m = D_S(ℤ)` with kernel `D_S(ℤ/n)`, whether or not `n` is
invertible on `S`. The kernel statement needs no injectivity: for `φ : ℤ → 0`, `D(φ)` is the unit
section `S ⟶ 𝔾_m`, with kernel `D_S(0)`, and it is not flat in general.

Taking `φ` to be multiplication by `n` on `M`, the `n`-torsion of `D_S(M)`, the fibre of its
`n`-th power map over the unit section, is `D_S(P)` for any quotient `M → P` with kernel `nM`; for
`M = ℤ/N` and `n` dividing `N` this says that `μ_n ⊂ μ_N` is the `n`-torsion of `μ_N`.

Over `Spec ℤ` these are `TauCeti.DiagonalizableGroup.flat_groupSchemeMap_of_injective`,
`TauCeti.DiagonalizableGroup.surjective_groupSchemeMap_of_injective` and
`TauCeti.DiagonalizableGroup.isPullback_groupSchemeMap_of_exact`; base change along
`S ⟶ Spec ℤ` preserves flat and surjective morphisms and finite limits.

## Main declarations

* `TauCeti.GroupScheme.flat_diagonalizableMap` and
  `TauCeti.GroupScheme.surjective_diagonalizableMap`: `D(φ)` is faithfully flat for `φ`
  injective.
* `TauCeti.GroupScheme.diagonalizableMap_comp_diagonalizableMap_eq_zero`: `D(ψ) ≫ D(φ)` is
  trivial when `ψ ∘ φ = 0`.
* `TauCeti.GroupScheme.isKernelDiagonalizableMapOfExact`: `D(ψ)` is a kernel of `D(φ)` for
  `N → M → P → 0` exact.
* `TauCeti.GroupScheme.isKernelDiagonalizableMap`: `D_S(M ⧸ φ.range) ⟶ D_S(M)` is a kernel of
  `D(φ)`.
* `TauCeti.GroupScheme.isPullback_diagonalizableMap_pow_of_exact`: for `M → P → 0` with kernel
  `nM`, `D(P) ⟶ D(M)` is the fibre of the `n`-th power map of `D_S(M)` over the unit section.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. VIII, 3.1 and 3.2 a).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) {M N P : Type u} [AddCommGroup M] [AddGroup.FG M]
  [AddCommGroup N] [AddGroup.FG N] [AddCommGroup P] [AddGroup.FG P]

/-- For `φ : N →+ M` injective, `D(φ) : D_S(M) ⟶ D_S(N)` is flat. -/
theorem flat_diagonalizableMap {φ : N →+ M} (hφ : Function.Injective φ) :
    Flat (diagonalizableMap S φ).hom.hom.left := by
  rw [diagonalizableMap_def, Functor.mapGrp_map_hom_hom]
  exact MorphismProperty.overPullbackMap _ _
    (DiagonalizableGroup.flat_groupSchemeMap_of_injective _ _ hφ)

/-- For `φ : N →+ M` injective, `D(φ) : D_S(M) ⟶ D_S(N)` is surjective. -/
theorem surjective_diagonalizableMap {φ : N →+ M} (hφ : Function.Injective φ) :
    Surjective (diagonalizableMap S φ).hom.hom.left := by
  rw [diagonalizableMap_def, Functor.mapGrp_map_hom_hom]
  exact MorphismProperty.overPullbackMap _ _
    (DiagonalizableGroup.surjective_groupSchemeMap_of_injective _ _ hφ)

/-- For `N → M → P → 0` exact, the square formed by `D(ψ) : D_S(P) ⟶ D_S(M)`, `D(φ)` and the
unit section of `D_S(N)` is a pullback: it is the base change of the square over `Spec ℤ`, whose
corner is the base change of the trivial group, a zero object. -/
private theorem isPullback_diagonalizableMap_of_exact {φ : N →+ M} {ψ : M →+ P}
    (hψ : Function.Surjective ψ) (h : Function.Exact φ ψ) :
    IsPullback (diagonalizableMap S ψ)
      (0 : diagonalizable S P ⟶ (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
        (Grp.trivial _))
      (diagonalizableMap S φ)
      (0 : (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj (Grp.trivial _) ⟶
        diagonalizable S N) := by
  have hsq := (DiagonalizableGroup.isPullback_groupSchemeMap_of_exact (ULift.{u} ℤ)
    (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative φ))
    (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative ψ)) hψ
    (by rw [FGCommGrpCat.hom_hom_ofHom, FGCommGrpCat.hom_hom_ofHom,
      MonoidHom.coe_toMultiplicative_range, MonoidHom.coe_toMultiplicative_ker,
      AddMonoidHom.exact_iff.1 h])).map (Over.pullback (specULiftZIsTerminal.from S)).mapGrp
  rw [Functor.map_zero, Functor.map_zero] at hsq
  rwa [diagonalizableMap_def, diagonalizableMap_def]

/-- If `ψ ∘ φ = 0`, then `D(ψ) ≫ D(φ) : D_S(P) ⟶ D_S(N)` is the trivial homomorphism. -/
theorem diagonalizableMap_comp_diagonalizableMap_eq_zero {φ : N →+ M} {ψ : M →+ P}
    (h : ψ.comp φ = 0) : diagonalizableMap S ψ ≫ diagonalizableMap S φ = 0 := by
  -- `ψ` factors through the quotient `M ⧸ φ.range`, whose `D` is the kernel of `D(φ)`.
  have hle : φ.range ≤ ψ.ker := by
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x
  rw [← QuotientAddGroup.lift_comp_mk' φ.range ψ hle, diagonalizableMap_comp, Category.assoc,
    (isPullback_diagonalizableMap_of_exact S (QuotientAddGroup.mk'_surjective φ.range)
      (AddMonoidHom.exact_iff.2 (QuotientAddGroup.ker_mk' φ.range))).w,
    zero_comp, comp_zero]

/-- For `N → M → P → 0` exact, `D(ψ) : D_S(P) ⟶ D_S(M)` is a kernel of
`D(φ) : D_S(M) ⟶ D_S(N)` in the category of group schemes over `S`. -/
noncomputable def isKernelDiagonalizableMapOfExact {φ : N →+ M} {ψ : M →+ P}
    (hψ : Function.Surjective ψ) (h : Function.Exact φ ψ) :
    IsLimit (KernelFork.ofι (diagonalizableMap S ψ)
      (diagonalizableMap_comp_diagonalizableMap_eq_zero S h.addMonoidHom_comp_eq_zero)) :=
  (isPullback_diagonalizableMap_of_exact S hψ h).isLimitKernelForkOfIsZero
    (Functor.map_isZero _ (Grp.isZero_trivial _))

/-- The kernel of `D(φ) : D_S(M) ⟶ D_S(N)` is `D_S(M ⧸ φ.range)`, embedded by the homomorphism
induced by the quotient map `M → M ⧸ φ.range`. -/
noncomputable def isKernelDiagonalizableMap (φ : N →+ M) :
    IsLimit (KernelFork.ofι (diagonalizableMap S (QuotientAddGroup.mk' φ.range))
      (diagonalizableMap_comp_diagonalizableMap_eq_zero S
        (AddMonoidHom.exact_iff.2 (QuotientAddGroup.ker_mk' φ.range)).addMonoidHom_comp_eq_zero)) :=
  isKernelDiagonalizableMapOfExact S (QuotientAddGroup.mk'_surjective φ.range)
    (AddMonoidHom.exact_iff.2 (QuotientAddGroup.ker_mk' φ.range))

/-- **The `n`-torsion of `D_S(M)`.** For `ψ : M →+ P` surjective whose kernel is `nM`, the
homomorphism `D(ψ) : D_S(P) ⟶ D_S(M)` is the fibre of the `n`-th power map of `D_S(M)` over its
unit section, as a square of schemes over `S`. -/
theorem isPullback_diagonalizableMap_pow_of_exact {ψ : M →+ P} (hψ : Function.Surjective ψ)
    {n : ℕ} (h : Function.Exact (n • AddMonoidHom.id M) ψ) :
    IsPullback (diagonalizableMap S ψ).hom.hom
      (CartesianMonoidalCategory.toUnit (diagonalizable S P).X)
      (𝟙 (diagonalizable S M).X ^ n) η[(diagonalizable S M).X] := by
  -- `D(ψ)` is a kernel of `D(n • id)`, which is the `n`-th power map; compare it with the
  -- categorical kernel, which is the fibre over the unit section
  have hk := isKernelDiagonalizableMapOfExact S hψ h
  let e := hk.conePointUniqueUpToIso (kernelIsKernel (diagonalizableMap S (n • AddMonoidHom.id M)))
  have he : e.inv ≫ diagonalizableMap S ψ = kernel.ι _ := by
    rw [Iso.inv_comp_eq]
    exact (hk.conePointUniqueUpToIso_hom_comp _ WalkingParallelPair.zero).symm
  rw [← diagonalizableMap_nsmul_id]
  exact (isPullback_kernel_hom _).of_iso ((Grp.forget _).mapIso e.symm) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simpa using (congrArg (fun f ↦ f.hom.hom) he).symm) (by simp) (by simp)
    (by simp)

end TauCeti.GroupScheme
