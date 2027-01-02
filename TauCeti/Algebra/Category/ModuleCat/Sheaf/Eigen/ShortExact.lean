/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.CommRingCat

import TauCeti.CategoryTheory.Limits.Shapes.IsTerminal
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# The short exact sequence of an eigensheaf

Let `φ` be an endomorphism of a sheaf of commutative rings `B` on a site, let `ι : A ⟶ B` be a
morphism with `ι ≫ φ = ι`, and let `c` be a unit of the global sections of `A`. The eigensheaf for
`c`, the sheaf of `A`-modules of sections `s` of `B` with `φ s = c * s`, is the kernel of the
`A`-linear endomorphism `φ - c` of `B`, also if `c` is not a unit, and hence of `c⁻¹ φ - 1`. If `c`
has local eigenunits and `φ - 1` is an epimorphism, then so is `c⁻¹ φ - 1`: for a unit `u` with `φ u
= c * u`,

```text
(c⁻¹ φ - 1) (u * s) = u * (φ s - s).
```

So there is then a short exact sequence `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` of sheaves of `A`-modules, with
second map `c⁻¹ φ - 1`.

The hypotheses hold for the quotient `q : X ⟶ Z` of a ringed space by an automorphism `φ` without
non-wandering points, where `B = q_* 𝒪_X` and `A = 𝒪_Z`; see
`TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.CyclicQuotient`.

## Main definitions

* `TauCeti.SheafOfModules.scaledEnd`: the `A`-linear endomorphism `a φ` of `B`, for a global section
  `a` of `A`.
* `TauCeti.SheafOfModules.mulEnd`: multiplication by a global section of `A`, as an endomorphism of
  `B`.
* `TauCeti.SheafOfModules.isLimitEigensheafKernelFork`: the eigensheaf for any global section `a` is
  the kernel of `φ - a`, on every site.
* `TauCeti.SheafOfModules.eigensheafShortComplex`: the complex `eigensheaf ⟶ B ⟶ B` with second map
  `c⁻¹ φ - 1`, for a unit `c`.
* `TauCeti.SheafOfModules.isLimitEigensheafScaledKernelFork`: the eigensheaf for a unit `c` is the
  kernel of `c⁻¹ φ - 1`.

## Main results

* `TauCeti.SheafOfModules.exact_eigensheafShortComplex`: the complex `eigensheaf ⟶ B ⟶ B` is exact.
* `TauCeti.SheafOfModules.isLocallySurjective_scaledEnd_inv_sub_id`: if `c` has local eigenunits and
  `φ - 1` is locally surjective, then so is `c⁻¹ φ - 1`, on every site.
* `TauCeti.SheafOfModules.shortExact_eigensheafShortComplex`: the sequence is short exact if `c` has
  local eigenunits and `φ - 1` is an epimorphism.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti

universe u v₁ u₁

-- Sheaves of commutative rings are sheaves of rings on any site. Without the priority, Mathlib's
-- instances for limit-preserving functors are tried first and leave a universe constraint.
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafCompose_forget₂_commRingCat

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {A B : Sheaf J CommRingCat.{u}}

section

variable (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι) {T : C} (hT : IsTerminal T)

/-- The endomorphism `a φ` of `B`, for a global section `a` of `A`: it is `A`-linear because `φ`
fixes the image of `A`. For a unit `c` of the global sections, the eigensheaf of `φ` for `c` is the
sheaf of fixed sections of `c⁻¹ φ`. -/
def scaledEnd (a : A.obj.obj (op T)) : restrictedUnit ι ⟶ restrictedUnit.{u} ι where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom ((AddMonoidHom.mulLeft
        (ι.hom.app U (A.obj.map (hT.from U.unop).op a))).comp (φ.hom.app U).hom.toAddMonoidHom)
      naturality U V f := by
        ext (s : B.obj.obj U)
        have h : ι.hom.app V (A.obj.map (hT.from V.unop).op a) * φ.hom.app V (B.obj.map f s) =
            B.obj.map f (ι.hom.app U (A.obj.map (hT.from U.unop).op a) * φ.hom.app U s) := by
          have ha := hT.map_op_map_from_op_apply A.obj f.unop a
          rw [Quiver.Hom.op_unop] at ha
          rw [map_mul, ← NatTrans.naturality_apply ι.hom, ha, NatTrans.naturality_apply φ.hom]
        -- the map is evaluated on sections by definition
        exact h }
    fun U r (s : B.obj.obj U) ↦ by
      have h : ι.hom.app U (A.obj.map (hT.from U.unop).op a) *
          φ.hom.app U (ι.hom.app U r * s) =
            ι.hom.app U r * (ι.hom.app U (A.obj.map (hT.from U.unop).op a) * φ.hom.app U s) := by
        rw [map_mul, isEigensection_one_iff.mp (isEigensection_app (hT := hT) hφ r), mul_left_comm]
      -- a section `r` of `A` acts on `restrictedUnit ι` as multiplication by `ι r`, by definition
      exact h

/-- On sections, `scaledEnd ι φ hφ hT a` is `s ↦ a * φ s`. -/
-- Neither this nor `scaledEnd_sub_id_val_app` is `@[simp]`: the sections are a module over the ring
-- `(ringCatSheaf A).obj.obj U`, which `simp` rewrites to `A.obj.obj U`, so the `simpNF` linter
-- rejects the left-hand side.
theorem scaledEnd_val_app (a : A.obj.obj (op T)) {U : Cᵒᵖ} (s : B.obj.obj U) :
    (scaledEnd ι φ hφ hT a).val.app U s =
      ι.hom.app U (A.obj.map (hT.from U.unop).op a) * φ.hom.app U s :=
  (rfl)

/-- The sections fixed by `c⁻¹ φ` are the eigensections of `φ` for `c`. -/
theorem scaledEnd_inv_val_app_eq_self_iff (c : (A.obj.obj (op T))ˣ) {U : Cᵒᵖ} (s : B.obj.obj U) :
    (scaledEnd ι φ hφ hT ↑c⁻¹).val.app U s = s ↔
      IsEigensection ι φ hT (c : A.obj.obj (op T)) s := by
  let ψ : A.obj.obj (op T) →+* B.obj.obj U :=
    (ι.hom.app U).hom.comp (A.obj.map (hT.from U.unop).op).hom
  rw [scaledEnd_val_app, isEigensection_iff]
  -- the values of `ι` at the restrictions of `c` and `c⁻¹` are those of the unit `ψ c` and of its
  -- inverse, by definition
  exact Units.inv_mul_eq_iff_eq_mul (Units.map ψ.toMonoidHom c)

/-- On sections, `scaledEnd ι φ hφ hT a - 𝟙` is `s ↦ a * φ s - s`. -/
theorem scaledEnd_sub_id_val_app (a : A.obj.obj (op T)) {U : Cᵒᵖ} (s : B.obj.obj U) :
    (scaledEnd ι φ hφ hT a - 𝟙 (restrictedUnit.{u} ι)).val.app U s =
      ι.hom.app U (A.obj.map (hT.from U.unop).op a) * φ.hom.app U s - s :=
  (rfl)

/-- Multiplication by a global section `a` of `A`, as an endomorphism of `B`. -/
def mulEnd (a : A.obj.obj (op T)) : restrictedUnit ι ⟶ restrictedUnit.{u} ι :=
  scaledEnd ι (𝟙 B) (Category.comp_id ι) hT a

/-- On sections, `mulEnd ι hT a` is `s ↦ a * s`. -/
-- Not `@[simp]`, for the same reason as `scaledEnd_val_app`.
theorem mulEnd_val_app (a : A.obj.obj (op T)) {U : Cᵒᵖ} (s : B.obj.obj U) :
    (mulEnd ι hT a).val.app U s = ι.hom.app U (A.obj.map (hT.from U.unop).op a) * s :=
  (rfl)

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem mulEnd_one : mulEnd.{u} ι hT 1 = 𝟙 _ := by
  ext U (s : B.obj.obj U)
  refine (mulEnd_val_app ι hT 1 s).trans ?_
  rw [map_one, map_one, one_mul]
  -- the identity is evaluated on sections by definition
  rfl

/-- Composing `a φ` with multiplication by `b` gives `b a φ`. -/
@[reassoc (attr := simp)]
theorem scaledEnd_comp_mulEnd (a b : A.obj.obj (op T)) :
    scaledEnd.{u} ι φ hφ hT a ≫ mulEnd ι hT b = scaledEnd ι φ hφ hT (b * a) := by
  ext U (s : B.obj.obj U)
  -- a composite is evaluated on sections one morphism at a time, by definition
  refine (mulEnd_val_app ι hT b _).trans (.trans ?_ (scaledEnd_val_app ι φ hφ hT _ s).symm)
  rw [map_mul, map_mul, mul_assoc]
  exact congrArg _ (scaledEnd_val_app ι φ hφ hT a s)

/-- Composing multiplication by `a` with multiplication by `b` is multiplication by `b a`. -/
@[reassoc (attr := simp)]
theorem mulEnd_comp_mulEnd (a b : A.obj.obj (op T)) :
    mulEnd.{u} ι hT a ≫ mulEnd ι hT b = mulEnd ι hT (b * a) :=
  scaledEnd_comp_mulEnd ι (𝟙 B) _ hT a b

/-- Multiplication by a unit is an automorphism. -/
instance isIso_mulEnd (c : (A.obj.obj (op T))ˣ) :
    IsIso (mulEnd.{u} ι hT (c : A.obj.obj (op T))) :=
  ⟨mulEnd ι hT ↑c⁻¹, by rw [mulEnd_comp_mulEnd, c.inv_mul, mulEnd_one],
    by rw [mulEnd_comp_mulEnd, c.mul_inv, mulEnd_one]⟩

/-- On the eigensheaf for `a`, the endomorphism `φ` is multiplication by `a`. -/
@[reassoc (attr := simp)]
theorem eigenSubmodule_ι_comp_scaledEnd_one (a : A.obj.obj (op T)) :
    (eigenSubmodule ι φ hφ hT a).ι ≫ scaledEnd.{u} ι φ hφ hT 1 =
      (eigenSubmodule ι φ hφ hT a).ι ≫ mulEnd ι hT a := by
  ext U s
  have hs : IsEigensection ι φ hT a ((eigenSubmodule ι φ hφ hT a).ι.val.app U s) := by
    rw [eigenSubmodule_ι_val_app]
    exact eigensheaf.isEigensection_coe s
  -- composites are evaluated on sections one morphism at a time, by definition
  refine (scaledEnd_val_app ι φ hφ hT 1 _).trans (.trans ?_ (mulEnd_val_app ι hT a _).symm)
  rw [map_one, map_one, one_mul]
  exact isEigensection_iff.mp hs

/-- The endomorphism `φ - a` vanishes on the eigensheaf for `a`. -/
-- Not `@[simp]`, here and for `c⁻¹ φ - 1` below: `simp` distributes the composition over the
-- difference, and then uses the formula for the composite with `φ`.
@[reassoc]
theorem eigenSubmodule_ι_comp_scaledEnd_one_sub_mulEnd (a : A.obj.obj (op T)) :
    (eigenSubmodule ι φ hφ hT a).ι ≫ (scaledEnd.{u} ι φ hφ hT 1 - mulEnd ι hT a) = 0 := by
  simp

/-- **The eigensheaf is a kernel**: for every global section `a` of `A`, the inclusion of the
eigensheaf for `a` into `B` is a kernel of `φ - a`. -/
def isLimitEigensheafKernelFork (a : A.obj.obj (op T)) :
    IsLimit (KernelFork.ofι _ (eigenSubmodule_ι_comp_scaledEnd_one_sub_mulEnd ι φ hφ hT a)) :=
  have : Mono (eigenSubmodule ι φ hφ hT a).ι := inferInstance
  KernelFork.IsLimit.ofι' _ _ fun g hg ↦
    ⟨(eigenSubmodule ι φ hφ hT a).lift g fun U s ↦ by
      refine (mem_eigenSubmodule_iff ι φ hφ hT a U _).mpr (isEigensection_iff.mpr ?_)
      rw [Preadditive.comp_sub, sub_eq_zero] at hg
      -- the composites in `hg` are evaluated on sections one morphism at a time, by definition
      have h := (scaledEnd_val_app ι φ hφ hT 1 (g.val.app U s)).symm.trans
        (congr(($hg).val.app U s).trans (mulEnd_val_app ι hT a (g.val.app U s)))
      rw [map_one, map_one, one_mul] at h
      exact h,
      _root_.SheafOfModules.Submodule.lift_ι _ _ _⟩

/-- The sequence `eigensheaf ⟶ B ⟶ B` with second map `φ - a` is exact, for every global section `a`
of `A`. Its homology is assumed to exist, as it does if sheaves of `A`-modules form an abelian
category. -/
theorem exact_eigenSubmodule_ι_scaledEnd_one_sub_mulEnd (a : A.obj.obj (op T))
    [(ShortComplex.mk _ _
      (eigenSubmodule_ι_comp_scaledEnd_one_sub_mulEnd ι φ hφ hT a)).HasHomology] :
    (ShortComplex.mk _ _ (eigenSubmodule_ι_comp_scaledEnd_one_sub_mulEnd ι φ hφ hT a)).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (isLimitEigensheafKernelFork ι φ hφ hT a)

/-! ### The normalized endomorphism for a unit -/

/-- For a unit `c`, the endomorphism `c⁻¹ φ - 1` is `φ - c` followed by multiplication by `c⁻¹`. -/
theorem scaledEnd_one_sub_mulEnd_comp_mulEnd_inv (c : (A.obj.obj (op T))ˣ) :
    (scaledEnd.{u} ι φ hφ hT 1 - mulEnd ι hT ↑c) ≫ mulEnd ι hT ↑c⁻¹ =
      scaledEnd ι φ hφ hT ↑c⁻¹ - 𝟙 _ := by
  rw [Preadditive.sub_comp, scaledEnd_comp_mulEnd, mulEnd_comp_mulEnd, mul_one, c.inv_mul,
    mulEnd_one]

/-- The endomorphism `c⁻¹ φ` is the identity on the eigensheaf for `c`. -/
@[reassoc (attr := simp)]
theorem eigenSubmodule_ι_comp_scaledEnd_inv (c : (A.obj.obj (op T))ˣ) :
    (eigenSubmodule ι φ hφ hT ↑c).ι ≫ scaledEnd.{u} ι φ hφ hT ↑c⁻¹ =
      (eigenSubmodule ι φ hφ hT ↑c).ι := by
  rw [← mul_one (↑c⁻¹ : A.obj.obj (op T)), ← scaledEnd_comp_mulEnd,
    eigenSubmodule_ι_comp_scaledEnd_one_assoc, mulEnd_comp_mulEnd, c.inv_mul, mulEnd_one,
    Category.comp_id]

/-- The endomorphism `c⁻¹ φ - 1` vanishes on the eigensheaf for `c`. -/
@[reassoc]
theorem eigenSubmodule_ι_comp_scaledEnd_inv_sub_id (c : (A.obj.obj (op T))ˣ) :
    (eigenSubmodule ι φ hφ hT ↑c).ι ≫ (scaledEnd.{u} ι φ hφ hT ↑c⁻¹ - 𝟙 _) = 0 := by
  simp

/-- The complex `eigensheaf ⟶ B ⟶ B` of sheaves of `A`-modules, given by the inclusion of the
eigensheaf for the unit `c` and the endomorphism `c⁻¹ φ - 1`. -/
-- Exposed, because the equations generated by `simps` hold by definition, and so that sections of `B`
-- are sections of the second and third terms.
@[expose, simps]
def eigensheafShortComplex (c : (A.obj.obj (op T))ˣ) :
    ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf A)) where
  X₁ := eigensheaf ι φ hφ hT ↑c
  X₂ := restrictedUnit ι
  X₃ := restrictedUnit ι
  f := (eigenSubmodule ι φ hφ hT ↑c).ι
  g := scaledEnd ι φ hφ hT ↑c⁻¹ - 𝟙 _
  zero := eigenSubmodule_ι_comp_scaledEnd_inv_sub_id ι φ hφ hT c

/-- For a unit `c`, the inclusion of the eigensheaf for `c` into `B` is a kernel of `c⁻¹ φ - 1`. -/
def isLimitEigensheafScaledKernelFork (c : (A.obj.obj (op T))ˣ) :
    IsLimit (KernelFork.ofι _ (eigenSubmodule_ι_comp_scaledEnd_inv_sub_id ι φ hφ hT c)) :=
  isKernelCompMono (isLimitEigensheafKernelFork ι φ hφ hT ↑c) (mulEnd ι hT ↑c⁻¹)
    (scaledEnd_one_sub_mulEnd_comp_mulEnd_inv ι φ hφ hT c).symm

/-- The sequence `eigensheaf ⟶ B ⟶ B` is exact. Its homology is assumed to exist, as it does if
sheaves of `A`-modules form an abelian category. -/
theorem exact_eigensheafShortComplex (c : (A.obj.obj (op T))ˣ)
    [(eigensheafShortComplex ι φ hφ hT c).HasHomology] :
    (eigensheafShortComplex ι φ hφ hT c).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (isLimitEigensheafScaledKernelFork ι φ hφ hT c)

/-- The sequence `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` with second map `c⁻¹ φ - 1` is exact if `c⁻¹ φ - 1`
is an epimorphism. For a criterion in terms of `φ - 1`, see `shortExact_eigensheafShortComplex`. -/
theorem shortExact_eigensheafShortComplex_of_epi (c : (A.obj.obj (op T))ˣ)
    [(eigensheafShortComplex ι φ hφ hT c).HasHomology]
    [Epi (scaledEnd.{u} ι φ hφ hT ↑c⁻¹ - 𝟙 _)] :
    (eigensheafShortComplex.{u} ι φ hφ hT c).ShortExact where
  exact := exact_eigensheafShortComplex ι φ hφ hT c
  mono_f := inferInstanceAs (Mono (eigenSubmodule ι φ hφ hT ↑c).ι)
  epi_g := ‹_›

variable {ι φ hφ hT} in
/-- If `φ - 1` is locally surjective and the unit `c` has local eigenunits, then `c⁻¹ φ - 1` is
locally surjective. This holds on every site. -/
theorem isLocallySurjective_scaledEnd_inv_sub_id {c : (A.obj.obj (op T))ˣ}
    (hc : HasLocalEigenunits ι φ hT (c : A.obj.obj (op T)))
    [PresheafOfModules.IsLocallySurjective J (scaledEnd ι φ hφ hT 1 - 𝟙 _).val] :
    PresheafOfModules.IsLocallySurjective J (scaledEnd.{u} ι φ hφ hT ↑c⁻¹ - 𝟙 _).val := by
  refine ⟨fun {U} (t : B.obj.obj (op U)) ↦ ?_⟩
  obtain ⟨S, hS, h⟩ := hc.exists_sieve U
  refine J.transitive hS _ fun V f hf ↦ ?_
  obtain ⟨u, hu, hφu⟩ := h f hf
  obtain ⟨t', ht'⟩ := hu.dvd (a := B.obj.map f.op t)
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map
    (scaledEnd ι φ hφ hT 1 - 𝟙 _).val) (U := op V) t')
  -- over `W` we have `t = u * t'` and `t' = φ s - s`, so `u * s` is mapped to `t`
  rintro W g ⟨(s : B.obj.obj (op W)), hs⟩
  -- the sections and restriction maps of `restrictedUnit ι` are those of `B`, by definition
  replace hs : φ.hom.app (op W) s - s = B.obj.map g.op t' := by
    refine .trans ?_ hs
    refine .trans ?_ (scaledEnd_sub_id_val_app ι φ hφ hT 1 s).symm
    rw [map_one, map_one, one_mul]
  refine ⟨(B.obj.map g.op u * s : B.obj.obj (op W)), ?_⟩
  refine (scaledEnd_sub_id_val_app ι φ hφ hT _ _).trans ?_
  have hcc := (scaledEnd_inv_val_app_eq_self_iff ι φ hφ hT c (B.obj.map g.op u)).mpr (hφu.map g.op)
  rw [scaledEnd_val_app] at hcc
  calc ι.hom.app (op W) (A.obj.map (hT.from W).op ↑c⁻¹) *
          φ.hom.app (op W) (B.obj.map g.op u * s) - B.obj.map g.op u * s
      -- `c⁻¹ φ` fixes `u`
      _ = B.obj.map g.op u * (φ.hom.app (op W) s - s) := by
        rw [map_mul, ← mul_assoc, hcc, mul_sub]
      _ = B.obj.map g.op (B.obj.map f.op t) := by rw [hs, ht', map_mul]
      _ = B.obj.map (f.op ≫ g.op) t := (B.obj.map_comp_apply f.op g.op t).symm

variable {ι φ hφ hT} in
/-- If `φ - 1` is an epimorphism and the unit `c` has local eigenunits, then `c⁻¹ φ - 1` is an
epimorphism. -/
theorem epi_scaledEnd_inv_sub_id [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify J AddCommGrpCat.{u}] {c : (A.obj.obj (op T))ˣ}
    (hc : HasLocalEigenunits ι φ hT (c : A.obj.obj (op T)))
    [Epi (scaledEnd ι φ hφ hT 1 - 𝟙 _)] : Epi (scaledEnd.{u} ι φ hφ hT ↑c⁻¹ - 𝟙 _) :=
  (_root_.SheafOfModules.epi_iff_isLocallySurjective _).mpr
    (isLocallySurjective_scaledEnd_inv_sub_id hc)

variable {ι φ hφ hT} in
/-- **The short exact sequence of an eigensheaf**: if `φ - 1` is an epimorphism and the unit `c` has
local eigenunits, then `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` is exact, where the second map is
`c⁻¹ φ - 1`. -/
theorem shortExact_eigensheafShortComplex [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify J AddCommGrpCat.{u}] {c : (A.obj.obj (op T))ˣ}
    (hc : HasLocalEigenunits ι φ hT (c : A.obj.obj (op T)))
    [Epi (scaledEnd ι φ hφ hT 1 - 𝟙 _)] : (eigensheafShortComplex.{u} ι φ hφ hT c).ShortExact :=
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{u}
  have := epi_scaledEnd_inv_sub_id hc
  shortExact_eigensheafShortComplex_of_epi ι φ hφ hT c

end

end SheafOfModules

end

end TauCeti
