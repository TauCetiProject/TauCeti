/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
public import TauCeti.Algebra.Module.Torsion.Map

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import TauCeti.Algebra.Module.LinearMap.Defs

/-!
# The short complex of multiplication by `n` on a functor to abelian groups

For a functor `G : C ⥤ AddCommGrpCat` and `n : ℕ`, the short complex `0 → G[n] → G → G → 0`,
with the inclusion of the `n`-torsion followed by multiplication by `n`, is
`CategoryTheory.Functor.nsmulShortComplex G n`. For `G` the units of a functor to rings, written
additively, it is the sequence `0 → μ_n → G_m → G_m → 0` of the `n`-th power: at each object `c`,
its first term is equivalent to `Additive (rootsOfUnity n _)` by
`TauCeti.torsionByUnitsEquivRootsOfUnity`.

## Main definitions

* `CategoryTheory.Functor.torsionByFunctor G n`: the subfunctor `c ↦ (G.obj c)[n]` of `G`.
* `CategoryTheory.Functor.nsmulShortComplex G n`: the short complex `G[n] → G → G`, the second map
  multiplication by `n`.
* `CategoryTheory.Functor.nsmulShortComplexIsLimitKernelFork G n`: `G.torsionByFunctor n` is the
  kernel of multiplication by `n` on `G`.

## Main results

* `CategoryTheory.Functor.nsmulShortComplex_exact`: `G.nsmulShortComplex n` is exact.
* `CategoryTheory.Functor.nsmulShortComplex_shortExact_iff`: `G.nsmulShortComplex n` is short exact
  if and only if multiplication by `n` is surjective on every `G.obj c`.
-/

public section

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (G : C ⥤ AddCommGrpCat.{w}) (n : ℕ)

/-- The `n`-torsion subfunctor `c ↦ (G.obj c)[n]` of a functor to abelian groups. -/
@[expose] def torsionByFunctor : C ⥤ AddCommGrpCat.{w} where
  obj c := AddCommGrpCat.of (AddSubgroup.torsionBy (G.obj c) n)
  map f := AddCommGrpCat.ofHom
    (TauCeti.torsionByMap (n : ℤ) (G.map f).hom.toIntLinearMap).toAddMonoidHom
  map_id c := by
    rw [G.map_id, AddCommGrpCat.hom_id, AddMonoidHom.toIntLinearMap_id, TauCeti.torsionByMap_id]
    -- `ofHom` of the identity linear map, as an additive map, is the identity.
    rfl
  map_comp f g := by
    rw [G.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.toIntLinearMap_comp,
      TauCeti.torsionByMap_comp]
    -- `ofHom` of a composite of linear maps, as additive maps, is the composite.
    rfl

/-- The value of `G.torsionByFunctor n` at `c` is the `n`-torsion subgroup of `G.obj c`. -/
theorem torsionByFunctor_obj (c : C) :
    (G.torsionByFunctor n).obj c = AddCommGrpCat.of (AddSubgroup.torsionBy (G.obj c) n) :=
  rfl

/-- `G.torsionByFunctor n` acts on morphisms by the restriction of `G.map f`. -/
@[simp]
theorem torsionByFunctor_map_apply_val {c d : C} (f : c ⟶ d)
    (x : (G.torsionByFunctor n).obj c) :
    ((G.torsionByFunctor n).map f x).val = G.map f x.val :=
  TauCeti.coe_torsionByMap_apply _ _ x

/-- The short complex `0 → G[n] → G → G → 0` of functors to abelian groups: the inclusion of the
`n`-torsion subfunctor, followed by multiplication by `n`. For `G` the units of a functor to rings,
written additively, it is the sequence `0 → μ_n → G_m → G_m → 0` of the `n`-th power.

It is an `abbrev` so that its terms are `G.torsionByFunctor n`, `G` and `G` up to reducible
unfolding: a morphism into it is then given by natural transformations into these functors. -/
abbrev nsmulShortComplex : ShortComplex (C ⥤ AddCommGrpCat.{w}) where
  X₁ := G.torsionByFunctor n
  X₂ := G
  X₃ := G
  f :=
    { app c := AddCommGrpCat.ofHom (AddSubgroup.torsionBy (G.obj c) n).subtype
      naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
        TauCeti.coe_torsionByMap_apply (n : ℤ) (G.map f).hom.toIntLinearMap x }
  g := n • 𝟙 G
  zero := by
    ext c x
    -- The `c`-component of `n • 𝟙 G` sends `x` to `n • x`.
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.property

/-- The first map of `G.nsmulShortComplex n` is the inclusion of the `n`-torsion. -/
@[simp]
theorem nsmulShortComplex_f_app_apply (c : C) (x : (G.torsionByFunctor n).obj c) :
    (G.nsmulShortComplex n).f.app c x = x.val :=
  rfl

/-- The second map of `G.nsmulShortComplex n` is multiplication by `n`. -/
theorem nsmulShortComplex_g : (G.nsmulShortComplex n).g = n • 𝟙 G :=
  rfl

/-- The second map of `G.nsmulShortComplex n` sends `x` to `n • x`. -/
@[simp]
theorem nsmulShortComplex_g_app_apply (c : C) (x : G.obj c) :
    (G.nsmulShortComplex n).g.app c x = n • x :=
  rfl

/-- At every object, the inclusion of the `n`-torsion is the kernel of multiplication by `n`. -/
theorem nsmulShortComplex_function_exact (c : C) :
    Function.Exact ((G.nsmulShortComplex n).f.app c) ((G.nsmulShortComplex n).g.app c) :=
  fun (x : G.obj c) ↦ by
    have h := TauCeti.exact_subtype_torsionBy (n : ℤ) (G.obj c) x
    simp only [DistribSMul.toLinearMap_apply, natCast_zsmul] at h
    -- The components of the two maps at `c` are `Subtype.val` and `x ↦ n • x`.
    exact h

/-- The short complex `G[n] → G → G` is exact at its middle term: the `n`-torsion is the kernel of
multiplication by `n`, which need not be surjective. -/
theorem nsmulShortComplex_exact : (G.nsmulShortComplex n).Exact :=
  (ShortComplex.exact_iff_forall_function_exact _).mpr (G.nsmulShortComplex_function_exact n)

instance mono_nsmulShortComplex_f : Mono (G.nsmulShortComplex n).f :=
  have (c : C) : Mono ((G.nsmulShortComplex n).f.app c) :=
    (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
  NatTrans.mono_of_mono_app _

/-- `G.torsionByFunctor n` is the kernel of multiplication by `n` on `G`. -/
def nsmulShortComplexIsLimitKernelFork :
    Limits.IsLimit (Limits.KernelFork.ofι _ (G.nsmulShortComplex n).zero) :=
  (G.nsmulShortComplex_exact n).fIsKernel

/-- The short complex `0 → G[n] → G → G → 0` is short exact if and only if multiplication by `n` is
surjective on every `G.obj c`. -/
theorem nsmulShortComplex_shortExact_iff :
    (G.nsmulShortComplex n).ShortExact ↔
      ∀ c : C, Function.Surjective fun x : G.obj c ↦ n • x := by
  simp_rw [← nsmulShortComplex_g_app_apply G n, ← AddCommGrpCat.epi_iff_surjective]
  refine ⟨fun hS c ↦ ?_, fun h ↦ ?_⟩
  · have : Epi (G.nsmulShortComplex n).g := hS.epi_g
    infer_instance
  · have : Epi (G.nsmulShortComplex n).g := NatTrans.epi_of_epi_app _
    exact ShortComplex.ShortExact.mk' (G.nsmulShortComplex_exact n) inferInstance inferInstance

end CategoryTheory.Functor
