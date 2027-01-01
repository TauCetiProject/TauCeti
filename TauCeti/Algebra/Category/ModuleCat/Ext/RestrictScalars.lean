/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Homology.Ext.Realization
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Extensions of modules over a quotient by an idempotent ideal

Let `f : A →+* B` be surjective with idempotent kernel `I`. An extension over `A` of modules
annihilated by `I` is annihilated by `I * I = I`, and hence is an extension over `B`. So
the degree-one extensions over `A` of a projective `B`-module by a module annihilated by `I`
vanish. No projectivity of `I` is needed, in contrast with the comparison in higher degrees.

Idempotence matters: for `ℤ → ℤ/p` the projective `ℤ/p`-module `ℤ/p` has the nonsplit
self-extension `ℤ/p²` over `ℤ`.
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe v w u u'

namespace ModuleCat

variable {A : Type u} {B : Type u'} [Ring A] [Ring B]

/-- If `f : A →+* B` is surjective with idempotent kernel, then over `A` every degree-one
extension of a projective `B`-module by a module annihilated by the kernel vanishes. -/
theorem ext_one_restrictScalars_eq_zero_of_projective {f : A →+* B}
    (hf : Function.Surjective f) (hI : IsIdempotentElem (RingHom.ker f))
    (P : ModuleCat.{v} B) [Module.Projective B P] {N : ModuleCat.{v} A}
    (hN : RingHom.ker f ≤ Module.annihilator A N) [HasExt.{w} (ModuleCat.{v} A)]
    (x : Ext.{w} ((restrictScalars f).obj P) N 1) : x = 0 := by
  obtain ⟨E, i, p, h, hS, rfl⟩ := Ext.exists_extClass_eq x
  -- The kernel sends the middle term into the submodule, and hence its square kills it.
  have hE : Module.IsTorsionBySet A E (RingHom.ker f) := by
    rw [Module.isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe, ← hI.eq,
      Ideal.mul_le]
    intro a ha b hb
    rw [Module.mem_annihilator]
    intro e
    have hpe : p (b • e) = 0 := by
      rw [map_smul, restrictScalars.smul_def, RingHom.mem_ker.mp hb]
      exact zero_smul B (p e : P)
    obtain ⟨n, hn : i n = b • e⟩ :=
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact _).mp hpe
    rw [mul_smul, ← hn, ← map_smul, Module.mem_annihilator.mp (hN ha) n, map_zero]
  let := hE.module
  let := Module.compHom E (RingHom.quotientKerEquivOfSurjective hf).symm.toRingHom
  have hsmul (a : A) (e : E) : f a • e = a • e := by
    have ha : (RingHom.quotientKerEquivOfSurjective hf).symm (f a) =
        Ideal.Quotient.mk (RingHom.ker f) a := by
      rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk]
    exact (congrArg (· • e) ha).trans (hE.mk_smul a e)
  let g : E →ₗ[B] P :=
    { toFun e := p.hom e
      map_add' := map_add p.hom
      map_smul' b e := by
        obtain ⟨a, rfl⟩ := hf b
        rw [hsmul, map_smul, restrictScalars.smul_def, RingHom.id_apply] }
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hS.moduleCat_surjective_g
  refine hS.extClass_eq_zero_iff_exists_section.mpr ⟨ofHom (X := (restrictScalars f).obj P)
    { toFun := s, map_add' := map_add s, map_smul' a y := ?_ }, ?_⟩
  · exact (congrArg s (restrictScalars.smul_def f a y)).trans
      ((map_smul s (f a) y).trans (hsmul a (s y)))
  · ext y
    exact LinearMap.congr_fun hs y

end ModuleCat
