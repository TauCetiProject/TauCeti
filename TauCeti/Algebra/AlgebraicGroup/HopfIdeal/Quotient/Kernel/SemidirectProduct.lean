/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The normal factor of a semidirect product as a kernel

Let `L = N ⋊ Q` be a semidirect product of affine group schemes over a commutative ring. The normal
factor `N`, embedded in `L` by the first inclusion, is the kernel of the projection `L → Q`. On
coordinate algebras this is an equality of Hopf ideals of `O(L)`.

If `Q` is unramified, for example a finite constant group, then its Lie algebra is zero. So `N` has
the full Lie algebra of `L`: the differential of the first inclusion is bijective.

## Main results

* `TauCeti.GrpObj.Action.kerOfSurjective_coordinateInl`: the normal factor is the kernel of the
  projection to the acting factor.
* `TauCeti.GrpObj.Action.isShortExact_coordinateRightHom_coordinateInl`: if `N` is flat over the
  base, then `1 → N → N ⋊ Q → Q → 1` is a short exact sequence.
* `TauCeti.GrpObj.Action.lieSubalgebra_kerOfSurjective_coordinateInl_eq_top` and
  `TauCeti.GrpObj.Action.derivationComp_coordinateInl_bijective`: if the acting factor is
  unramified, then the normal factor has the full Lie algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti.GrpObj.Action

universe u

variable {k : Type u} [CommRing k]
variable {H K : _root_.CommHopfAlgCat.{u} k}
variable (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))

/-- **The normal factor is the kernel of the projection.** The Hopf ideal of the normal factor of a
semidirect product is the kernel Hopf ideal of the projection to the acting factor. -/
theorem kerOfSurjective_coordinateInl :
    HopfIdeal.kerOfSurjective A.coordinateInl.hom A.coordinateInl_surjective =
      CommHopfAlgCat.kernelHopfIdeal A.coordinateRightHom := by
  let I := CommHopfAlgCat.kernelHopfIdeal A.coordinateRightHom
  -- Modulo the kernel ideal, `h ⊗ x` is `h ⊗ 1` times the counit of `x`.
  have key (t : H ⊗[k] K) : A.coordinateAlgEquiv.symm t - A.coordinateAlgEquiv.symm
      (Algebra.TensorProduct.rid k k H (Algebra.TensorProduct.map (AlgHom.id k H)
        (Bialgebra.counitAlgHom k K) t) ⊗ₜ 1) ∈ I.toIdeal := by
    induction t with
    | add s t hs ht =>
      simp only [map_add, TensorProduct.add_tmul, add_sub_add_comm]
      exact add_mem hs ht
    | tmul h x =>
      have hx := CommHopfAlgCat.mem_kernelHopfIdeal_of_mem_augmentation A.coordinateRightHom
        (x := x - algebraMap k K (Coalgebra.counit x))
        (by rw [map_sub, Bialgebra.counit_algebraMap, sub_self])
      rw [coordinateRightHom_apply] at hx
      have hmul := I.toIdeal.mul_mem_left (A.coordinateAlgEquiv.symm (h ⊗ₜ 1))
        (HopfIdeal.mem_toIdeal.mpr hx)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        TensorProduct.tmul_sub, map_sub, Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.smul_tmul] at hmul
      rwa [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul, AlgHom.id_apply,
        Bialgebra.counitAlgHom_apply]
  refine le_antisymm (fun c hc ↦ ?_) ?_
  · rw [HopfIdeal.mem_kerOfSurjective, coordinateInl_apply] at hc
    have h := key (A.coordinateAlgEquiv c)
    rwa [hc, TensorProduct.zero_tmul, map_zero, sub_zero, AlgEquiv.symm_apply_apply,
      HopfIdeal.mem_toIdeal] at h
  · rw [CommHopfAlgCat.kernelHopfIdeal_def, HopfIdeal.map_le_iff]
    intro x hx
    rw [HopfIdeal.mem_augmentation] at hx
    rw [HopfIdeal.mem_kerOfSurjective, coordinateInl_coordinateRightHom, hx,
      map_zero]

/-- The projection `N ⋊ Q → Q` is faithfully flat if the normal factor `N` is flat over the base: it
is the projection of a product of schemes, and it has a section. -/
theorem faithfullyFlat_coordinateRightHom [Module.Flat k H] :
    A.coordinateRightHom.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  let := Algebra.TensorProduct.rightAlgebra (R := k) (A := H) (B := K)
  have hflat : (Algebra.TensorProduct.includeRight : K →ₐ[k] H ⊗[k] K).toRingHom.Flat :=
    RingHom.Flat.isStableUnderBaseChange k H K (H ⊗[k] K) (RingHom.flat_algebraMap_iff.mpr ‹_›)
  have hcomp : A.coordinateRightHom.hom.toAlgHom.toRingHom =
      A.coordinateAlgEquiv.symm.toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight : K →ₐ[k] H ⊗[k] K).toRingHom :=
    RingHom.ext fun x ↦ A.coordinateRightHom_apply x
  refine RingHom.FaithfullyFlat.of_flat_of_comp_eq_id
    (g := A.coordinateInr.hom.toAlgHom.toRingHom) ?_
    (RingHom.ext A.coordinateInr_coordinateRightHom)
  rw [hcomp]
  exact hflat.comp (.of_bijective A.coordinateAlgEquiv.symm.bijective)

/-- **A semidirect product is an extension of the acting factor by the normal factor.** If `N` is
flat over the base, then `1 → N → N ⋊ Q → Q → 1` is a short exact sequence. -/
theorem isShortExact_coordinateRightHom_coordinateInl [Module.Flat k H] :
    CommHopfAlgCat.IsShortExact A.coordinateRightHom A.coordinateInl where
  faithfullyFlat := A.faithfullyFlat_coordinateRightHom
  surjective := A.coordinateInl_surjective
  ker_eq := by
    rw [← kerOfSurjective_coordinateInl]
    exact (HopfIdeal.kerOfSurjective_toIdeal _ _).symm

section Lie

variable (B : Type*) [CommRing B] [Algebra k B] [Algebra.FormallyUnramified k K]

/-- **The normal factor has the full Lie algebra** if the acting factor is unramified. -/
theorem lieSubalgebra_kerOfSurjective_coordinateInl_eq_top :
    (HopfIdeal.kerOfSurjective A.coordinateInl.hom A.coordinateInl_surjective).lieSubalgebra
      (B := B) = ⊤ := by
  rw [kerOfSurjective_coordinateInl, CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal_eq_top]

/-- If the acting factor is unramified, then the differential of the inclusion of the normal factor
is bijective. -/
theorem derivationComp_coordinateInl_bijective :
    Function.Bijective (derivationComp (B := B) A.coordinateInl.hom) := by
  refine ⟨derivationComp_injective_of_surjective _ A.coordinateInl_surjective, fun d ↦ ?_⟩
  have hd : d ∈ (derivationCompLieHom (B := B) A.coordinateInl.hom).range := by
    rw [← BialgHom.lieSubalgebra_kerOfSurjective _ A.coordinateInl_surjective,
      lieSubalgebra_kerOfSurjective_coordinateInl_eq_top]
    exact LieSubalgebra.mem_top d
  simpa only [LieHom.mem_range, derivationCompLieHom_apply] using hd

end Lie

end TauCeti.GrpObj.Action
