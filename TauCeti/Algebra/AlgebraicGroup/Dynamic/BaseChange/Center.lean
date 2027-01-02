/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer

/-!
# Cocharacters that factor through the base change of a center

Let `M` be a closed subgroup of an affine group `G` over a commutative ring `k`, such that the
coordinate algebra of `M` is projective over `k`, which is automatic over a field. Let `f` be a
cocharacter of `G_K` over a commutative `k`-algebra `K`. If `f` is a cocharacter of `M_K` and `M_K`
centralizes `f`, then `f` is central in `M_K`. The formation of the center commutes with base
change, so `f` factors through the base change to `K` of the center of `M`, a group defined over
`k`. This is used to descend dynamic subgroups from `K` to `k`.

## Main results

* `BialgHom.exists_comp_map_mkQuotient_centerDefiningIdeal_eq`: the factorization.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.HopfIdeal WithConv
open scoped TensorProduct

namespace BialgHom

universe u v

variable {k : Type u} {K : Type v} [CommRing k] [CommRing K] [Algebra k K]
  {H : CommHopfAlgCat.{v} k}

/-- **A cocharacter of `M_K` that is centralized by `M_K` factors through the base change to `K` of
the center of `M`.** Here `M` is a closed subgroup of an affine group `G` over `k`, the coordinate
algebra of `M` is projective over `k`, and `f` is a cocharacter of `G_K`. That it is a cocharacter
of `M_K` is the hypothesis `hker`, and that `M_K` centralizes it is the hypothesis `hf`. Both hold
if the centralizer of `f` is `M_K`. -/
theorem exists_comp_map_mkQuotient_centerDefiningIdeal_eq {M : HopfIdeal k H}
    [Module.Projective k (CommHopfAlgCat.quotient H M)]
    (f : K ⊗[k] H →ₐc[K] LaurentPolynomial K)
    (hker : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) M).toIdeal ≤
      RingHom.ker f.toAlgHom.toRingHom)
    (hf : leviDefiningHopfIdeal f ≤
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) M) :
    ∃ g : K ⊗[k] (CommHopfAlgCat.quotient (CommHopfAlgCat.quotient H M)
        (CommHopfAlgCat.centerDefiningIdeal (CommHopfAlgCat.quotient H M))) →ₐc[K]
          LaurentPolynomial K,
      g.comp (Bialgebra.TensorProduct.map (.id K K)
        ((CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient H M)
          (CommHopfAlgCat.centerDefiningIdeal _)).hom.comp
            (CommHopfAlgCat.mkQuotient H M).hom)) = f := by
  let f' : CommHopfAlgCat.baseChange (K := K) H ⟶ .of K (LaurentPolynomial K) :=
    CommHopfAlgCat.ofHom f
  let m := CommHopfAlgCat.mkQuotient H M
  let Z := CommHopfAlgCat.centerDefiningIdeal (CommHopfAlgCat.quotient H M)
  let z := CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient H M) Z
  let p := CommHopfAlgCat.baseChangeMap (K := K) m
  have hp : Function.Surjective p.hom :=
    CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)
  -- The cocharacter `f` factors through a cocharacter `g` of `M_K`, which is central.
  let g := CommHopfAlgCat.baseChangeLiftQuotient M f' hker
  have hg : p ≫ g = f' :=
    CommHopfAlgCat.baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient M f' hker
  have hgc : leviDefiningHopfIdeal g.hom = ⊥ := by
    rw [BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective p.hom hp,
      map_eq_bot_iff_le_ker _ _ hp, ← CommHopfAlgCat.hom_comp, hg, CommHopfAlgCat.hom_ofHom]
    refine hf.trans fun x hx ↦ (mem_kerOfSurjective _ _).mpr <|
      BialgHom.mem_ker_toAlgHom_toRingHom.mp <|
        CommHopfAlgCat.baseChangeHopfIdeal_toIdeal_le_ker_baseChangeMap M _ (fun y hy ↦ ?_) hx
    exact BialgHom.mem_ker_toAlgHom_toRingHom.mpr
      ((CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr hy)
  rw [BialgHom.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint,
    CommHopfAlgCat.isCentralPoint_iff_forall_mem_centerDefiningIdeal] at hgc
  -- So `g` factors through the base change of the center `Z` of `M`.
  have hZ : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) Z).toIdeal ≤
      RingHom.ker g.hom.toAlgHom.toRingHom := by
    rw [CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' := hgc x hx
    rw [ofConv_toConv, BialgHom.coe_toAlgHom] at hx'
    exact Ideal.mem_comap.mpr (BialgHom.mem_ker_toAlgHom_toRingHom.mpr hx')
  have key : CommHopfAlgCat.baseChangeMap (K := K) (m ≫ z) ≫
      CommHopfAlgCat.baseChangeLiftQuotient Z g hZ = f' := by
    rw [CommHopfAlgCat.baseChangeMap_comp, Category.assoc,
      CommHopfAlgCat.baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient, hg]
  refine ⟨(CommHopfAlgCat.baseChangeLiftQuotient Z g hZ).hom, ?_⟩
  have hkey := congrArg CommHopfAlgCat.Hom.hom key
  rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_baseChangeMap, CommHopfAlgCat.hom_comp] at hkey
  exact hkey.trans (CommHopfAlgCat.hom_ofHom f)

end BialgHom
