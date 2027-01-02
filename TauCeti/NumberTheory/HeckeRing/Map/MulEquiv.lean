/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.Map.Injective

import TauCeti.NumberTheory.HeckeRing.Map.SubgroupExtension

/-!
# Transporting Hecke rings along an isomorphism of groups

An isomorphism of groups `e : G ≃* K` that carries the Hecke pair `(Δ, H)` of `G` to the Hecke pair
`(Δ', H')` of `K` identifies the two Hecke rings as algebras, the double coset of `g` corresponding
to that of `e g`. This serves groups that are given in two coordinate systems, such as a restricted
product and its splitting at a finite set of places.

For an injective homomorphism, and the Hecke pair that it induces on its image, see
`HeckeCosetModule.mapHomRingEquiv`.

## Main definitions

* `HeckeCosetModule.mapMulEquiv`: the isomorphism of Hecke rings induced by `e`.

## Main results

* `HeckeCosetModule.deg_mapMulEquiv`: the degree homomorphisms agree.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open scoped HeckeCosetModule

namespace HeckeCosetModule

variable {G K : Type*} [Group G] [Group K] {Δ : Submonoid G} {Δ' : Submonoid K} {H : Subgroup G}
  {H' : Subgroup K} (R : Type*) [CommSemiring R] [IsHeckeTriple Δ H H] [IsHeckeTriple Δ' H' H']
  (e : G ≃* K) (hΔ : ∀ g, e g ∈ Δ' ↔ g ∈ Δ) (hH : ∀ g, e g ∈ H' ↔ g ∈ H)

private theorem toMonoidHom_injective : Function.Injective e.toMonoidHom := e.injective

include hΔ in
private theorem map_submonoid_eq : Δ.map e.toMonoidHom = Δ' := by
  ext x
  rw [Submonoid.mem_map_equiv, ← hΔ, e.apply_symm_apply]

include hH in
private theorem map_subgroup_eq : H.map e.toMonoidHom = H' := by
  ext x
  rw [Subgroup.mem_map_equiv, ← hH, e.apply_symm_apply]

/-- **An isomorphism of Hecke pairs induces an isomorphism of Hecke rings.** If `e : G ≃* K` carries
`Δ` to `Δ'` and `H` to `H'`, the double coset of `g` corresponds to that of `e g`. -/
noncomputable def mapMulEquiv : 𝕋 Δ H R ≃ₐ[R] 𝕋 Δ' H' R :=
  -- push forward to the image pair `(e Δ, e H)`, which is `(Δ', H')`
  AlgEquiv.ofCommutes
    ((mapHomRingEquiv R (toMonoidHom_injective e)).trans
      (mapSubgroupRingEquiv R (P := ⊤) ((map_subgroup_eq e hH).trans (inf_top_eq H').symm)
        (map_submonoid_eq e hΔ).le le_top
        (fun x ↦ ⟨1, one_mem _, by
          rw [_root_.one_mul]
          exact (map_submonoid_eq e hΔ).ge x.property⟩)
        fun _ u hu ↦ ⟨u, (map_subgroup_eq e hH).ge hu, by simp⟩)) fun a ↦ by
    simp only [algebraMap_eq_single, RingEquiv.trans_apply, mapHomRingEquiv_single,
      HeckeCoset.mapHom_one, mapSubgroupRingEquiv_single, HeckeCoset.map_one]

/-- `mapMulEquiv` sends the double coset of `g` to that of `e g`. -/
@[simp]
theorem mapMulEquiv_single_mk (g : Δ) (a : R) :
    mapMulEquiv R e hΔ hH (single R (HeckeCoset.mk H H g) a) =
      single R (HeckeCoset.mk H' H' ⟨e g, (hΔ g).mpr g.property⟩) a := by
  simp only [mapMulEquiv, AlgEquiv.ofCommutes_apply, RingEquiv.trans_apply, mapHomRingEquiv_single,
    mapSubgroupRingEquiv_single, HeckeCoset.mapHom_mk, HeckeCoset.map_mk]
  exact congrArg (single R · a) (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))

/-- The coefficient of the double coset of `e g` in `mapMulEquiv R e hΔ hH f` is that of the double
coset of `g` in `f`. -/
theorem mapMulEquiv_apply_mk (f : 𝕋 Δ H R) (g : Δ) :
    mapMulEquiv R e hΔ hH f (HeckeCoset.mk H' H' ⟨e g, (hΔ g).mpr g.property⟩) =
      f (HeckeCoset.mk H H g) := by
  have hg : (HeckeCoset.mapHom e.toMonoidHom (HeckeCoset.mk H H g)).map (map_submonoid_eq e hΔ).le
      (map_subgroup_eq e hH).le (map_subgroup_eq e hH).le =
        HeckeCoset.mk H' H' ⟨e g, (hΔ g).mpr g.property⟩ := by
    rw [HeckeCoset.mapHom_mk, HeckeCoset.map_mk]
    exact HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _)
  rw [← hg]
  simp only [mapMulEquiv, AlgEquiv.ofCommutes_apply, RingEquiv.trans_apply,
    coe_mapSubgroupRingEquiv, mapSubgroupLinearEquiv_apply_map, mapHomRingEquiv_apply_mapHom]

/-- The coefficient of the double coset of `x` in `mapMulEquiv R e hΔ hH f` is that of the double
coset of `e.symm x` in `f`. -/
@[simp]
theorem mapMulEquiv_apply_mk_symm (f : 𝕋 Δ H R) (x : Δ') :
    mapMulEquiv R e hΔ hH f (HeckeCoset.mk H' H' x) =
      f (HeckeCoset.mk H H ⟨e.symm x, (hΔ _).mp (by simp)⟩) := by
  rw [← mapMulEquiv_apply_mk R e hΔ hH]
  exact congrArg _ (HeckeCoset.mk_congr_val (e.apply_symm_apply _).symm)

/-- **`mapMulEquiv` preserves the degree homomorphism.** -/
@[simp]
theorem deg_mapMulEquiv (f : 𝕋 Δ H R) :
    LeftCosetModule.deg Δ' H' R (mapMulEquiv R e hΔ hH f) = LeftCosetModule.deg Δ H R f := by
  rw [mapMulEquiv, AlgEquiv.ofCommutes_apply, RingEquiv.trans_apply, deg_mapSubgroupRingEquiv,
    deg_mapHomRingEquiv]

/-- The inverse of `mapMulEquiv` is induced by the inverse isomorphism. -/
theorem mapMulEquiv_symm :
    (mapMulEquiv R e hΔ hH).symm =
      mapMulEquiv R e.symm (fun x ↦ by rw [← hΔ, e.apply_symm_apply])
        fun x ↦ by rw [← hH, e.apply_symm_apply] := by
  refine AlgEquiv.ext fun f ↦ (AlgEquiv.symm_apply_eq _).mpr ?_
  ext D
  induction D using HeckeCoset.induction with | h x =>
  rw [mapMulEquiv_apply_mk_symm, mapMulEquiv_apply_mk_symm]
  exact congrArg f (HeckeCoset.mk_congr_val (e.apply_symm_apply _).symm)

end HeckeCosetModule
