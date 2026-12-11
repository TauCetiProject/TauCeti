/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Structure

/-!
# Theta structures pulled back along homomorphisms

Let `X` on a line bundle `L` over a group scheme `G` and `X'` on `L'` over `G'` be theta structures
over a ring `R` for the same finite group `H` and the same subgroup `Lg`, with points `z` and `z'`.
This file proves their rigidity along homomorphisms: if `H` has odd order, the coordinates `X t`
span the global sections of `L`, every global function on `G` comes from `R`, and a homomorphism
`f : G ⟶ G'` carries `z s` to `z' s` and pulls the class of `L'` back to the class of `L`, then `f`
matches the coordinates up to a unit.

The proof reduces to `IsThetaStructure.exists_pullback_iso_of_intertwines`. Take an `R`-linear
lift `T` of `f` from `L'` to `L` and the lifts `U m s`, `U' m s` of `y ↦ z s · y ^ m` and
`y ↦ z' s · y ^ m` given by the theta laws. As `f` is a homomorphism carrying `z` to `z'`, the
composites `T ∘ U' m s` and `U m s ∘ T` lift the same morphism, so they are proportional by some
`b m s : R`. These scalars cancel in the relation
`U 1 (s + s) ∘ U (-1) 0 ∘ U 1 s = U 1 s ∘ U (-1) 0`, which holds on the coordinates and hence
everywhere. Evaluated at `X' (-s)` it gives
`T (X' (s + s)) = U 1 (s + s) (T (X' 0))`, and every element of `H` is some `s + s` as the order of
`H` is odd.

## Main results

* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_pullback_iso_of_mk_eq_pullback`: a
  homomorphism carrying `z` to `z'` along which the class of `L` is the pull-back of the class of
  `L'` matches the coordinates up to a unit: some isomorphism `f^* L' ≅ L` carries the pull-back
  of every `X' s` to `a • X s`.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.add_self_mul_inv_mul_eq_mul_inv`: the relation
  `U 1 (s + s) ∘ U (-1) 0 ∘ U 1 s = U 1 s ∘ U (-1) 0` between the lifts of a theta structure.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.apply_add_left_eq_mul` and
  `TauCeti.AlgebraicGeometry.IsThetaStructure.apply_zero_left_eq_one`: the characters of a theta
  structure form a bicharacter.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966),
  287–354, §§1–2.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Shimura/ThetaGroup.lean`, declaration
  `New.Variety.IsThetaStructure.pull_eq_of_picClass_eq`, restated for sheaves of modules and the
  lifts on Tau Ceti.
-/

public section

open CategoryTheory MonoidalCategory Submodule

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {R : Type u} [CommRing R] {G G' : Over (Spec (.of R))} [GrpObj G] [GrpObj G']
  {H : Type*} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G)}
  {z' : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G')}
  {L : InvertibleSheaf G.left} {L' : InvertibleSheaf G'.left}
  {X : H → Γ(L.obj, ⊤)} {X' : H → Γ(L'.obj, ⊤)} {c c' : H → AddChar H R}

namespace IsThetaStructure

/-- The characters of a theta structure are multiplicative in the index as well:
`c (s + t) = c s * c t`. -/
theorem apply_add_left_eq_mul (h : IsThetaStructure Lg z L X c) (s t u : H) :
    c (s + t) u = c s u * c t u := by
  rw [← h.apply_neg_eq_swap u, neg_add, AddChar.map_add_eq_mul, h.apply_neg_eq_swap,
    h.apply_neg_eq_swap]

/-- The character of a theta structure indexed by `0` is trivial. -/
theorem apply_zero_left_eq_one (h : IsThetaStructure Lg z L X c) (t : H) : c 0 t = 1 := by
  rw [← neg_neg t, h.apply_neg_eq_swap, AddChar.map_zero_eq_one]

/-- Let the coordinates of a theta structure span the global sections, and let `U m s` move
`X t` to `c s t • X (m • (s + t))`, as the lift of `y ↦ z s · y ^ m` does. Then the lift
`U (-1) 0` of the inversion conjugates the shifts: `U 1 (s + s) ∘ U (-1) 0 ∘ U 1 s` equals
`U 1 s ∘ U (-1) 0`. -/
theorem add_self_mul_inv_mul_eq_mul_inv (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤)
    {U : ℤˣ → H → Module.End R Γ(L.obj, ⊤)}
    (hU : ∀ m s t, U m s (X t) = c s t • X ((m : ℤ) • (s + t))) (s : H) :
    U 1 (s + s) * U (-1) 0 * U 1 s = U 1 s * U (-1) 0 := by
  refine LinearMap.ext_on_range h_span fun t ↦ ?_
  have h_coeff : c s t * (c 0 (s + t) * c (s + s) (-(s + t))) = c 0 t * c s (-t) := by
    have hss : c s s * c s s = 1 :=
      calc c s s * c s s = c s s * c (-s) s := by rw [← h.apply_neg_eq_swap s (-s), neg_neg]
        _ = 1 := by rw [← h.apply_add_left_eq_mul, add_neg_cancel, h.apply_zero_left_eq_one]
    have hst : c s t * c s (-t) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [h.apply_zero_left_eq_one, h.apply_zero_left_eq_one, h.apply_add_left_eq_mul, neg_add,
      AddChar.map_add_eq_mul, h.apply_neg_eq_swap s s]
    linear_combination (c s (-t) * c s s ^ 2) * hst + c s (-t) * hss
  simp only [mul_apply_eq_comp, hU, map_smul, smul_smul, Units.val_one, Units.val_neg,
    one_smul, neg_smul, zero_add]
  rw [h_coeff]
  congr 2
  abel

/-- **Rigidity of theta structures along homomorphisms.** Let `X` on `L` over `G` and `X'` on `L'`
over `G'` be theta structures for the same group `H` of odd order and the same subgroup `Lg`, let
the coordinates `X t` span the global sections of `L`, and let every global function on `G` come
from `R`. If a homomorphism `f : G ⟶ G'` carries the points `z s` to `z' s` and the class of `L` is
the pull-back of the class of `L'`, then `f` matches the coordinates up to a unit: some isomorphism
`f^* L' ≅ L` carries the pull-back of every `X' s` to `a • X s`, for a single `a : R` whose image
in the global functions on `G` is a unit. -/
theorem exists_pullback_iso_of_mk_eq_pullback (h : IsThetaStructure Lg z L X c)
    (h' : IsThetaStructure Lg z' L' X' c') (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    (h_odd : Odd (Nat.card H)) (f : G ⟶ G') [IsMonHom f] (hz : ∀ s, z s ≫ f = z' s)
    (hL : LineBundleClass.mk L = LineBundleClass.pullback f.left (LineBundleClass.mk L')) :
    ∃ (e : (Scheme.Modules.pullback f.left).obj L'.obj ≅ L.obj) (a : R),
      IsUnit (Scheme.Modules.baseRingToGlobalSections R G.left a) ∧ ∀ s : H,
        e.hom.app ⊤ (f.left.pullbackSectionsLE L'.obj ⊤ ⊤ f.left.preimage_top.ge (X' s)) =
          a • X s := by
  obtain ⟨T, hT⟩ := (exists_linearMap_isSectionLift_iff (R := R)).mpr hL
  choose U hU U_coord using h.theta_law
  choose U' hU' U'_coord using h'.theta_law
  -- `T ∘ U' m s` and `U m s ∘ T` lift the same morphism, so they are proportional
  have h_scalar (m : ℤˣ) (s : H) : ∃ b : R, ∀ v, T (U' m s v) = b • U m s (T v) := by
    have h_map : (((𝟙 G) ^ (m : ℤ)) ≫ (leftTranslation (z (.ofAdd s))).hom).left ≫ f.left =
        f.left ≫ (((𝟙 G') ^ (m : ℤ)) ≫ (leftTranslation (z' (.ofAdd s))).hom).left := by
      rw [← Over.comp_left, ← Over.comp_left, Category.assoc, leftTranslation_hom_comp, hz,
        ← Category.assoc, GrpObj.zpow_comp, ← Category.assoc, GrpObj.comp_zpow,
        Category.id_comp, Category.comp_id]
    have h_lift := hT.comp (hU m s)
    rw [h_map] at h_lift
    exact h_lift.exists_eq_base_smul hR ((hU' m s).comp hT)
  choose b hb using h_scalar
  -- moving `T` through the relation `add_self_mul_inv_mul_eq_mul_inv`, the scalars `b` cancel
  have h_transfer (s : H) (v : Γ(L'.obj, ⊤)) :
      T (U' 1 s (U' (-1) 0 v)) = U 1 (s + s) (T (U' (-1) 0 (U' 1 s v))) := by
    have h_rel := congr($(h.add_self_mul_inv_mul_eq_mul_inv h_span U_coord s)
      ((b 1 s * b (-1) 0) • T v))
    simp only [mul_apply_eq_comp, map_smul] at h_rel
    simpa only [hb, map_smul, smul_smul, mul_comm] using h_rel.symm
  have h_two : Function.Surjective fun s : H ↦ 2 • s :=
    h_odd.coprime_two_right.nsmul_right_bijective.surjective
  refine h.exists_pullback_iso_of_intertwines h_span h'.apply_eq_apply_zero
    h'.iSup_nonvanishingLocus_eq_top hT (U := U 1) (by simpa using U_coord 1)
    (h_two.forall.mpr fun s ↦ ?_)
  -- at `v = X' (-s)` both sides carry the unit `c' s s`
  have h_s := h_transfer s (X' (-s))
  simp only [U'_coord, map_smul, Units.val_one, Units.val_neg, one_smul, neg_smul,
    zero_add, add_zero, neg_neg, add_neg_cancel, neg_zero, h'.apply_zero_left_eq_one,
    h'.apply_neg_eq_swap s s] at h_s
  rw [two_nsmul]
  exact ((c' s).val_isUnit s).smul_left_cancel.mp h_s

end IsThetaStructure

end TauCeti.AlgebraicGeometry
