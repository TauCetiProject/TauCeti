/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Kernel
public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.LinearAlgebra.LinearMap.TransferProduct

/-!
# Lifts of translations of a group scheme to sections of a line bundle

Let `G` be a group scheme over `S` and `z` an `S`-point of `G`, with translation
`t_z : G ⟶ G`, `y ↦ z y` (`TauCeti.leftTranslation`). A *lift of `t_z`* to a line bundle `L` on
`G` is a lift of the morphism `t_z` from `L` to `L` (`AlgebraicGeometry.Scheme.Hom.IsSectionLift`):
pull-back of sections along `t_z` followed by an isomorphism `t_z^* L ≅ L`. For an abelian scheme
these are the actions on `H⁰(G, L)` of the elements of the theta group of `L`.

Lifts of translations compose: a lift of `t_z` followed by a lift of `t_w` is a lift of
`t_{z w}`. A lift of `t_z` to `L` exists exactly when `t_z^* [L] = [L]`. The pairing of the class
`c = [L]` measures this: `⟨z, id⟩_c = t_z^*c · c⁻¹ · π^*((z^*c)⁻¹ · 1^*c)`, with `π : G ⟶ S` the
structure morphism, so when `z^*c = 1^*c`, for instance when the Picard group of `S` is trivial,
`t_z` lifts to `L` exactly when `z` is in the kernel of the pairing of `[L]`. Over a local ring
`R` this is the criterion `⟨z, id⟩_{[L]} = 1` for the existence of an `R`-linear lift.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.pairing_toUnit_comp_id`: the formula for
  `⟨z, id⟩_c`. When `z^*c = 1^*c` it reduces to `t_z^*c · c⁻¹`
  (`TauCeti.AlgebraicGeometry.LineBundleClass.pairing_toUnit_comp_id_of_pullback_eq`), in particular
  over a base without nontrivial line bundles
  (`TauCeti.AlgebraicGeometry.LineBundleClass.pairing_toUnit_comp_id_of_subsingleton`).
* `TauCeti.AlgebraicGeometry.LineBundleClass.mem_pairingKernel_iff_pullback_leftTranslation`:
  when `z^*c = 1^*c`, the point `z` is in the kernel of the pairing of `c` exactly when
  `t_z^*c = c`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.mem_pairingKernel_of_pullback_leftTranslation_eq`:
  a point whose translation fixes `c` is in the kernel of the pairing of `c`, over any base.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.leftTranslation_mul`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.leftTranslation_one`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.leftTranslation_iterate`: lifts of `t_z` and `t_w`
  compose to a lift of `t_{z w}`, the identity map is a lift of `t_1`, and the `k`-th iterate of a
  lift of `t_z` is a lift of `t_{z ^ k}`.
* `TauCeti.AlgebraicGeometry.exists_isSectionLift_leftTranslation_iff`: when
  `z^*[L] = 1^*[L]`, a lift of `t_z` to `L` exists exactly when `z` is in the kernel of the pairing
  of `[L]`.
* `TauCeti.AlgebraicGeometry.exists_linearMap_isSectionLift_leftTranslation_iff_of_isLocalRing`:
  over a local ring `R`, an `R`-linear lift of `t_z` to `L` exists exactly when `z` is in the kernel
  of the pairing of `[L]`.
* `TauCeti.AlgebraicGeometry.commute_pow_of_isSectionLift_leftTranslation`: for commuting points
  `y` and `w` with `w ^ k = 1` on a group scheme whose global functions come from `R`, the `k`-th
  power of an `R`-linear lift of `t_y` commutes with any `R`-linear lift of `t_w`.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966), §1, for
  the theta group of a line bundle and its action on sections.
* Compare `New.Variety.IsTranslationLift`, `New.Variety.IsTranslationLift.mul`,
  `New.Variety.exists_isTranslationLift_iff`, and
  `New.Variety.IsTranslationLift.commute_pow_of_nsmul_eq_zero` (`Lib/Shimura/ThetaGroup`, in the
  folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  lifts of translations to sections of a line bundle and commutation of their powers.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S} [GrpObj G]

/-- **The pairing with the universal point.** For a class `c` on a group scheme `G` over `S` and an
`S`-point `z`, with translation `t_z`, structure morphism `π` and universal point `id : G ⟶ G`,
`⟨z, id⟩_c = t_z^*c · c⁻¹ · π^*((z^*c)⁻¹ · 1^*c)`. -/
theorem pairing_toUnit_comp_id (c : LineBundleClass G.left) (z : 𝟙_ (Over S) ⟶ G) :
    pairing c (toUnit G ≫ z) (𝟙 G) = pullback (leftTranslation z).hom.left c * c⁻¹ *
      pullback (toUnit G).left ((pullback z.left c)⁻¹ * pullback (1 : 𝟙_ (Over S) ⟶ G).left c) := by
  rw [pairing_def, ← MonObj.mulLeft_def, ← leftTranslation_hom, ← MonObj.comp_one (toUnit G)]
  simp only [Over.comp_left, Over.id_left, pullback_id, pullback_mul, pullback_inv, pullback_comp]
  ac_rfl

/-- When `z^*c = 1^*c`, the pairing of `z` with the universal point `id : G ⟶ G` is
`⟨z, id⟩_c = t_z^*c · c⁻¹`. -/
theorem pairing_toUnit_comp_id_of_pullback_eq {c : LineBundleClass G.left} {z : 𝟙_ (Over S) ⟶ G}
    (h : pullback z.left c = pullback (1 : 𝟙_ (Over S) ⟶ G).left c) :
    pairing c (toUnit G ≫ z) (𝟙 G) = pullback (leftTranslation z).hom.left c * c⁻¹ := by
  rw [pairing_toUnit_comp_id, h, inv_mul_cancel, pullback_one, _root_.mul_one]

/-- Over a base without nontrivial line bundles, such as the spectrum of a field, the pairing of `z`
with the universal point `id : G ⟶ G` is `⟨z, id⟩_c = t_z^*c · c⁻¹`. -/
theorem pairing_toUnit_comp_id_of_subsingleton [Subsingleton (LineBundleClass S)]
    (c : LineBundleClass G.left) (z : 𝟙_ (Over S) ⟶ G) :
    pairing c (toUnit G ≫ z) (𝟙 G) = pullback (leftTranslation z).hom.left c * c⁻¹ :=
  -- The underlying scheme of the unit object `𝟙_ (Over S)` is `S`.
  pairing_toUnit_comp_id_of_pullback_eq (Subsingleton.elim (α := LineBundleClass S) _ _)

/-- When `z^*c = 1^*c`, the point `z` is in the kernel of the pairing of `c` exactly when the
translation by `z` fixes `c`. -/
theorem mem_pairingKernel_iff_pullback_leftTranslation {c : LineBundleClass G.left}
    {z : 𝟙_ (Over S) ⟶ G} (h : pullback z.left c = pullback (1 : 𝟙_ (Over S) ⟶ G).left c) :
    z ∈ pairingKernel c (𝟙_ (Over S)) ↔ pullback (leftTranslation z).hom.left c = c := by
  rw [mem_pairingKernel_tensorUnit_iff, pairing_toUnit_comp_id_of_pullback_eq h, mul_inv_eq_one]

/-- A point whose translation fixes `c` is in the kernel of the pairing of `c`: pulling
`t_z^*c = c` back along the unit point gives `z^*c = 1^*c`. -/
theorem mem_pairingKernel_of_pullback_leftTranslation_eq {c : LineBundleClass G.left}
    {z : 𝟙_ (Over S) ⟶ G} (h : pullback (leftTranslation z).hom.left c = c) :
    z ∈ pairingKernel c (𝟙_ (Over S)) := by
  refine (mem_pairingKernel_iff_pullback_leftTranslation ?_).2 h
  have h1 := congrArg (pullback (1 : 𝟙_ (Over S) ⟶ G).left) h
  rwa [pullback_comp, ← Over.comp_left, one_comp_leftTranslation_hom] at h1

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme.Hom.IsSectionLift

open TauCeti

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {M : G.left.Modules} {z w : 𝟙_ (Over S) ⟶ G}
  {Φ Ψ : Γ(M, ⊤) → Γ(M, ⊤)}

/-- The identity map is a lift of the translation by the unit point. -/
theorem leftTranslation_one :
    (leftTranslation (1 : 𝟙_ (Over S) ⟶ G)).hom.left.IsSectionLift M M id := by
  rw [leftTranslation_one_hom, Over.id_left]
  exact isSectionLift_id M

/-- **Lifts of translations compose**: a lift of the translation by `z` followed by a lift of the
translation by `w` is a lift of the translation by `z * w`. -/
theorem leftTranslation_mul (hΦ : (leftTranslation z).hom.left.IsSectionLift M M Φ)
    (hΨ : (leftTranslation w).hom.left.IsSectionLift M M Ψ) :
    (leftTranslation (z * w)).hom.left.IsSectionLift M M (Ψ ∘ Φ) := by
  rw [← leftTranslation_hom_comp_leftTranslation_hom, Over.comp_left]
  exact hΦ.comp hΨ

/-- **Powers of a lift of a translation**: the `k`-th iterate of a lift of the translation by `z`
is a lift of the translation by `z ^ k`. -/
theorem leftTranslation_iterate (hΦ : (leftTranslation z).hom.left.IsSectionLift M M Φ) (k : ℕ) :
    (leftTranslation (z ^ k)).hom.left.IsSectionLift M M (Φ^[k]) := by
  induction k with
  | zero => simpa using leftTranslation_one
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ]
    exact hΦ.leftTranslation_mul ih

end AlgebraicGeometry.Scheme.Hom.IsSectionLift

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

section Base

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {L : InvertibleSheaf G.left}
  {z : 𝟙_ (Over S) ⟶ G}

/-- **Lifts of translations and the kernel of the pairing.** When `z^*[L] = 1^*[L]` on the base,
a lift of the translation by `z` to a line bundle `L` exists exactly when `z` is in the kernel of
the pairing of the class of `L`. -/
theorem exists_isSectionLift_leftTranslation_iff
    (h : LineBundleClass.pullback z.left (LineBundleClass.mk L) =
      LineBundleClass.pullback (1 : 𝟙_ (Over S) ⟶ G).left (LineBundleClass.mk L)) :
    (∃ Φ : Γ(L.obj, ⊤) → Γ(L.obj, ⊤), (leftTranslation z).hom.left.IsSectionLift L.obj L.obj Φ) ↔
      z ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over S)) :=
  exists_isSectionLift_iff.trans
    (eq_comm.trans (LineBundleClass.mem_pairingKernel_iff_pullback_leftTranslation h).symm)

end Base

section Ring

variable {R : Type u} [CommRing R] {G : Over (Spec (.of R))} [GrpObj G]
  {L : InvertibleSheaf G.left} {z : 𝟙_ (Over (Spec (.of R))) ⟶ G}

/-- For a group scheme `G` over a ring `R`, an `R`-point `z` and a line bundle `L` on `G` with
`z^*[L] = 1^*[L]`, an `R`-linear lift of the translation by `z` to `L` exists exactly when `z` is in
the kernel of the pairing of the class of `L`. -/
theorem exists_linearMap_isSectionLift_leftTranslation_iff
    (h : LineBundleClass.pullback z.left (LineBundleClass.mk L) =
      LineBundleClass.pullback (1 : 𝟙_ (Over (Spec (.of R))) ⟶ G).left (LineBundleClass.mk L)) :
    (∃ Φ : Γ(L.obj, ⊤) →ₗ[R] Γ(L.obj, ⊤),
        (leftTranslation z).hom.left.IsSectionLift L.obj L.obj Φ) ↔
      z ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of R)))) :=
  exists_linearMap_isSectionLift_iff.trans
    (eq_comm.trans (LineBundleClass.mem_pairingKernel_iff_pullback_leftTranslation h).symm)

/-- **Lifts of translations over a local ring.** For a group scheme `G` over a local ring `R`, an
`R`-point `z` and a line bundle `L` on `G`, an `R`-linear lift of the translation by `z` to `L`
exists exactly when `z` is in the kernel of the pairing of the class of `L`: the Picard group of
`Spec R` is trivial. -/
theorem exists_linearMap_isSectionLift_leftTranslation_iff_of_isLocalRing [IsLocalRing R] :
    (∃ Φ : Γ(L.obj, ⊤) →ₗ[R] Γ(L.obj, ⊤),
        (leftTranslation z).hom.left.IsSectionLift L.obj L.obj Φ) ↔
      z ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of R)))) :=
  exists_linearMap_isSectionLift_leftTranslation_iff
    (Subsingleton.elim (α := LineBundleClass (Spec (.of R))) _ _)

/-- **Commutation of powers of translation lifts.** Let `y` and `w` be commuting `R`-points of a
group scheme `G` over `Spec R` with `w ^ k = 1`, and assume every global function on `G` comes from
`R`. If `Ψ` and `Φ` are `R`-linear lifts of the left translations by `y` and `w` to a line bundle
`L` on `G`, then `Ψ ^ k` commutes with `Φ`. -/
theorem commute_pow_of_isSectionLift_leftTranslation
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    {y w : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hcomm : y * w = w * y) {k : ℕ} (hk : w ^ k = 1)
    {Ψ Φ : Module.End R Γ(L.obj, ⊤)}
    (hΨ : (leftTranslation y).hom.left.IsSectionLift L.obj L.obj Ψ)
    (hΦ : (leftTranslation w).hom.left.IsSectionLift L.obj L.obj Φ) :
    Commute (Ψ ^ k) Φ := by
  -- `Ψ ∘ Φ` and `Φ ∘ Ψ` lift the same translation `t_{w * y} = t_{y * w}`, so they differ by `a`.
  have h1 : (leftTranslation (w * y)).hom.left.IsSectionLift L.obj L.obj (Ψ ∘ Φ) :=
    hΦ.leftTranslation_mul hΨ
  have h2 : (leftTranslation (w * y)).hom.left.IsSectionLift L.obj L.obj (Φ ∘ Ψ) := by
    rw [← hcomm]
    exact hΨ.leftTranslation_mul hΦ
  obtain ⟨a, ha⟩ := h2.exists_eq_base_smul hR h1
  have hΨΦ : Ψ.comp Φ = a • Φ.comp Ψ := LinearMap.ext ha
  have hs : SemiconjBy Ψ Φ (a • Φ) := LinearMap.ext ha
  -- `Φ ^ k` lifts `t_{w ^ k} = id`, so it acts by a unit global function `u`, lifted to `b : R`.
  have hΦk : (leftTranslation (1 : 𝟙_ (Over (Spec (.of R))) ⟶ G)).hom.left.IsSectionLift
      L.obj L.obj ⇑(Φ ^ k) := by
    have h := hΦ.leftTranslation_iterate k
    rw [hk] at h
    simpa only [FunLike.coe_pow_eq_iterate] using h
  obtain ⟨u, hu⟩ := Scheme.Hom.IsSectionLift.leftTranslation_one.exists_units_eq_smul hΦk
  obtain ⟨b, hb⟩ := hR (u : Γ(G.left, ⊤))
  have hΦkb (v : Γ(L.obj, ⊤)) : (Φ ^ k) v = b • v := by
    rw [hu v, id_eq, ← hb, Scheme.Modules.base_smul_globalSections]
  -- Commuting `Ψ` past `Φ ^ k = b • id` shows that `a ^ k` acts trivially on the image of `Ψ`.
  have h_fix (v : Γ(L.obj, ⊤)) : a ^ k • Ψ v = Ψ v := by
    have h := LinearMap.congr_fun (hs.pow_right k).eq v
    simp only [mul_apply_eq_comp, smul_pow, LinearMap.smul_apply, hΦkb, map_smul] at h
    rw [smul_comm (a ^ k) b, Scheme.Modules.base_smul_globalSections,
      Scheme.Modules.base_smul_globalSections, hb] at h
    exact u.isUnit.smul_left_cancel.mp h.symm
  cases k with
  | zero => simp [Commute, SemiconjBy]
  | succ m =>
    ext v
    have hpow := LinearMap.congr_fun (Φ.pow_comp_eq_smul_comp_pow hΨΦ (m + 1)) v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hpow
    simp only [mul_apply_eq_comp]
    rw [hpow, ← map_smul, pow_succ' Ψ m, mul_apply_eq_comp, h_fix]

end Ring

end TauCeti.AlgebraicGeometry
