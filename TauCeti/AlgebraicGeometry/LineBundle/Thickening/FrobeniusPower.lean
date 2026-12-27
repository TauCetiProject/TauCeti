/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.PowerSections
import TauCeti.AlgebraicGeometry.Frobenius.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Extending Frobenius powers of sections along thickenings

Let `X` be a scheme of characteristic `p`, let `i : Y ⟶ X` be a closed immersion with ideal sheaf
`J`, and let `M` be a line bundle on `X`. If `J ^ (p ^ e) = 0`, a section `s` of `i^* M` need not
extend to `X`, but its power `s ^ (p ^ e)`, a section of `i^* (M^{⊗ p ^ e})`, does. Indeed `s` lifts
locally to `X`, and the `p ^ e`-th powers of two local lifts agree, since
`a ^ (p ^ e) - b ^ (p ^ e) = (a - b) ^ (p ^ e)` is a section of `J ^ (p ^ e)` if `a ≡ b` modulo `J`.

If `J` is not nilpotent, choose an ideal sheaf `K ≤ J` that contains `J ^ (p ^ e)`. Then
`s ^ (p ^ e)` extends to `V(K)`, and further to `X` if `H¹(X, M^{⊗ p ^ e} ⊗ K) = 0`.

That semiampleness of a line bundle does not change along a thickening is proved in
`TauCeti.AlgebraicGeometry.LineBundle.Semiample.Frobenius`, by pullback of line-bundle classes along
the absolute Frobenius. The statements here are about a given section and the pullback of its
extension.

## Main results

* `AlgebraicGeometry.Scheme.Hom.tensorPowSection_eq_of_pullbackSections_eq`: two sections of `M`
  with the same restriction to `Y` have the same `p ^ e`-th power, if `J ^ (p ^ e) = 0`.
* `AlgebraicGeometry.Scheme.Hom.exists_pullbackSections_eq_tensorPowSection`: the `p ^ e`-th power
  of a section of `i^* M` extends to `X`, if `J ^ (p ^ e) = 0`.
* `AlgebraicGeometry.Scheme.Hom.exists_pullbackSections_eq_tensorPowSection_of_cohomology`: the
  extension of `s ^ (p ^ e)` from any closed subscheme, if `H¹(X, M^{⊗ p ^ e} ⊗ K) = 0`.

An extension of `s ^ (p ^ e)` is a section `t` of `M^{⊗ p ^ e}` whose pullback corresponds to
`s ^ (p ^ e)` under the canonical isomorphism `i^* (M^{⊗ p ^ e}) ≅ (i^* M)^{⊗ p ^ e}`.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. (2) 149 (1999), 253–286, Lemma 1.4 (1) and (4), for finite universal homeomorphisms of
  algebraic spaces of finite type over a field of characteristic `p`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} {p : ℕ} [Fact p.Prime]

/-- **Frobenius powers of sections depend only on their restriction modulo nilpotents.** Let `X` be
a scheme of characteristic `p`, and let `i : Y ⟶ X` have ideal sheaf `J` with `J ^ (p ^ e) = 0`. If
two sections of a line bundle on `X` have the same pullback to `Y`, then their `p ^ e`-th powers are
equal. -/
theorem tensorPowSection_eq_of_pullbackSections_eq (i : Y ⟶ X) [QuasiCompact i]
    (hX : (p : Γ(X, ⊤)) = 0) {e : ℕ} (hi : i.ker ^ p ^ e = ⊥) {M : X.Modules}
    [SheafOfModules.isInvertible X M] {U : X.Opens} {s t : Γ(M, U)}
    (h : i.pullbackSections M U s = i.pullbackSections M U t) :
    tensorPowSection s (p ^ e) = tensorPowSection t (p ^ e) := by
  refine TopCat.Presheaf.IsSheaf.section_ext (TauCeti.tensorPow M (p ^ e)).isSheaf fun x hx ↦ ?_
  -- Near `x`, on an affine open `V`, the sections are multiples `a • g` and `b • g` of a generator.
  obtain ⟨V, hVU, hxV, hV, g, hg⟩ :
      ∃ V ≤ U, x ∈ V ∧ IsAffineOpen V ∧ ∃ g : Γ(M, V), M.nonvanishingLocus g = V := by
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    obtain ⟨g, hg⟩ := M.exists_mem_nonvanishingLocus_of_isAffineOpen hW hxW
    have hle := M.nonvanishingLocus_le g
    exact ⟨M.nonvanishingLocus g, hle.trans hWU, hg, hW.nonvanishingLocus g,
      M.presheaf.map (homOfLE hle).op g, by rw [nonvanishingLocus_map, inf_idem]⟩
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus hg.ge
    (M.presheaf.map (homOfLE hVU).op s)
  obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus hg.ge
    (M.presheaf.map (homOfLE hVU).op t)
  dsimp only at ha hb
  -- The coordinates `a` and `b` agree on `Y`, so they are congruent modulo `J`.
  have hab : i.app V a = i.app V b := by
    refine injective_smul_of_le_nonvanishingLocus (s := i.pullbackSections M V g)
      (by rw [nonvanishingLocus_pullbackSections, hg]) ?_
    dsimp only
    rw [← map_smulₛₗ, ← map_smulₛₗ, ha, hb, ← pullbackSections_restrict,
      ← pullbackSections_restrict, h]
  -- Hence `a ^ (p ^ e) - b ^ (p ^ e) = (a - b) ^ (p ^ e)` is a section of `J ^ (p ^ e) = 0`.
  have hpow : a ^ p ^ e = b ^ p ^ e := by
    have h0 : (a - b) ^ p ^ e = 0 :=
      IdealSheafData.pow_eq_zero_of_mem_ideal (hi.trans IdealSheafData.zero_eq_bot.symm) le_rfl
        ⟨V, hV⟩ (by rw [ker_apply, RingHom.mem_ker, map_sub, hab, sub_self])
    obtain _ | _ := subsingleton_or_charP hX V
    · exact Subsingleton.elim _ _
    · rwa [sub_pow_char_pow, sub_eq_zero] at h0
  refine ⟨V, hVU, hxV, (map_tensorPowSection _ s _).trans (.trans ?_
    (map_tensorPowSection _ t _).symm)⟩
  rw [← ha, ← hb, tensorPowSection_smul, tensorPowSection_smul, hpow]

/-- **Frobenius powers of sections extend along thickenings.** Let `X` be a scheme of characteristic
`p`, let `i : Y ⟶ X` be a closed immersion whose ideal sheaf `J` satisfies `J ^ (p ^ e) = 0`, and
let `M` be a line bundle on `X`. The `p ^ e`-th power of every section of `i^* M` is the pullback of
a section of `M^{⊗ p ^ e}`. -/
theorem exists_pullbackSections_eq_tensorPowSection (i : Y ⟶ X) [IsClosedImmersion i]
    (hX : (p : Γ(X, ⊤)) = 0) {e : ℕ} (hi : i.ker ^ p ^ e = ⊥) {M : X.Modules}
    [SheafOfModules.isInvertible X M] {U : X.Opens} (s : Γ((pullback i).obj M, i ⁻¹ᵁ U)) :
    ∃ t : Γ(TauCeti.tensorPow M (p ^ e), U),
      ((pullback i).mapTensorPowIso M (p ^ e)).hom.app (i ⁻¹ᵁ U) (i.pullbackSections _ U t) =
        tensorPowSection s (p ^ e) := by
  -- Over affine opens contained in `U`, the section `s` lifts to `X`.
  have H (x : U) : ∃ (V : X.Opens) (hVU : V ≤ U) (_ : (x : X) ∈ V) (r : Γ(M, V)),
      i.pullbackSections M V r =
        ((pullback i).obj M).presheaf.map (homOfLE (i.preimage_mono hVU)).op s := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open x.property U.isOpen
    exact ⟨V, hVU, hxV, i.pullbackSections_surjective_of_isClosedImmersion M hV _⟩
  choose V hVU hxV r hr using H
  -- The `p ^ e`-th powers of the local lifts agree on overlaps, so they glue.
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨(TauCeti.tensorPow M (p ^ e)).presheaf, (TauCeti.tensorPow M (p ^ e)).isSheaf⟩ :
      TopCat.Sheaf Ab X) V U (fun x ↦ homOfLE (hVU x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
    (fun x ↦ tensorPowSection (r x) (p ^ e)) fun x y ↦ by
      refine (map_tensorPowSection _ _ _).trans (.trans ?_ (map_tensorPowSection _ _ _).symm)
      refine i.tensorPowSection_eq_of_pullbackSections_eq hX hi ?_
      rw [← pullbackSections_restrict, ← pullbackSections_restrict, hr, hr,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      -- Both sides restrict `s` along a morphism of opens with the same source and target.
      rfl
  refine ⟨t, TopCat.Presheaf.IsSheaf.section_ext
    (TauCeti.tensorPow ((pullback i).obj M) (p ^ e)).isSheaf
    fun y hy ↦ ⟨i ⁻¹ᵁ V ⟨i y, hy⟩, i.preimage_mono (hVU _), hxV ⟨i y, hy⟩, ?_⟩⟩
  -- On the preimage of `V`, both sides are the power of the pullback of the local lift.
  refine (((pullback i).mapTensorPowIso M (p ^ e)).hom.naturality_apply
    (homOfLE (i.preimage_mono (hVU ⟨i y, hy⟩))) (i.pullbackSections _ U t)).symm.trans
      (.trans ?_ (map_tensorPowSection _ s (p ^ e)).symm)
  have h := i.mapTensorPowIso_hom_app_pullbackSections_tensorPowSection M (r ⟨i y, hy⟩) (p ^ e)
  rw [hr, ← ht ⟨i y, hy⟩] at h
  exact (congrArg _ (i.pullbackSections_restrict _ _ _ t)).trans h

/-- **Extension of Frobenius powers of sections from a closed subscheme.** Let `X` be a scheme of
characteristic `p`, let `i : Y ⟶ X` be a closed immersion with ideal sheaf `J`, let `M` be a line
bundle on `X` and `s` a section of `i^* M`. Let `K` be an ideal sheaf with `J ^ (p ^ e) ≤ K ≤ J`. If
`H¹(X, M^{⊗ p ^ e} ⊗ K) = 0`, then the `p ^ e`-th power of `s` is the pullback of a section of
`M^{⊗ p ^ e}`. -/
theorem exists_pullbackSections_eq_tensorPowSection_of_cohomology (i : Y ⟶ X) [IsClosedImmersion i]
    (hX : (p : Γ(X, ⊤)) = 0) {K : X.IdealSheafData} (hK : K ≤ i.ker) {e : ℕ}
    (hi : i.ker ^ p ^ e ≤ K) {M : X.Modules} [SheafOfModules.isInvertible X M]
    (h : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.tensorPow M (p ^ e) ⊗ K.sheaf) 1))
    (s : Γ((pullback i).obj M, ⊤)) :
    ∃ t : Γ(TauCeti.tensorPow M (p ^ e), ⊤),
      ((pullback i).mapTensorPowIso M (p ^ e)).hom.app ⊤ (i.pullbackSections _ ⊤ t) =
        tensorPowSection s (p ^ e) := by
  -- Factor `i` as a thickening `j : Y ⟶ V(K)` followed by the inclusion `f` of `V(K)`.
  let f := K.subschemeι
  obtain ⟨j, rfl⟩ : ∃ j : Y ⟶ K.subscheme, j ≫ f = i :=
    ⟨_, IsClosedImmersion.lift_fac f i (K.ker_subschemeι.trans_le hK)⟩
  have : IsClosedImmersion j := .of_comp_isClosedImmersion j f
  let c := (pullbackComp j f).app M
  let φ := (pullback f).mapTensorPowIso M (p ^ e)
  -- The power of `s` extends to a section `t'` over `V(K)`, which lifts to a section `t` over `X`.
  obtain ⟨t', ht'⟩ := j.exists_pullbackSections_eq_tensorPowSection
    (natCast_eq_zero_of_hom f hX)
    (ker_pow_eq_bot_of_ker_comp_pow_le j f (hi.trans K.ker_subschemeι.ge))
    (M := (pullback f).obj M) (U := ⊤) (c.inv.app ⊤ s)
  obtain ⟨t, ht⟩ := K.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
    ((InvertibleSheaf.toFiniteLocallyFree X).obj ⟨TauCeti.tensorPow M (p ^ e), inferInstance⟩) h
    (φ.inv.app ⊤ t')
  have ht : φ.hom.app ⊤ (f.pullbackSections _ ⊤ t) = t' :=
    (congrArg (φ.hom.app ⊤) ((f.pullbackSectionsLE_top _ t).symm.trans ht)).trans
      (Iso.modules_inv_hom_id_app_apply φ ⊤ t')
  have hs : c.hom.app ⊤ (c.inv.app ⊤ s) = s := Iso.modules_inv_hom_id_app_apply c ⊤ s
  refine ⟨t, (mapTensorPowIso_comp_hom_app_pullbackSections j f M _ t).trans ?_⟩
  refine (congrArg _ ((congrArg _ (congrArg _ ht)).trans ht')).trans ?_
  exact (tensorPowMap_app_tensorPowSection _ _ _).trans (congrArg (tensorPowSection · _) hs)

end AlgebraicGeometry.Scheme.Hom
