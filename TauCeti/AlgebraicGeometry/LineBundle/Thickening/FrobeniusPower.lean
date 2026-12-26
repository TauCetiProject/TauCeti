/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Power.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.PowerSections
import Mathlib.LinearAlgebra.SModEq.Pow
import TauCeti.AlgebraicGeometry.Frobenius.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Extending Frobenius powers of sections along thickenings

Let `i : Y ⟶ X` be a closed immersion with nilpotent ideal sheaf `J`, say `J ^ (k + 1) = 0`, let
`Y` be a scheme over `𝔽_p`, and let `M` be a line bundle on `X`. A section `s` of `i^* M` need not
extend to `X`, but its power `s ^ (p ^ k)`, a section of `i^* (M^{⊗ p ^ k})`, does. Indeed `s` lifts
locally to `X`, and the `p ^ k`-th powers of two local lifts agree: since `p` is a section of `J`,
the congruence `a ≡ b` modulo `J` implies `a ^ (p ^ k) ≡ b ^ (p ^ k)` modulo `J ^ (k + 1)`.

Consequently a line bundle on `X` is semiample if its restriction to `Y` is. The scheme `X` need not
be a scheme over `𝔽_p`: it can be a scheme over `ℤ / p ^ m` and `Y` its closed subscheme `p = 0`.
The number `p` need not be prime.

However, the hypothesis that some positive integer vanishes on `Y` cannot be dropped. For an
elliptic curve `E` over a field `F` of characteristic zero, the line bundles on `E ×_F Spec F[ε]`
with trivial restriction to `E` form a group isomorphic to `H¹(E, 𝒪_E) ≅ F`, which is torsion-free.
The sections of such a line bundle restrict to constants on `E`, so if a positive power of it is
globally generated, this power has a nowhere vanishing section and is trivial, and then the line
bundle itself is trivial. The nontrivial ones are thus not semiample.

If the ideal sheaf `J` of a closed subscheme `Y` is not nilpotent, choose an ideal sheaf `K ≤ J`
that contains `J ^ (k + 1)`. Then `s ^ (p ^ k)` extends to `V(K)`, and further to `X` if
`H¹(X, M^{⊗ p ^ k} ⊗ K) = 0`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.tensorPowSection_eq_of_pullbackSections_eq`: two sections of `M`
  with the same restriction to `Y` have the same `p ^ k`-th power.
* `AlgebraicGeometry.Scheme.Hom.exists_pullbackSections_eq_tensorPowSection`: the `p ^ k`-th power
  of a section of `i^* M` extends to `X`.
* `AlgebraicGeometry.Scheme.Hom.exists_pullbackSections_eq_tensorPowSection_of_cohomology`: the
  extension of `s ^ (p ^ k)` from a closed subscheme, if `H¹(X, M^{⊗ p ^ k} ⊗ K) = 0`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isSemiample_pullback_iff_of_isNilpotent_ker`: a line
  bundle on `X` is semiample exactly when its restriction to `Y` is.

An extension of `s ^ (p ^ k)` is a section `t` of `M^{⊗ p ^ k}` whose pullback corresponds to
`s ^ (p ^ k)` under the canonical isomorphism `i^* (M^{⊗ p ^ k}) ≅ (i^* M)^{⊗ p ^ k}`.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. (2) 149 (1999), 253–286, Lemma 1.4 (1), (2) and (4), for finite universal homeomorphisms
  of algebraic spaces of finite type over a field of characteristic `p`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}}

/-- **Frobenius powers of sections depend only on their restriction modulo nilpotents.** Let
`i : Y ⟶ X` have ideal sheaf `J` with `J ^ (k + 1) = 0`, and let `p` be a natural number that
vanishes on `Y`. If two sections of a line bundle on `X` have the same pullback to `Y`, then their
`p ^ k`-th powers are equal. -/
theorem tensorPowSection_eq_of_pullbackSections_eq (i : Y ⟶ X) [QuasiCompact i] {p k : ℕ}
    (hY : (p : Γ(Y, ⊤)) = 0) (hi : i.ker ^ (k + 1) = ⊥) {M : X.Modules}
    [SheafOfModules.isInvertible X M] {U : X.Opens} {s t : Γ(M, U)}
    (h : i.pullbackSections M U s = i.pullbackSections M U t) :
    tensorPowSection s (p ^ k) = tensorPowSection t (p ^ k) := by
  refine TopCat.Presheaf.IsSheaf.section_ext (TauCeti.tensorPow M (p ^ k)).isSheaf fun x hx ↦ ?_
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
  let J := RingHom.ker (i.app V).hom
  have hJab : a ≡ b [SMOD J] := by
    rw [SModEq.sub_mem, RingHom.mem_ker, map_sub, hab, sub_self]
  -- As `p` is a section of `J`, the `p ^ k`-th powers agree modulo `J ^ (k + 1) = 0`.
  have hJp : (p : Γ(X, V)) ∈ J := by
    rw [RingHom.mem_ker, map_natCast, natCast_app_eq_zero hY]
  have hJ : J ^ (k + 1) = ⊥ :=
    (congrArg (· ^ (k + 1)) (i.ker_apply ⟨V, hV⟩).symm).trans congr(($hi).ideal ⟨V, hV⟩)
  have hpow : a ^ p ^ k = b ^ p ^ k := by
    have h := hJab.pow_pow_add_one hJp k
    rwa [hJ, SModEq.bot] at h
  refine ⟨V, hVU, hxV, (map_tensorPowSection _ s _).trans (.trans ?_
    (map_tensorPowSection _ t _).symm)⟩
  rw [← ha, ← hb, tensorPowSection_smul, tensorPowSection_smul, hpow]

/-- **Frobenius powers of sections extend along thickenings.** Let `i : Y ⟶ X` be a closed immersion
whose ideal sheaf `J` satisfies `J ^ (k + 1) = 0`, let `p` be a natural number that vanishes on `Y`,
and let `M` be a line bundle on `X`. The `p ^ k`-th power of every section of `i^* M` is the
pullback of a section of `M^{⊗ p ^ k}`. -/
theorem exists_pullbackSections_eq_tensorPowSection (i : Y ⟶ X) [IsClosedImmersion i] {p k : ℕ}
    (hY : (p : Γ(Y, ⊤)) = 0) (hi : i.ker ^ (k + 1) = ⊥) {M : X.Modules}
    [SheafOfModules.isInvertible X M] {U : X.Opens} (s : Γ((pullback i).obj M, i ⁻¹ᵁ U)) :
    ∃ t : Γ(TauCeti.tensorPow M (p ^ k), U),
      ((pullback i).mapTensorPowIso M (p ^ k)).hom.app (i ⁻¹ᵁ U) (i.pullbackSections _ U t) =
        tensorPowSection s (p ^ k) := by
  have : M.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj ⟨M, ‹_›⟩
  -- Over affine opens contained in `U`, the section `s` lifts to `X`.
  have H (x : U) : ∃ (V : X.Opens) (hVU : V ≤ U) (_ : (x : X) ∈ V) (r : Γ(M, V)),
      i.pullbackSections M V r =
        ((pullback i).obj M).presheaf.map (homOfLE (i.preimage_mono hVU)).op s := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open x.property U.isOpen
    exact ⟨V, hVU, hxV, i.pullbackSections_surjective_of_isClosedImmersion M hV _⟩
  choose V hVU hxV r hr using H
  -- The `p ^ k`-th powers of the local lifts agree on overlaps, so they glue.
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨(TauCeti.tensorPow M (p ^ k)).presheaf, (TauCeti.tensorPow M (p ^ k)).isSheaf⟩ :
      TopCat.Sheaf Ab X) V U (fun x ↦ homOfLE (hVU x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
    (fun x ↦ tensorPowSection (r x) (p ^ k)) fun x y ↦ by
      refine (map_tensorPowSection _ _ _).trans (.trans ?_ (map_tensorPowSection _ _ _).symm)
      refine i.tensorPowSection_eq_of_pullbackSections_eq hY hi ?_
      rw [← pullbackSections_restrict, ← pullbackSections_restrict, hr, hr,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      -- Both sides restrict `s` along a morphism of opens with the same source and target.
      rfl
  refine ⟨t, TopCat.Presheaf.IsSheaf.section_ext
    (TauCeti.tensorPow ((pullback i).obj M) (p ^ k)).isSheaf
    fun y hy ↦ ⟨i ⁻¹ᵁ V ⟨i y, hy⟩, i.preimage_mono (hVU _), hxV ⟨i y, hy⟩, ?_⟩⟩
  -- On the preimage of `V`, both sides are the power of the pullback of the local lift.
  refine (((pullback i).mapTensorPowIso M (p ^ k)).hom.naturality_apply
    (homOfLE (i.preimage_mono (hVU ⟨i y, hy⟩))) (i.pullbackSections _ U t)).symm.trans
      (.trans ?_ (map_tensorPowSection _ s (p ^ k)).symm)
  have h := i.mapTensorPowIso_hom_app_pullbackSections_tensorPowSection M (r ⟨i y, hy⟩) (p ^ k)
  rw [hr, ← ht ⟨i y, hy⟩] at h
  exact (congrArg _ (i.pullbackSections_restrict _ _ _ t)).trans h

/-- **Extension of Frobenius powers of sections from a closed subscheme.** Let `i : Y ⟶ X` be a
closed immersion with ideal sheaf `J`, let `p` be a natural number that vanishes on `Y`, let `M` be
a line bundle on `X` and `s` a section of `i^* M`. Let `K` be an ideal sheaf with
`J ^ (k + 1) ≤ K ≤ J`. If `H¹(X, M^{⊗ p ^ k} ⊗ K) = 0`, then the `p ^ k`-th power of `s` is the
pullback of a section of `M^{⊗ p ^ k}`. -/
theorem exists_pullbackSections_eq_tensorPowSection_of_cohomology (i : Y ⟶ X) [IsClosedImmersion i]
    {p k : ℕ} (hY : (p : Γ(Y, ⊤)) = 0) {K : X.IdealSheafData} (hK : K ≤ i.ker)
    (hi : i.ker ^ (k + 1) ≤ K) {M : X.Modules} [SheafOfModules.isInvertible X M]
    (h : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.tensorPow M (p ^ k) ⊗ K.sheaf) 1))
    (s : Γ((pullback i).obj M, ⊤)) :
    ∃ t : Γ(TauCeti.tensorPow M (p ^ k), ⊤),
      ((pullback i).mapTensorPowIso M (p ^ k)).hom.app ⊤ (i.pullbackSections _ ⊤ t) =
        tensorPowSection s (p ^ k) := by
  -- Factor `i` as a thickening `j : Y ⟶ V(K)` followed by the inclusion `f` of `V(K)`.
  let f := K.subschemeι
  obtain ⟨j, rfl⟩ : ∃ j : Y ⟶ K.subscheme, j ≫ f = i :=
    ⟨_, IsClosedImmersion.lift_fac f i (K.ker_subschemeι.trans_le hK)⟩
  have : IsClosedImmersion j := .of_comp_isClosedImmersion j f
  let c := (pullbackComp j f).app M
  let φ := (pullback f).mapTensorPowIso M (p ^ k)
  -- The power of `s` extends to a section `t'` over `V(K)`, which lifts to a section `t` over `X`.
  obtain ⟨t', ht'⟩ := j.exists_pullbackSections_eq_tensorPowSection hY
    (ker_pow_eq_bot_of_ker_comp_pow_le j f (hi.trans K.ker_subschemeι.ge))
    (M := (pullback f).obj M) (U := ⊤) (c.inv.app ⊤ s)
  obtain ⟨t, ht⟩ := K.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
    ((InvertibleSheaf.toFiniteLocallyFree X).obj ⟨TauCeti.tensorPow M (p ^ k), inferInstance⟩) h
    (φ.inv.app ⊤ t')
  have ht : φ.hom.app ⊤ (f.pullbackSections _ ⊤ t) = t' :=
    (congrArg (φ.hom.app ⊤) ((f.pullbackSectionsLE_top _ t).symm.trans ht)).trans
      (Iso.modules_inv_hom_id_app_apply φ ⊤ t')
  have hs : c.hom.app ⊤ (c.inv.app ⊤ s) = s := Iso.modules_inv_hom_id_app_apply c ⊤ s
  refine ⟨t, (mapTensorPowIso_comp_hom_app_pullbackSections j f M _ t).trans ?_⟩
  refine (congrArg _ ((congrArg _ (congrArg _ ht)).trans ht')).trans ?_
  exact (tensorPowMap_app_tensorPowSection _ _ _).trans (congrArg (tensorPowSection · _) hs)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i] {p : ℕ}
  (hY : (p : Γ(Y, ⊤)) = 0) {a : LineBundleClass X}

include hY

/-- Let `i` be a closed immersion whose ideal sheaf `J` satisfies `J ^ (k + 1) = 0`, and `p` a
natural number that vanishes on its source. If the restriction of a line-bundle class `a` along
`i` is globally generated, then so is `a ^ (p ^ k)`. -/
theorem IsGloballyGenerated.pow_of_pullback {k : ℕ} (hi : i.ker ^ (k + 1) = ⊥)
    (h : (LineBundleClass.pullback i a).IsGloballyGenerated) : (a ^ p ^ k).IsGloballyGenerated := by
  obtain h0 | h0 := (p ^ k).eq_zero_or_pos
  · rw [h0, pow_zero]
    exact isGloballyGenerated_one
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, isGloballyGenerated_mk_iff] at h
  rw [← mk_objTensorPow, isGloballyGenerated_mk_iff]
  refine InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦ ?_
  have := isThickening_of_isNilpotent_ker i ⟨k + 1, hi.trans Scheme.IdealSheafData.zero_eq_bot.symm⟩
  obtain ⟨y, rfl⟩ := i.surjective x
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp h y
  obtain ⟨t, ht⟩ := i.exists_pullbackSections_eq_tensorPowSection hY hi (M := L.obj) (U := ⊤) s
  exact ⟨t, (Scheme.Hom.preimage_nonvanishingLocus_eq_of_mapTensorPowIso_hom_app_eq h0 ht).ge hs⟩

/-- **Semiampleness is insensitive to nilpotents in positive characteristic.** Along a closed
immersion with nilpotent ideal sheaf, a line-bundle class is semiample exactly when its restriction
is, if some positive integer `p` vanishes on the source, for instance a scheme over `𝔽_p`. -/
theorem isSemiample_pullback_iff_of_isNilpotent_ker (hp : 0 < p)
    (hi : IsNilpotent i.ker) :
    (pullback i a).IsSemiample ↔ a.IsSemiample := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback i⟩
  obtain ⟨m, hm, h⟩ := isSemiample_iff.mp h
  obtain ⟨k, hk⟩ := hi
  refine isSemiample_iff.mpr ⟨m * p ^ k, Nat.mul_pos hm (Nat.pow_pos hp), ?_⟩
  rw [pow_mul]
  have hi : i.ker ^ (k + 1) = ⊥ := by
    rw [pow_succ, hk, zero_mul, Scheme.IdealSheafData.zero_eq_bot]
  exact IsGloballyGenerated.pow_of_pullback i hY hi (by rwa [pullback_pow])

end TauCeti.AlgebraicGeometry.LineBundleClass
