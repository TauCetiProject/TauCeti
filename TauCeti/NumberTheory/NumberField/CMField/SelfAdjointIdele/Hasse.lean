/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.FiniteIdele
import TauCeti.NumberTheory.ClassFieldTheory.Global.Translation
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.SelfAdjoint
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.Extension
import TauCeti.NumberTheory.NumberField.CMField.SelfAdjointIdele.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Galois
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# A Hasse principle for self-adjoint ideles of a CM field

Let `E ⊆ E' ⊆ L` be number fields with `E` and `L` CM and `E' / E` finite abelian, and let
`g ∈ Gal(L/E)` have order `n`. For a finite idele `u` of `L`, consider the twisted norm
`N = ∏_{i < n} g ^ i u`. If `star c · (z · u) · g c` is self-adjoint for some `z ∈ Lˣ` and some
finite idele `c`, then `N` is `star N` times an element of `L`. This file proves a converse: if
`N = x · star N`, where `x` is fixed by `g` and generates `L` over `E'`, then such `z` and `c`
exist, provided that a character of the finite ideles of `E` which detects norms from `E'` kills
`N_{L/E} u`.

The character `μ` enters through two properties: it kills `Eˣ`, and `μ (t · star t) = 1` only if `t`
is an element of `Eˣ` times a norm from `E'`.

## Outline of the proof

Let `K` be the fixed field of `g`. Then `x ∈ K`, so `L = K E'`, and `K` is CM. The norm `N_{L/K} u`
becomes self-adjoint after multiplication by an element of `Kˣ`, so it is an element of `Kˣ` times
`w · star w` for a finite idele `w` of `K`. As `μ` kills the norm of `w · star w` to `E`, the norm
`N_{K/E} w` is an element of `Eˣ` times a norm from `E'`. By the translation theorem of class field
theory, `w` is an element of `Kˣ` times `N_{L/K} s`. So `u` and `s · star s` have the same norm to
`K` up to `Kˣ`, and Hasse's norm theorem with Hilbert's Theorem 90 for ideles finishes the proof.

## Main results

* `TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_star_mul_mul_finiteAdeleEquiv`: the last step
  of the outline.
* `TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_star_mul_of_finiteAdeleNorm_eq`: the Hasse
  principle for a cyclic extension `L / K` of CM fields with `L = K E'`.
* `TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_star_mul_of_prod_range_orderOf_eq`: the Hasse
  principle for `g ∈ Gal(L/E)`.

## References

Adapted from `New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There `E' / E` is cyclic of prime degree, `E'` is CM and `E` contains the 5040th roots of unity;
here `E' / E` is finite abelian, and only the two properties of `μ` above are assumed.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField.AdeleRing

namespace TauCeti.NumberField.IsCMField

/-- **Hasse's norm theorem in self-adjoint form.** Let `L / K` be a cyclic extension of number
fields with generator `g`, with `L` a CM field and `K` totally complex, and let `u` be a finite
idele of `L`. If `N_{L/K}(u)` is an element of `Kˣ` times `N_{L/K}(s · star s)` for a finite idele
`s` of `L`, then `star c · (z · u) · g c` is self-adjoint for some `z ∈ Lˣ` and some finite idele
`c` of `L`. -/
theorem exists_isSelfAdjoint_star_mul_mul_finiteAdeleEquiv {K L : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] [Field L] [NumberField L] [IsCMField L] [Algebra K L] [IsGalois K L]
    {g : L ≃ₐ[K] L} (hg : ∀ σ : L ≃ₐ[K] L, σ ∈ Subgroup.zpowers g) {u s : (𝔸ᶠ[L])ˣ} {k : Kˣ}
    (hu : Units.map (finiteAdeleNorm K L) u =
      FiniteAdeleRing.unitEmbedding (𝓞 K) K k * Units.map (finiteAdeleNorm K L) (s * star s)) :
    ∃ (z : Lˣ) (c : (𝔸ᶠ[L])ˣ), IsSelfAdjoint (star (c : 𝔸ᶠ[L]) *
      (algebraMap L 𝔸ᶠ[L] z * u) * finiteAdeleEquiv L L g.toRingEquiv c) := by
  -- `s · star s / u` has principal norm, so it is principal up to a coboundary.
  have hk : Units.map (finiteAdeleNorm K L) (s * star s / u) =
      FiniteAdeleRing.unitEmbedding (𝓞 K) K k⁻¹ := by
    rw [map_div, hu, map_inv, div_mul_cancel_right]
  obtain ⟨z, c, -, hc, h⟩ :=
    exists_norm_eq_and_isUnit_div_mul_finiteAdeleEquiv_eq_of_isTotallyComplex hg
      (congrArg Units.val hk)
  refine ⟨z, hc.unit, ?_⟩
  -- So `z · u · g c = s · star s · c`.
  have hsplit : FiniteAdeleRing.unitEmbedding (𝓞 L) L z * u =
      s * star s * (FiniteAdeleRing.unitEmbedding (𝓞 L) L z / (s * star s / u)) := by
    rw [div_div_eq_mul_div, mul_div_cancel]
  have hzu : algebraMap L 𝔸ᶠ[L] z * u * finiteAdeleEquiv L L g.toRingEquiv c =
      s * star (s : 𝔸ᶠ[L]) * c := by
    have h' := congrArg Units.val hsplit
    rw [Units.val_mul, FiniteAdeleRing.unitEmbedding_apply, Units.val_mul] at h'
    rw [h', mul_assoc, h, Units.val_mul, Units.coe_star]
  rw [IsUnit.unit_spec, mul_assoc, hzu, isSelfAdjoint_iff]
  simp only [star_mul, star_star]
  ring

/-- **Hasse principle for self-adjoint ideles over a cyclic extension `L / K`.** Let `E ⊆ K ⊆ L`
be CM fields with `L / K` cyclic, generated by `g`, and let `L = K E'` for a finite abelian
extension `E'` of `E`. Let `μ` be a homomorphism on the finite ideles of `E` that kills `Eˣ`,
such that `μ (t · star t) = 1` only for `t ∈ Eˣ · N_{E'/E}(𝔸ᶠ[E']ˣ)`. Let `u` be a finite idele
of `L` with `μ (N_{L/E} u) = 1` and `N_{L/K} u = x · star (N_{L/K} u)` for some `x ∈ K`. Then
`star c · (z · u) · g c` is self-adjoint for some `z ∈ Lˣ` and some finite idele `c` of `L`. -/
theorem exists_isSelfAdjoint_star_mul_of_finiteAdeleNorm_eq {E E' K L : Type} [Field E]
    [NumberField E] [IsCMField E] [Field E'] [NumberField E'] [Field K] [NumberField K]
    [IsCMField K] [Field L] [NumberField L] [IsCMField L] [Algebra E E'] [Algebra E K] [Algebra E L]
    [Algebra E' L] [Algebra K L] [IsScalarTower E E' L] [IsScalarTower E K L]
    [IsAbelianGalois E E']
    (hL : (IsScalarTower.toAlgHom E K L).fieldRange ⊔ (IsScalarTower.toAlgHom E E' L).fieldRange =
      ⊤) {M : Type*} [CommGroup M] {μ : (𝔸ᶠ[E])ˣ →* M}
    (hμ : ∀ a : Eˣ, μ (FiniteAdeleRing.unitEmbedding (𝓞 E) E a) = 1)
    (hμN : ∀ t : (𝔸ᶠ[E])ˣ, μ (t * star t) = 1 → ∃ (a : Eˣ) (y : (𝔸ᶠ[E'])ˣ),
      t = FiniteAdeleRing.unitEmbedding (𝓞 E) E a * Units.map (finiteAdeleNorm E E') y)
    {g : L ≃ₐ[K] L} (hg : ∀ σ : L ≃ₐ[K] L, σ ∈ Subgroup.zpowers g) {u : (𝔸ᶠ[L])ˣ}
    (hu : μ (Units.map (finiteAdeleNorm E L) u) = 1) {x : K}
    (hx : finiteAdeleNorm K L u = algebraMap K 𝔸ᶠ[K] x * star (finiteAdeleNorm K L u)) :
    ∃ (z : Lˣ) (c : (𝔸ᶠ[L])ˣ), IsSelfAdjoint (star (c : 𝔸ᶠ[L]) *
      (algebraMap L 𝔸ᶠ[L] z * u) * finiteAdeleEquiv L L g.toRingEquiv c) := by
  have : IsGalois K L := .tower_top_of_fieldRange_sup_fieldRange_eq_top hL
  have hstar (F F' : Type) [Field F] [NumberField F] [IsCMField F] [Field F'] [NumberField F']
      [IsCMField F'] [Algebra F F'] (t : (𝔸ᶠ[F'])ˣ) : Units.map (finiteAdeleNorm F F') (star t) =
        star (Units.map (finiteAdeleNorm F F') t) :=
    Units.ext (finiteAdeleNorm_star (t : 𝔸ᶠ[F']))
  -- `N_{L/K} u` is `y⁻¹ a · (w · star w)`.
  obtain ⟨y, hy⟩ := exists_isSelfAdjoint_unitEmbedding_mul hx
  obtain ⟨a, w, -, hw⟩ := exists_eq_algebraMap_mul_mul_star_of_isSelfAdjoint
    (t := FiniteAdeleRing.unitEmbedding (𝓞 K) K y * Units.map (finiteAdeleNorm K L) u) hy
  have hNu : Units.map (finiteAdeleNorm K L) u =
      FiniteAdeleRing.unitEmbedding (𝓞 K) K (y⁻¹ * a) * (w * star w) := by
    rw [map_mul, map_inv, mul_assoc, eq_inv_mul_iff_mul_eq]
    exact Units.ext (hw.trans (mul_assoc _ _ _))
  -- `μ` kills the norm of `w · star w` to `E`, so class field theory applies to `w`.
  have hμw : μ (Units.map (finiteAdeleNorm E K) w * star (Units.map (finiteAdeleNorm E K) w)) =
      1 := by
    -- The norm of `u` to `E` is principal times the norm of `w · star w`.
    obtain ⟨a', ha'⟩ : ∃ a' : Eˣ, Units.map (finiteAdeleNorm E L) u =
        FiniteAdeleRing.unitEmbedding (𝓞 E) E a' *
          (Units.map (finiteAdeleNorm E K) w * star (Units.map (finiteAdeleNorm E K) w)) :=
      ⟨_, by rw [← finiteAdeleNorm_comp E K L, Units.map_comp, MonoidHom.comp_apply, hNu, map_mul,
        unitsMap_finiteAdeleNorm_unitEmbedding, map_mul _ w, hstar]⟩
    rwa [ha', map_mul, hμ, one_mul] at hu
  obtain ⟨b, -, s, rfl⟩ := mem_finiteIdeleNormGroupWithTotallyPositiveUnits_iff.mp
    ((mem_finiteIdeleNormGroupWithTotallyPositiveUnits_iff_of_sup_eq_top hL w).mpr (by
      obtain ⟨a', y', h⟩ := hμN _ hμw
      exact mem_finiteIdeleNormGroupWithTotallyPositiveUnits_iff.mpr
        ⟨a', isTotallyPositive_iff.mpr fun v hv ↦ absurd hv
          (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex v)), y',
          h.symm⟩))
  refine exists_isSelfAdjoint_star_mul_mul_finiteAdeleEquiv hg (s := s)
    (k := y⁻¹ * a * (b * star b)) ?_
  have hb : star (FiniteAdeleRing.unitEmbedding (𝓞 K) K b) =
      FiniteAdeleRing.unitEmbedding (𝓞 K) K (star b) :=
    Units.ext (by simp [NumberField.IsCMField.star_eq_complexConj])
  rw [hNu, map_mul _ s, hstar, star_mul, hb, map_mul _ (y⁻¹ * a), map_mul _ b]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- **Hasse principle for self-adjoint ideles in one CM field.** Let `E ⊆ E' ⊆ L` be number fields
with `E` and `L` CM and `E' / E` finite abelian. Let `μ` be a homomorphism on the finite ideles of
`E` that kills `Eˣ`, such that `μ (t · star t) = 1` only for `t ∈ Eˣ · N_{E'/E}(𝔸ᶠ[E']ˣ)`. Let
`g ∈ Gal(L/E)` fix an element `x` with `L = E'(x)`, and let `u` be a finite idele of `L` with
`μ (N_{L/E} u) = 1` whose twisted norm `N = ∏_{i < n} g ^ i u`, where `n` is the order of `g`,
satisfies `N = x · star N`. Then `star c · (z · u) · g c` is self-adjoint for some `z ∈ Lˣ` and
some finite idele `c` of `L`. -/
theorem exists_isSelfAdjoint_star_mul_of_prod_range_orderOf_eq {E E' L : Type} [Field E]
    [NumberField E] [IsCMField E] [Field E'] [NumberField E'] [Field L] [NumberField L]
    [IsCMField L] [Algebra E E'] [Algebra E L] [Algebra E' L] [IsScalarTower E E' L]
    [IsAbelianGalois E E'] {M : Type*} [CommGroup M] {μ : (𝔸ᶠ[E])ˣ →* M}
    (hμ : ∀ a : Eˣ, μ (FiniteAdeleRing.unitEmbedding (𝓞 E) E a) = 1)
    (hμN : ∀ t : (𝔸ᶠ[E])ˣ, μ (t * star t) = 1 → ∃ (a : Eˣ) (y : (𝔸ᶠ[E'])ˣ),
      t = FiniteAdeleRing.unitEmbedding (𝓞 E) E a * Units.map (finiteAdeleNorm E E') y)
    {g : L ≃ₐ[E] L} {x : L} (hgx : g x = x) (hx : IntermediateField.adjoin E' {x} = ⊤)
    {u : (𝔸ᶠ[L])ˣ} (hu : μ (Units.map (finiteAdeleNorm E L) u) = 1)
    (hN : ∏ i ∈ Finset.range (orderOf g), finiteAdeleEquiv L L (g.toRingEquiv ^ i) u =
      algebraMap L 𝔸ᶠ[L] x *
        star (∏ i ∈ Finset.range (orderOf g), finiteAdeleEquiv L L (g.toRingEquiv ^ i) u)) :
    ∃ (z : Lˣ) (c : (𝔸ᶠ[L])ˣ), IsSelfAdjoint (star (c : 𝔸ᶠ[L]) *
      (algebraMap L 𝔸ᶠ[L] z * u) * finiteAdeleEquiv L L g.toRingEquiv c) := by
  -- Apply the previous theorem to the fixed field `K` of `g`.
  let K : IntermediateField E L := IntermediateField.fixedField (Subgroup.zpowers g)
  have : IsGalois K L := IsGalois.of_fixed_field L (Subgroup.zpowers g)
  have : IsTotallyComplex K := isTotallyComplex_of_algebra E K
  have : IsCMField K := .of_algebra K L
  let e := IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers g)
  let g' : L ≃ₐ[K] L := e ⟨g, Subgroup.mem_zpowers g⟩
  have hg' (σ : L ≃ₐ[K] L) : σ ∈ Subgroup.zpowers g' := by
    obtain ⟨⟨_, n, rfl⟩, rfl⟩ := e.surjective σ
    exact ⟨n, by simp only [g', ← map_zpow]; exact congrArg e (Subtype.ext (by simp))⟩
  have hgg' : g'.toRingEquiv = g.toRingEquiv :=
    RingEquiv.ext <| congrFun <| IntermediateField.coe_subgroupEquivAlgEquiv_apply
      (Subgroup.zpowers g) ⟨g, Subgroup.mem_zpowers g⟩
  have hord : orderOf g' = orderOf g := by
    rw [e.orderOf_eq, Subgroup.orderOf_mk]
  have hxK : x ∈ K := (IntermediateField.mem_fixedField_iff _ _).mpr fun f hf ↦ by
    simpa using smul_eq_self_of_mem_zpowers (a := x) hf hgx
  have hL : (IsScalarTower.toAlgHom E K L).fieldRange ⊔
      (IsScalarTower.toAlgHom E E' L).fieldRange = ⊤ := by
    have hadj : IntermediateField.adjoin E {x} ≤ (IsScalarTower.toAlgHom E K L).fieldRange :=
      IntermediateField.adjoin_simple_le_iff.mpr (AlgHom.mem_fieldRange.mpr ⟨⟨x, hxK⟩, rfl⟩)
    exact top_le_iff.mp ((IntermediateField.adjoin_sup_fieldRange_eq_top E E' L hx).ge.trans
      (sup_le_sup_right hadj _))
  rw [← hgg']
  refine exists_isSelfAdjoint_star_mul_of_finiteAdeleNorm_eq hL hμ hμN hg' hu (x := ⟨x, hxK⟩)
    (finiteAdeleExtension_injective K L ?_)
  rw [map_mul, finiteAdeleExtension_star, finiteAdeleExtension_algebraMap,
    finiteAdeleExtension_finiteAdeleNorm_eq_prod_range_orderOf hg', hord, hgg']
  exact hN

end TauCeti.NumberField.IsCMField
