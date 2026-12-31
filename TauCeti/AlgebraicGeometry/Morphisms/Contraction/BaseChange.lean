/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Pushout
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion

/-!
# Base change of a contraction defined by an invertible sheaf

A contraction `c : X ⟶ Q`, a proper morphism with `c_* 𝒪_X = 𝒪_Q`, need not remain one after a base
change `S' ⟶ S` when `X` and `Q` are schemes over `S`: the direct image of `𝒪_X` need not commute
with it. This file gives a condition under which it does. Let `q : Q ⟶ S` be a morphism with `c ≫ q`
quasi-compact, and suppose that `Q` is covered by affine opens `D`, each with an affine open `W` of
`S`, such that

* the preimage of `D` in `X` is the nonvanishing locus `X_s` of a section `s`, over the preimage of
  `W`, of an invertible sheaf `L` on `X`;
* the formation of the direct image of `Lⁿ` along `c ≫ q : X ⟶ S` commutes with the base change, for
  infinitely many `n`.

Then the base change `c' : X' ⟶ Q'` of `c` along `S' ⟶ S` is a contraction. The first condition on a
cover of all of `Q` makes `q` quasi-separated. If `c ≫ q` is assumed quasi-separated, both
conditions are only needed on charts: it is enough that every point of `Q'` lies over some `D` with
the first condition and over an affine open `W'` of `S'` such that the base change morphism of the
direct image of `Lⁿ` is an isomorphism on the sections over `W'` for infinitely many `n`.

For the functions on `D` are the functions on `X_s`, the formation of the first commutes with base
change since `D` is affine, and the formation of the second does by the second condition
(`AlgebraicGeometry.Scheme.Modules.isPushout_appLE_nonvanishingLocus`).

The first condition holds with `L` a power of `c^* B` when `B` is a relatively ample sheaf on `Q`.
Neither flatness nor a finiteness condition on `S` or `S'` is assumed.

## Main results

* `CategoryTheory.IsPullback.isContraction_of_isIso_pushforwardBaseChange_app`: the statement above
  with the conditions on charts, for `c ≫ q` quasi-compact and quasi-separated.
* `CategoryTheory.IsPullback.isContraction_of_isIso_pushforwardBaseChange`: the statement above
  with the first condition on a cover of `Q` and the second on all of `S'`, for `c ≫ q`
  quasi-compact.

## References

* F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks `M_{g,n}`*,
  Math. Scand. 52 (1983), 161–199, §1 and Proposition 2.1, p. 174, for the contraction of a pointed
  curve, which commutes with base change because it is the homogeneous spectrum of an algebra whose
  graded pieces do. Here the graded algebra is replaced by the functions on the charts `D`, and only
  infinitely many of the graded pieces are used.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Lemma II.5.14.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace TauCeti
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Q S X' Q' S' : Scheme.{u}} {c : X ⟶ Q} {q : Q ⟶ S} {g : S' ⟶ S}
  {c' : X' ⟶ Q'} {q' : Q' ⟶ S'} {gQ : Q' ⟶ Q} {gX : X' ⟶ X}

/-- Base change on one chart. Let `c : X ⟶ Q` be a contraction and `q : Q ⟶ S` a morphism with
`c ≫ q` quasi-compact and quasi-separated, let `X' = X ×_Q Q'` and `Q' = Q ×_S S'` be cartesian
squares, and let `L` be an invertible sheaf on `X`. Let `D` be an affine open of `Q` whose preimage
in `X` is the nonvanishing locus of a section of `L` over the preimage of an affine open `W` of `S`,
and let `W₁ ⊆ W'` be affine opens of `S'` with `W₁` over `W`. If for infinitely many `n` the base
change morphism of the direct image of `Lⁿ` along `c ≫ q` is an isomorphism on the sections over
`W'`, then the functions on the open `D ×_W W₁` of `Q'` are the functions on its preimage in
`X'`. -/
private theorem _root_.CategoryTheory.IsPullback.isIso_app_inf_of_isPullback [IsContraction c]
    (HX : IsPullback gX c' c gQ) (HQ : IsPullback gQ q' q g) [QuasiCompact (c ≫ q)]
    [QuasiSeparated (c ≫ q)]
    (L : X.Modules) [SheafOfModules.isInvertible X L] {W : S.Opens} (hW : IsAffineOpen W)
    {W' W₁ : S'.Opens} (hW' : IsAffineOpen W') (hW₁ : IsAffineOpen W₁) (hle : W₁ ≤ W')
    (h : W₁ ≤ g ⁻¹ᵁ W) (hL : ∃ᶠ n in Filter.atTop,
      IsIso (((pushforwardBaseChange (HX.paste_vert HQ).toCommSq).app (tensorPow L n)).app W'))
    (s : Γ(L, (c ≫ q) ⁻¹ᵁ W)) {D : Q.Opens} (hD : IsAffineOpen D)
    (hs : c ⁻¹ᵁ D = L.nonvanishingLocus s) : IsIso (c'.app (gQ ⁻¹ᵁ D ⊓ q' ⁻¹ᵁ W₁)) := by
  have : QuasiCompact (c' ≫ q') := MorphismProperty.of_isPullback (HX.paste_vert HQ) ‹_›
  have : QuasiSeparated (c' ≫ q') := MorphismProperty.of_isPullback (HX.paste_vert HQ) ‹_›
  have hDW : D ≤ q ⁻¹ᵁ W :=
    le_preimage_of_preimage_le_of_comp_eq (i := c) rfl (hs.trans_le (L.nonvanishingLocus_le s))
  let D' := gQ ⁻¹ᵁ D ⊓ q' ⁻¹ᵁ W₁
  let E := L.nonvanishingLocus s
  have hV : c' ⁻¹ᵁ D' = (c' ≫ q') ⁻¹ᵁ W₁ ⊓ gX ⁻¹ᵁ E := by
    simp only [D', E, Scheme.Hom.preimage_inf, Scheme.Hom.comp_preimage,
      preimage_preimage_eq_of_comp_eq HX.w D, hs, inf_comm]
  have h₁ := (isIso_pushoutSection_iff HQ h hDW rfl).mp
    (isIso_pushoutSection_of_isAffineOpen HQ h hDW rfl hW hW₁ hD)
  -- Both direct images are quasi-coherent, so the isomorphisms over `W'` restrict to `W₁`.
  have h₂ := isPushout_appLE_nonvanishingLocus L (HX.paste_vert HQ).toCommSq hW hW₁
    ((c' ≫ q').isCompact_preimage hW₁.isCompact)
    ((c' ≫ q').isQuasiSeparated_preimage hW₁.isQuasiSeparated) h
    (hL.mono fun n _ ↦ (ConcreteCategory.isIso_iff_bijective _).mpr
      (Hom.bijective_app_of_le (M := (pullback g).obj ((pushforward (c ≫ q)).obj (tensorPow L n)))
        (N := (pushforward (c' ≫ q')).obj ((pullback gX).obj (tensorPow L n))) _ hW' hW₁ hle
        (ConcreteCategory.bijective_of_isIso _))) s hV
  -- The functions on `D` are the functions on `c⁻¹ D`, the nonvanishing locus of `s`.
  have : IsIso (c.appLE D E hs.ge) := c.isIso_appLE hs.symm
  -- So the functions on `D'` and on `c'⁻¹ D'` are the same base change.
  have h₃ : IsPushout (gQ.appLE D D' inf_le_left) (c.appLE D E hs.ge)
      (c'.appLE D' (c' ⁻¹ᵁ D') le_rfl) (gX.appLE E (c' ⁻¹ᵁ D') (hV.trans_le inf_le_right)) := by
    refine IsPushout.of_top (h₁₁ := g.appLE W W₁ h) (v₁₁ := q.appLE W D hDW)
      (v₁₂ := q'.appLE W₁ D' inf_le_right) ?_ ?_ h₁.flip
    · simpa only [Scheme.Hom.appLE_comp_appLE] using h₂
    · exact HX.flip.toCommSq.appLE_comp_appLE_eq _ _ _ _ _ _ _ _
  have := h₃.isIso_inl_of_isIso
  rwa [Scheme.Hom.appLE_eq_app] at this

/-- **A base-change criterion for contractions defined by invertible sheaves, on charts.** Let
`c : X ⟶ Q` be a contraction and `q : Q ⟶ S` a morphism with `c ≫ q` quasi-compact and
quasi-separated, let `g : S' ⟶ S` be any morphism, and let `c' : X' ⟶ Q'` be the base change of `c`,
given by cartesian squares `Q' = Q ×_S S'` and `X' = X ×_Q Q'`. Suppose that for every point `y` of
`Q'` there are an invertible sheaf `L` on `X`, affine opens `W` of `S`, `D` of `Q` and `W'` of `S'`,
and a section `s` of `L` over the preimage of `W`, such that the image of `y` in `Q` lies in `D` and
its image in `S'` lies in `W'`, the preimage `c⁻¹ D` is the nonvanishing locus of `s`, and the base
change morphism `g^* (c ≫ q)_* Lⁿ ⟶ (c' ≫ q')_* gX^* Lⁿ` is an isomorphism on the sections over `W'`
for infinitely many `n`. Then `c'` is a contraction. -/
theorem _root_.CategoryTheory.IsPullback.isContraction_of_isIso_pushforwardBaseChange_app
    [IsContraction c] (HX : IsPullback gX c' c gQ) (HQ : IsPullback gQ q' q g)
    [QuasiCompact (c ≫ q)] [QuasiSeparated (c ≫ q)]
    (hcov : ∀ y : Q', ∃ (L : InvertibleSheaf X) (W : S.Opens) (s : Γ(L.obj, (c ≫ q) ⁻¹ᵁ W))
      (D : Q.Opens) (W' : S'.Opens), IsAffineOpen W ∧ IsAffineOpen D ∧ IsAffineOpen W' ∧
        gQ y ∈ D ∧ q' y ∈ W' ∧ c ⁻¹ᵁ D = L.obj.nonvanishingLocus s ∧
        ∃ᶠ n in Filter.atTop, IsIso (((pushforwardBaseChange (HX.paste_vert HQ).toCommSq).app
          (tensorPow L.obj n)).app W')) :
    IsContraction c' := by
  have : IsProper c' := MorphismProperty.of_isPullback HX inferInstance
  refine ⟨c'.isIso_app_of_forall_exists_isAffineOpen fun y ↦ ?_⟩
  obtain ⟨L, W, s, D, W', hW, hD, hW', hyD, hyW', hs, hL⟩ := hcov y
  have hDW : D ≤ q ⁻¹ᵁ W :=
    le_preimage_of_preimage_le_of_comp_eq (i := c) rfl (hs.trans_le (L.obj.nonvanishingLocus_le s))
  have hy := gQ.mem_preimage.mpr hyD
  have hyW := q'.mem_preimage.mp (HQ.flip.toCommSq.preimage_le_preimage_of_le hDW hy)
  -- Shrink `W'` to an affine neighbourhood `W₁` of `q' y` over `W`; then the chart
  -- `gQ⁻¹ D ∩ q'⁻¹ W₁` is the fibre product of `D` and `W₁` over `W`.
  obtain ⟨W₁, hW₁, hyW₁, hle⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_inf.mpr ⟨hyW', hyW⟩)
  rw [Opens.carrier_eq_coe, SetLike.coe_subset_coe, le_inf_iff] at hle
  exact ⟨gQ ⁻¹ᵁ D ⊓ q' ⁻¹ᵁ W₁, Opens.mem_inf.mpr ⟨hy, q'.mem_preimage.mpr hyW₁⟩,
    HQ.isAffineOpen_preimage_inf_preimage hW hD hW₁ hDW hle.2,
    HX.isIso_app_inf_of_isPullback HQ L.obj hW hW' hW₁ hle.1 hle.2 hL s hD hs⟩

/-- **A base-change criterion for contractions defined by invertible sheaves.** Let `c : X ⟶ Q` be
a contraction and `q : Q ⟶ S` a morphism with `c ≫ q` quasi-compact, let `g : S' ⟶ S` be any
morphism, and let `c' : X' ⟶ Q'` be the base change of `c`, given by cartesian squares
`Q' = Q ×_S S'` and `X' = X ×_Q Q'`. Suppose that for every point `y` of `Q` there are an
invertible sheaf `L` on `X`, an affine open `W` of `S`, a section `s` of `L` over the preimage of
`W` and an affine open neighbourhood `D` of `y` such that `c⁻¹ D` is the nonvanishing locus of `s`,
and such that the base change morphism `g^* (c ≫ q)_* Lⁿ ⟶ (c' ≫ q')_* gX^* Lⁿ` is an isomorphism
for infinitely many `n`. Then `c'` is a contraction. -/
theorem _root_.CategoryTheory.IsPullback.isContraction_of_isIso_pushforwardBaseChange
    [IsContraction c] (HX : IsPullback gX c' c gQ) (HQ : IsPullback gQ q' q g)
    [QuasiCompact (c ≫ q)]
    (hcov : ∀ y : Q, ∃ (L : InvertibleSheaf X) (W : S.Opens) (s : Γ(L.obj, (c ≫ q) ⁻¹ᵁ W))
      (D : Q.Opens), IsAffineOpen W ∧ IsAffineOpen D ∧ y ∈ D ∧
        c ⁻¹ᵁ D = L.obj.nonvanishingLocus s ∧ ∃ᶠ n in Filter.atTop, IsIso
          ((pushforwardBaseChange (HX.paste_vert HQ).toCommSq).app (tensorPow L.obj n))) :
    IsContraction c' := by
  have : QuasiSeparated q := .of_forall_exists_preimage_eq_nonvanishingLocus c q fun y ↦
    have ⟨L, W, s, D, _, hD, hy, hs, _⟩ := hcov y
    ⟨L, W, s, D, hD.isQuasiSeparated, hy, hs⟩
  refine HX.isContraction_of_isIso_pushforwardBaseChange_app HQ fun y ↦ ?_
  obtain ⟨L, W, s, D, hW, hD, hy, hs, hL⟩ := hcov (gQ y)
  obtain ⟨W', hW', hyW', -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (q' y))
  exact ⟨L, W, s, D, W', hW, hD, hW', hy, hyW', hs, hL.mono fun _ _ ↦ inferInstance⟩

end TauCeti.AlgebraicGeometry
