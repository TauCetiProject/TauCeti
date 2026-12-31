/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.BoundedTorsion
import TauCeti.Algebra.Homology.ShortComplex.SerreClass
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.CategoryTheory.Abelian.CommSq.ShortExact

/-!
# Mayer–Vietoris sequences of Witt vector sheaves

Let `p` be a prime, `X` a scheme and `I`, `J` ideal sheaves on `X`. The closed subschemes `V(I)`
and `V(J)` have the scheme-theoretic union `V(I ⊓ J)` and intersection `V(I ⊔ J)`. Write
`WO_{V(I)}` for the direct image on `X` of the sheaf of Witt vectors of `V(I)`, a sheaf of abelian
groups on `X`. For `I ≤ J`, restricting Witt vectors from `V(I)` to the smaller closed subscheme
`V(J)` is a map `WO_{V(I)} ⟶ WO_{V(J)}`
(`AlgebraicGeometry.Scheme.IdealSheafData.pushforwardWittVectorSheafMap`).

The restrictions, and the inclusions of Witt ideal sheaves, form commutative squares, and the
Mayer–Vietoris sequences below are their short complexes `CategoryTheory.CommSq.shortComplex`. They
give two short exact sequences of sheaves of abelian groups on `X`, with no
hypothesis on `X`, `I` or `J`:

* `0 ⟶ WO_{V(I ⊓ J)} ⟶ WO_{V(I)} ⊞ WO_{V(J)} ⟶ WO_{V(I ⊔ J)} ⟶ 0`
  (`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_wittVectorMayerVietoris`), and
* `0 ⟶ W(I ⊓ J) ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0` for the Witt ideal sheaves
  (`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_wittIdealInclusionMayerVietoris_inf`).

Both rest on two facts about Witt coordinates. A Witt vector with all coordinates in `I` and in `J`
has its coordinates in `I ⊓ J`. Over an affine open, the Witt vectors with coordinates in
`I + J` are the sums `W(I) + W(J)` (`WittVector.ideal_sup`), so a Witt vector on `X` restricting
to zero on `V(I ⊔ J)` is, locally, the sum of one restricting to zero on `V(I)` and one restricting
to zero on `V(J)`. For the first sequence these are the hypotheses of the abelian-category
criterion `CategoryTheory.CommSq.shortExact_shortComplex_of_quotients`, which also gives the
Mayer–Vietoris sequence of structure sheaves
`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_mayerVietoris`. For the second, the first fact
makes the square of Witt ideal sheaves a pullback
(`AlgebraicGeometry.Scheme.IdealSheafData.isPullback_wittIdealSheafInclusion`), and the second
makes `WI ⊞ WJ ⟶ W(I ⊔ J)` an epimorphism.

Rationally, a closed cover of `X` gives a Mayer–Vietoris sequence for `WO_X` itself. In the isogeny
category, the Serre quotient of sheaves of abelian groups on `X` by the sheaves of bounded torsion,
the sequence of restrictions

`0 ⟶ WO_X ⟶ WO_{V(I)} ⊞ WO_{V(J)} ⟶ WO_{V(I ⊔ J)} ⟶ 0`

is short exact as soon as `WO_X ⟶ WO_{V(I ⊓ J)}` is an isomorphism up to bounded torsion
(`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_map_wittVectorRestrictMayerVietoris`). If `p`
vanishes on `X`, this holds exactly when `I ⊓ J` is nil of bounded exponent
(`AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittVectorSheafRestrict_iff`), for instance
when `V(I)` and `V(J)` cover a noetherian `X` (the variant
`shortExact_map_wittVectorRestrictMayerVietoris_of_support_cover`).
Likewise, for an ideal sheaf `K ≤ I ⊓ J` such that `WK ⟶ W(I ⊓ J)` is an isomorphism up to bounded
torsion, the sequence `0 ⟶ WK ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0` is short exact in the isogeny category
(`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_map_wittIdealInclusionMayerVietoris`). If `p`
vanishes on `X`, this holds when a uniform `p`-power of every section of `I ⊓ J` lies in `K`
(`shortExact_map_wittIdealInclusionMayerVietoris_of_pow_mem`), for instance when `V(I)` and `V(J)`
cover the closed subscheme `V(K)` of a noetherian `X`
(`shortExact_map_wittIdealInclusionMayerVietoris_of_support_cover`).

These are the Mayer–Vietoris sequences through which Witt vector cohomology of a union of two
closed subschemes, and with compact supports along a boundary, is computed from the pieces and
their intersection.

## References

* P. Berthelot, S. Bloch and H. Esnault, *On Witt vector cohomology for singular varieties*,
  Compos. Math. 143 (2007), Proposition 2.2 and Corollary 2.3, with their proofs.
* Y. Nakamura and H. Tanaka, *A Witt Nadel vanishing theorem for threefolds*, Compos. Math. 156
  (2020), Lemma 2.18.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite ObjectProperty

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}}

/-! ### Witt vectors on a union and on an intersection -/

/-- A map into `WO_X` vanishes after restriction to the union `V(I ⊓ J)` exactly when it vanishes
after restriction to `V(I)` and to `V(J)`: a Witt vector has its coordinates in `I ⊓ J` exactly
when they lie in `I` and in `J`. -/
theorem comp_wittVectorSheafRestrict_inf_eq_zero_iff {I J : X.IdealSheafData}
    {F : TopCat.Sheaf AddCommGrpCat.{u} X} (x : F ⟶ X.wittVectorAddCommGrpSheaf p) :
    x ≫ (I ⊓ J).wittVectorSheafRestrict p = 0 ↔
      x ≫ I.wittVectorSheafRestrict p = 0 ∧ x ≫ J.wittVectorSheafRestrict p = 0 := by
  have hrange (U : X.Opens) : (((I ⊓ J).wittIdealSheafι p).hom.app (op U)).hom.range =
      ((I.wittIdealSheafι p).hom.app (op U)).hom.range ⊓
        ((J.wittIdealSheafι p).hom.app (op U)).hom.range := by
    have hker : RingHom.ker ((I ⊓ J).subschemeι.app U).hom =
        RingHom.ker (I.subschemeι.app U).hom ⊓ RingHom.ker (J.subschemeι.app U).hom :=
      Ideal.ext fun a ↦ by simp only [Ideal.mem_inf, RingHom.mem_ker, ← mem_sections_iff,
        sections_inf]
    have hmem (y : WittVector p Γ(X, U)) :
        y ∈ WittVector.ideal p (RingHom.ker ((I ⊓ J).subschemeι.app U).hom) ↔
          y ∈ WittVector.ideal p (RingHom.ker (I.subschemeι.app U).hom) ∧
            y ∈ WittVector.ideal p (RingHom.ker (J.subschemeι.app U).hom) := by
      rw [hker, WittVector.ideal_inf, Ideal.mem_inf]
    -- A section `y` of the abelian-group sheaf `WO_X` over `U` is by definition a Witt vector
    -- over `Γ(X, U)`, but `rw` and `simp` cannot use `mem_range_wittIdealSheafι_app_iff`, which is
    -- stated for Witt vectors, on it. So the membership criteria are chained by `Iff.trans`, and
    -- the coordinate condition `hmem` is stated separately on Witt vectors.
    ext y
    rw [AddSubgroup.mem_inf]
    exact ((I ⊓ J).mem_range_wittIdealSheafι_app_iff p U y).trans ((hmem y).trans
      ((I.mem_range_wittIdealSheafι_app_iff p U y).and
        (J.mem_range_wittIdealSheafι_app_iff p U y)).symm)
  simp only [comp_wittVectorSheafRestrict_eq_zero_iff, hrange, le_inf_iff, forall_and]

/-- The Witt vectors with coordinates in `J`, restricted to `V(I)`, are the Witt vectors on `V(I)`
restricting to zero on `V(I ⊔ J)`: the sequence `WJ ⟶ ι_* WO_{V(I)} ⟶ ι_* WO_{V(I ⊔ J)}` is
exact. -/
private theorem exact_wittIdealSheafι_wittVectorSheafRestrict_sup (I J : X.IdealSheafData) :
    (ShortComplex.mk (J.wittIdealSheafι p ≫ I.wittVectorSheafRestrict p)
      (pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J)) (by
        rw [Category.assoc, wittVectorSheafRestrict_pushforwardWittVectorSheafMap,
          wittIdealSheafι_wittVectorSheafRestrict_of_le p le_sup_right])).Exact := by
  refine TopCat.Sheaf.exact_of_isBasis.{u, u} X.isBasis_affineOpens fun V hV s hs ↦ ?_
  have h : I ≤ I ⊔ J := le_sup_left
  -- Over the affine open `V`, the functions on `V(I)` restricting to zero on `V(I ⊔ J)` are the
  -- restrictions of the sections of `I ⊔ J`, hence of those of `J`, as `I` restricts to zero.
  have hker : RingHom.ker ((inclusion h).appLE (I.subschemeι ⁻¹ᵁ V) ((I ⊔ J).subschemeι ⁻¹ᵁ V)
      (inclusion_preimage_subschemeι_preimage h V).ge).hom =
        (J.ideal ⟨V, hV⟩).map (I.subschemeι.app V).hom := by
    have hI : (I.ideal ⟨V, hV⟩).map (I.subschemeι.app V).hom = ⊥ :=
      (Ideal.map_eq_bot_iff_le_ker _).2 (I.ker_subschemeι_app ⟨V, hV⟩).ge
    rw [← Scheme.Hom.ker_ideal_eq_ker_appLE (inclusion h) (hV.preimage I.subschemeι)
      (inclusion_preimage_subschemeι_preimage h V), Scheme.Hom.ker_apply,
      ker_inclusion_app h ⟨V, hV⟩, ideal_sup, Pi.sup_apply, Ideal.map_sup, hI, bot_sup_eq]
  have hsurj := I.subschemeι_app_surjective ⟨V, hV⟩
  -- So the Witt vectors on `V(I)` restricting to zero on `V(I ⊔ J)` are the image of `W(J(V))`.
  have hkerW : RingHom.ker (WittVector.map (p := p) ((inclusion h).appLE (I.subschemeι ⁻¹ᵁ V)
      ((I ⊔ J).subschemeι ⁻¹ᵁ V) (inclusion_preimage_subschemeι_preimage h V).ge).hom) =
        (WittVector.ideal p (J.ideal ⟨V, hV⟩)).map (WittVector.map (I.subschemeι.app V).hom) := by
    rw [WittVector.ker_map, hker, WittVector.map_map_ideal_of_surjective _ hsurj]
  -- Sections of the abelian-group sheaf `ι_* WO_{V(I)}` over `V` are by definition Witt vectors
  -- over `Γ(V(I), ι⁻¹ V)`, and the zero section is the zero Witt vector. No rewrite lemma makes
  -- this identification, so `hs` is read as an equation of Witt vectors by `Eq.trans`.
  obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (WittVector.map_surjective _ hsurj)).1
    (hkerW.le (RingHom.mem_ker.2
      ((pushforwardWittVectorSheafMap_hom_app_apply p h V s).symm.trans hs)))
  obtain ⟨t, rfl⟩ := (J.mem_range_wittIdealSheafι_app_iff_forall_coeff_mem p ⟨V, hV⟩ b).2
    (WittVector.mem_ideal_iff.1 hb)
  -- on sections, the composite `WJ ⟶ WO_X ⟶ ι_* WO_{V(I)}` applies the two maps in turn
  exact ⟨t, I.wittVectorSheafRestrict_hom_app_apply p V _⟩

/-- A Witt vector on `X` restricting to zero on `V(I ⊔ J)` is, after refining its source, the sum
of a Witt vector with coordinates in `I` and one with coordinates in `J`. -/
private theorem exists_eq_add_of_comp_wittVectorSheafRestrict_sup_eq_zero
    {I J : X.IdealSheafData} {A : TopCat.Sheaf AddCommGrpCat.{u} X}
    (y : A ⟶ X.wittVectorAddCommGrpSheaf p) (hy : y ≫ (I ⊔ J).wittVectorSheafRestrict p = 0) :
    ∃ (A' : TopCat.Sheaf AddCommGrpCat.{u} X) (π : A' ⟶ A) (_ : Epi π)
      (c : A' ⟶ I.wittIdealSheaf p) (e : A' ⟶ J.wittIdealSheaf p),
      π ≫ y = c ≫ I.wittIdealSheafι p + e ≫ J.wittIdealSheafι p := by
  have hS := exact_wittIdealSheafι_wittVectorSheafRestrict_sup p I J
  rw [ShortComplex.exact_iff_exact_up_to_refinements] at hS
  obtain ⟨A', π, _, e, he⟩ := hS (y ≫ I.wittVectorSheafRestrict p) (by
    simpa only [Category.assoc, wittVectorSheafRestrict_pushforwardWittVectorSheafMap] using hy)
  -- `π ≫ y - e ≫ ι_J` restricts to zero on `V(I)`, so it is a section of `WI`.
  obtain ⟨c, hc⟩ := KernelFork.IsLimit.lift' (I.isLimitWittIdealSheafKernelFork p)
    (π ≫ y - e ≫ J.wittIdealSheafι p) (by
      dsimp only at he
      rw [Preadditive.sub_comp, Category.assoc, he, Category.assoc, sub_self])
  simp only [KernelFork.ι_ofι] at hc
  exact ⟨A', π, inferInstance, c, e, by rw [hc, sub_add_cancel]⟩

/-! ### The Mayer–Vietoris sequence of Witt vector sheaves -/

variable (I J : X.IdealSheafData)

/-- The square of restrictions of Witt vectors from `V(I ⊓ J)` to `V(I)` and `V(J)`, and from
these to `V(I ⊔ J)`, commutes. -/
theorem commSq_pushforwardWittVectorSheafMap :
    CommSq (pushforwardWittVectorSheafMap p (inf_le_left : I ⊓ J ≤ I))
      (pushforwardWittVectorSheafMap p (inf_le_right : I ⊓ J ≤ J))
      (pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J))
      (pushforwardWittVectorSheafMap p (le_sup_right : J ≤ I ⊔ J)) :=
  ⟨by simp only [pushforwardWittVectorSheafMap_comp]⟩

/-- **The Mayer–Vietoris sequence of Witt vector sheaves**
`ι_* WO_{V(I ⊓ J)} ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)}` of two closed subschemes,
whose maps are the restrictions of Witt vectors, with a sign on `ι_* WO_{V(J)}` in the first
map: the short complex of the square `commSq_pushforwardWittVectorSheafMap`. -/
@[expose] def wittVectorMayerVietoris : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  (commSq_pushforwardWittVectorSheafMap p I J).shortComplex

/-- The first term of the Mayer–Vietoris sequence is `ι_* WO_{V(I ⊓ J)}`. -/
@[simp]
theorem wittVectorMayerVietoris_X₁ :
    (wittVectorMayerVietoris p I J).X₁ = (TopCat.Sheaf.pushforward _ (I ⊓ J).subschemeι.base).obj
      ((I ⊓ J).subscheme.wittVectorAddCommGrpSheaf p) :=
  rfl

/-- The middle term of the Mayer–Vietoris sequence is `ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)}`. -/
@[simp]
theorem wittVectorMayerVietoris_X₂ :
    (wittVectorMayerVietoris p I J).X₂ =
      ((TopCat.Sheaf.pushforward _ I.subschemeι.base).obj
          (I.subscheme.wittVectorAddCommGrpSheaf p) ⊞
        (TopCat.Sheaf.pushforward _ J.subschemeι.base).obj
          (J.subscheme.wittVectorAddCommGrpSheaf p)) :=
  rfl

/-- The last term of the Mayer–Vietoris sequence is `ι_* WO_{V(I ⊔ J)}`. -/
@[simp]
theorem wittVectorMayerVietoris_X₃ :
    (wittVectorMayerVietoris p I J).X₃ = (TopCat.Sheaf.pushforward _ (I ⊔ J).subschemeι.base).obj
      ((I ⊔ J).subscheme.wittVectorAddCommGrpSheaf p) :=
  rfl

/-- The first map of the Mayer–Vietoris sequence pairs the restriction to `V(I)` with the negative
of the restriction to `V(J)`. -/
@[simp]
theorem wittVectorMayerVietoris_f : (wittVectorMayerVietoris p I J).f =
    biprod.lift (pushforwardWittVectorSheafMap p inf_le_left)
      (-pushforwardWittVectorSheafMap p inf_le_right) :=
  rfl

/-- The second map of the Mayer–Vietoris sequence is the sum of the two restrictions. -/
@[simp]
theorem wittVectorMayerVietoris_g : (wittVectorMayerVietoris p I J).g =
    biprod.desc (pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J))
      (pushforwardWittVectorSheafMap p (le_sup_right : J ≤ I ⊔ J)) :=
  rfl

/-- **The Mayer–Vietoris sequence of Witt vector sheaves is short exact**: for ideal sheaves `I`
and `J` on a scheme `X`, restricting Witt vectors gives the short exact sequence
`0 ⟶ ι_* WO_{V(I ⊓ J)} ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)} ⟶ 0`. -/
theorem shortExact_wittVectorMayerVietoris : (wittVectorMayerVietoris p I J).ShortExact :=
  -- A Witt vector restricting to zero on `V(I)` and on `V(J)` restricts to zero on `V(I ⊓ J)`, and
  -- one restricting to zero on `V(I ⊔ J)` is locally a sum of Witt vectors with coordinates in `I`
  -- and in `J`.
  (commSq_pushforwardWittVectorSheafMap p I J).shortExact_shortComplex_of_quotients
    ((I ⊓ J).wittVectorSheafRestrict p) (I.wittVectorSheafRestrict p)
    (J.wittVectorSheafRestrict p) ((I ⊔ J).wittVectorSheafRestrict p)
    (wittVectorSheafRestrict_pushforwardWittVectorSheafMap p _)
    (wittVectorSheafRestrict_pushforwardWittVectorSheafMap p _)
    (wittVectorSheafRestrict_pushforwardWittVectorSheafMap p _)
    (fun _ x hI hJ ↦ (comp_wittVectorSheafRestrict_inf_eq_zero_iff p x).2 ⟨hI, hJ⟩)
    fun _ x hx ↦
      have ⟨A', π, _, c, e, hce⟩ := exists_eq_add_of_comp_wittVectorSheafRestrict_sup_eq_zero p x hx
      ⟨A', π, inferInstance, c ≫ I.wittIdealSheafι p, e ≫ J.wittIdealSheafι p,
        by simp only [Category.assoc, wittIdealSheafι_wittVectorSheafRestrict, comp_zero],
        by simp only [Category.assoc, wittIdealSheafι_wittVectorSheafRestrict, comp_zero], hce⟩

/-! ### The Mayer–Vietoris sequence of Witt ideal sheaves -/

/-- For `K ≤ I ⊓ J`, the square of inclusions of `WK` into `WI` and `WJ`, and of these into
`W(I ⊔ J)`, commutes. -/
theorem commSq_wittIdealSheafInclusion {K : X.IdealSheafData} (hK : K ≤ I ⊓ J) :
    CommSq (wittIdealSheafInclusion p (hK.trans inf_le_left))
      (wittIdealSheafInclusion p (hK.trans inf_le_right))
      (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
      (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J)) :=
  ⟨by simp only [wittIdealSheafInclusion_comp]⟩

/-- The Mayer–Vietoris sequence `WK ⟶ WI ⊞ WJ ⟶ W(I ⊔ J)` of Witt ideal sheaves for an ideal sheaf
`K ≤ I ⊓ J`, whose maps are the inclusions, with a sign on `WJ` in the first map: the short complex
of the square `commSq_wittIdealSheafInclusion`. For `K = I ⊓ J` it is short exact
(`shortExact_wittIdealInclusionMayerVietoris_inf`). It is short exact up to bounded torsion when
`WK ⟶ W(I ⊓ J)` is an isomorphism up to bounded torsion
(`shortExact_map_wittIdealInclusionMayerVietoris`), for instance when `p` vanishes on `X` and a
uniform `p`-power of every section of `I ⊓ J` lies in `K`
(`shortExact_map_wittIdealInclusionMayerVietoris_of_pow_mem`). -/
@[expose] def wittIdealInclusionMayerVietoris {K : X.IdealSheafData} (hK : K ≤ I ⊓ J) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  (commSq_wittIdealSheafInclusion p I J hK).shortComplex

/-- The first term of the Mayer–Vietoris sequence of Witt ideal sheaves for `K ≤ I ⊓ J` is
`WK`. -/
@[simp]
theorem wittIdealInclusionMayerVietoris_X₁ {K : X.IdealSheafData} (hK : K ≤ I ⊓ J) :
    (wittIdealInclusionMayerVietoris p I J hK).X₁ = K.wittIdealSheaf p :=
  rfl

/-- The middle term of the Mayer–Vietoris sequence of Witt ideal sheaves for `K ≤ I ⊓ J` is
`WI ⊞ WJ`. -/
@[simp]
theorem wittIdealInclusionMayerVietoris_X₂ {K : X.IdealSheafData} (hK : K ≤ I ⊓ J) :
    (wittIdealInclusionMayerVietoris p I J hK).X₂ = (I.wittIdealSheaf p ⊞ J.wittIdealSheaf p) :=
  rfl

/-- The last term of the Mayer–Vietoris sequence of Witt ideal sheaves for `K ≤ I ⊓ J` is
`W(I ⊔ J)`. -/
@[simp]
theorem wittIdealInclusionMayerVietoris_X₃ {K : X.IdealSheafData} (hK : K ≤ I ⊓ J) :
    (wittIdealInclusionMayerVietoris p I J hK).X₃ = (I ⊔ J).wittIdealSheaf p :=
  rfl

/-- The first map of the Mayer–Vietoris sequence of Witt ideal sheaves for `K ≤ I ⊓ J` pairs
the inclusion into `WI` with the negative of the inclusion into `WJ`. -/
@[simp]
theorem wittIdealInclusionMayerVietoris_f {K : X.IdealSheafData} (hK : K ≤ I ⊓ J) :
    (wittIdealInclusionMayerVietoris p I J hK).f =
      biprod.lift (wittIdealSheafInclusion p (hK.trans inf_le_left))
        (-wittIdealSheafInclusion p (hK.trans inf_le_right)) :=
  rfl

/-- The second map of the Mayer–Vietoris sequence of Witt ideal sheaves for `K ≤ I ⊓ J` is the sum
of the two inclusions. -/
@[simp]
theorem wittIdealInclusionMayerVietoris_g {K : X.IdealSheafData} (hK : K ≤ I ⊓ J) :
    (wittIdealInclusionMayerVietoris p I J hK).g =
      biprod.desc (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
        (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J)) :=
  rfl

/-- The square of inclusions of `W(I ⊓ J)` into `WI` and `WJ`, and of these into `W(I ⊔ J)`, is a
pullback square: if Witt vectors with coordinates in `I` and in `J` agree, then their coordinates
lie in `I ⊓ J`. -/
theorem isPullback_wittIdealSheafInclusion :
    IsPullback (wittIdealSheafInclusion p (inf_le_left : I ⊓ J ≤ I))
      (wittIdealSheafInclusion p (inf_le_right : I ⊓ J ≤ J))
      (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
      (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J)) := by
  -- Sections of `WI` and `WJ` that agree in `W(I ⊔ J)` agree in `WO_X` ...
  have hι (s : PullbackCone (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
      (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J))) :
      s.fst ≫ I.wittIdealSheafι p = s.snd ≫ J.wittIdealSheafι p := by
    rw [← wittIdealSheafInclusion_wittIdealSheafι p (le_sup_left : I ≤ I ⊔ J),
      ← wittIdealSheafInclusion_wittIdealSheafι p (le_sup_right : J ≤ I ⊔ J),
      reassoc_of% s.condition]
  -- ... so they are sections of `W(I ⊓ J)`.
  let lift (s : PullbackCone (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
      (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J))) :=
    KernelFork.IsLimit.lift' ((I ⊓ J).isLimitWittIdealSheafKernelFork p)
      (s.fst ≫ I.wittIdealSheafι p) <| by
        rw [comp_wittVectorSheafRestrict_inf_eq_zero_iff]
        refine ⟨by simp, ?_⟩
        rw [hι]
        simp
  have hlift (s : PullbackCone (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
      (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J))) :
      (lift s).val ≫ (I ⊓ J).wittIdealSheafι p = s.fst ≫ I.wittIdealSheafι p :=
    (lift s).property
  refine .of_isLimit' (commSq_wittIdealSheafInclusion p I J le_rfl) <|
    PullbackCone.IsLimit.mk _ (fun s ↦ (lift s).val) (fun s ↦ ?_) (fun s ↦ ?_)
      (fun s m hm _ ↦ ?_)
  · rw [← cancel_mono (I.wittIdealSheafι p), Category.assoc,
      wittIdealSheafInclusion_wittIdealSheafι, hlift]
  · rw [← cancel_mono (J.wittIdealSheafι p), Category.assoc,
      wittIdealSheafInclusion_wittIdealSheafι, hlift, hι]
  · rw [← cancel_mono ((I ⊓ J).wittIdealSheafι p), hlift, ← hm, Category.assoc,
      wittIdealSheafInclusion_wittIdealSheafι]

/-- The second map of the Mayer–Vietoris sequence of Witt ideal sheaves is an epimorphism: locally,
a Witt vector with coordinates in `I ⊔ J` is a sum of one with coordinates in `I` and one with
coordinates in `J`. -/
private theorem epi_wittIdealInclusionMayerVietoris_g {K : X.IdealSheafData} (hK : K ≤ I ⊓ J) :
    Epi (wittIdealInclusionMayerVietoris p I J hK).g := by
  dsimp only [wittIdealInclusionMayerVietoris_X₂, wittIdealInclusionMayerVietoris_X₃,
    wittIdealInclusionMayerVietoris_g]
  rw [epi_iff_surjective_up_to_refinements]
  intro A y
  obtain ⟨A', π, _, c, e, hce⟩ := exists_eq_add_of_comp_wittVectorSheafRestrict_sup_eq_zero p
    (y ≫ (I ⊔ J).wittIdealSheafι p) (by
      rw [Category.assoc, wittIdealSheafι_wittVectorSheafRestrict, comp_zero])
  refine ⟨A', π, inferInstance, biprod.lift c e, ?_⟩
  rw [← cancel_mono ((I ⊔ J).wittIdealSheafι p), Category.assoc, hce]
  simp

/-- **The Mayer–Vietoris sequence of Witt ideal sheaves is short exact**: for ideal sheaves `I` and
`J` on a scheme `X`, the inclusions give the short exact sequence
`0 ⟶ W(I ⊓ J) ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0`, the sequence `wittIdealInclusionMayerVietoris` for
`K = I ⊓ J`. -/
theorem shortExact_wittIdealInclusionMayerVietoris_inf :
    (wittIdealInclusionMayerVietoris p I J le_rfl).ShortExact :=
  -- The square is a pullback, so its short complex is exact and begins with a monomorphism.
  have h := (ShortComplex.exact_and_mono_f_iff_of_iso
    (commSq_wittIdealSheafInclusion p I J le_rfl).shortComplexIsoShortComplex').2
      ⟨(isPullback_wittIdealSheafInclusion p I J).exact_shortComplex',
        (isPullback_wittIdealSheafInclusion p I J).mono_shortComplex'_f⟩
  { exact := h.1, mono_f := h.2, epi_g := epi_wittIdealInclusionMayerVietoris_g p I J le_rfl }

/-! ### Mayer–Vietoris sequences up to bounded torsion -/

/-- The square of restrictions of Witt vectors from `X` to `V(I)` and `V(J)`, and from these to
`V(I ⊔ J)`, commutes. -/
theorem commSq_wittVectorSheafRestrict :
    CommSq (I.wittVectorSheafRestrict p) (J.wittVectorSheafRestrict p)
      (pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J))
      (pushforwardWittVectorSheafMap p (le_sup_right : J ≤ I ⊔ J)) :=
  ⟨by simp only [wittVectorSheafRestrict_pushforwardWittVectorSheafMap]⟩

/-- The Mayer–Vietoris sequence `WO_X ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)}` of
restrictions of Witt vectors from `X`, with a sign on `ι_* WO_{V(J)}` in the first map: the short
complex of the square `commSq_wittVectorSheafRestrict`. It is short exact up to bounded torsion
when `WO_X ⟶ WO_{V(I ⊓ J)}` is an isomorphism up to bounded torsion
(`shortExact_map_wittVectorRestrictMayerVietoris`), for instance when `p` vanishes on a noetherian
`X` covered by `V(I)` and `V(J)`
(`shortExact_map_wittVectorRestrictMayerVietoris_of_support_cover`). -/
@[expose] def wittVectorRestrictMayerVietoris : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  (commSq_wittVectorSheafRestrict p I J).shortComplex

/-- The first term of the restriction Mayer–Vietoris sequence is `WO_X`. -/
@[simp]
theorem wittVectorRestrictMayerVietoris_X₁ :
    (wittVectorRestrictMayerVietoris p I J).X₁ = X.wittVectorAddCommGrpSheaf p :=
  rfl

/-- The middle term of the restriction Mayer–Vietoris sequence is
`ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)}`. -/
@[simp]
theorem wittVectorRestrictMayerVietoris_X₂ :
    (wittVectorRestrictMayerVietoris p I J).X₂ =
      ((TopCat.Sheaf.pushforward _ I.subschemeι.base).obj
          (I.subscheme.wittVectorAddCommGrpSheaf p) ⊞
        (TopCat.Sheaf.pushforward _ J.subschemeι.base).obj
          (J.subscheme.wittVectorAddCommGrpSheaf p)) :=
  rfl

/-- The last term of the restriction Mayer–Vietoris sequence is `ι_* WO_{V(I ⊔ J)}`. -/
@[simp]
theorem wittVectorRestrictMayerVietoris_X₃ :
    (wittVectorRestrictMayerVietoris p I J).X₃ =
      (TopCat.Sheaf.pushforward _ (I ⊔ J).subschemeι.base).obj
        ((I ⊔ J).subscheme.wittVectorAddCommGrpSheaf p) :=
  rfl

/-- The first map of the restriction Mayer–Vietoris sequence pairs the restriction from `X` to
`V(I)` with the negative of the restriction from `X` to `V(J)`. -/
@[simp]
theorem wittVectorRestrictMayerVietoris_f : (wittVectorRestrictMayerVietoris p I J).f =
    biprod.lift (I.wittVectorSheafRestrict p) (-J.wittVectorSheafRestrict p) :=
  rfl

/-- The second map of the restriction Mayer–Vietoris sequence is the sum of the two restrictions
to `V(I ⊔ J)`. -/
@[simp]
theorem wittVectorRestrictMayerVietoris_g : (wittVectorRestrictMayerVietoris p I J).g =
    biprod.desc (pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J))
      (pushforwardWittVectorSheafMap p (le_sup_right : J ≤ I ⊔ J)) :=
  rfl

variable {D : Type*} [Category* D] (L : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ D)
  [L.IsLocalization (isBoundedTorsion (TopCat.Sheaf AddCommGrpCat.{u} X)).isoModSerre]
  [Preadditive D] [L.Additive]

/-- **Rational Mayer–Vietoris sequence of Witt vector sheaves.** Let `I` and `J` be ideal sheaves
such that restricting Witt vectors from `X` to the union `V(I ⊓ J)` is an isomorphism up to bounded
torsion. Then in the isogeny category, the localization `L` of sheaves of abelian groups at the
isomorphisms up to bounded torsion, restricting Witt vectors gives a short exact sequence
`0 ⟶ WO_X ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)} ⟶ 0`. -/
theorem shortExact_map_wittVectorRestrictMayerVietoris {I J : X.IdealSheafData}
    (h : (isBoundedTorsion _).isoModSerre ((I ⊓ J).wittVectorSheafRestrict p)) :
    ((wittVectorRestrictMayerVietoris p I J).map L).ShortExact :=
  shortExact_map_of_isoModSerre _ L
    (ShortComplex.homMk (S₂ := wittVectorMayerVietoris p I J)
      ((I ⊓ J).wittVectorSheafRestrict p) (𝟙 _) (𝟙 _)
      (by apply biprod.hom_ext <;> simp) (by simp))
    h (isoModSerre_of_isIso _ (𝟙 _)) (isoModSerre_of_isIso _ (𝟙 _))
    (shortExact_wittVectorMayerVietoris p I J)

/-- **Rational Mayer–Vietoris sequence of Witt vector sheaves along a closed cover.** Let `p`
vanish on `X`, and let `I` and `J` be ideal sheaves whose intersection is nil of bounded exponent,
so that `V(I)` and `V(J)` cover `X`. Then
`0 ⟶ WO_X ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)} ⟶ 0` is short exact up to bounded
torsion. -/
theorem shortExact_map_wittVectorRestrictMayerVietoris_of_pow_eq_zero (hX : (p : Γ(X, ⊤)) = 0)
    {I J : X.IdealSheafData}
    (h : ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ (I ⊓ J).ideal U, a ^ p ^ c = 0) :
    ((wittVectorRestrictMayerVietoris p I J).map L).ShortExact :=
  shortExact_map_wittVectorRestrictMayerVietoris p L
    ((isoModSerre_wittVectorSheafRestrict_iff p hX (I ⊓ J)).2 h)

/-- **Rational Mayer–Vietoris sequence along a nilpotent intersection.** If `p` vanishes on `X`
and `I ⊓ J` is nilpotent, then `0 ⟶ WO_X ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)} ⟶ 0`
is short exact up to bounded torsion. -/
theorem shortExact_map_wittVectorRestrictMayerVietoris_of_isNilpotent (hX : (p : Γ(X, ⊤)) = 0)
    {I J : X.IdealSheafData} (h : IsNilpotent (I ⊓ J)) :
    ((wittVectorRestrictMayerVietoris p I J).map L).ShortExact :=
  shortExact_map_wittVectorRestrictMayerVietoris p L
    (isoModSerre_wittVectorSheafRestrict_of_isNilpotent p hX h)

/-- **Rational Mayer–Vietoris sequence for a closed cover of a noetherian scheme.** If `p` vanishes
on a noetherian scheme `X` and the closed subschemes `V(I)` and `V(J)` cover `X`, then
`0 ⟶ WO_X ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)} ⟶ 0` is short exact up to bounded
torsion. -/
theorem shortExact_map_wittVectorRestrictMayerVietoris_of_support_cover [IsNoetherian X]
    (hX : (p : Γ(X, ⊤)) = 0) {I J : X.IdealSheafData} (h : I.support ⊔ J.support = ⊤) :
    ((wittVectorRestrictMayerVietoris p I J).map L).ShortExact :=
  shortExact_map_wittVectorRestrictMayerVietoris_of_isNilpotent p L hX
    ((I ⊓ J).isNilpotent_of_support_eq_top (by rw [support_inf, h]))

/-- **Rational Mayer–Vietoris sequence of Witt ideal sheaves.** Let `K ≤ I ⊓ J` be ideal sheaves
such that the inclusion `WK ⟶ W(I ⊓ J)` is an isomorphism up to bounded torsion. Then
`0 ⟶ WK ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0` is short exact up to bounded torsion. -/
theorem shortExact_map_wittIdealInclusionMayerVietoris {I J K : X.IdealSheafData}
    (hK : K ≤ I ⊓ J) (h : (isBoundedTorsion _).isoModSerre (wittIdealSheafInclusion p hK)) :
    ((wittIdealInclusionMayerVietoris p I J hK).map L).ShortExact :=
  shortExact_map_of_isoModSerre _ L
    (ShortComplex.homMk (S₂ := wittIdealInclusionMayerVietoris p I J le_rfl)
      (wittIdealSheafInclusion p hK) (𝟙 _) (𝟙 _)
      (by apply biprod.hom_ext <;> simp) (by simp))
    h (isoModSerre_of_isIso _ (𝟙 _)) (isoModSerre_of_isIso _ (𝟙 _))
    (shortExact_wittIdealInclusionMayerVietoris_inf p I J)

/-- **Rational Mayer–Vietoris sequence of Witt ideal sheaves along a uniform `p`-power.** Let `p`
vanish on `X`, and let `K ≤ I ⊓ J` be ideal sheaves such that a uniform `p`-power of every section
of `I ⊓ J` is a section of `K`. Then `0 ⟶ WK ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0` is short exact up to
bounded torsion. -/
theorem shortExact_map_wittIdealInclusionMayerVietoris_of_pow_mem (hX : (p : Γ(X, ⊤)) = 0)
    {I J K : X.IdealSheafData} (hK : K ≤ I ⊓ J)
    (h : ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ (I ⊓ J).ideal U, a ^ p ^ c ∈ K.ideal U) :
    ((wittIdealInclusionMayerVietoris p I J hK).map L).ShortExact :=
  shortExact_map_wittIdealInclusionMayerVietoris p L hK
    ((isoModSerre_wittIdealSheafInclusion_iff p hX hK).2 h)

/-- **Rational Mayer–Vietoris sequence of Witt ideal sheaves for a closed cover.** Let `p` vanish on
a noetherian scheme `X`, and let `K ≤ I ⊓ J` be ideal sheaves such that the closed subschemes `V(I)`
and `V(J)` cover `V(K)`. Then `0 ⟶ WK ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0` is short exact up to bounded
torsion. -/
theorem shortExact_map_wittIdealInclusionMayerVietoris_of_support_cover [IsNoetherian X]
    (hX : (p : Γ(X, ⊤)) = 0) {I J K : X.IdealSheafData} (hK : K ≤ I ⊓ J)
    (h : K.support ≤ I.support ⊔ J.support) :
    ((wittIdealInclusionMayerVietoris p I J hK).map L).ShortExact :=
  -- On the noetherian `X`, a power of `I ⊓ J` lies in `K`.
  have ⟨_, hn⟩ := exists_pow_le_of_support_le
    (fun U ↦ (IsLocallyNoetherian.component_noetherian U).noetherian ((I ⊓ J).ideal U))
    (h.trans_eq (support_inf I J).symm)
  shortExact_map_wittIdealInclusionMayerVietoris p L hK
    (isoModSerre_wittIdealSheafInclusion_of_pow_le p hX hK hn)

end AlgebraicGeometry.Scheme.IdealSheafData
