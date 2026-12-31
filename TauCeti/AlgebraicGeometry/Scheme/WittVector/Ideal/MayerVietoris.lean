/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.BoundedTorsion
import TauCeti.Algebra.Homology.ShortComplex.SerreClass
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Mayer–Vietoris sequences of Witt vector sheaves

Let `p` be a prime, `X` a scheme and `I`, `J` ideal sheaves on `X`. The closed subschemes `V(I)`
and `V(J)` have the scheme-theoretic union `V(I ⊓ J)` and intersection `V(I ⊔ J)`. Write
`WO_{V(I)}` for the direct image on `X` of the sheaf of Witt vectors of `V(I)`, a sheaf of abelian
groups on `X`. For `I ≤ J`, restricting Witt vectors from `V(I)` to the smaller closed subscheme
`V(J)` is a map `WO_{V(I)} ⟶ WO_{V(J)}`
(`AlgebraicGeometry.Scheme.IdealSheafData.pushforwardWittVectorSheafMap`).

The restrictions give two short exact sequences of sheaves of abelian groups on `X`, with no
hypothesis on `X`, `I` or `J`:

* `0 ⟶ WO_{V(I ⊓ J)} ⟶ WO_{V(I)} ⊞ WO_{V(J)} ⟶ WO_{V(I ⊔ J)} ⟶ 0`
  (`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_wittVectorMayerVietoris`), and
* `0 ⟶ W(I ⊓ J) ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0` for the Witt ideal sheaves
  (`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_wittIdealMayerVietoris`).

Both rest on two facts about Witt coordinates. A Witt vector with all coordinates in `I` and in `J`
has its coordinates in `I ⊓ J`. Over an affine open, the Witt vectors with coordinates in
`I + J` are the sums `W(I) + W(J)` (`WittVector.ideal_sup`), so a Witt vector on `X` restricting
to zero on `V(I ⊔ J)` is, locally, the sum of one restricting to zero on `V(I)` and one restricting
to zero on `V(J)`. The proofs then work with morphisms up to refinements of their sources, as in
an arbitrary abelian category, following the Mayer–Vietoris sequence of structure sheaves
`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_mayerVietoris`.

Rationally, a closed cover of `X` gives a Mayer–Vietoris sequence for `WO_X` itself. In the isogeny
category, the Serre quotient of sheaves of abelian groups on `X` by the sheaves of bounded torsion,
the sequence of restrictions

`0 ⟶ WO_X ⟶ WO_{V(I)} ⊞ WO_{V(J)} ⟶ WO_{V(I ⊔ J)} ⟶ 0`

is short exact as soon as `I ⊓ J` is nil of bounded exponent
(`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_map_wittVectorRestrictMayerVietoris`), for
instance when `V(I)` and `V(J)` cover a noetherian `X` (its variant
`shortExact_map_wittVectorRestrictMayerVietoris_of_support`).
Indeed `WO_X ⟶ WO_{V(I ⊓ J)}` is then an isomorphism up to bounded torsion
(`AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittVectorSheafRestrict_iff`). Likewise, for
the ideal sheaf `K ≤ I ⊓ J` of a closed subscheme covered by `V(I)` and `V(J)`, with a uniform
`p`-power of every section of `I ⊓ J` in `K`, the sequence `0 ⟶ WK ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0` is
short exact in the isogeny category
(`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_map_wittIdealInclusionMayerVietoris`).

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

/-! ### Restricting Witt vectors between closed subschemes -/

/-- For `I ≤ J`, the Witt vectors with coordinates in `I` restrict to zero on `V(J)`. -/
theorem wittIdealSheafι_wittVectorSheafRestrict_of_le {I J : X.IdealSheafData} (h : I ≤ J) :
    I.wittIdealSheafι p ≫ J.wittVectorSheafRestrict p = 0 := by
  rw [← wittIdealSheafInclusion_wittIdealSheafι p h, Category.assoc,
    wittIdealSheafι_wittVectorSheafRestrict, comp_zero]

/-- For ideal sheaves `I ≤ J`, restricting Witt vectors from the closed subscheme `V(I)` to the
smaller closed subscheme `V(J)`, as the map `ι_* WO_{V(I)} ⟶ ι_* WO_{V(J)}` of sheaves of abelian
groups on `X`. Restricting from `X` to `V(I)` and then to `V(J)` is restricting from `X` to `V(J)`
(`wittVectorSheafRestrict_pushforwardWittVectorSheafMap`), and this determines the map, since
`WO_X ⟶ ι_* WO_{V(I)}` is an epimorphism. -/
def pushforwardWittVectorSheafMap {I J : X.IdealSheafData} (h : I ≤ J) :
    (TopCat.Sheaf.pushforward _ I.subschemeι.base).obj (I.subscheme.wittVectorAddCommGrpSheaf p) ⟶
      (TopCat.Sheaf.pushforward _ J.subschemeι.base).obj
        (J.subscheme.wittVectorAddCommGrpSheaf p) :=
  (CokernelCofork.IsColimit.desc' (I.shortExact_wittIdealSheaf p).gIsCokernel
    (J.wittVectorSheafRestrict p) (wittIdealSheafι_wittVectorSheafRestrict_of_le p h)).val

/-- Restricting Witt vectors from `X` to `V(I)` and then to `V(J)` is restricting them from `X`
to `V(J)`. -/
@[reassoc (attr := simp)]
theorem wittVectorSheafRestrict_pushforwardWittVectorSheafMap {I J : X.IdealSheafData}
    (h : I ≤ J) :
    I.wittVectorSheafRestrict p ≫ pushforwardWittVectorSheafMap p h =
      J.wittVectorSheafRestrict p :=
  (CokernelCofork.IsColimit.desc' (I.shortExact_wittIdealSheaf p).gIsCokernel _
    (wittIdealSheafι_wittVectorSheafRestrict_of_le p h)).property

instance {I J : X.IdealSheafData} (h : I ≤ J) : Epi (pushforwardWittVectorSheafMap p h) :=
  epi_of_epi_fac (wittVectorSheafRestrict_pushforwardWittVectorSheafMap p h)

/-- Restricting Witt vectors from `V(I)` to itself is the identity. -/
@[simp]
theorem pushforwardWittVectorSheafMap_refl (I : X.IdealSheafData) :
    pushforwardWittVectorSheafMap p (le_refl I) = 𝟙 _ := by
  rw [← cancel_epi (I.wittVectorSheafRestrict p),
    wittVectorSheafRestrict_pushforwardWittVectorSheafMap, Category.comp_id]

/-- Restricting Witt vectors from `V(I)` to `V(J)` and then to `V(K)` is restricting them from
`V(I)` to `V(K)`. -/
@[reassoc (attr := simp)]
theorem pushforwardWittVectorSheafMap_comp {I J K : X.IdealSheafData} (h₁ : I ≤ J) (h₂ : J ≤ K) :
    pushforwardWittVectorSheafMap p h₁ ≫ pushforwardWittVectorSheafMap p h₂ =
      pushforwardWittVectorSheafMap p (h₁.trans h₂) := by
  rw [← cancel_epi (I.wittVectorSheafRestrict p)]
  simp only [wittVectorSheafRestrict_pushforwardWittVectorSheafMap_assoc,
    wittVectorSheafRestrict_pushforwardWittVectorSheafMap]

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
    ext y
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
  -- Over an affine open `V`, a Witt vector with coordinates in `I(V) + J(V)` is the sum of one with
  -- coordinates in `I(V)` and one with coordinates in `J(V)`.
  refine TopCat.Sheaf.exact_of_isBasis X.isBasis_affineOpens fun V hV s hs ↦ ?_
  -- Lift `s` to a Witt vector `x` on `V`; it restricts to zero on `V(I ⊔ J)`.
  obtain ⟨x, hx⟩ := WittVector.map_surjective (p := p) _
    (I.subschemeι_app_surjective ⟨V, hV⟩) s
  obtain rfl := (I.wittVectorSheafRestrict_hom_app_apply p V x).trans hx
  have hx : x ∈ RingHom.ker (WittVector.map (p := p) ((I ⊔ J).subschemeι.app V).hom) := by
    rw [RingHom.mem_ker, ← (I ⊔ J).wittVectorSheafRestrict_hom_app_apply p V x,
      ← wittVectorSheafRestrict_pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J)]
    exact hs
  have hk := ker_subschemeι_app (I ⊔ J) ⟨V, hV⟩
  dsimp only at hk
  rw [WittVector.ker_map, hk, ideal_sup, Pi.sup_apply, WittVector.ideal_sup] at hx
  -- Write `x = a + b` with `a ∈ W(I(V))` and `b ∈ W(J(V))`; then `b` is a section of `WJ`.
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨t, ht⟩ := (J.mem_range_wittIdealSheafι_app_iff_forall_coeff_mem p ⟨V, hV⟩ b).2
    (WittVector.mem_ideal_iff.1 hb)
  -- `a` restricts to zero on `V(I)`, so `x = a + b` and `b` have the same restriction.
  have hab : WittVector.map (p := p) (I.subschemeι.app V).hom (a + b) =
      WittVector.map (I.subschemeι.app V).hom b := by
    have hkI := ker_subschemeι_app I ⟨V, hV⟩
    dsimp only at hkI
    have ha' : WittVector.map (p := p) (I.subschemeι.app V).hom a = 0 := by
      rw [← RingHom.mem_ker, WittVector.ker_map, hkI]
      exact ha
    rw [map_add, ha', zero_add]
  refine ⟨t, Eq.trans ?_ ((I.wittVectorSheafRestrict_hom_app_apply p V b).trans
    (hab.symm.trans (I.wittVectorSheafRestrict_hom_app_apply p V (a + b)).symm))⟩
  rw [← ht]
  -- on sections, the composite `WJ ⟶ WO_X ⟶ ι_* WO_{V(I)}` applies the two maps in turn
  rfl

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

/-- **The Mayer–Vietoris sequence of Witt vector sheaves**
`ι_* WO_{V(I ⊓ J)} ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)}` of two closed subschemes,
whose maps are the restrictions of Witt vectors, with a sign on `ι_* WO_{V(J)}` in the first
map. -/
@[expose] def wittVectorMayerVietoris : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) where
  f := biprod.lift (pushforwardWittVectorSheafMap p inf_le_left)
    (-pushforwardWittVectorSheafMap p inf_le_right)
  g := biprod.desc (pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J))
    (pushforwardWittVectorSheafMap p (le_sup_right : J ≤ I ⊔ J))
  zero := by
    rw [← cancel_epi ((I ⊓ J).wittVectorSheafRestrict p)]
    simp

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

/-- The first map of the Mayer–Vietoris sequence is the lift of the two restrictions. -/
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

/-- The first map of the Mayer–Vietoris sequence is a monomorphism: a Witt vector restricting to
zero on `V(I)` and on `V(J)` restricts to zero on `V(I ⊓ J)`. -/
private theorem mono_wittVectorMayerVietoris_f : Mono (wittVectorMayerVietoris p I J).f := by
  dsimp only [wittVectorMayerVietoris_X₁, wittVectorMayerVietoris_X₂, wittVectorMayerVietoris_f]
  refine Preadditive.mono_of_cancel_zero _ fun {T} h hh ↦ ?_
  -- Lift `h` to `WO_X` after a refinement of its source.
  obtain ⟨T', π, _, x, hx⟩ :=
    surjective_up_to_refinements_of_epi ((I ⊓ J).wittVectorSheafRestrict p) h
  rw [← cancel_epi π, comp_zero, hx, comp_wittVectorSheafRestrict_inf_eq_zero_iff]
  have h₁ := π ≫= hh =≫ biprod.fst
  have h₂ := π ≫= hh =≫ biprod.snd
  simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, Preadditive.comp_neg, zero_comp,
    comp_zero, neg_eq_zero] at h₁ h₂
  rw [← Category.assoc, hx, Category.assoc, wittVectorSheafRestrict_pushforwardWittVectorSheafMap]
    at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The second map of the Mayer–Vietoris sequence is an epimorphism. -/
private theorem epi_wittVectorMayerVietoris_g : Epi (wittVectorMayerVietoris p I J).g := by
  dsimp only [wittVectorMayerVietoris_X₂, wittVectorMayerVietoris_X₃, wittVectorMayerVietoris_g]
  have : Epi (biprod.inl ≫ biprod.desc (pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J))
      (pushforwardWittVectorSheafMap p (le_sup_right : J ≤ I ⊔ J))) := by
    rw [biprod.inl_desc]
    infer_instance
  exact epi_of_epi biprod.inl _

/-- The Mayer–Vietoris sequence of Witt vector sheaves is exact in the middle. -/
private theorem exact_wittVectorMayerVietoris : (wittVectorMayerVietoris p I J).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  dsimp only [wittVectorMayerVietoris_X₁, wittVectorMayerVietoris_X₂, wittVectorMayerVietoris_X₃,
    wittVectorMayerVietoris_f, wittVectorMayerVietoris_g]
  intro A x₂ hx₂
  -- Lift both components of `x₂` to `WO_X` after refining `A`.
  obtain ⟨A₁, π₁, _, a, ha⟩ :=
    surjective_up_to_refinements_of_epi (I.wittVectorSheafRestrict p) (x₂ ≫ biprod.fst)
  obtain ⟨A₂, π₂, _, b, hb⟩ :=
    surjective_up_to_refinements_of_epi (J.wittVectorSheafRestrict p) (π₁ ≫ x₂ ≫ biprod.snd)
  -- The sum of the lifts restricts to zero on `V(I ⊔ J)` ...
  have hx₂' : x₂ ≫ biprod.fst ≫ pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J) +
      x₂ ≫ biprod.snd ≫ pushforwardWittVectorSheafMap p (le_sup_right : J ≤ I ⊔ J) = 0 := by
    rw [← Preadditive.comp_add, ← biprod.desc_eq]
    exact hx₂
  have e₁ : a ≫ (I ⊔ J).wittVectorSheafRestrict p =
      π₁ ≫ x₂ ≫ biprod.fst ≫ pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J) := by
    rw [reassoc_of% ha, wittVectorSheafRestrict_pushforwardWittVectorSheafMap]
  have e₂ : b ≫ (I ⊔ J).wittVectorSheafRestrict p =
      π₂ ≫ π₁ ≫ x₂ ≫ biprod.snd ≫ pushforwardWittVectorSheafMap p (le_sup_right : J ≤ I ⊔ J) := by
    rw [reassoc_of% hb, wittVectorSheafRestrict_pushforwardWittVectorSheafMap]
  have hab : (π₂ ≫ a + b) ≫ (I ⊔ J).wittVectorSheafRestrict p = 0 := by
    rw [Preadditive.add_comp, Category.assoc, e₁, e₂]
    simpa only [Category.assoc, Preadditive.comp_add, comp_zero] using π₂ ≫= π₁ ≫= hx₂'
  -- ... so after a further refinement it is a sum of Witt vectors with coordinates in `I` and in
  -- `J`.
  obtain ⟨A₃, π₃, _, c, e, hce⟩ :=
    exists_eq_add_of_comp_wittVectorSheafRestrict_sup_eq_zero p _ hab
  rw [Preadditive.comp_add] at hce
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance,
    (π₃ ≫ π₂ ≫ a - c ≫ I.wittIdealSheafι p) ≫ (I ⊓ J).wittVectorSheafRestrict p, ?_⟩
  have hb' : π₃ ≫ π₂ ≫ a - c ≫ I.wittIdealSheafι p = e ≫ J.wittIdealSheafι p - π₃ ≫ b := by
    rw [sub_eq_sub_iff_add_eq_add, hce, add_comm]
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.lift_fst,
      wittVectorSheafRestrict_pushforwardWittVectorSheafMap, Preadditive.sub_comp]
    rw [ha, wittIdealSheafι_wittVectorSheafRestrict, comp_zero, sub_zero]
  · rw [hb']
    simp only [Category.assoc, biprod.lift_snd, Preadditive.comp_neg,
      wittVectorSheafRestrict_pushforwardWittVectorSheafMap, Preadditive.sub_comp]
    rw [hb, wittIdealSheafι_wittVectorSheafRestrict, comp_zero, neg_zero, zero_sub, neg_neg]

/-- **The Mayer–Vietoris sequence of Witt vector sheaves is short exact**: for ideal sheaves `I`
and `J` on a scheme `X`, restricting Witt vectors gives the short exact sequence
`0 ⟶ ι_* WO_{V(I ⊓ J)} ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)} ⟶ 0`. -/
theorem shortExact_wittVectorMayerVietoris : (wittVectorMayerVietoris p I J).ShortExact where
  mono_f := mono_wittVectorMayerVietoris_f p I J
  epi_g := epi_wittVectorMayerVietoris_g p I J
  exact := exact_wittVectorMayerVietoris p I J

/-! ### The Mayer–Vietoris sequence of Witt ideal sheaves -/

/-- **The Mayer–Vietoris sequence of Witt ideal sheaves** `W(I ⊓ J) ⟶ WI ⊞ WJ ⟶ W(I ⊔ J)`, whose
maps are the inclusions, with a sign on `WJ` in the first map. -/
@[expose] def wittIdealMayerVietoris : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) where
  f := biprod.lift (wittIdealSheafInclusion p inf_le_left)
    (-wittIdealSheafInclusion p inf_le_right)
  g := biprod.desc (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
    (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J))
  zero := by
    rw [← cancel_mono ((I ⊔ J).wittIdealSheafι p)]
    simp

/-- The first term of the Mayer–Vietoris sequence of Witt ideal sheaves is `W(I ⊓ J)`. -/
@[simp]
theorem wittIdealMayerVietoris_X₁ :
    (wittIdealMayerVietoris p I J).X₁ = (I ⊓ J).wittIdealSheaf p :=
  rfl

/-- The middle term of the Mayer–Vietoris sequence of Witt ideal sheaves is `WI ⊞ WJ`. -/
@[simp]
theorem wittIdealMayerVietoris_X₂ :
    (wittIdealMayerVietoris p I J).X₂ = (I.wittIdealSheaf p ⊞ J.wittIdealSheaf p) :=
  rfl

/-- The last term of the Mayer–Vietoris sequence of Witt ideal sheaves is `W(I ⊔ J)`. -/
@[simp]
theorem wittIdealMayerVietoris_X₃ :
    (wittIdealMayerVietoris p I J).X₃ = (I ⊔ J).wittIdealSheaf p :=
  rfl

/-- The first map of the Mayer–Vietoris sequence of Witt ideal sheaves is the lift of the two
inclusions. -/
@[simp]
theorem wittIdealMayerVietoris_f : (wittIdealMayerVietoris p I J).f =
    biprod.lift (wittIdealSheafInclusion p (inf_le_left : I ⊓ J ≤ I))
      (-wittIdealSheafInclusion p (inf_le_right : I ⊓ J ≤ J)) :=
  rfl

/-- The second map of the Mayer–Vietoris sequence of Witt ideal sheaves is the sum of the two
inclusions. -/
@[simp]
theorem wittIdealMayerVietoris_g : (wittIdealMayerVietoris p I J).g =
    biprod.desc (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
      (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J)) :=
  rfl

/-- The second map of the Mayer–Vietoris sequence of Witt ideal sheaves is an epimorphism: locally,
a Witt vector with coordinates in `I ⊔ J` is a sum of one with coordinates in `I` and one with
coordinates in `J`. -/
private theorem epi_wittIdealMayerVietoris_g : Epi (wittIdealMayerVietoris p I J).g := by
  dsimp only [wittIdealMayerVietoris_X₂, wittIdealMayerVietoris_X₃, wittIdealMayerVietoris_g]
  rw [epi_iff_surjective_up_to_refinements]
  intro A y
  obtain ⟨A', π, _, c, e, hce⟩ := exists_eq_add_of_comp_wittVectorSheafRestrict_sup_eq_zero p
    (y ≫ (I ⊔ J).wittIdealSheafι p) (by
      rw [Category.assoc, wittIdealSheafι_wittVectorSheafRestrict, comp_zero])
  refine ⟨A', π, inferInstance, biprod.lift c e, ?_⟩
  rw [← cancel_mono ((I ⊔ J).wittIdealSheafι p), Category.assoc, hce]
  simp

/-- The Mayer–Vietoris sequence of Witt ideal sheaves is exact in the middle: if Witt vectors with
coordinates in `I` and in `J` agree, then their coordinates lie in `I ⊓ J`. -/
private theorem exact_wittIdealMayerVietoris : (wittIdealMayerVietoris p I J).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  dsimp only [wittIdealMayerVietoris_X₁, wittIdealMayerVietoris_X₂, wittIdealMayerVietoris_X₃,
    wittIdealMayerVietoris_f, wittIdealMayerVietoris_g]
  intro A x₂ hx₂
  -- The two components of `x₂`, as maps to `WO_X`, have sum zero.
  have hdesc : biprod.desc (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
      (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J)) ≫ (I ⊔ J).wittIdealSheafι p =
        biprod.fst ≫ I.wittIdealSheafι p + biprod.snd ≫ J.wittIdealSheafι p := by
    apply biprod.hom_ext' <;> simp
  have hsum :
      x₂ ≫ biprod.fst ≫ I.wittIdealSheafι p + x₂ ≫ biprod.snd ≫ J.wittIdealSheafι p = 0 := by
    rw [← Preadditive.comp_add, ← hdesc, ← Category.assoc, hx₂]
    exact zero_comp
  have hJ : x₂ ≫ biprod.fst ≫ I.wittIdealSheafι p =
      -(x₂ ≫ biprod.snd ≫ J.wittIdealSheafι p) := eq_neg_of_add_eq_zero_left hsum
  -- So the first component also has its coordinates in `J`, hence in `I ⊓ J`.
  obtain ⟨z, hz⟩ : ∃ z : A ⟶ (I ⊓ J).wittIdealSheaf p,
      z ≫ (I ⊓ J).wittIdealSheafι p = x₂ ≫ biprod.fst ≫ I.wittIdealSheafι p :=
    let l := KernelFork.IsLimit.lift' ((I ⊓ J).isLimitWittIdealSheafKernelFork p)
      (x₂ ≫ biprod.fst ≫ I.wittIdealSheafι p) <| by
        rw [comp_wittVectorSheafRestrict_inf_eq_zero_iff]
        refine ⟨by simp, ?_⟩
        rw [hJ, Preadditive.neg_comp]
        simp
    ⟨l.val, l.property⟩
  refine ⟨A, 𝟙 A, inferInstance, z, ?_⟩
  rw [Category.id_comp]
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.lift_fst, ← cancel_mono (I.wittIdealSheafι p), Category.assoc,
      Category.assoc, wittIdealSheafInclusion_wittIdealSheafι, hz]
  · rw [Category.assoc, biprod.lift_snd, ← cancel_mono (J.wittIdealSheafι p)]
    simp only [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg,
      wittIdealSheafInclusion_wittIdealSheafι]
    rw [hz, hJ, neg_neg]

/-- **The Mayer–Vietoris sequence of Witt ideal sheaves is short exact**: for ideal sheaves `I` and
`J` on a scheme `X`, `0 ⟶ W(I ⊓ J) ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0` is short exact. -/
theorem shortExact_wittIdealMayerVietoris : (wittIdealMayerVietoris p I J).ShortExact where
  mono_f := by
    dsimp only [wittIdealMayerVietoris_X₁, wittIdealMayerVietoris_X₂, wittIdealMayerVietoris_f]
    exact mono_of_mono_fac (biprod.lift_fst _ _)
  epi_g := epi_wittIdealMayerVietoris_g p I J
  exact := exact_wittIdealMayerVietoris p I J

/-! ### Mayer–Vietoris sequences up to bounded torsion -/

/-- The Mayer–Vietoris sequence `WO_X ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)}` of
restrictions of Witt vectors from `X`, with a sign on `ι_* WO_{V(J)}` in the first map. When `V(I)`
and `V(J)` cover `X` it is short exact up to bounded torsion
(`shortExact_map_wittVectorRestrictMayerVietoris`). -/
@[expose] def wittVectorRestrictMayerVietoris :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) where
  f := biprod.lift (I.wittVectorSheafRestrict p) (-J.wittVectorSheafRestrict p)
  g := biprod.desc (pushforwardWittVectorSheafMap p (le_sup_left : I ≤ I ⊔ J))
    (pushforwardWittVectorSheafMap p (le_sup_right : J ≤ I ⊔ J))
  zero := by simp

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

/-- The first map of the restriction Mayer–Vietoris sequence is the lift of the two restrictions
from `X`. -/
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

/-- The Mayer–Vietoris sequence `WK ⟶ WI ⊞ WJ ⟶ W(I ⊔ J)` of Witt ideal sheaves for an ideal sheaf
`K ≤ I ⊓ J`, whose maps are the inclusions, with a sign on `WJ` in the first map. When `V(I)` and
`V(J)` cover `V(K)` up to a uniform `p`-power it is short exact up to bounded torsion
(`shortExact_map_wittIdealInclusionMayerVietoris`). -/
@[expose] def wittIdealInclusionMayerVietoris {K : X.IdealSheafData} (hK : K ≤ I ⊓ J) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) where
  f := biprod.lift (wittIdealSheafInclusion p (hK.trans inf_le_left))
    (-wittIdealSheafInclusion p (hK.trans inf_le_right))
  g := biprod.desc (wittIdealSheafInclusion p (le_sup_left : I ≤ I ⊔ J))
    (wittIdealSheafInclusion p (le_sup_right : J ≤ I ⊔ J))
  zero := by
    rw [← cancel_mono ((I ⊔ J).wittIdealSheafι p)]
    simp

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

/-- The first map of the Mayer–Vietoris sequence of Witt ideal sheaves for `K ≤ I ⊓ J` is the
lift of the two inclusions. -/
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

variable {D : Type*} [Category* D] (L : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ D)
  [L.IsLocalization (isBoundedTorsion (TopCat.Sheaf AddCommGrpCat.{u} X)).isoModSerre]
  [Preadditive D] [L.Additive]

/-- **Rational Mayer–Vietoris sequence of Witt vector sheaves along a closed cover.** Let `p`
vanish on `X`, and let `I` and `J` be ideal sheaves whose intersection is nil of bounded exponent,
so that `V(I)` and `V(J)` cover `X`. Then in the isogeny category, the localization `L` of sheaves
of abelian groups at the isomorphisms up to bounded torsion, restricting Witt vectors gives a short
exact sequence `0 ⟶ WO_X ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)} ⟶ 0`. -/
theorem shortExact_map_wittVectorRestrictMayerVietoris (hX : (p : Γ(X, ⊤)) = 0)
    {I J : X.IdealSheafData}
    (h : ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ (I ⊓ J).ideal U, a ^ p ^ c = 0) :
    ((wittVectorRestrictMayerVietoris p I J).map L).ShortExact :=
  shortExact_map_of_isoModSerre _ L
    (ShortComplex.homMk (S₂ := wittVectorMayerVietoris p I J)
      ((I ⊓ J).wittVectorSheafRestrict p) (𝟙 _) (𝟙 _)
      (by apply biprod.hom_ext <;> simp) (by simp))
    ((isoModSerre_wittVectorSheafRestrict_iff p hX (I ⊓ J)).2 h) (isoModSerre_of_isIso _ (𝟙 _))
    (isoModSerre_of_isIso _ (𝟙 _)) (shortExact_wittVectorMayerVietoris p I J)

/-- **Rational Mayer–Vietoris sequence along a nilpotent intersection.** If `p` vanishes on `X`
and `I ⊓ J` is nilpotent, then `0 ⟶ WO_X ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)} ⟶ 0`
is short exact up to bounded torsion. -/
theorem shortExact_map_wittVectorRestrictMayerVietoris_of_isNilpotent (hX : (p : Γ(X, ⊤)) = 0)
    {I J : X.IdealSheafData} (h : IsNilpotent (I ⊓ J)) :
    ((wittVectorRestrictMayerVietoris p I J).map L).ShortExact := by
  obtain ⟨n, hn⟩ := h
  -- `(I ⊓ J) ^ n = 0` and `n ≤ p ^ n`.
  exact shortExact_map_wittVectorRestrictMayerVietoris p L hX
    ⟨n, fun U _ ha ↦ pow_eq_zero_of_mem_ideal hn (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      U ha⟩

/-- **Rational Mayer–Vietoris sequence for a closed cover of a noetherian scheme.** If `p` vanishes
on a noetherian scheme `X` and the closed subschemes `V(I)` and `V(J)` cover `X`, then
`0 ⟶ WO_X ⟶ ι_* WO_{V(I)} ⊞ ι_* WO_{V(J)} ⟶ ι_* WO_{V(I ⊔ J)} ⟶ 0` is short exact up to bounded
torsion. -/
theorem shortExact_map_wittVectorRestrictMayerVietoris_of_support [IsNoetherian X]
    (hX : (p : Γ(X, ⊤)) = 0) {I J : X.IdealSheafData} (h : I.support ⊔ J.support = ⊤) :
    ((wittVectorRestrictMayerVietoris p I J).map L).ShortExact :=
  shortExact_map_wittVectorRestrictMayerVietoris_of_isNilpotent p L hX
    ((I ⊓ J).isNilpotent_of_support_eq_top (by rw [support_inf, h]))

/-- **Rational Mayer–Vietoris sequence of Witt ideal sheaves.** Let `p` vanish on `X`, and let
`K ≤ I ⊓ J` be ideal sheaves such that a uniform `p`-power of every section of `I ⊓ J` is a
section of `K`, as for the ideal sheaf `K` of a closed subscheme covered by `V(I)` and `V(J)`. Then
`0 ⟶ WK ⟶ WI ⊞ WJ ⟶ W(I ⊔ J) ⟶ 0` is short exact up to bounded torsion. -/
theorem shortExact_map_wittIdealInclusionMayerVietoris (hX : (p : Γ(X, ⊤)) = 0)
    {I J K : X.IdealSheafData} (hK : K ≤ I ⊓ J)
    (h : ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ (I ⊓ J).ideal U, a ^ p ^ c ∈ K.ideal U) :
    ((wittIdealInclusionMayerVietoris p I J hK).map L).ShortExact :=
  shortExact_map_of_isoModSerre _ L
    (ShortComplex.homMk (S₂ := wittIdealMayerVietoris p I J) (wittIdealSheafInclusion p hK)
      (𝟙 _) (𝟙 _)
      (by apply biprod.hom_ext <;> simp) (by simp))
    ((isoModSerre_wittIdealSheafInclusion_iff p hX hK).2 h) (isoModSerre_of_isIso _ (𝟙 _))
    (isoModSerre_of_isIso _ (𝟙 _)) (shortExact_wittIdealMayerVietoris p I J)

end AlgebraicGeometry.Scheme.IdealSheafData
