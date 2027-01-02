/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

/-!
# Base change of ideal sheaves

This file identifies the closed subscheme of an ideal sheaf pulled back along a fibre-product
projection with the corresponding base change. It also records the resulting preservation of
flatness and fibre rank for the closed subscheme, and the affine-local form of that flatness: over
affine opens `W ⊆ S` and `U ⊆ f⁻¹ W`, the quotient `Γ(X, U) ⧸ I(U)` is flat over `Γ(S, W)`
(`AlgebraicGeometry.Scheme.IdealSheafData.flat_quotient_ideal`). Conversely, flatness of that
quotient is exactly flatness of the restricted subscheme morphism
(`TauCeti.flat_resLE_subschemeι_iff`).

The ideal sheaf of a closed immersion pulled back along any pullback square is the inverse image
of its ideal sheaf (`AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback`). If the
equation of a closed subscheme pulls back to a product `a b`, its inverse image away from the zeros
of `b` is the closed subscheme with equation `a`
(`AlgebraicGeometry.isPullback_morphismRestrict_of_associated_mul`). Pulling
back along a monomorphism `j` recovers the original ideal sheaf when its subscheme has closed
composite with `j` (`AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_isClosedImmersion_comp`).
Along a closed immersion, this applies to kernel ideal sheaves
(`AlgebraicGeometry.Scheme.Hom.comap_ker_comp_of_isClosedImmersion`). Pushing forward an
inverse image recovers the supremum with `j.ker`
(`AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isClosedImmersion`). Consequently the ideal
sheaf of `a` is nilpotent when a power of that of `a ≫ j` lies in `j.ker`
(`AlgebraicGeometry.Scheme.Hom.ker_pow_eq_bot_of_ker_comp_pow_le`). Analogously, the ideal
sheaf of any quasi-compact morphism pulled back along an open immersion is the inverse image of its
ideal sheaf
(`AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion`). In
particular, for a section `s` of `f : X ⟶ S` which is a closed immersion, the ideal sheaf of its
base change `T ⟶ X ×_S T` along `g : T ⟶ S` is the inverse image of the ideal sheaf of `s`
(`CategoryTheory.SplitEpi.ker_pullback_section`), and the same holds for the product of the
ideal sheaves of finitely many sections
(`AlgebraicGeometry.Scheme.IdealSheafData.prod_ker_pullback_section`). Taking the ideal sheaf of
a section, or of a finite family of sections, therefore commutes with arbitrary base change, and
for two closed-immersion sections `δ` and `x₀` of the same morphism, pulling `x₀.ker` back along
`δ` agrees with pulling `δ.ker` back along `x₀`
(`AlgebraicGeometry.Scheme.Hom.comap_ker_comm_of_comp_eq_id`).

The closed subscheme of the inverse image `I.comap g` along `g : X' ⟶ X` is the base change of the
closed subscheme of `I` along `g`. For any commutative square `g ≫ q = q' ≫ f` it lies over the
closed subscheme of `I` (`AlgebraicGeometry.Scheme.IdealSheafData.comap_subschemeι_comp_comp`);
when the square is a pullback square, it is the base change over `S` of the closed subscheme of `I`
(`AlgebraicGeometry.Scheme.IdealSheafData.isPullback_subschemeMap_comap`, preserving finiteness,
flatness, and finite presentation over the base). If the composite into the base is a closed
immersion, its image ideal sheaf commutes with pullback by
`AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_isPullback_of_isClosedImmersion_comp`.
Viewing `V(I) ⟶ X` as a morphism over `S`, its base change along `T ⟶ S` is a base change of
`V(I) ⟶ X` along `X ×_S T ⟶ X` (`CategoryTheory.Over.isPullback_pullback_map_left`), so it is the
closed immersion of the inverse image of `I` in `X ×_S T`
(`AlgebraicGeometry.Scheme.IdealSheafData.ker_overPullback_map_subschemeι`).
Sections of `V(I)` base-change to sections of `V(I.comap g)` via
`AlgebraicGeometry.Scheme.IdealSheafData.pullbackSubschemeSection`. If `V(I)` contains a section of
`f`, or only a morphism with surjective composite to `S`, then it meets every fibre of `X ×_S T ⟶ T`
(`CategoryTheory.IsPullback.exists_apply_eq_and_mem_support_of_le_ker`). If the closed subscheme of
`I` is finite over a base `S` and `g` is finite, so is the closed subscheme of `I.comap g`
(`AlgebraicGeometry.Scheme.IdealSheafData.isFinite_comap_subschemeι_comp`). If the closed subscheme
of `I` is finite and flat over `S` and `g` is finite and flat of constant rank `n`, the rank over
`S` of the closed subscheme of `I.comap g` is `n` times that of `I`
(`AlgebraicGeometry.Scheme.IdealSheafData.finrank_comap_subschemeι_comp`). For relative effective
Cartier divisors on relative curves, whose degree is this rank, this is the statement that inverse
images under finite flat morphisms of constant degree multiply degrees.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {S T X : Scheme.{u}}

/-- The closed subscheme cut out by the pullback of an ideal sheaf along a fibre-product
projection is the base change of its original closed subscheme. -/
noncomputable def comapPullbackFstIso (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) :
    (I.comap (pullback.fst f g)).subscheme ≅ pullback (I.subschemeι ≫ f) g :=
  I.comapIso (pullback.fst f g) ≪≫
    pullbackSymmetry (pullback.fst f g) I.subschemeι ≪≫
      pullbackRightPullbackFstIso f g I.subschemeι

/-- The base-change comparison preserves the projection to the original closed subscheme. -/
@[reassoc (attr := simp)]
theorem comapPullbackFstIso_hom_fst (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) :
    (I.comapPullbackFstIso f g).hom ≫ pullback.fst (I.subschemeι ≫ f) g =
      subschemeMap _ _ (pullback.fst f g) (I.le_map_comap _) := by
  simp [comapPullbackFstIso, Category.assoc]

/-- The inverse base-change comparison preserves the projection to the original closed
subscheme. -/
@[reassoc (attr := simp)]
theorem comapPullbackFstIso_inv_fst (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) :
    (I.comapPullbackFstIso f g).inv ≫
        subschemeMap _ _ (pullback.fst f g) (I.le_map_comap _) =
      pullback.fst (I.subschemeι ≫ f) g := by
  rw [← comapPullbackFstIso_hom_fst, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]

/-- The base-change comparison preserves the projection to the new base. -/
@[reassoc (attr := simp)]
theorem comapPullbackFstIso_hom_snd (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) :
    (I.comapPullbackFstIso f g).hom ≫ pullback.snd (I.subschemeι ≫ f) g =
      (I.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g := by
  simp [comapPullbackFstIso, Category.assoc]

/-- The base change along `g` of a closed subscheme `V(I)` of `X` over `S`, seen as a closed
subscheme of `X ×[S] T`, has any property of morphisms respecting isomorphisms exactly when the
projection `V(I) ×[S] T ⟶ T` has it. -/
theorem morphismProperty_comap_subschemeι_comp_snd_iff (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] (I : X.IdealSheafData) (f : X ⟶ S) (g : T ⟶ S) :
    P ((I.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g) ↔
      P (pullback.snd (I.subschemeι ≫ f) g) := by
  rw [← comapPullbackFstIso_hom_snd, P.cancel_left_of_respectsIso]

/-- Flatness of the closed subscheme over the base is preserved by arbitrary base change. -/
theorem flat_comap_subschemeι_comp_snd (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) [Flat (I.subschemeι ≫ f)] :
    Flat ((I.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g) := by
  rw [← comapPullbackFstIso_hom_snd]
  infer_instance

/-- **Ideal sheaves of closed immersions are stable under base change.** If `i' : P ⟶ X` is the
base change of a closed immersion `i : Z ⟶ Y` along `f : X ⟶ Y`, then the ideal sheaf of `i'` is
the inverse image of the ideal sheaf of `i`. -/
theorem ker_eq_comap_of_isPullback {P Y Z : Scheme.{u}} {i' : P ⟶ X} {g : P ⟶ Z} {f : X ⟶ Y}
    (i : Z ⟶ Y) [IsClosedImmersion i] (h : IsPullback i' g f i) : i'.ker = i.ker.comap f := by
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso, ker_fst_of_isClosedImmersion]

/-- **Inverse images of a divisor away from a residual divisor.** Let `i : D ⟶ X` and `i' : D' ⟶ Y`
be the closed subschemes with equations `f` and `a`, and let `g : Y ⟶ X` be a morphism that
restricts to a morphism `g' : D' ⟶ D`. If the pullback of `f` along `g` is, up to a unit, the
product of `a` and a function `b`, then away from the zeros of `b` the inverse image of `D` is `D'`,
as a scheme pullback. -/
theorem _root_.AlgebraicGeometry.isPullback_morphismRestrict_of_associated_mul
    {X Y D D' : Scheme.{u}} {i : D ⟶ X} {i' : D' ⟶ Y} [IsClosedImmersion i]
    [IsClosedImmersion i'] {g : Y ⟶ X} {g' : D' ⟶ D}
    (w : i' ≫ g = g' ≫ i) {f : Γ(X, ⊤)} {a b : Γ(Y, ⊤)}
    (hi : i.ker = ofIdealTop (Ideal.span {f})) (hi' : i'.ker = ofIdealTop (Ideal.span {a}))
    (h : Associated (g.appTop f) (a * b)) :
    IsPullback (i' ∣_ Y.basicOpen b) ((i' ⁻¹ᵁ Y.basicOpen b).ι ≫ g') ((Y.basicOpen b).ι ≫ g) i := by
  have H := isPullback_morphismRestrict i' (Y.basicOpen b)
  have hu : IsUnit ((Y.basicOpen b).ι.appTop b) := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact ((Y.basicOpen b).ι.isUnit_appLE_iff_le_preimage_basicOpen le_rfl _).mpr
      (Y.basicOpen b).ι_preimage_self.ge
  refine isPullback_of_isClosedImmersion _ _ _ _ (by rw [H.w_assoc, w, Category.assoc]) ?_
  rw [ker_eq_comap_of_isPullback _ H, comap_comp, hi, hi']
  simp only [comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
  have h' := h.map (Y.basicOpen b).ι.appTop.hom
  rw [← Ideal.span_singleton_mul_right_unit hu ((Y.basicOpen b).ι.appTop a), ← map_mul]
  exact congrArg _ (le_antisymm (Ideal.span_singleton_le_span_singleton.mpr h'.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr h'.dvd))

/-- A morphism between two closed immersions over the same base is an isomorphism
over any open where the two defining ideal sheaves agree. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_of_comap_eq
    {Y Z : Scheme.{u}}
    (f : Y ⟶ Z) (g : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion g] [IsClosedImmersion i]
    (he : f ≫ i = g) (U : X.Opens) (hU : i.ker.comap U.ι = g.ker.comap U.ι) :
    IsIso (f ∣_ i ⁻¹ᵁ U) := by
  have hc : IsClosedImmersion (f ≫ i) := by rw [he]; infer_instance
  refine IsClosedImmersion.isIso_of_ker_eq ((f ≫ i) ∣_ U)
    (i ∣_ U) _ (morphismRestrict_comp f i U).symm ?_
  rw [he, ker_eq_comap_of_isPullback _ (isPullback_morphismRestrict g U),
    ker_eq_comap_of_isPullback _ (isPullback_morphismRestrict i U), hU]

/-- The defining ideal of a nilpotent closed immersion remains nilpotent after base change. -/
theorem isNilpotent_ker_of_isPullback {P Y Z : Scheme.{u}} {i' : P ⟶ X} {g : P ⟶ Z}
    {f : X ⟶ Y} (i : Z ⟶ Y) [IsClosedImmersion i] (h : IsPullback i' g f i)
    (hnil : IsNilpotent i.ker) : IsNilpotent i'.ker := by
  obtain ⟨n, hn⟩ := hnil
  refine ⟨n, ?_⟩
  simp only [ker_eq_comap_of_isPullback i h, ← comap_pow, hn, zero_eq_bot, comap_bot]

/-- Pulling a closed schematic image back along a monomorphism recovers the ideal sheaf. -/
@[simp]
theorem comap_map_of_isClosedImmersion_comp {Y : Scheme.{u}} (I : X.IdealSheafData) (j : X ⟶ Y)
    [Mono j] [IsClosedImmersion (I.subschemeι ≫ j)] : (I.map j).comap j = I := by
  have hsq : IsPullback I.subschemeι (𝟙 _) j (I.subschemeι ≫ j) :=
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := I.subschemeι)
      (f := I.subschemeι ≫ j) (g := j) ⟨by simp⟩).flip
  simpa [IdealSheafData.map] using (ker_eq_comap_of_isPullback (I.subschemeι ≫ j) hsq).symm

/-- Pulling the kernel ideal sheaf of `i ≫ j` back along a closed immersion `j` recovers `i.ker`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.comap_ker_comp_of_isClosedImmersion {Y Z : Scheme.{u}}
    (i : Z ⟶ X) (j : X ⟶ Y) [IsClosedImmersion j] : (i ≫ j).ker.comap j = i.ker := by
  rw [Scheme.Hom.ker_comp, comap_map_of_isClosedImmersion_comp]

/-- If the `m`-th power of the ideal sheaf of `a ≫ j`, for a closed immersion `j`, lies in the
ideal sheaf of `j`, then the ideal sheaf of `a` has vanishing `m`-th power. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_pow_eq_bot_of_ker_comp_pow_le {Y Z : Scheme.{u}}
    (a : Z ⟶ X) (j : X ⟶ Y) [IsClosedImmersion j] {m : ℕ} (h : (a ≫ j).ker ^ m ≤ j.ker) :
    a.ker ^ m = ⊥ := by
  rw [← le_bot_iff, ← Scheme.Hom.comap_ker_comp_of_isClosedImmersion a j, ← comap_pow,
    ← j.comap_ker_self]
  exact comap_mono j h

/-- For ideal sheaves `I ≤ J`, the ideal sheaf of the inclusion `V(J) ⟶ V(I)` is the inverse image
of `J` along `V(I) ⟶ X`. -/
@[simp]
theorem ker_inclusion {I J : X.IdealSheafData} (h : I ≤ J) :
    (inclusion h).ker = J.comap I.subschemeι := by
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion (inclusion h) I.subschemeι,
    inclusion_subschemeι, ker_subschemeι]

/-- Pushing the inverse image of `J` along a closed immersion `j` back forward along `j` recovers
`J ⊔ j.ker`. -/
@[simp]
theorem map_comap_of_isClosedImmersion {Y : Scheme.{u}} (J : Y.IdealSheafData) (j : X ⟶ Y)
    [IsClosedImmersion j] : (J.comap j).map j = J ⊔ j.ker := by
  let J' : Y.IdealSheafData := J ⊔ j.ker
  have hJ' : J'.comap j = J.comap j := by simp [J']
  let u : J'.subscheme ⟶ X :=
    IsClosedImmersion.lift j J'.subschemeι (le_sup_right.trans_eq J'.ker_subschemeι.symm)
  have hu : u ≫ j = J'.subschemeι :=
    IsClosedImmersion.lift_fac j J'.subschemeι (le_sup_right.trans_eq J'.ker_subschemeι.symm)
  have : IsClosedImmersion (u ≫ j) := hu.symm ▸ inferInstance
  have : IsClosedImmersion u := .of_comp_isClosedImmersion u j
  have huker : u.ker = (J.comap j).subschemeι.ker := by
    rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion u j, hu, J'.ker_subschemeι, hJ',
      ker_subschemeι]
  let e : (J.comap j).subscheme ⟶ J'.subscheme :=
    IsClosedImmersion.lift u (J.comap j).subschemeι huker.le
  have : IsIso e := IsClosedImmersion.isIso_lift u (J.comap j).subschemeι huker
  have he : e ≫ J'.subschemeι = (J.comap j).subschemeι ≫ j := by
    rw [← hu, ← Category.assoc, IsClosedImmersion.lift_fac]
  rw [IdealSheafData.map, ← he, Scheme.Hom.ker_comp_of_isIso, J'.ker_subschemeι]

/-- **Ideal sheaves of quasi-compact morphisms restrict to opens.** If `f' : U ⟶ V` is the base
change of a quasi-compact morphism `f : X ⟶ Y` along an open immersion `iV : V ⟶ Y`, then the
ideal sheaf of `f'` is the inverse image of the ideal sheaf of `f`. -/
theorem ker_eq_comap_of_isPullback_of_isOpenImmersion {U V Y : Scheme.{u}} {f : X ⟶ Y}
    {f' : U ⟶ V} {iU : U ⟶ X} (iV : V ⟶ Y) [IsOpenImmersion iV] [QuasiCompact f]
    (H : IsPullback f' iU iV f) : f'.ker = f.ker.comap iV := by
  ext W : 2
  rw [ideal_comap_of_isOpenImmersion, ker_ideal_of_isPullback_of_isOpenImmersion f f' iU iV H]

/-- **Closed subschemes are stable under base change.** If `X' ⟶ X` is the base change of
`X ⟶ S` along `S' ⟶ S`, then the closed subscheme of the inverse image `I.comap g`, as a scheme
over `S'`, is the base change along `S' ⟶ S` of the closed subscheme of `I`, as a scheme over
`S`. -/
theorem isPullback_subschemeMap_comap {X' S' : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ S)
    {g : X' ⟶ X} {f' : X' ⟶ S'} {h : S' ⟶ S} (H : IsPullback g f' f h) :
    IsPullback (subschemeMap (I.comap g) I g (I.le_map_comap g))
      ((I.comap g).subschemeι ≫ f') (I.subschemeι ≫ f) h := by
  simpa [Category.assoc] using ((I.isPullback_comap_subschemeι g).paste_horiz H.flip).flip

/-- A closed schematic image commutes with arbitrary pullback of the ambient morphism. -/
lemma comap_map_of_isPullback_of_isClosedImmersion_comp {Y X' Y' : Scheme.{u}}
    (I : X.IdealSheafData) (j : X ⟶ Y)
    {p : X' ⟶ X} {q : Y' ⟶ Y} {j' : X' ⟶ Y'} (h : IsPullback p j' j q)
    [IsClosedImmersion (I.subschemeι ≫ j)] : (I.map j).comap q = (I.comap p).map j' :=
  (ker_eq_comap_of_isPullback (I.subschemeι ≫ j)
    (I.isPullback_subschemeMap_comap j h).flip).symm

/-- The base change along `t : T ⟶ S` of the inclusion `V(K) ⟶ X`, as a morphism over `S`, is
the closed immersion of the inverse image of `K` in `X ×_S T`. -/
theorem ker_overPullback_map_subschemeι (K : X.IdealSheafData) (p : X ⟶ S) (t : T ⟶ S) :
    ((Over.pullback t).map
        (Over.homMk K.subschemeι rfl : Over.mk (K.subschemeι ≫ p) ⟶ Over.mk p)).left.ker =
      K.comap (pullback.fst p t) := by
  rw [ker_eq_comap_of_isPullback K.subschemeι (Over.isPullback_pullback_map_left t
      (Over.homMk K.subschemeι rfl : Over.mk (K.subschemeι ≫ p) ⟶ Over.mk p)), ker_subschemeι]
  -- `(Over.mk p).hom` is `p` by definition.
  rfl

/-- The degree of a finite flat closed subscheme is preserved by base change. More precisely, if
`X' ⟶ X` is the base change of `X ⟶ S` along `S' ⟶ S`, then the closed subscheme cut out by
the inverse-image ideal sheaf has rank at `s'` equal to the original closed subscheme's rank at
its image in `S`.

The hypothesis that the original closed subscheme is finite and flat is exactly what is needed
for the two rank functions. -/
theorem finrank_comap_of_isPullback {X' S' : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ S)
    (g : X' ⟶ X) (f' : X' ⟶ S') (h : S' ⟶ S)
    (H : IsPullback g f' f h) [Flat (I.subschemeι ≫ f)] [IsFinite (I.subschemeι ≫ f)]
    (s : S') :
    ((I.comap g).subschemeι ≫ f').finrank s = (I.subschemeι ≫ f).finrank (h s) :=
  Scheme.Hom.finrank_of_isPullback _ _ _ _ (I.isPullback_subschemeMap_comap f H) s

/-- **The ideal sheaf of a section commutes with base change.** For a section `h.section_` of
`f : X ⟶ S` which is a closed immersion, as it is when `f` is separated, the ideal sheaf of its
base change `(h.pullback g).section_ : T ⟶ X ×_S T` along `g : T ⟶ S` is the inverse image of
the ideal sheaf of `h.section_` along the projection `X ×_S T ⟶ X`. -/
theorem _root_.CategoryTheory.SplitEpi.ker_pullback_section {f : X ⟶ S} (h : SplitEpi f)
    [IsClosedImmersion h.section_] (g : T ⟶ S) :
    (h.pullback g).section_.ker = h.section_.ker.comap (pullback.fst f g) :=
  ker_eq_comap_of_isPullback _ (h.isPullback_pullback_section g)

/-- The ideal sheaves of finitely many sections of `f : X ⟶ S`, each a closed immersion, commute
with base change along `g : T ⟶ S`: the product of the ideal sheaves of the base-changed
sections `T ⟶ X ×_S T` is the inverse image of the product of the original ideal sheaves. For
sections through the smooth locus of a relative curve, this is the statement that the divisor
`s₁ + ⋯ + sₙ` commutes with base change. -/
theorem prod_ker_pullback_section {ι : Type*} (t : Finset ι) {f : X ⟶ S}
    (h : ι → SplitEpi f) [∀ i, IsClosedImmersion (h i).section_] (g : T ⟶ S) :
    ∏ i ∈ t, ((h i).pullback g).section_.ker =
      (∏ i ∈ t, (h i).section_.ker).comap (pullback.fst f g) := by
  simp only [comap_prod, SplitEpi.ker_pullback_section]

/-- **Symmetry of section intersection.** For two closed-immersion sections `x₀` and `δ` of a
morphism `f : X ⟶ S` (for instance, any two sections when `f` is separated), pulling the ideal
sheaf of `x₀` back along `δ` agrees with pulling the ideal sheaf of `δ` back along `x₀`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.comap_ker_comm_of_comp_eq_id
    (x₀ δ : S ⟶ X) [IsClosedImmersion x₀] [IsClosedImmersion δ] {f : X ⟶ S}
    (hx₀ : x₀ ≫ f = 𝟙 S) (hδ : δ ≫ f = 𝟙 S) :
    x₀.ker.comap δ = δ.ker.comap x₀ := by
  have hp : pullback.fst δ x₀ = pullback.snd δ x₀ := by
    simpa [hδ, hx₀] using congrArg (· ≫ f) (pullback.condition (f := δ) (g := x₀))
  rw [← ker_eq_comap_of_isPullback x₀ (IsPullback.of_hasPullback δ x₀),
    ← ker_eq_comap_of_isPullback δ (IsPullback.of_hasPullback δ x₀).flip, hp]

/-- **Inverse images of finite closed subschemes are finite.** If the closed subscheme of `I` is
finite over `S` through `f : X ⟶ S` and `g : X' ⟶ X` is finite, then the closed subscheme of the
inverse image `I.comap g`, which is `X' ×_X I.subscheme`, is finite over `S`. -/
theorem isFinite_comap_subschemeι_comp (I : X.IdealSheafData) (f : X ⟶ S)
    [IsFinite (I.subschemeι ≫ f)] {X' : Scheme.{u}} (g : X' ⟶ X) [IsFinite g] :
    IsFinite ((I.comap g).subschemeι ≫ g ≫ f) := by
  rw [← comapIso_hom_fst, Category.assoc, pullback.condition_assoc]
  infer_instance

/-- **Inverse images multiply ranks.** Suppose the closed subscheme of `I` is finite and flat over
`S` through `f : X ⟶ S`, and `g : X' ⟶ X` is finite and flat of constant rank `n`. Then the
rank over `S` of the closed subscheme of the inverse image `I.comap g` is `n` times the rank of
the closed subscheme of `I`.

For a relative effective Cartier divisor `D` on `X` over `S` that is finite over `S`, the inverse
image `g⁻¹ D` is again a relative effective Cartier divisor
(`AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeEffectiveCartier.comap_of_flat`), and this
says `deg (g⁻¹ D) = n * deg D`. -/
theorem finrank_comap_subschemeι_comp (I : X.IdealSheafData) (f : X ⟶ S)
    [Flat (I.subschemeι ≫ f)] [IsFinite (I.subschemeι ≫ f)] {X' : Scheme.{u}} (g : X' ⟶ X)
    [Flat g] [IsFinite g] {n : ℕ} (hg : ∀ x, g.finrank x = n) (s : S) :
    ((I.comap g).subschemeι ≫ g ≫ f).finrank s = n * (I.subschemeι ≫ f).finrank s := by
  -- The closed subscheme of `I.comap g` is `X' ×_X I.subscheme`, finite flat of rank `n` over
  -- `I.subscheme`.
  rw [← comapIso_hom_fst, Category.assoc, pullback.condition_assoc,
    Scheme.Hom.finrank_comp_left_of_isIso]
  exact Scheme.Hom.finrank_comp _ _ (fun x ↦ by rw [Scheme.Hom.finrank_pullback_snd, hg]) s

/-- Variant of `isPullback_subschemeMap_comap` when `D' = D.comap pX`. -/
theorem isPullback_subschemeMap_of_eq {X' S' : Scheme.{u}} {f : X ⟶ S} {pX : X' ⟶ X}
    {f' : X' ⟶ S'} {t : S' ⟶ S} {D : X.IdealSheafData} {D' : X'.IdealSheafData}
    (hD' : D' = D.comap pX) (H : IsPullback pX f' f t) :
    IsPullback (subschemeMap D' D pX (hD' ▸ D.le_map_comap pX)) (D'.subschemeι ≫ f')
      (D.subschemeι ≫ f) t := by subst hD'; exact D.isPullback_subschemeMap_comap f H

/-- **The ideal sheaf of a section pulled back along a pullback square.** -/
theorem _root_.CategoryTheory.IsPullback.ker_eq_comap_of_comp_eq_id {X' S' : Scheme.{u}}
    {f : X ⟶ S} {pX : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S} (H : IsPullback pX f' f t) {x : S ⟶ X}
    [IsClosedImmersion x] (hx : x ≫ f = 𝟙 S) {x' : S' ⟶ X'} (hx' : x' ≫ f' = 𝟙 S')
    (hcomm : x' ≫ pX = t ≫ x) : x'.ker = x.ker.comap pX :=
  ker_eq_comap_of_isPullback x (H.of_sections hx hx' hcomm)

/-- **A closed subscheme containing a multisection meets every fibre.** Let `σ : Y ⟶ P` be a
morphism that lies on the closed subscheme `V(I)` of `P` and whose composite with `p : P ⟶ S` is
surjective, for instance a section of `p`. Let `Z = P ×_S T` be the base change of `P` along any
morphism `T ⟶ S`. Over every point of `T` there is a point of `Z` whose image in `P` lies on
`V(I)`. -/
theorem _root_.CategoryTheory.IsPullback.exists_apply_eq_and_mem_support_of_le_ker
    {P Y Z : Scheme.{u}} {p : P ⟶ S} {t : T ⟶ S} {g : Z ⟶ P} {z : Z ⟶ T}
    (H : IsPullback g z p t) {σ : Y ⟶ P} [Surjective (σ ≫ p)] {I : P.IdealSheafData}
    (hI : I ≤ σ.ker) (w : T) : ∃ y, z y = w ∧ g y ∈ I.support := by
  obtain ⟨v, hv⟩ := (σ ≫ p).surjective (t w)
  obtain ⟨y, hy, hyw⟩ := Scheme.exists_preimage_of_isPullback H (σ v) w
    (by rw [← hv, Scheme.Hom.comp_apply])
  exact ⟨y, hyw, hy ▸ support_antitone hI (σ.range_subset_ker_support ⟨v, rfl⟩)⟩

section PullbackSubschemeSection

variable (I : X.IdealSheafData) {X' S' : Scheme.{u}} {f : X ⟶ S} {pX : X' ⟶ X} {f' : X' ⟶ S'}
  {t : S' ⟶ S} (H : IsPullback pX f' f t)

section
include H

/-- Finiteness of a closed subscheme over the base is preserved along any pullback square. -/
theorem isFinite_comap_subschemeι_comp_of_isPullback [IsFinite (I.subschemeι ≫ f)] :
    IsFinite ((I.comap pX).subschemeι ≫ f') :=
  MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap f H) ‹_›

/-- Flatness of a closed subscheme over the base is preserved along any pullback square. -/
theorem flat_comap_subschemeι_comp_of_isPullback [Flat (I.subschemeι ≫ f)] :
    Flat ((I.comap pX).subschemeι ≫ f') :=
  MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap f H) ‹_›

/-- Finite presentation of a closed subscheme over the base is preserved along any pullback
square. -/
theorem locallyOfFinitePresentation_comap_subschemeι_comp_of_isPullback
    [LocallyOfFinitePresentation (I.subschemeι ≫ f)] :
    LocallyOfFinitePresentation ((I.comap pX).subschemeι ≫ f') :=
  MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap f H) ‹_›

end

variable {ι : Type*} (s : ι → (S ⟶ I.subscheme)) (hs : ∀ i, s i ≫ (I.subschemeι ≫ f) = 𝟙 S)

/-- **Base change of sections of a closed subscheme** along a pullback square `H`. -/
noncomputable def pullbackSubschemeSection (i : ι) : S' ⟶ (I.comap pX).subscheme :=
  (I.isPullback_subschemeMap_comap f H).flip.lift (𝟙 S') (t ≫ s i) (by simp [hs i])

/-- Each `pullbackSubschemeSection` is a section of `V(I.comap pX) ⟶ S'`. -/
@[reassoc (attr := simp)] theorem pullbackSubschemeSection_comp (i : ι) :
    I.pullbackSubschemeSection H s hs i ≫ ((I.comap pX).subschemeι ≫ f') = 𝟙 S' :=
  (I.isPullback_subschemeMap_comap f H).flip.lift_fst _ _ _

/-- Composing `pullbackSubschemeSection` with `V(I.comap pX) ⟶ V(I)` recovers `t ≫ s i`. -/
@[reassoc (attr := simp)] theorem pullbackSubschemeSection_subschemeMap (i : ι) :
    I.pullbackSubschemeSection H s hs i ≫ subschemeMap (I.comap pX) I pX (I.le_map_comap pX) =
      t ≫ s i :=
  (I.isPullback_subschemeMap_comap f H).flip.lift_snd _ _ _

/-- Over a separated `f : X ⟶ S`, the product of the kernels of `pullbackSubschemeSection` is the
inverse image along `pX` of `∏ i, (s i ≫ I.subschemeι).ker`. -/
theorem prod_ker_pullbackSubschemeSection [IsSeparated f] [Fintype ι] :
    ∏ i, (I.pullbackSubschemeSection H s hs i ≫ (I.comap pX).subschemeι).ker =
      (∏ i, (s i ≫ I.subschemeι).ker).comap pX := by
  rw [comap_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hx : (s i ≫ I.subschemeι) ≫ f = 𝟙 S := by rw [Category.assoc, hs i]
  have hx' : (I.pullbackSubschemeSection H s hs i ≫ (I.comap pX).subschemeι) ≫ f' = 𝟙 S' := by
    rw [Category.assoc, pullbackSubschemeSection_comp]
  have := Scheme.Hom.isClosedImmersion_of_comp_eq_id (s i ≫ I.subschemeι) hx
  refine H.ker_eq_comap_of_comp_eq_id hx hx' ?_
  rw [Category.assoc, ← subschemeMap_subschemeι (I.comap pX) I pX (I.le_map_comap pX),
    pullbackSubschemeSection_subschemeMap_assoc]

end PullbackSubschemeSection

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti

open _root_.AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

variable {S X : Scheme.{u}}

/-- Flatness of the closed subscheme cut out by `I` over a pair of affine opens is equivalent
to flatness of its quotient algebra of sections over the base. -/
theorem flat_resLE_subschemeι_iff {I : X.IdealSheafData} {f : X ⟶ S}
    {W : S.Opens} (hW : IsAffineOpen W) (U : X.affineOpens)
    (hUW : U.val ≤ f ⁻¹ᵁ W) :
    Flat ((I.subschemeι ≫ f).resLE W (I.subschemeι ⁻¹ᵁ U.val)
      ((Scheme.Hom.preimage_mono I.subschemeι hUW).trans_eq rfl)) ↔
      (f.appLE W U hUW ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))).hom.Flat := by
  have : IsAffine W.toScheme := hW
  have : IsAffine (I.subschemeι ⁻¹ᵁ U.val).toScheme := U.property.preimage I.subschemeι
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat),
    RingHom.Flat.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso _ _ _ _),
    ← Scheme.Hom.appLE_comp_appLE I.subschemeι f W U.val _ hUW le_rfl,
    ← Scheme.Hom.app_eq_appLE, subschemeι_app, ← Category.assoc]
  exact RingHom.Flat.respectsIso.cancel_right_isIso _ _

/-- Flatness of an affine section map followed by a quotient is module flatness for the
induced quotient algebra. The ideal may be arbitrary. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.flat_appLE_comp_ofHom_quotient_mk_iff (f : X ⟶ S)
    (W : S.Opens) (U : X.affineOpens) (hUW : U.val ≤ f ⁻¹ᵁ W)
    (J : Ideal Γ(X, U)) :
    (f.appLE W U hUW ≫ CommRingCat.ofHom (Ideal.Quotient.mk J)).hom.Flat ↔
      let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
      Module.Flat Γ(S, W) (Γ(X, U) ⧸ J) := by
  let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  rw [← RingHom.flat_algebraMap_iff, IsScalarTower.algebraMap_eq Γ(S, W) Γ(X, U),
    Ideal.Quotient.algebraMap_eq, RingHom.algebraMap_toAlgebra,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom]

/-- If the closed subscheme of `I` is flat over `S`, then over an affine open `W` of `S`, the
quotient `Γ(X, U) ⧸ I(U)` is a flat `Γ(S, W)`-module for every affine open `U ⊆ f⁻¹ W`. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.flat_quotient_ideal (I : X.IdealSheafData)
    (f : X ⟶ S) [Flat (I.subschemeι ≫ f)] {W : S.Opens} (hW : IsAffineOpen W) (U : X.affineOpens)
    (hUW : U.val ≤ f ⁻¹ᵁ W) :
    let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
    Module.Flat Γ(S, W) (Γ(X, U) ⧸ I.ideal U) :=
  (f.flat_appLE_comp_ofHom_quotient_mk_iff W U hUW _).mp
    ((flat_resLE_subschemeι_iff hW U hUW).mp inferInstance)

/-- Flatness of a closed subscheme can be checked on affine quotient neighbourhoods of its
points over each affine base open. No neighbourhoods of points outside the subscheme are needed. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.flat_subschemeι_comp_of_forall_exists
    (I : X.IdealSheafData) (f : X ⟶ S)
    (hI : ∀ (W : S.affineOpens) (x : I.subscheme), f (I.subschemeι x) ∈ W.val →
      ∃ (U : X.affineOpens) (hUW : U.val ≤ f ⁻¹ᵁ W.val), I.subschemeι x ∈ U.val ∧
        let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
        Module.Flat Γ(S, W) (Γ(X, U) ⧸ I.ideal U)) :
    Flat (I.subschemeι ≫ f) := by
  let : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  let : IsZariskiLocalAtTarget (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat.{u}) (Q := @RingHom.Flat)
  let : MorphismProperty.RespectsRight (@Flat.{u}) (@IsOpenImmersion.{u}) :=
    MorphismProperty.Respects.toRespectsRight
  apply (IsZariskiLocalAtSource.iff_exists_resLE (P := @Flat.{u})).mpr
  intro x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (I.subschemeι x))) TopologicalSpace.isOpen_univ
  obtain ⟨U, hUW, hxU, hflat⟩ := hI ⟨W, hW⟩ x hxW
  refine ⟨W, I.subschemeι ⁻¹ᵁ U.val, hxU,
    (Scheme.Hom.preimage_mono _ hUW).trans_eq rfl, ?_⟩
  rw [flat_resLE_subschemeι_iff hW U hUW,
    Scheme.Hom.flat_appLE_comp_ofHom_quotient_mk_iff f W U hUW]
  exact hflat

end TauCeti
