/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.RationalMap.GenericallySmooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.AffineSpace.Cubical
import TauCeti.AlgebraicGeometry.AffineSpace.ProjectiveLine
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import TauCeti.AlgebraicGeometry.Fibers.TotalDimension
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Uniruled and separably uniruled varieties

A scheme `X` over a field `k` is *uniruled* if it is dominated by a family of rational curves of
the expected dimension: there are an integral scheme `Y` locally of finite type over `k` with
`dim Y + 1 = dim X` and a dominant rational map `ℙ¹_k ×_k Y ⤏ X` over `k`. It is *separably
uniruled* if the rational map can be chosen generically smooth
(`AlgebraicGeometry.Scheme.RationalMap.IsGenericallySmooth`). For `X` integral and locally of finite
type over `k`, this means that the extension of function fields is separable.

The dimension condition excludes the constant families `ℙ¹ × X ⤏ X`, which dominate every `X`. The
parameter scheme `Y` may be shrunk to any nonempty open subscheme, so asking for `Y` to be of finite
type over `k`, or affine, gives the same notion; over a perfect field the parameter scheme of a
separably uniruled scheme can moreover be taken smooth. This last form is the one used to show that,
for `m ≥ 1`, the `m`-canonical forms on a separably uniruled smooth projective variety vanish: they
pull back injectively to `ℙ¹ × Y` with `Y` smooth and affine.

In characteristic zero the two notions agree for reduced locally Noetherian schemes. In
characteristic `p` a uniruled variety need not be separably uniruled: the Fermat quartic surface in
characteristic three is unirational, but it has a nonzero regular two-form.

## Main definitions

* `AlgebraicGeometry.Scheme.IsUniruled k X`: `X` is uniruled over `k`.
* `AlgebraicGeometry.Scheme.IsSeparablyUniruled k X`: `X` is separably uniruled over `k`.

## Main results

* `AlgebraicGeometry.Scheme.IsUniruled.exists_isAffine` and
  `AlgebraicGeometry.Scheme.IsSeparablyUniruled.exists_isAffine`: the parameter scheme can be taken
  affine, and by `AlgebraicGeometry.Scheme.IsSeparablyUniruled.exists_isAffine_smooth` also smooth
  for a separably uniruled scheme over a perfect field.
* `AlgebraicGeometry.Scheme.IsUniruled.one_le_topologicalKrullDim`: a uniruled scheme has dimension
  at least one.
* `AlgebraicGeometry.Scheme.IsUniruled.of_isDominant` and
  `AlgebraicGeometry.Scheme.IsSeparablyUniruled.of_isDominant`: a scheme of the same dimension
  dominated by a uniruled scheme is uniruled, and likewise for separably uniruled schemes and
  generically smooth rational maps.
* `AlgebraicGeometry.Scheme.BirationalOver.isUniruled_iff` and
  `AlgebraicGeometry.Scheme.BirationalOver.isSeparablyUniruled_iff`: birational invariance, for
  schemes locally of finite type.
* `AlgebraicGeometry.Scheme.isUniruled_iff_isSeparablyUniruled`: in characteristic zero, a
  reduced locally Noetherian scheme is uniruled exactly when it is separably uniruled.
* `AlgebraicGeometry.Scheme.BirationalOver.isSeparablyUniruled_of_projectiveLine_pullback`: ruled
  schemes are separably uniruled. Here a ruled scheme is one locally of finite type over `k` that is
  birational over `k` to `ℙ¹ × Y`, for some integral scheme `Y` locally of finite type over `k`.
* `AlgebraicGeometry.Scheme.isSeparablyUniruled_affineSpace` and
  `AlgebraicGeometry.Scheme.isSeparablyUniruled_projectiveLine`: affine spaces of positive
  dimension and the projective line are separably uniruled. By birational invariance and domination
  so are rational and separably unirational varieties of positive dimension.

## References

* J. Kollár, *Rational Curves on Algebraic Varieties*, Springer, 1996, Definition IV.1.1.
* T. Shioda, *An example of unirational surfaces in characteristic p*, Math. Ann. 211 (1974),
  233–236.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

section Defs

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- A scheme `X` over a field `k` is **uniruled** if there are an integral scheme `Y` locally of
finite type over `k` with `dim Y + 1 = dim X` and a dominant rational map `ℙ¹_k ×_k Y ⤏ X` over
`k`. -/
def IsUniruled : Prop :=
  ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))), IsIntegral Y ∧
    LocallyOfFiniteType (Y ↘ Spec (.of k)) ∧ topologicalKrullDim Y + 1 = topologicalKrullDim X ∧
    ∃ f : pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⤏ X,
      f.IsDominant ∧ f.IsOver (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k))

/-- A scheme `X` over a field `k` is **separably uniruled** if there are an integral scheme `Y`
locally of finite type over `k` with `dim Y + 1 = dim X` and a dominant, generically smooth rational
map `ℙ¹_k ×_k Y ⤏ X` over `k`. For `X` integral and locally of finite type over `k`, generic
smoothness is separability of the extension of function fields. -/
def IsSeparablyUniruled : Prop :=
  ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))), IsIntegral Y ∧
    LocallyOfFiniteType (Y ↘ Spec (.of k)) ∧ topologicalKrullDim Y + 1 = topologicalKrullDim X ∧
    ∃ f : pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⤏ X,
      f.IsDominant ∧ f.IsOver (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k)) ∧
        f.IsGenericallySmooth

end Defs

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Z.Over (Spec (.of k))]

/-- The definition of a uniruled scheme, as an equivalence. -/
theorem isUniruled_iff : X.IsUniruled k ↔
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))), IsIntegral Y ∧
      LocallyOfFiniteType (Y ↘ Spec (.of k)) ∧ topologicalKrullDim Y + 1 = topologicalKrullDim X ∧
      ∃ f : pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⤏ X,
        f.IsDominant ∧ f.IsOver (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k)) :=
  Iff.rfl

/-- The definition of a separably uniruled scheme, as an equivalence. -/
theorem isSeparablyUniruled_iff : X.IsSeparablyUniruled k ↔
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))), IsIntegral Y ∧
      LocallyOfFiniteType (Y ↘ Spec (.of k)) ∧ topologicalKrullDim Y + 1 = topologicalKrullDim X ∧
      ∃ f : pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⤏ X,
        f.IsDominant ∧ f.IsOver (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k)) ∧
          f.IsGenericallySmooth :=
  Iff.rfl

/-! ### First properties -/

/-- A separably uniruled scheme is uniruled. -/
theorem IsSeparablyUniruled.isUniruled (h : X.IsSeparablyUniruled k) : X.IsUniruled k := by
  obtain ⟨Y, _, hY, hY', hdim, f, hf, hf', -⟩ := h
  exact ⟨Y, _, hY, hY', hdim, f, hf, hf'⟩

/-- A uniruled scheme is irreducible. -/
theorem IsUniruled.irreducibleSpace (h : X.IsUniruled k) : IrreducibleSpace X := by
  obtain ⟨Y, _, _, _, -, f, _, -⟩ := h
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  exact f.representative.hom.irreducibleSpace_of_isDominant

/-- A uniruled scheme has dimension at least one. -/
theorem IsUniruled.one_le_topologicalKrullDim (h : X.IsUniruled k) :
    1 ≤ topologicalKrullDim X := by
  obtain ⟨Y, _, _, _, hdim, -⟩ := h
  rw [← hdim]
  have h0 : 0 ≤ topologicalKrullDim Y := TauCeti.topologicalKrullDim_nonneg_iff.mpr inferInstance
  simpa using add_le_add_left h0 1

/-! ### Shrinking the parameter scheme -/

/-- If there is a dominant rational map `f : ℙ¹ × Y ⤏ X` over `k`, then for every nonempty open `V`
of `Y` there is a dominant rational map `ℙ¹ × V ⤏ X` over `k`, which is generically smooth if `f`
is. -/
private theorem exists_rationalMap_opens (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [IsIntegral Y]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (V : Y.Opens) [Nonempty V]
    (f : pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⤏ X) [f.IsDominant]
    [f.IsOver (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k))] :
    ∃ g : pullback (projectiveLine k ↘ Spec (.of k)) (V.toScheme ↘ Spec (.of k)) ⤏ X,
      g.IsDominant ∧ g.IsOver (pullback.snd _ _ ≫ V.toScheme ↘ Spec (.of k)) (X ↘ Spec (.of k)) ∧
        (f.IsGenericallySmooth → g.IsGenericallySmooth) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  let j : pullback (projectiveLine k ↘ Spec (.of k)) (V.toScheme ↘ Spec (.of k)) ⟶
      pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) :=
    pullback.map _ _ _ _ (𝟙 _) V.ι (𝟙 _) (by simp) (by simp)
  have : Nonempty X := .map f.representative.hom inferInstance
  have : j.toPartialMap.IsOver (pullback.snd _ _ ≫ V.toScheme ↘ Spec (.of k))
    (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) := Hom.isOver_toPartialMap (by simp [j])
  exact ⟨j.toRationalMap.comp f, inferInstance,
    RationalMap.isOver_comp (sY := pullback.snd _ _ ≫ Y ↘ Spec (.of k)) _ inferInstance _
      inferInstance, fun _ ↦ inferInstance⟩

/-- If there is a dominant rational map `f : ℙ¹ × Y ⤏ X` over `k`, then every open neighbourhood `U`
of the generic point of `Y` contains a nonempty affine open `V` of the same dimension as `Y` with a
dominant rational map `ℙ¹ × V ⤏ X` over `k`, which is generically smooth if `f` is. -/
private theorem exists_isAffineOpen_rationalMap (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    [IsIntegral Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] {U : Y.Opens} (hU : genericPoint Y ∈ U)
    (f : pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⤏ X) [f.IsDominant]
    [f.IsOver (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k))] :
    ∃ V : Y.Opens, V ≤ U ∧ IsAffineOpen V ∧ Nonempty V ∧
      topologicalKrullDim V = topologicalKrullDim Y ∧
      ∃ g : pullback (projectiveLine k ↘ Spec (.of k)) (V.toScheme ↘ Spec (.of k)) ⤏ X,
        g.IsDominant ∧
          g.IsOver (pullback.snd _ _ ≫ V.toScheme ↘ Spec (.of k)) (X ↘ Spec (.of k)) ∧
          (f.IsGenericallySmooth → g.IsGenericallySmooth) := by
  obtain ⟨V, hV, hV', hVU⟩ := exists_isAffineOpen_mem_and_subset hU
  have : Nonempty V := ⟨⟨_, hV'⟩⟩
  exact ⟨V, hVU, hV, this, topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (Y ↘ Spec (.of k)) V.ι.isOpenEmbedding, exists_rationalMap_opens Y V f⟩

/-- The parameter scheme `Y` of a uniruled scheme can be taken affine, in particular of finite type
over `k`. -/
theorem IsUniruled.exists_isAffine (h : X.IsUniruled k) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))), IsIntegral Y ∧ IsAffine Y ∧
      LocallyOfFiniteType (Y ↘ Spec (.of k)) ∧ topologicalKrullDim Y + 1 = topologicalKrullDim X ∧
      ∃ f : pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⤏ X,
        f.IsDominant ∧ f.IsOver (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k)) := by
  obtain ⟨Y, _, _, _, hdim, f, _, _⟩ := h
  obtain ⟨V, -, hV, _, hdimV, g, hg, hg', -⟩ := exists_isAffineOpen_rationalMap Y
    (TopologicalSpace.Opens.mem_top (genericPoint Y)) f
  exact ⟨V, inferInstance, inferInstance, hV, inferInstance, hdimV ▸ hdim, g, hg, hg'⟩

/-- The parameter scheme `Y` of a separably uniruled scheme can be taken affine, in particular of
finite type over `k`. Over a perfect field it can moreover be taken smooth, by
`IsSeparablyUniruled.exists_isAffine_smooth`. -/
theorem IsSeparablyUniruled.exists_isAffine (h : X.IsSeparablyUniruled k) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))), IsIntegral Y ∧ IsAffine Y ∧
      LocallyOfFiniteType (Y ↘ Spec (.of k)) ∧ topologicalKrullDim Y + 1 = topologicalKrullDim X ∧
      ∃ f : pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⤏ X,
        f.IsDominant ∧ f.IsOver (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k)) ∧
          f.IsGenericallySmooth := by
  obtain ⟨Y, _, _, _, hdim, f, _, _, hf⟩ := h
  obtain ⟨V, -, hV, _, hdimV, g, hg, hg', hg''⟩ := exists_isAffineOpen_rationalMap Y
    (TopologicalSpace.Opens.mem_top (genericPoint Y)) f
  exact ⟨V, inferInstance, inferInstance, hV, inferInstance, hdimV ▸ hdim, g, hg, hg', hg'' hf⟩

/-- Over a perfect field, the parameter scheme `Y` of a separably uniruled scheme can be taken
affine and smooth. -/
theorem IsSeparablyUniruled.exists_isAffine_smooth [PerfectField k]
    (h : X.IsSeparablyUniruled k) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))), IsIntegral Y ∧ IsAffine Y ∧
      Smooth (Y ↘ Spec (.of k)) ∧ topologicalKrullDim Y + 1 = topologicalKrullDim X ∧
      ∃ f : pullback (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⤏ X,
        f.IsDominant ∧ f.IsOver (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k)) ∧
          f.IsGenericallySmooth := by
  obtain ⟨Y, _, _, _, hdim, f, _, _, hf⟩ := h
  obtain ⟨V, hVs, hV, _, hdimV, g, hg, hg', hg''⟩ := exists_isAffineOpen_rationalMap Y
    (Y ↘ Spec (.of k)).genericPoint_mem_smoothLocus_of_perfectField f
  exact ⟨V, inferInstance, inferInstance, hV,
    ((Y ↘ Spec (.of k)).smooth_ι_comp_iff_le_smoothLocus V).mpr hVs, hdimV ▸ hdim, g, hg, hg',
    hg'' hf⟩

/-! ### Domination and birational invariance -/

/-- **Domination.** If `X` is uniruled and `X ⤏ Z` is a dominant rational map over `k` with
`dim Z = dim X`, then `Z` is uniruled. -/
theorem IsUniruled.of_isDominant (h : X.IsUniruled k) (f : X ⤏ Z) [f.IsDominant]
    [f.IsOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))]
    (hdim : topologicalKrullDim Z = topologicalKrullDim X) : Z.IsUniruled k := by
  have := h.irreducibleSpace
  have : Nonempty Z := .map f.representative.hom inferInstance
  obtain ⟨Y, _, hY, hY', hdimY, g, _, _⟩ := h
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  exact ⟨Y, _, hY, hY', hdimY.trans hdim.symm, g.comp f, inferInstance,
    RationalMap.isOver_comp (sY := X ↘ Spec (.of k)) _ inferInstance _ inferInstance⟩

/-- **Domination.** If `X` is separably uniruled and `X ⤏ Z` is a dominant, generically smooth
rational map over `k` with `dim Z = dim X`, then `Z` is separably uniruled. -/
theorem IsSeparablyUniruled.of_isDominant (h : X.IsSeparablyUniruled k) (f : X ⤏ Z)
    [f.IsDominant] [f.IsOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))] [f.IsGenericallySmooth]
    (hdim : topologicalKrullDim Z = topologicalKrullDim X) : Z.IsSeparablyUniruled k := by
  have := h.isUniruled.irreducibleSpace
  have : Nonempty Z := .map f.representative.hom inferInstance
  obtain ⟨Y, _, hY, hY', hdimY, g, _, _, _⟩ := h
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  exact ⟨Y, _, hY, hY', hdimY.trans hdim.symm, g.comp f, inferInstance,
    RationalMap.isOver_comp (sY := X ↘ Spec (.of k)) _ inferInstance _ inferInstance,
    inferInstance⟩

section Birational

variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]

/-- If two schemes locally of finite type over `k` are birational over `k` and the first is
uniruled, then so is the second. -/
theorem IsUniruled.of_birationalOver (hX : X.IsUniruled k)
    (h : BirationalOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))) : Z.IsUniruled k := by
  obtain ⟨e, he⟩ := h
  have := hX.irreducibleSpace
  have := he.toRationalMap
  exact hX.of_isDominant e.toRationalMap <|
    Birational.topologicalKrullDim_eq_of_locallyOfFiniteType ⟨e.symm⟩ (Z ↘ Spec (.of k))
      (X ↘ Spec (.of k))

/-- If two schemes locally of finite type over `k` are birational over `k` and the first is
separably uniruled, then so is the second. -/
theorem IsSeparablyUniruled.of_birationalOver (hX : X.IsSeparablyUniruled k)
    (h : BirationalOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))) : Z.IsSeparablyUniruled k := by
  obtain ⟨e, he⟩ := h
  have := hX.isUniruled.irreducibleSpace
  have := he.toRationalMap
  exact hX.of_isDominant e.toRationalMap <|
    Birational.topologicalKrullDim_eq_of_locallyOfFiniteType ⟨e.symm⟩ (Z ↘ Spec (.of k))
      (X ↘ Spec (.of k))

/-- **Uniruledness is a birational invariant** of schemes locally of finite type over `k`. -/
theorem BirationalOver.isUniruled_iff (h : BirationalOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))) :
    X.IsUniruled k ↔ Z.IsUniruled k :=
  ⟨fun hX ↦ hX.of_birationalOver h, fun hZ ↦ hZ.of_birationalOver h.symm⟩

/-- **Separable uniruledness is a birational invariant** of schemes locally of finite type over
`k`. -/
theorem BirationalOver.isSeparablyUniruled_iff
    (h : BirationalOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))) :
    X.IsSeparablyUniruled k ↔ Z.IsSeparablyUniruled k :=
  ⟨fun hX ↦ hX.of_birationalOver h, fun hZ ↦ hZ.of_birationalOver h.symm⟩

end Birational

/-! ### Characteristic zero -/

/-- **In characteristic zero uniruled and separably uniruled agree**, for reduced locally
Noetherian schemes over `k`, in particular for integral schemes locally of finite type over `k`. -/
theorem isUniruled_iff_isSeparablyUniruled [CharZero k] [IsReduced X] [IsLocallyNoetherian X] :
    X.IsUniruled k ↔ X.IsSeparablyUniruled k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isUniruled⟩
  obtain ⟨Y, _, hY, hY', hdim, f, hf, hf'⟩ := h
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  exact ⟨Y, _, hY, hY', hdim, f, hf, hf', f.isGenericallySmooth_of_charZero
    (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k))⟩

/-! ### Ruled and rational varieties -/

/-- **Ruled varieties are separably uniruled**: a scheme locally of finite type over `k` that is
birational over `k` to `ℙ¹_k ×_k Y`, for `Y` integral and locally of finite type over `k`, is
separably uniruled. -/
theorem BirationalOver.isSeparablyUniruled_of_projectiveLine_pullback
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsIntegral Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (h : BirationalOver (X ↘ Spec (.of k))
      (pullback.snd (projectiveLine k ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ≫ Y ↘ Spec (.of k))) :
    X.IsSeparablyUniruled k := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  obtain ⟨e, he⟩ := h.symm
  have : IrreducibleSpace X := Birational.irreducibleSpace ⟨e.symm⟩
  refine ⟨Y, _, inferInstance, inferInstance, ?_, e.toRationalMap, inferInstance,
    he.toRationalMap, inferInstance⟩
  rw [← Birational.topologicalKrullDim_eq_of_locallyOfFiniteType ⟨e⟩
    (pullback.snd _ _ ≫ Y ↘ Spec (.of k)) (X ↘ Spec (.of k)), topologicalKrullDim_pullback_of_field,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (projectiveLine k ↘ Spec (.of k)) (n := 1),
    add_comm, Nat.cast_one]

/-- The case of `isSeparablyUniruled_affineSpace` with coordinates indexed by `Fin (n + 1)`:
`𝔸ⁿ⁺¹ ≅ 𝔸¹ × 𝔸ⁿ` is an open subscheme of `ℙ¹ × 𝔸ⁿ`. -/
private theorem isSeparablyUniruled_affineSpace_fin (n : ℕ) :
    𝔸(ULift.{u} (Fin (n + 1)); Spec (.of k)).IsSeparablyUniruled k := by
  let A := 𝔸(ULift.{u} (Fin n); Spec (.of k))
  have H := (AffineSpace.isPullback_cubeForget (S := Spec (.of k)) (Fin.last n)).flip
  let j : 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of k)) ⟶
      pullback (projectiveLine k ↘ Spec (.of k)) (A ↘ Spec (.of k)) :=
    H.isoPullback.hom ≫ pullback.map _ _ _ _ (AffineSpace.lineChart k) (𝟙 _) (𝟙 _)
      (by simp) (by simp)
  have hj : j ≫ pullback.snd _ _ ≫ A ↘ Spec (.of k) =
      𝔸(ULift.{u} (Fin (n + 1)); Spec (.of k)) ↘ Spec (.of k) := by
    simp [j, A]
  have : IsOpenImmersion j := inferInstance
  exact (j.birationalOver _ _ hj).isSeparablyUniruled_of_projectiveLine_pullback

/-- **Affine spaces of positive dimension are separably uniruled.** With
`IsSeparablyUniruled.of_birationalOver` and `IsSeparablyUniruled.of_isDominant`, it follows that
rational and separably unirational varieties of positive dimension are separably uniruled. -/
theorem isSeparablyUniruled_affineSpace (n : Type u) [Finite n] [Nonempty n] :
    𝔸(n; Spec (.of k)).IsSeparablyUniruled k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := n)).ne'
  let e : n ≃ ULift.{u} (Fin (m + 1)) :=
    ((Finite.equivFin n).trans (finCongr hm)).trans Equiv.ulift.symm
  exact (isSeparablyUniruled_affineSpace_fin m).of_birationalOver
    ((AffineSpace.reindex e (Spec (.of k))).birationalOver _ _ (AffineSpace.reindex_over e _))

/-- The projective line is separably uniruled. -/
theorem isSeparablyUniruled_projectiveLine : (projectiveLine k).IsSeparablyUniruled k :=
  (isSeparablyUniruled_affineSpace (ULift.{u} (Fin 1))).of_birationalOver
    ((AffineSpace.lineChart k).birationalOver _ _ (AffineSpace.lineChart_over k))

end AlgebraicGeometry.Scheme
