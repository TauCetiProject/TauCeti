/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Over
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Birational.RationalMap.Descent
import TauCeti.AlgebraicGeometry.Birational.RationalMap.SmoothSection
import TauCeti.AlgebraicGeometry.Fibers.Density
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal

/-!
# Weil's theorem on rational maps into group schemes

Let `S` be a scheme, `X` a smooth `S`-scheme which is locally Noetherian and normal, and `G` a group
scheme over `S`, separated and locally of finite type. An `S`-rational map from `X` to `G` whose
domain of definition is dense in every fibre of `X` and contains the points of `X` of codimension at
most one is defined everywhere. Neither smoothness nor commutativity of `G` is needed, and `X` need
not be separated or quasi-compact. The conditions on `X` hold when `S` is locally Noetherian and
normal (`TauCeti.AlgebraicGeometry.IsNormalScheme.of_smooth`), but `S` itself need not be normal.

The hypothesis on codimension one is automatic when `G` is proper, by the valuative criterion
(`AlgebraicGeometry.Scheme.RationalMap.mem_domainOver_of_coheight_eq_one`), so the theorem applies
to abelian schemes. Density in the fibres is a real condition over a base of dimension at least two.

The proof is Weil's. The partial map `(x, y) ↦ u x / u y` on `X ×_S X` is the identity section along
the diagonal, at least in codimension one, so it is defined near the diagonal by Hartogs' principle
along a section of a smooth morphism
(`AlgebraicGeometry.Scheme.PartialMap.section_mem_domainOver_toRationalMap`). Then
`u x = (u x / u y) * u y` is defined after the smooth surjective base change to the open of pairs
`(x, y)` near the diagonal with `y` in the domain of `u`, and descends.

## Main results

* `AlgebraicGeometry.Scheme.PartialMap.existsUnique_hom_of_grpObj`: the theorem for partial maps.
* `AlgebraicGeometry.Scheme.RationalMap.domainOver_eq_top_of_grpObj`: the theorem for rational maps.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §4.4, Theorem 1 and Lemma 2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- The open of `X ×_S X` where both projections lie in the domain of `u`. -/
private noncomputable abbrev divDomain (sX : X ⟶ S) (u : X.PartialMap G.left) :
    (pullback sX sX).Opens :=
  pullback.fst sX sX ⁻¹ᵁ u.domain ⊓ pullback.snd sX sX ⁻¹ᵁ u.domain

/-- The morphism `(x, y) ↦ u x`. -/
private noncomputable def fstHom (sX : X ⟶ S) (u : X.PartialMap G.left) [u.IsOver sX G.hom] :
    Over.mk ((divDomain sX u).ι ≫ pullback.fst sX sX ≫ sX) ⟶ G :=
  Over.homMk ((pullback.fst sX sX).resLE u.domain _ inf_le_left ≫ u.hom)
    (by simp [u.over sX G.hom])

/-- The morphism `(x, y) ↦ u y`. -/
private noncomputable def sndHom (sX : X ⟶ S) (u : X.PartialMap G.left) [u.IsOver sX G.hom] :
    Over.mk ((divDomain sX u).ι ≫ pullback.fst sX sX ≫ sX) ⟶ G :=
  Over.homMk ((pullback.snd sX sX).resLE u.domain _ inf_le_right ≫ u.hom)
    (by simp [u.over sX G.hom, pullback.condition])

/-- The morphism `(x, y) ↦ u x / u y`. -/
private noncomputable def divHom (sX : X ⟶ S) (u : X.PartialMap G.left) [u.IsOver sX G.hom] :
    Over.mk ((divDomain sX u).ι ≫ pullback.fst sX sX ≫ sX) ⟶ G :=
  fstHom sX u / sndHom sX u

private theorem divHom_diagonal (sX : X ⟶ S) (u : X.PartialMap G.left) [u.IsOver sX G.hom]
    {x : X} (hx : x ∈ u.domain) :
    ∃ h : pullback.diagonal sX x ∈ divDomain sX u,
      (divHom sX u).left ⟨pullback.diagonal sX x, h⟩ = η[G].left (sX x) := by
  let W := divDomain sX u
  have hW : u.domain ≤ pullback.diagonal sX ⁻¹ᵁ W := by
    intro y hy
    simpa [W, divDomain, ← Scheme.Hom.comp_apply] using hy
  let d : Over.mk (u.domain.ι ≫ sX) ⟶ Over.mk (W.ι ≫ pullback.fst sX sX ≫ sX) :=
    Over.homMk ((pullback.diagonal sX).resLE W u.domain hW) (by simp)
  have hd : d ≫ divHom sX u = 1 := by
    rw [divHom, GrpObj.comp_div, div_eq_one]
    ext : 1
    simp only [Over.comp_left, Over.homMk_left, d, fstHom, sndHom, ← Category.assoc]
    congr 1
    simp only [← cancel_mono u.domain.ι, Category.assoc, Scheme.Hom.resLE_comp_ι]
    have hfs : pullback.diagonal sX ≫ pullback.fst sX sX =
        pullback.diagonal sX ≫ pullback.snd sX sX := by simp
    simp only [W, Scheme.Hom.resLE_comp_ι_assoc, hfs]
  refine ⟨hW hx, ?_⟩
  have h1 : d.left ≫ (divHom sX u).left = u.domain.ι ≫ sX ≫ η[G].left := by
    rw [← Over.comp_left, hd, Hom.one_def]
    simp
  refine (congrArg (divHom sX u).left (Subtype.ext ?_)).trans
    ((Scheme.Hom.comp_apply d.left (divHom sX u).left ⟨x, hx⟩).symm.trans congr($h1 ⟨x, hx⟩))
  exact ((pullback.diagonal sX).coe_resLE_apply hW ⟨x, hx⟩).symm

/-- The partial map `(x, y) ↦ u x / u y` on `X ×_S X`. -/
private noncomputable def divPartialMap (sX : X ⟶ S) [Smooth sX] (u : X.PartialMap G.left)
    [u.IsOver sX G.hom] : (pullback sX sX).PartialMap G.left where
  domain := divDomain sX u
  dense_domain := (u.dense_domain.preimage (pullback.fst sX sX).isOpenMap).inter_of_isOpen_left
    (u.dense_domain.preimage (pullback.snd sX sX).isOpenMap)
    (pullback.fst sX sX ⁻¹ᵁ u.domain).isOpen
  hom := (divHom sX u).left

private instance isOver_divPartialMap (sX : X ⟶ S) [Smooth sX] (u : X.PartialMap G.left)
    [u.IsOver sX G.hom] : (divPartialMap sX u).IsOver (pullback.fst sX sX ≫ sX) G.hom :=
  ⟨Over.w (divHom sX u)⟩

/-- If `u` is defined in codimension one, then `(x, y) ↦ u x / u y` is defined along the
diagonal. -/
private theorem diagonal_mem_domainOver_divPartialMap [IsLocallyNoetherian X] [IsNormalScheme X]
    [IsSeparated G.hom] [LocallyOfFiniteType G.hom] (sX : X ⟶ S) [Smooth sX]
    (u : X.PartialMap G.left) [u.IsOver sX G.hom]
    (h : ∀ y : X, Order.coheight y ≤ 1 → y ∈ u.domain) (x : X) :
    pullback.diagonal sX x ∈
      (divPartialMap sX u).toRationalMap.domainOver (pullback.fst sX sX ≫ sX) G.hom := by
  obtain ⟨S₀, hS₀, hxS₀, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := sX x) trivial
  have hη : η[G].left (sX x) ∈ G.hom ⁻¹ᵁ S₀ := by
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, Over.w]
    exact hxS₀
  obtain ⟨Z₀, hZ₀, hxZ₀, hle⟩ := exists_isAffineOpen_mem_and_subset hη
  refine (divPartialMap sX u).section_mem_domainOver_toRationalMap (pullback.fst sX sX)
    (pullback.diagonal sX) (by simp) sX G.hom hZ₀ hS₀ hle hxS₀ fun y hyx hy ↦ ?_
  obtain ⟨hyW, hyη⟩ := divHom_diagonal sX u (h y hy)
  exact ⟨hyW, Set.mem_of_eq_of_mem hyη
    (((hyx.map sX.continuous).map η[G].left.continuous).mem_open Z₀.isOpen hxZ₀)⟩

/-- On an open of `X ×_S X` where both `(x, y) ↦ u x / u y` and `(x, y) ↦ u y` are defined, the
product of the two extends `(x, y) ↦ u x`. -/
private theorem exists_hom_eq_fst_comp [IsSeparated G.hom] (sX : X ⟶ S)
    [Smooth sX] (u : X.PartialMap G.left) [u.IsOver sX G.hom] [IsReduced (pullback sX sX)]
    {N : (pullback sX sX).Opens}
    (hN : N ≤ (divPartialMap sX u).toRationalMap.domainOver (pullback.fst sX sX ≫ sX) G.hom)
    (hN' : N ≤ pullback.snd sX sX ⁻¹ᵁ u.domain) :
    ∃ w : N.toScheme ⟶ G.left, w ≫ G.hom = (N.ι ≫ pullback.fst sX sX) ≫ sX ∧
      ((N.ι ≫ pullback.fst sX sX) ⁻¹ᵁ u.domain).ι ≫ w =
        (N.ι ≫ pullback.fst sX sX) ∣_ u.domain ≫ u.hom := by
  let p := pullback.fst sX sX
  let r := pullback.snd sX sX
  let W := divDomain sX u
  let E := (divPartialMap sX u).toRationalMap.toPartialMapOver (p ≫ sX) G.hom
  have hWE : W ≤ E.domain := by
    rw [RationalMap.toPartialMapOver_domain]
    exact (divPartialMap sX u).le_domainOver_toRationalMap (p ≫ sX) G.hom
  have hNE : N ≤ E.domain := by rwa [RationalMap.toPartialMapOver_domain]
  let q : N.toScheme ⟶ X := N.ι ≫ p
  let e : Over.mk (q ≫ sX) ⟶ G := Over.homMk ((pullback sX sX).homOfLE hNE ≫ E.hom)
    (by simp [q, E.over (p ≫ sX) G.hom])
  let b : Over.mk (q ≫ sX) ⟶ G := Over.homMk (r.resLE u.domain N hN' ≫ u.hom)
    (by simp [q, p, r, u.over sX G.hom, pullback.condition])
  -- Where `x` also lies in the domain of `u`, the product is `(u x / u y) * u y = u x`.
  let M : N.toScheme.Opens := q ⁻¹ᵁ u.domain
  have hM : M ≤ N.ι ⁻¹ᵁ W := fun z hz ↦ ⟨hz, hN' z.property⟩
  let c : Over.mk (M.ι ≫ q ≫ sX) ⟶ Over.mk (q ≫ sX) := Over.homMk M.ι
  let m : Over.mk (M.ι ≫ q ≫ sX) ⟶ Over.mk (W.ι ≫ p ≫ sX) :=
    Over.homMk (N.ι.resLE W M hM) (by simp [q])
  have hce : c ≫ e = m ≫ divHom sX u := by
    ext : 1
    have hE : (pullback sX sX).homOfLE hWE ≫ E.hom = (divHom sX u).left :=
      (divPartialMap sX u).homOfLE_comp_toPartialMapOver_hom (p ≫ sX) G.hom rfl hWE
    have hcm : M.ι ≫ (pullback sX sX).homOfLE hNE =
        N.ι.resLE W M hM ≫ (pullback sX sX).homOfLE hWE := by
      simp [← cancel_mono E.domain.ι]
    simp only [Over.comp_left, Over.homMk_left, c, e, m, ← hE, reassoc_of% hcm]
  have hcb : c ≫ b = m ≫ sndHom sX u := by
    ext : 1
    have hcm : M.ι ≫ r.resLE u.domain N hN' =
        N.ι.resLE W M hM ≫ r.resLE u.domain W inf_le_right := by
      simp [← cancel_mono u.domain.ι]
    simp only [Over.comp_left, Over.homMk_left, c, b, m, sndHom, reassoc_of% hcm]
    simp only [r, W]
  have hw : c ≫ (e * b) = m ≫ fstHom sX u := by
    rw [MonObj.comp_mul, hce, hcb, divHom, GrpObj.comp_div, div_mul_cancel]
  have hm : N.ι.resLE W M hM ≫ p.resLE u.domain W inf_le_left = q ∣_ u.domain := by
    simp only [← cancel_mono u.domain.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι_assoc, morphismRestrict_ι, q, M]
  refine ⟨(e * b).left, Over.w (e * b), ?_⟩
  have hwl := congr($(hw).left)
  simp only [Over.comp_left, Over.homMk_left, c, m, fstHom] at hwl
  rw [hwl, reassoc_of% hm]

/-- **Weil's theorem on rational maps into group schemes**, for partial maps. Let `X` be a smooth
`S`-scheme which is locally Noetherian and normal, and `G` a group scheme separated and locally of
finite type over `S`. An `S`-partial map `u` from `X` to `G` whose domain is dense in every fibre of
`X` and contains every point of `X` of codimension at most one extends uniquely to an `S`-morphism
`X ⟶ G`. This generalizes Bosch–Lütkebohmert–Raynaud, *Néron Models*, §4.4, Theorem 1, where `S` is
normal. -/
theorem PartialMap.existsUnique_hom_of_grpObj [IsLocallyNoetherian X] [IsNormalScheme X]
    [IsSeparated G.hom] [LocallyOfFiniteType G.hom] (sX : X ⟶ S) [Smooth sX]
    (u : X.PartialMap G.left) [u.IsOver sX G.hom]
    (hfib : ∀ s : S, Dense (sX.fiberι s ⁻¹' (u.domain : Set X)))
    (h : ∀ y : X, Order.coheight y ≤ 1 → y ∈ u.domain) :
    ∃! g : X ⟶ G.left, g ≫ G.hom = sX ∧ u.domain.ι ≫ g = u.hom := by
  have : IsNormalScheme (pullback sX sX) := .of_smooth (pullback.fst sX sX)
  let N : (pullback sX sX).Opens :=
    (divPartialMap sX u).toRationalMap.domainOver (pullback.fst sX sX ≫ sX) G.hom ⊓
      pullback.snd sX sX ⁻¹ᵁ u.domain
  have : Surjective (N.ι ≫ pullback.fst sX sX) := ⟨fun x ↦ by
    obtain ⟨z, hz, hzx, hzU⟩ := sX.exists_mem_of_diagonal_mem (hfib (sX x))
      (diagonal_mem_domainOver_divPartialMap sX u h x)
    exact ⟨⟨z, hz, hzU⟩, hzx⟩⟩
  obtain ⟨w, hw, hwu⟩ := exists_hom_eq_fst_comp sX u (N := N) inf_le_left inf_le_right
  obtain ⟨g, hg, hgu, -⟩ := u.exists_hom_of_smooth_of_surjective sX G.hom _ w hw hwu
  have : IsDominant u.domain.ι := Opens.isDominant_ι u.dense_domain
  exact ⟨g, ⟨hg, hgu⟩, fun g' ⟨hg', hgu'⟩ ↦ ext_of_isDominant_of_isSeparated G.hom
    (hg'.trans hg.symm) u.domain.ι (hgu'.trans hgu.symm)⟩

/-- **Weil's theorem on rational maps into group schemes.** Let `X` be a smooth `S`-scheme which is
locally Noetherian and normal, and `G` a group scheme separated and locally of finite type over `S`.
If the domain of definition of an `S`-rational map `f : X ⤏ G` is dense in every fibre of `X` and
contains every point of `X` of codimension at most one, then `f` is defined everywhere. This
generalizes Bosch–Lütkebohmert–Raynaud, *Néron Models*, §4.4, Theorem 1, where `S` is normal. -/
theorem RationalMap.domainOver_eq_top_of_grpObj [IsLocallyNoetherian X] [IsNormalScheme X]
    [IsSeparated G.hom] [LocallyOfFiniteType G.hom] (sX : X ⟶ S) [Smooth sX]
    (f : X ⤏ G.left) [f.IsOver sX G.hom]
    (hfib : ∀ s : S, Dense (sX.fiberι s ⁻¹' (f.domainOver sX G.hom : Set X)))
    (h : ∀ y : X, Order.coheight y ≤ 1 → y ∈ f.domainOver sX G.hom) :
    f.domainOver sX G.hom = ⊤ := by
  let u := f.toPartialMapOver sX G.hom
  obtain ⟨g, ⟨hg, hgu⟩, -⟩ := u.existsUnique_hom_of_grpObj sX
    (by simpa only [u, RationalMap.toPartialMapOver_domain] using hfib)
    (by simpa only [u, RationalMap.toPartialMapOver_domain] using h)
  have hgf : g.toRationalMap = f := by
    rw [← f.toRationalMap_toPartialMapOver sX G.hom]
    exact PartialMap.toRationalMap_eq_iff.mpr
      ⟨u.domain, u.dense_domain, le_top, le_rfl, by simpa using hgu⟩
  exact hgf ▸ g.domainOver_toRationalMap hg

end AlgebraicGeometry.Scheme
