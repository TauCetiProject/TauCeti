/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Coordinates
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.Algebra.TrivSqZeroExt.Basic

/-!
# Infinitesimal points of a group scheme and their coordinates

Let `G` be a group scheme over `S`, `ψ : C ⟶ C'` a ring homomorphism and `t` a `C`-valued point of
`S`. A `C`-valued point of `G` over `t` is *infinitesimal for `ψ`* if its image in the group of
`C'`-valued points is the unit; these points form a subgroup. For regular functions `z i` on an
open `U` of `G`, the *coordinates relative to the unit* of a point `y` are the differences
`z i (y) - z i (1)` of the values of the `z i` at `y` and at the unit point.

When `ψ` is surjective with kernel of square zero, the `z i` are étale coordinates on `U` and the
unit point lies in `U`, the coordinates relative to the unit identify the infinitesimal points with
the vectors with entries in the kernel of `ψ`: this is the first step towards the Lie algebra of
`G` read on points with values in square-zero extensions.

## Main definitions

* `TauCeti.GroupScheme.infinitesimalPoints`: the subgroup of the `C`-valued points of `G` over `t`
  whose image under `ψ : C ⟶ C'` is the unit.
* `TauCeti.GroupScheme.unitCoordinates`: the coordinates `z i (y) - z i (1)` of a point `y`
  relative to the unit point.

## Main results

* `TauCeti.GroupScheme.comp_mem_infinitesimalPoints`,
  `TauCeti.GroupScheme.unitCoordinates_comp`: infinitesimal points and their coordinates
  relative to the unit are compatible with change of rings.
* `TauCeti.GroupScheme.preimage_one_left_eq_top_of_hom`: if the unit point over `Y` factors
  through an open, so does the unit point over every `X` mapping to `Y`.
* `TauCeti.GroupScheme.infinitesimalPoints_le_comap`: a homomorphism of group schemes maps
  infinitesimal points to infinitesimal points.
* `TauCeti.GroupScheme.unitCoordinates_mem_ker`: the coordinates relative to the unit of an
  infinitesimal point lie in the kernel of `ψ`, when the point and the unit point lie in the domain
  of the functions.
* `TauCeti.GroupScheme.existsUnique_mem_infinitesimalPoints_unitCoordinates_eq`: for étale
  coordinates around the unit point and `ψ` surjective with kernel of square zero, every vector
  with entries in the kernel of `ψ` is the vector of coordinates relative to the unit of exactly
  one infinitesimal point.
* `TauCeti.GroupScheme.exists_unitCoordinates_mul_comp_eq`: **linearization.** For étale
  coordinates `z` around the unit point over `s : Spec B ⟶ S` and an endomorphism `f` of `G`, the
  coordinates of `f (y * x)` are linear forms over `B` in those of `y` and `x`, for all points
  `y`, `x` infinitesimal for a surjection with square-zero kernel. The proof pulls `y` and `x`
  back from two universal infinitesimal points over `B ⊕ B ^ (n ⊕ n)`.

## References

* Compare `New.IsInfinitesimal`, `New.tangentCoords` and
  `New.IsEtaleChart.existsUnique_tangentCoords_eq`
  (`Lib/Shimura/AbelianScheme/TangentCoordinates`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for infinitesimal points of a group scheme and their
  coordinates.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : Over S) {C C' : CommRingCat.{u}}

section Group

variable [GrpObj G]

/-- The *infinitesimal points* of a group scheme `G` over `S` for a ring homomorphism
`ψ : C ⟶ C'`: the subgroup of the `C`-valued points of `G` over `t : Spec C ⟶ S` whose image in
the group of `C'`-valued points is the unit. -/
noncomputable def infinitesimalPoints (ψ : C ⟶ C') (t : Spec C ⟶ S) :
    Subgroup (Over.mk t ⟶ G) :=
  ((yonedaMonObj G).map
    (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t).op).hom.ker

variable {G} {ψ : C ⟶ C'} {t : Spec C ⟶ S}

/-- A point is infinitesimal for `ψ` exactly when its restriction along `Spec.map ψ`, as a point
over `Spec.map ψ ≫ t`, is the unit. -/
theorem mem_infinitesimalPoints_iff {y : Over.mk t ⟶ G} :
    y ∈ infinitesimalPoints G ψ t ↔
      (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t) ≫ y = 1 :=
  Iff.rfl

/-- A point is infinitesimal for `ψ` exactly when its restriction along `Spec.map ψ` is the
restriction of the unit point. -/
theorem mem_infinitesimalPoints_iff_left {y : Over.mk t ⟶ G} :
    y ∈ infinitesimalPoints G ψ t ↔
      Spec.map ψ ≫ y.left = Spec.map ψ ≫ (1 : Over.mk t ⟶ G).left := by
  rw [mem_infinitesimalPoints_iff, ← MonObj.comp_one
    (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t)]
  exact ⟨fun h ↦ congr(($h).left), fun h ↦ Over.OverMorphism.ext h⟩

/-- The quotient of two points is infinitesimal for `ψ` exactly when the two points have the same
restriction along `Spec.map ψ`. -/
theorem div_mem_infinitesimalPoints_iff {y z : Over.mk t ⟶ G} :
    y / z ∈ infinitesimalPoints G ψ t ↔
      (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t) ≫ y =
        (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t) ≫ z := by
  rw [mem_infinitesimalPoints_iff, GrpObj.comp_div, div_eq_one]

end Group

variable {G} {ψ : C ⟶ C'} {t : Spec C ⟶ S}

section Unit

variable [MonObj G]

/-- If the unit point over `Y` factors through an open `U` of `G`, so does the unit point over
every `X` with a morphism `q : X ⟶ Y` over `S`. -/
theorem preimage_one_left_eq_top_of_hom {X Y : Over S} (q : X ⟶ Y) {U : G.left.Opens}
    (h : (1 : Y ⟶ G).left ⁻¹ᵁ U = ⊤) : (1 : X ⟶ G).left ⁻¹ᵁ U = ⊤ := by
  rw [← q.left_comp_one_left, Scheme.Hom.comp_preimage, h, Scheme.Hom.preimage_top]

end Unit

section Change

variable [GrpObj G]

/-- **Change of rings for infinitesimal points.** Let `y` be infinitesimal for `ψ : C ⟶ C'` and
`q` a morphism over `S` induced by a ring homomorphism `χ : C ⟶ D`. If `ψ' : D ⟶ E` and
`κ : C' ⟶ E` satisfy `χ ≫ ψ' = ψ ≫ κ`, the restriction `q ≫ y` is infinitesimal for `ψ'`. -/
theorem comp_mem_infinitesimalPoints {y : Over.mk t ⟶ G} (hy : y ∈ infinitesimalPoints G ψ t)
    {D E : CommRingCat.{u}} {t' : Spec D ⟶ S} {χ : C ⟶ D} (q : Over.mk t' ⟶ Over.mk t)
    (hq : q.left = Spec.map χ) {ψ' : D ⟶ E} (κ : C' ⟶ E) (h : χ ≫ ψ' = ψ ≫ κ) :
    q ≫ y ∈ infinitesimalPoints G ψ' t' := by
  have hsq : Spec.map ψ' ≫ q.left = Spec.map κ ≫ Spec.map ψ := by
    rw [hq, ← Spec.map_comp, h, Spec.map_comp]
  rw [mem_infinitesimalPoints_iff_left] at hy ⊢
  rw [Over.comp_left, ← q.left_comp_one_left, reassoc_of% hsq, reassoc_of% hsq, hy]

/-- A homomorphism `f` of group schemes maps the points infinitesimal for `ψ` to points
infinitesimal for `ψ`. -/
theorem infinitesimalPoints_le_comap {H : Over S} [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    infinitesimalPoints G ψ t ≤ (infinitesimalPoints H ψ t).comap (IsMonHom.monoidHom f _) := by
  intro y hy
  rw [Subgroup.mem_comap, IsMonHom.monoidHom_apply, mem_infinitesimalPoints_iff]
  rw [mem_infinitesimalPoints_iff] at hy
  rw [← Category.assoc, hy, MonObj.one_comp]

end Change

section Coordinates

variable {n : Type*} {U : G.left.Opens}

section Monoid

variable [MonObj G]

/-- The *coordinates relative to the unit* of a ring-valued point `y` of a group scheme `G`, for
regular functions `z i` on an open `U` of `G`: the differences of the values of the `z i` at `y`
and at the unit point. -/
noncomputable def unitCoordinates (z : n → Γ(G.left, U)) (y : Over.mk t ⟶ G) : n → C :=
  fun i ↦ Scheme.Hom.sectionValue (R := C) y.left (z i) -
    Scheme.Hom.sectionValue (R := C) (1 : Over.mk t ⟶ G).left (z i)

/-- The `i`-th coordinate relative to the unit of a point `y` is the difference of the values of
`z i` at `y` and at the unit point. -/
theorem unitCoordinates_apply (z : n → Γ(G.left, U)) (y : Over.mk t ⟶ G) (i : n) :
    unitCoordinates z y i = Scheme.Hom.sectionValue (R := C) y.left (z i) -
      Scheme.Hom.sectionValue (R := C) (1 : Over.mk t ⟶ G).left (z i) :=
  (rfl)

/-- The coordinates relative to the unit of the unit point are `0`. -/
@[simp]
theorem unitCoordinates_one (z : n → Γ(G.left, U)) :
    unitCoordinates z (1 : Over.mk t ⟶ G) = 0 :=
  funext fun i ↦ by rw [unitCoordinates_apply, sub_self, Pi.zero_apply]

/-- **Change of rings for coordinates relative to the unit.** For a morphism `q` over `S` induced
by a ring homomorphism `χ : C ⟶ D`, the coordinates relative to the unit of the restriction
`q ≫ y` are the images under `χ` of those of `y`, when `y` and the unit point factor through the
domain of the functions. -/
theorem unitCoordinates_comp (z : n → Γ(G.left, U)) {y : Over.mk t ⟶ G}
    (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) (hyU : y.left ⁻¹ᵁ U = ⊤)
    {D : CommRingCat.{u}} {t' : Spec D ⟶ S} {χ : C ⟶ D} (q : Over.mk t' ⟶ Over.mk t)
    (hq : q.left = Spec.map χ) :
    unitCoordinates z (q ≫ y) = χ ∘ unitCoordinates z y := by
  funext i
  simp only [unitCoordinates_apply, Function.comp_apply, map_sub, Over.comp_left,
    ← q.left_comp_one_left, hq, Scheme.Hom.sectionValue_specMap_comp _ χ hU,
    Scheme.Hom.sectionValue_specMap_comp _ χ hyU]

end Monoid

variable [GrpObj G]

/-- If `Spec.map ψ` is surjective on points, for instance if `ψ` is surjective with nilpotent
kernel, and the unit point factors through an open `U`, then so does every point that is
infinitesimal for `ψ`. -/
theorem preimage_left_eq_top_of_mem_infinitesimalPoints [Surjective (Spec.map ψ)]
    (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) {y : Over.mk t ⟶ G}
    (hy : y ∈ infinitesimalPoints G ψ t) : y.left ⁻¹ᵁ U = ⊤ := by
  refine Scheme.Hom.preimage_eq_top_of_comp_of_surjective (Spec.map ψ) y.left ?_
  rw [mem_infinitesimalPoints_iff_left.1 hy, Scheme.Hom.comp_preimage, hU,
    Scheme.Hom.preimage_top]

/-- The coordinates relative to the unit of a point that is infinitesimal for `ψ` lie in the
kernel of `ψ`, when the point and the unit point factor through the domain of the functions. -/
theorem unitCoordinates_mem_ker (z : n → Γ(G.left, U))
    (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) {y : Over.mk t ⟶ G} (hyU : y.left ⁻¹ᵁ U = ⊤)
    (hy : y ∈ infinitesimalPoints G ψ t) (i : n) :
    unitCoordinates z y i ∈ RingHom.ker ψ.hom := by
  rw [RingHom.mem_ker, unitCoordinates_apply, map_sub, sub_eq_zero]
  rw [← Scheme.Hom.sectionValue_specMap_comp _ ψ hyU,
    ← Scheme.Hom.sectionValue_specMap_comp _ ψ hU, mem_infinitesimalPoints_iff_left.1 hy]

end Coordinates

/-- For étale coordinates `z` on an open `U` of a group scheme `G` through which the unit point
factors, and a surjective ring homomorphism `ψ : C ⟶ C'` whose kernel has square zero, every vector
with entries in the kernel of `ψ` is the vector of coordinates relative to the unit of exactly one
point that is infinitesimal for `ψ`. -/
theorem existsUnique_mem_infinitesimalPoints_unitCoordinates_eq [GrpObj G] {n : Type u}
    {U : G.left.Opens} {z : n → Γ(G.left, U)} (hz : G.hom.IsEtaleCoordinates U z)
    (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.hom ^ 2 = ⊥)
    (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) (v : n → C)
    (hv : ∀ i, v i ∈ RingHom.ker ψ.hom) :
    ∃! y : Over.mk t ⟶ G, y ∈ infinitesimalPoints G ψ t ∧ unitCoordinates z y = v := by
  set e : Over.mk t ⟶ G := 1
  obtain ⟨y, ⟨h₁, h₂, h₃⟩, hu⟩ := hz.existsUnique_lift ψ hψ hker (Spec.map ψ ≫ e.left) t
    (by simp) (by rw [Scheme.Hom.comp_preimage, hU, Scheme.Hom.preimage_top])
    (fun i ↦ Scheme.Hom.sectionValue (R := C) e.left (z i) + v i) fun i ↦ by
      rw [Scheme.Hom.sectionValue_specMap_comp (x := e.left) ψ hU, map_add,
        RingHom.mem_ker.1 (hv i), add_zero]
  refine ⟨Over.homMk y h₂, ⟨mem_infinitesimalPoints_iff_left.2 h₁, funext fun i ↦ ?_⟩,
    fun y' ⟨hy', hv'⟩ ↦ Over.OverMorphism.ext (hu y'.left ⟨mem_infinitesimalPoints_iff_left.1 hy',
      Over.w y', fun i ↦ ?_⟩)⟩
  · simp [unitCoordinates_apply, h₃, e]
  · rw [← hv']
    simp [unitCoordinates_apply, e]

/-! ### Linearization on infinitesimal points -/

section Linearization

variable [GrpObj G] {n : Type u} [Fintype n] {B : CommRingCat.{u}}

/-- Sending the basis vectors of `B ^ (n ⊕ n)` to elements `L j` of the square-zero kernel of
`ψ` defines a ring homomorphism `χ` from `B ⊕ B ^ (n ⊕ n)` to `C`, extending `φ : B ⟶ C`. -/
private lemma exists_trivSqZeroExt_hom (φ : B ⟶ C) (ψ : C ⟶ C')
    (hker : RingHom.ker ψ.hom ^ 2 = ⊥) (L : n ⊕ n → C) (hL : ∀ j, L j ∈ RingHom.ker ψ.hom) :
    ∃ χ : CommRingCat.of (TrivSqZeroExt B (n ⊕ n → B)) ⟶ C,
      CommRingCat.ofHom (TrivSqZeroExt.inlHom B (n ⊕ n → B)) ≫ χ = φ ∧
      χ ≫ ψ = CommRingCat.ofHom (TrivSqZeroExt.fstHom B B (n ⊕ n → B) :
        TrivSqZeroExt B (n ⊕ n → B) →+* B) ≫ φ ≫ ψ ∧
      ∀ e, χ e = φ e.fst + ∑ j, φ (e.snd j) * L j := by
  have hLL (i j : n ⊕ n) : L i * L j = 0 := by
    have : L i * L j ∈ RingHom.ker ψ.hom ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul (hL i) (hL j)
    simpa [hker] using this
  have hψL (j : n ⊕ n) : ψ (L j) = 0 := RingHom.mem_ker.1 (hL j)
  refine ⟨CommRingCat.ofHom (TrivSqZeroExt.liftOfMulEqZero φ.hom L hLL), ?_, ?_,
    TrivSqZeroExt.liftOfMulEqZero_apply φ.hom L hLL⟩
  · ext b
    simp
  · ext e
    simp [TrivSqZeroExt.liftOfMulEqZero_apply, hψL]

/-- **Pull-back from the universal points.** Let `Y k` be points of `G` over
`Spec (B ⊕ B ^ (n ⊕ n)) ⟶ Spec B ⟶ S`, infinitesimal for the projection to `B`, whose
coordinates relative to the unit are the basis vectors `k i`. For points `y`, `x` over
`Spec.map φ ≫ s`, infinitesimal for a surjective `ψ` with kernel of square zero, there is a ring
homomorphism `χ` sending the basis vectors to the coordinates of `y` and `x` and a morphism `q`
over `S` with `q.left = Spec.map χ` that pulls `Y Sum.inl` and `Y Sum.inr` back to `y` and `x`. -/
private lemma exists_comp_eq_of_universal [DecidableEq n] {s : Spec B ⟶ S} {U : G.left.Opens}
    {z : n → Γ(G.left, U)} (hz : G.hom.IsEtaleCoordinates U z)
    (hU : ∀ ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C), (1 : Over.mk (Spec.map φ ≫ s) ⟶ G).left ⁻¹ᵁ U = ⊤)
    {Y : (n → n ⊕ n) →
      (Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B (n ⊕ n → B))) ≫ s) ⟶ G)}
    (hY : ∀ k, Y k ∈ infinitesimalPoints G (CommRingCat.ofHom (TrivSqZeroExt.fstHom B B
      (n ⊕ n → B) : TrivSqZeroExt B (n ⊕ n → B) →+* B)) _)
    (hYz : ∀ k, unitCoordinates z (Y k) = fun i ↦ TrivSqZeroExt.inr (Pi.single (k i) 1))
    (φ : B ⟶ C) (hψ : Function.Surjective ψ) (hψker : RingHom.ker ψ.hom ^ 2 = ⊥)
    {y x : Over.mk (Spec.map φ ≫ s) ⟶ G} (hy : y ∈ infinitesimalPoints G ψ _)
    (hx : x ∈ infinitesimalPoints G ψ _) :
    ∃ χ : CommRingCat.of (TrivSqZeroExt B (n ⊕ n → B)) ⟶ C,
      (∀ e, χ e = φ e.fst +
        ∑ j, φ (e.snd j) * Sum.elim (unitCoordinates z y) (unitCoordinates z x) j) ∧
      ∃ q : Over.mk (Spec.map φ ≫ s) ⟶
          Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B (n ⊕ n → B))) ≫ s),
        q.left = Spec.map χ ∧ q ≫ Y Sum.inl = y ∧ q ≫ Y Sum.inr = x := by
  have := TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hψ hψker
  have hker {w : Over.mk (Spec.map φ ≫ s) ⟶ G} (hw : w ∈ infinitesimalPoints G ψ _) (i : n) :=
    unitCoordinates_mem_ker z (hU φ) (preimage_left_eq_top_of_mem_infinitesimalPoints (hU φ) hw)
      hw i
  obtain ⟨χ, hχε, hχπ, hχ⟩ := exists_trivSqZeroExt_hom φ ψ hψker
    (Sum.elim (unitCoordinates z y) (unitCoordinates z x)) fun j ↦ by
      cases j with
      | inl i => exact hker hy i
      | inr i => exact hker hx i
  let q : Over.mk (Spec.map φ ≫ s) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B (n ⊕ n → B))) ≫ s) :=
    Over.homMk (Spec.map χ) (by dsimp only [Over.mk_hom]; rw [← hχε, Spec.map_comp_assoc])
  -- Coordinates determine infinitesimal points, so `q` pulls the universal points back.
  have hpull (k : n → n ⊕ n) {w : Over.mk (Spec.map φ ≫ s) ⟶ G}
      (hw : w ∈ infinitesimalPoints G ψ _)
      (hwk : unitCoordinates z w = Sum.elim (unitCoordinates z y) (unitCoordinates z x) ∘ k) :
      q ≫ Y k = w := by
    refine (existsUnique_mem_infinitesimalPoints_unitCoordinates_eq hz hψ hψker (hU φ) _
      (hker hw)).unique ⟨comp_mem_infinitesimalPoints (hY k) q rfl (φ ≫ ψ) hχπ, ?_⟩ ⟨hw, rfl⟩
    rw [unitCoordinates_comp z (hU _)
      (preimage_left_eq_top_of_mem_infinitesimalPoints (hU _) (hY k)) q rfl, hYz, hwk]
    funext i
    simp [hχ, Pi.single_apply]
  exact ⟨χ, hχ, q, rfl, hpull Sum.inl hy rfl, hpull Sum.inr hx rfl⟩

/-- **Linearization on infinitesimal points.** Let `z` be étale coordinates on an open `U` of a
group scheme `G` through which the unit point over `s : Spec B ⟶ S` factors, and `f` an
endomorphism of `G`. There are elements `b i j` of `B` such that for every `φ : B ⟶ C`, every
surjective `ψ : C ⟶ C'` with kernel of square zero and points `y`, `x` over `Spec.map φ ≫ s`
infinitesimal for `ψ`, the coordinates relative to the unit of `f (y * x)` are the linear forms
`∑ j, φ (b i j) * L j` in the coordinates `L` of `y` and `x`. -/
theorem exists_unitCoordinates_mul_comp_eq {s : Spec B ⟶ S} {U : G.left.Opens}
    {z : n → Γ(G.left, U)} (hz : G.hom.IsEtaleCoordinates U z)
    (h₁ : (1 : Over.mk s ⟶ G).left ⁻¹ᵁ U = ⊤) (f : G ⟶ G) [IsMonHom f] :
    ∃ b : n → n ⊕ n → B, ∀ ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C'),
      Function.Surjective ψ → RingHom.ker ψ.hom ^ 2 = ⊥ →
      ∀ y ∈ infinitesimalPoints G ψ (Spec.map φ ≫ s),
        ∀ x ∈ infinitesimalPoints G ψ (Spec.map φ ≫ s),
          unitCoordinates z ((y * x) ≫ f) =
            fun i ↦ ∑ j, φ (b i j) * Sum.elim (unitCoordinates z y) (unitCoordinates z x) j := by
  classical
  have hU ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C) := preimage_one_left_eq_top_of_hom
    (Over.homMk (U := Over.mk (Spec.map φ ≫ s)) (V := Over.mk s) (Spec.map φ) rfl) h₁
  let ε := CommRingCat.ofHom (TrivSqZeroExt.inlHom B (n ⊕ n → B))
  let π := CommRingCat.ofHom
    (TrivSqZeroExt.fstHom B B (n ⊕ n → B) : TrivSqZeroExt B (n ⊕ n → B) →+* B)
  have hπ : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hπker : RingHom.ker π.hom ^ 2 = ⊥ := by
    rw [CommRingCat.hom_ofHom]; exact TrivSqZeroExt.kerIdeal_sq B _
  -- The universal infinitesimal points, whose coordinates are basis vectors of `B ^ (n ⊕ n)`.
  have hex (k : n → n ⊕ n) : ∃ Y : Over.mk (Spec.map ε ≫ s) ⟶ G,
      Y ∈ infinitesimalPoints G π (Spec.map ε ≫ s) ∧
        unitCoordinates z Y = fun i ↦ TrivSqZeroExt.inr (Pi.single (k i) 1) :=
    (existsUnique_mem_infinitesimalPoints_unitCoordinates_eq hz hπ hπker (hU ε) _
      fun i ↦ by simp [π, RingHom.mem_ker]).exists
  choose Y hY hYz using hex
  have hW : (Y Sum.inl * Y Sum.inr) ≫ f ∈ infinitesimalPoints G π _ := by
    simpa only [Subgroup.mem_comap, IsMonHom.monoidHom_apply] using
      infinitesimalPoints_le_comap f ((infinitesimalPoints G π _).mul_mem (hY _) (hY _))
  have hWU := preimage_left_eq_top_of_mem_infinitesimalPoints (hU ε) hW
  refine ⟨fun i ↦ (unitCoordinates z ((Y Sum.inl * Y Sum.inr) ≫ f) i).snd,
    fun C C' φ ψ hψ hψker y hy x hx ↦ ?_⟩
  obtain ⟨χ, hχ, q, hq, rfl, rfl⟩ :=
    exists_comp_eq_of_universal hz hU hY hYz φ hψ hψker hy hx
  rw [← MonObj.comp_mul, Category.assoc, unitCoordinates_comp z (hU ε) hWU q hq]
  funext i
  have hfst : (unitCoordinates z ((Y Sum.inl * Y Sum.inr) ≫ f) i).fst = 0 :=
    RingHom.mem_ker.1 (unitCoordinates_mem_ker z (hU ε) hWU hW i)
  simp [hχ, hfst]

end Linearization

end TauCeti.GroupScheme
