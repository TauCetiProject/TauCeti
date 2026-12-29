/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.DeriveFintype
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Point
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Flags: an ample-curve configuration with two axes and marks

A *flag* on a scheme `X` consists of line bundles `H_x` and `H`, a section `x` of `H_x` and
sections `y`, `w` of `H` without common zero, and *marks* `m_{b,i}` for `b ∈ {Y, W}` and
`i ∈ ℕ`: sections of `H ⊗ H_x⁻¹` over the open subscheme `U_z` where `z = y + w` generates `H`.
The *axes* are `a_Y = y` and `a_W = w`. Later, on a projective surface, the curve `D = {x = 0}`
is ample and the axes cut out `2d` marked points of `D`, `d` on each axis, which the marks
separate.

The *thickenings* `D_m = {x^m = 0}` are the closed subschemes cut out by the `m`-th powers of the
ideal sheaf of the zero scheme of `x`. They increase with `m`, and for `m ≥ 1` they all have the
underlying space of `D = D_1`. Inside `D_m` the closed subscheme `K_{b,m,n}` is cut out by
`a_b^n`.

## Main definitions

* `TauCeti.AlgebraicGeometry.BoardFlag`: a flag on a scheme.
* `TauCeti.AlgebraicGeometry.BoardFlag.Mark`: the index set `{Y, W} × {0, …, d - 1}` of the
  `2d` marks in degree `d`.
* `TauCeti.AlgebraicGeometry.BoardFlag.thickeningIdeal`, `BoardFlag.thickening` and
  `BoardFlag.thickeningι`: the ideal sheaf of `D_m`, the scheme `D_m` and its closed immersion
  `ι_m : D_m ⟶ X`.
* `TauCeti.AlgebraicGeometry.BoardFlag.thickeningInclusion`: the closed immersion `D_m ⟶ D_n`
  for `m ≤ n`.
* `TauCeti.AlgebraicGeometry.BoardFlag.axisIdeal`: the ideal sheaf of `K_{b,m,n} ⊆ D_m`.
* `TauCeti.AlgebraicGeometry.BoardFlag.pullback`: the pull-back of a flag along a morphism.
* `TauCeti.AlgebraicGeometry.BoardFlag.axisMap`: the morphism `[y : w] : D_m ⟶ ℙ¹`.
* `TauCeti.AlgebraicGeometry.BoardFlag.coordinate`: the coordinate flag `(x, y, w)` on the
  projective plane, with `H_x = H = 𝒪(1)`.

## Main results

* `BoardFlag.range_thickeningι`: for `m ≥ 1`, the underlying set of `D_m` is the zero set of
  `x`.
* `BoardFlag.sup_nonvanishingLocus_pullback_thickeningι`: `y` and `w` generate `H` on every
  `D_m`.
* `BoardFlag.surjective_thickeningInclusion`: for `1 ≤ m ≤ n` the closed immersion
  `D_m ⟶ D_n` is surjective.
* `BoardFlag.thickeningIdeal_pullback` and `BoardFlag.isPullback_thickeningι_pullback`: the
  thickenings of a pulled-back flag are the pull-backs of the thickenings.
* `BoardFlag.sup_nonvanishingLocus_coordinate_ne_top`: the triple `(X₀, X₁, X₁)` on the
  projective plane has the common zero `(0 : 0 : 1)`, so the condition of no common zero is not
  automatic.

## References

* The configuration replaces the cross of two curves in OpenAI, *The Tate conjecture for divisors
  in positive characteristic* (OpenAI Math Release preprint, December 2026), Definition 3.5.
* A formal counterpart, with line bundles presented by families of germs, is `BFlag` in
  `SurfaceFlags/Basic.lean` of the OpenAI formal library accompanying that preprint (repository
  openai/math, folder `lean/OAI/AlgebraicGeometry/FunctionFieldBSD`, commit 25d68c0).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

/-- The two axes of a flag: `Y`, along the section `y`, and `W`, along the section `w`. -/
inductive BoardFlag.Axis
  /-- The axis of the section `y`. -/
  | Y
  /-- The axis of the section `w`. -/
  | W
  deriving DecidableEq, Fintype

/-- A **flag** on a scheme `X`: line bundles `H_x` and `H`, a section `x` of `H_x` and sections
`y`, `w` of `H` without common zero, and, for each axis `b` and `i ∈ ℕ`, a *mark* `m_{b,i}`, a
section of `H ⊗ H_x⁻¹` over the open subscheme `U_z` on which `z = y + w` generates `H`. -/
structure BoardFlag (X : Scheme.{u}) where
  /-- The line bundle `H_x` of which `x` is a section. -/
  Hx : InvertibleSheaf X
  /-- The line bundle `H` of which `y` and `w` are sections. -/
  H : InvertibleSheaf X
  /-- The section `x` of `H_x`, whose zero scheme is the curve `D`. -/
  x : Γ(Hx.obj, ⊤)
  /-- The section `y` of `H`, the axis `a_Y`. -/
  y : Γ(H.obj, ⊤)
  /-- The section `w` of `H`, the axis `a_W`. -/
  w : Γ(H.obj, ⊤)
  /-- The sections `x`, `y` and `w` have no common zero. -/
  sup_nonvanishingLocus_eq_top :
    Hx.obj.nonvanishingLocus x ⊔ H.obj.nonvanishingLocus y ⊔ H.obj.nonvanishingLocus w = ⊤
  /-- The marks `m_{b,i}`: sections of `H ⊗ H_x⁻¹` over the locus where `y + w` generates `H`. -/
  mark : BoardFlag.Axis → ℕ →
    Γ((InvertibleSheaf.tensorProduct H Hx.dual).obj, H.obj.nonvanishingLocus (y + w))

namespace BoardFlag

/-- A flag has two axes. -/
@[simp]
theorem card_axis : Fintype.card Axis = 2 :=
  rfl

/-- The index set `Mark_d = {Y, W} × {0, …, d - 1}` of the marks in degree `d`. -/
abbrev Mark (d : ℕ) : Type :=
  Axis × Fin d

/-- There are `2d` marks in degree `d`. -/
theorem card_mark (d : ℕ) : Fintype.card (Mark d) = 2 * d := by
  simp [Mark]

variable {X Y : Scheme.{u}} (F : BoardFlag X)

/-- The section `z = y + w` of `H`; the marks are defined where it generates `H`. -/
abbrev z : Γ(F.H.obj, ⊤) :=
  F.y + F.w

/-- The axes `a_Y = y` and `a_W = w`. -/
def axis : Axis → Γ(F.H.obj, ⊤)
  | .Y => F.y
  | .W => F.w

@[simp]
theorem axis_Y : F.axis .Y = F.y :=
  (rfl)

@[simp]
theorem axis_W : F.axis .W = F.w :=
  (rfl)

/-- The axes generate `H` exactly on the union of their nonvanishing loci. -/
theorem iSup_nonvanishingLocus_axis :
    ⨆ b, F.H.obj.nonvanishingLocus (F.axis b) =
      F.H.obj.nonvanishingLocus F.y ⊔ F.H.obj.nonvanishingLocus F.w :=
  le_antisymm (iSup_le (by rintro (_ | _) <;> simp))
    (sup_le (le_iSup_of_le .Y le_rfl) (le_iSup_of_le .W le_rfl))

/-- The axes generate `H` at every zero of `x`. -/
theorem support_subset_sup_nonvanishingLocus :
    ((F.Hx.zeroIdealSheaf F.x).support : Set X) ⊆
      ↑(F.H.obj.nonvanishingLocus F.y ⊔ F.H.obj.nonvanishingLocus F.w) := by
  intro p hp
  have hx : p ∉ F.Hx.obj.nonvanishingLocus F.x := fun h ↦
    (F.Hx.notMem_support_zeroIdealSheaf_iff F.x p).mpr h hp
  have htop : p ∈ F.Hx.obj.nonvanishingLocus F.x ⊔ F.H.obj.nonvanishingLocus F.y ⊔
      F.H.obj.nonvanishingLocus F.w := by
    rw [F.sup_nonvanishingLocus_eq_top]
    exact Opens.mem_top p
  simp only [Opens.mem_sup] at htop
  simp only [SetLike.mem_coe, Opens.mem_sup]
  tauto

/-! ### Thickenings of the curve -/

/-- The ideal sheaf of the thickening `D_m = {x^m = 0}`: the `m`-th power of the ideal sheaf of
the zero scheme of `x`, locally generated by the `m`-th power of a local equation of `x`. -/
def thickeningIdeal (m : ℕ) : X.IdealSheafData :=
  F.Hx.zeroIdealSheaf F.x ^ m

theorem thickeningIdeal_def (m : ℕ) : F.thickeningIdeal m = F.Hx.zeroIdealSheaf F.x ^ m :=
  (rfl)

/-- The thickening `D_0` is empty: its ideal sheaf is the unit ideal. -/
@[simp]
theorem thickeningIdeal_zero : F.thickeningIdeal 0 = ⊤ :=
  pow_zero _

/-- The thickening `D_1` is the curve `D`, the zero scheme of `x`. -/
@[simp]
theorem thickeningIdeal_one : F.thickeningIdeal 1 = F.Hx.zeroIdealSheaf F.x :=
  pow_one _

/-- The thickenings increase: `D_m ⊆ D_n` for `m ≤ n`. -/
theorem thickeningIdeal_antitone : Antitone F.thickeningIdeal := fun _ _ h ↦
  pow_le_pow_right_of_le_one le_top h

/-- The thickening `D_m = {x^m = 0}` of the curve `D = {x = 0}`, as a scheme. -/
abbrev thickening (m : ℕ) : Scheme.{u} :=
  (F.thickeningIdeal m).subscheme

/-- The closed immersion `ι_m : D_m ⟶ X`. -/
abbrev thickeningι (m : ℕ) : F.thickening m ⟶ X :=
  (F.thickeningIdeal m).subschemeι

/-- The closed immersion `D_m ⟶ D_n` for `m ≤ n`. -/
def thickeningInclusion {m n : ℕ} (h : m ≤ n) : F.thickening m ⟶ F.thickening n :=
  Scheme.IdealSheafData.inclusion (F.thickeningIdeal_antitone h)

@[reassoc (attr := simp)]
theorem thickeningInclusion_thickeningι {m n : ℕ} (h : m ≤ n) :
    F.thickeningInclusion h ≫ F.thickeningι n = F.thickeningι m :=
  Scheme.IdealSheafData.inclusion_subschemeι _

instance {m n : ℕ} (h : m ≤ n) : IsClosedImmersion (F.thickeningInclusion h) :=
  have : IsClosedImmersion (F.thickeningInclusion h ≫ F.thickeningι n) := by
    rw [thickeningInclusion_thickeningι]
    infer_instance
  IsClosedImmersion.of_comp_isClosedImmersion _ (F.thickeningι n)

/-- For `m ≥ 1`, the thickening `D_m` has the support of `D`. -/
theorem support_thickeningIdeal {m : ℕ} (hm : m ≠ 0) :
    (F.thickeningIdeal m).support = (F.Hx.zeroIdealSheaf F.x).support :=
  Scheme.IdealSheafData.support_pow _ m hm

/-- Every thickening lies over the zero set of `x`. -/
theorem support_thickeningIdeal_le (m : ℕ) :
    (F.thickeningIdeal m).support ≤ (F.Hx.zeroIdealSheaf F.x).support := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Scheme.IdealSheafData.support_top]
  · exact (F.support_thickeningIdeal hm).le

/-- For `m ≥ 1`, the underlying set of `D_m` is the zero set of `x`. -/
theorem range_thickeningι {m : ℕ} (hm : m ≠ 0) :
    Set.range (F.thickeningι m) = (F.Hx.zeroIdealSheaf F.x).support := by
  rw [Scheme.IdealSheafData.range_subschemeι, F.support_thickeningIdeal hm]

/-- For `1 ≤ m ≤ n`, the closed immersion `D_m ⟶ D_n` is surjective: all thickenings have the
underlying space of `D`. -/
theorem surjective_thickeningInclusion {m n : ℕ} (hm : m ≠ 0) (h : m ≤ n) :
    Function.Surjective (F.thickeningInclusion h) := by
  intro p
  have hp : F.thickeningι n p ∈ Set.range (F.thickeningι m) := by
    rw [F.range_thickeningι hm, ← F.range_thickeningι (m := n) (by omega)]
    exact ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := hp
  refine ⟨q, (F.thickeningι n).isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, thickeningInclusion_thickeningι, hq]

/-! ### Pull-back -/

/-- The **pull-back of a flag** along a morphism `g : Y ⟶ X`: the pulled-back line bundles,
sections and marks. -/
@[expose] def pullback (g : Y ⟶ X) : BoardFlag Y where
  Hx := (InvertibleSheaf.pullback g).obj F.Hx
  H := (InvertibleSheaf.pullback g).obj F.H
  x := g.pullbackSections F.Hx.obj ⊤ F.x
  y := g.pullbackSections F.H.obj ⊤ F.y
  w := g.pullbackSections F.H.obj ⊤ F.w
  sup_nonvanishingLocus_eq_top := by
    refine (congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) (g.nonvanishingLocus_pullbackSections F.x)
      (g.nonvanishingLocus_pullbackSections F.y)) (g.nonvanishingLocus_pullbackSections F.w)).trans
      ?_
    rw [← Scheme.Hom.preimage_sup, ← Scheme.Hom.preimage_sup, F.sup_nonvanishingLocus_eq_top,
      Scheme.Hom.preimage_top]
  mark b i :=
    ((InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback g).obj F.H)
        ((InvertibleSheaf.pullback g).obj F.Hx).dual).obj.presheaf.map
      (homOfLE ((congrArg ((Scheme.Modules.pullback g).obj F.H.obj).nonvanishingLocus
        (map_add (g.pullbackSections F.H.obj ⊤) F.y F.w).symm).trans
          (g.nonvanishingLocus_pullbackSections (F.y + F.w))).le).op)
      ((InvertibleSheaf.pullbackTwistedToUnitSourceIso F.H g F.Hx).hom.app _
        (g.pullbackSections _ _ (F.mark b i)))

@[simp]
theorem pullback_Hx (g : Y ⟶ X) : (F.pullback g).Hx = (InvertibleSheaf.pullback g).obj F.Hx :=
  (rfl)

@[simp]
theorem pullback_H (g : Y ⟶ X) : (F.pullback g).H = (InvertibleSheaf.pullback g).obj F.H :=
  (rfl)

@[simp]
theorem pullback_x (g : Y ⟶ X) : (F.pullback g).x = g.pullbackSections F.Hx.obj ⊤ F.x :=
  (rfl)

@[simp]
theorem pullback_y (g : Y ⟶ X) : (F.pullback g).y = g.pullbackSections F.H.obj ⊤ F.y :=
  (rfl)

@[simp]
theorem pullback_w (g : Y ⟶ X) : (F.pullback g).w = g.pullbackSections F.H.obj ⊤ F.w :=
  (rfl)

theorem pullback_z (g : Y ⟶ X) : (F.pullback g).z = g.pullbackSections F.H.obj ⊤ F.z :=
  (map_add _ _ _).symm

@[simp]
theorem pullback_axis (g : Y ⟶ X) (b : Axis) :
    (F.pullback g).axis b = g.pullbackSections F.H.obj ⊤ (F.axis b) := by
  cases b <;> rfl

/-- The locus where the pulled-back `x` generates is the preimage of the locus where `x`
generates. -/
theorem nonvanishingLocus_pullback_x (g : Y ⟶ X) :
    (F.pullback g).Hx.obj.nonvanishingLocus (F.pullback g).x =
      g ⁻¹ᵁ F.Hx.obj.nonvanishingLocus F.x :=
  g.nonvanishingLocus_pullbackSections F.x

/-- The locus where the pulled-back `y` generates is the preimage of the locus where `y`
generates. -/
theorem nonvanishingLocus_pullback_y (g : Y ⟶ X) :
    (F.pullback g).H.obj.nonvanishingLocus (F.pullback g).y =
      g ⁻¹ᵁ F.H.obj.nonvanishingLocus F.y :=
  g.nonvanishingLocus_pullbackSections F.y

/-- The locus where the pulled-back `w` generates is the preimage of the locus where `w`
generates. -/
theorem nonvanishingLocus_pullback_w (g : Y ⟶ X) :
    (F.pullback g).H.obj.nonvanishingLocus (F.pullback g).w =
      g ⁻¹ᵁ F.H.obj.nonvanishingLocus F.w :=
  g.nonvanishingLocus_pullbackSections F.w

/-- The locus where a pulled-back axis generates is the preimage of the locus where the axis
generates. -/
theorem nonvanishingLocus_pullback_axis (g : Y ⟶ X) (b : Axis) :
    (F.pullback g).H.obj.nonvanishingLocus ((F.pullback g).axis b) =
      g ⁻¹ᵁ F.H.obj.nonvanishingLocus (F.axis b) := by
  cases b
  exacts [F.nonvanishingLocus_pullback_y g, F.nonvanishingLocus_pullback_w g]

/-- The locus where the pulled-back `z` generates is the preimage of the locus where `z`
generates, the domain of the marks. -/
@[simp]
theorem nonvanishingLocus_pullback_z (g : Y ⟶ X) :
    (F.pullback g).H.obj.nonvanishingLocus (F.pullback g).z =
      g ⁻¹ᵁ F.H.obj.nonvanishingLocus F.z := by
  rw [pullback_z]
  exact g.nonvanishingLocus_pullbackSections F.z

/-- The marks of the pull-back are the pulled-back marks, transported to
`g^* H ⊗ (g^* H_x)⁻¹` and restricted to the locus where the pulled-back `z` generates. -/
theorem pullback_mark (g : Y ⟶ X) (b : Axis) (i : ℕ) :
    (F.pullback g).mark b i =
      ((InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback g).obj F.H)
          ((InvertibleSheaf.pullback g).obj F.Hx).dual).obj.presheaf.map
        (homOfLE (F.nonvanishingLocus_pullback_z g).le).op)
        ((InvertibleSheaf.pullbackTwistedToUnitSourceIso F.H g F.Hx).hom.app _
          (g.pullbackSections _ _ (F.mark b i))) :=
  (rfl)

/-- The zero scheme of the pulled-back `x` is the pull-back of the zero scheme of `x`. -/
theorem zeroIdealSheaf_pullback_x (g : Y ⟶ X) :
    (F.pullback g).Hx.zeroIdealSheaf (F.pullback g).x = (F.Hx.zeroIdealSheaf F.x).comap g :=
  F.Hx.zeroIdealSheaf_pullbackSections g F.x

/-- The thickenings of a pulled-back flag are the pull-backs of the thickenings. -/
theorem thickeningIdeal_pullback (g : Y ⟶ X) (m : ℕ) :
    (F.pullback g).thickeningIdeal m = (F.thickeningIdeal m).comap g := by
  rw [thickeningIdeal, thickeningIdeal, Scheme.IdealSheafData.comap_pow, zeroIdealSheaf_pullback_x]

/-- The morphism from the thickening `D_m` of the pulled-back flag to the thickening `D_m` of the
original flag. -/
def thickeningMap (g : Y ⟶ X) (m : ℕ) : (F.pullback g).thickening m ⟶ F.thickening m :=
  Scheme.IdealSheafData.subschemeMap _ _ g
    (F.thickeningIdeal_pullback g m ▸ Scheme.IdealSheafData.le_map_comap _ g)

@[reassoc (attr := simp)]
theorem thickeningMap_thickeningι (g : Y ⟶ X) (m : ℕ) :
    F.thickeningMap g m ≫ F.thickeningι m = (F.pullback g).thickeningι m ≫ g :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- The thickening `D_m` of a pulled-back flag is the fibre product of `D_m ⟶ X` and
`g : Y ⟶ X`. -/
theorem isPullback_thickeningι_pullback (g : Y ⟶ X) (m : ℕ) :
    IsPullback ((F.pullback g).thickeningι m) (F.thickeningMap g m) g (F.thickeningι m) :=
  isPullback_of_isClosedImmersion _ _ _ _ (F.thickeningMap_thickeningι g m).symm (by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι,
      F.thickeningIdeal_pullback])

/-- The axes generate `H` after pull-back along any morphism landing in the zero set of `x`. -/
theorem sup_nonvanishingLocus_pullback_eq_top (g : Y ⟶ X)
    (hg : Set.range g ⊆ (F.Hx.zeroIdealSheaf F.x).support) :
    (F.pullback g).H.obj.nonvanishingLocus (F.pullback g).y ⊔
      (F.pullback g).H.obj.nonvanishingLocus (F.pullback g).w = ⊤ := by
  rw [nonvanishingLocus_pullback_y, nonvanishingLocus_pullback_w, ← Scheme.Hom.preimage_sup]
  refine eq_top_iff.mpr fun p _ ↦ ?_
  exact F.support_subset_sup_nonvanishingLocus (hg ⟨p, rfl⟩)

/-- **The axes generate `H` on every thickening `D_m`.** -/
theorem sup_nonvanishingLocus_pullback_thickeningι (m : ℕ) :
    (F.pullback (F.thickeningι m)).H.obj.nonvanishingLocus (F.pullback (F.thickeningι m)).y ⊔
      (F.pullback (F.thickeningι m)).H.obj.nonvanishingLocus (F.pullback (F.thickeningι m)).w =
        ⊤ :=
  F.sup_nonvanishingLocus_pullback_eq_top _ <| by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact F.support_thickeningIdeal_le m

/-- The ideal sheaf of the closed subscheme `K_{b,m,n} = {a_b^n = 0}` of the thickening `D_m`:
the pull-back to `D_m` of the `n`-th power of the ideal sheaf of the zero scheme of `a_b`. -/
def axisIdeal (b : Axis) (m n : ℕ) : (F.thickening m).IdealSheafData :=
  (F.H.zeroIdealSheaf (F.axis b) ^ n).comap (F.thickeningι m)

/-- The ideal sheaf of `K_{b,m,n}` is the `n`-th power of the ideal sheaf of the zero scheme of the
restriction of `a_b` to `D_m`. -/
theorem axisIdeal_eq (b : Axis) (m n : ℕ) :
    F.axisIdeal b m n =
      (F.pullback (F.thickeningι m)).H.zeroIdealSheaf ((F.pullback (F.thickeningι m)).axis b) ^ n
        := by
  rw [axisIdeal, Scheme.IdealSheafData.comap_pow,
    ← InvertibleSheaf.zeroIdealSheaf_pullbackSections]
  cases b <;> rfl

/-! ### The morphism `[y : w]` on the thickenings -/

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The morphism `[y : w] : D_m ⟶ ℙ¹` to the projective line over `R`, whose homogeneous
coordinate indexed by an axis `b` is the restriction of `a_b`; it is defined since the axes
generate `H` on `D_m`. -/
def axisMap (m : ℕ) {R : Type u} [CommRing R] (c : R →+* Γ(F.thickening m, ⊤)) :
    F.thickening m ⟶ Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} Axis) R) :=
  (F.pullback (F.thickeningι m)).H.projectiveMap
    (fun b ↦ (F.pullback (F.thickeningι m)).axis b.down) c (by
      rw [iSup_ulift, iSup_nonvanishingLocus_axis]
      exact F.sup_nonvanishingLocus_pullback_thickeningι m)

/-- The inverse image under `[y : w]` of the standard open where the coordinate of the axis `b`
is nonzero is the locus of `D_m` where `a_b` generates `H`. -/
@[simp]
theorem axisMap_preimage_basicOpen (m : ℕ) {R : Type u} [CommRing R]
    (c : R →+* Γ(F.thickening m, ⊤)) (b : Axis) :
    F.axisMap m c ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} Axis) R)
        (MvPolynomial.X ⟨b⟩) =
      F.thickeningι m ⁻¹ᵁ F.H.obj.nonvanishingLocus (F.axis b) := by
  rw [axisMap, InvertibleSheaf.projectiveMap_preimage_basicOpen, nonvanishingLocus_pullback_axis]

/-! ### The coordinate flag on the projective plane -/

/-- The **coordinate flag** on the projective plane `ℙ²_R = Proj R[X₀, X₁, X₂]`: `H_x = H = 𝒪(1)`
with `x = X₀`, `y = X₁` and `w = X₂`, which have no common zero, and all marks zero. Its curve
`D` is the line `X₀ = 0`. -/
@[expose] def coordinate (R : Type u) [CommRing R] :
    BoardFlag (Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 3)) R)) where
  Hx := ⟨Proj.twistingSheaf _ 1, inferInstance⟩
  H := ⟨Proj.twistingSheaf _ 1, inferInstance⟩
  x := Proj.polynomialCoordinateSection ⊤ ⟨0⟩
  y := Proj.polynomialCoordinateSection ⊤ ⟨1⟩
  w := Proj.polynomialCoordinateSection ⊤ ⟨2⟩
  sup_nonvanishingLocus_eq_top := by
    simp only [Proj.nonvanishingLocus_polynomialCoordinateSection, top_inf_eq]
    refine top_le_iff.mp ((Proj.iSup_basicOpen_X_eq_top R _).ge.trans (iSup_le ?_))
    rintro ⟨i⟩
    fin_cases i
    exacts [le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_sup_right]
  mark _ _ := 0

@[simp]
theorem coordinate_Hx (R : Type u) [CommRing R] :
    (coordinate R).Hx = ⟨Proj.twistingSheaf _ 1, inferInstance⟩ :=
  (rfl)

@[simp]
theorem coordinate_H (R : Type u) [CommRing R] :
    (coordinate R).H = ⟨Proj.twistingSheaf _ 1, inferInstance⟩ :=
  (rfl)

@[simp]
theorem coordinate_x (R : Type u) [CommRing R] :
    (coordinate R).x = Proj.polynomialCoordinateSection ⊤ ⟨0⟩ :=
  (rfl)

@[simp]
theorem coordinate_y (R : Type u) [CommRing R] :
    (coordinate R).y = Proj.polynomialCoordinateSection ⊤ ⟨1⟩ :=
  (rfl)

@[simp]
theorem coordinate_w (R : Type u) [CommRing R] :
    (coordinate R).w = Proj.polynomialCoordinateSection ⊤ ⟨2⟩ :=
  (rfl)

@[simp]
theorem coordinate_mark (R : Type u) [CommRing R] (b : Axis) (i : ℕ) :
    (coordinate R).mark b i = 0 :=
  (rfl)

/-- The curve `D` of the coordinate flag is the zero scheme of `X₀`, whose complement is the
standard open `D₊(X₀)`. -/
theorem coordinate_nonvanishingLocus_x (R : Type u) [CommRing R] :
    (coordinate R).Hx.obj.nonvanishingLocus (coordinate R).x =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 3)) R)
        (MvPolynomial.X ⟨0⟩) :=
  (Proj.nonvanishingLocus_polynomialCoordinateSection ⊤ _).trans (top_inf_eq _)

/-- Over a nonzero ring, the triple `(X₀, X₁, X₁)` of sections of `𝒪(1)` on the projective plane
has a common zero, the point `(0 : 0 : 1)`; so, unlike `(X₀, X₁, X₂)`, it is not the triple
`(x, y, w)` of a flag. -/
theorem sup_nonvanishingLocus_coordinate_ne_top (R : Type u) [CommRing R] [Nontrivial R] :
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 3)) R)
        1).nonvanishingLocus (Proj.polynomialCoordinateSection ⊤ ⟨0⟩) ⊔
      (Proj.twistingSheaf _ 1).nonvanishingLocus (Proj.polynomialCoordinateSection ⊤ ⟨1⟩) ⊔
      (Proj.twistingSheaf _ 1).nonvanishingLocus (Proj.polynomialCoordinateSection ⊤ ⟨1⟩) ≠
        ⊤ := by
  simp only [Proj.nonvanishingLocus_polynomialCoordinateSection, top_inf_eq]
  intro h
  have hpre := congrArg (Proj.coordinatePoint (R := R) (⟨2⟩ : ULift.{u} (Fin 3)) ⁻¹ᵁ ·) h
  simp only [Scheme.Hom.preimage_sup, Scheme.Hom.preimage_top,
    Proj.coordinatePoint_preimage_basicOpen_of_ne (show (⟨0⟩ : ULift.{u} (Fin 3)) ≠ ⟨2⟩ by simp),
    Proj.coordinatePoint_preimage_basicOpen_of_ne (show (⟨1⟩ : ULift.{u} (Fin 3)) ≠ ⟨2⟩ by simp),
    sup_idem] at hpre
  obtain ⟨p⟩ := (inferInstance : Nonempty (Spec (.of R)))
  exact (hpre ▸ Opens.mem_top p : p ∈ (⊥ : (Spec (.of R)).Opens))

end BoardFlag

end TauCeti.AlgebraicGeometry
