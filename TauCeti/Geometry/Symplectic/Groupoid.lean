/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Examples
public import TauCeti.Geometry.Manifold.Groupoid.Fibers
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwistedProd

/-!
# Multiplicative two-forms and symplectic groupoids

Let `Γ ⇉ M` be a Lie groupoid (`TauCeti.IsLieGroupoid I J C`, with objects `C` and total arrows
`Γ = Quiver.Total C`), with source `s`, target `t`, unit `u` and inversion `i`, and let
`Γ⁽²⁾ = {(a, b) | t(a) = s(b)}` be its manifold of composable pairs, with multiplication
`m(a, b) = a ≫ b` and projections `pr₁`, `pr₂`. A two-form `Ω` on `Γ` is **multiplicative**
(`TauCeti.SmoothTwoForm.IsMultiplicative`) when

`m^* Ω = pr₁^* Ω + pr₂^* Ω` on `Γ⁽²⁾` (`TauCeti.SmoothTwoForm.isMultiplicative_iff_mpullback`).

A **symplectic groupoid** (`TauCeti.SmoothTwoForm.IsSymplecticGroupoid`) is a Lie groupoid with a
multiplicative symplectic form. The cotangent groupoids, among them the cotangent groupoid
`T*G ⇉ 𝔤*` of a Lie group, and the pair groupoids of symplectic manifolds are the basic examples;
symplectic groupoids integrate Poisson manifolds and act on symplectic manifolds through moment
maps to the base.

This file develops the consequences of multiplicativity that need no Poisson structure on the base.
Pointwise, multiplicativity says that `Ω(dm ξ, dm η) = Ω(dpr₁ ξ, dpr₁ η) + Ω(dpr₂ ξ, dpr₂ η)` for
tangent vectors `ξ`, `η` of `Γ⁽²⁾` (`TauCeti.SmoothTwoForm.isMultiplicative_iff`). Most of what
follows is read off from smooth families of composable pairs: if `a`, `b` and `c` are smooth maps
into `Γ` with `a(y) ≫ b(y) = c(y)`, then `c^* Ω = a^* Ω + b^* Ω`
(`TauCeti.SmoothTwoForm.IsMultiplicative.eval₂_mfderiv_of_comp_eq`), and the same holds for two
such families passing through a common composable pair, with one tangent vector from each
(`TauCeti.SmoothTwoForm.IsMultiplicative.eval₂_mfderiv_of_comp_eq_of_eq`).

* **Units are isotropic.** Since `1_x ≫ 1_x = 1_x`, `u^* Ω = 2 u^* Ω`, so `u^* Ω = 0`
  (`TauCeti.SmoothTwoForm.IsMultiplicative.mpullback_unit_eq_zero`).
* **Inversion is anti-symplectic.** Since `a ≫ a⁻¹ = 1_(s a)`, `i^* Ω = -Ω`
  (`TauCeti.SmoothTwoForm.IsMultiplicative.mpullback_inverse_eq_neg`).
* **Source and target fibres are `Ω`-orthogonal.** For `v ∈ ker ds_g` and `w ∈ ker dt_g`,
  `Ω(v, w) = 0` (`TauCeti.SmoothTwoForm.IsMultiplicative.eval₂_eq_zero_of_mem_ker`). Write
  `x = s(g)`. The source fibre through `g` is mapped into `Γ⁽²⁾` by `k ↦ (1_x, k)`, the target fibre
  through `1_x` by `h ↦ (h, g)`, and both pass through `(1_x, g)`. Along the first family `m` is
  the inclusion and `pr₁` is constant, along the second `m` is left translation by `g` and `pr₂` is
  constant, so multiplicativity at `(1_x, g)` gives `Ω(v, w) = Ω(0, ·) + Ω(·, 0) = 0`, and left
  translation is a diffeomorphism of target fibres
  (`TauCeti.IsLieGroupoid.leftMulDiffeomorph`).

For a nondegenerate multiplicative `Ω` on a groupoid with nonempty base these give the dimension
count `dim Γ = 2 dim M` (`TauCeti.SmoothTwoForm.IsMultiplicative.finrank_eq_two_mul`): the unit
section is isotropic, so `2 dim M ≤ dim Γ`, and `ker dt_g`, of dimension `dim Γ - dim M`, lies in
the `Ω`-orthogonal of `ker ds_g`, of dimension `dim M`. Hence:

* the kernels of `dt_g` and `ds_g` are each other's `Ω`-orthogonal complements, the inclusion
  `ker dt_g ≤ (ker ds_g)^Ω` holding in every dimension
  (`TauCeti.SmoothTwoForm.IsMultiplicative.ker_mfderiv_target_le_orthogonal`,
  `TauCeti.SmoothTwoForm.IsMultiplicative.ker_mfderiv_target_eq_orthogonal`,
  `TauCeti.SmoothTwoForm.IsMultiplicative.ker_mfderiv_source_eq_orthogonal`);
* the unit section is a Lagrangian embedding
  (`TauCeti.SmoothTwoForm.IsMultiplicative.isLagrangianEmbedding_unit`).

For every two-form `ω` on the base, `t^* ω - s^* ω` is multiplicative
(`TauCeti.SmoothTwoForm.isMultiplicative_mpullback_target_sub_mpullback_source`), since `m` is
followed by `t` as `pr₂` is and by `s` as `pr₁` is, and `t ∘ pr₁ = s ∘ pr₂` on `Γ⁽²⁾`. On the pair
groupoid of a symplectic manifold `(M, ω)`, with arrows identified with `M × M` in
`(target, source)` coordinates, this is the twisted product `pr₁^* ω - pr₂^* ω`
(`TauCeti.SmoothTwoForm.twistedProd`), which is symplectic: the pair groupoid of a symplectic
manifold is a symplectic groupoid
(`TauCeti.PairGroupoid.isSymplecticGroupoid_mpullback_arrowDiffeomorph_twistedProd`). By contrast,
the unit groupoid of a nonempty manifold of positive dimension, whose arrows are its objects,
carries no nondegenerate multiplicative form
(`TauCeti.UnitGroupoid.not_isNondegenerate_of_isMultiplicative`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsMultiplicative Ω I`: `m^* Ω = pr₁^* Ω + pr₂^* Ω` on composable pairs.
* `TauCeti.SmoothTwoForm.IsSymplecticGroupoid Ω I`: `Ω` is a multiplicative symplectic form.

## References

* A. Coste, P. Dazord and A. Weinstein, *Groupoïdes symplectiques*, Publications du Département
  de Mathématiques de Lyon 2A (1987), 1–62, Chapter II.
* M. Crainic and R. L. Fernandes, *Integrability of Poisson brackets*, Journal of Differential
  Geometry 66 (2004), 71–137, Section 1 and Proposition 4.
* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Section 14.1.
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)]

/-- A two-form `Ω` on the arrows of a Lie groupoid is **multiplicative** when
`m^* Ω = pr₁^* Ω + pr₂^* Ω` on the manifold of composable pairs, where `m(a, b) = a ≫ b` is the
multiplication and `pr₁`, `pr₂` are the two projections. -/
def IsMultiplicative (Ω : SmoothTwoForm J (Quiver.Total C)) (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [IsManifold I ∞ C] [IsLieGroupoid I J C] : Prop :=
  letI := IsLieGroupoid.composablePairsChartedSpace I J C
  haveI := IsLieGroupoid.isManifold_composablePairs I J C
  SmoothForm.mpullback
      (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
        p.val.1.comp p.val.2 p.property)
      (IsLieGroupoid.contMDiff_comp_composablePairs I J C) Ω =
    SmoothForm.mpullback (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
        p.val.1) (IsLieGroupoid.isSubmersion_fst_composablePairs I J C).contMDiff Ω +
      SmoothForm.mpullback
        (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦ p.val.2)
        (IsLieGroupoid.isSubmersion_snd_composablePairs I J C).contMDiff Ω

/-- A two-form `Ω` on the arrows of a Lie groupoid makes it a **symplectic groupoid** when `Ω` is
symplectic and multiplicative. -/
structure IsSymplecticGroupoid (Ω : SmoothTwoForm J (Quiver.Total C))
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ C] [IsLieGroupoid I J C] :
    Prop where
  /-- The form of a symplectic groupoid is symplectic. -/
  isSymplectic : Ω.IsSymplectic
  /-- The form of a symplectic groupoid is multiplicative. -/
  isMultiplicative : Ω.IsMultiplicative I

variable {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ C] [IsLieGroupoid I J C]
  {Ω : SmoothTwoForm J (Quiver.Total C)}

/-- **Multiplicativity, unfolded.** A two-form is multiplicative exactly when
`m^* Ω = pr₁^* Ω + pr₂^* Ω` on the manifold of composable pairs. -/
theorem isMultiplicative_iff_mpullback :
    letI := IsLieGroupoid.composablePairsChartedSpace I J C
    haveI := IsLieGroupoid.isManifold_composablePairs I J C
    Ω.IsMultiplicative I ↔
      SmoothForm.mpullback
          (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
            p.val.1.comp p.val.2 p.property)
          (IsLieGroupoid.contMDiff_comp_composablePairs I J C) Ω =
        SmoothForm.mpullback
            (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦ p.val.1)
            (IsLieGroupoid.isSubmersion_fst_composablePairs I J C).contMDiff Ω +
          SmoothForm.mpullback
            (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦ p.val.2)
            (IsLieGroupoid.isSubmersion_snd_composablePairs I J C).contMDiff Ω :=
  Iff.rfl

/-- **Multiplicativity, pointwise.** A two-form is multiplicative exactly when
`Ω(dm ξ, dm η) = Ω(dpr₁ ξ, dpr₁ η) + Ω(dpr₂ ξ, dpr₂ η)` for all tangent vectors `ξ`, `η` of the
manifold of composable pairs. -/
theorem isMultiplicative_iff :
    letI := IsLieGroupoid.composablePairsChartedSpace I J C
    Ω.IsMultiplicative I ↔
      ∀ (p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left})
        (ξ η : TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) p),
        Ω.eval₂ (p.val.1.comp p.val.2 p.property)
            (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) J
              (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
                p.val.1.comp p.val.2 p.property) p ξ)
            (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) J
              (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
                p.val.1.comp p.val.2 p.property) p η) =
          Ω.eval₂ p.val.1
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) J
                (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
                  p.val.1) p ξ)
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) J
                (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
                  p.val.1) p η) +
            Ω.eval₂ p.val.2
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) J
                (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
                  p.val.2) p ξ)
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) J
                (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
                  p.val.2) p η) := by
  let := IsLieGroupoid.composablePairsChartedSpace I J C
  have := IsLieGroupoid.isManifold_composablePairs I J C
  rw [isMultiplicative_iff_mpullback, SmoothBundleForm.ext_eval₂_iff]
  simp only [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback]

/-- The zero two-form is multiplicative. -/
@[simp]
theorem isMultiplicative_zero : (0 : SmoothTwoForm J (Quiver.Total C)).IsMultiplicative I := by
  simp only [isMultiplicative_iff_mpullback, map_zero, add_zero]

namespace IsMultiplicative

variable {Ω' : SmoothTwoForm J (Quiver.Total C)}

/-- The sum of two multiplicative two-forms is multiplicative. -/
protected theorem add (hΩ : Ω.IsMultiplicative I) (hΩ' : Ω'.IsMultiplicative I) :
    (Ω + Ω').IsMultiplicative I := by
  simp only [isMultiplicative_iff_mpullback, map_add] at hΩ hΩ' ⊢
  rw [hΩ, hΩ']
  abel

/-- A real multiple of a multiplicative two-form is multiplicative. -/
protected theorem smul (c : ℝ) (hΩ : Ω.IsMultiplicative I) : (c • Ω).IsMultiplicative I := by
  simp only [isMultiplicative_iff_mpullback, map_smul] at hΩ ⊢
  rw [hΩ, smul_add]

/-- The negative of a multiplicative two-form is multiplicative. -/
protected theorem neg (hΩ : Ω.IsMultiplicative I) : (-Ω).IsMultiplicative I := by
  simp only [isMultiplicative_iff_mpullback, map_neg] at hΩ ⊢
  rw [hΩ, neg_add]

/-- The difference of two multiplicative two-forms is multiplicative. -/
protected theorem sub (hΩ : Ω.IsMultiplicative I) (hΩ' : Ω'.IsMultiplicative I) :
    (Ω - Ω').IsMultiplicative I := by
  simpa only [sub_eq_add_neg] using hΩ.add hΩ'.neg

/-- **Multiplicativity along two families of composable pairs.** Let `a₁ ≫ b₁ = c₁` and
`a₂ ≫ b₂ = c₂` for `C¹` maps into the arrows of a Lie groupoid, defined on two manifolds, and let
the two families pass through the same composable pair, `a₁(x₁) = a₂(x₂)` and `b₁(x₁) = b₂(x₂)`.
Then a multiplicative two-form satisfies
`Ω(dc₁ v, dc₂ w) = Ω(da₁ v, da₂ w) + Ω(db₁ v, db₂ w)`. -/
theorem eval₂_mfderiv_of_comp_eq_of_eq (hΩ : Ω.IsMultiplicative I) {F₁ G₁ X₁ F₂ G₂ X₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace G₁]
    {K₁ : ModelWithCorners ℝ F₁ G₁} [TopologicalSpace X₁] [ChartedSpace G₁ X₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace G₂]
    {K₂ : ModelWithCorners ℝ F₂ G₂} [TopologicalSpace X₂] [ChartedSpace G₂ X₂]
    {a₁ b₁ c₁ : X₁ → Quiver.Total C} {a₂ b₂ c₂ : X₂ → Quiver.Total C}
    (ha₁ : ContMDiff K₁ J 1 a₁) (hb₁ : ContMDiff K₁ J 1 b₁) (ha₂ : ContMDiff K₂ J 1 a₂)
    (hb₂ : ContMDiff K₂ J 1 b₂) (h₁ : ∀ y, (a₁ y).right = (b₁ y).left)
    (h₂ : ∀ y, (a₂ y).right = (b₂ y).left) (hc₁ : ∀ y, (a₁ y).comp (b₁ y) (h₁ y) = c₁ y)
    (hc₂ : ∀ y, (a₂ y).comp (b₂ y) (h₂ y) = c₂ y) {x₁ : X₁} {x₂ : X₂} (ha : a₁ x₁ = a₂ x₂)
    (hb : b₁ x₁ = b₂ x₂) (v : TangentSpace K₁ x₁) (w : TangentSpace K₂ x₂) :
    Ω.eval₂ (c₁ x₁) (mfderiv K₁ J c₁ x₁ v) (mfderiv K₂ J c₂ x₂ w) =
      Ω.eval₂ (a₁ x₁) (mfderiv K₁ J a₁ x₁ v) (mfderiv K₂ J a₂ x₂ w) +
        Ω.eval₂ (b₁ x₁) (mfderiv K₁ J b₁ x₁ v) (mfderiv K₂ J b₂ x₂ w) := by
  obtain rfl : (fun y ↦ (a₁ y).comp (b₁ y) (h₁ y)) = c₁ := funext hc₁
  obtain rfl : (fun y ↦ (a₂ y).comp (b₂ y) (h₂ y)) = c₂ := funext hc₂
  let := IsLieGroupoid.composablePairsChartedSpace I J C
  let φ₁ : X₁ → {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} :=
    fun y ↦ ⟨(a₁ y, b₁ y), h₁ y⟩
  let φ₂ : X₂ → {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} :=
    fun y ↦ ⟨(a₂ y, b₂ y), h₂ y⟩
  have hφ : φ₂ x₂ = φ₁ x₁ := Subtype.ext (Prod.ext ha.symm hb.symm)
  have hφ₁ := ((IsLieGroupoid.contMDiff_composablePairs_iff I J C (by simp) (f := φ₁)).2
    ⟨ha₁, hb₁⟩ x₁).mdifferentiableAt one_ne_zero
  have hφ₂ := ((IsLieGroupoid.contMDiff_composablePairs_iff I J C (by simp) (f := φ₂)).2
    ⟨ha₂, hb₂⟩ x₂).mdifferentiableAt one_ne_zero
  have hm := ((IsLieGroupoid.contMDiff_comp_composablePairs I J C) (φ₁ x₁)).mdifferentiableAt
    (by simp)
  have hp₁ := ((IsLieGroupoid.isSubmersion_fst_composablePairs I J C).contMDiff
    (φ₁ x₁)).mdifferentiableAt (by simp)
  have hp₂ := ((IsLieGroupoid.isSubmersion_snd_composablePairs I J C).contMDiff
    (φ₁ x₁)).mdifferentiableAt (by simp)
  have key := isMultiplicative_iff.1 hΩ (φ₁ x₁)
    (mfderiv K₁ 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) φ₁ x₁ v)
    (mfderiv K₂ 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) φ₂ x₂ w)
  -- Each of `c`, `a` and `b` is the composite of `φ` with `m`, `pr₁` or `pr₂`.
  rwa [← mfderiv_comp_apply x₁ hm hφ₁, ← mfderiv_comp_apply_of_eq x₂ hm hφ₂ hφ,
    ← mfderiv_comp_apply x₁ hp₁ hφ₁, ← mfderiv_comp_apply_of_eq x₂ hp₁ hφ₂ hφ,
    ← mfderiv_comp_apply x₁ hp₂ hφ₁, ← mfderiv_comp_apply_of_eq x₂ hp₂ hφ₂ hφ] at key

/-- **Multiplicativity along families of composable pairs.** If `a`, `b` and `c` are `C¹` maps
into the arrows of a Lie groupoid with `a(y) ≫ b(y) = c(y)`, then a multiplicative two-form
satisfies `c^* Ω = a^* Ω + b^* Ω`. -/
theorem eval₂_mfderiv_of_comp_eq (hΩ : Ω.IsMultiplicative I) {F G X : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace G X] {a b c : X → Quiver.Total C}
    (ha : ContMDiff K J 1 a) (hb : ContMDiff K J 1 b) (h : ∀ y, (a y).right = (b y).left)
    (hc : ∀ y, (a y).comp (b y) (h y) = c y) (x : X) (v w : TangentSpace K x) :
    Ω.eval₂ (c x) (mfderiv K J c x v) (mfderiv K J c x w) =
      Ω.eval₂ (a x) (mfderiv K J a x v) (mfderiv K J a x w) +
        Ω.eval₂ (b x) (mfderiv K J b x v) (mfderiv K J b x w) :=
  hΩ.eval₂_mfderiv_of_comp_eq_of_eq ha hb ha hb h h hc hc rfl rfl v w

/-- **The unit section is isotropic** for a multiplicative two-form:
`Ω(du v, du w) = 0`, because `1_x ≫ 1_x = 1_x`. -/
theorem eval₂_mfderiv_unit_eq_zero (hΩ : Ω.IsMultiplicative I) (x : C) (v w : TangentSpace I x) :
    Ω.eval₂ ⟨x, x, 𝟙 x⟩ (mfderiv I J (fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C)) x v)
      (mfderiv I J (fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C)) x w) = 0 := by
  have hu : ContMDiff I J 1 fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C) :=
    (IsLieGroupoid.contMDiff_unit (I := I) (J := J) (C := C)).of_le (by simp)
  have h := hΩ.eval₂_mfderiv_of_comp_eq hu hu (fun _ ↦ rfl)
    (fun y ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C).unit_comp) x v w
  linarith

/-- **The unit section is isotropic** for a multiplicative two-form: `u^* Ω = 0`. -/
theorem mpullback_unit_eq_zero (hΩ : Ω.IsMultiplicative I) :
    SmoothForm.mpullback (fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C))
      (IsLieGroupoid.contMDiff_unit (I := I) (J := J) (C := C)) Ω = 0 := by
  rw [SmoothBundleForm.ext_eval₂_iff]
  intro x v w
  rw [SmoothForm.eval₂_mpullback, hΩ.eval₂_mfderiv_unit_eq_zero]
  simp

/-- **Inversion is anti-symplectic** for a multiplicative two-form:
`Ω(di v, di w) = -Ω(v, w)`, because `a ≫ a⁻¹ = 1_(s a)` and the unit section is isotropic. -/
theorem eval₂_mfderiv_inverse_eq_neg (hΩ : Ω.IsMultiplicative I) (a : Quiver.Total C)
    (v w : TangentSpace J a) :
    Ω.eval₂ ⟨a.right, a.left, inv a.hom⟩
        (mfderiv J J (fun b : Quiver.Total C ↦ (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C))
          a v)
        (mfderiv J J (fun b : Quiver.Total C ↦ (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C))
          a w) =
      -Ω.eval₂ a v w := by
  have hi : ContMDiff J J 1 fun b : Quiver.Total C ↦ (⟨b.right, b.left, inv b.hom⟩ :
      Quiver.Total C) :=
    (IsLieGroupoid.contMDiff_inverse (I := I) (J := J) (C := C)).of_le (by simp)
  have hu := ((IsLieGroupoid.contMDiff_unit (I := I) (J := J) (C := C)) a.left).mdifferentiableAt
    (by simp)
  have hs := ((IsLieGroupoid.contMDiff_source I J C) a).mdifferentiableAt (by simp)
  have h := hΩ.eval₂_mfderiv_of_comp_eq
    (c := fun b : Quiver.Total C ↦ (⟨b.left, b.left, 𝟙 b.left⟩ : Quiver.Total C))
    contMDiff_id hi (fun _ ↦ rfl) (fun b ↦ by simpa only [id] using b.comp_inv_self) a v w
  -- The left side is the unit section pulled back along the source projection, which vanishes.
  have hc : (fun b : Quiver.Total C ↦ (⟨b.left, b.left, 𝟙 b.left⟩ : Quiver.Total C)) =
      (fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C)) ∘ Quiver.Total.left := rfl
  rw [hc, mfderiv_comp_apply a hu hs, mfderiv_comp_apply a hu hs,
    hΩ.eval₂_mfderiv_unit_eq_zero] at h
  simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq] at h
  linarith

/-- **Inversion is anti-symplectic** for a multiplicative two-form: `i^* Ω = -Ω`. -/
theorem mpullback_inverse_eq_neg (hΩ : Ω.IsMultiplicative I) :
    SmoothForm.mpullback
      (fun b : Quiver.Total C ↦ (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C))
      (IsLieGroupoid.contMDiff_inverse (I := I) (J := J) (C := C)) Ω = -Ω := by
  rw [SmoothBundleForm.ext_eval₂_iff]
  intro a v w
  rw [SmoothForm.eval₂_mpullback, hΩ.eval₂_mfderiv_inverse_eq_neg, SmoothBundleForm.eval₂_neg]

/-- **Source and target fibres are `Ω`-orthogonal** for a multiplicative two-form: if
`ds_g v = 0` and `dt_g w = 0`, then `Ω(v, w) = 0`. -/
theorem eval₂_eq_zero_of_mem_ker (hΩ : Ω.IsMultiplicative I) (g : Quiver.Total C)
    {v w : TangentSpace J g}
    (hv : mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g v = 0)
    (hw : mfderiv J I (Quiver.Total.right : Quiver.Total C → C) g w = 0) :
    Ω.eval₂ g v w = 0 := by
  let := IsLieGroupoid.sourceFiberChartedSpace I J g.left
  let := IsLieGroupoid.targetFiberChartedSpace I J g.left
  let := IsLieGroupoid.targetFiberChartedSpace I J g.right
  have := IsLieGroupoid.isManifold_targetFiber I J g.left
  have := IsLieGroupoid.isManifold_targetFiber I J g.right
  let e : Quiver.Total C := ⟨g.left, g.left, 𝟙 g.left⟩
  let L := IsLieGroupoid.leftMulDiffeomorph I J g
  let k₀ : {a : Quiver.Total C // a.left = g.left} := ⟨g, rfl⟩
  let h₀ : {a : Quiver.Total C // a.right = g.left} := ⟨e, rfl⟩
  have hS := (IsLieGroupoid.isSmoothEmbedding_coe_sourceFiber I J g.left).contMDiff
  have hT := (IsLieGroupoid.isSmoothEmbedding_coe_targetFiber I J g.left).contMDiff
  have hT' := (IsLieGroupoid.isSmoothEmbedding_coe_targetFiber I J g.right).contMDiff
  -- `v` is tangent to the source fibre through `g`, and `w` to the target fibre through
  -- `g = 1_x ≫ g`, the image of `1_x` under left translation by `g`.
  have hv' : v ∈ (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val k₀).range := by
    rw [IsLieGroupoid.range_mfderiv_coe_sourceFiber I J g.left k₀]
    exact hv
  obtain ⟨v', rfl⟩ := hv'
  have hw' : w ∈ (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val
      (L h₀)).range := by
    rw [IsLieGroupoid.range_mfderiv_coe_targetFiber I J g.right (L h₀),
      IsLieGroupoid.coe_leftMulDiffeomorph_apply, Quiver.Total.unit_comp]
    exact hw
  obtain ⟨w₁, rfl⟩ := hw'
  obtain ⟨a', rfl⟩ := (L.isInvertible_mfderiv (x := h₀) (by simp)).surjective w₁
  -- Multiplicativity along `k ↦ (1_x, k)` on the source fibre, with product `k`, and along
  -- `h ↦ (h, g)` on the target fibre, with product `L h`, which meet at `(1_x, g)`.
  have key := hΩ.eval₂_mfderiv_of_comp_eq_of_eq (a₁ := fun _ ↦ e) (b₁ := Subtype.val)
    (c₁ := Subtype.val) (a₂ := Subtype.val) (b₂ := fun _ ↦ g) (c₂ := Subtype.val ∘ L)
    contMDiff_const (hS.of_le (by simp)) (hT.of_le (by simp)) contMDiff_const
    (fun k ↦ k.property.symm) (fun h ↦ h.property) (fun ⟨⟨x₁, x₂, f⟩, hk⟩ ↦ by
      dsimp only at hk
      subst hk
      exact Quiver.Total.unit_comp (C := C) ⟨g.left, x₂, f⟩)
    (fun h ↦ (IsLieGroupoid.coe_leftMulDiffeomorph_apply I J g h).symm) (x₁ := k₀) (x₂ := h₀)
    rfl rfl v' a'
  rw [mfderiv_comp_apply h₀ ((hT' (L h₀)).mdifferentiableAt (by simp))
      (L.mdifferentiable (by simp) h₀)] at key
  simp only [mfderiv_const, zero_apply, SmoothBundleForm.eval₂_zero_left,
    SmoothBundleForm.eval₂_zero_right, add_zero] at key
  exact key

/-! ### Nondegenerate multiplicative forms -/

section Nondegenerate

variable (hΩ : Ω.IsMultiplicative I) (hnd : Ω.IsNondegenerate)
include hΩ hnd

/-- For a nondegenerate multiplicative two-form, the target kernel lies in the `Ω`-orthogonal of
the source kernel: `ker dt_g ≤ (ker ds_g)^Ω`. -/
theorem ker_mfderiv_target_le_orthogonal (g : Quiver.Total C) :
    (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) g).ker ≤
      (hnd.symplecticFormAt g).orthogonal
        (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g).ker := fun _ hw ↦
  (SymplecticForm.mem_orthogonal_iff).2 fun _ hv ↦ by
    rw [IsNondegenerate.symplecticFormAt_apply]
    exact hΩ.eval₂_eq_zero_of_mem_ker g hv hw

/-- The target kernel `ker dt_g`, of dimension `dim Γ - dim M`, lies in the `Ω`-orthogonal of the
source kernel, of dimension `dim M`, so `dim Γ ≤ 2 dim M`. -/
private theorem finrank_le_two_mul_finrank (g : Quiver.Total C) :
    finrank ℝ E' ≤ 2 * finrank ℝ E := by
  have hs := IsLieGroupoid.finrank_ker_mfderiv_source_add I J g
  have ht := IsLieGroupoid.finrank_ker_mfderiv_target_add I J g
  have := Submodule.finrank_mono (hΩ.ker_mfderiv_target_le_orthogonal hnd g)
  rw [SymplecticForm.finrank_orthogonal, finrank_tangentSpace] at this
  omega

/-- **A symplectic groupoid has twice the dimension of its base.** If a Lie groupoid over a
nonempty base carries a nondegenerate multiplicative two-form, then `dim Γ = 2 dim M`. -/
theorem finrank_eq_two_mul [Nonempty C] : finrank ℝ E' = 2 * finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty C›
  have hiso := (hnd.isIsotropicMap_iff_mpullback_eq_zero
    (IsLieGroupoid.contMDiff_unit (I := I) (J := J) (C := C))).2 hΩ.mpullback_unit_eq_zero
  have hinj : Function.Injective
      (mfderiv I J (fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C)) x) :=
    Function.LeftInverse.injective (IsLieGroupoid.mfderiv_source_mfderiv_unit I J x)
  have := hiso.two_mul_finrank_le hinj
  have := hΩ.finrank_le_two_mul_finrank hnd ⟨x, x, 𝟙 x⟩
  omega

/-- **The target kernel is the `Ω`-orthogonal of the source kernel** for a nondegenerate
multiplicative two-form: `ker dt_g = (ker ds_g)^Ω`. -/
theorem ker_mfderiv_target_eq_orthogonal (g : Quiver.Total C) :
    (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) g).ker =
      (hnd.symplecticFormAt g).orthogonal
        (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g).ker := by
  have : Nonempty C := ⟨g.left⟩
  have hs := IsLieGroupoid.finrank_ker_mfderiv_source_add I J g
  have ht := IsLieGroupoid.finrank_ker_mfderiv_target_add I J g
  have hdim := hΩ.finrank_eq_two_mul hnd
  refine Submodule.eq_of_le_of_finrank_eq (hΩ.ker_mfderiv_target_le_orthogonal hnd g) ?_
  rw [SymplecticForm.finrank_orthogonal, finrank_tangentSpace]
  omega

/-- **The source kernel is the `Ω`-orthogonal of the target kernel** for a nondegenerate
multiplicative two-form: `ker ds_g = (ker dt_g)^Ω`. -/
theorem ker_mfderiv_source_eq_orthogonal (g : Quiver.Total C) :
    (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g).ker =
      (hnd.symplecticFormAt g).orthogonal
        (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) g).ker := by
  rw [hΩ.ker_mfderiv_target_eq_orthogonal hnd, SymplecticForm.orthogonal_orthogonal]

/-- **The unit section of a symplectic groupoid is a Lagrangian embedding.** -/
theorem isLagrangianEmbedding_unit :
    hnd.IsLagrangianEmbedding I fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C) := by
  refine (IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    (IsLieGroupoid.isSmoothEmbedding_unit I J C)).2
    (IsNondegenerate.isLagrangianMap_iff_forall.2 fun x ↦ ?_)
  have : Nonempty C := ⟨x⟩
  have hL : hnd.IsLagrangianMap I fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C) :=
    ((hnd.isIsotropicMap_iff_mpullback_eq_zero
      (IsLieGroupoid.contMDiff_unit (I := I) (J := J) (C := C))).2
      hΩ.mpullback_unit_eq_zero).isLagrangianMap_of_finrank
      (fun y ↦ Function.LeftInverse.injective (IsLieGroupoid.mfderiv_source_mfderiv_unit I J y))
      (hΩ.finrank_eq_two_mul hnd).symm
  exact IsNondegenerate.isLagrangianMap_iff_forall.1 hL x

end Nondegenerate

end IsMultiplicative

/-- **Coboundaries are multiplicative.** For every two-form `σ` on the objects of a Lie groupoid,
the two-form `t^* σ - s^* σ` on its arrows is multiplicative, since `t(a ≫ b) = t(b)`,
`s(a ≫ b) = s(a)` and `t(a) = s(b)`. -/
theorem isMultiplicative_mpullback_target_sub_mpullback_source (σ : SmoothTwoForm I C) :
    IsMultiplicative
      (SmoothForm.mpullback Quiver.Total.right (IsLieGroupoid.contMDiff_target I J C) σ -
        SmoothForm.mpullback Quiver.Total.left (IsLieGroupoid.contMDiff_source I J C) σ) I := by
  let := IsLieGroupoid.composablePairsChartedSpace I J C
  have := IsLieGroupoid.isManifold_composablePairs I J C
  have h₁ := (IsLieGroupoid.isSubmersion_fst_composablePairs I J C).contMDiff
  have h₂ := (IsLieGroupoid.isSubmersion_snd_composablePairs I J C).contMDiff
  have hm := IsLieGroupoid.contMDiff_comp_composablePairs I J C
  have ht := IsLieGroupoid.contMDiff_target I J C
  have hs := IsLieGroupoid.contMDiff_source I J C
  simp only [isMultiplicative_iff_mpullback, map_sub]
  rw [SmoothForm.mpullback_mpullback_of_comp_eq hm ht h₂ ht
      (funext fun p ↦ Quiver.Total.comp_right p.val.1 p.val.2 p.property),
    SmoothForm.mpullback_mpullback_of_comp_eq hm hs h₁ hs
      (funext fun p ↦ Quiver.Total.comp_left p.val.1 p.val.2 p.property),
    SmoothForm.mpullback_mpullback_of_comp_eq h₁ ht h₂ hs (funext fun p ↦ p.property)]
  abel

end SmoothTwoForm

namespace UnitGroupoid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- The unit groupoid of a nonempty manifold of positive dimension carries no nondegenerate
multiplicative two-form: it would have twice the dimension of its base, while its arrows are its
objects. -/
theorem not_isNondegenerate_of_isMultiplicative [Nonempty M] (hE : 0 < finrank ℝ E)
    {Ω : SmoothTwoForm I (Quiver.Total (Discrete M))} (hΩ : Ω.IsMultiplicative I) :
    ¬ Ω.IsNondegenerate := fun hnd ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  have : Nonempty (Discrete M) := ⟨⟨x⟩⟩
  have := hΩ.finrank_eq_two_mul hnd
  omega

end UnitGroupoid

namespace PairGroupoid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- **The pair groupoid of a symplectic manifold is a symplectic groupoid.** For a symplectic form
`σ` on `M`, the twisted product `pr₁^* σ - pr₂^* σ` on the arrows `M × M`, in `(target, source)`
coordinates, of the pair groupoid of `M` is multiplicative and symplectic. -/
theorem isSymplecticGroupoid_mpullback_arrowDiffeomorph_twistedProd {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) :
    SmoothTwoForm.IsSymplecticGroupoid
      (SmoothForm.mpullback (arrowDiffeomorph I ∞ M) (arrowDiffeomorph I ∞ M).contMDiff
        (SmoothTwoForm.twistedProd σ σ)) I where
  isSymplectic := ((arrowDiffeomorph I ∞ M).isLocalDiffeomorph.isSymplectic_mpullback_iff
    (arrowDiffeomorph I ∞ M).surjective).2 (hσ.twistedProd hσ)
  isMultiplicative := by
    -- In `(target, source)` coordinates, the form is `t^* σ - s^* σ` for `σ` read on the objects.
    have ho := (objectDiffeomorph I ∞ M).contMDiff
    rw [SmoothTwoForm.twistedProd_def, map_sub,
      SmoothForm.mpullback_mpullback_of_comp_eq (arrowDiffeomorph I ∞ M).contMDiff contMDiff_fst
        (IsLieGroupoid.contMDiff_target I (I.prod I) (Codiscrete M)) ho
        (funext fun a ↦ by simp),
      SmoothForm.mpullback_mpullback_of_comp_eq (arrowDiffeomorph I ∞ M).contMDiff contMDiff_snd
        (IsLieGroupoid.contMDiff_source I (I.prod I) (Codiscrete M)) ho
        (funext fun a ↦ by simp)]
    exact SmoothTwoForm.isMultiplicative_mpullback_target_sub_mpullback_source _

end PairGroupoid

end TauCeti
