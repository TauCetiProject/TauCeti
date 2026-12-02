/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Module
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LeftTrivialization
public import TauCeti.Geometry.Symplectic.Groupoid
import TauCeti.Geometry.Lie.MaurerCartan

/-!
# The cotangent groupoid of a Lie group

Let `G` be a finite-dimensional real Lie group with Lie algebra `𝔤`. Its cotangent bundle `T*G`
is a groupoid over the dual `𝔤*`: the **cotangent groupoid** `T*G ⇉ 𝔤*`. In the left
trivialization `T*G ≅ G × 𝔤*`, `(g, a) ↦ a ∘ d(L_{g⁻¹})_g`
(`TauCeti.CotangentBundle.leftTrivialization`), the covector `(g, a)` is an arrow from `a` to
`Ad*_g a`, and

`(g, Ad*_h a) · (h, a) = (g h, a)`.

This is the action groupoid `G ⋉ 𝔤*` of the coadjoint action
(`TauCeti.Lie.CoadjointModule`), whose arrows are the pairs `(g, a)` of a label and a source.
Transported through the left trivialization, the arrows of the Lie action groupoid are
identified with `T*G` (`TauCeti.CotangentGroupoid.arrowDiffeomorph`): the arrow `f` goes to the
covector at its label `g` which takes the value `a ξ` on the left-invariant vector field of `ξ`,
where `a` is its source. The target of `f` is the value at this covector of the moment map of the
cotangent lift of left multiplication (`TauCeti.CotangentGroupoid.momentMap_arrowDiffeomorph`).

The canonical symplectic form `ω = -dλ` of `T*G` makes this a **symplectic groupoid**
(`TauCeti.CotangentGroupoid.isSymplecticGroupoid_symplecticForm`): its pullback to the arrows,
`TauCeti.CotangentGroupoid.symplecticForm`, is multiplicative. The proof shows that the Liouville
form `λ` itself is multiplicative, `m^* λ = pr₁^* λ + pr₂^* λ` on composable pairs, and applies
`-d`. At a composable pair `((h, a), (g, Ad*_h a))`, whose product is `(g h, a)`, the Liouville
form of a covector `(x, b)` evaluates on a tangent vector through its base component `v` as
`b (θ_x v)`, for the left Maurer–Cartan form `θ`, and `θ` of a product is
`θ_{g h}(dm (v, w)) = Ad(h⁻¹) (θ_g v) + θ_h w` (`TauCeti.leftMaurerCartanForm_apply_mfderiv_mul`).
So the covector `(g h, a)` evaluates on `dm (v, w)` as `(Ad*_h a) (θ_g v) + a (θ_h w)`, the sum of
the values of `(g, Ad*_h a)` on `v` and of `(h, a)` on `w`
(`TauCeti.CotangentBundle.leftTrivialization_snd_mfderiv_mul`).

## Main definitions

* `TauCeti.CotangentGroupoid.arrowDiffeomorph I G`: the identification of the arrows of the
  action groupoid `G ⋉ 𝔤*` with `T*G`.
* `TauCeti.CotangentGroupoid.symplecticForm I G`: the canonical symplectic form of `T*G`, read on
  these arrows.

## Main results

* `TauCeti.CotangentBundle.leftTrivialization_snd_mfderiv_mul`: the left-trivialized covectors
  compose along the differential of the multiplication of `G`.
* `TauCeti.CotangentGroupoid.proj_arrowDiffeomorph`,
  `TauCeti.CotangentGroupoid.leftTrivialization_symm_arrowDiffeomorph`,
  `TauCeti.CotangentGroupoid.momentMap_arrowDiffeomorph`: the base point of the covector of an
  arrow is its label, its left translate to the identity is its source, and its moment map is its
  target.
* `TauCeti.CotangentGroupoid.arrowDiffeomorph_comp`: the composite of `(h, a)` and `(g, h • a)`
  is the covector `(g h, a)`.
* `TauCeti.CotangentGroupoid.isSymplecticGroupoid_symplecticForm`: `T*G ⇉ 𝔤*` is a symplectic
  groupoid.

## References

* A. Coste, P. Dazord and A. Weinstein, *Groupoïdes symplectiques*, Publications du Département
  de Mathématiques de Lyon 2A (1987), 1–62, Chapter II.
* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Examples 14.7 and 14.22.
-/

public section

noncomputable section

open CategoryTheory Module TauCeti.Lie
open scoped Manifold ContDiff TauCeti.ActionGroupoid

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

namespace CotangentBundle

/-- **Multiplication of covectors of a Lie group.** In the left trivialization, the covector
`(g h, b)` takes the value at `dm (v, w)`, for the multiplication `m` of `G`, which is the sum of
the values of `(g, Ad*_h b)` at `v` and of `(h, b)` at `w`. This is the multiplication
`(g, Ad*_h b) · (h, b) = (g h, b)` of the cotangent groupoid `T*G ⇉ 𝔤*`. -/
theorem leftTrivialization_snd_mfderiv_mul (g h : G) (b : CoadjointModule I G)
    (v : TangentSpace I g) (w : TangentSpace I h) :
    (leftTrivialization I G (g * h, CoadjointModule.of.symm b)).snd
        (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (g, h) (v, w)) =
      (leftTrivialization I G (g, CoadjointModule.of.symm (h • b))).snd v +
        (leftTrivialization I G (h, CoadjointModule.of.symm b)).snd w := by
  have key := leftMaurerCartanForm_apply_mfderiv_mul (I := I) g h v w
  simp only [leftMaurerCartanForm_apply] at key
  rw [leftTrivialization_snd_apply, leftTrivialization_snd_apply, leftTrivialization_snd_apply]
  exact (congrArg (CoadjointModule.of.symm b) key).trans ((map_add _ _ _).trans
    (congrArg (· + _) (CoadjointModule.of_symm_smul_apply h b _).symm))

end CotangentBundle

namespace CotangentGroupoid

variable (I G) in
/-- The arrows of the cotangent groupoid. The arrows of the action groupoid `G ⋉ 𝔤*` of the
coadjoint action, which are pairs of a label `g` and a source `a`, are identified with `T*G` by
sending `(g, a)` to the covector `a ∘ d(L_{g⁻¹})_g` at `g`
(`CotangentBundle.leftTrivialization`). -/
def arrowDiffeomorph :
    Quiver.Total (ActionCategory G (CoadjointModule I G)) ≃ₘ⟮I.prod 𝓘(ℝ, CoadjointModule I G),
      I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ CotangentBundle I G :=
  (ActionGroupoid.arrowDiffeomorph I 𝓘(ℝ, CoadjointModule I G) ∞ G (CoadjointModule I G)).trans
    (((Diffeomorph.refl I G ∞).prodCongr
      (CoadjointModule.of (I := I) (G := G)).symm.toDiffeomorph).trans
      (CotangentBundle.leftTrivialization I G))

/-- The covector of an arrow is the left-trivialized covector of its label and its source. -/
theorem arrowDiffeomorph_apply (f : Quiver.Total (ActionCategory G (CoadjointModule I G))) :
    arrowDiffeomorph I G f =
      CotangentBundle.leftTrivialization I G (f.hom.hom, CoadjointModule.of.symm f.left.back) := by
  simp only [arrowDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    ActionGroupoid.arrowDiffeomorph_apply]
  -- The middle factor is `id × of⁻¹`, applied to `(f.hom.hom, f.left.back)`. It is closed by `rfl`
  -- because `Diffeomorph.coe_trans` and `Diffeomorph.coe_prodCongr` do not match it: its manifold
  -- structures on `G × CoadjointModule I G` agree with theirs only after unfolding the synonym.
  rfl

/-- The arrow of a covector `z` is the arrow whose label is the base point of `z` and whose source
is the left trivialization of `z`, its translate to the identity. -/
theorem arrowDiffeomorph_symm_apply (z : CotangentBundle I G) :
    (arrowDiffeomorph I G).symm z =
      (ActionGroupoid.arrowDiffeomorph I 𝓘(ℝ, CoadjointModule I G) ∞ G (CoadjointModule I G)).symm
        (z.proj, CoadjointModule.of ((CotangentBundle.leftTrivialization I G).symm z).2) := by
  rw [← (arrowDiffeomorph I G).symm_apply_apply
    ((ActionGroupoid.arrowDiffeomorph I 𝓘(ℝ, CoadjointModule I G) ∞ G (CoadjointModule I G)).symm
      (z.proj, CoadjointModule.of ((CotangentBundle.leftTrivialization I G).symm z).2))]
  congr 1
  have hback : ∀ b : CoadjointModule I G,
      (ActionCategory.objEquiv G (CoadjointModule I G) b).back = b :=
    ActionCategory.coe_back
  rw [arrowDiffeomorph_apply, ActionGroupoid.arrowDiffeomorph_symm_apply_hom_hom,
    ActionGroupoid.arrowDiffeomorph_symm_apply_left, hback,
    ContinuousLinearEquiv.symm_apply_apply, ← CotangentBundle.leftTrivialization_symm_apply_fst,
    Prod.mk.eta, Diffeomorph.apply_symm_apply]

/-- The label of the arrow of a covector is its base point. -/
@[simp]
theorem arrowDiffeomorph_symm_apply_hom_hom (z : CotangentBundle I G) :
    ((arrowDiffeomorph I G).symm z).hom.hom = z.proj := by
  rw [arrowDiffeomorph_symm_apply, ActionGroupoid.arrowDiffeomorph_symm_apply_hom_hom]

/-- The source of the arrow of a covector is its left trivialization. -/
@[simp]
theorem arrowDiffeomorph_symm_apply_left (z : CotangentBundle I G) :
    ((arrowDiffeomorph I G).symm z).left = ActionCategory.objEquiv G (CoadjointModule I G)
      (CoadjointModule.of ((CotangentBundle.leftTrivialization I G).symm z).2) := by
  rw [arrowDiffeomorph_symm_apply, ActionGroupoid.arrowDiffeomorph_symm_apply_left]

/-- The covector of an arrow lies over its label. -/
@[simp]
theorem proj_arrowDiffeomorph (f : Quiver.Total (ActionCategory G (CoadjointModule I G))) :
    (arrowDiffeomorph I G f).proj = f.hom.hom := by
  rw [arrowDiffeomorph_apply, CotangentBundle.proj_leftTrivialization]

/-- The left trivialization of the covector of an arrow is the pair of its label and its source:
the source map of the cotangent groupoid is `α_g ↦ α_g ∘ d(L_g)_1`. -/
@[simp]
theorem leftTrivialization_symm_arrowDiffeomorph
    (f : Quiver.Total (ActionCategory G (CoadjointModule I G))) :
    (CotangentBundle.leftTrivialization I G).symm (arrowDiffeomorph I G f) =
      (f.hom.hom, CoadjointModule.of.symm f.left.back) := by
  rw [arrowDiffeomorph_apply, Diffeomorph.symm_apply_apply]

/-- **Multiplication in the left trivialization.** The composite of the arrows `(h, a)` and
`(g, h • a)` of the cotangent groupoid is the covector `(g h, a)`. -/
theorem arrowDiffeomorph_comp (a b : Quiver.Total (ActionCategory G (CoadjointModule I G)))
    (hab : a.right = b.left) :
    arrowDiffeomorph I G (a.comp b hab) =
      CotangentBundle.leftTrivialization I G
        (b.hom.hom * a.hom.hom, CoadjointModule.of.symm a.left.back) := by
  have h := ActionGroupoid.arrowDiffeomorph_comp I 𝓘(ℝ, CoadjointModule I G) ∞ G
    (CoadjointModule I G) a b hab
  rw [ActionGroupoid.arrowDiffeomorph_apply] at h
  obtain ⟨hh, hl⟩ := Prod.mk.inj h
  rw [arrowDiffeomorph_apply, hh, hl]

/-- The source of an arrow `b` composable after `a` is the coadjoint translate of the source of `a`
by the label of `a`. -/
private theorem arrowDiffeomorph_eq_of_right_eq_left
    (a b : Quiver.Total (ActionCategory G (CoadjointModule I G))) (hab : a.right = b.left) :
    arrowDiffeomorph I G b = CotangentBundle.leftTrivialization I G
      (b.hom.hom, CoadjointModule.of.symm (a.hom.hom • a.left.back)) := by
  have hb : b.left.back = a.right.back := congrArg ActionCategory.back hab.symm
  rw [arrowDiffeomorph_apply, hb, ActionGroupoid.right_back_eq_smul I 𝓘(ℝ, CoadjointModule I G) ∞,
    ActionGroupoid.arrowDiffeomorph_apply_fst, ActionGroupoid.arrowDiffeomorph_apply_snd]

/-- **The target is the moment map.** The target of an arrow is the value at its covector of the
moment map of the cotangent lift of left multiplication, the coadjoint translate `Ad*_g a` of its
source `a` by its label `g`. -/
@[simp]
theorem momentMap_arrowDiffeomorph (f : Quiver.Total (ActionCategory G (CoadjointModule I G))) :
    CotangentBundle.momentMap I G (arrowDiffeomorph I G f) =
      ((CoadjointModule.of.symm f.right.back : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) := by
  rw [arrowDiffeomorph_apply, CotangentBundle.momentMap_leftTrivialization,
    ActionGroupoid.right_back_eq_smul I 𝓘(ℝ, CoadjointModule I G) ∞,
    ActionGroupoid.arrowDiffeomorph_apply_fst, ActionGroupoid.arrowDiffeomorph_apply_snd,
    CoadjointModule.coe_of_symm_smul]

variable (I G) in
/-- The symplectic form of the cotangent groupoid: the canonical symplectic form `ω = -dλ` of
`T*G`, read on the arrows of `G ⋉ 𝔤*` through `TauCeti.CotangentGroupoid.arrowDiffeomorph`. -/
def symplecticForm :
    SmoothTwoForm (I.prod 𝓘(ℝ, CoadjointModule I G))
      (Quiver.Total (ActionCategory G (CoadjointModule I G))) :=
  SmoothForm.mpullback (arrowDiffeomorph I G) (arrowDiffeomorph I G).contMDiff
    (CotangentBundle.symplecticForm I G)

/-- The symplectic form of the cotangent groupoid is the pullback of the canonical symplectic
form of `T*G`. -/
theorem symplecticForm_def :
    symplecticForm I G = SmoothForm.mpullback (arrowDiffeomorph I G)
      (arrowDiffeomorph I G).contMDiff (CotangentBundle.symplecticForm I G) :=
  (rfl)

/-- The symplectic form of the cotangent groupoid is symplectic. -/
theorem isSymplectic_symplecticForm : (symplecticForm I G).IsSymplectic :=
  ((arrowDiffeomorph I G).isLocalDiffeomorph.isSymplectic_mpullback_iff
    (arrowDiffeomorph I G).surjective).2 CotangentBundle.isSymplectic_symplecticForm

variable [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology G]

variable (I G) in
/-- The composable pairs of arrows of the cotangent groupoid. -/
private abbrev ComposablePairs : Type _ :=
  {p : Quiver.Total (ActionCategory G (CoadjointModule I G)) ×
    Quiver.Total (ActionCategory G (CoadjointModule I G)) // p.1.right = p.2.left}

variable (I G) in
/-- The model space of the manifold of composable pairs of arrows of the cotangent groupoid. -/
private abbrev ComposablePairsModel : Type :=
  Fin (finrank ℝ (E × CoadjointModule I G) + finrank ℝ (E × CoadjointModule I G) -
    finrank ℝ (CoadjointModule I G)) → ℝ

/-- The label of the composite of a composable pair is the product `g h` of the labels, so its
differential factors through the differential of the multiplication of `G`. -/
private theorem mfderiv_hom_hom_mul :
    letI := IsLieGroupoid.composablePairsChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
    ∀ (p : ComposablePairs I G) (v : TangentSpace 𝓘(ℝ, ComposablePairsModel I G) p),
      mfderiv 𝓘(ℝ, ComposablePairsModel I G) I
          (fun p : ComposablePairs I G ↦ p.val.2.hom.hom * p.val.1.hom.hom) p v =
        mfderiv (I.prod I) I (fun q : G × G ↦ q.1 * q.2) (p.val.2.hom.hom, p.val.1.hom.hom)
          (mfderiv 𝓘(ℝ, ComposablePairsModel I G) I
              (fun p : ComposablePairs I G ↦ p.val.2.hom.hom) p v,
            mfderiv 𝓘(ℝ, ComposablePairsModel I G) I
              (fun p : ComposablePairs I G ↦ p.val.1.hom.hom) p v) := by
  intro p v
  let := IsLieGroupoid.composablePairsChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
  have := IsLieGroupoid.isManifold_composablePairs 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
  have hL₁ := (ActionGroupoid.contMDiff_productLabel I 𝓘(ℝ, CoadjointModule I G) ∞ G
    (CoadjointModule I G)).comp
    (IsLieGroupoid.isSubmersion_fst_composablePairs 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))).contMDiff
  have hL₂ := (ActionGroupoid.contMDiff_productLabel I 𝓘(ℝ, CoadjointModule I G) ∞ G
    (CoadjointModule I G)).comp
    (IsLieGroupoid.isSubmersion_snd_composablePairs 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))).contMDiff
  refine (mfderiv_comp_apply p (g := fun q : G × G ↦ q.1 * q.2)
    (f := fun q : ComposablePairs I G ↦ (q.val.2.hom.hom, q.val.1.hom.hom))
    ((contMDiff_mul I ∞).mdifferentiableAt (by simp))
    (((hL₂.prodMk hL₁) p).mdifferentiableAt (by simp)) v).trans ?_
  have hpair := MDifferentiableAt.mfderiv_prod
    (f := fun q : ComposablePairs I G ↦ q.val.2.hom.hom)
    (g := fun q : ComposablePairs I G ↦ q.val.1.hom.hom)
    ((hL₂ p).mdifferentiableAt (by simp)) ((hL₁ p).mdifferentiableAt (by simp))
  exact congrArg (mfderiv (I.prod I) I (fun q : G × G ↦ q.1 * q.2) _)
    ((congrArg (· v) hpair).trans (ContinuousLinearMap.prod_apply _ _ _))

/-- **The Liouville form is multiplicative.** On composable pairs of arrows of the cotangent
groupoid, the Liouville form `λ` of `T*G` satisfies `m^* λ = pr₁^* λ + pr₂^* λ`. -/
private theorem mpullback_comp_mpullback_liouvilleForm :
    letI := IsLieGroupoid.composablePairsChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
    haveI := IsLieGroupoid.isManifold_composablePairs 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
    SmoothForm.mpullback
        (fun p : ComposablePairs I G ↦ p.val.1.comp p.val.2 p.property)
        (IsLieGroupoid.contMDiff_comp_composablePairs 𝓘(ℝ, CoadjointModule I G)
          (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G)))
        (SmoothForm.mpullback (arrowDiffeomorph I G) (arrowDiffeomorph I G).contMDiff
          (CotangentBundle.liouvilleForm I G)) =
      SmoothForm.mpullback (fun p : ComposablePairs I G ↦ p.val.1)
          (IsLieGroupoid.isSubmersion_fst_composablePairs 𝓘(ℝ, CoadjointModule I G)
            (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))).contMDiff
          (SmoothForm.mpullback (arrowDiffeomorph I G) (arrowDiffeomorph I G).contMDiff
            (CotangentBundle.liouvilleForm I G)) +
        SmoothForm.mpullback (fun p : ComposablePairs I G ↦ p.val.2)
          (IsLieGroupoid.isSubmersion_snd_composablePairs 𝓘(ℝ, CoadjointModule I G)
            (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))).contMDiff
          (SmoothForm.mpullback (arrowDiffeomorph I G) (arrowDiffeomorph I G).contMDiff
            (CotangentBundle.liouvilleForm I G)) := by
  let := IsLieGroupoid.composablePairsChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
  have := IsLieGroupoid.isManifold_composablePairs 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
  have hm := IsLieGroupoid.contMDiff_comp_composablePairs 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
  have h₁ := (IsLieGroupoid.isSubmersion_fst_composablePairs 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))).contMDiff
  have h₂ := (IsLieGroupoid.isSubmersion_snd_composablePairs 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))).contMDiff
  have hΨ := (arrowDiffeomorph I G).contMDiff
  -- Read the three covectors in the left trivialization: the product of the composable pair
  -- `((h, a), (g, h • a))` is `(g h, a)`.
  have hFm : arrowDiffeomorph I G ∘ (fun p : ComposablePairs I G ↦
      p.val.1.comp p.val.2 p.property) = fun p ↦
      CotangentBundle.leftTrivialization I G
        (p.val.2.hom.hom * p.val.1.hom.hom, CoadjointModule.of.symm p.val.1.left.back) :=
    funext fun p ↦ arrowDiffeomorph_comp p.val.1 p.val.2 p.property
  have hF₁ : arrowDiffeomorph I G ∘ (fun p : ComposablePairs I G ↦ p.val.1) = fun p ↦
      CotangentBundle.leftTrivialization I G
        (p.val.1.hom.hom, CoadjointModule.of.symm p.val.1.left.back) :=
    funext fun p ↦ arrowDiffeomorph_apply p.val.1
  have hF₂ : arrowDiffeomorph I G ∘ (fun p : ComposablePairs I G ↦ p.val.2) = fun p ↦
      CotangentBundle.leftTrivialization I G
        (p.val.2.hom.hom, CoadjointModule.of.symm (p.val.1.hom.hom • p.val.1.left.back)) :=
    funext fun p ↦ arrowDiffeomorph_eq_of_right_eq_left p.val.1 p.val.2 p.property
  -- Transport the smoothness of the three composites to their left-trivialized forms once.
  have hΨm := hFm ▸ hΨ.comp hm
  have hΨ₁ := hF₁ ▸ hΨ.comp h₁
  have hΨ₂ := hF₂ ▸ hΨ.comp h₂
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ hΨm hFm,
    SmoothForm.mpullback_congr _ hΨ₁ hF₁, SmoothForm.mpullback_congr _ hΨ₂ hF₂]
  ext p v
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  -- Each of the three forms evaluates through the label of the arrow it reads.
  rw [CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq
      (g := fun p ↦ p.val.2.hom.hom * p.val.1.hom.hom)
      (fun p ↦ CotangentBundle.proj_leftTrivialization _)
      ((hΨm p).mdifferentiableAt (by simp)),
    CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq
      (g := fun p ↦ p.val.1.hom.hom) (fun p ↦ CotangentBundle.proj_leftTrivialization _)
      ((hΨ₁ p).mdifferentiableAt (by simp)),
    CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq
      (g := fun p ↦ p.val.2.hom.hom) (fun p ↦ CotangentBundle.proj_leftTrivialization _)
      ((hΨ₂ p).mdifferentiableAt (by simp))]
  rw [mfderiv_hom_hom_mul p (v 0)]
  exact (CotangentBundle.leftTrivialization_snd_mfderiv_mul _ _ _ _ _).trans (add_comm _ _)

/-- **The canonical symplectic form of `T*G` is multiplicative** on the cotangent groupoid
`T*G ⇉ 𝔤*`. -/
theorem isMultiplicative_symplecticForm :
    (symplecticForm I G).IsMultiplicative 𝓘(ℝ, CoadjointModule I G) := by
  -- The form is `-dλ` for the pullback `λ` of the Liouville form, which is multiplicative.
  have hΩ : symplecticForm I G = -mextDerivₗ (I.prod 𝓘(ℝ, CoadjointModule I G)) 1
      (SmoothForm.mpullback (arrowDiffeomorph I G) (arrowDiffeomorph I G).contMDiff
        (CotangentBundle.liouvilleForm I G)) := by
    rw [symplecticForm_def, CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, map_neg,
      SmoothForm.mextDerivₗ_mpullback]
  let := IsLieGroupoid.composablePairsChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
  have := IsLieGroupoid.isManifold_composablePairs 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (ActionCategory G (CoadjointModule I G))
  rw [SmoothTwoForm.isMultiplicative_iff_mpullback, hΩ, map_neg, map_neg, map_neg,
    ← SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mextDerivₗ_mpullback,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_comp_mpullback_liouvilleForm, map_add, neg_add]

/-- **The cotangent groupoid of a Lie group is a symplectic groupoid.** The canonical symplectic
form of `T*G`, read on the arrows of the action groupoid `G ⋉ 𝔤*` of the coadjoint action, is
multiplicative and symplectic. -/
theorem isSymplecticGroupoid_symplecticForm :
    (symplecticForm I G).IsSymplecticGroupoid 𝓘(ℝ, CoadjointModule I G) where
  isSymplectic := isSymplectic_symplecticForm
  isMultiplicative := isMultiplicative_symplecticForm

end CotangentGroupoid

end TauCeti
