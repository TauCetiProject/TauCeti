/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.PoleBound
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Over
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# Pole bounds on the Beilinson–Drinfeld Grassmannian are closed conditions

Let `f : X ⟶ B` be separated and smooth of relative dimension one. The Beilinson–Drinfeld
Grassmannian of `GL_n` has the subfunctors `bdGrassmannianBounded f p n a b`, where the
modifications and their inverses have poles bounded by the multiples `∑ a_i Γ_{x_i}` and
`∑ b_i Γ_{x_i}` of the graphs of the legs. On test schemes `T` for which `T ×_B X` is quasi-compact,
the Grassmannian is the increasing union of these subfunctors. This file proves that the inclusions
between these subfunctors are closed immersions, as required for the ind-scheme structure of the
Grassmannian. Representability of the subfunctors themselves is not proved here.

Explicitly, let `c` be a point of the Grassmannian over a scheme `T` whose poles are bounded by some
multiplicities `a'` and `b'`; this holds for every point over a quasi-compact scheme if `f` is
quasi-compact. Then for all `a` and `b` there is a closed subscheme of `T` through which a morphism
`T' ⟶ T` factors exactly when the pullback of `c` to `T'` has poles bounded by `a` and `b`. The
scheme `T'` is arbitrary, and in particular may be nonreduced.

## Main declarations

* `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.IsPoleBounded.exists_forall_map_iff`,
  `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.exists_forall_isPoleBounded_map_iff`: the closed
  subscheme of the base where a point has poles bounded by `a` and `b`;
* `TauCeti.AlgebraicGeometry.relative_isClosedImmersion_homOfLe_bdGrassmannianBounded`: the
  inclusions between the subfunctors with bounded poles are closed immersions;
* `TauCeti.AlgebraicGeometry.relative_isClosedImmersion_lift_bdGrassmannianUnit`: the unit section
  is a closed immersion into each of these subfunctors;
* `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.IsPoleBounded.map_iff`: bounds on the poles can be
  tested after a scheme-theoretically dominant base change.

## References

* A. Beilinson, V. Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
  Section 5.3.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 1.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry BDGrassmannian

universe w u

variable {B X : Scheme.{u}} {f : X ⟶ B} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  {I : Type w} [Fintype I] {k : ℕ} {p : I → Fin k} {n : ℕ} {T T' : Over B} {a a' b b' : I → ℕ}

namespace BDGrassmannian

/-- **Bounds on poles are closed conditions.** Let `c` be a point of the Beilinson–Drinfeld
Grassmannian over `T` with poles bounded by some multiplicities `a'` and `b'`. For all `a` and `b`
there is an ideal sheaf `K` on `T` such that the pullback of `c` along `φ : T' ⟶ T` has poles
bounded by `a` and `b` if and only if `φ` factors through `V(K)`. -/
theorem Point.IsPoleBounded.exists_forall_map_iff {c : Point f p n T} (hc : c.IsPoleBounded a' b')
    (a b : I → ℕ) : ∃ K : T.left.IdealSheafData, ∀ ⦃T' : Over B⦄ (φ : T' ⟶ T),
      (c.map φ).IsPoleBounded a b ↔ K ≤ φ.left.ker := by
  have := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨x, C, rfl⟩ := c.exists_mk_eq
  have hx := isRelativeEffectiveCartier_legsIdeal p x
  have hC : ModificationChain.isPoleBounded (legsIdeal p x a * legsIdeal p x a')
      (legsIdeal p x b * legsIdeal p x b') C.toModificationChain := by
    have h := Point.isPoleBounded_mk.mp <|
      hc.mono (le_add_of_nonneg_left (zero_le : 0 ≤ a)) (le_add_of_nonneg_left (zero_le : 0 ≤ b))
    rwa [funext (legsIdeal_add p x a a'), funext (legsIdeal_add p x b b')] at h
  have (a : I → ℕ) (j : Fin k) :=
    locallyOfFinitePresentation_subschemeι_comp_of_isEffectiveCartier
      (hx a j).isEffectiveCartier (f := pullback.fst T.hom f)
  obtain ⟨K, hK⟩ := ModificationChain.exists_forall_isPoleBounded_pullback_iff (hx a') (hx b') hC
  refine ⟨K, fun T' φ ↦ ?_⟩
  rw [Point.map_mk, Point.isPoleBounded_mk, baseChange_def, funext (legsIdeal_comp p φ x a),
    funext (legsIdeal_comp p φ x b)]
  exact hK (isPullback_baseChangeMap f φ) _

/-- Let `c` be a point of the Beilinson–Drinfeld Grassmannian over `T`, with `T ×_B X`
quasi-compact. For all multiplicities `a` and `b` there is an ideal sheaf `K` on `T` such that the
pullback of `c` along `φ : T' ⟶ T` has poles bounded by `a` and `b` if and only if `φ` factors
through `V(K)`. -/
theorem Point.exists_forall_isPoleBounded_map_iff [CompactSpace ↥(pullback T.hom f)]
    (c : Point f p n T) (a b : I → ℕ) : ∃ K : T.left.IdealSheafData, ∀ ⦃T' : Over B⦄
      (φ : T' ⟶ T), (c.map φ).IsPoleBounded a b ↔ K ≤ φ.left.ker := by
  obtain ⟨m, hm⟩ := (eventually_mem_bdGrassmannianBounded (T := .op T) c).exists
  exact Point.IsPoleBounded.exists_forall_map_iff (mem_bdGrassmannianBounded_obj_iff.mp hm) a b

end BDGrassmannian

section Functor

variable (f p n)

/-- For a point `c` with poles bounded by `a'` and `b'`, the image of `c` along `φ : T' ⟶ T` in the
functor of such points has poles bounded by `a` and `b` if and only if `Point.map φ` of `c` does. -/
private lemma map_mem_preimage_bdGrassmannianBounded_iff
    (c : (bdGrassmannianBounded f p n a' b').toFunctor.obj (.op T)) (φ : T' ⟶ T) :
    (bdGrassmannianBounded f p n a' b').toFunctor.map φ.op c ∈
        ((bdGrassmannianBounded f p n a b).preimage (Subfunctor.ι _)).obj (.op T') ↔
      Point.IsPoleBounded a b (Point.map φ c.val) := by
  rw [Subfunctor.mem_preimage_ι_obj_iff, Subfunctor.toFunctor_map_val,
    mem_bdGrassmannianBounded_obj_iff]
  -- By definition, the Grassmannian acts on `φ.op` by `Point.map φ`. After rewriting with
  -- `bdGrassmannian_map`, `TypeCat.ofHom_apply` does not apply: the body of `Point` is not exposed.
  exact Iff.rfl

/-- Regard the points with poles bounded by `a'` and `b'` as a functor `G'`. A monomorphism to `G'`
whose range consists of the points with poles bounded by `a` and `b` is a closed immersion. -/
private lemma relative_isClosedImmersion_of_range_eq {G : (Over B)ᵒᵖ ⥤ Type (max w (u + 1))}
    (i : G ⟶ (bdGrassmannianBounded f p n a' b').toFunctor) [Mono i]
    (hi : Subfunctor.range i = (bdGrassmannianBounded f p n a b).preimage (Subfunctor.ι _)) :
    (MorphismProperty.over (X := B) @IsClosedImmersion).relative
      uliftYoneda.{max w (u + 1)} i := by
  refine relative_isClosedImmersion_iff_exists_le_ker.mpr fun T c ↦ ?_
  obtain ⟨K, hK⟩ := (mem_bdGrassmannianBounded_obj_iff.mp c.property).exists_forall_map_iff a b
  refine ⟨K, fun T' φ ↦ ?_⟩
  rw [hi, map_mem_preimage_bdGrassmannianBounded_iff, hK φ]

/-- **The inclusions between the subfunctors with bounded poles are closed immersions**: for
`a ≤ a'` and `b ≤ b'`, the inclusion of the points of the Beilinson–Drinfeld Grassmannian with poles
bounded by `a` and `b` into those with poles bounded by `a'` and `b'` is representable by closed
immersions of schemes. -/
theorem relative_isClosedImmersion_homOfLe_bdGrassmannianBounded (ha : a ≤ a') (hb : b ≤ b') :
    (MorphismProperty.over (X := B) @IsClosedImmersion).relative uliftYoneda.{max w (u + 1)}
      (Subfunctor.homOfLe (bdGrassmannianBounded_mono f p n ha hb)) :=
  relative_isClosedImmersion_of_range_eq f p n _ (Subfunctor.range_homOfLe _)

/-- **The unit section is a closed immersion** from the fibre power of `X` indexed by `I` into the
points of the Beilinson–Drinfeld Grassmannian with poles bounded by `a` and `b`. -/
theorem relative_isClosedImmersion_lift_bdGrassmannianUnit (a b : I → ℕ) :
    (MorphismProperty.over (X := B) @IsClosedImmersion).relative uliftYoneda.{max w (u + 1)}
      (Subfunctor.lift (bdGrassmannianUnit f p n)
        (range_bdGrassmannianUnit_le_bdGrassmannianBounded f p n a b)) := by
  have : Mono (bdGrassmannianUnit f p n) :=
    mono_of_mono_fac (bdGrassmannianUnit_comp_bdGrassmannianLegs f p n)
  have : Mono (Subfunctor.lift (bdGrassmannianUnit f p n)
      (range_bdGrassmannianUnit_le_bdGrassmannianBounded f p n a b)) :=
    mono_of_mono_fac (Subfunctor.lift_ι _ _)
  exact relative_isClosedImmersion_of_range_eq f p n _
    (by rw [Subfunctor.range_lift, bdGrassmannianBounded_zero])

end Functor

/-- **Bounds on poles descend.** Let `c` be a point of the Beilinson–Drinfeld Grassmannian over `T`
which has some bound on its poles, and let `φ : T' ⟶ T` be scheme-theoretically dominant, for
instance faithfully flat and quasi-compact. If the pullback of `c` along `φ` has poles bounded by
`a` and `b`, then so does `c`. -/
theorem BDGrassmannian.Point.IsPoleBounded.map_iff {c : Point f p n T}
    (hc : c.IsPoleBounded a' b') (φ : T' ⟶ T) [IsSchemeTheoreticallyDominant φ.left] :
    (c.map φ).IsPoleBounded a b ↔ c.IsPoleBounded a b := by
  have hc' : c ∈ (bdGrassmannianBounded f p n (a + a') (b + b')).obj (.op T) :=
    mem_bdGrassmannianBounded_obj_iff.mpr <|
      hc.mono (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_left zero_le)
  have h := map_mem_range_iff_of_relative_isClosedImmersion
    (relative_isClosedImmersion_homOfLe_bdGrassmannianBounded f p n (a := a) (a' := a + a')
      (b := b) (b' := b + b') (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le))
    φ ⟨c, hc'⟩
  rwa [Subfunctor.range_homOfLe, map_mem_preimage_bdGrassmannianBounded_iff,
    Subfunctor.mem_preimage_ι_obj_iff, mem_bdGrassmannianBounded_obj_iff] at h

end TauCeti.AlgebraicGeometry
