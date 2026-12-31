/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.AffineSpace
public import TauCeti.AlgebraicGeometry.Frobenius.Twist
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Restrict

/-!
# The relative Frobenius of a smooth morphism is finite locally free

Let `p` be a prime, `S` a scheme in which `p` vanishes and `π : X ⟶ S` a smooth morphism. The
relative Frobenius `F_{X/S} : X ⟶ X^{(p)} = X ×_{S, F_S} S` is finite, flat and locally of finite
presentation, that is, finite locally free. Finiteness and local finite presentation need only that
`π` is locally of finite presentation (`AlgebraicGeometry.Scheme.Hom.isFinite_relativeFrobenius`,
`AlgebraicGeometry.Scheme.Hom.locallyOfFinitePresentation_relativeFrobenius`); this file proves
flatness, and that `F_{X/S}` has constant rank `p ^ n` if `π` is smooth of relative dimension `n`.
For the affine line this is the basis `1, t, …, t ^ (p - 1)` of `𝒪_S[t]` over `𝒪_S[t ^ p]`; in
particular the rank is `p`, not `1`, even though `F_{X/S}` is a homeomorphism.

Near every point, a smooth morphism is étale over an affine space `𝔸(Fin n; S)`
(`AlgebraicGeometry.Smooth.exists_etale_affineSpace`). The open subschemes `V` of `X` carrying
such étale coordinates cover `X`, and their Frobenius twists `V^{(p)}` cover `X^{(p)}`. Over
`V^{(p)}` the relative Frobenius of `X` is that of `V`, because `V ⟶ X` is étale
(`AlgebraicGeometry.Scheme.Hom.isPullback_relativeFrobenius_of_etale`), and the relative Frobenius
of a scheme étale over `𝔸(Fin n; S)` is flat of rank `p ^ n`
(`AlgebraicGeometry.AffineSpace.flat_relativeFrobenius_of_etale`,
`AlgebraicGeometry.AffineSpace.finrank_relativeFrobenius_of_etale`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.flat_relativeFrobenius_of_smooth` and
  `AlgebraicGeometry.Scheme.Hom.flat_iterateRelativeFrobenius_of_smooth`: for smooth `π`, the
  relative Frobenius and its iterates are flat. They are finite and locally of finite presentation
  for every `π` locally of finite presentation
  (`AlgebraicGeometry.Scheme.Hom.isFinite_iterateRelativeFrobenius`,
  `AlgebraicGeometry.Scheme.Hom.locallyOfFinitePresentation_iterateRelativeFrobenius`).
* `AlgebraicGeometry.Scheme.Hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension`: for `π`
  smooth of relative dimension `n`, the relative Frobenius has constant rank `p ^ n`.
* `AlgebraicGeometry.Scheme.Hom.finrank_relativeFrobenius_of_smooth`: for smooth `π` of relative
  dimension `d x` near each point `x`, the rank at the point corresponding to `x` is `p ^ d x`.
* `Scheme.Hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension_fromSpecResidueField`:
  for finite flat relative Frobenius, the rank at points over `s` is `p ^ n` if the fibre over
  `s` is smooth of dimension `n`.
* `AlgebraicGeometry.Scheme.Hom.finrank_iterateRelativeFrobenius_of_smoothOfRelativeDimension`: the
  `n`-fold relative Frobenius of a smooth morphism of relative dimension `d` has constant rank
  `p ^ (d * n)`.

## References

* The Stacks Project, [Tag 0CC6](https://stacks.math.columbia.edu/tag/0CC6), Frobenii.
* The Stacks Project, [Tag 054L](https://stacks.math.columbia.edu/tag/054L), étale coordinates
  on smooth morphisms.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (π : X ⟶ S) {p : ℕ} [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

variable [Smooth π]

/-- **The relative Frobenius of a smooth morphism is flat.** -/
instance flat_relativeFrobenius_of_smooth : Flat (π.relativeFrobenius p hS) := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Flat)
  choose V _ hxV n g hg using Smooth.exists_etale_affineSpace π
  let 𝒰 := X.openCoverOfIsOpenCover V
    (top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩)
  let g' (i : 𝒰.I₀) : 𝒰.X i ⟶ 𝔸(ULift.{u} (Fin (n i)); S) := g i
  have (i : 𝒰.I₀) : Etale (g' i) := (hg i).1
  exact of_openCover_relativeFrobenius π hS @Flat 𝒰 fun i ↦
    AffineSpace.flat_relativeFrobenius_of_etale hS (g' i) (hg i).2

omit [Smooth π] in
/-- **The relative Frobenius of a smooth morphism of relative dimension `n` has rank `p ^ n`.**
If `π : X ⟶ S` is smooth of relative dimension `n` over a scheme `S` in which `p` vanishes, then
its relative Frobenius `X ⟶ X^{(p)}`, which is finite locally free, has constant rank `p ^ n`. -/
theorem finrank_relativeFrobenius_of_smoothOfRelativeDimension (n : ℕ)
    [SmoothOfRelativeDimension n π] :
    (π.relativeFrobenius p hS).finrank = fun _ ↦ p ^ n := by
  have : Smooth π := SmoothOfRelativeDimension.smooth n π
  choose V _ hxV g hg using SmoothOfRelativeDimension.exists_etale_affineSpace π n
  let 𝒰 := X.openCoverOfIsOpenCover V
    (top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩)
  let g' (i : 𝒰.I₀) : 𝒰.X i ⟶ 𝔸(ULift.{u} (Fin n); S) := g i
  have (i : 𝒰.I₀) : Etale (g' i) := (hg i).1
  simpa using finrank_relativeFrobenius_of_openCover π hS 𝒰 g' fun i ↦ (hg i).2

omit [Smooth π] in
/-- **The rank of the relative Frobenius near a point.** Let the relative Frobenius of `π : X ⟶ S`
be finite and flat, and let the restriction of `π` to an open subscheme `V` of `X` be smooth of
relative dimension `n`. Then the relative Frobenius of `X` has rank `p ^ n` at every point of the
twist `X^{(p)}` that lies over `V`. -/
theorem finrank_relativeFrobenius_apply_of_fst_mem [Flat (π.relativeFrobenius p hS)]
    [IsFinite (π.relativeFrobenius p hS)] (V : X.Opens) (n : ℕ)
    [SmoothOfRelativeDimension n (V.ι ≫ π)] (y : ↥(pullback π (S.frobenius p hS)))
    (hy : pullback.fst π (S.frobenius p hS) y ∈ V) :
    (π.relativeFrobenius p hS).finrank y = p ^ n := by
  have h := (isPullback_relativeFrobenius_of_etale hS π V.ι rfl).flip
  -- The twist of `V` maps onto the part of the twist of `X` over `V`.
  obtain ⟨z, rfl⟩ : y ∈ Set.range (pullback.map (V.ι ≫ π) (S.frobenius p hS) π (S.frobenius p hS)
      V.ι (𝟙 S) (𝟙 S) (by simp) (by simp)) := by
    rw [Scheme.Pullback.range_map, Scheme.Opens.range_ι]
    exact ⟨hy, pullback.snd π (S.frobenius p hS) y, by simp⟩
  rw [← finrank_of_isPullback _ _ _ _ h,
    finrank_relativeFrobenius_of_smoothOfRelativeDimension _ hS n]

omit [Smooth π] in
/-- **The rank of the relative Frobenius of a smooth morphism.** Let `π : X ⟶ S` be smooth of
relative dimension `d x` on a neighborhood of each point `x` of `X`. The relative Frobenius of `X`,
which is finite locally free, has rank `p ^ d x` at the point of the twist `X^{(p)}` that
corresponds to `x`. The relative dimension may vary with `x`. -/
theorem finrank_relativeFrobenius_of_smooth (d : X → ℕ)
    (hd : ∀ x, ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension (d x) (V.ι ≫ π)) :
    (π.relativeFrobenius p hS).finrank =
      fun y ↦ p ^ d (pullback.fst π (S.frobenius p hS) y) := by
  choose V hV hVd using hd
  have : IsZariskiLocalAtSource @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : Smooth π :=
    IsZariskiLocalAtSource.of_forall_exists_ι_comp fun x ↦
      ⟨V x, hV x, have := hVd x; SmoothOfRelativeDimension.smooth (d x) _⟩
  ext y
  have := hVd (pullback.fst π (S.frobenius p hS) y)
  exact π.finrank_relativeFrobenius_apply_of_fst_mem hS (V _) _ y (hV _)

omit [Smooth π] in
/-- If relative Frobenius is finite flat and the fibre over `s` is smooth of relative dimension
`n`, then relative Frobenius has rank `p ^ n` at every point of the twist over `s`. -/
theorem finrank_relativeFrobenius_of_smoothOfRelativeDimension_fromSpecResidueField
    [Flat (π.relativeFrobenius p hS)] [IsFinite (π.relativeFrobenius p hS)]
    (s : S) (n : ℕ) [SmoothOfRelativeDimension n (pullback.snd π (S.fromSpecResidueField s))]
    (x : ↥(pullback π (S.frobenius p hS))) (hx : pullback.snd π (S.frobenius p hS) x = s) :
    (π.relativeFrobenius p hS).finrank x = p ^ n := by
  let f := S.fromSpecResidueField s
  let t : Spec (S.residueField s) := IsLocalRing.closedPoint _
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback
    (π.isPullback_frobeniusTwistMap hS f) x t
    ((S.fromSpecResidueField_apply s t).trans hx.symm).symm
  have h := Scheme.Hom.finrank_of_isPullback _ _ _ _
    (π.isPullback_relativeFrobenius hS f).flip y
  rw [hy] at h
  exact h.symm.trans (congrFun (Scheme.Hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension
    (pullback.snd π f) (Scheme.natCast_eq_zero_of_hom f hS) n) y)

section Iterate

variable (p) (n : ℕ)

/-- **The iterated relative Frobenius of a smooth morphism is flat.** -/
instance flat_iterateRelativeFrobenius_of_smooth : Flat (π.iterateRelativeFrobenius p hS n) := by
  induction n with
  | zero => infer_instance
  | succ n ih => rw [iterateRelativeFrobenius_succ]; infer_instance

omit [Smooth π] in
/-- **The `n`-fold relative Frobenius of a smooth morphism of relative dimension `d` has rank
`p ^ (d * n)`.** -/
theorem finrank_iterateRelativeFrobenius_of_smoothOfRelativeDimension (d : ℕ)
    [SmoothOfRelativeDimension d π] :
    (π.iterateRelativeFrobenius p hS n).finrank = fun _ ↦ p ^ (d * n) := by
  have : Smooth π := SmoothOfRelativeDimension.smooth d π
  induction n with
  | zero =>
    funext x
    simp [finrank_eq_one_of_isIso]
  | succ n ih =>
    funext x
    obtain ⟨y, rfl⟩ := (π.iterateFrobeniusTwistSuccIso p hS n).hom.surjective x
    rw [iterateRelativeFrobenius_succ, finrank_comp _ _ (congrFun ih), finrank_comp_right_of_isIso,
      finrank_relativeFrobenius_of_smoothOfRelativeDimension _ hS d, ← pow_add, Nat.mul_succ]

end Iterate

end AlgebraicGeometry.Scheme.Hom
