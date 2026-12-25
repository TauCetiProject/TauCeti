/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Components
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.CommonDeterminant
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.Connected.Pi
import TauCeti.Topology.ConnectedComponents

/-!
# Connected components of products of real general linear groups

Two invertible real matrices lie in the same connected component of `GL(n, ℝ)` exactly when their
determinants have the same sign
(`Matrix.GeneralLinearGroup.mem_connectedComponent_iff_det_mul_pos`). This file counts the
connected components of two groups built from it.

* A product `ι → GL(n, ℝ)`: two tuples lie in the same component exactly when their determinants
  have the same sign in every coordinate, so for `n` nonempty there are `2 ^ |ι|` components,
  indexed by the signs of the `|ι|` determinants.
* The subgroup of tuples with a common determinant
  (`Matrix.GeneralLinearGroup.commonDeterminantSubgroup`): two such tuples lie in the same component
  exactly when their common determinants have the same sign, so for `ι` and `n` nonempty there are
  exactly two components. Rescaling one column of every coordinate so that its determinant becomes
  that of a fixed coordinate is a continuous retraction of `ι → GL(n, ℝ)` onto the subgroup, so
  the subgroup meets each component of the product in a connected set.

Through a continuous splitting `A ≃A[ℝ] (ι → ℝ)` of a real algebra the same counts hold for
`GL(n, A)` and for the pairs `(g, t) ∈ GL(n, A) × ℝˣ` with `det g = t`. For a totally real number
field `F` of degree `d` and `A = F ⊗_ℚ ℝ ≃ ℝ^d`, these are the real points of the Hilbert groups
`G = Res_{F/ℚ} GL₂` and `G* = G ×_{Res_{F/ℚ} 𝔾ₘ} 𝔾ₘ`: so `G(ℝ)` has `2 ^ d` connected components,
indexed by the signs of the determinants at the `d` real places, and `G*(ℝ)` has exactly two,
indexed by the sign of the common determinant.

## Main results

* `Matrix.GeneralLinearGroup.mem_connectedComponent_pi_iff_det_mul_pos`,
  `Matrix.GeneralLinearGroup.natCard_connectedComponents_pi_real`: the components of
  `ι → GL(n, ℝ)`, of which there are `2 ^ |ι|`.
* `Matrix.GeneralLinearGroup.mem_connectedComponent_commonDeterminantSubgroup_iff`,
  `Matrix.GeneralLinearGroup.natCard_connectedComponents_commonDeterminantSubgroup_real`: the
  components of the common-determinant subgroup, of which there are two.
* `Matrix.GeneralLinearGroup.mem_connectedComponent_iff_forall_mul_pos_of_continuousAlgEquiv`,
  `Matrix.GeneralLinearGroup.natCard_connectedComponents_of_continuousAlgEquiv`: the components of
  `GL(n, A)` for a split real algebra `A ≃A[ℝ] (ι → ℝ)`.
* `Matrix.GeneralLinearGroup.mem_connectedComponent_detScalarEqLocus_iff`,
  `Matrix.GeneralLinearGroup.natCard_connectedComponents_detScalarEqLocus`: the components of
  the pairs `(g, t)` with `det g = t`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, Example 5.24.
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-! ### Products of real general linear groups -/

/-- **The connected components of `ι → GL(n, ℝ)`**: two tuples of invertible real matrices lie in
the same connected component exactly when, in every coordinate, their determinants have the same
sign. -/
theorem mem_connectedComponent_pi_iff_det_mul_pos {g h : ι → GL n ℝ} :
    h ∈ connectedComponent g ↔ ∀ i, 0 < (det (g i) : ℝ) * (det (h i) : ℝ) := by
  simp only [connectedComponent_pi, Set.mem_univ_pi, mem_connectedComponent_iff_det_mul_pos]

/-- **`ι → GL(n, ℝ)` has `2 ^ |ι|` connected components** for nonempty `n`, indexed by the signs of
the determinants of the coordinates. -/
theorem natCard_connectedComponents_pi_real [Finite ι] [Nonempty n] :
    Nat.card (ConnectedComponents (ι → GL n ℝ)) = 2 ^ Nat.card ι := by
  rw [Nat.card_congr ConnectedComponents.piEquiv, Nat.card_fun, natCard_connectedComponents_real]

/-! ### The common-determinant subgroup -/

/-- **The connected components of the common-determinant subgroup**: two tuples of invertible real
matrices with a common determinant lie in the same connected component of
`commonDeterminantSubgroup ι` exactly when their determinants have the same sign, that is, exactly
when they lie in the same connected component of `ι → GL(n, ℝ)`. -/
theorem mem_connectedComponent_commonDeterminantSubgroup_iff
    {g h : commonDeterminantSubgroup ι (R := ℝ) (n := n)} :
    h ∈ connectedComponent g ↔ ∀ i, 0 < (det (g.val i) : ℝ) * (det (h.val i) : ℝ) := by
  refine ⟨fun hgh ↦ mem_connectedComponent_pi_iff_det_mul_pos.1
    (continuous_subtypeVal.mapsTo_connectedComponent g hgh), fun hgh ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim h g]
    exact mem_connectedComponent
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · rw [Subsingleton.elim h g]
    exact mem_connectedComponent
  -- Rescale the column `j₀` of every coordinate of `k` so that its determinant becomes that of the
  -- coordinate `i₀`: this is a continuous map `Φ` from `ι → GL(n, ℝ)` into the subgroup, which
  -- fixes the subgroup, so it maps the component of `g` in the product into its component in the
  -- subgroup.
  let Φ : (ι → GL n ℝ) → commonDeterminantSubgroup ι (R := ℝ) (n := n) := fun k ↦
    ⟨fun i ↦ k i * GeneralLinearGroup.diagonal (Pi.mulSingle j₀ (det (k i₀) / det (k i))),
      mem_commonDeterminantSubgroup_iff.2 fun i j ↦ by
        simp only [map_mul, TauCeti.det_diagGL_mulSingle, mul_div_cancel]⟩
  have hΦ : Continuous Φ := by
    refine continuous_induced_rng.2 (continuous_pi fun i ↦ ?_)
    exact (_root_.continuous_apply i).mul (TauCeti.continuous_diagGL.comp
      ((continuous_mulSingle j₀).comp
        ((GeneralLinearGroup.continuous_det.comp (_root_.continuous_apply i₀)).div'
          (GeneralLinearGroup.continuous_det.comp (_root_.continuous_apply i)))))
  have hΦx (x : commonDeterminantSubgroup ι (R := ℝ) (n := n)) : Φ x = x := by
    refine Subtype.ext (funext fun i ↦ ?_)
    simp [Φ, mem_commonDeterminantSubgroup_iff.1 x.property i₀ i]
  have := hΦ.mapsTo_connectedComponent (g : ι → GL n ℝ)
    (mem_connectedComponent_pi_iff_det_mul_pos.2 hgh)
  rwa [hΦx, hΦx] at this

/-- **The common-determinant subgroup of `ι → GL(n, ℝ)` has exactly two connected components** for
nonempty `ι` and `n`: the tuples of positive and those of negative common determinant. -/
theorem natCard_connectedComponents_commonDeterminantSubgroup_real [Nonempty ι] [Nonempty n] :
    Nat.card (ConnectedComponents (commonDeterminantSubgroup ι (R := ℝ) (n := n))) = 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨r, hr⟩ := det_surjective (n := n) (R := ℝ) (-1)
  let s : commonDeterminantSubgroup ι (R := ℝ) (n := n) :=
    ⟨fun _ ↦ r, mem_commonDeterminantSubgroup_iff.2 fun _ _ ↦ rfl⟩
  refine Nat.card_eq_two_iff.2 ⟨(1 : commonDeterminantSubgroup ι (R := ℝ) (n := n)), s, ?_,
    Set.eq_univ_of_forall fun c ↦ ?_⟩
  · rw [Ne, ConnectedComponents.coe_eq_coe', mem_connectedComponent_commonDeterminantSubgroup_iff]
    intro h
    have := h i₀
    norm_num [s, hr] at this
  obtain ⟨g, rfl⟩ := ConnectedComponents.surjective_coe c
  have hg := mem_commonDeterminantSubgroup_iff.1 g.property i₀
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ConnectedComponents.coe_eq_coe',
    ConnectedComponents.coe_eq_coe', mem_connectedComponent_commonDeterminantSubgroup_iff,
    mem_connectedComponent_commonDeterminantSubgroup_iff]
  rcases (det (g.val i₀)).ne_zero.lt_or_gt with h | h
  · refine Or.inr fun i ↦ ?_
    simpa [s, hr, ← hg i] using h
  · refine Or.inl fun i ↦ ?_
    simpa [← hg i] using h

/-! ### Split real algebras -/

variable {A : Type*} [CommRing A] [TopologicalSpace A] [Algebra ℝ A]

/-- **The connected components of `GL(n, A)` for a split real algebra.** Given a continuous
splitting `e : A ≃A[ℝ] (ι → ℝ)`, two elements of `GL(n, A)` lie in the same connected component
exactly when the coordinates of `e` at their determinants have the same signs. -/
theorem mem_connectedComponent_iff_forall_mul_pos_of_continuousAlgEquiv (e : A ≃A[ℝ] (ι → ℝ))
    {g h : GL n A} :
    h ∈ connectedComponent g ↔ ∀ i, 0 < e (det g : A) i * e (det h : A) i := by
  rw [← (Homeomorph.ofClass (piContinuousMulEquiv (n := n) e)).injective.mem_set_image,
    Homeomorph.image_connectedComponent, mem_connectedComponent_pi_iff_det_mul_pos]
  simp only [Homeomorph.coe_ofClass, val_det_piContinuousMulEquiv_apply (R := fun _ : ι ↦ ℝ)]

/-- **`GL(n, A)` has `2 ^ |ι|` connected components for a split real algebra** `A ≃A[ℝ] (ι → ℝ)`
and nonempty `n`. For a totally real number field `F` of degree `d` and `A = F ⊗_ℚ ℝ`, these are
the `2 ^ d` components of the real points of `Res_{F/ℚ} GLₙ`. -/
theorem natCard_connectedComponents_of_continuousAlgEquiv [Finite ι] [Nonempty n]
    (e : A ≃A[ℝ] (ι → ℝ)) :
    Nat.card (ConnectedComponents (GL n A)) = 2 ^ Nat.card ι := by
  rw [← natCard_connectedComponents_pi_real (n := n)]
  exact Nat.card_congr
    (Homeomorph.ofClass (piContinuousMulEquiv (n := n) e)).connectedComponentsCongr.toEquiv

/-- **The connected components of the pairs `(g, t)` with `det g = t`.** Given a continuous
splitting `e : A ≃A[ℝ] (ι → ℝ)`, two pairs `(g, t), (g', t') ∈ GL(n, A) × ℝˣ` with `det g = t` and
`det g' = t'` lie in the same connected component exactly when `t` and `t'` have the same sign. -/
theorem mem_connectedComponent_detScalarEqLocus_iff (e : A ≃A[ℝ] (ι → ℝ))
    {x y : (det.comp (MonoidHom.fst (GL n A) ℝˣ)).eqLocus
      ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL n A) ℝˣ))} :
    y ∈ connectedComponent x ↔ 0 < (x.val.2 : ℝ) * (y.val.2 : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- For `ι` empty, `A` is the zero ring, and `(g, t) ↦ t` identifies the pairs with `ℝˣ`, whose
    -- components we read off in `GL(1, ℝ)` through `t ↦ diag(t)` and its inverse `det`.
    have : Subsingleton A := e.injective.subsingleton
    let f : GL Unit ℝ → (det.comp (MonoidHom.fst (GL n A) ℝˣ)).eqLocus
        ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL n A) ℝˣ)) := fun g ↦
      ⟨(1, det g), Subsingleton.elim _ _⟩
    have hf : Continuous f :=
      continuous_induced_rng.2 (continuous_const.prodMk GeneralLinearGroup.continuous_det)
    have hd : Continuous fun z : (det.comp (MonoidHom.fst (GL n A) ℝˣ)).eqLocus
        ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL n A) ℝˣ)) ↦
        GeneralLinearGroup.diagonal fun _ : Unit ↦ z.val.2 :=
      TauCeti.continuous_diagGL.comp
        (continuous_pi fun _ ↦ continuous_snd.comp continuous_subtypeVal)
    have hfd (z : (det.comp (MonoidHom.fst (GL n A) ℝˣ)).eqLocus
        ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL n A) ℝˣ))) :
        f (GeneralLinearGroup.diagonal fun _ : Unit ↦ z.val.2) = z :=
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (by simp [f]))
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using mem_connectedComponent_iff_det_mul_pos.1 (hd.mapsTo_connectedComponent x h)
    · rw [← hfd x, ← hfd y]
      exact hf.mapsTo_connectedComponent _ (mem_connectedComponent_iff_det_mul_pos.2 (by simpa))
  rw [← (Homeomorph.ofClass (detScalarContinuousMulEquivCommonDeterminant (n := n) e)).injective
      |>.mem_set_image,
    Homeomorph.image_connectedComponent, mem_connectedComponent_commonDeterminantSubgroup_iff]
  simp only [Homeomorph.coe_ofClass,
    det_detScalarContinuousMulEquivCommonDeterminant_apply, forall_const]

/-- **The pairs `(g, t) ∈ GL(n, A) × ℝˣ` with `det g = t` form a group with exactly two connected
components** for a split real algebra `A ≃A[ℝ] (ι → ℝ)` and nonempty `n`: those with `t > 0` and
those with `t < 0`. For a totally real number field `F` and `A = F ⊗_ℚ ℝ`, these are the two
components of the real points of `Res_{F/ℚ} GLₙ ×_{Res_{F/ℚ} 𝔾ₘ} 𝔾ₘ`. -/
theorem natCard_connectedComponents_detScalarEqLocus [Nonempty n] (e : A ≃A[ℝ] (ι → ℝ)) :
    Nat.card (ConnectedComponents ((det.comp (MonoidHom.fst (GL n A) ℝˣ)).eqLocus
      ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL n A) ℝˣ)))) = 2 := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  -- The pair `(diag(t, 1, …, 1), t)` for each `t ∈ ℝˣ`.
  let s : ℝˣ → (det.comp (MonoidHom.fst (GL n A) ℝˣ)).eqLocus
      ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL n A) ℝˣ)) := fun t ↦
    ⟨(GeneralLinearGroup.diagonal (Pi.mulSingle j₀ (Units.map (algebraMap ℝ A) t)), t),
      by simp [MonoidHom.mem_eqLocus]⟩
  refine Nat.card_eq_two_iff.2 ⟨s 1, s (-1), ?_, Set.eq_univ_of_forall fun c ↦ ?_⟩
  · rw [Ne, ConnectedComponents.coe_eq_coe', mem_connectedComponent_detScalarEqLocus_iff e]
    norm_num [s]
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ConnectedComponents.coe_eq_coe',
    ConnectedComponents.coe_eq_coe', mem_connectedComponent_detScalarEqLocus_iff e,
    mem_connectedComponent_detScalarEqLocus_iff e]
  rcases x.val.2.ne_zero.lt_or_gt with h | h
  · exact Or.inr (by simpa [s] using h)
  · exact Or.inl (by simpa [s] using h)

end Matrix.GeneralLinearGroup
