/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Prod

/-!
# The last-vector stabilizer in a special orthogonal group

Let `Q` be a quadratic form on a finite free module `M`. Extending an element of `SO(Q)` by the
identity on a rank-one summand embeds it into `SO(Q.prod QuadraticMap.sq)`. If two acts regularly on
the base ring, its image is exactly the stabilizer of the last basis vector `(0, 1)`.

The inverse map restricts a stabilizer element to the first summand. Orthogonality and fixation of
`(0, 1)` force that summand to be preserved: polarizing the image of `(m, 0)` against `(0, 1)`
shows that twice its last coordinate vanishes. The determinant-one condition then descends because
the original map is the product of its restriction with the identity of the last summand.

This calculation is useful for inductive comparisons of orthogonal and Spin groups: after applying
a Spin action, it turns fixation of the last vector into a lower-rank special orthogonal
transformation.

## Main definitions

* `specialOrthogonalGroupProdLastInclusion`: extend a special orthogonal transformation by the
  identity on the square line.
* `specialOrthogonalGroupProdLastInclusionToStabilizer`: the same extension, codrestricted to the
  last-vector stabilizer.
* `specialOrthogonalGroupProdLastStabilizer`: the subgroup fixing `(0, 1)`.
* `specialOrthogonalGroupEquivProdLastStabilizer`: the extension-restriction equivalence between
  `SO(Q)` and that stabilizer.
-/

public section

open QuadraticMap

universe u v

namespace QuadraticMap

open TauCeti.QuadraticMap

noncomputable section

variable {R : Type u} [CommRing R]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- Extend a special orthogonal transformation by the identity on the square line. -/
def specialOrthogonalGroupProdLastInclusion (Q : QuadraticForm R M)
    [Module.Free R M] [Module.Finite R M] :
    specialOrthogonalGroup Q →* specialOrthogonalGroup
      (Q.prod (QuadraticMap.sq (R := R) (A := R))) :=
  specialOrthogonalGroupProdInl Q (QuadraticMap.sq (R := R) (A := R))

/-- Extending a special orthogonal transformation acts componentwise and fixes the square-line
coordinate. -/
@[simp]
theorem specialOrthogonalGroupProdLastInclusion_apply (Q : QuadraticForm R M)
    [Module.Free R M] [Module.Finite R M] (f : specialOrthogonalGroup Q) (x : M × R) :
    ((specialOrthogonalGroupProdLastInclusion Q f :
      specialOrthogonalGroup _) : (M × R) ≃ₗ[R] (M × R)) x =
      ((f : M ≃ₗ[R] M) x.1, x.2) :=
  specialOrthogonalGroupProdInl_apply Q (QuadraticMap.sq (R := R) (A := R)) f x

/-- Extension by the identity on the square line is injective. -/
theorem specialOrthogonalGroupProdLastInclusion_injective (Q : QuadraticForm R M)
    [Module.Free R M] [Module.Finite R M] :
    Function.Injective (specialOrthogonalGroupProdLastInclusion Q) :=
  specialOrthogonalGroupProdInl_injective Q (QuadraticMap.sq (R := R) (A := R))

/-- The stabilizer of the last basis vector `(0, 1)` in the special orthogonal group of
`Q.prod QuadraticMap.sq`. -/
def specialOrthogonalGroupProdLastStabilizer (Q : QuadraticForm R M) :
    Subgroup (specialOrthogonalGroup
      (Q.prod (QuadraticMap.sq (R := R) (A := R)))) :=
  MulAction.stabilizer
    (specialOrthogonalGroup (Q.prod (QuadraticMap.sq (R := R) (A := R))))
    ((0 : M), (1 : R))

/-- Membership in the last-vector stabilizer means exactly that the underlying linear
transformation fixes `(0, 1)`. -/
@[simp]
theorem mem_specialOrthogonalGroupProdLastStabilizer_iff
    (Q : QuadraticForm R M)
    {g : specialOrthogonalGroup (Q.prod (QuadraticMap.sq (R := R) (A := R)))} :
    g ∈ specialOrthogonalGroupProdLastStabilizer Q ↔
      (g : (M × R) ≃ₗ[R] (M × R)) ((0 : M), (1 : R)) = (0, 1) :=
  MulAction.mem_stabilizer_iff

/-- An orthogonal transformation fixing the last basis vector maps the first summand back into the
first summand. -/
theorem orthogonalGroupProdLast_apply_snd_of_fixed
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    (g : orthogonalGroup (Q.prod (QuadraticMap.sq (R := R) (A := R))))
    (hfix : (g : (M × R) ≃ₗ[R] (M × R)) ((0 : M), (1 : R)) = (0, 1))
    (m : M) : (g.val (m, 0)).2 = 0 := by
  have hpolar := polar_apply_of_mem_orthogonalGroup g.property (m, 0) (0, 1)
  rw [hfix, QuadraticMap.polar_prod, QuadraticMap.polar_prod] at hpolar
  simp only [map_zero, add_zero, zero_add, QuadraticMap.sq_apply, QuadraticMap.polar,
    mul_one, sub_zero] at hpolar
  ring_nf at hpolar
  have htwo : (2 : R) * (g.val (m, 0)).2 = 0 := by
    linear_combination hpolar
  exact (isRegular_iff_eq_zero_of_mul.mp h2).1 _ htwo

/-- A last-vector stabilizer element maps the first summand back into the first summand. -/
@[simp]
theorem specialOrthogonalGroupProdLastStabilizer_apply_snd
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    (g : specialOrthogonalGroupProdLastStabilizer Q) (m : M) :
    (g.val.val (m, 0)).2 = 0 :=
  orthogonalGroupProdLast_apply_snd_of_fixed Q h2
    ⟨g.val.val, specialOrthogonalGroup_le_orthogonalGroup _ g.val.property⟩
    (mem_specialOrthogonalGroupProdLastStabilizer_iff Q |>.mp g.property) m

/-- Extend a special orthogonal transformation by the identity, as an element of the last-vector
stabilizer. -/
def specialOrthogonalGroupProdLastInclusionToStabilizer
    (Q : QuadraticForm R M) [Module.Free R M] [Module.Finite R M] :
    specialOrthogonalGroup Q →* specialOrthogonalGroupProdLastStabilizer Q :=
  (specialOrthogonalGroupProdLastInclusion Q).codRestrict _
    (fun f => by simp)

/-- The stabilizer-valued identity extension acts componentwise. -/
@[simp]
theorem specialOrthogonalGroupProdLastInclusionToStabilizer_apply
    (Q : QuadraticForm R M) [Module.Free R M] [Module.Finite R M]
    (f : specialOrthogonalGroup Q) (x : M × R) :
    (specialOrthogonalGroupProdLastInclusionToStabilizer Q f).val.val x =
      ((f : M ≃ₗ[R] M) x.1, x.2) := by
  exact specialOrthogonalGroupProdLastInclusion_apply Q f x

/-- Extension by the identity identifies `SO(Q)` with the last-vector stabilizer in
`SO(Q.prod QuadraticMap.sq)`.

The inverse sends a stabilizer element `g` to its restriction `m ↦ (g (m, 0)).1`. Regularity of
`2` ensures that fixation of `(0, 1)` forces `g` to preserve the first summand. -/
def specialOrthogonalGroupEquivProdLastStabilizer
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    [Module.Free R M] [Module.Finite R M] :
    specialOrthogonalGroup Q ≃* specialOrthogonalGroupProdLastStabilizer Q :=
  MulEquiv.ofBijective (specialOrthogonalGroupProdLastInclusionToStabilizer Q)
    ⟨fun f₁ f₂ h => specialOrthogonalGroupProdLastInclusion_injective Q (congrArg Subtype.val h),
      fun g => by
        have hinvariant := specialOrthogonalGroupProdLastStabilizer_apply_snd Q h2 g
        have hfix : ∀ r : R, (g.val : (M × R) ≃ₗ[R] M × R) (0, r) = (0, r) := fun r => by
          have h1 : (g.val : (M × R) ≃ₗ[R] M × R) ((0 : M), (1 : R)) = (0, 1) :=
            (mem_specialOrthogonalGroupProdLastStabilizer_iff Q).mp g.property
          simpa [h1] using (g.val : (M × R) ≃ₗ[R] M × R).map_smul r ((0 : M), (1 : R))
        obtain ⟨f, hf⟩ := exists_specialOrthogonalGroupProd_one_of_preserves_inl_of_fixes_inr Q _
          g.val hinvariant hfix
        refine ⟨f, Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ ?_⟩
        simpa [specialOrthogonalGroupProdLastInclusionToStabilizer_apply] using
          congrArg (fun k : specialOrthogonalGroup (Q.prod QuadraticMap.sq) ↦
            (k : (M × R) ≃ₗ[R] (M × R)) x) hf⟩

/-- The stabilizer equivalence sends `f` to its extension by the identity. -/
@[simp]
theorem coe_specialOrthogonalGroupEquivProdLastStabilizer_apply
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    [Module.Free R M] [Module.Finite R M] (f : specialOrthogonalGroup Q) (x : M × R) :
    ((specialOrthogonalGroupEquivProdLastStabilizer Q h2 f).val.val x) =
      ((f : M ≃ₗ[R] M) x.1, x.2) :=
  specialOrthogonalGroupProdLastInclusionToStabilizer_apply Q f x

/-- The inverse stabilizer equivalence restricts to the first summand. -/
@[simp]
theorem coe_specialOrthogonalGroupEquivProdLastStabilizer_symm_apply
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    [Module.Free R M] [Module.Finite R M]
    (g : specialOrthogonalGroupProdLastStabilizer Q) (m : M) :
    ((specialOrthogonalGroupEquivProdLastStabilizer Q h2).symm g : M ≃ₗ[R] M) m =
      (g.val.val (m, 0)).1 := by
  have h := congrArg (fun k : specialOrthogonalGroupProdLastStabilizer Q => (k.val.val (m, 0)).1)
    ((specialOrthogonalGroupEquivProdLastStabilizer Q h2).apply_symm_apply g)
  rw [coe_specialOrthogonalGroupEquivProdLastStabilizer_apply] at h
  exact h

end

end QuadraticMap
