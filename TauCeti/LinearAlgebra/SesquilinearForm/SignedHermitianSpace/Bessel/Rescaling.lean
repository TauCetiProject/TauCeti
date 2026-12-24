/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Bessel.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair.Rescaling
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Simultaneous rescaling of the forms in a Bessel datum

Multiplying both forms by a unit leaves the action of the Bessel subgroup on the two
spaces unchanged. The dual vectors of the rescaled frame absorb the scalar in the
pairing, so even the additive coordinate stays fixed. Thus one may normalize the
line norm without changing the additive character.

We use the frame rescaling of `RelevantFrame.rescale` and the semidirect product
description of `RelevantFrame.besselEmbedding`. The construction follows the Bessel
data of Gan, Gross and Prasad, *Symplectic local root numbers, central critical
L-values, and restriction problems in the representation theory of classical groups*,
§§12 and 18 (arXiv:0909.2999v1).

The rescaling constructions and proofs adapt the framed isometry transport in
`Bessel/Transport.lean` at Tau Ceti revision `60d20a3f9e61779462285003ca03dae654693043`,
including `RelevantFrame.besselUnipotentCongr`, `RelevantFrame.unitaryEmbedding_isometryGroupCongr`
and `RelevantFrame.besselSubgroupCongr`.
-/

public section

namespace TauCeti.SignedHermitianSpace

variable {K W V : Type*} [CommRing K] {σ : K →+* K}
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW HW' HW'' : SignedHermitianSpace K W σ 1} {HV HV' HV'' : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} {r : ℕ}

namespace RelevantFrame

variable (f : RelevantFrame HW HV i r) (c : Kˣ)
  (hW : ∀ w w', HW'.form w w' = c * HW.form w w')
  (hV : ∀ v v', HV'.form v v' = c * HV.form v v')

/-- Rescaling preserves the flag parabolic under the identity on linear maps. -/
theorem flagStabilizer_rescale :
    (f.rescale c hW hV).flagStabilizer =
      f.flagStabilizer.map (MulEquiv.subgroupCongr
        (HV.isometryGroup_eq_of_form_eq_mul c hV)) := by
  ext g
  rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap]
  simp [mem_flagStabilizer_iff]

/-- Rescaling preserves the unipotent subgroup under the identity on linear maps. -/
theorem besselUnipotent_rescale :
    (f.rescale c hW hV).besselUnipotent =
      f.besselUnipotent.map (MulEquiv.subgroupCongr
        (HV.isometryGroup_eq_of_form_eq_mul c hV)) := by
  ext n
  rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap]
  simp [mem_besselUnipotent_iff, hV]

/-- The identification of the unipotent subgroups before and after rescaling. -/
def besselUnipotentRescale : f.besselUnipotent ≃* (f.rescale c hW hV).besselUnipotent :=
  Subgroup.congrOfMapEq _ (f.besselUnipotent_rescale c hW hV).symm

@[simp]
theorem coe_besselUnipotentRescale_apply (n : f.besselUnipotent) :
    (f.besselUnipotentRescale c hW hV n : HV'.form.isometryGroup) =
      MulEquiv.subgroupCongr (HV.isometryGroup_eq_of_form_eq_mul c hV) n :=
  Subgroup.coe_congrOfMapEq_apply _ _ n

@[simp]
theorem coe_besselUnipotentRescale_symm_apply (n : (f.rescale c hW hV).besselUnipotent) :
    ((f.besselUnipotentRescale c hW hV).symm n : HV.form.isometryGroup) =
      (MulEquiv.subgroupCongr (HV.isometryGroup_eq_of_form_eq_mul c hV)).symm n :=
  Subgroup.coe_congrOfMapEq_symm_apply _ _ n

/-- All vectors on which the coordinate evaluates a unipotent element are unchanged. -/
@[simp]
theorem characterVector_rescale (k : Fin r) :
    (f.rescale c hW hV).characterVector k = f.characterVector k := by
  by_cases h : (k : ℕ) + 1 < r
  · simp [characterVector_of_lt _ h]
  · have he : (k : ℕ) + 1 = r := by omega
    simp [characterVector_of_add_one_eq _ he]

/-- The scalar in the new form cancels against the inverse scalar on each dual vector. -/
@[simp]
theorem besselCoordinate_besselUnipotentRescale (n : f.besselUnipotent) :
    (f.rescale c hW hV).besselCoordinate (f.besselUnipotentRescale c hW hV n) =
      f.besselCoordinate n := by
  -- The line norm is a unit fixed by the involution for both forms.
  have hc : σ c = c := by
    apply f.isUnit_form_self.mul_left_inj.mp
    have h := HV'.apply_form_self f.e
    simpa [hV, map_mul, HV.apply_form_self] using h
  apply Multiplicative.toAdd.injective
  simp only [toAdd_besselCoordinate, characterVector_rescale, form_rescale_y _ c hc,
    coe_besselUnipotentRescale_apply, MulEquiv.subgroupCongr_apply]

variable [RingHomInvPair σ σ]

/-- Extending an isometry of the smaller space by the identity commutes with rescaling. -/
@[simp]
theorem unitaryEmbedding_rescale (g : HW.form.isometryGroup) :
    (f.rescale c hW hV).unitaryEmbedding
        (MulEquiv.subgroupCongr (HW.isometryGroup_eq_of_form_eq_mul c hW) g) =
      MulEquiv.subgroupCongr (HV.isometryGroup_eq_of_form_eq_mul c hV) (f.unitaryEmbedding g) := by
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  obtain ⟨p, rfl⟩ : ∃ p, f.isometryEquiv p = v :=
    ⟨_, f.isometryEquiv.apply_symm_apply v⟩
  have ho (w : W) : HV'.form (i w) (relevantComplementMap K f.x f.y f.e p.2) = 0 := by
    rw [hV, f.form_apply_relevantComplementMap, mul_zero]
  rw [MulEquiv.subgroupCongr_apply, unitaryEmbedding_isometryEquiv]
  simp only [isometryEquiv_apply, map_add, unitaryEmbedding_apply_apply,
    MulEquiv.subgroupCongr_apply, unitaryEmbedding_apply_of_forall_form_eq_zero _ _ ho]

/-- Simultaneous rescaling identifies the Bessel subgroups by the identity on the
underlying linear maps in both factors. -/
noncomputable def besselSubgroupRescale :
    f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup ≃*
      (f.rescale c hW hV).besselUnipotent ⋊[(f.rescale c hW hV).besselAction]
        HW'.form.isometryGroup :=
  SemidirectProduct.congr (f.besselUnipotentRescale c hW hV)
    (MulEquiv.subgroupCongr (HW.isometryGroup_eq_of_form_eq_mul c hW)) fun g ↦
      MulEquiv.ext fun n ↦ Subtype.ext <| by simp [unitaryEmbedding_rescale f c hW hV]

variable (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup)

@[simp]
theorem besselSubgroupRescale_left :
    (f.besselSubgroupRescale c hW hV p).left = f.besselUnipotentRescale c hW hV p.left :=
  (rfl)

@[simp]
theorem besselSubgroupRescale_right :
    (f.besselSubgroupRescale c hW hV p).right =
      MulEquiv.subgroupCongr (HW.isometryGroup_eq_of_form_eq_mul c hW) p.right :=
  (rfl)

variable (q : (f.rescale c hW hV).besselUnipotent ⋊[(f.rescale c hW hV).besselAction]
  HW'.form.isometryGroup)

@[simp]
theorem besselSubgroupRescale_symm_left :
    ((f.besselSubgroupRescale c hW hV).symm q).left =
      (f.besselUnipotentRescale c hW hV).symm q.left :=
  (rfl)

@[simp]
theorem besselSubgroupRescale_symm_right :
    ((f.besselSubgroupRescale c hW hV).symm q).right =
      (MulEquiv.subgroupCongr (HW.isometryGroup_eq_of_form_eq_mul c hW)).symm q.right :=
  (rfl)

/-- The embedding into the product of unitary groups commutes with rescaling. -/
theorem besselEmbedding_besselSubgroupRescale :
    (f.rescale c hW hV).besselEmbedding (f.besselSubgroupRescale c hW hV p) =
      Prod.map (MulEquiv.subgroupCongr (HV.isometryGroup_eq_of_form_eq_mul c hV))
        (MulEquiv.subgroupCongr (HW.isometryGroup_eq_of_form_eq_mul c hW))
        (f.besselEmbedding p) := by
  simp [unitaryEmbedding_rescale f c hW hV]

/-- The rescaled character pulls back to the original character for the same `ψ`. -/
@[simp]
theorem besselCharacter_besselSubgroupRescale {A : Type*} [Monoid A] (ψ : AddChar K A) :
    (f.rescale c hW hV).besselCharacter ψ (f.besselSubgroupRescale c hW hV p) =
      f.besselCharacter ψ p := by
  rw [besselCharacter_apply, besselCharacter_apply, besselSubgroupRescale_left,
    besselCoordinate_besselUnipotentRescale]

/-- The embedded Bessel subgroups coincide after identifying both ambient unitary groups. -/
theorem range_besselEmbedding_rescale :
    (f.rescale c hW hV).besselEmbedding.range = f.besselEmbedding.range.map
      ((MulEquiv.subgroupCongr (HV.isometryGroup_eq_of_form_eq_mul c hV)).toMonoidHom.prodMap
        (MulEquiv.subgroupCongr (HW.isometryGroup_eq_of_form_eq_mul c hW)).toMonoidHom) := by
  rw [MonoidHom.map_range, ← MonoidHom.range_comp_of_surjective _
    (f.besselSubgroupRescale c hW hV).toMonoidHom (f.besselSubgroupRescale c hW hV).surjective]
  exact congrArg MonoidHom.range (MonoidHom.ext (f.besselEmbedding_besselSubgroupRescale c hW hV))

/-- Reindexing a subgroup element along an equality of frames preserves its image. -/
private theorem besselEmbedding_cast {g : RelevantFrame HW HV i r} (h : f = g) :
    g.besselEmbedding (h ▸ p) = f.besselEmbedding p := by
  subst g
  rfl

/-- Rescaling by one induces the identity after identifying the frames. -/
theorem besselSubgroupRescale_one :
    f.rescale_one ▸ f.besselSubgroupRescale 1 (by simp) (by simp) p = p := by
  apply f.besselEmbedding_injective
  rw [besselEmbedding_cast, besselEmbedding_besselSubgroupRescale]
  exact Prod.ext (Subtype.ext (MulEquiv.subgroupCongr_apply _ _))
    (Subtype.ext (MulEquiv.subgroupCongr_apply _ _))

/-- Successive rescalings act by the product, with the frames identified by
`RelevantFrame.rescale_rescale`. -/
theorem besselSubgroupRescale_trans (d : Kˣ)
    (hW' : ∀ w w', HW''.form w w' = d * HW'.form w w')
    (hV' : ∀ v v', HV''.form v v' = d * HV'.form v v') :
    (f.rescale_rescale c d hW hV hW' hV' ▸
      (f.rescale c hW hV).besselSubgroupRescale d hW' hV' (f.besselSubgroupRescale c hW hV p)) =
      f.besselSubgroupRescale (d * c) (fun w w' ↦ by rw [hW', hW, Units.val_mul, mul_assoc])
        (fun v v' ↦ by rw [hV', hV, Units.val_mul, mul_assoc]) p := by
  apply besselEmbedding_injective
  rw [besselEmbedding_cast]
  simp only [besselEmbedding_besselSubgroupRescale]
  exact Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

end RelevantFrame

end TauCeti.SignedHermitianSpace
