/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.ReducedLevi
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The Levi factor of the adelic Bessel group

For `V = (J, x)` (Gram matrix `J`, adelic frame `x`, signs `s`) over a CM field `E` and a grading
`Y` of `J` with `X`-block, the `X`-block of the graded coordinates is a continuous projection `p` of
`R(𝔸) ⊆ G(s)` onto `G(1) = U(X)(𝔸)`, with continuous section `σ : a ↦ x⁻¹ diag(a, 1) x`.

## Main definitions

* `TauCeti.FramedHermitianSpace.besselLevi`: the Levi projection `p : R(𝔸) →* G(1)`.
* `TauCeti.FramedHermitianSpace.besselLeviSection`: its section `σ : G(1) →* G(s)`.
* `TauCeti.FramedHermitianSpace.besselUnipotent`: the unipotent subgroup `U ⊆ G(s)` of the grading,
  the `g` whose graded coordinates are unipotent for the grades at every place.

## Main results

* `TauCeti.FramedHermitianSpace.besselLeviSection_ratCoord_eq_fst`,
  `TauCeti.FramedHermitianSpace.besselLeviSection_ratCoord_eq_snd`: in rational coordinates, `σ(a)`
  is `diag(a, 1)` read along the grading.
* `TauCeti.FramedHermitianSpace.besselLevi_besselLeviSection`: `p` retracts the section.
* `TauCeti.FramedHermitianSpace.besselLeviSection_reindexEquivOfEq`: relabelling the block `X` of
  the grading and the argument along the same bijection does not change `σ`.
* `TauCeti.FramedHermitianSpace.besselLeviSection_mem_besselRationalPoints`: `σ` carries the
  rational points of the definite group `U(X)` into `R(E)`.
* `TauCeti.FramedHermitianSpace.mul_inv_besselLeviSection_besselLevi_mem_besselUnipotent`:
  for `N ≠ 0`, `r · σ(p(r))⁻¹` lies in `U`.
* `TauCeti.FramedHermitianSpace.besselLevi_eq_one_of_mem_besselUnipotent`: `p` is trivial on
  `U`.
* `TauCeti.FramedHermitianSpace.besselLevi_eq_of_eq_mul_besselLeviSection`: `p(u σ(a)) = a` for
  `u ∈ U`.
* `TauCeti.FramedHermitianSpace.ker_besselLevi`: for `N ≠ 0`, the kernel of `p` is `U`.
* `TauCeti.FramedHermitianSpace.exists_mem_besselUnipotent_mul_besselLeviSection`: for `N ≠ 0`,
  every element of `R(𝔸)` is `u · σ(a)` with `u ∈ U` and `a ∈ U(X)(𝔸)`.
* `TauCeti.FramedHermitianSpace.besselLevi_mem_rationalPoints`: `p` carries `R(E)` into the
  rational points of `U(X)`.

## Attribution

This follows `New.Grading.unipotent`, `New.Grading.besselProj`, `New.Grading.inclX`,
`exists_besselGroup_proj`, `exists_unipotent_mul_inclX`, `mem_unipotent_iff_besselProj_eq_one`,
`besselProj_mem_Gamma` and `continuous_inclX` in `src/Lib/Weil/Periods/Grading.lean` of grh-lean
(and a step of `New.Grading.isCocompact_ratBessel` in `src/Lib/Weil/Periods/BesselIntegral.lean`)
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC); the declarations of this file also appear in
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, at the same paths.
-/

public section
noncomputable section

open Matrix NumberField TauCeti adelicUnitaryGroup
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {X : Type*} [Fintype X] [DecidableEq X] {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The **Levi projection** `R(𝔸) → G(1) = U(X)(𝔸)`: the `X`-block of the graded coordinates. -/
def besselLevi : V.besselGroup Y →* adelicUnitaryGroup E (1 : X → ℤˣ) :=
  (prodEquiv E 1).symm.toMonoidHom.comp <| MonoidHom.prod
    ((unitaryEquivOfEq infiniteAdelicUnitaryGroup_one).symm.toMonoidHom.comp <|
      (gradedBesselProj X m _).comp <| ((V.infiniteGradedCoords Y).comp
        (V.besselGroup Y).subtype).codRestrict _ fun r ↦ ((V.mem_besselGroup_iff Y).1 r.property).1)
    ((unitaryEquivOfEq rfl).symm.toMonoidHom.comp <| (gradedBesselProj X m _).comp <|
      ((V.finiteGradedCoords Y).comp (V.besselGroup Y).subtype).codRestrict _
        fun r ↦ ((V.mem_besselGroup_iff Y).1 r.property).2)

/-- The archimedean part of the Levi projection is the `X`-block of the infinite coordinates. -/
@[simp] theorem infinitePart_besselLevi (r : V.besselGroup Y) :
    infinitePart E 1 (V.besselLevi Y r) = (unitaryEquivOfEq infiniteAdelicUnitaryGroup_one).symm
      (gradedBesselProj X m _ ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).1⟩) :=
  infinitePart_prodEquiv_symm _

/-- The finite part of the Levi projection is the `X`-block of the finite graded coordinates. -/
@[simp] theorem finitePart_besselLevi (r : V.besselGroup Y) :
    finitePart E 1 (V.besselLevi Y r) = (unitaryEquivOfEq rfl).symm
      (gradedBesselProj X m _ ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).2⟩) :=
  finitePart_prodEquiv_symm _

/-- The Levi projection is continuous. -/
theorem continuous_besselLevi : Continuous (V.besselLevi Y) :=
  (prodEquiv E 1).symm.continuous.comp <| .prodMk
    ((continuous_unitaryEquivOfEq_symm _).comp <| continuous_gradedBesselProj.comp <|
      ((V.continuous_infiniteGradedCoords Y).comp continuous_subtypeVal).subtype_mk _)
    ((continuous_unitaryEquivOfEq_symm rfl).comp <| continuous_gradedBesselProj.comp <|
      ((V.continuous_finiteGradedCoords Y).comp continuous_subtypeVal).subtype_mk _)

/-- The **section** `a ↦ x⁻¹ diag(a, 1) x` of the Levi projection, in graded coordinates. -/
def besselLeviSection : adelicUnitaryGroup E (1 : X → ℤˣ) →* adelicUnitaryGroup E s :=
  (V.ofGradedCoords Y).comp <| (MonoidHom.prodMap
    ((gradedInclusion X m _).comp (unitaryEquivOfEq infiniteAdelicUnitaryGroup_one).toMonoidHom)
    ((gradedInclusion X m _).comp (unitaryEquivOfEq rfl).toMonoidHom)).comp
    (prodEquiv E 1).toMonoidHom

/-- The infinite graded coordinates of the section at `a` are `diag(a_∞, 1)`. -/
@[simp] theorem infiniteGradedCoords_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.infiniteGradedCoords Y (V.besselLeviSection Y a) = gradedInclusion X m _
      (unitaryEquivOfEq infiniteAdelicUnitaryGroup_one (infinitePart E 1 a)) := by
  simp [besselLeviSection]

/-- The finite graded coordinates of the section at `a` are `diag(a_f, 1)`. -/
@[simp] theorem finiteGradedCoords_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.finiteGradedCoords Y (V.besselLeviSection Y a) =
      gradedInclusion X m _ (unitaryEquivOfEq rfl (finitePart E 1 a)) := by
  simp [besselLeviSection]

/-- In rational coordinates the section at `a` is, at the infinite places, `diag(a_∞, 1)` read along
the identification of the grading. -/
theorem besselLeviSection_ratCoord_eq_fst (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    ((V.frame.1 * (V.besselLeviSection Y a : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 *
      V.frame.1⁻¹ : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)) =
      (fromBlocks
        ((a : GL X (InfiniteAdeleRing E) × GL X 𝔸ᶠ[E]).1 : Matrix X X (InfiniteAdeleRing E))
        0 0 (1 : Matrix (Fin m) (Fin m) (InfiniteAdeleRing E))).submatrix
        Y.indexEquiv Y.indexEquiv := by
  refine Matrix.ext fun i j ↦ ?_
  have h := congrFun (congrFun (V.coe_infiniteGradedCoords Y (V.besselLeviSection Y a))
    (Y.indexEquiv i)) (Y.indexEquiv j)
  simp only [submatrix_apply, Equiv.symm_apply_apply, infiniteGradedCoords_besselLeviSection,
    coe_gradedInclusion, coe_unitaryEquivOfEq, adelicUnitaryGroup.coe_infinitePart] at h
  exact h.symm

/-- In rational coordinates the section at `a` is, at the finite places, `diag(a_f, 1)` read along
the identification of the grading. -/
theorem besselLeviSection_ratCoord_eq_snd (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    ((V.frame.2 * (V.besselLeviSection Y a : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 *
      V.frame.2⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
      (fromBlocks
        ((a : GL X (InfiniteAdeleRing E) × GL X 𝔸ᶠ[E]).2 : Matrix X X 𝔸ᶠ[E])
        0 0 (1 : Matrix (Fin m) (Fin m) 𝔸ᶠ[E])).submatrix
        Y.indexEquiv Y.indexEquiv := by
  refine Matrix.ext fun i j ↦ ?_
  have h := congrFun (congrFun (V.coe_finiteGradedCoords Y (V.besselLeviSection Y a))
    (Y.indexEquiv i)) (Y.indexEquiv j)
  simp only [submatrix_apply, Equiv.symm_apply_apply, finiteGradedCoords_besselLeviSection,
    coe_gradedInclusion, coe_unitaryEquivOfEq, adelicUnitaryGroup.coe_finitePart] at h
  exact h.symm

/-- **The section does not depend on the labelling of the definite block**, nor on the constant `c`:
for two gradings of the same Gram matrix whose identifications differ by a bijection `e : X ≃ X'`
of the blocks, the section for `Y'` at `a` reindexed along `e` is the section for `Y` at `a`. -/
theorem besselLeviSection_reindexEquivOfEq {X' : Type*} [Fintype X'] [DecidableEq X'] {c' : E}
    (Y' : V.gram.Grading X' m N c') {e : X ≃ X'}
    (h : Y'.indexEquiv = Y.indexEquiv.trans (e.sumCongr (Equiv.refl _)))
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselLeviSection Y' (reindexEquivOfEq E e (Pi.one_comp _) a) = V.besselLeviSection Y a := by
  have hsymm : ⇑(e.sumCongr (Equiv.refl (Fin m))).symm = Sum.map e.symm id := rfl
  refine V.ext_gradedCoords Y' (unitaryGroupOf.ext ?_) (unitaryGroupOf.ext ?_)
  · rw [V.coe_infiniteGradedCoords_of_indexEquiv_eq_trans Y Y' h (V.besselLeviSection Y a),
      infiniteGradedCoords_besselLeviSection, infiniteGradedCoords_besselLeviSection, hsymm]
    simp [coe_gradedInclusion, coe_unitaryEquivOfEq, Matrix.fromBlocks_submatrix_sumMap]
  · rw [V.coe_finiteGradedCoords_of_indexEquiv_eq_trans Y Y' h (V.besselLeviSection Y a),
      finiteGradedCoords_besselLeviSection, finiteGradedCoords_besselLeviSection, hsymm]
    simp [coe_gradedInclusion, coe_unitaryEquivOfEq, Matrix.fromBlocks_submatrix_sumMap]

/-- The section takes values in `R(𝔸)`. -/
theorem besselLeviSection_mem_besselGroup (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselLeviSection Y a ∈ V.besselGroup Y := by simp

/-- The section `σ` carries the rational points of the standard space `I_X` into the rational
points `R(E)` of the adelic Bessel group. -/
theorem besselLeviSection_mem_besselRationalPoints {a : adelicUnitaryGroup E (1 : X → ℤˣ)}
    (ha : a ∈ (standard E X).rationalPoints) :
    V.besselLeviSection Y a ∈ V.besselRationalPoints Y := by
  rw [rationalPoints_def] at ha
  obtain ⟨γ, rfl⟩ := ha
  refine (V.mem_besselRationalPoints_iff Y).2 ⟨Y.unitaryGroupEquiv.symm (gradedInclusion X m N
    (unitaryEquivOfEq (by rw [gram_standard]; exact unitaryGroupOf_one) γ)), by simp,
    V.ext_gradedCoords Y ?_ ?_⟩ <;> ext : 2 <;>
    simp only [coe_infiniteGradedCoords_rationalEmbedding, coe_finiteGradedCoords_rationalEmbedding,
      MulEquiv.apply_symm_apply, map_apply, infiniteGradedCoords_besselLeviSection,
      finiteGradedCoords_besselLeviSection,
      infinitePart_rationalEmbedding, finitePart_rationalEmbedding] <;>
    rw [← GeneralLinearGroup.map_apply, map_gradedInclusion] <;>
    simp [coe_fromBlocksGL, coe_gradedInclusion, coe_unitaryEquivOfEq]

/-- The section is continuous. -/
theorem continuous_besselLeviSection : Continuous (V.besselLeviSection Y) := by
  rw [besselLeviSection, MonoidHom.coe_comp, MonoidHom.coe_comp, MonoidHom.coe_prodMap]
  refine (V.continuous_ofGradedCoords Y).comp ((Continuous.prodMap ?_ ?_).comp
    (prodEquiv E 1).continuous) <;>
  refine (MonoidHom.continuous_iff_continuous_val_subgroup _).2 ?_ <;>
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    coe_gradedInclusion, coe_unitaryEquivOfEq] <;> fun_prop

/-- The Levi projection retracts the section. -/
@[simp] theorem besselLevi_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselLevi Y ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ = a := by
  refine (prodEquiv E 1).injective (Prod.ext ?_ ?_) <;> ext : 3 <;> simp

/-- The **unipotent subgroup** `U ⊆ G(s)` of the grading: the `g` whose graded coordinates are
unipotent for the grades, at the infinite and at the finite places. -/
def besselUnipotent : Subgroup (adelicUnitaryGroup E s) :=
  (gradedUnipotent X m _).comap (V.infiniteGradedCoords Y) ⊓
    (gradedUnipotent X m _).comap (V.finiteGradedCoords Y)

/-- `g ∈ U` exactly when its graded coordinates are unipotent at the infinite and at the finite
places. -/
@[simp] theorem mem_besselUnipotent_iff {g : adelicUnitaryGroup E s} :
    g ∈ V.besselUnipotent Y ↔ V.infiniteGradedCoords Y g ∈ gradedUnipotent X m _ ∧
      V.finiteGradedCoords Y g ∈ gradedUnipotent X m _ :=
  -- `besselUnipotent` is by definition the intersection of the two preimages.
  Iff.rfl

/-- The unipotent subgroup `U` lies in the Bessel group `R(𝔸)`. -/
theorem besselUnipotent_le_besselGroup : V.besselUnipotent Y ≤ V.besselGroup Y :=
  fun _ hg ↦ (V.mem_besselGroup_iff Y).2 ⟨gradedUnipotent_le_gradedBesselGroup
    ((V.mem_besselUnipotent_iff Y).1 hg).1,
    gradedUnipotent_le_gradedBesselGroup ((V.mem_besselUnipotent_iff Y).1 hg).2⟩

/-- For `N ≠ 0` and `r ∈ R(𝔸)`, `r · σ(p(r))⁻¹` lies in the unipotent subgroup `U`. -/
theorem mul_inv_besselLeviSection_besselLevi_mem_besselUnipotent (hN : N ≠ 0)
    (r : V.besselGroup Y) :
    (r : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹ ∈
      V.besselUnipotent Y := by
  rw [mem_besselUnipotent_iff]
  simp only [map_mul, map_inv, infiniteGradedCoords_besselLeviSection,
    finiteGradedCoords_besselLeviSection, infinitePart_besselLevi, finitePart_besselLevi,
    MulEquiv.apply_symm_apply]
  exact ⟨mul_inv_gradedInclusion_mem_gradedUnipotent (hN.isUnit.map _).isRegular.left
      ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).1⟩, mul_inv_gradedInclusion_mem_gradedUnipotent
        (hN.isUnit.map _).isRegular.left ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).2⟩⟩

/-- For `N ≠ 0`, every element of `R(𝔸)` is `u · σ(a)` with `u ∈ U` and `a ∈ U(X)(𝔸)`. -/
theorem exists_mem_besselUnipotent_mul_besselLeviSection (hN : N ≠ 0)
    {g : adelicUnitaryGroup E s} (hg : g ∈ V.besselGroup Y) :
    ∃ u ∈ V.besselUnipotent Y, ∃ a, g = u * V.besselLeviSection Y a :=
  ⟨_, V.mul_inv_besselLeviSection_besselLevi_mem_besselUnipotent Y hN ⟨g, hg⟩, _,
    (inv_mul_cancel_right _ _).symm⟩

/-- The Levi projection `p : R(𝔸) → U(X)(𝔸)` is trivial on the unipotent subgroup `U`. -/
theorem besselLevi_eq_one_of_mem_besselUnipotent {r : V.besselGroup Y}
    (hr : (r : adelicUnitaryGroup E s) ∈ V.besselUnipotent Y) : V.besselLevi Y r = 1 := by
  -- At each place the graded coordinates of `r` are unipotent, so lie in the kernel of the
  -- projection to `U(X)`.
  have h₁ : gradedBesselProj X m _ ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).1⟩ = 1 :=
    gradedBesselProj_eq_one_of_mem_gradedUnipotent ((V.mem_besselUnipotent_iff Y).1 hr).1
  have h₂ : gradedBesselProj X m _ ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).2⟩ = 1 :=
    gradedBesselProj_eq_one_of_mem_gradedUnipotent ((V.mem_besselUnipotent_iff Y).1 hr).2
  refine (prodEquiv E 1).injective (Prod.ext ?_ ?_) <;> simp [h₁, h₂]

/-- `p(u σ(a)) = a` for `u ∈ U` and `a ∈ U(X)(𝔸)`. -/
theorem besselLevi_eq_of_eq_mul_besselLeviSection {u : adelicUnitaryGroup E s}
    (hu : u ∈ V.besselUnipotent Y) {a : adelicUnitaryGroup E (1 : X → ℤˣ)} {r : V.besselGroup Y}
    (hr : (r : adelicUnitaryGroup E s) = u * V.besselLeviSection Y a) : V.besselLevi Y r = a := by
  have hr' : r = ⟨u, V.besselUnipotent_le_besselGroup Y hu⟩ *
      ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ := Subtype.ext hr
  rw [hr', map_mul, besselLevi_besselLeviSection,
    V.besselLevi_eq_one_of_mem_besselUnipotent Y hu, one_mul]

/-- For `N ≠ 0`, the kernel of the Levi projection `p : R(𝔸) → U(X)(𝔸)` is the unipotent
subgroup `U`. -/
theorem ker_besselLevi (hN : N ≠ 0) :
    (V.besselLevi Y).ker = (V.besselUnipotent Y).subgroupOf (V.besselGroup Y) := by
  ext r
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  refine ⟨fun h ↦ ?_, V.besselLevi_eq_one_of_mem_besselUnipotent Y⟩
  simpa [h] using V.mul_inv_besselLeviSection_besselLevi_mem_besselUnipotent Y hN r

/-- The Levi projection carries the rational points `R(E)` into the rational points of the
standard space `I_X`, that is of the definite group `U(X)`. -/
theorem besselLevi_mem_rationalPoints {r : V.besselGroup Y}
    (hr : (r : adelicUnitaryGroup E s) ∈ V.besselRationalPoints Y) :
    V.besselLevi Y r ∈ (standard E X).rationalPoints := by
  obtain ⟨r, hrB⟩ := r
  rw [besselRationalPoints_def] at hr
  obtain ⟨hrΓ, -⟩ := Subgroup.mem_inf.1 hr
  rw [rationalPoints_def, MonoidHom.mem_range] at hrΓ
  obtain ⟨γ, rfl⟩ := hrΓ
  have hγ := (V.rationalEmbedding_mem_besselGroup_iff Y γ).1 hrB
  rw [rationalPoints_def, MonoidHom.mem_range]
  refine ⟨(unitaryEquivOfEq (by rw [gram_standard]; exact unitaryGroupOf_one)).symm
    (gradedBesselProj X m N ⟨_, hγ⟩), (prodEquiv E 1).injective (Prod.ext ?_ ?_)⟩ <;>
    ext : 3 <;>
    simp [toBlocks₁₁, coe_unitaryEquivOfEq_symm, mul_assoc]

end TauCeti.FramedHermitianSpace
