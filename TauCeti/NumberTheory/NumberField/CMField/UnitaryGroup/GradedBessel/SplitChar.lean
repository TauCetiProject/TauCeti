/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Split
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Equivariant
import TauCeti.Algebra.Group.AddChar.Prod
import TauCeti.Algebra.Ring.Invertible
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.StandardPosition
import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo

/-!
# Split-form coordinates and the Bessel simple-root character

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E`, and let `Y` be a
grading of `J` with a string of odd length `2ϱ + 1`. Transporting the graded coordinates
`V.infiniteGradedCoords Y` and `V.finiteGradedCoords Y` along
`(splitGramGrading X ϱ _).unitaryGroupEquiv.symm` gives the **split-form coordinates**
`V.infiniteSplitCoords Y` and `V.finiteSplitCoords Y` of an element `g ∈ G(s)` in the unitary
groups of `splitGram ϱ (middleGram N)` over `E_∞` and `𝔸_f`.

Under these coordinates:

* `g` lies in the adelic Bessel group `V.besselGroup Y` iff its split-form coordinates lie in
  `besselS` at the infinite and finite places (`mem_besselGroup_iff_splitCoords_mem_besselS`), and
  in the unipotent subgroup `V.besselUnipotent Y` iff they lie in `besselU`
  (`mem_besselUnipotent_iff_splitCoords_mem_besselU`).
* The Levi section `V.besselLeviSection Y a` maps to `splitInclusion` at both places
  (`infiniteSplitCoords_besselLeviSection`, `finiteSplitCoords_besselLeviSection`).
* The **adelic simple-root sum** `V.besselSimpleRootSum Y g : 𝔸[E]` pairs the simple-root sums
  `TauCeti.besselSimpleRootSum` of the infinite and finite split-form coordinates. It is additive
  on `V.besselGroup Y`, vanishes on the Levi section `V.besselLeviSection Y`, and is invariant
  under right multiplication by `(V.besselLeviSection Y a)⁻¹`.
* For any star-invariant additive character `ψ : AddChar 𝔸[E] M` and `j : E` with
  `star (j * c) = -(j * c)`, the unipotent character `V.besselUnipotentChar Y` for `ψ` twisted by
  `j / 2` agrees on `V.besselGroup Y` with `r ↦ ψ (j * c * V.besselSimpleRootSum Y r)`
  (`besselUnipotentChar_mulShift_eq_besselSimpleRootSum`), and the source function
  `V.besselSourceFn Y` factors accordingly as
  `ψ (j * c * V.besselSimpleRootSum Y r) * F (V.besselLevi Y r)`
  (`besselSourceFn_mulShift_eq_besselSimpleRootSum_mul`).

## Main definitions

* `TauCeti.FramedHermitianSpace.infiniteSplitCoords`,
  `TauCeti.FramedHermitianSpace.finiteSplitCoords`: the split-form coordinates of `g ∈ G(s)` at
  the infinite and finite places.
* `TauCeti.FramedHermitianSpace.besselSimpleRootSum`: the adelic simple-root sum `σ(g) ∈ 𝔸[E]`.

## Main results

* `TauCeti.FramedHermitianSpace.mem_besselGroup_iff_splitCoords_mem_besselS`,
  `TauCeti.FramedHermitianSpace.mem_besselUnipotent_iff_splitCoords_mem_besselU`: membership in
  `R(𝔸)` and `U(𝔸)` via split-form coordinates.
* `TauCeti.FramedHermitianSpace.infiniteSplitCoords_besselLeviSection`,
  `TauCeti.FramedHermitianSpace.finiteSplitCoords_besselLeviSection`,
  `TauCeti.FramedHermitianSpace.map_frame_fst_mul_unitaryAt_besselLeviSection_mul_inv`: the Levi
  section in split-form coordinates and at an infinite place read through a CM type.
* `TauCeti.FramedHermitianSpace.besselSimpleRootSum_mul`,
  `TauCeti.FramedHermitianSpace.besselSimpleRootSum_inv`,
  `TauCeti.FramedHermitianSpace.besselSimpleRootSum_besselLeviSection`,
  `TauCeti.FramedHermitianSpace.besselSimpleRootSum_mul_besselLeviSection`,
  `TauCeti.FramedHermitianSpace.besselSimpleRootSum_mul_inv_besselLeviSection`: the algebraic laws
  of the adelic simple-root sum.
* `TauCeti.FramedHermitianSpace.besselUnipotentChar_mulShift_eq_besselSimpleRootSum`:
  identification of the twisted unipotent character with the Bessel simple-root character.
* `TauCeti.FramedHermitianSpace.besselSourceFn_mulShift_eq_besselSimpleRootSum_mul`:
  factorization of the source function through the Bessel simple-root character and Levi factor.

## Attribution

Adapted from `New.Filling.Fits.besselChar_mul`, `New.Filling.Fits.adelicEquiv_inclX`,
`New.Filling.Fits.besselChar_inclX`, `New.Filling.Fits.besselChar_mul_inv_inclX`,
`New.Filling.Fits.besselChar_eq_unipotentChar`, and `New.Filling.Fits.sourceFn_eq_besselChar_mul`
in `src/New/Spanning/Unfolding/SeriesPeriod.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
results are stated for a space fitting filling data and the standard character twisted by
`WeilData.j / 2`; here they are formulated for any odd-length grading of a framed hermitian space
and any star-invariant adelic additive character.
-/

public section
noncomputable section

open Matrix NumberField TauCeti adelicUnitaryGroup
open scoped NumberField.AdeleRing

universe u

namespace TauCeti.FramedHermitianSpace

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {ϱ : ℕ} {N c : E} (Y : V.gram.Grading X (2 * ϱ + 1) N c)

/-! ### Split-form coordinates -/

/-- The **split-form coordinates at the infinite places**: `V.infiniteGradedCoords Y` transported
from `gradedGram X (2ϱ + 1) N` to `splitGram ϱ (middleGram N)`. -/
def infiniteSplitCoords :
    adelicUnitaryGroup E s →*
      unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (algebraMap E (InfiniteAdeleRing E) N))) :=
  (splitGramGrading X ϱ _).unitaryGroupEquiv.symm.toMonoidHom.comp (V.infiniteGradedCoords Y)

/-- The **split-form coordinates at the finite places**: `V.finiteGradedCoords Y` transported
from `gradedGram X (2ϱ + 1) N` to `splitGram ϱ (middleGram N)`. -/
def finiteSplitCoords :
    adelicUnitaryGroup E s →*
      unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (algebraMap E 𝔸ᶠ[E] N))) :=
  (splitGramGrading X ϱ _).unitaryGroupEquiv.symm.toMonoidHom.comp (V.finiteGradedCoords Y)

/-- Unfolding `TauCeti.FramedHermitianSpace.infiniteSplitCoords`. -/
theorem infiniteSplitCoords_apply (g : adelicUnitaryGroup E s) :
    V.infiniteSplitCoords Y g =
      (splitGramGrading X ϱ _).unitaryGroupEquiv.symm (V.infiniteGradedCoords Y g) :=
  (rfl)

/-- Unfolding `TauCeti.FramedHermitianSpace.finiteSplitCoords`. -/
theorem finiteSplitCoords_apply (g : adelicUnitaryGroup E s) :
    V.finiteSplitCoords Y g =
      (splitGramGrading X ϱ _).unitaryGroupEquiv.symm (V.finiteGradedCoords Y g) :=
  (rfl)

/-- Reading `infiniteSplitCoords` back in the grading recovers `infiniteGradedCoords`. -/
@[simp]
theorem splitGramGrading_unitaryGroupEquiv_infiniteSplitCoords (g : adelicUnitaryGroup E s) :
    (splitGramGrading X ϱ _).unitaryGroupEquiv (V.infiniteSplitCoords Y g) =
      V.infiniteGradedCoords Y g :=
  (splitGramGrading X ϱ _).unitaryGroupEquiv.apply_symm_apply _

/-- Reading `finiteSplitCoords` back in the grading recovers `finiteGradedCoords`. -/
@[simp]
theorem splitGramGrading_unitaryGroupEquiv_finiteSplitCoords (g : adelicUnitaryGroup E s) :
    (splitGramGrading X ϱ _).unitaryGroupEquiv (V.finiteSplitCoords Y g) =
      V.finiteGradedCoords Y g :=
  (splitGramGrading X ϱ _).unitaryGroupEquiv.apply_symm_apply _

/-- An element of `G(s)` lies in `V.besselGroup Y` iff its split-form coordinates lie in `besselS`
at both the infinite and finite places. -/
theorem mem_besselGroup_iff_splitCoords_mem_besselS {g : adelicUnitaryGroup E s} :
    g ∈ V.besselGroup Y ↔
      V.infiniteSplitCoords Y g ∈ besselS ϱ (middleGram (κ := X) _) ∧
        V.finiteSplitCoords Y g ∈ besselS ϱ (middleGram (κ := X) _) := by
  rw [V.mem_besselGroup_iff Y, ← splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff,
    ← splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff,
    splitGramGrading_unitaryGroupEquiv_infiniteSplitCoords,
    splitGramGrading_unitaryGroupEquiv_finiteSplitCoords]

/-- An element of `G(s)` lies in `V.besselUnipotent Y` iff its split-form coordinates lie in
`besselU` at both the infinite and finite places. -/
theorem mem_besselUnipotent_iff_splitCoords_mem_besselU {g : adelicUnitaryGroup E s} :
    g ∈ V.besselUnipotent Y ↔
      V.infiniteSplitCoords Y g ∈ besselU ϱ (middleGram (κ := X) _) ∧
        V.finiteSplitCoords Y g ∈ besselU ϱ (middleGram (κ := X) _) := by
  rw [V.mem_besselUnipotent_iff Y, infiniteSplitCoords_apply, finiteSplitCoords_apply,
    splitGramGrading_unitaryGroupEquiv_symm_mem_besselU_iff,
    splitGramGrading_unitaryGroupEquiv_symm_mem_besselU_iff]

/-- In infinite split-form coordinates, the Levi section `V.besselLeviSection Y` is
`splitInclusion`. -/
@[simp]
theorem infiniteSplitCoords_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.infiniteSplitCoords Y (V.besselLeviSection Y a) =
      splitInclusion ϱ (algebraMap E (InfiniteAdeleRing E) N)
        (unitaryEquivOfEq infiniteAdelicUnitaryGroup_one (infinitePart E 1 a)) := by
  rw [infiniteSplitCoords_apply, infiniteGradedCoords_besselLeviSection,
    ← splitGramGrading_unitaryGroupEquiv_splitInclusion, MulEquiv.symm_apply_apply]

/-- In finite split-form coordinates, the Levi section `V.besselLeviSection Y` is
`splitInclusion`. -/
@[simp]
theorem finiteSplitCoords_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.finiteSplitCoords Y (V.besselLeviSection Y a) =
      splitInclusion ϱ (algebraMap E 𝔸ᶠ[E] N) (unitaryEquivOfEq rfl (finitePart E 1 a)) := by
  rw [finiteSplitCoords_apply, finiteGradedCoords_besselLeviSection,
    ← splitGramGrading_unitaryGroupEquiv_splitInclusion, MulEquiv.symm_apply_apply]

/-- For a standardly indexed grading `Y` (`Y.indexEquiv = (gradedSplitEquiv X ϱ).symm`),
conjugating the `Φ`-component at an infinite place `v` of `V.besselLeviSection Y a` by the
archimedean frame yields `splitInclusion ϱ (Φ.embedding v N)` of the `v`-component of `a`. -/
theorem map_frame_fst_mul_unitaryAt_besselLeviSection_mul_inv {ε : BesselIndex ϱ X → ℤˣ}
    (V : FramedHermitianSpace E ε) (Y : V.gram.Grading X (2 * ϱ + 1) N c)
    (hY : Y.indexEquiv = (gradedSplitEquiv X ϱ).symm) (Φ : CMType E)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) (v : InfinitePlace E) :
    GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1 *
        (Φ.unitaryAt v ε (infinitePart E ε (V.besselLeviSection Y a)) :
          GL (BesselIndex ϱ X) ℂ) *
        (GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1)⁻¹ =
      (splitInclusion ϱ (Φ.embedding v N)
        (unitaryEquivOfEq (by simp [diagonal_one, unitaryGroupOf_one])
          (Φ.unitaryAt v 1 (infinitePart E 1 a))) :
        GL (BesselIndex ϱ X) ℂ) := by
  have h := congrArg (fun u : unitaryGroupOf _ ↦ u.val.val)
    (V.infiniteSplitCoords_besselLeviSection Y a)
  simp only [V.infiniteSplitCoords_apply, Matrix.Grading.coe_unitaryGroupEquiv_symm,
    splitGramGrading_indexEquiv, V.coe_infiniteGradedCoords, hY, submatrix_submatrix,
    Equiv.symm_comp_self, submatrix_id_id, coe_splitInclusion, coe_unitaryEquivOfEq] at h
  apply Units.ext
  have h' := congrArg (Matrix.map · (Φ.infiniteAdeleToComplex v)) h
  simp only [fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _), ← adelicUnitaryGroup.coe_infinitePart,
    Units.val_mul, Matrix.map_mul] at h'
  rw [← map_inv]
  simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, Φ.coe_unitaryAt, coe_splitInclusion,
    coe_unitaryEquivOfEq]
  exact h'

/-! ### The adelic Bessel simple-root sum -/

/-- The **adelic simple-root sum** of `g ∈ G(s)` for an odd-length grading `Y`: the pair of the
simple-root sums `TauCeti.besselSimpleRootSum` of its infinite and finite split-form coordinates. -/
def besselSimpleRootSum (g : adelicUnitaryGroup E s) : 𝔸[E] :=
  (TauCeti.besselSimpleRootSum (V.infiniteSplitCoords Y g),
    TauCeti.besselSimpleRootSum (V.finiteSplitCoords Y g))

/-- The defining formula of `TauCeti.FramedHermitianSpace.besselSimpleRootSum`. -/
theorem besselSimpleRootSum_apply (g : adelicUnitaryGroup E s) :
    V.besselSimpleRootSum Y g =
      (TauCeti.besselSimpleRootSum (V.infiniteSplitCoords Y g),
        TauCeti.besselSimpleRootSum (V.finiteSplitCoords Y g)) :=
  (rfl)

/-- The adelic simple-root sum vanishes at the identity. -/
@[simp]
theorem besselSimpleRootSum_one : V.besselSimpleRootSum Y 1 = 0 :=
  Prod.ext (by simp [besselSimpleRootSum_apply]) (by simp [besselSimpleRootSum_apply])

/-- The adelic simple-root sum is additive on the adelic Bessel group `R(𝔸)`. -/
theorem besselSimpleRootSum_mul {r r' : adelicUnitaryGroup E s}
    (hr : r ∈ V.besselGroup Y) (hr' : r' ∈ V.besselGroup Y) :
    V.besselSimpleRootSum Y (r * r') =
      V.besselSimpleRootSum Y r + V.besselSimpleRootSum Y r' := by
  rw [mem_besselGroup_iff_splitCoords_mem_besselS] at hr hr'
  exact Prod.ext
    (by simp [besselSimpleRootSum_apply, TauCeti.besselSimpleRootSum_mul hr.1 hr'.1])
    (by simp [besselSimpleRootSum_apply, TauCeti.besselSimpleRootSum_mul hr.2 hr'.2])

/-- The adelic simple-root sum negates on inverses in `R(𝔸)`. -/
theorem besselSimpleRootSum_inv {r : adelicUnitaryGroup E s} (hr : r ∈ V.besselGroup Y) :
    V.besselSimpleRootSum Y r⁻¹ = -V.besselSimpleRootSum Y r := by
  rw [mem_besselGroup_iff_splitCoords_mem_besselS] at hr
  exact Prod.ext
    (by simp [besselSimpleRootSum_apply, TauCeti.besselSimpleRootSum_inv hr.1])
    (by simp [besselSimpleRootSum_apply, TauCeti.besselSimpleRootSum_inv hr.2])

/-- The adelic simple-root sum vanishes on the image of the Levi section `V.besselLeviSection Y`. -/
@[simp]
theorem besselSimpleRootSum_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselSimpleRootSum Y (V.besselLeviSection Y a) = 0 :=
  Prod.ext
    (by simp [besselSimpleRootSum_apply,
      besselSimpleRootSum_eq_zero_of_mem_besselH (splitInclusion_mem_floorFixingSubgroup _ _)])
    (by simp [besselSimpleRootSum_apply,
      besselSimpleRootSum_eq_zero_of_mem_besselH (splitInclusion_mem_floorFixingSubgroup _ _)])

/-- Right multiplication by `V.besselLeviSection Y a` preserves the adelic simple-root sum. -/
@[simp]
theorem besselSimpleRootSum_mul_besselLeviSection (g : adelicUnitaryGroup E s)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselSimpleRootSum Y (g * V.besselLeviSection Y a) = V.besselSimpleRootSum Y g :=
  Prod.ext
    (by simp [besselSimpleRootSum_apply,
      besselSimpleRootSum_mul_of_mem_frameFixingSubgroup _
        (splitInclusion_mem_frameFixingSubgroup _ _)])
    (by simp [besselSimpleRootSum_apply,
      besselSimpleRootSum_mul_of_mem_frameFixingSubgroup _
        (splitInclusion_mem_frameFixingSubgroup _ _)])

/-- Right multiplication by `(V.besselLeviSection Y a)⁻¹` preserves the adelic simple-root sum. -/
@[simp]
theorem besselSimpleRootSum_mul_inv_besselLeviSection (g : adelicUnitaryGroup E s)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselSimpleRootSum Y (g * (V.besselLeviSection Y a)⁻¹) = V.besselSimpleRootSum Y g := by
  rw [← map_inv, besselSimpleRootSum_mul_besselLeviSection]

/-! ### Comparison with the graded unipotent character and source function -/

/-- **The twisted unipotent character on `R(𝔸)` is the Bessel simple-root character.** Let `ψ` be a
star-invariant additive character of `𝔸[E]` and `j ∈ E` satisfy `star (j * c) = -(j * c)`. Then for
every `r ∈ R(𝔸)`, the unipotent character `V.besselUnipotentChar Y` for `ψ` twisted by `j / 2`
equals `ψ (j * c * σ(r))`. -/
theorem besselUnipotentChar_mulShift_eq_besselSimpleRootSum {M : Type*} [CommMonoid M]
    {ψ : AddChar 𝔸[E] M} (hψ : ∀ a : 𝔸[E], ψ (star a.1, star a.2) = ψ a) {j : E}
    (hjc : star (j * c) = -(j * c)) {r : adelicUnitaryGroup E s} (hr : r ∈ V.besselGroup Y) :
    V.besselUnipotentChar Y (ψ.mulShift (algebraMap E 𝔸[E] (j / 2))) r =
      ψ (algebraMap E 𝔸[E] (j * c) * V.besselSimpleRootSum Y r) := by
  rw [mem_besselGroup_iff_splitCoords_mem_besselS] at hr
  have h_inf_scalar :
      (algebraMap E 𝔸[E] (j / 2)).1 = ⅟2 * algebraMap E (InfiniteAdeleRing E) j := by
    rw [AdeleRing.algebraMap_fst_def, div_eq_inv_mul, map_mul,
      TauCeti.map_inv_ofNat (algebraMap E (InfiniteAdeleRing E)) 2]
  have h_fin_scalar :
      (algebraMap E 𝔸[E] (j / 2)).2 = ⅟2 * algebraMap E 𝔸ᶠ[E] j := by
    rw [AdeleRing.algebraMap_snd_def, div_eq_inv_mul, map_mul,
      TauCeti.map_inv_ofNat (algebraMap E 𝔸ᶠ[E]) 2]
  have hψ_inf (x : InfiniteAdeleRing E) :
      ψ.compAddMonoidHom (AddMonoidHom.inl _ _) (star x) =
        ψ.compAddMonoidHom (AddMonoidHom.inl _ _) x := by
    rw [AddChar.compAddMonoidHom_apply, AddChar.compAddMonoidHom_apply,
      AddMonoidHom.inl_apply, AddMonoidHom.inl_apply]
    simpa only [star_zero] using hψ (x, 0)
  have hψ_fin (x : 𝔸ᶠ[E]) :
      ψ.compAddMonoidHom (AddMonoidHom.inr _ _) (star x) =
        ψ.compAddMonoidHom (AddMonoidHom.inr _ _) x := by
    rw [AddChar.compAddMonoidHom_apply, AddChar.compAddMonoidHom_apply,
      AddMonoidHom.inr_apply, AddMonoidHom.inr_apply]
    simpa only [star_zero] using hψ (0, x)
  have h_inf :
      gradedUnipotentChar X (2 * ϱ + 1) (algebraMap E (InfiniteAdeleRing E) N)
          (algebraMap E (InfiniteAdeleRing E) c)
          ((ψ.mulShift (algebraMap E 𝔸[E] (j / 2))).compAddMonoidHom (AddMonoidHom.inl _ _))
          (V.infiniteGradedCoords Y r) =
        ψ (algebraMap E (InfiniteAdeleRing E) (j * c) *
          TauCeti.besselSimpleRootSum (V.infiniteSplitCoords Y r), 0) := by
    rw [AddChar.mulShift_compAddMonoidHom_inl, h_inf_scalar,
      ← splitGramGrading_unitaryGroupEquiv_infiniteSplitCoords, map_mul]
    exact gradedUnipotentChar_mulShift_splitGramGrading_of_mem_besselS
      (by rw [← map_mul, ← algebraMap_star_comm, hjc, map_neg]) hψ_inf hr.1
  have h_fin :
      gradedUnipotentChar X (2 * ϱ + 1) (algebraMap E 𝔸ᶠ[E] N) (algebraMap E 𝔸ᶠ[E] c)
          ((ψ.mulShift (algebraMap E 𝔸[E] (j / 2))).compAddMonoidHom (AddMonoidHom.inr _ _))
          (V.finiteGradedCoords Y r) =
        ψ (0, algebraMap E 𝔸ᶠ[E] (j * c) *
          TauCeti.besselSimpleRootSum (V.finiteSplitCoords Y r)) := by
    rw [AddChar.mulShift_compAddMonoidHom_inr, h_fin_scalar,
      ← splitGramGrading_unitaryGroupEquiv_finiteSplitCoords, map_mul]
    exact gradedUnipotentChar_mulShift_splitGramGrading_of_mem_besselS
      (by rw [← map_mul, ← algebraMap_star_comm, hjc, map_neg]) hψ_fin hr.2
  simp only [besselUnipotentChar_def, h_inf, h_fin, ← AddChar.map_add_eq_mul]
  exact congrArg ψ (Prod.ext
    (by simp [besselSimpleRootSum_apply, AdeleRing.algebraMap_fst_def])
    (by simp [besselSimpleRootSum_apply, AdeleRing.algebraMap_snd_def]))

/-- **Factorization of the source function via the Bessel simple-root character.** For a
star-invariant `ψ : AddChar 𝔸[E] M` and `j : E` with `star (j * c) = -(j * c)`, the source
function `V.besselSourceFn Y` for `ψ` twisted by `j / 2` satisfies
`𝒲_F(r) = ψ (j * c * σ(r)) * F (p(r))` for every `r ∈ R(𝔸)`. -/
theorem besselSourceFn_mulShift_eq_besselSimpleRootSum_mul {M : Type*} [CommMonoid M]
    {ψ : AddChar 𝔸[E] M} (hψ : ∀ a : 𝔸[E], ψ (star a.1, star a.2) = ψ a) {j : E}
    (hjc : star (j * c) = -(j * c)) (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M)
    (r : V.besselGroup Y) :
    V.besselSourceFn Y (ψ.mulShift (algebraMap E 𝔸[E] (j / 2))) F r =
      ψ (algebraMap E 𝔸[E] (j * c) * V.besselSimpleRootSum Y r) * F (V.besselLevi Y r) := by
  rw [besselSourceFn_apply,
    V.besselUnipotentChar_mulShift_eq_besselSimpleRootSum Y hψ hjc
      (mul_mem r.property (inv_mem (V.besselLeviSection_mem_besselGroup Y _))),
    besselSimpleRootSum_mul_inv_besselLeviSection]

end TauCeti.FramedHermitianSpace
