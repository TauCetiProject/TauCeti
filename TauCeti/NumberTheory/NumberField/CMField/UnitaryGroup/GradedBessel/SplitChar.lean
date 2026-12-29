/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Split
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Equivariant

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
* For any star-invariant additive character `ψ : AddChar 𝔸[E] M`, skew-adjoint `j : E`
  (`star j = -j`), and self-adjoint `c : E` (`star c = c`), the unipotent character
  `V.besselUnipotentChar Y` for `ψ` twisted by `j / 2` agrees on `V.besselGroup Y` with
  `r ↦ ψ (j * c * V.besselSimpleRootSum Y r)`
  (`besselUnipotentChar_mulShift_eq_besselSimpleRootSum`), and the equivariant source function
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
  `TauCeti.FramedHermitianSpace.finiteSplitCoords_besselLeviSection`: the Levi section in
  split-form coordinates.
* `TauCeti.FramedHermitianSpace.besselSimpleRootSum_mul`,
  `TauCeti.FramedHermitianSpace.besselSimpleRootSum_inv`,
  `TauCeti.FramedHermitianSpace.besselSimpleRootSum_besselLeviSection`,
  `TauCeti.FramedHermitianSpace.besselSimpleRootSum_mul_besselLeviSection`,
  `TauCeti.FramedHermitianSpace.besselSimpleRootSum_mul_inv_besselLeviSection`: the algebraic laws
  of the adelic simple-root sum.
* `TauCeti.FramedHermitianSpace.besselUnipotentChar_mulShift_eq_besselSimpleRootSum`,
  `TauCeti.FramedHermitianSpace.besselSourceFn_mulShift_eq_besselSimpleRootSum_mul`:
  identification of the twisted unipotent character and source function with the Bessel
  simple-root character.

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
    V.besselSimpleRootSum Y (g * V.besselLeviSection Y a) = V.besselSimpleRootSum Y g := by
  have hmul {R : Type u} [CommRing R] [StarRing R] {N' : R}
      (u : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N'))) (x : unitaryGroup X R) :
      TauCeti.besselSimpleRootSum (u * splitInclusion ϱ N' x) =
        TauCeti.besselSimpleRootSum u := by
    simp only [besselSimpleRootSum_def, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (besselFrame b.succ)]
    · rw [(mem_floorFixingSubgroup _ _).1 (splitInclusion_mem_floorFixingSubgroup _ _) _ _
        (by simp), Matrix.one_apply_eq, mul_one]
    · intro k _ hk
      rw [(mem_floorFixingSubgroup _ _).1 (splitInclusion_mem_floorFixingSubgroup _ _) _ _
        (by simp), Matrix.one_apply_ne hk, mul_zero]
    · simp
  exact Prod.ext
    (by simp [besselSimpleRootSum_apply, hmul])
    (by simp [besselSimpleRootSum_apply, hmul])

/-- Right multiplication by `(V.besselLeviSection Y a)⁻¹` preserves the adelic simple-root sum. -/
@[simp]
theorem besselSimpleRootSum_mul_inv_besselLeviSection (g : adelicUnitaryGroup E s)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselSimpleRootSum Y (g * (V.besselLeviSection Y a)⁻¹) = V.besselSimpleRootSum Y g := by
  rw [← map_inv, besselSimpleRootSum_mul_besselLeviSection]

/-! ### Comparison with the graded unipotent character and source function -/

omit [IsCMField E] in
private theorem mulShift_comp_inl_inr {M : Type*} [CommMonoid M] (ψ : AddChar 𝔸[E] M) (j : E)
    [Invertible (2 : InfiniteAdeleRing E)] [Invertible (2 : 𝔸ᶠ[E])]
    (h2_inf : (⅟2 : InfiniteAdeleRing E) = algebraMap E (InfiniteAdeleRing E) 2⁻¹)
    (h2_fin : (⅟2 : 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] 2⁻¹) :
    (ψ.mulShift (algebraMap E 𝔸[E] (j / 2))).compAddMonoidHom (AddMonoidHom.inl _ _) =
        (ψ.compAddMonoidHom (AddMonoidHom.inl _ _)).mulShift
          (⅟2 * algebraMap E (InfiniteAdeleRing E) j) ∧
      (ψ.mulShift (algebraMap E 𝔸[E] (j / 2))).compAddMonoidHom (AddMonoidHom.inr _ _) =
        (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)).mulShift
          (⅟2 * algebraMap E 𝔸ᶠ[E] j) := by
  constructor <;> ext x
  · rw [AddChar.compAddMonoidHom_apply, AddChar.mulShift_apply, AddChar.mulShift_apply,
      AddChar.compAddMonoidHom_apply, AddMonoidHom.inl_apply, AddMonoidHom.inl_apply]
    exact congrArg ψ (Prod.ext (by simp [AdeleRing.algebraMap_fst_def, div_eq_inv_mul, h2_inf,
      mul_assoc]) (by simp))
  · rw [AddChar.compAddMonoidHom_apply, AddChar.mulShift_apply, AddChar.mulShift_apply,
      AddChar.compAddMonoidHom_apply, AddMonoidHom.inr_apply, AddMonoidHom.inr_apply]
    exact congrArg ψ (Prod.ext (by simp) (by simp [AdeleRing.algebraMap_snd_def, div_eq_inv_mul,
      h2_fin, mul_assoc]))

/-- **The twisted unipotent character on `R(𝔸)` is the Bessel simple-root character.** Let `ψ` be a
star-invariant additive character of `𝔸[E]`, `j ∈ E` skew-adjoint (`star j = -j`), and `c ∈ E`
self-adjoint (`star c = c`). Then for every `r ∈ R(𝔸)`, the unipotent character
`V.besselUnipotentChar Y` for `ψ` twisted by `j / 2` equals `ψ (j * c * σ(r))`. -/
theorem besselUnipotentChar_mulShift_eq_besselSimpleRootSum {M : Type*} [CommMonoid M]
    {ψ : AddChar 𝔸[E] M} (hψ : ∀ a : 𝔸[E], ψ (star a.1, star a.2) = ψ a) {j : E}
    (hj : star j = -j) (hc : star c = c) {r : adelicUnitaryGroup E s} (hr : r ∈ V.besselGroup Y) :
    V.besselUnipotentChar Y (ψ.mulShift (algebraMap E 𝔸[E] (j / 2))) r =
      ψ (algebraMap E 𝔸[E] (j * c) * V.besselSimpleRootSum Y r) := by
  let _ : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (2 : InfiniteAdeleRing E) :=
    (Invertible.map (algebraMap E (InfiniteAdeleRing E)) (2 : E)).copy 2 (map_ofNat _ 2).symm
  let _ : Invertible (2 : 𝔸ᶠ[E]) :=
    (Invertible.map (algebraMap E 𝔸ᶠ[E]) (2 : E)).copy 2 (map_ofNat _ 2).symm
  rw [mem_besselGroup_iff_splitCoords_mem_besselS] at hr
  have h2_inf : (⅟2 : InfiniteAdeleRing E) = algebraMap E (InfiniteAdeleRing E) 2⁻¹ :=
    invOf_eq_right_inv (by rw [← map_ofNat (algebraMap E (InfiniteAdeleRing E)) 2, ← map_mul,
      mul_inv_cancel₀ two_ne_zero, map_one])
  have h2_fin : (⅟2 : 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] 2⁻¹ :=
    invOf_eq_right_inv (by rw [← map_ofNat (algebraMap E 𝔸ᶠ[E]) 2, ← map_mul,
      mul_inv_cancel₀ two_ne_zero, map_one])
  obtain ⟨h_inf_shift, h_fin_shift⟩ := mulShift_comp_inl_inr ψ j h2_inf h2_fin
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
  rw [besselUnipotentChar_def, h_inf_shift, h_fin_shift,
    ← V.splitGramGrading_unitaryGroupEquiv_infiniteSplitCoords Y r,
    ← V.splitGramGrading_unitaryGroupEquiv_finiteSplitCoords Y r,
    gradedUnipotentChar_mulShift_splitGramGrading_of_mem_besselS
      (by rw [← algebraMap_star_comm, hj, map_neg]) (by rw [← algebraMap_star_comm, hc])
      hψ_inf hr.1,
    gradedUnipotentChar_mulShift_splitGramGrading_of_mem_besselS
      (by rw [← algebraMap_star_comm, hj, map_neg]) (by rw [← algebraMap_star_comm, hc])
      hψ_fin hr.2,
    AddChar.compAddMonoidHom_apply, AddChar.compAddMonoidHom_apply, AddMonoidHom.inl_apply,
    AddMonoidHom.inr_apply, ← AddChar.map_add_eq_mul]
  exact congrArg ψ (Prod.ext
    (by simp [besselSimpleRootSum_apply, AdeleRing.algebraMap_fst_def, map_mul])
    (by simp [besselSimpleRootSum_apply, AdeleRing.algebraMap_snd_def, map_mul]))

/-- **Factorization of the equivariant source function via the Bessel simple-root character.**
For a star-invariant `ψ : AddChar 𝔸[E] M`, skew-adjoint `j : E`, and self-adjoint `c : E`, the
source function `V.besselSourceFn Y` for `ψ` twisted by `j / 2` satisfies
`𝒲_F(r) = ψ (j * c * σ(r)) * F (p(r))` for every `r ∈ R(𝔸)`. -/
theorem besselSourceFn_mulShift_eq_besselSimpleRootSum_mul {M : Type*} [CommMonoid M]
    {ψ : AddChar 𝔸[E] M} (hψ : ∀ a : 𝔸[E], ψ (star a.1, star a.2) = ψ a) {j : E}
    (hj : star j = -j) (hc : star c = c) (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M)
    (r : V.besselGroup Y) :
    V.besselSourceFn Y (ψ.mulShift (algebraMap E 𝔸[E] (j / 2))) F r =
      ψ (algebraMap E 𝔸[E] (j * c) * V.besselSimpleRootSum Y r) * F (V.besselLevi Y r) := by
  rw [besselSourceFn_apply,
    V.besselUnipotentChar_mulShift_eq_besselSimpleRootSum Y hψ hj hc
      (mul_mem r.property (inv_mem (V.besselLeviSection_mem_besselGroup Y _))),
    besselSimpleRootSum_mul_inv_besselLeviSection]

end TauCeti.FramedHermitianSpace
