/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SubspaceMean.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import TauCeti.LinearAlgebra.Matrix.CoordinateSubspace

/-!
# Constant terms along the coordinates of positive degree

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s` on
`ι`, and `deg : ι → ℤ` a degree with `J r r' = 0` when `deg r + deg r' > 0`. Then the subspace
`Z₊` of vectors supported in positive degree is isotropic. For a bounded form `θ` on `𝒮(V)`
invariant under `x⁻¹ E^ι` and a finite measure `ν` on `Z₊(𝔸) / Z₊(E)`, the *constant term* at an
adelic vector `w` is the continuous linear form `f ↦ ∫ θ (ϱ (x⁻¹ v) ϱ (x⁻¹ w) f) dν(v)`.

## Main definitions

* `TauCeti.posDegreeSubspace`: the vectors of `E^ι` vanishing on the coordinates of degree `≤ 0`.
* `TauCeti.nonnegDegreeSubspace`: the vectors of `E^ι` vanishing on the coordinates of degree `< 0`.
* `TauCeti.FramedHermitianSpace.constantTerm`: the constant term at `w`, a form on `𝒮(V)`.

## Main results

* `TauCeti.range_mulVecLin_submatrix_one_eq_posDegreeSubspace`: `Z₊` is spanned by the coordinate
  vectors of positive degree.
* `FramedHermitianSpace.gramForm_eq_zero_of_mem_nonnegDegreeSubspace_of_mem_posDegreeSubspace`:
  the vectors of degree `≥ 0` are orthogonal to `Z₊`; in particular `Z₊` is isotropic
  (`TauCeti.FramedHermitianSpace.gramForm_eq_zero_of_mem_posDegreeSubspace`).
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_posDegree_rationalVectors_eq_one`: the
  adelic datum pairs `Z₊(𝔸)` trivially with the rational vectors of degree `≥ 0`.
* `TauCeti.FramedHermitianSpace.constantTerm_eq_integral`: the constant term as a mean.
* `TauCeti.FramedHermitianSpace.constantTerm_algebraMap_comp_congr`,
  `TauCeti.FramedHermitianSpace.constantTerm_algebraMap_comp_out_mk`: rational shift invariance.
* `TauCeti.FramedHermitianSpace.constantTerm_dataHeisenbergRep`,
  `TauCeti.FramedHermitianSpace.constantTerm_algebraMap_comp_dataHeisenbergRep_rationalVectors`: the
  constant terms of the translates of `f` by adelic points of positive degree and by rational
  vectors.
* `TauCeti.FramedHermitianSpace.constantTerm_eq_adelicHeisenbergDatum_mul`: the shift law.

## References

Adapted from `New.Grading.constTerm`, `New.Grading.constTerm_congr_rat` and
`New.Grading.constTerm_eq_homBicharacter_mul` in `grh/src/Lib/Weil/Periods/ConstantTerm.lean` of
grh-lean (https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/ConstantTerm.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), and from `New.Grading.nonnegMaps` in
`src/Lib/Weil/Periods/Grading.lean` of its descendant
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`.
The translation laws are adapted from `New.Grading.constTerm_homHeisenbergOp_formAdjoint` in
`src/Lib/Weil/Periods/ConstantTerm.lean` of the same commit of the descendant.
There `θ` is evaluation at `0` on a space of graded homomorphisms; here the space, the degree and
`θ` are arbitrary.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} {deg : ι → ℤ}

variable (E) in
/-- The subspace `Z₊` of `E^ι` of the vectors vanishing on the coordinates of degree `≤ 0`. -/
def posDegreeSubspace (deg : ι → ℤ) : Submodule E (ι → E) :=
  Submodule.pi {r | deg r ≤ 0} fun _ ↦ ⊥

omit [NumberField E] in
/-- A vector lies in `Z₊` iff it vanishes on the coordinates of degree `≤ 0`. -/
@[simp] theorem mem_posDegreeSubspace {γ : ι → E} :
    γ ∈ posDegreeSubspace E deg ↔ ∀ r, deg r ≤ 0 → γ r = 0 := by
  simp [posDegreeSubspace, Submodule.mem_pi]

variable (E) in
/-- The subspace of `E^ι` of the vectors vanishing on the coordinates of negative degree, that is
the vectors of degree `≥ 0`. -/
def nonnegDegreeSubspace (deg : ι → ℤ) : Submodule E (ι → E) :=
  Submodule.pi {r | deg r < 0} fun _ ↦ ⊥

omit [NumberField E] in
/-- A vector lies in `nonnegDegreeSubspace E deg` iff it vanishes on the coordinates of negative
degree. -/
@[simp] theorem mem_nonnegDegreeSubspace {γ : ι → E} :
    γ ∈ nonnegDegreeSubspace E deg ↔ ∀ r, deg r < 0 → γ r = 0 := by
  simp [nonnegDegreeSubspace, Submodule.mem_pi]

omit [NumberField E] in
/-- A vector of positive degree has degree `≥ 0`. -/
theorem posDegreeSubspace_le_nonnegDegreeSubspace :
    posDegreeSubspace E deg ≤ nonnegDegreeSubspace E deg := fun _ hγ ↦
  mem_nonnegDegreeSubspace.2 fun r hr ↦ mem_posDegreeSubspace.1 hγ r hr.le

omit [NumberField E] in
/-- `Z₊` is spanned by the coordinate vectors of positive degree. -/
theorem range_mulVecLin_submatrix_one_eq_posDegreeSubspace [Fintype ι] [DecidableEq ι] :
    LinearMap.range ((1 : Matrix ι ι E).submatrix id
      (Subtype.val : {r // 0 < deg r} → ι)).mulVecLin = posDegreeSubspace E deg := by
  simp only [range_mulVecLin_submatrix_one_subtype, posDegreeSubspace, not_lt]

/-- An adelic vector lies in `Z₊(𝔸)` iff it vanishes on the coordinates of degree `≤ 0`. -/
@[simp] theorem mem_adelicPoints_posDegreeSubspace [Finite ι] {a : ι → 𝔸[E]} :
    a ∈ (posDegreeSubspace E deg).adelicPoints ↔ ∀ r, deg r ≤ 0 → a r = 0 :=
  Submodule.mem_adelicPoints_pi_bot_iff

namespace FramedHermitianSpace
variable [IsCMField E] [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- If `J r r' = 0` whenever `deg r + deg r' > 0`, the vectors of degree `≥ 0` are orthogonal to the
vectors of positive degree. -/
theorem gramForm_eq_zero_of_mem_nonnegDegreeSubspace_of_mem_posDegreeSubspace
    (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0) {δ z : ι → E}
    (hδ : δ ∈ nonnegDegreeSubspace E deg) (hz : z ∈ posDegreeSubspace E deg) :
    V.gramForm δ z = 0 := by
  refine V.gramForm_eq_zero_of_forall_apply_eq_zero fun r r' h ↦ ?_
  have := not_imp_not.2 (hdeg r r') h
  rcases lt_or_ge (deg r) 0 with hr | hr
  · exact .inl (mem_nonnegDegreeSubspace.1 hδ r hr)
  · exact .inr (mem_posDegreeSubspace.1 hz r' (by omega))

/-- If `J r r' = 0` whenever `deg r + deg r' > 0`, then `Z₊` is isotropic for `J`. -/
theorem gramForm_eq_zero_of_mem_posDegreeSubspace
    (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0) {γ η : ι → E}
    (hγ : γ ∈ posDegreeSubspace E deg) (hη : η ∈ posDegreeSubspace E deg) :
    V.gramForm γ η = 0 :=
  V.gramForm_eq_zero_of_mem_nonnegDegreeSubspace_of_mem_posDegreeSubspace hdeg
    (posDegreeSubspace_le_nonnegDegreeSubspace hγ) hη

/-- If `J r r' = 0` whenever `deg r + deg r' > 0`, the adelic datum pairs an adelic point `a`
of `Z₊` trivially with a rational vector `δ` of degree `≥ 0`. -/
theorem adelicHeisenbergDatum_posDegree_rationalVectors_eq_one
    (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0) (t : E) (ht : t ∈ skewAdjoint E)
    {a : ι → 𝔸[E]} (ha : a ∈ (posDegreeSubspace E deg).adelicPoints) {δ : ι → E}
    (hδ : δ ∈ nonnegDegreeSubspace E deg) :
    adelicHeisenbergDatum ι t ht s (V.frameCoords.symm a) (V.rationalVectors δ) = 1 := by
  rw [adelicHeisenbergDatum_rationalVectors, ContinuousAddEquiv.apply_symm_apply,
    Finset.sum_eq_zero, AddChar.map_zero_eq_one, Circle.coe_one]
  refine fun i _ ↦ (le_or_gt (deg i) 0).elim
    (fun hi ↦ by simp [mem_adelicPoints_posDegreeSubspace.1 ha i hi]) fun hi ↦ ?_
  have h : (star δ ᵥ* V.gram) i = 0 := Finset.sum_eq_zero fun k _ ↦ (lt_or_ge (deg k) 0).elim
    (fun hk ↦ by simp [mem_nonnegDegreeSubspace.1 hδ k hk]) fun hk ↦ by simp [hdeg k i (by omega)]
  simp [h]

variable {Φ : CMType E} (W : WeilData Φ) (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0)
  {θ : W.spaceOfData s →L[ℂ] ℂ}
  (hθ : ∀ γ f, θ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  [OpensMeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)) [IsFiniteMeasure ν]

/-- The **constant term** at an adelic vector `w` in frame coordinates, along positive degree:
the continuous linear form sending `f` to the `ν`-mean of `θ (ϱ (x⁻¹ v) ϱ (x⁻¹ w) f)` over `v`. -/
def constantTerm (w : ι → 𝔸[E]) : W.spaceOfData s →L[ℂ] ℂ :=
  (V.subspaceMean W (fun _ hγ _ hη ↦ V.gramForm_eq_zero_of_mem_posDegreeSubspace hdeg hγ hη)
    (fun γ _ ↦ hθ γ) ν).comp (W.dataHeisenbergRep s (V.frameCoords.symm w))

/-- The constant term at `w` is the subspace mean of `ϱ (x⁻¹ w) f`. -/
theorem constantTerm_eq_subspaceMean (w : ι → 𝔸[E]) (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν w f = V.subspaceMean W
      (fun _ hγ _ hη ↦ V.gramForm_eq_zero_of_mem_posDegreeSubspace hdeg hγ hη) (fun γ _ ↦ hθ γ)
      ν (W.dataHeisenbergRep s (V.frameCoords.symm w) f) := by
  rw [constantTerm, ContinuousLinearMap.comp_apply]

/-- The constant term at `w` has norm at most `ν(Z₊(𝔸) / Z₊(E)) ‖θ‖`. -/
theorem norm_constantTerm_le (w : ι → 𝔸[E]) :
    ‖V.constantTerm W hdeg hθ ν w‖ ≤ ν.real Set.univ * ‖θ‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp))).trans (norm_subspaceMean_le ..)

/-- The constant term is the `ν`-integral of `θ (ϱ (x⁻¹ v) ϱ (x⁻¹ w) f)`, `v` a representative. -/
theorem constantTerm_eq_integral (w : ι → 𝔸[E]) (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν w f =
      ∫ q, θ (W.dataHeisenbergRep s
        (V.frameCoords.symm (Quotient.out q : (posDegreeSubspace E deg).adelicPoints))
        (W.dataHeisenbergRep s (V.frameCoords.symm w) f)) ∂ν :=
  (constantTerm_eq_subspaceMean ..).trans (subspaceMean_apply ..)

/-- **The constant terms at rational vectors agreeing in negative degree agree.** -/
theorem constantTerm_algebraMap_comp_congr {γ γ' : ι → E} (h : ∀ r, deg r < 0 → γ r = γ' r)
    (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν (algebraMap E 𝔸[E] ∘ γ) f =
      V.constantTerm W hdeg hθ ν (algebraMap E 𝔸[E] ∘ γ') f := by
  simp only [constantTerm_eq_integral, ← rationalVectors_eq_frameCoords_symm]
  congr 1 with q
  set β := adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s
  set ϱ := W.dataHeisenbergRep s
  set a := V.frameCoords.symm (Quotient.out q : (posDegreeSubspace E deg).adelicPoints)
  set d := V.rationalVectors (γ - γ')
  have h₁ : β a d = 1 := V.adelicHeisenbergDatum_posDegree_rationalVectors_eq_one hdeg _ _
    (Quotient.out q).property <|
      mem_nonnegDegreeSubspace.2 fun r hr ↦ sub_eq_zero.2 (h r hr)
  have h₂ : β d a = 1 := by simpa [h₁] using β.apply_mul_apply_swap a d
  have h₃ : β d (V.rationalVectors γ') = 1 :=
    (W.isSelfDualLattice_rationalVectors V).apply_eq_one _ _
  have hγ : V.rationalVectors γ = d + V.rationalVectors γ' := by rw [← map_add, sub_add_cancel]
  have hc (g) : ϱ a (ϱ d g) = ϱ d (ϱ a g) := by
    rw [← ϱ.apply_add_of_apply_eq_one h₁, add_comm, ϱ.apply_add_of_apply_eq_one h₂]
  rw [hγ, ϱ.apply_add_of_apply_eq_one h₃, hc, hθ]

/-- The constant term at the chosen representative of the class of a rational vector `γ`, modulo the
vectors of degree `≥ 0`, is the constant term at `γ`. -/
@[simp] theorem constantTerm_algebraMap_comp_out_mk (γ : ι → E) (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν (algebraMap E 𝔸[E] ∘ Quotient.out
        (Submodule.Quotient.mk γ : (ι → E) ⧸ nonnegDegreeSubspace E deg)) f =
      V.constantTerm W hdeg hθ ν (algebraMap E 𝔸[E] ∘ γ) f :=
  V.constantTerm_algebraMap_comp_congr W hdeg hθ ν (fun r hr ↦ sub_eq_zero.1 <|
    mem_nonnegDegreeSubspace.1
      ((Submodule.Quotient.eq _).1 (Submodule.Quotient.mk_out (Submodule.Quotient.mk γ))) r hr) f

/-- Translating `f` by a rational vector `T` shifts the constant terms at rational vectors by
`T`. -/
@[simp] theorem constantTerm_algebraMap_comp_dataHeisenbergRep_rationalVectors (γ T : ι → E)
    (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν (algebraMap E 𝔸[E] ∘ γ)
        (W.dataHeisenbergRep s (V.rationalVectors T) f) =
      V.constantTerm W hdeg hθ ν (algebraMap E 𝔸[E] ∘ (γ + T)) f := by
  rw [constantTerm_eq_subspaceMean, constantTerm_eq_subspaceMean,
    ← rationalVectors_eq_frameCoords_symm, ← rationalVectors_eq_frameCoords_symm, map_add,
    HeisenbergDatum.Representation.apply_add_of_apply_eq_one _
      ((W.isSelfDualLattice_rationalVectors V).apply_eq_one _ _)]

/-- Translating `f` by an adelic point `a` of positive degree multiplies the constant term at `w` by
`β_s(x⁻¹ w, x⁻¹ a)²`, for `ν` right-invariant. -/
theorem constantTerm_dataHeisenbergRep
    [MeasurableAdd ((posDegreeSubspace E deg).adelicPoints ⧸
      (posDegreeSubspace E deg).rationalPoints)] [ν.IsAddRightInvariant]
    {a : ι → 𝔸[E]} (ha : a ∈ (posDegreeSubspace E deg).adelicPoints) (w : ι → 𝔸[E])
    (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν w (W.dataHeisenbergRep s (V.frameCoords.symm a) f) =
      adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s (V.frameCoords.symm w)
        (V.frameCoords.symm a) ^ 2 * V.constantTerm W hdeg hθ ν w f := by
  rw [constantTerm_eq_subspaceMean, constantTerm_eq_subspaceMean,
    HeisenbergDatum.Representation.apply_apply_comm, map_smul, smul_eq_mul,
    V.subspaceMean_apply_dataHeisenbergRep W _ _ ν ha]

/-- **The constant term under a change of degree `≥ 1`**: if `w` and `w'` agree in degree `≤ 0`,
the constant term at `w'` is `β_s (x⁻¹ w, x⁻¹ w')` times that at `w`, for `ν` right-invariant. -/
theorem constantTerm_eq_adelicHeisenbergDatum_mul
    [MeasurableAdd ((posDegreeSubspace E deg).adelicPoints ⧸
      (posDegreeSubspace E deg).rationalPoints)] [ν.IsAddRightInvariant]
    {w w' : ι → 𝔸[E]} (h : ∀ r, deg r ≤ 0 → w r = w' r) (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν w' f =
      adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s (V.frameCoords.symm w)
        (V.frameCoords.symm w') * V.constantTerm W hdeg hθ ν w f := by
  set β := adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s
  set x := V.frameCoords.symm
  have hc : W.dataHeisenbergRep s (x (w - w')) (W.dataHeisenbergRep s (x w') f) =
      β (x (w - w')) (x w') • W.dataHeisenbergRep s (x w) f := by
    rw [HeisenbergDatum.Representation.apply_apply, ← map_add, sub_add_cancel]
  have hβ : β (x (w - w')) (x w') = β (x w) (x w') := by simp [HeisenbergDatum.map_sub_left]
  rw [constantTerm_eq_subspaceMean, constantTerm_eq_subspaceMean,
    ← V.subspaceMean_apply_dataHeisenbergRep W _ _ ν (a := w - w') (by simpa [sub_eq_zero]),
    hc, hβ, map_smul, smul_eq_mul]

end FramedHermitianSpace

end TauCeti
