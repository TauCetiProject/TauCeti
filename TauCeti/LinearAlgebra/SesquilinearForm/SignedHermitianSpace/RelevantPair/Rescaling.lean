/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.SkewHermitian

/-!
# Rescaling relevant pairs of hermitian spaces

Let `K` be a commutative ring with an involution `σ`, and let `c` be a unit of `K` fixed by `σ`:
for a quadratic extension `E / F`, an element of `F^×`. Multiplying the forms of hermitian spaces
`W` and `V` by `c` (`TauCeti.SignedHermitianSpace.unitsSMul`) changes neither their unitary groups
(`TauCeti.SignedHermitianSpace.isometryGroup_unitsSMul`) nor orthogonal complements
(`TauCeti.SignedHermitianSpace.orthogonalBilin_unitsSMul_form`), and this file shows that it
transports the relative data of a relevant pair `i : W → V` of codimension `2 r + 1`:

* the rescaled relevant complement `c (H^r ⊥ ⟨a⟩)` is isometric to `H^r ⊥ ⟨c a⟩`, by
  `((u, v), t) ↦ ((u, c v), t)`
  (`TauCeti.SignedHermitianSpace.IsometryEquiv.relevantComplementUnitsSMul`);
* hence `i` is a relevant pair for the rescaled forms exactly when it is one for the original
  forms (`TauCeti.SignedHermitianSpace.isRelevantPair_unitsSMul_iff`), the line `⟨a⟩` of the
  complement becoming `⟨c a⟩`;
* a frame `x`, `y`, `e` of `i` gives the frame `x`, `c⁻¹ y`, `e` of `i` for forms `c` times the
  original ones (`TauCeti.SignedHermitianSpace.RelevantFrame.rescale`). The isotropic flag spanned
  by the `xⱼ` and the line vector `e` are unchanged, as are the pairings `h(yⱼ, v)`
  (`TauCeti.SignedHermitianSpace.RelevantFrame.form_rescale_y`), while the line norm `h e e` is
  multiplied by `c`. Rescaling frames satisfies identity and composition laws
  (`TauCeti.SignedHermitianSpace.RelevantFrame.rescale_one`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.rescale_rescale`), and is a bijection between the
  frames for the two forms (`TauCeti.SignedHermitianSpace.RelevantFrame.unitsSMulEquiv`).

For `ℂ / ℝ` and `c = -1` this is the identification of `U(p, q)` with `U(q, p)`: a hermitian space
and its negative have the same unitary group, and rescaling exchanges the relevant complements
`H^r ⊥ ⟨a⟩` and `H^r ⊥ ⟨-a⟩` with the two signs of the line.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §12 and §18.
-/

public section

namespace TauCeti

namespace SignedHermitianSpace

variable {K W V : Type*} [CommRing K] {σ : K →+* K}
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW HW' HW'' : SignedHermitianSpace K W σ 1} {HV HV' HV'' : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} {r : ℕ}

/-- The inverse of a unit fixed by `σ` is fixed by `σ`. -/
private theorem map_units_inv_of_map_eq {c : Kˣ} (hc : σ c = c) : σ ↑c⁻¹ = ↑c⁻¹ :=
  Units.eq_inv_of_mul_eq_one_left (by rw [← hc, ← map_mul, Units.mul_inv, map_one])

/-! ### Rescaling frames -/

/-- Replacing the dual hyperbolic vectors `y` by `a • y` for a unit `a` does not change the span
of a frame. -/
private theorem range_relevantComplementMap_smul_right (x y : Fin r → V) (e : V) {a : K}
    (ha : IsUnit a) :
    LinearMap.range (relevantComplementMap K x (fun j ↦ a • y j) e) =
      LinearMap.range (relevantComplementMap K x y e) := by
  simp only [range_relevantComplementMap, range_hyperbolicFrameMap, Set.range_smul,
    Submodule.span_smul_eq_of_isUnit _ _ ha]

namespace RelevantFrame

variable (f : RelevantFrame HW HV i r)

/-- **Rescaling frames.** If the forms of `W` and `V` are replaced by `c` times themselves, for a
unit `c`, a frame `x`, `y`, `e` of `i` gives the frame `x`, `c⁻¹ y`, `e` of `i` for the new
forms. The isotropic vectors and the line vector are unchanged, and the line norm `h e e` is
multiplied by `c`. -/
def rescale (c : Kˣ) (hW : ∀ w w', HW'.form w w' = c * HW.form w w')
    (hV : ∀ v v', HV'.form v v' = c * HV.form v v') : RelevantFrame HW' HV' i r where
  x := f.x
  y j := (↑c⁻¹ : K) • f.y j
  e := f.e
  map_app w w' := by rw [hV, hW, f.map_app]
  isHyperbolicFrame :=
    ⟨fun j k ↦ by rw [hV, f.isHyperbolicFrame.form_left, mul_zero],
      fun j k ↦ by simp [hV, f.isHyperbolicFrame.form_right],
      fun j k ↦ by simp [hV, f.isHyperbolicFrame.form_left_right]⟩
  isUnit_form_self := hV f.e f.e ▸ c.isUnit.mul f.isUnit_form_self
  form_x_e j := by rw [hV, f.form_x_e, mul_zero]
  form_y_e j := by simp [hV, f.form_y_e]
  form_apply_x w j := by rw [hV, f.form_apply_x, mul_zero]
  form_apply_y w j := by simp [hV, f.form_apply_y]
  form_apply_e w := by rw [hV, f.form_apply_e, mul_zero]
  sup_eq_top := by
    rw [range_relevantComplementMap_smul_right _ _ _ c⁻¹.isUnit, f.sup_eq_top]

/-- The rescaled frame has the same isotropic vectors `xⱼ`. -/
@[simp]
theorem rescale_x (c : Kˣ) (hW : ∀ w w', HW'.form w w' = c * HW.form w w')
    (hV : ∀ v v', HV'.form v v' = c * HV.form v v') : (f.rescale c hW hV).x = f.x :=
  (rfl)

/-- The rescaled frame has dual isotropic vectors `c⁻¹ yⱼ`. -/
@[simp]
theorem rescale_y (c : Kˣ) (hW : ∀ w w', HW'.form w w' = c * HW.form w w')
    (hV : ∀ v v', HV'.form v v' = c * HV.form v v') :
    (f.rescale c hW hV).y = fun j ↦ (↑c⁻¹ : K) • f.y j :=
  (rfl)

/-- For `c` fixed by `σ`, rescaling a frame does not change the pairings `h(yⱼ, v)` of its dual
isotropic vectors with the vectors of `V`. -/
theorem form_rescale_y (c : Kˣ) (hc : σ c = c) (hW : ∀ w w', HW'.form w w' = c * HW.form w w')
    (hV : ∀ v v', HV'.form v v' = c * HV.form v v') (j : Fin r) (v : V) :
    HV'.form ((f.rescale c hW hV).y j) v = HV.form (f.y j) v := by
  simp [hV, map_units_inv_of_map_eq hc]

/-- The rescaled frame has the same line vector `e`. -/
@[simp]
theorem rescale_e (c : Kˣ) (hW : ∀ w w', HW'.form w w' = c * HW.form w w')
    (hV : ∀ v v', HV'.form v v' = c * HV.form v v') : (f.rescale c hW hV).e = f.e :=
  (rfl)

/-- Rescaling by `1` is the identity. -/
@[simp]
theorem rescale_one : f.rescale 1 (by simp) (by simp) = f := by
  ext <;> simp

/-- Rescaling by `c` and then by `d` is rescaling by `d c`. -/
theorem rescale_rescale (c d : Kˣ) (hW : ∀ w w', HW'.form w w' = c * HW.form w w')
    (hV : ∀ v v', HV'.form v v' = c * HV.form v v')
    (hW' : ∀ w w', HW''.form w w' = d * HW'.form w w')
    (hV' : ∀ v v', HV''.form v v' = d * HV'.form v v') :
    (f.rescale c hW hV).rescale d hW' hV' =
      f.rescale (d * c) (fun w w' ↦ by rw [hW', hW, Units.val_mul, mul_assoc])
        (fun v v' ↦ by rw [hV', hV, Units.val_mul, mul_assoc]) := by
  ext <;> simp [smul_smul, mul_comm]

/-- **Frames of rescaled spaces.** For a unit `c` fixed by `σ`, rescaling is a bijection between
the frames of `i` for the forms of `W` and `V` and its frames for the forms multiplied by `c`,
with inverse rescaling by `c⁻¹`. -/
def unitsSMulEquiv (c : Kˣ) (hc : σ c = c) :
    RelevantFrame HW HV i r ≃
      RelevantFrame (HW.unitsSMul c (by simpa using hc)) (HV.unitsSMul c (by simpa using hc)) i r
    where
  toFun f := f.rescale c (unitsSMul_form_apply _ _ _) (unitsSMul_form_apply _ _ _)
  invFun g := g.rescale c⁻¹ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  left_inv f := by ext <;> simp [smul_smul]
  right_inv g := by ext <;> simp [smul_smul]

/-- The bijection rescales frames by `c`. -/
@[simp]
theorem unitsSMulEquiv_apply (c : Kˣ) (hc : σ c = c) :
    unitsSMulEquiv c hc f = f.rescale c (unitsSMul_form_apply _ _ _) (unitsSMul_form_apply _ _ _) :=
  (rfl)

/-- The inverse bijection rescales frames by `c⁻¹`. -/
@[simp]
theorem unitsSMulEquiv_symm_apply (c : Kˣ) (hc : σ c = c)
    (g : RelevantFrame (HW.unitsSMul c (by simpa using hc)) (HV.unitsSMul c (by simpa using hc))
      i r) :
    (unitsSMulEquiv c hc).symm g = g.rescale c⁻¹ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) :=
  (rfl)

end RelevantFrame

/-! ### Rescaling relevant pairs -/

variable [RingHomInvPair σ σ]

variable (K σ) in
/-- **The rescaled relevant complement.** For a unit `c` fixed by `σ`, the relevant complement
`H^r ⊥ ⟨a⟩` with its form multiplied by `c` is isometric to `H^r ⊥ ⟨c a⟩`, by
`((u, v), t) ↦ ((u, c v), t)`. -/
def IsometryEquiv.relevantComplementUnitsSMul (r : ℕ) (a : K) (ha : σ a = a) (hu : IsUnit a)
    (c : Kˣ) (hc : σ c = c) :
    IsometryEquiv ((relevantComplement K σ r a ha hu).unitsSMul c (by simpa using hc))
      (relevantComplement K σ r (c * a) (by rw [map_mul, hc, ha]) (c.isUnit.mul hu)) :=
  { ((LinearEquiv.refl K _).prodCongr (DistribMulAction.toLinearEquiv K _ c)).prodCongr
      (LinearEquiv.refl K _) with
    map_app' := fun p q ↦ by
      simp [relevantComplement_form_apply, Units.smul_def, hc, mul_add, Finset.mul_sum,
        mul_assoc, mul_left_comm _ (c : K)] }

variable (K σ) in
/-- The rescaled relevant complement isometry sends `((u, v), t)` to `((u, c v), t)`. -/
@[simp]
theorem IsometryEquiv.relevantComplementUnitsSMul_apply (r : ℕ) (a : K) (ha : σ a = a)
    (hu : IsUnit a) (c : Kˣ) (hc : σ c = c) (p : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) :
    IsometryEquiv.relevantComplementUnitsSMul K σ r a ha hu c hc p =
      ((p.1.1, (c : K) • p.1.2), p.2) :=
  (rfl)

variable (K σ) in
/-- The inverse of the rescaled relevant complement isometry sends `((u, v), t)` to
`((u, c⁻¹ v), t)`. -/
@[simp]
theorem IsometryEquiv.relevantComplementUnitsSMul_symm_apply (r : ℕ) (a : K) (ha : σ a = a)
    (hu : IsUnit a) (c : Kˣ) (hc : σ c = c) (p : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) :
    (IsometryEquiv.relevantComplementUnitsSMul K σ r a ha hu c hc).symm p =
      ((p.1.1, (↑c⁻¹ : K) • p.1.2), p.2) := by
  simp [IsometryEquiv.symm_apply_eq, smul_smul]

/-- **Rescaling relevant pairs.** If `i` makes `(W, V)` a relevant pair of codimension `2 r + 1`,
it does so for the forms of `W` and `V` multiplied by a unit `c` fixed by `σ`; the line `⟨a⟩` of
the complement becomes `⟨c a⟩`. -/
theorem IsRelevantPair.unitsSMul (h : IsRelevantPair HW HV i r) (c : Kˣ) (hc : σ c = c) :
    IsRelevantPair (HW.unitsSMul c (by simpa using hc)) (HV.unitsSMul c (by simpa using hc))
      i r := by
  obtain ⟨hmap, a, ha, hu, j, hj, hjC⟩ := h
  set φ := IsometryEquiv.relevantComplementUnitsSMul K σ r a ha hu c hc
  refine ⟨fun w w' ↦ by simp [hmap], c * a, by rw [map_mul, hc, ha], c.isUnit.mul hu,
    j ∘ₗ φ.symm.toLinearEquiv.toLinearMap, fun p q ↦ ?_, ?_⟩
  · rw [← φ.symm.map_app p q]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, IsometryEquiv.coe_toLinearEquiv,
      unitsSMul_form_apply, hj]
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, hjC,
      orthogonalBilin_unitsSMul_form]

/-- **Relevance is invariant under rescaling.** For a unit `c` fixed by `σ`, `i` makes `(W, V)` a
relevant pair of codimension `2 r + 1` for the forms multiplied by `c` exactly when it does so for
the original forms. -/
theorem isRelevantPair_unitsSMul_iff (c : Kˣ) (hc : σ c = c) :
    IsRelevantPair (HW.unitsSMul c (by simpa using hc)) (HV.unitsSMul c (by simpa using hc)) i r ↔
      IsRelevantPair HW HV i r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.unitsSMul c hc⟩
  simpa only [unitsSMul_unitsSMul_inv] using h.unitsSMul c⁻¹ (map_units_inv_of_map_eq hc)

end SignedHermitianSpace

end TauCeti
