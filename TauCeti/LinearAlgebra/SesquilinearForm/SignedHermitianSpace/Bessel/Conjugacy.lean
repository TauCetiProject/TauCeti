/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Bessel.Transport
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair.LineNorm
import TauCeti.LinearAlgebra.Span.UnitsSMul

/-!
# Conjugacy of Bessel characters under changes of auxiliary data

For two arbitrary frames of a fixed relevant pair and a unit `t`, conjugation by an element
of `U(V)` fixing the smaller space pointwise carries the first Bessel subgroup to the second
and multiplies its additive coordinate by `t`. This accounts simultaneously for changes of
isotropic flag, hyperbolic basis, line generator and additive character.

The diagonal change of frame `besselDilation a t` multiplies the line vector by `a` and
the isotropic vectors by `a t^r, …, a t`, with inverse conjugate weights on the dual vectors.
The common factor `a` matches line norms. It cancels in every simple coordinate, including
the last one. The ratio of successive weights contributes `t⁻¹`, so transporting to this
dilated frame multiplies the coordinate in the original target frame by `t`.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*, §12.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace.RelevantFrame

variable {K W V : Type*} [CommRing K] {σ : K →+* K}
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} {r : ℕ} (f : RelevantFrame HW HV i r) (a t : Kˣ)

/-- Dilate the line by `a` and the hyperbolic frame with successive weights
`a t^r, …, a t` and their conjugate inverses. -/
def besselDilation : RelevantFrame HW HV i r where
  x k := (a * t ^ (r - k.val)) • f.x k
  y k := (Units.map σ.toMonoidHom (a * t ^ (r - k.val)))⁻¹ • f.y k
  e := a • f.e
  map_app := f.map_app
  isHyperbolicFrame := by
    refine ⟨fun j k ↦ ?_, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · simp [Units.smul_def, f.isHyperbolicFrame.form_left]
    · simp [Units.smul_def, f.isHyperbolicFrame.form_right]
    · rw [Units.smul_def, Units.smul_def, HV.form_smul_smul,
        f.isHyperbolicFrame.form_left_right]
      split_ifs with h
      · subst k
        rw [mul_one]
        exact Units.mul_inv (Units.map σ.toMonoidHom (a * t ^ (r - j.val)))
      · simp
  isUnit_form_self := by
    rw [Units.smul_def, HV.form_smul_smul]
    exact (a.isUnit.map σ).mul (a.isUnit.mul f.isUnit_form_self)
  form_x_e j := by simp [Units.smul_def, f.form_x_e]
  form_y_e j := by simp [Units.smul_def, f.form_y_e]
  form_apply_x w j := by simp [Units.smul_def, f.form_apply_x]
  form_apply_y w j := by simp [Units.smul_def, f.form_apply_y]
  form_apply_e w := by simp [Units.smul_def, f.form_apply_e]
  sup_eq_top := by
    have h (v : Fin r → V) (u : Fin r → Kˣ) :
        Submodule.span K (Set.range fun k ↦ u k • v k) = Submodule.span K (Set.range v) := by
      simpa only [Set.image_univ] using Submodule.span_image_units_smul v u Set.univ
    simp only [SignedHermitianSpace.range_relevantComplementMap, range_hyperbolicFrameMap,
      h, Submodule.span_singleton_group_smul_eq]
    simpa only [SignedHermitianSpace.range_relevantComplementMap, range_hyperbolicFrameMap]
      using f.sup_eq_top

/-- The isotropic vectors have weights decreasing from `a t^r` to `a t`. -/
@[simp]
theorem besselDilation_x (k : Fin r) :
    (f.besselDilation a t).x k = (a * t ^ (r - k.val)) • f.x k :=
  (rfl)

/-- The dual isotropic vectors have the inverse conjugate weights. -/
@[simp]
theorem besselDilation_y (k : Fin r) :
    (f.besselDilation a t).y k = (Units.map σ.toMonoidHom (a * t ^ (r - k.val)))⁻¹ • f.y k :=
  (rfl)

/-- The line vector has weight `a`. -/
@[simp]
theorem besselDilation_e : (f.besselDilation a t).e = a • f.e :=
  (rfl)

/-- Unit weights leave the frame unchanged. -/
@[simp]
theorem besselDilation_one_one : f.besselDilation 1 1 = f := by
  ext <;> simp

/-- Successive dilations multiply both parameters. -/
theorem besselDilation_besselDilation (b u : Kˣ) :
    (f.besselDilation a t).besselDilation b u = f.besselDilation (b * a) (u * t) := by
  ext <;> simp [mul_pow, smul_smul, mul_comm, mul_left_comm, mul_assoc]

/-- Dilation preserves every step of the isotropic flag. -/
@[simp]
theorem spanFlag_besselDilation (j : ℕ) :
    spanFlag K (f.besselDilation a t).x j = spanFlag K f.x j := by
  rw [spanFlag_def, spanFlag_def]
  exact Submodule.span_image_units_smul f.x (fun k ↦ a * t ^ (r - k.val)) _

/-- Dilation leaves the Bessel unipotent subgroup unchanged. -/
@[simp]
theorem besselUnipotent_besselDilation :
    (f.besselDilation a t).besselUnipotent = f.besselUnipotent := by
  ext n
  rw [mem_besselUnipotent_iff, mem_besselUnipotent_iff]
  simp only [spanFlag_besselDilation, besselDilation_x, Units.smul_def, map_smul,
    ← smul_sub, Submodule.smul_mem_iff_of_isUnit _ (Units.isUnit _), map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, IsUnit.mul_right_eq_zero (IsUnit.map σ (Units.isUnit _))]

/-- The vector following `x k` has the next lower weight, ending with weight `a` on the line. -/
@[simp]
theorem characterVector_besselDilation (k : Fin r) :
    (f.besselDilation a t).characterVector k =
      (a * t ^ (r - (k.val + 1))) • f.characterVector k := by
  by_cases h : k.val + 1 < r
  · rw [characterVector_of_lt _ h, characterVector_of_lt _ h, besselDilation_x]
  · have he : k.val + 1 = r := by omega
    simp [characterVector_of_add_one_eq _ he, he]

/-- The Bessel coordinate in the dilated frame is the original coordinate divided by `t`. -/
theorem mul_toAdd_besselCoordinate_besselDilation
    (n : (f.besselDilation a t).besselUnipotent) :
    (t : K) * ((f.besselDilation a t).besselCoordinate n).toAdd =
      (f.besselCoordinate
        (MulEquiv.subgroupCongr (f.besselUnipotent_besselDilation a t) n)).toAdd := by
  have := f.ringHomInvPair
  rw [toAdd_besselCoordinate, toAdd_besselCoordinate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd : a * t ^ (r - k.val) = t * (a * t ^ (r - (k.val + 1))) := by
    rw [show r - k.val = (r - (k.val + 1)) + 1 by omega, pow_succ]
    ac_rfl
  rw [besselDilation_y, characterVector_besselDilation, Units.smul_def, Units.smul_def,
    map_smul ((n : HV.form.isometryGroup) : V ≃ₗ[K] V), HV.form_smul_smul,
    Units.coe_map_inv, MulEquiv.subgroupCongr_apply]
  simp only [RingHom.coe_toMonoidHom, RingHomInvPair.comp_apply_eq₂]
  rw [mul_left_comm, ← mul_assoc (t : K), ← Units.val_mul, ← hd, Units.inv_mul_cancel_left]

variable [RingHomInvPair σ σ]

/-- The Bessel subgroup of the dilated frame identifies with the original subgroup by the
identity on both components. Its coordinate changes by a scalar. -/
noncomputable def besselDilationEquiv :
    (f.besselDilation a t).besselUnipotent ⋊[(f.besselDilation a t).besselAction]
        HW.form.isometryGroup ≃* f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup :=
  SemidirectProduct.congr (MulEquiv.subgroupCongr (f.besselUnipotent_besselDilation a t))
    (MulEquiv.refl _) fun g ↦ MulEquiv.ext fun n ↦ Subtype.ext <| by
      simp [(f.besselDilation a t).unitaryEmbedding_eq f]

/-- The identification leaves the underlying unipotent element unchanged. -/
@[simp]
theorem besselDilationEquiv_left
    (p : (f.besselDilation a t).besselUnipotent ⋊[(f.besselDilation a t).besselAction]
      HW.form.isometryGroup) :
    (f.besselDilationEquiv a t p).left =
      MulEquiv.subgroupCongr (f.besselUnipotent_besselDilation a t) p.left :=
  (rfl)

/-- The identification fixes the smaller unitary group. -/
@[simp]
theorem besselDilationEquiv_right
    (p : (f.besselDilation a t).besselUnipotent ⋊[(f.besselDilation a t).besselAction]
      HW.form.isometryGroup) :
    (f.besselDilationEquiv a t p).right = p.right :=
  (rfl)

/-- The inverse identification also leaves the unipotent element unchanged. -/
@[simp]
theorem besselDilationEquiv_symm_left
    (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup) :
    ((f.besselDilationEquiv a t).symm p).left =
      (MulEquiv.subgroupCongr (f.besselUnipotent_besselDilation a t)).symm p.left :=
  (rfl)

/-- The inverse identification fixes the smaller unitary group. -/
@[simp]
theorem besselDilationEquiv_symm_right
    (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup) :
    ((f.besselDilationEquiv a t).symm p).right = p.right :=
  (rfl)

/-- The identification for a diagonal change of frame commutes with both embeddings. -/
theorem besselEmbedding_besselDilationEquiv
    (p : (f.besselDilation a t).besselUnipotent ⋊[(f.besselDilation a t).besselAction]
      HW.form.isometryGroup) :
    f.besselEmbedding (f.besselDilationEquiv a t p) = (f.besselDilation a t).besselEmbedding p := by
  simp [(f.besselDilation a t).unitaryEmbedding_eq f]

/-- Pulling the Bessel character back along the dilation shifts its additive character by `t`. -/
@[simp]
theorem besselCharacter_besselDilationEquiv {A : Type*} [CommMonoid A] (ψ : AddChar K A)
    (p : (f.besselDilation a t).besselUnipotent ⋊[(f.besselDilation a t).besselAction]
      HW.form.isometryGroup) :
    f.besselCharacter ψ (f.besselDilationEquiv a t p) =
      (f.besselDilation a t).besselCharacter (ψ.mulShift t) p := by
  rw [besselCharacter_apply, besselCharacter_apply, besselDilationEquiv_left,
    AddChar.mulShift_apply, mul_toAdd_besselCoordinate_besselDilation]

variable (f' : RelevantFrame HW HV i r)

/-- **Conjugacy with prescribed coordinate multiplier.** For any two frames of the same
pair, there is an isometry fixing the smaller space pointwise whose conjugation identifies
the embedded Bessel subgroups and multiplies the Bessel coordinate by the given unit `t`.
There is no equality assumption on the norms of the line vectors. -/
theorem exists_besselSubgroupEquiv_conj (t : Kˣ) :
    ∃ (g : HV.form.isometryGroup)
      (e : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup ≃*
        f'.besselUnipotent ⋊[f'.besselAction] HW.form.isometryGroup),
      (∀ w, (g : V ≃ₗ[K] V) (i w) = i w) ∧
      (∀ p, f'.besselEmbedding (e p) = MulAut.conj (g, 1) (f.besselEmbedding p)) ∧
      ∀ p, (f'.besselSubgroupCoordinate (e p)).toAdd =
        t * (f.besselSubgroupCoordinate p).toAdd := by
  obtain ⟨a, ha⟩ := f.exists_form_self_eq_form_smul f'
  let d := f'.besselDilation a t
  have hn : HV.form f.e f.e = HV.form d.e d.e := by simpa [d] using ha
  let ψ := f.isometryEquivOfFormEq d (IsometryEquiv.refl HW) hn
  let g : HV.form.isometryGroup := ⟨ψ.toLinearEquiv, ψ.toLinearEquiv_mem_isometryGroup⟩
  have hi (w : W) : g.val (i w) = i (LinearEquiv.refl K W w) := by simp [g, ψ]
  have hx (k : Fin r) : g.val (f.x k) = d.x k := by simp [g, ψ]
  have he : g.val f.e = d.e := by simp [g, ψ]
  have hw : ∀ x y, HW.form (LinearEquiv.refl K W x) (LinearEquiv.refl K W y) =
      ((1 : Kˣ) : K) * HW.form x y := by simp
  have hv : ∀ x y, HV.form (g.val x) (g.val y) = ((1 : Kˣ) : K) * HV.form x y :=
    fun x y ↦ by simpa using (LinearMap.mem_isometryGroup_iff.mp g.prop) x y
  let e := f.besselSubgroupCongr d (LinearEquiv.refl K W) g.val 1 hw hv hi hx
  refine ⟨g, e.trans (f'.besselDilationEquiv a t), hi, fun p ↦ ?_,
    fun p ↦ ?_⟩
  · rw [MulEquiv.trans_apply, besselEmbedding_besselDilationEquiv,
      f.besselEmbedding_besselSubgroupCongr d (LinearEquiv.refl K W) g.val 1 hw hv hi hx,
      LinearEquiv.isometryGroupCongrOfSMul_one, LinearMap.isometryGroupCongr_coe_eq_conj]
    ext <;> simp [MulAut.conj_apply]
  · rw [MulEquiv.trans_apply, besselSubgroupCoordinate_apply, besselDilationEquiv_left,
      ← mul_toAdd_besselCoordinate_besselDilation, besselSubgroupCoordinate_apply]
    rw [besselSubgroupCongr_left]
    exact congrArg (fun z : Multiplicative K ↦ (t : K) * z.toAdd)
      (f.besselCoordinate_besselUnipotentCongr d g.val 1 hv hx he p.left)

/-- **Conjugacy of Bessel characters.** Changing both the frame and the additive character
from `ψ(t ·)` to `ψ` identifies the embedded Bessel data by conjugation in the larger group. -/
theorem exists_besselCharacter_conj {A : Type*} [CommMonoid A] (ψ : AddChar K A) (t : Kˣ) :
    ∃ (g : HV.form.isometryGroup)
      (e : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup ≃*
        f'.besselUnipotent ⋊[f'.besselAction] HW.form.isometryGroup),
      (∀ w, (g : V ≃ₗ[K] V) (i w) = i w) ∧
      (∀ p, f'.besselEmbedding (e p) = MulAut.conj (g, 1) (f.besselEmbedding p)) ∧
      (f'.besselCharacter ψ).comp e.toMonoidHom = f.besselCharacter (ψ.mulShift t) := by
  obtain ⟨g, e, hi, hconj, hb⟩ := f.exists_besselSubgroupEquiv_conj f' t
  refine ⟨g, e, hi, hconj, MonoidHom.ext fun p ↦ ?_⟩
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, besselCharacter_apply,
    AddChar.mulShift_apply, besselSubgroupCoordinate_apply] using congrArg ψ (hb p)

end TauCeti.SignedHermitianSpace.RelevantFrame
