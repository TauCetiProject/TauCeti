/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Restrict
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Moduli
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.HopfAlgebroid
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.WeakForm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues.WeakForm

/-!
# The analytic avatar of a weak arithmetic modular form

For `z` in the upper half-plane let `E_z = ℂ / (ℤ z + ℤ)`, in its Weierstrass model with
coordinates `(℘, ℘' / 2)`, and let `α_z : μ_N ↪ E_z[N]` be the marking which carries
`exp (2 π i / N)` to the point `1 / N` (`UpperHalfPlane.muMarkedWeierstrassCurve`,
characterized by `UpperHalfPlane.mk_eq_muMarkedWeierstrassCurve_iff`). A weak arithmetic modular
form `f` of weight `k` on `Γ₁(N)` over `ℂ` (`TauCeti.IsWeakArithmeticForm`) has a value at
`(E_z, α_z)`. The invariant differential of the model is `du`, for `u` the coordinate of `ℂ`, and
dividing by `(2 π i du)^k` gives the **analytic avatar** of `f`,

`z ↦ (2 π i)⁻ᵏ f(E_z, α_z)` (`TauCeti.analyticAvatar`).

The main result `TauCeti.IsWeakArithmeticForm.isWeakForm_analyticAvatar` says that for every
`N ≥ 1` and every `k ∈ ℤ` it is a weak form of weight `k` on `Γ₁(N)`: it is holomorphic on `ℍ`,
invariant under the weight-`k` action of `Γ₁(N)`, and meromorphic at every cusp. Meromorphy cannot
be improved to holomorphy, since a weak arithmetic form satisfies no condition at the cusps. So
taking avatars is a linear map from the weak arithmetic forms to the weak forms
(`TauCeti.analyticAvatarHom`).

Every marked curve over `ℂ` is isomorphic to some `(E_z, α_z)`, and the isomorphisms between these
are those given by `Γ₁(N)` (`UpperHalfPlane.exists_smul_muMarkedWeierstrassCurve_eq`,
`UpperHalfPlane.exists_mem_Gamma1_of_smul_muMarkedWeierstrassCurve_eq`). For a divisor `d` of `N`
the marking `α_z` of level `N` restricts to that of level `d`
(`UpperHalfPlane.restrict_muMarkedWeierstrassCurve`), so a form of level `d` and the form of level
`N` which it gives have the same avatar (`TauCeti.analyticAvatar_restrict`).

## The proof

*Invariance.* For `γ ∈ SL₂(ℤ)` with bottom row `(c, d)`, rescaling by `(c z + d)⁻¹` carries `E_z`
marked by `(c z + d) / N` to `(E_{γ z}, α_{γ z})`, so the weight law computes the translate of the
avatar by `γ` as `(2 π i)⁻ᵏ` times the value of `f` at `E_z` marked by `(c z + d) / N`
(`TauCeti.IsWeakArithmeticForm.slash_analyticAvatar_apply`). For `γ ∈ Γ₁(N)` this marking is `α_z`.

*Holomorphy and growth.* Let `A` be the algebra of holomorphic functions on `ℍ` of period `N` which
are meromorphic at `i∞` (`TauCeti.UpperHalfPlane.periodicCuspMeromorphicSubalgebra`). The
coefficients of `E_z` and the coordinates of the point `(c z + d) / N` are weak forms on `Γ(N)`, so
they lie in `A`. Its units are the functions without zeros, so these data define a marked curve over
`A`, whose fibre at `z` is `E_z` marked by `(c z + d) / N`. The value of `f` at this curve is an
element of `A`, and by compatibility with the base changes `A → ℂ`, evaluation at `z`, it is the
translate of the avatar up to the constant. No fine moduli space is used, so small levels need no
separate treatment beyond `N = 1`, where the marked point is the point at infinity.

## Normalization

The avatar of an integral modular form is its value on the curve of `2 π i (ℤ z + ℤ)`, the model of
`E_z` adapted to the differential `2 π i du` (`TauCeti.analyticAvatar_specialize`). So the avatars
of `c₄`, `c₆` and `Δ` are `E₄`, `-E₆` and the discriminant `Δ(z) = q ∏ (1 - qⁿ)²⁴`, with no powers
of `π` (`TauCeti.analyticAvatar_c₄`, `TauCeti.analyticAvatar_c₆`, `TauCeti.analyticAvatar_Δ`).

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1 and Appendix 1.
-/

public section

open Complex UpperHalfPlane WeierstrassCurve CongruenceSubgroup TauCeti ModularForm
open CategoryTheory AlgebraicGeometry TauCeti.MuMarkedWeierstrassCurve TauCeti.UpperHalfPlane
open scoped MatrixGroups

namespace UpperHalfPlane

variable (N : ℕ) [NeZero N]

/-- **The marked curve `(E_z, α_z)`**: the curve `E_z = ℂ / (ℤ z + ℤ)` with the closed immersion
`α_z : μ_N ↪ E_z[N]` which carries `exp (2 π i / N)` to the point `1 / N`. -/
noncomputable def muMarkedWeierstrassCurve (z : ℍ) : MuMarkedWeierstrassCurve ℂ N :=
  ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
    ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩

/-- `(E_z, α_z)` is the marked curve given by the pointed curve `(E_z, 1 / N)` and the primitive
root of unity `exp (2 π i / N)`. -/
theorem muMarkedWeierstrassCurve_def (z : ℍ) : z.muMarkedWeierstrassCurve N =
    ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
      ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ := (rfl)

@[simp]
theorem muMarkedWeierstrassCurve_curve (z : ℍ) :
    (z.muMarkedWeierstrassCurve N).curve = z.periodPair.weierstrassCurve := by
  rw [muMarkedWeierstrassCurve_def, ofPoint_curve, pointedWeierstrassCurve_curve]

open scoped MonObj in
/-- **The marking `α_z`**: a closed immersion of group schemes `α : μ_N ↪ E_z[N]` is the marking of
`(E_z, α_z)` exactly when it carries `exp (2 π i / N)` to the point `1 / N`. -/
theorem mk_eq_muMarkedWeierstrassCurve_iff (z : ℍ)
    (α : (GroupScheme.mu (Spec (.of ℂ)) N).X ⟶
      (z.periodPair.weierstrassCurve.toEllipticCurveGeom.torsion N).X)
    [IsMonHom α] [IsClosedImmersion α.left] :
    ⟨z.periodPair.weierstrassCurve, α⟩ = z.muMarkedWeierstrassCurve N ↔
      (GroupScheme.muPointsMulEquiv ℂ N).symm
          (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity ≫ α ≫
          z.periodPair.weierstrassCurve.toEllipticCurveGeom.torsionι N =
        z.periodPair.weierstrassCurve.toEllipticCurveGeomPointsMulEquiv.symm
          (.ofAdd (z.periodPair.weierstrassPoint (1 / N))) := by
  rw [muMarkedWeierstrassCurve_def]
  simp only [pointedWeierstrassCurve_def]
  exact mk_eq_ofPoint_iff _ _ α

variable {N} in
/-- For `γ ∈ Γ₁(N)`, rescaling by `(c z + d)⁻¹` carries `(E_z, α_z)` to `(E_{γ z}, α_{γ z})`. -/
theorem smul_muMarkedWeierstrassCurve_of_mem_Gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) (z : ℍ) :
    (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
      z.muMarkedWeierstrassCurve N = (γ • z).muMarkedWeierstrassCurve N := by
  rw [muMarkedWeierstrassCurve_def, muMarkedWeierstrassCurve_def, ← map_smul]
  exact congrArg _ (Subtype.ext (smul_pointedWeierstrassCurve_of_mem_Gamma1 hγ z))

variable {N} in
/-- **Every marked curve over `ℂ` is isomorphic to some `(E_z, α_z)`.** -/
theorem exists_smul_muMarkedWeierstrassCurve_eq (X : MuMarkedWeierstrassCurve ℂ N) :
    ∃ (z : ℍ) (C : VariableChange ℂ), C • z.muMarkedWeierstrassCurve N = X := by
  obtain ⟨Y, rfl⟩ := (ofPoint_bijective
    (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection).surjective X
  obtain ⟨z, C, hC⟩ := exists_smul_pointedWeierstrassCurve_eq Y.property
  refine ⟨z, C, ?_⟩
  rw [muMarkedWeierstrassCurve_def, ← map_smul]
  exact congrArg _ (Subtype.ext hC)

variable {N} in
/-- **Isomorphisms between the curves `(E_z, α_z)` come from `Γ₁(N)`**: a change of variables
carrying `(E_z, α_z)` to `(E_{z'}, α_{z'})` is the rescaling by `(c z + d)⁻¹` for some `γ ∈ Γ₁(N)`
with bottom row `(c, d)` and `γ z = z'`. This is the converse of
`UpperHalfPlane.smul_muMarkedWeierstrassCurve_of_mem_Gamma1`. -/
theorem exists_mem_Gamma1_of_smul_muMarkedWeierstrassCurve_eq {z z' : ℍ} {C : VariableChange ℂ}
    (hC : C • z.muMarkedWeierstrassCurve N = z'.muMarkedWeierstrassCurve N) :
    ∃ γ ∈ Gamma1 N, γ • z = z' ∧ C = ⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ := by
  refine exists_mem_Gamma1_of_smul_pointedWeierstrassCurve_eq ?_
  rw [muMarkedWeierstrassCurve_def, muMarkedWeierstrassCurve_def, ← map_smul] at hC
  exact congrArg Subtype.val ((ofPoint_bijective _).injective hC)

variable {N} in
/-- **The restriction of the marking `α_z`** from level `N` to a divisor `d` of `N` is the marking
`α_z` of level `d`. -/
@[simp]
theorem restrict_muMarkedWeierstrassCurve {d : ℕ} [NeZero d] (h : d ∣ N) (z : ℍ) :
    (z.muMarkedWeierstrassCurve N).restrict h = z.muMarkedWeierstrassCurve d := by
  obtain ⟨M, rfl⟩ := h
  have : NeZero M := ⟨right_ne_zero_of_mul (NeZero.ne (d * M))⟩
  rw [muMarkedWeierstrassCurve_def, muMarkedWeierstrassCurve_def]
  refine (restrict_ofPoint _ (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).isPrimitiveSection
    (GroupScheme.muPointsMulEquiv_symm_comp_muInclusion_eq_pow _ _ _ (Units.ext ?_)) _).trans
      (congrArg _ (z.nsmulExactOrder_pointedWeierstrassCurve d M))
  -- `exp (2 π i / d)` is the `M`-th power of `exp (2 π i / (d M))`
  simp only [IsPrimitiveRoot.val_toRootsOfUnity_coe, Units.val_pow_eq_pow_val, Nat.cast_mul,
    ← Complex.exp_natCast_mul]
  congr 1
  field_simp [NeZero.ne M]

end UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N] {k l : ℤ}
  {f g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A}

/-- **The analytic avatar** of a rule `f` on `μ_N`-marked curves over `ℂ`-algebras, in weight `k`:
the function `z ↦ (2 π i)⁻ᵏ f(E_z, α_z)`, the value of `f` at `(E_z, α_z)` divided by
`(2 π i du)^k`. -/
noncomputable def analyticAvatar (k : ℤ)
    (f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A) (z : ℍ) : ℂ :=
  (2 * Real.pi * I) ^ (-k) * f (.of ℂ ℂ) (z.muMarkedWeierstrassCurve N)

/-- The defining formula of the analytic avatar. -/
theorem analyticAvatar_apply (z : ℍ) : analyticAvatar k f z =
    (2 * Real.pi * I) ^ (-k) * f (.of ℂ ℂ) (z.muMarkedWeierstrassCurve N) := (rfl)

/-- The avatar of the zero rule is zero, in every weight. -/
@[simp]
theorem analyticAvatar_zero : analyticAvatar (N := N) k 0 = 0 :=
  funext fun _ ↦ by simp [analyticAvatar_apply]

/-- The avatar is additive. -/
@[simp]
theorem analyticAvatar_add : analyticAvatar k (f + g) = analyticAvatar k f + analyticAvatar k g :=
  funext fun _ ↦ by simp [analyticAvatar_apply, mul_add]

/-- The avatar commutes with negation. -/
@[simp]
theorem analyticAvatar_neg : analyticAvatar k (-f) = -analyticAvatar k f :=
  funext fun _ ↦ by simp [analyticAvatar_apply]

/-- The avatar commutes with subtraction. -/
@[simp]
theorem analyticAvatar_sub : analyticAvatar k (f - g) = analyticAvatar k f - analyticAvatar k g :=
  funext fun _ ↦ by simp [analyticAvatar_apply, mul_sub]

/-- The avatar commutes with scalar multiplication. -/
@[simp]
theorem analyticAvatar_smul (c : ℂ) : analyticAvatar k (c • f) = c • analyticAvatar k f :=
  funext fun _ ↦ by simp [analyticAvatar_apply, mul_left_comm]

/-- The avatar of the constant rule `1` is `1`. -/
@[simp]
theorem analyticAvatar_one : analyticAvatar (N := N) 0 1 = 1 :=
  funext fun _ ↦ by simp [analyticAvatar_apply]

/-- The avatar is multiplicative, the weights adding. -/
theorem analyticAvatar_mul :
    analyticAvatar (k + l) (f * g) = analyticAvatar k f * analyticAvatar l g := by
  ext z
  simp only [analyticAvatar_apply, Pi.mul_apply, neg_add, zpow_add₀ two_pi_I_ne_zero]
  ring

/-- A rule of level `d` and the rule of level `N` which it gives by restriction of markings, for
`d ∣ N`, have the same avatar. -/
@[simp]
theorem analyticAvatar_restrict {d : ℕ} [NeZero d] (h : d ∣ N)
    (f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A d → A) :
    analyticAvatar k (fun A (X : MuMarkedWeierstrassCurve A N) ↦ f A (X.restrict h)) =
      analyticAvatar k f :=
  funext fun z ↦ by simp only [analyticAvatar_apply, restrict_muMarkedWeierstrassCurve]

/-- If rescaling by `(c z + d)⁻¹` carries `X` to `(E_{γ z}, α_{γ z})`, the translate of the avatar
by `γ` is computed by the value at `X`. -/
private theorem slash_apply_of_smul_eq (hf : IsWeakArithmeticForm k f) (γ : SL(2, ℤ)) (z : ℍ)
    {X : MuMarkedWeierstrassCurve ℂ N}
    (hX : (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) • X =
      (γ • z).muMarkedWeierstrassCurve N) :
    (analyticAvatar k f ∣[k] γ) z = (2 * Real.pi * I) ^ (-k) * f (.of ℂ ℂ) X := by
  rw [ModularForm.SL_slash_apply, analyticAvatar_apply,
    (hf.hasWeight (.of ℂ ℂ)).apply_of_smul_eq hX, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val, Units.val_mk0, inv_zpow']
  ring

/-- **The translates of the avatar**: for `γ ∈ SL₂(ℤ)` with bottom row `(c, d)`, the value at `z` of
the translate of the avatar by `γ` is `(2 π i)⁻ᵏ` times the value of `f` at `E_z` with the marking
which carries `exp (2 π i / N)` to `(c z + d) / N`. -/
theorem IsWeakArithmeticForm.slash_analyticAvatar_apply (hf : IsWeakArithmeticForm k f)
    (γ : SL(2, ℤ)) (z : ℍ) :
    (analyticAvatar k f ∣[k] γ) z = (2 * Real.pi * I) ^ (-k) *
      f (.of ℂ ℂ) (ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
        ⟨_, mk_weierstrassPoint_denom_div_mem_exactOrder γ z⟩) := by
  refine slash_apply_of_smul_eq hf γ z ?_
  rw [muMarkedWeierstrassCurve_def, ← map_smul]
  exact congrArg _ (Subtype.ext (smul_mk_weierstrassPoint_denom_div N γ z))

/-- The avatar is invariant under the weight-`k` slash action of `Γ₁(N)`. -/
theorem IsWeakArithmeticForm.slash_analyticAvatar_eq_self_of_mem_Gamma1
    (hf : IsWeakArithmeticForm k f) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    analyticAvatar k f ∣[k] γ = analyticAvatar k f :=
  funext fun z ↦ slash_apply_of_smul_eq hf γ z (smul_muMarkedWeierstrassCurve_of_mem_Gamma1 hγ z)

/-! ### The family over the algebra of periodic functions meromorphic at the cusp -/

section Family

open periodicCuspMeromorphicSubalgebra PeriodPair

variable (N) in
/-- The curve `E_z`, for varying `z`, as a curve over the algebra of functions. -/
private noncomputable def familyCurve : WeierstrassCurve (periodicCuspMeromorphicSubalgebra N) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -((1 / 4 : ℂ) •
    ⟨_, (isWeakForm_g₂_periodPair.mono le_top).mem_periodicCuspMeromorphicSubalgebra_level⟩)
  a₆ := -((1 / 4 : ℂ) •
    ⟨_, (isWeakForm_g₃_periodPair.mono le_top).mem_periodicCuspMeromorphicSubalgebra_level⟩)

omit [NeZero N] in
/-- The fibre of the family at `z` is `E_z`. -/
private theorem familyCurve_map (z : ℍ) :
    (familyCurve N).map (eval (h := N) z : periodicCuspMeromorphicSubalgebra N →+* ℂ) =
      z.periodPair.weierstrassCurve := by
  ext <;> simp [familyCurve, div_eq_inv_mul]

private instance : (familyCurve N).IsElliptic where
  isUnit := periodicCuspMeromorphicSubalgebra.isUnit_iff.mpr fun z ↦ by
    have h := (familyCurve N).map_Δ (eval (h := N) z : periodicCuspMeromorphicSubalgebra N →+* ℂ)
    rw [familyCurve_map] at h
    exact h ▸ z.periodPair.weierstrassCurve.isUnit_Δ.ne_zero

variable (N) in
/-- The function `z ↦ ℘((c z + d) / N)`. -/
private noncomputable def familyX (γ : SL(2, ℤ)) : periodicCuspMeromorphicSubalgebra N :=
  ⟨fun z ↦ ℘[z.periodPair] (denom γ z / N), by
    simpa [ModularGroup.denom_apply] using (EisensteinSeries.isWeakForm_weierstrassP_periodPair_div
      (N := N) (γ 1)).mem_periodicCuspMeromorphicSubalgebra_level⟩

variable (N) in
/-- The function `z ↦ ℘'((c z + d) / N) / 2`. -/
private noncomputable def familyY (γ : SL(2, ℤ)) : periodicCuspMeromorphicSubalgebra N :=
  (1 / 2 : ℂ) • ⟨fun z ↦ ℘'[z.periodPair] (denom γ z / N), by
    simpa [ModularGroup.denom_apply] using
      (EisensteinSeries.isWeakForm_derivWeierstrassP_periodPair_div
        (N := N) (γ 1)).mem_periodicCuspMeromorphicSubalgebra_level⟩

omit [NeZero N] in
/-- The value of `familyX` at `z`. -/
@[simp]
private theorem familyX_apply (γ : SL(2, ℤ)) (z : ℍ) :
    (familyX N γ).val z = ℘[z.periodPair] (denom γ z / N) := by
  simp [familyX]

omit [NeZero N] in
/-- The value of `familyY` at `z`. -/
@[simp]
private theorem familyY_apply (γ : SL(2, ℤ)) (z : ℍ) :
    (familyY N γ).val z = ℘'[z.periodPair] (denom γ z / N) / 2 := by
  simp [familyY, div_eq_inv_mul]

/-- The marked point lies on the curve of the family. -/
private theorem familyCurve_equation (hN : N ≠ 1) (γ : SL(2, ℤ)) :
    (familyCurve N).toAffine.Equation (familyX N γ) (familyY N γ) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  refine ext_eval fun z ↦ ?_
  simpa [familyCurve, div_eq_inv_mul, mul_assoc] using (WeierstrassCurve.Affine.equation_iff _ _).mp
    (z.periodPair.equation_weierstrassP (denom_div_notMem_lattice hN γ z))

/-- The division polynomials of the family at the marked point vanish exactly where the multiples of
the point do. -/
private theorem eval_ΨSq_familyCurve_eq_zero_iff (hN : N ≠ 1) (γ : SL(2, ℤ)) (z : ℍ) (n : ℕ) :
    eval z (((familyCurve N).ΨSq n).eval (familyX N γ)) = 0 ↔ N ∣ n := by
  have hz := denom_div_notMem_lattice hN γ z
  have hord := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp
    (mk_weierstrassPoint_denom_div_mem_exactOrder (N := N) γ z)).2
  have h := ((familyCurve N).ΨSq n).eval_map_apply
    (f := (eval (h := N) z : periodicCuspMeromorphicSubalgebra N →+* ℂ)) (familyX N γ)
  rw [← map_ΨSq, familyCurve_map, AlgHom.coe_toRingHom, eval_apply z (familyX N γ)] at h
  rw [← h]
  refine (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _
    (z.periodPair.nonsingular_weierstrassP hz) n).trans ?_
  rw [zsmul_fromAffine_eq_zero_iff, ← weierstrassPoint_of_notMem _ hz,
    ← addOrderOf_dvd_iff_nsmul_eq_zero, hord]

/-- The marked point of the family has exact order `N`. -/
private theorem isOfExactOrder_family (hN : N ≠ 1) (γ : SL(2, ℤ)) :
    (familyCurve N).toEllipticCurveGeom.IsOfExactOrder
      ((familyCurve N).affineSection (familyCurve_equation hN γ)) N := by
  refine (isOfExactOrder_affineSection_iff _ ?_ _).mpr
    ⟨ext_eval fun z ↦ ?_, fun n h0 hn ↦ isUnit_iff.mpr fun z ↦ ?_⟩
  · exact isUnit_iff.mpr fun z ↦ by simp [NeZero.ne N]
  · rw [map_zero, eval_ΨSq_familyCurve_eq_zero_iff hN]
  · rw [Ne, eval_ΨSq_familyCurve_eq_zero_iff hN]
    exact Nat.not_dvd_of_pos_of_lt h0 hn

/-- **The family of marked curves**: for `γ ∈ SL₂(ℤ)` with bottom row `(c, d)` there is a marked
curve over the algebra of functions whose fibre at every `z` is `E_z` with the marking which carries
`exp (2 π i / N)` to `(c z + d) / N`. -/
private theorem exists_map_eval_eq (γ : SL(2, ℤ)) :
    ∃ X : MuMarkedWeierstrassCurve (periodicCuspMeromorphicSubalgebra N) N, ∀ z : ℍ,
      X.map (eval (h := N) z : periodicCuspMeromorphicSubalgebra N →+* ℂ) =
        ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
          ⟨_, mk_weierstrassPoint_denom_div_mem_exactOrder γ z⟩ := by
  obtain rfl | hN := eq_or_ne N 1
  · refine ⟨ofCurve (familyCurve 1), fun z ↦ eq_of_curve_eq ?_⟩
    rw [map_curve, ofCurve_curve, ofPoint_curve]
    exact familyCurve_map z
  have hζ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  have hP := isOfExactOrder_family hN γ
  refine ⟨ofSection (hζ.pullback (Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (periodicCuspMeromorphicSubalgebra N))))) _ _ hP, fun z ↦ ?_⟩
  have hz := denom_div_notMem_lattice hN γ z
  have hns : z.periodPair.weierstrassCurve.toAffine.Nonsingular
      (eval z (familyX N γ)) (eval z (familyY N γ)) := by
    simpa using z.periodPair.nonsingular_weierstrassP hz
  have hpt : z.periodPair.weierstrassPoint (denom γ z / N) = .some _ _ hns := by
    rw [weierstrassPoint_of_notMem _ hz]
    simp
  have hmem := mk_weierstrassPoint_denom_div_mem_exactOrder (N := N) γ z
  simp only [hpt] at hmem ⊢
  have hsec := (familyCurve N).pointsPullback_affineSection
    (eval (h := N) z : periodicCuspMeromorphicSubalgebra N →+* ℂ) (familyCurve_equation hN γ)
  rw [map_ofSection]
  refine (ofSection_congr _ (hζ' := hζ) (hP' := hsec ▸ hP.pointsPullback _ _) ?_ hsec).trans
    (ofSection_affineSection_eq_ofPoint hζ (familyCurve_map z) _ hns _ hmem)
  rw [GroupScheme.muSectionPullback_algebraMap]
  simp

end Family

/-- **The analytic avatar of a weak arithmetic modular form is a weak form.** For every `N ≥ 1` and
`k ∈ ℤ`, the avatar of a weak arithmetic modular form of weight `k` on `Γ₁(N)` over `ℂ` is
holomorphic on the upper half-plane, invariant under the weight-`k` slash action of `Γ₁(N)`, and
meromorphic at every cusp. -/
theorem IsWeakArithmeticForm.isWeakForm_analyticAvatar (hf : IsWeakArithmeticForm k f) :
    IsWeakForm (Gamma1 N) k (analyticAvatar k f) := by
  have hmem (γ : SL(2, ℤ)) : analyticAvatar k f ∣[k] γ ∈ periodicCuspMeromorphicSubalgebra N := by
    obtain ⟨X, hX⟩ := exists_map_eval_eq (N := N) γ
    convert ((2 * Real.pi * I : ℂ) ^ (-k) •
      f (.of ℂ (periodicCuspMeromorphicSubalgebra N)) X).property using 1
    ext z
    rw [hf.slash_analyticAvatar_apply, ← hX]
    have h := hf.apply_map (A := .of ℂ (periodicCuspMeromorphicSubalgebra N)) (B := .of ℂ ℂ)
      (periodicCuspMeromorphicSubalgebra.eval z) X
    rw [periodicCuspMeromorphicSubalgebra.eval_apply] at h
    simp [h]
  exact isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨by simpa using (mem_periodicCuspMeromorphicSubalgebra.mp (hmem 1)).1,
      fun γ hγ ↦ hf.slash_analyticAvatar_eq_self_of_mem_Gamma1 hγ,
      fun γ ↦ ⟨N, NeZero.pos N, (mem_periodicCuspMeromorphicSubalgebra.mp (hmem γ)).2⟩⟩

variable (N) in
/-- The analytic avatar, as a linear map from the weak arithmetic modular forms of weight `k` on
`Γ₁(N)` over `ℂ` to the weak forms of weight `k` for `Γ₁(N)`, for every `N ≥ 1`. -/
noncomputable def analyticAvatarHom (k : ℤ) :
    weakArithmeticForms ℂ N k →ₗ[ℂ] weakFormCarrier (Gamma1 N) k where
  toFun f := ⟨analyticAvatar k f.val, (mem_weakFormCarrier_iff _ _ _).2
    (mem_weakArithmeticForms.1 f.property).isWeakForm_analyticAvatar⟩
  map_add' _ _ := Subtype.ext analyticAvatar_add
  map_smul' c _ := Subtype.ext (analyticAvatar_smul c)

/-- The function underlying `analyticAvatarHom N k f` is the avatar of `f`. -/
@[simp]
theorem coe_analyticAvatarHom_apply (f : weakArithmeticForms ℂ N k) :
    (analyticAvatarHom N k f : ℍ → ℂ) = analyticAvatar k f.val :=
  (rfl)

/-! ### Complex values -/

/-- **The avatar determines the values over `ℂ`**: weak arithmetic modular forms of weight `k` with
the same avatar agree on all marked curves over `ℂ`. -/
theorem IsWeakArithmeticForm.apply_eq_of_analyticAvatar_eq (hf : IsWeakArithmeticForm k f)
    (hg : IsWeakArithmeticForm k g) (h : analyticAvatar k f = analyticAvatar k g) :
    f (.of ℂ ℂ) = g (.of ℂ ℂ) := by
  have hζ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  have h0 := (((hf.hasWeight (.of ℂ ℂ)).sub (hg.hasWeight (.of ℂ ℂ))).comp
    (ofPoint hζ)).eq_zero_of_pointedWeierstrassCurve fun z ↦ by
      have hz := congrFun h z
      rw [analyticAvatar_apply, analyticAvatar_apply,
        mul_right_inj' (zpow_ne_zero _ two_pi_I_ne_zero), muMarkedWeierstrassCurve_def] at hz
      simp [hz]
  exact sub_eq_zero.mp ((ofPoint_bijective hζ).surjective.injective_comp_right h0)

/-- **The normalization of the avatar**: the avatar of an integral modular form `p` of weight `m` is
the value of `p` at the curve of `2 π i (ℤ z + ℤ)`, the model of `E_z` adapted to the differential
`2 π i du`. -/
theorem analyticAvatar_specialize {m : ℕ} {p : MvPolynomial Coeff ℤ}
    (hp : IsIntegralModularForm m p) (z : ℍ) :
    analyticAvatar (N := N) m (fun _ X ↦ X.curve.specialize p) z =
      (Units.mk0 (2 * Real.pi * I) two_pi_I_ne_zero •
        z.periodPair).weierstrassCurve.specialize p := by
  rw [analyticAvatar_apply, muMarkedWeierstrassCurve_curve, PeriodPair.weierstrassCurve_smul,
    hp.hasWeight_specialize.apply_smul, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The avatar of `c₄` is the normalized Eisenstein series `E₄`. -/
theorem analyticAvatar_c₄ :
    analyticAvatar (N := N) 4 (fun _ X ↦ X.curve.c₄) = E₄ :=
  funext fun z ↦ by
    simpa only [specialize_c₄, Nat.cast_ofNat, weierstrassCurve_c₄_two_pi_I_smul_periodPair] using
      analyticAvatar_specialize (N := N) isIntegralModularForm_c₄ z

/-- The avatar of `c₆` is `-E₆`, for the normalized Eisenstein series `E₆`. -/
theorem analyticAvatar_c₆ :
    analyticAvatar (N := N) 6 (fun _ X ↦ X.curve.c₆) = -E₆ :=
  funext fun z ↦ by
    simpa only [specialize_c₆, Nat.cast_ofNat, weierstrassCurve_c₆_two_pi_I_smul_periodPair,
      Pi.neg_apply] using analyticAvatar_specialize (N := N) isIntegralModularForm_c₆ z

/-- The avatar of the discriminant of the curve is the modular discriminant. -/
theorem analyticAvatar_Δ :
    analyticAvatar (N := N) 12 (fun _ X ↦ X.curve.Δ) = discriminant :=
  funext fun z ↦ by
    simpa only [specialize_Δ, Nat.cast_ofNat, weierstrassCurve_Δ_two_pi_I_smul_periodPair] using
      analyticAvatar_specialize (N := N) isIntegralModularForm_Δ z

end TauCeti
