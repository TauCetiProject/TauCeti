/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Topology.Algebra.Group.Heisenberg.Basic
public import TauCeti.Topology.Algebra.Group.Heisenberg.Bilinear

/-!
# Heisenberg translations of the Siegel domain

In the Siegel model of the complex ball, the translations fixing infinity act simply
transitively on each horosphere. We use horizontal coordinate `a` and vertical coordinate `t`
for the translation
`(u, v) ↦ (u + a, v + 2i ⟪a, u⟫ + i ‖a‖² + t)`.
With the inner product linear in the second variable, the real part of the cross term is
`-2 Im ⟪a, u⟫`. Thus the group is the bilinear extension of
`-2 • (imInnerSymplecticForm E).toBilinForm` from
`TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear`. The vertical translations form
the centre and, for nonzero horizontal space, the commutator subgroup.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.1 (Siegel coordinates at a cusp).
* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge
  theory*, Ann. of Math. (2) 197 (2023), §3.3.
-/

public section

open Complex Multiplicative
open scoped InnerProductSpace commutatorElement

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Heisenberg group acting on the Siegel domain over `E`. The bilinear extension stores
the central coordinate first. Use `SiegelHeisenberg.of a t` for the geometric order. -/
noncomputable abbrev SiegelHeisenberg :=
  ((-2 : ℝ) • (imInnerSymplecticForm E).toBilinForm).bilinearFactorSet.Extension

namespace SiegelHeisenberg

/-- The group operations are continuous for the product topology on the two parameters. -/
instance : IsTopologicalGroup (SiegelHeisenberg E) := by
  apply LinearMap.BilinMap.isTopologicalGroup_extension_bilinearFactorSet
  simp only [LinearMap.smul_apply, smul_eq_mul, imInnerSymplecticForm_apply]
  fun_prop

/-- The Heisenberg group of the Siegel domain is not compact: the vertical coordinate takes all real
values. -/
instance instNoncompactSpace : NoncompactSpace (SiegelHeisenberg E) := by
  refine not_compactSpace_iff.1 fun _ ↦ not_compactSpace_iff.2 (inferInstance :
    NoncompactSpace ℝ) ?_
  have hsurj : Function.Surjective fun n : SiegelHeisenberg E ↦ n.left.toAdd :=
    fun t ↦ ⟨⟨ofAdd t, 1⟩, toAdd_ofAdd t⟩
  exact hsurj.compactSpace (continuous_toAdd.comp FactorSet.Extension.continuous_left)

variable {E}

/-- Translation by `a` horizontally with real vertical parameter `t`. -/
def of (a : E) (t : ℝ) : SiegelHeisenberg E := ⟨ofAdd t, ofAdd a⟩

@[simp] theorem of_left (a : E) (t : ℝ) : (of a t).left = ofAdd t := (rfl)

@[simp] theorem of_right (a : E) (t : ℝ) : (of a t).right = ofAdd a := (rfl)

@[simp] theorem of_right_left (g : SiegelHeisenberg E) :
    of g.right.toAdd g.left.toAdd = g := (rfl)

@[simp] theorem of_zero_zero : of (0 : E) 0 = 1 := by
  ext <;> simp

@[simp] theorem of_inj {a b : E} {t s : ℝ} : of a t = of b s ↔ a = b ∧ t = s := by
  simp [FactorSet.Extension.ext_iff, and_comm]

@[simp] theorem of_eq_one_iff {a : E} {t : ℝ} : of a t = 1 ↔ a = 0 ∧ t = 0 := by
  rw [← of_zero_zero, of_inj]

/-- Composition of translations includes the real part of the cross term `2i ⟪a, b⟫`. -/
@[simp] theorem of_mul_of (a b : E) (t s : ℝ) :
    of a t * of b s = of (a + b) (t + s - 2 * (⟪a, b⟫_ℂ).im) := by
  refine FactorSet.Extension.ext (toAdd.injective ?_) (toAdd.injective ?_)
  · rw [HeisenbergGroup.Bilinear.bilinearExtension_toAdd_mul_left]
    simp [sub_eq_add_neg]
  · simp

@[simp] theorem inv_of (a : E) (t : ℝ) : (of a t)⁻¹ = of (-a) (-t) := by
  rw [HeisenbergGroup.Bilinear.bilinearExtension_inv]
  simp [of]

/-- The commutator of two translations is vertical, with parameter `-4 Im ⟪a, b⟫`. -/
theorem commutatorElement_of_of (a b : E) (t s : ℝ) :
    ⁅of a t, of b s⁆ = of 0 (-4 * (⟪a, b⟫_ℂ).im) := by
  rw [HeisenbergGroup.Bilinear.bilinearExtension_commutatorElement_eq_inl]
  refine FactorSet.Extension.ext (toAdd.injective ?_) (by simp)
  simp only [FactorSet.inl_left, of_left, of_right, toAdd_ofAdd, LinearMap.smul_apply,
    smul_eq_mul, imInnerSymplecticForm_apply, ← inner_conj_symm b a, conj_im]
  ring

/-- A translation is central exactly when it is vertical. This includes the upper half-plane,
where the horizontal space is zero. -/
@[simp] theorem of_mem_center_iff (a : E) (t : ℝ) :
    of a t ∈ Subgroup.center (SiegelHeisenberg E) ↔ a = 0 := by
  rw [HeisenbergGroup.Bilinear.bilinearExtension_mem_center_iff]
  constructor
  · intro h
    apply (imInnerSymplecticForm E).nondegenerate.1
    intro b
    specialize h b
    simp only [of_right, toAdd_ofAdd, LinearMap.smul_apply, smul_eq_mul] at h
    rw [← (imInnerSymplecticForm E).isAlt.neg_eq a b] at h
    linarith
  · rintro rfl b
    simp

/-- Every vertical translation is a single commutator if there is a horizontal direction. -/
theorem of_zero_mem_commutatorSet [Nontrivial E] (t : ℝ) :
    of (0 : E) t ∈ commutatorSet (SiegelHeisenberg E) := by
  obtain ⟨a, ha⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  refine mem_commutatorSet_iff.mpr ⟨of a 0, of ((-t / 4 * I : ℂ) • a) 0, ?_⟩
  rw [commutatorElement_of_of, inner_smul_right, inner_self_eq_norm_sq_to_K, ha]
  congr 1
  simp
  ring

/-- For complex balls of dimension at least two the commutator subgroup is the centre. -/
theorem commutator_eq_center [Nontrivial E] :
    commutator (SiegelHeisenberg E) = Subgroup.center (SiegelHeisenberg E) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun g _ h _ ↦ ?_) fun g hg ↦ ?_
  · rw [← of_right_left g, ← of_right_left h, commutatorElement_of_of, of_mem_center_iff]
  · rw [← of_right_left g, of_mem_center_iff] at hg
    rw [← of_right_left g, hg, commutator_eq_closure]
    exact Subgroup.subset_closure (of_zero_mem_commutatorSet _)

/-! ### Horospherical coordinates -/

/-- Coordinates `(n, ρ)` on the ambient space. Each level of the height function is a copy
of the Heisenberg group, with origin `(0, iρ)`. The Siegel domain corresponds to `ρ > 0`. -/
noncomputable def horosphericalCoords : E × ℂ ≃ₜ SiegelHeisenberg E × ℝ where
  toFun p := (of p.1 p.2.re, siegelHeight p)
  invFun p := (p.1.right.toAdd, (p.1.left.toAdd : ℂ) + (p.2 + ‖p.1.right.toAdd‖ ^ 2 : ℝ) * I)
  left_inv p := by
    simp only [of_right, of_left, toAdd_ofAdd, siegelHeight_def, sub_add_cancel, re_add_im]
  right_inv p := by
    simp [siegelHeight_def, -ofReal_add]
  continuous_toFun := by
    refine Continuous.prodMk (FactorSet.Extension.isInducing_leftRight.continuous_iff.mpr ?_)
      continuous_siegelHeight
    exact (continuous_ofAdd.comp (continuous_re.comp continuous_snd)).prodMk
      (continuous_ofAdd.comp continuous_fst)
  continuous_invFun := by
    have hr : Continuous fun p : SiegelHeisenberg E × ℝ ↦ p.1.right.toAdd :=
      continuous_toAdd.comp (FactorSet.Extension.continuous_right.comp continuous_fst)
    have hl : Continuous fun p : SiegelHeisenberg E × ℝ ↦ p.1.left.toAdd :=
      continuous_toAdd.comp (FactorSet.Extension.continuous_left.comp continuous_fst)
    exact hr.prodMk ((continuous_ofReal.comp hl).add
      ((continuous_ofReal.comp (continuous_snd.add (hr.norm.pow 2))).mul continuous_const))

@[simp] theorem horosphericalCoords_apply (p : E × ℂ) :
    horosphericalCoords p = (of p.1 p.2.re, siegelHeight p) := (rfl)

@[simp] theorem horosphericalCoords_symm_apply (g : SiegelHeisenberg E) (c : ℝ) :
    horosphericalCoords.symm (g, c) =
      (g.right.toAdd, (g.left.toAdd : ℂ) + (c + ‖g.right.toAdd‖ ^ 2 : ℝ) * I) := (rfl)

/-- Left multiplication in horospherical coordinates acts on the ambient space.
The holomorphic translation formula is `of_smul`. -/
noncomputable instance : SMul (SiegelHeisenberg E) (E × ℂ) where
  smul g p := horosphericalCoords.symm (g * (horosphericalCoords p).1, (horosphericalCoords p).2)

theorem horosphericalCoords_smul (g : SiegelHeisenberg E) (p : E × ℂ) :
    horosphericalCoords (g • p) = (g * (horosphericalCoords p).1, siegelHeight p) :=
  horosphericalCoords.apply_symm_apply _

/-- Translations preserve height, including at the finite boundary `ρ = 0`. -/
@[simp] theorem siegelHeight_smul (g : SiegelHeisenberg E) (p : E × ℂ) :
    siegelHeight (g • p) = siegelHeight p :=
  congrArg Prod.snd (horosphericalCoords_smul g p)

noncomputable instance : MulAction (SiegelHeisenberg E) (E × ℂ) where
  one_smul p := by
    apply horosphericalCoords.injective
    rw [horosphericalCoords_smul, one_mul, horosphericalCoords_apply]
  mul_smul g h p := by
    apply horosphericalCoords.injective
    simp only [horosphericalCoords_smul, mul_assoc, siegelHeight_smul]

instance : ContinuousSMul (SiegelHeisenberg E) (E × ℂ) where
  continuous_smul := by
    refine horosphericalCoords.isInducing.continuous_iff.mpr ?_
    simp only [Function.comp_def, horosphericalCoords_smul]
    fun_prop

/-- The affine formula for Heisenberg translations. The inner product is linear in `p.1`. -/
theorem of_smul (a : E) (t : ℝ) (p : E × ℂ) :
    of a t • p = (p.1 + a, p.2 + 2 * I * ⟪a, p.1⟫_ℂ + I * ‖a‖ ^ 2 + t) := by
  apply horosphericalCoords.injective
  rw [horosphericalCoords_smul, horosphericalCoords_apply, horosphericalCoords_apply]
  simp only [of_mul_of, siegelHeight_def, add_re, add_im, mul_re,
    mul_im, I_re, I_im, ofReal_re, ofReal_im, ← ofReal_pow, re_ofNat, im_ofNat,
    add_comm p.1 a, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
  exact Prod.ext (congrArg (of (a + p.1)) (by ring)) (by ring)

/-- The centre acts by real translations of the last coordinate. -/
@[simp] theorem of_zero_smul (t : ℝ) (p : E × ℂ) :
    of (0 : E) t • p = (p.1, p.2 + t) := by
  simp [of_smul]

/-- Each translation is holomorphic on the entire ambient space. -/
theorem analyticAt_smul (g : SiegelHeisenberg E) (p : E × ℂ) :
    AnalyticAt ℂ (fun x : E × ℂ ↦ g • x) p := by
  rw [← of_right_left g]
  simp only [of_smul]
  have h : AnalyticAt ℂ (fun x : E × ℂ ↦ ⟪g.right.toAdd, x.1⟫_ℂ) p :=
    ((innerSL ℂ g.right.toAdd).analyticAt p.1).comp analyticAt_fst
  exact (analyticAt_fst.add analyticAt_const).prod
    (((analyticAt_snd.add (analyticAt_const.mul h)).add analyticAt_const).add analyticAt_const)

/-- Every translation acts bijectively on the Siegel domain. -/
theorem bijOn_smul (g : SiegelHeisenberg E) :
    Set.BijOn (fun p ↦ g • p) (siegelDomain E) (siegelDomain E) := by
  refine ⟨fun p hp ↦ by simpa using hp, (MulAction.injective g).injOn, fun p hp ↦ ?_⟩
  exact ⟨g⁻¹ • p, by simpa using hp, smul_inv_smul g p⟩

/-- The orbit map based at any point identifies the group homeomorphically with the
entire level of that point. In particular compact sets in the group give compact patches
on a horosphere and conversely. -/
noncomputable def horosphereHomeomorph (p : E × ℂ) :
    SiegelHeisenberg E ≃ₜ {q : E × ℂ // siegelHeight q = siegelHeight p} where
  toFun g := ⟨g • p, siegelHeight_smul g p⟩
  invFun q := (horosphericalCoords q.val).1 * (horosphericalCoords p).1⁻¹
  left_inv g := by simp only [horosphericalCoords_smul, mul_inv_cancel_right]
  right_inv q := by
    apply Subtype.ext
    apply horosphericalCoords.injective
    simp only [horosphericalCoords_smul, inv_mul_cancel_right, ← q.property]
    rw [horosphericalCoords_apply]
  continuous_toFun := (continuous_id.smul continuous_const).subtype_mk _
  continuous_invFun := by fun_prop

@[simp] theorem coe_horosphereHomeomorph_apply (p : E × ℂ) (g : SiegelHeisenberg E) :
    (horosphereHomeomorph p g : E × ℂ) = g • p := (rfl)

@[simp] theorem horosphereHomeomorph_symm_apply (p : E × ℂ)
    (q : {q : E × ℂ // siegelHeight q = siegelHeight p}) :
    (horosphereHomeomorph p).symm q =
      (horosphericalCoords q.val).1 * (horosphericalCoords p).1⁻¹ := (rfl)

/-- No nonidentity translation fixes a finite point. -/
instance : IsCancelSMul (SiegelHeisenberg E) (E × ℂ) where
  right_cancel' _ _ p h := (horosphereHomeomorph p).injective (Subtype.ext h)

/-- Simple transitivity on every horosphere. The same statement holds on the finite
boundary and even on levels of negative height. -/
theorem existsUnique_smul_eq_iff (p q : E × ℂ) :
    (∃! g : SiegelHeisenberg E, g • p = q) ↔ siegelHeight p = siegelHeight q := by
  constructor
  · rintro ⟨g, rfl, -⟩
    exact (siegelHeight_smul g p).symm
  · intro h
    simpa only [Subtype.ext_iff, coe_horosphereHomeomorph_apply] using
      (horosphereHomeomorph p).bijective.existsUnique ⟨q, h.symm⟩

/-! ### The real Heisenberg group in complex dimension two -/

/-- For the complex two-ball the translation group is the real Heisenberg group. The
central coordinate changes by a factor `-1/4` and the quadratic correction `xy/2`, converting
the alternating cocycle to `(x, y), (x', y') ↦ x y'`. -/
noncomputable def equivRealHeisenberg : SiegelHeisenberg ℂ ≃ₜ* HeisenbergGroup ℝ where
  toFun g := ⟨g.right.toAdd.re, g.right.toAdd.im,
    -g.left.toAdd / 4 + g.right.toAdd.re * g.right.toAdd.im / 2⟩
  invFun h := of (h.x + h.y * I) (2 * h.x * h.y - 4 * h.z)
  left_inv g := by
    simp only [re_add_im]
    conv_rhs => rw [← of_right_left g]
    congr 1
    ring
  right_inv h := by
    ext <;> simp
    ring
  map_mul' g h := by
    rw [← of_right_left g, ← of_right_left h, of_mul_of]
    ext <;> simp
    ring
  continuous_toFun := by
    have hr : Continuous (fun g : SiegelHeisenberg ℂ ↦ g.right.toAdd) :=
      continuous_toAdd.comp FactorSet.Extension.continuous_right
    have hl : Continuous (fun g : SiegelHeisenberg ℂ ↦ g.left.toAdd) :=
      continuous_toAdd.comp FactorSet.Extension.continuous_left
    apply HeisenbergGroup.continuous_iff.mpr
    exact ⟨continuous_re.comp hr, continuous_im.comp hr,
      (hl.neg.div_const _).add (((continuous_re.comp hr).mul (continuous_im.comp hr)).div_const _)⟩
  continuous_invFun := by
    apply FactorSet.Extension.isInducing_leftRight.continuous_iff.mpr
    exact (continuous_ofAdd.comp (by fun_prop)).prodMk (continuous_ofAdd.comp (by fun_prop))

@[simp] theorem equivRealHeisenberg_apply (g : SiegelHeisenberg ℂ) :
    equivRealHeisenberg g = ⟨g.right.toAdd.re, g.right.toAdd.im,
      -g.left.toAdd / 4 + g.right.toAdd.re * g.right.toAdd.im / 2⟩ := (rfl)

@[simp] theorem equivRealHeisenberg_symm_apply (h : HeisenbergGroup ℝ) :
    equivRealHeisenberg.symm h = of (h.x + h.y * I) (2 * h.x * h.y - 4 * h.z) := (rfl)

end SiegelHeisenberg

end TauCeti
