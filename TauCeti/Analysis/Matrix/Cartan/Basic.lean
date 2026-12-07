/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cartan
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.LinearAlgebra.Matrix.Hermitian.TraceZero
public import TauCeti.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.Matrix.Polar.Deformation
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# The Cartan decomposition of `GL(n, 𝕜)` and `SL(n, 𝕜)` for `𝕜 = ℝ` or `ℂ`

Over `𝕜 = ℝ` or `ℂ`, every invertible matrix `g` factors uniquely as `g = k * exp X` with `k`
unitary (orthogonal when `𝕜 = ℝ`) and `X` Hermitian (symmetric when `𝕜 = ℝ`), and both factors
depend continuously on `g`. In Lie-theoretic terms, `𝔤𝔩(n, 𝕜) = 𝔨 ⊕ 𝔭` is the eigenspace
decomposition of the Cartan involution `X ↦ -Xᴴ`, with `𝔨` the skew-Hermitian and `𝔭` the Hermitian
matrices, and the map `K × 𝔭 → G`, `(k, X) ↦ k * exp X`, is a homeomorphism from the product of the
maximal compact subgroup `K = U(n, 𝕜)` and the vector space `𝔭` onto `G = GL(n, 𝕜)`.

The general linear Cartan map is also a global real smooth diffeomorphism. Its unitary factor
has the native embedded-subgroup atlas, and its Hermitian factor has its usual real vector-space
smooth structure. For smooth statements, use the ℓ² operator norm scope and the local
`Matrix.l2OpNormedAlgebraReal` instance.

This file specializes `TauCeti.cartanHomeomorph`, stated for complete normed real algebras with an
isometric continuous functional calculus, to matrices. Those structures exist on `Matrix n n 𝕜` only
for the scoped `ℓ²` operator norm, so the specialization is stated here for the default (entrywise)
topology, which that norm induces.

The decomposition restricts to the special linear group: `SL(n, 𝕜) = SU(n, 𝕜) · exp 𝔭₀`, where
`𝔭₀` is the space of trace-free Hermitian matrices, the Hermitian part of `𝔰𝔩(n, 𝕜)`. Indeed
`det (k * exp X) = det k * exp (trace X)` with `|det k| = 1` and `exp (trace X) > 0`, so a product
of determinant one has both factors of determinant one. This is the instance of
`Subgroup.cartanHomeomorph` for the subgroup of determinant-one matrices, which is closed
under conjugate transpose and contains the whole line `exp (t X)` once it contains `exp X`.

## Main declarations

* `Matrix.GeneralLinearGroup.cartanHomeomorph`: the homeomorphism
  `unitaryGroup n 𝕜 × selfAdjoint (Matrix n n 𝕜) ≃ₜ GL n 𝕜`, `(k, X) ↦ k * exp X`.
* `Matrix.GeneralLinearGroup.val_cartanHomeomorph_apply`,
  `Matrix.GeneralLinearGroup.cartanHomeomorph_symm_apply_fst`,
  `Matrix.GeneralLinearGroup.coe_cartanHomeomorph_symm_apply_snd`: the map and its inverse, whose
  factors are the unitary polar factor `g.polarUnitary` and the logarithm `log √(gᴴ g)` of the
  positive polar factor, written `cfc Real.log`.
* `Matrix.GeneralLinearGroup.unitaryCartanHomeomorph`: the same decomposition with its compact
  factor the unitary subgroup of `GL n 𝕜`, on which `g ↦ (gᴴ)⁻¹` sends `k * exp X` to
  `k * (exp X)⁻¹` (`Matrix.GeneralLinearGroup.starInv_mul_unitaryCartanHomeomorph`). Its inverse
  has the same factors `g.polarUnitary` and `log √(gᴴ g)`
  (`Matrix.GeneralLinearGroup.val_unitaryCartanHomeomorph_symm_apply_fst`,
  `Matrix.GeneralLinearGroup.coe_unitaryCartanHomeomorph_symm_apply_snd`).
* `Matrix.GeneralLinearGroup.cartanDiffeomorph`: the global real smooth diffeomorphism with
  the native unitary-group manifold structure, with `cartanDiffeomorph_toHomeomorph`,
  `val_cartanDiffeomorph_apply`, `cartanDiffeomorph_symm_apply_fst` and
  `coe_cartanDiffeomorph_symm_apply_snd` identifying the underlying homeomorphism and coordinates.
* `Matrix.SpecialLinearGroup.cartanHomeomorph`: the homeomorphism
  `specialUnitaryGroup n 𝕜 × traceZeroSelfAdjoint n 𝕜 ≃ₜ SL n 𝕜`,
  `(k, X) ↦ k * exp X`, with `Matrix.SpecialLinearGroup.val_cartanHomeomorph_apply`,
  `Matrix.SpecialLinearGroup.coe_cartanHomeomorph_symm_apply_fst` and
  `Matrix.SpecialLinearGroup.coe_cartanHomeomorph_symm_apply_snd` computing it and its inverse.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 1.
* Brian C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, Graduate Texts
  in Mathematics 222, Springer, 2015, Section 2.5, Theorem 2.17.
-/

public section

noncomputable section

open scoped MatrixOrder ComplexOrder

namespace Matrix.GeneralLinearGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

variable (n 𝕜) in
/-- **The Cartan decomposition of `GL(n, 𝕜)`**, for `𝕜 = ℝ` or `ℂ`: the map `(k, X) ↦ k * exp X` is
a homeomorphism from the product of the unitary group (the orthogonal group when `𝕜 = ℝ`) and the
Hermitian (symmetric) matrices onto the general linear group. -/
def cartanHomeomorph : unitaryGroup n 𝕜 × selfAdjoint (Matrix n n 𝕜) ≃ₜ GL n 𝕜 := by
  -- The general statement needs a complete normed `ℝ`-algebra with an isometric functional
  -- calculus, which `Matrix n n 𝕜` is for the scoped `ℓ²` operator norm.
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  exact TauCeti.cartanHomeomorph (Matrix n n 𝕜)

/-- The Cartan decomposition map of `GL(n, 𝕜)` sends `(k, X)` to `k * exp X`. -/
@[simp]
theorem val_cartanHomeomorph_apply (p : unitaryGroup n 𝕜 × selfAdjoint (Matrix n n 𝕜)) :
    (cartanHomeomorph n 𝕜 p : Matrix n n 𝕜) = p.1 * NormedSpace.exp (p.2 : Matrix n n 𝕜) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  exact TauCeti.val_cartanHomeomorph_apply p

/-- The unitary factor of the Cartan decomposition of `g` is its polar unitary factor. -/
@[simp]
theorem cartanHomeomorph_symm_apply_fst (g : GL n 𝕜) :
    ((cartanHomeomorph n 𝕜).symm g).1 = g.polarUnitary := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  exact TauCeti.cartanHomeomorph_symm_apply_fst g

/-- The Hermitian factor of the Cartan decomposition of `g` is the logarithm of `√(gᴴ g)`. -/
@[simp]
theorem coe_cartanHomeomorph_symm_apply_snd (g : GL n 𝕜) :
    (((cartanHomeomorph n 𝕜).symm g).2 : Matrix n n 𝕜) =
      cfc Real.log (CFC.sqrt (star (g : Matrix n n 𝕜) * g)) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  -- `CFC.log` is `cfc Real.log`; it is only defined for normed algebras, and matrices carry a
  -- norm only in the `ℓ²` operator norm scope, so the statement uses `cfc Real.log` directly.
  exact TauCeti.coe_cartanHomeomorph_symm_apply_snd g

/-! ### The Cartan decomposition with the unitary subgroup -/

variable (n 𝕜) in
/-- The Cartan decomposition `(k, X) ↦ k * exp X` of `GL n 𝕜`, with its compact factor the unitary
subgroup of `GL n 𝕜`. -/
def unitaryCartanHomeomorph :
    unitarySubgroup (GL n 𝕜) × selfAdjoint (Matrix n n 𝕜) ≃ₜ GL n 𝕜 :=
  ((TauCeti.unitarySubgroupUnitsContinuousMulEquiv (Matrix n n 𝕜)).toHomeomorph.prodCongr
    (Homeomorph.refl _)).trans (cartanHomeomorph n 𝕜)

/-- The Cartan decomposition sends `(k, X)` to `k * exp X`. -/
@[simp]
theorem val_unitaryCartanHomeomorph_apply
    (p : unitarySubgroup (GL n 𝕜) × selfAdjoint (Matrix n n 𝕜)) :
    (unitaryCartanHomeomorph n 𝕜 p : Matrix n n 𝕜) =
      ((p.1 : GL n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp (p.2 : Matrix n n 𝕜) := by
  rw [unitaryCartanHomeomorph, Homeomorph.trans_apply, val_cartanHomeomorph_apply]
  congr 1
  exact (congrArg Subtype.val (TauCeti.unitarySubgroupUnitsContinuousMulEquiv_apply p.1)).trans
    (unitarySubgroupUnitsEquiv_apply_coe _)

/-- The unitary coordinate of `g` in the Cartan decomposition is its polar unitary factor. -/
@[simp]
theorem val_unitaryCartanHomeomorph_symm_apply_fst (g : GL n 𝕜) :
    ((((unitaryCartanHomeomorph n 𝕜).symm g).1 : GL n 𝕜) : Matrix n n 𝕜) = g.polarUnitary := by
  simp [unitaryCartanHomeomorph, ContinuousMulEquiv.symm_toHomeomorph,
    TauCeti.unitarySubgroupUnitsContinuousMulEquiv_symm_apply]

/-- The Hermitian coordinate of `g` in the Cartan decomposition is the logarithm of `√(gᴴ g)`. -/
@[simp]
theorem coe_unitaryCartanHomeomorph_symm_apply_snd (g : GL n 𝕜) :
    (((unitaryCartanHomeomorph n 𝕜).symm g).2 : Matrix n n 𝕜) =
      cfc Real.log (CFC.sqrt (star (g : Matrix n n 𝕜) * g)) := by
  simp [unitaryCartanHomeomorph]

/-- The Cartan decomposition is `k` times its value at `(1, X)`. -/
theorem unitaryCartanHomeomorph_apply_eq_mul
    (p : unitarySubgroup (GL n 𝕜) × selfAdjoint (Matrix n n 𝕜)) :
    unitaryCartanHomeomorph n 𝕜 p =
      p.1 * unitaryCartanHomeomorph n 𝕜 (1, p.2) := by
  apply Units.ext
  simp only [val_unitaryCartanHomeomorph_apply, Units.val_mul, OneMemClass.coe_one,
    Units.val_one, one_mul]

/-- The Cartan involution `g ↦ (gᴴ)⁻¹` sends `k * exp X` to `k * (exp X)⁻¹`. -/
theorem starInv_mul_unitaryCartanHomeomorph (k : unitarySubgroup (GL n 𝕜))
    (X : selfAdjoint (Matrix n n 𝕜)) :
    TauCeti.starInv (GL n 𝕜) (k * unitaryCartanHomeomorph n 𝕜 (1, X)) =
      k * (unitaryCartanHomeomorph n 𝕜 (1, X))⁻¹ := by
  have hk : TauCeti.starInv (GL n 𝕜) k = k :=
    (TauCeti.mem_unitarySubgroup_iff_starInv_eq _).1 k.property
  have he : star (unitaryCartanHomeomorph n 𝕜 (1, X)) = unitaryCartanHomeomorph n 𝕜 (1, X) := by
    apply Units.ext
    simp only [Units.coe_star, val_unitaryCartanHomeomorph_apply, OneMemClass.coe_one,
      Units.val_one, one_mul]
    exact (Matrix.IsHermitian.exp X.property).eq
  rw [map_mul, hk, TauCeti.starInv_apply, he]

section Smooth

open scoped ContDiff Manifold Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] Matrix.l2OpNormedAlgebraReal

private theorem contMDiff_cartanHomeomorph :
    ContMDiff ((Unitary.model (Matrix n n 𝕜)).prod 𝓘(ℝ, selfAdjoint (Matrix n n 𝕜)))
      𝓘(ℝ, Matrix n n 𝕜) ∞ (cartanHomeomorph n 𝕜) := by
  have hexp : ContMDiff 𝓘(ℝ, selfAdjoint (Matrix n n 𝕜)) 𝓘(ℝ, Matrix n n 𝕜) ∞
      (fun X : selfAdjoint (Matrix n n 𝕜) ↦ NormedSpace.exp (X : Matrix n n 𝕜)) :=
    ((NormedSpace.contDiff_exp ℝ).comp (selfAdjoint.contDiff_subtype_val ℝ)).contMDiff
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  exact (contDiff_mul.comp_contMDiff
    (((Units.contMDiff_val.comp Unitary.contMDiff_toUnits).comp contMDiff_fst).prodMk_space
      (hexp.comp contMDiff_snd))).congr fun p ↦ val_cartanHomeomorph_apply p

private theorem contMDiff_cartanHomeomorph_symm :
    ContMDiff 𝓘(ℝ, Matrix n n 𝕜)
      ((Unitary.model (Matrix n n 𝕜)).prod 𝓘(ℝ, selfAdjoint (Matrix n n 𝕜))) ∞
      (cartanHomeomorph n 𝕜).symm := by
  apply ContMDiff.prodMk
  · apply (ContMDiff.iff_comp_isImmersion Unitary.isImmersion_toUnits).mpr
    refine ⟨continuous_fst.comp (cartanHomeomorph n 𝕜).symm.continuous, ?_⟩
    exact (contMDiff_toUnits_polarUnitary (k := ∞)).congr fun g ↦
      congrArg Unitary.toUnits (cartanHomeomorph_symm_apply_fst g)
  · have hsqrt : ContMDiff 𝓘(ℝ, Matrix n n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) ∞
        (fun g : GL n 𝕜 ↦ CFC.sqrt (star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜))) := by
      simpa only [Function.comp_def, Units.coe_star, star_star] using
        (contMDiff_sqrt_mul_star (n := n) (𝕜 := 𝕜) (k := ∞)).comp
          (Units.contMDiff_star (𝕜 := ℝ) (R := Matrix n n 𝕜) (k := ∞))
    have hpos (g : GL n 𝕜) : (CFC.sqrt (star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜))).PosDef := by
      simpa only [Units.coe_star, star_star] using posDef_sqrt_mul_star (star g)
    have hlog := ((Matrix.contDiffOn_cfc_log (n := n) (𝕜 := 𝕜) (k := ∞)).restrict_scalars
      ℝ).contMDiffOn.comp_contMDiff hsqrt hpos
    have h := (selfAdjointPartL ℝ (Matrix n n 𝕜)).contDiff.contMDiff.comp hlog
    refine h.congr fun g ↦ ?_
    apply Subtype.ext
    have hsa := cfc_predicate Real.log
      (CFC.sqrt (star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜)))
    exact (coe_cartanHomeomorph_symm_apply_snd g).trans
      (congrArg Subtype.val (hsa.selfAdjointPart_apply ℝ).symm)

variable (n 𝕜) in
/-- The global real smooth Cartan diffeomorphism `(k, X) ↦ k * exp X` for invertible real or
complex matrices. The unitary group carries its native embedded-subgroup smooth structure;
the Hermitian space carries the real vector-space structure from the ℓ² operator norm.

To use this diffeomorphism, open the `Matrix.Norms.L2Operator` scope and enable
`Matrix.l2OpNormedAlgebraReal` as a local instance. -/
def cartanDiffeomorph : (unitaryGroup n 𝕜 × selfAdjoint (Matrix n n 𝕜)) ≃ₘ^∞⟮
    (Unitary.model (Matrix n n 𝕜)).prod 𝓘(ℝ, selfAdjoint (Matrix n n 𝕜)),
    𝓘(ℝ, Matrix n n 𝕜)⟯ GL n 𝕜 where
  toEquiv := (cartanHomeomorph n 𝕜).toEquiv
  contMDiff_toFun := contMDiff_cartanHomeomorph
  contMDiff_invFun := contMDiff_cartanHomeomorph_symm

/-- The Cartan diffeomorphism has the existing Cartan homeomorphism as its underlying map. -/
@[simp]
theorem cartanDiffeomorph_toHomeomorph :
    (cartanDiffeomorph n 𝕜).toHomeomorph = cartanHomeomorph n 𝕜 := by
  apply Homeomorph.ext
  intro p
  exact congrFun (Diffeomorph.coe_toHomeomorph (cartanDiffeomorph n 𝕜)) p

/-- The Cartan diffeomorphism sends `(k, X)` to `k * exp X`. -/
@[simp]
theorem val_cartanDiffeomorph_apply (p : unitaryGroup n 𝕜 × selfAdjoint (Matrix n n 𝕜)) :
    (cartanDiffeomorph n 𝕜 p : Matrix n n 𝕜) = p.1 * NormedSpace.exp (p.2 : Matrix n n 𝕜) :=
  val_cartanHomeomorph_apply p

/-- The unitary coordinate of the inverse Cartan diffeomorphism is the polar unitary factor. -/
@[simp]
theorem cartanDiffeomorph_symm_apply_fst (g : GL n 𝕜) :
    ((cartanDiffeomorph n 𝕜).symm g).1 = g.polarUnitary :=
  cartanHomeomorph_symm_apply_fst g

/-- The Hermitian coordinate of the inverse Cartan diffeomorphism is `log √(gᴴ g)`. -/
@[simp]
theorem coe_cartanDiffeomorph_symm_apply_snd (g : GL n 𝕜) :
    (((cartanDiffeomorph n 𝕜).symm g).2 : Matrix n n 𝕜) =
      cfc Real.log (CFC.sqrt (star (g : Matrix n n 𝕜) * g)) :=
  coe_cartanHomeomorph_symm_apply_snd g

end Smooth

end Matrix.GeneralLinearGroup

namespace Matrix.SpecialLinearGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

-- `TauCeti.expUnit` is stated for normed `ℚ`-algebras; the `ℓ²` operator norm gives a normed
-- `ℝ`-algebra, whose scalars this instance restricts.
attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable (n 𝕜) in
/-- **The Cartan decomposition of `SL(n, 𝕜)`**, for `𝕜 = ℝ` or `ℂ`: the map `(k, X) ↦ k * exp X` is
a homeomorphism from the product of the special unitary group (the special orthogonal group when
`𝕜 = ℝ`) and the trace-free Hermitian (symmetric) matrices onto the special linear group.

It is the restriction of the Cartan decomposition of `GL(n, 𝕜)` to the determinant-one matrices,
which form a subgroup closed under conjugate transpose whose Hermitian Lie algebra elements are the
trace-free Hermitian matrices (`Subgroup.cartanHomeomorph`). -/
def cartanHomeomorph :
    specialUnitaryGroup n 𝕜 × traceZeroSelfAdjoint n 𝕜 ≃ₜ SpecialLinearGroup n 𝕜 := by
  -- The general statement needs a complete normed `ℝ`-algebra with an isometric functional
  -- calculus, which `Matrix n n 𝕜` is for the scoped `ℓ²` operator norm.
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  let G := (GeneralLinearGroup.det : GL n 𝕜 →* 𝕜ˣ).ker
  have hG (g : GL n 𝕜) : g ∈ G ↔ (g : Matrix n n 𝕜).det = 1 := by
    simp [G, Units.ext_iff]
  have hstar (g : GL n 𝕜) (hg : g ∈ G) : star g ∈ G := by
    rw [hG] at hg ⊢
    rw [Units.coe_star, star_eq_conjTranspose, det_conjTranspose, hg, star_one]
  have hexpG {x : Matrix n n 𝕜} (hx : IsSelfAdjoint x) : TauCeti.expUnit x ∈ G ↔ x.trace = 0 := by
    rw [hG, TauCeti.expUnit_coe]
    exact hx.isHermitian.det_exp_eq_one_iff
  have hline (x : Matrix n n 𝕜) : (∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) ↔ x.trace = 0 := by
    simp only [hG, TauCeti.expUnit_coe]
    exact (forall_det_exp_smul_eq_one_iff_mem_sl x).trans LieAlgebra.SpecialLinear.mem_sl_iff
  let eK : specialUnitaryGroup n 𝕜 ≃ₜ {u : unitaryGroup n 𝕜 // Unitary.toUnits u ∈ G} :=
    { toFun k := ⟨⟨k, (mem_specialUnitaryGroup_iff.1 k.property).1⟩,
        (hG _).2 (mem_specialUnitaryGroup_iff.1 k.property).2⟩
      invFun u := ⟨u.val, mem_specialUnitaryGroup_iff.2 ⟨u.val.property, (hG _).1 u.property⟩⟩
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  let eP : traceZeroSelfAdjoint n 𝕜 ≃ₜ
      {x : selfAdjoint (Matrix n n 𝕜) // ∀ t : ℝ, TauCeti.expUnit (t • (x : Matrix n n 𝕜)) ∈ G} :=
    { toFun X := ⟨X.val, (hline _).2 (mem_traceZeroSelfAdjoint.1 X.property)⟩
      invFun x := ⟨x.val, mem_traceZeroSelfAdjoint.2 ((hline _).1 x.property)⟩
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  let eSL : G ≃ₜ SpecialLinearGroup n 𝕜 :=
    { toEquiv := toGLKerEquiv.symm.toEquiv
      continuous_toFun := (Units.continuous_val.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := continuous_toGL.subtype_mk _ }
  exact (eK.prodCongr eP).trans
    ((G.cartanHomeomorph hstar fun x hx h ↦ (hline x).2 ((hexpG hx).1 h)).trans eSL)

/-- The Cartan decomposition map of `SL(n, 𝕜)` sends `(k, X)` to `k * exp X`. -/
@[simp]
theorem val_cartanHomeomorph_apply
    (p : specialUnitaryGroup n 𝕜 × traceZeroSelfAdjoint n 𝕜) :
    (cartanHomeomorph n 𝕜 p : Matrix n n 𝕜) =
      p.1 * NormedSpace.exp ((p.2 : selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  simp [cartanHomeomorph]

/-- The special unitary factor of the Cartan decomposition of `g` is the polar unitary factor
of `g`. -/
@[simp]
theorem coe_cartanHomeomorph_symm_apply_fst (g : SpecialLinearGroup n 𝕜) :
    (((cartanHomeomorph n 𝕜).symm g).1 : Matrix n n 𝕜) = (toGL g).polarUnitary := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  simp [cartanHomeomorph]

/-- The trace-free Hermitian factor of the Cartan decomposition of `g` is the logarithm of
`√(gᴴ g)`. -/
@[simp]
theorem coe_cartanHomeomorph_symm_apply_snd (g : SpecialLinearGroup n 𝕜) :
    ((((cartanHomeomorph n 𝕜).symm g).2 : selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) =
      cfc Real.log (CFC.sqrt (star (g : Matrix n n 𝕜) * g)) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  -- `CFC.log` is `cfc Real.log`; it is only defined for normed algebras, and matrices carry a
  -- norm only in the `ℓ²` operator norm scope, so the statement uses `cfc Real.log` directly.
  simp [cartanHomeomorph, CFC.log]

end Matrix.SpecialLinearGroup
