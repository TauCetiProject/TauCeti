/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Maps.OpenQuotient

/-!
# Second-jet coordinates of Möbius transformations are local trivializations

Let `𝕜` be a proper nontrivially normed field of characteristic different from two, such as `ℂ`,
and give `PGL(2, 𝕜)` its quotient topology. A Möbius transformation `g` is determined by the
point `g • 0` and the first and second derivatives at `0` of `g`, read in the affine chart at `0`
and a chart at `g • 0` (`OnePoint.pglSecondJetEquiv`, in
`TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Basic`). This file shows that these
coordinates depend continuously on `g`, and `g` continuously on them, as long as the chart at the
target is fixed.

The equivalence `OnePoint.pglSecondJetEquiv` reads the derivatives in the preferred chart at
`g • 0`, the affine chart when `g • 0` is finite and the inverted chart when `g • 0 = ∞`. Near a
transformation with `g • 0 = ∞` the preferred chart jumps, and so does the derivative: as `t → 0`
the transformations `z ↦ (z + 1) / (t - z)` converge to `z ↦ (z + 1) / (-z)`, which sends `0` to
`∞`, while they send `0` to `1 / t` with derivative `(1 + t) / t ^ 2` in the affine chart, which
is unbounded. So `OnePoint.pglSecondJetEquiv` is not continuous on all of `PGL(2, 𝕜)`; it restricts
to a homeomorphism over the affine chart:

* `OnePoint.continuousOn_pglSecondJetEquiv`: the second-jet coordinates are continuous on the
  transformations with `g • 0 ≠ ∞`;
* `OnePoint.continuousOn_pglSecondJetEquiv_symm`: the transformation with second jet
  `(p, v, w)` depends continuously on `(p, v, w)` for `p ≠ ∞`.

Fixing instead the chart, `chartAt 𝕜 x` for a point `x` of the projective line, the second jets of
the transformations `g` with `g • 0` in the source of that chart form a local trivialization, with
fibre `𝕜ˣ × 𝕜`, of the orbit map `g ↦ g • 0` from `PGL(2, 𝕜)` to the projective line
(`OnePoint.pglSecondJetTrivialization x`). Its fibre coordinates are the derivative and the second
derivative at `0` of `z ↦ chartAt 𝕜 x (g • z)`
(`OnePoint.val_pglSecondJetTrivialization_apply_snd_fst` and
`OnePoint.pglSecondJetTrivialization_apply_snd_snd`). At the chart of the point `g • 0` itself it
agrees with the second-jet coordinates (`OnePoint.pglSecondJetTrivialization_smul_zero`), and where
`g • 0 = p` is finite and nonzero the trivializations at `∞` and at `p` differ by the change of
chart `v ↦ -v / p ^ 2`, `w ↦ 2 v ^ 2 / p ^ 3 - w / p ^ 2`
(`OnePoint.val_pglSecondJetTrivialization_infty_apply_snd_fst` and
`OnePoint.pglSecondJetTrivialization_infty_apply_snd_snd`). In particular, along a family of
points and of derivatives read in one chart, the Möbius transformations with these second jets
form a continuous family, by continuity of the inverse of the partial homeomorphism underlying
`OnePoint.pglSecondJetTrivialization x`.

The proofs read Möbius transformations through matrices. The class of
`!![a, b; c, d]` with `d ≠ 0` has second jet `(b / d, det / d ^ 2, -2 c det / d ^ 3)`, continuous in
the entries, and as the projection `GL (Fin 2) 𝕜 → PGL(2, 𝕜)` is an open quotient map this gives
continuity on `PGL(2, 𝕜)`. Conversely the transformation with second jet `(p, v, w)`, `p` finite,
is the class of `!![v + p c, p; c, 1]` with `c = -w / (2 v)`. The inverted chart is the affine chart
composed with the Möbius transformation `z ↦ 1 / z`, which reduces it to the affine chart.

## Main definitions

* `OnePoint.pglSecondJetTrivialization`: for a point `x` of the projective line, the second-jet
  coordinates read in the chart at `x`, as a local trivialization of the orbit map `g ↦ g • 0`.

## Main results

* `OnePoint.continuousOn_pglSecondJetEquiv` and `OnePoint.continuousOn_pglSecondJetEquiv_symm`:
  continuity of the second-jet coordinates and of their inverse over the affine chart.
* `OnePoint.val_pglSecondJetTrivialization_apply_snd_fst` and
  `OnePoint.pglSecondJetTrivialization_apply_snd_snd`: the fibre coordinates are the first and
  second derivatives in the chart at `x`.
* `OnePoint.pglSecondJetTrivialization_smul_zero`: at the chart of `g • 0`, the trivialization
  reads the second-jet coordinates of `g`.
* `OnePoint.val_pglSecondJetTrivialization_infty_apply_snd_fst` and
  `OnePoint.pglSecondJetTrivialization_infty_apply_snd_snd`: the change from the affine chart to
  the inverted chart at the target.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, §§1–2.
* Dusa McDuff and Dietmar Salamon, *J-holomorphic Curves and Symplectic Topology*, second
  edition, American Mathematical Society Colloquium Publications 52, 2012, Appendix D.1.
-/

public section

open Bundle Matrix Set

open scoped Manifold MatrixGroups

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-! ### Second jets of matrices -/

omit [ProperSpace 𝕜] in
private theorem mk_smul_zero_ne_infty_iff {M : GL (Fin 2) 𝕜} :
    ProjGenLinGroup.mk M • ((0 : 𝕜) : OnePoint 𝕜) ≠ ∞ ↔ M 1 1 ≠ 0 := by
  rw [pglMk_smul, smul_some_eq_ite]
  split_ifs with h <;> simp_all

omit [ProperSpace 𝕜] in
private theorem mk_smul_zero {M : GL (Fin 2) 𝕜} (hM : M 1 1 ≠ 0) :
    ProjGenLinGroup.mk M • ((0 : 𝕜) : OnePoint 𝕜) = ((M 0 1 / M 1 1 : 𝕜) : OnePoint 𝕜) := by
  rw [pglMk_smul, smul_some_eq_ite]
  simp [hM]

private theorem deriv_mk_smul {M : GL (Fin 2) 𝕜} (hM : M 1 1 ≠ 0) :
    deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ ProjGenLinGroup.mk M • y) 0 = (M : Matrix (Fin 2) (Fin 2) 𝕜).det / M 1 1 ^ 2 := by
  simp only [pglMk_smul]
  rw [(GeneralLinearGroup.hasDerivAt_writtenInExtChartAt_smul_coe M (z := 0)
    (by simpa using hM)).deriv]
  simp

private theorem iteratedDeriv_two_mk_smul {M : GL (Fin 2) 𝕜} (hM : M 1 1 ≠ 0) :
    iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ ProjGenLinGroup.mk M • y) 0 =
        -2 * M 1 0 * (M : Matrix (Fin 2) (Fin 2) 𝕜).det / M 1 1 ^ 3 := by
  simp only [pglMk_smul]
  rw [GeneralLinearGroup.iteratedDeriv_two_writtenInExtChartAt_smul_coe M (z := 0)
    (by simpa using hM)]
  simp

/-- The matrix `!![v + p c, p; c, 1]` with `c = -w / (2 v)`, of determinant `v`: its Möbius
transformation sends `0` to `p` with derivative `v` and second derivative `w` there. -/
private def jetMatrix (x : 𝕜 × 𝕜ˣ × 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![x.2.1 + x.1 * -(x.2.2 * ↑x.2.1⁻¹ / 2), x.1; -(x.2.2 * ↑x.2.1⁻¹ / 2), 1]

omit [DecidableEq 𝕜] [ProperSpace 𝕜] in
private theorem det_jetMatrix (x : 𝕜 × 𝕜ˣ × 𝕜) : (jetMatrix x).det = x.2.1 := by
  simp only [jetMatrix, det_fin_two_of]
  ring

omit [DecidableEq 𝕜] [ProperSpace 𝕜] in
private theorem det_jetMatrix_ne_zero (x : 𝕜 × 𝕜ˣ × 𝕜) : (jetMatrix x).det ≠ 0 := by
  rw [det_jetMatrix]
  exact x.2.1.ne_zero

/-- The Möbius transformation with second jet `(p, v, w)` at `0`, for a finite point `p`. -/
private noncomputable def jetPGL (x : 𝕜 × 𝕜ˣ × 𝕜) : PGL(2, 𝕜) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero (jetMatrix x) (det_jetMatrix_ne_zero x))

omit [DecidableEq 𝕜] [ProperSpace 𝕜] in
private theorem continuous_jetPGL : Continuous (jetPGL (𝕜 := 𝕜)) := by
  refine ProjGenLinGroup.continuous_mk.comp (Continuous.generalLinearGroup_mkOfDetNeZero ?_ _)
  have hv : Continuous fun x : 𝕜 × 𝕜ˣ × 𝕜 ↦ (x.2.1 : 𝕜) := by fun_prop
  have hc : Continuous fun x : 𝕜 × 𝕜ˣ × 𝕜 ↦ -(x.2.2 * ↑x.2.1⁻¹ / 2) :=
    ((continuous_snd.comp continuous_snd).mul
      (Units.continuous_coe_inv.comp (continuous_fst.comp continuous_snd))).div_const 2 |>.neg
  refine continuous_matrix fun i j ↦ ?_
  -- The four entries of `jetMatrix x`, which `fin_cases` exposes by unfolding the definition.
  fin_cases i <;> fin_cases j
  exacts [hv.add (continuous_fst.mul hc), continuous_fst, hc, continuous_const]

private theorem pglSecondJetEquiv_symm_coe [NeZero (2 : 𝕜)] (x : 𝕜 × 𝕜ˣ × 𝕜) :
    pglSecondJetEquiv.symm ((x.1 : OnePoint 𝕜), x.2) = jetPGL x := by
  have h11 :
      (GeneralLinearGroup.mkOfDetNeZero (jetMatrix x) (det_jetMatrix_ne_zero x)) 1 1 = 1 := by
    simp [GeneralLinearGroup.mkOfDetNeZero, jetMatrix]
  rw [Equiv.symm_apply_eq, pglSecondJetEquiv_apply, jetPGL]
  refine Prod.ext ?_ (Prod.ext (Units.ext ?_) ?_)
  · rw [mk_smul_zero (by simp [h11])]
    simp [GeneralLinearGroup.mkOfDetNeZero, jetMatrix]
  · rw [Units.val_mk0, deriv_mk_smul (by simp [h11]), h11]
    simp [GeneralLinearGroup.mkOfDetNeZero, det_jetMatrix]
  · rw [iteratedDeriv_two_mk_smul (by simp [h11]), h11]
    simp only [GeneralLinearGroup.mkOfDetNeZero, GeneralLinearGroup.val_mk', det_jetMatrix]
    simp only [jetMatrix, of_apply, cons_val', cons_val_one, cons_val_zero, empty_val',
      cons_val_fin_one, one_pow, div_one]
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    field_simp
    rw [mul_assoc, Units.inv_mul, mul_one]

/-! ### Continuity over the affine chart -/

/-- **The second-jet coordinates are continuous over the affine chart**: on the Möbius
transformations `g` with `g • 0 ≠ ∞`, the point `g • 0` and the first and second derivatives
at `0` of `g` in the affine charts depend continuously on `g`. -/
theorem continuousOn_pglSecondJetEquiv [NeZero (2 : 𝕜)] :
    ContinuousOn (pglSecondJetEquiv (𝕜 := 𝕜)) {g | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ ∞} := by
  rw [← ProjGenLinGroup.isOpenQuotientMap_mk.continuousOn_comp_iff]
  have hS : ProjGenLinGroup.mk ⁻¹' {g : PGL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ ∞} =
      {M : GL (Fin 2) 𝕜 | M 1 1 ≠ 0} := by
    ext M
    exact mk_smul_zero_ne_infty_iff
  rw [hS]
  have he (i j : Fin 2) : ContinuousOn (fun M : GL (Fin 2) 𝕜 ↦ M i j) {M | M 1 1 ≠ 0} :=
    (Units.continuous_val.matrix_elem i j).continuousOn
  have hd : ContinuousOn (fun M : GL (Fin 2) 𝕜 ↦ (M : Matrix (Fin 2) (Fin 2) 𝕜).det)
      {M | M 1 1 ≠ 0} :=
    Units.continuous_val.matrix_det.continuousOn
  -- On `d ≠ 0` the three coordinates are `b / d`, `det / d ^ 2` and `-2 c det / d ^ 3`.
  refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
  · refine (continuous_coe.comp_continuousOn ((he 0 1).div (he 1 1) fun M hM ↦ hM)).congr
      fun M hM ↦ ?_
    simp [mk_smul_zero hM]
  · refine Units.isEmbedding_val₀.continuousOn_iff.2 ?_
    refine (hd.div ((he 1 1).pow 2) fun M hM ↦ pow_ne_zero 2 hM).congr fun M hM ↦ ?_
    simp only [Function.comp_apply, Equiv.toFun_as_coe, Pi.div_apply, Pi.pow_apply]
    rw [pglSecondJetEquiv_apply, Units.val_mk0, deriv_mk_smul hM]
  · refine (((continuousOn_const (c := (-2 : 𝕜))).mul (he 1 0)).mul hd |>.div ((he 1 1).pow 3)
      fun M hM ↦ pow_ne_zero 3 hM).congr fun M hM ↦ ?_
    simp only [Equiv.toFun_as_coe, Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
    rw [pglSecondJetEquiv_apply, iteratedDeriv_two_mk_smul hM]

/-- **The Möbius transformation with a given second jet depends continuously on it** over the
affine chart: the transformation sending `0` to a finite point `p`, with derivative `v` and second
derivative `w` at `0`, is continuous in `(p, v, w)`. -/
theorem continuousOn_pglSecondJetEquiv_symm [NeZero (2 : 𝕜)] :
    ContinuousOn (pglSecondJetEquiv (𝕜 := 𝕜)).symm {x | x.1 ≠ ∞} := by
  have h : ContinuousOn (fun x : OnePoint 𝕜 × 𝕜ˣ × 𝕜 ↦ (affineChart x.1, x.2)) {x | x.1 ≠ ∞} :=
    (affineChart.continuousOn.comp continuous_fst.continuousOn fun _ hx ↦ by simpa using hx).prodMk
      continuous_snd.continuousOn
  refine (continuous_jetPGL.comp_continuousOn h).congr fun ⟨q, f⟩ hq ↦ ?_
  induction q using OnePoint.rec with
  | infty => exact absurd rfl hq
  | coe p =>
    simp only [Function.comp_apply, affineChart_coe]
    exact pglSecondJetEquiv_symm_coe (p, f)

/-! ### The charts as Möbius transformations of the affine chart -/

/-- The Möbius transformation `z ↦ 1 / z`. -/
private noncomputable def inversion : PGL(2, 𝕜) :=
  ProjGenLinGroup.mk
    (GeneralLinearGroup.mkOfDetNeZero (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) 𝕜) (by simp))

/-- The inverted chart is the affine chart composed with `z ↦ 1 / z`. -/
private theorem affineChart_inversion_smul (y : OnePoint 𝕜) :
    affineChart ((inversion (𝕜 := 𝕜)) • y) = invChart y := by
  induction y using OnePoint.rec with
  | infty => simp [inversion, smul_infty_eq_ite, GeneralLinearGroup.mkOfDetNeZero]
  | coe z =>
    by_cases hz : z = 0 <;>
      simp [inversion, smul_some_eq_ite, GeneralLinearGroup.mkOfDetNeZero, hz]

omit [ProperSpace 𝕜] in
private theorem inversion_smul_ne_infty_iff (y : OnePoint 𝕜) :
    (inversion (𝕜 := 𝕜)) • y ≠ ∞ ↔ y ≠ ((0 : 𝕜) : OnePoint 𝕜) := by
  induction y using OnePoint.rec with
  | infty => simp [inversion, smul_infty_eq_ite, GeneralLinearGroup.mkOfDetNeZero]
  | coe z =>
    by_cases hz : z = 0 <;>
      simp [inversion, smul_some_eq_ite, GeneralLinearGroup.mkOfDetNeZero, hz]

/-- The Möbius transformation `h` with `chartAt 𝕜 x = affineChart ∘ (h • ·)`: the identity at a
finite point and `z ↦ 1 / z` at `∞`. -/
private noncomputable def chartMoebius (x : OnePoint 𝕜) : PGL(2, 𝕜) :=
  x.elim inversion fun _ ↦ 1

private theorem affineChart_chartMoebius_smul (x y : OnePoint 𝕜) :
    affineChart (chartMoebius x • y) = chartAt 𝕜 x y := by
  induction x using OnePoint.rec with
  | infty => exact affineChart_inversion_smul y
  | coe z => simp [chartMoebius]

private theorem chartMoebius_smul_ne_infty_iff (x y : OnePoint 𝕜) :
    chartMoebius x • y ≠ ∞ ↔ y ∈ (chartAt 𝕜 x).source := by
  induction x using OnePoint.rec with
  | infty => simpa [chartMoebius] using inversion_smul_ne_infty_iff y
  | coe z => simp [chartMoebius]

/-! ### The trivializations -/

omit [ProperSpace 𝕜] in
private theorem isOpen_setOf_smul_zero_ne_infty :
    IsOpen {g : PGL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ ∞} := by
  rw [← ProjGenLinGroup.isQuotientMap_mk.isOpen_preimage]
  have : ProjGenLinGroup.mk ⁻¹' {g : PGL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ ∞} =
      (fun M : GL (Fin 2) 𝕜 ↦ M 1 1) ⁻¹' {0}ᶜ := by
    ext M
    exact mk_smul_zero_ne_infty_iff
  rw [this]
  exact isOpen_compl_singleton.preimage (Units.continuous_val.matrix_elem 1 1)

/-- The second-jet coordinates of `g` recover `g` from its value at `0`. -/
private theorem pglSecondJetEquiv_symm_smul_zero_snd [NeZero (2 : 𝕜)] (g : PGL(2, 𝕜)) :
    pglSecondJetEquiv.symm (g • ((0 : 𝕜) : OnePoint 𝕜), (pglSecondJetEquiv g).2) = g := by
  rw [Equiv.symm_apply_eq]
  exact Prod.ext (by simp) rfl

/-- **Second-jet trivializations.** For a point `x` of the projective line, a Möbius
transformation `g` with `g • 0` in the source of the chart `chartAt 𝕜 x` is determined by
`g • 0` together with the derivative and the second derivative at `0` of `z ↦ chartAt 𝕜 x (g • z)`
(`OnePoint.val_pglSecondJetTrivialization_apply_snd_fst` and
`OnePoint.pglSecondJetTrivialization_apply_snd_snd`), and these depend continuously on `g` and
conversely. This is a local trivialization of the orbit map `g ↦ g • 0` from `PGL(2, 𝕜)` to the
projective line over the source of `chartAt 𝕜 x`, with fibre `𝕜ˣ × 𝕜`. -/
noncomputable def pglSecondJetTrivialization [NeZero (2 : 𝕜)] (x : OnePoint 𝕜) :
    Trivialization (𝕜ˣ × 𝕜) fun g : PGL(2, 𝕜) ↦ g • ((0 : 𝕜) : OnePoint 𝕜) where
  toFun g := (g • ((0 : 𝕜) : OnePoint 𝕜), (pglSecondJetEquiv (chartMoebius x * g)).2)
  invFun y := (chartMoebius x)⁻¹ * pglSecondJetEquiv.symm (chartMoebius x • y.1, y.2)
  source := {g | g • ((0 : 𝕜) : OnePoint 𝕜) ∈ (chartAt 𝕜 x).source}
  target := (chartAt 𝕜 x).source ×ˢ univ
  baseSet := (chartAt 𝕜 x).source
  map_source' _ hg := ⟨hg, mem_univ _⟩
  map_target' y hy := by
    simpa only [Set.mem_ofPred_eq, mul_smul, pglSecondJetEquiv_symm_smul_zero, inv_smul_smul] using
      hy.1
  left_inv' g _ := by
    simp only [← mul_smul]
    rw [pglSecondJetEquiv_symm_smul_zero_snd, inv_mul_cancel_left]
  right_inv' y _ := by
    simp only [mul_smul, pglSecondJetEquiv_symm_smul_zero, inv_smul_smul, mul_inv_cancel_left,
      Equiv.apply_symm_apply]
  open_source := by
    simp_rw [← chartMoebius_smul_ne_infty_iff, ← mul_smul]
    exact isOpen_setOf_smul_zero_ne_infty.preimage (continuous_const_mul _)
  open_target := (chartAt 𝕜 x).open_source.prod isOpen_univ
  continuousOn_toFun := by
    -- The point `g • 0` is `(chartMoebius x)⁻¹ • (chartMoebius x * g) • 0`.
    have hfun : (fun g : PGL(2, 𝕜) ↦ (g • ((0 : 𝕜) : OnePoint 𝕜),
        (pglSecondJetEquiv (chartMoebius x * g)).2)) =
        (fun y : OnePoint 𝕜 × 𝕜ˣ × 𝕜 ↦ ((chartMoebius x)⁻¹ • y.1, y.2)) ∘ pglSecondJetEquiv ∘
          (chartMoebius x * ·) := by
      funext g
      simp [mul_smul]
    rw [hfun]
    have hc : Continuous fun y : OnePoint 𝕜 × 𝕜ˣ × 𝕜 ↦ ((chartMoebius x)⁻¹ • y.1, y.2) :=
      (continuous_const_smul _).comp continuous_fst |>.prodMk continuous_snd
    refine hc.comp_continuousOn
      (continuousOn_pglSecondJetEquiv.comp (continuous_const_mul _).continuousOn fun g hg ↦ ?_)
    simpa [mul_smul, chartMoebius_smul_ne_infty_iff] using hg
  continuousOn_invFun := by
    refine (continuous_const_mul _).comp_continuousOn
      (continuousOn_pglSecondJetEquiv_symm.comp
        ((continuous_const_smul _).comp continuous_fst |>.prodMk continuous_snd).continuousOn
        fun y hy ↦ ?_)
    exact (chartMoebius_smul_ne_infty_iff x y.1).2 hy.1
  open_baseSet := (chartAt 𝕜 x).open_source
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

variable [NeZero (2 : 𝕜)]

/-- The second-jet trivialization at `x` lives over the source of the chart at `x`. -/
@[simp]
theorem pglSecondJetTrivialization_baseSet (x : OnePoint 𝕜) :
    (pglSecondJetTrivialization (𝕜 := 𝕜) x).baseSet = (chartAt 𝕜 x).source :=
  (rfl)

private theorem pglSecondJetTrivialization_apply_snd (x : OnePoint 𝕜) (g : PGL(2, 𝕜)) :
    (pglSecondJetTrivialization x g).2 = (pglSecondJetEquiv (chartMoebius x * g)).2 :=
  (rfl)

omit [NeZero (2 : 𝕜)] in
/-- Read in the chart `chartAt 𝕜 x`, the local expression of `g` at `0` is
`z ↦ chartAt 𝕜 x (g • z)`, when `g • 0` lies in the source of that chart. -/
private theorem writtenInExtChartAt_chartMoebius_mul_smul {x : OnePoint 𝕜} {g : PGL(2, 𝕜)}
    (hg : g • ((0 : 𝕜) : OnePoint 𝕜) ∈ (chartAt 𝕜 x).source) :
    writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      (fun y ↦ (chartMoebius x * g) • y) = fun z : 𝕜 ↦ chartAt 𝕜 x (g • (z : OnePoint 𝕜)) := by
  rw [writtenInExtChartAt_coe_of_ne_infty (by
    rwa [mul_smul, chartMoebius_smul_ne_infty_iff])]
  funext z
  rw [mul_smul, affineChart_chartMoebius_smul]

/-- **The first fibre coordinate of a second-jet trivialization is a derivative**: it is the
derivative at `0` of `g`, read in the affine chart at `0` and the chart at `x`. -/
theorem val_pglSecondJetTrivialization_apply_snd_fst {x : OnePoint 𝕜} {g : PGL(2, 𝕜)}
    (hg : g • ((0 : 𝕜) : OnePoint 𝕜) ∈ (chartAt 𝕜 x).source) :
    ((pglSecondJetTrivialization x g).2.1 : 𝕜) =
      deriv (fun z : 𝕜 ↦ chartAt 𝕜 x (g • (z : OnePoint 𝕜))) 0 := by
  rw [pglSecondJetTrivialization_apply_snd, pglSecondJetEquiv_apply, Units.val_mk0,
    writtenInExtChartAt_chartMoebius_mul_smul hg]

/-- **The second fibre coordinate of a second-jet trivialization is a second derivative**: it is
the second derivative at `0` of `g`, read in the affine chart at `0` and the chart at `x`. -/
theorem pglSecondJetTrivialization_apply_snd_snd {x : OnePoint 𝕜} {g : PGL(2, 𝕜)}
    (hg : g • ((0 : 𝕜) : OnePoint 𝕜) ∈ (chartAt 𝕜 x).source) :
    (pglSecondJetTrivialization x g).2.2 =
      iteratedDeriv 2 (fun z : 𝕜 ↦ chartAt 𝕜 x (g • (z : OnePoint 𝕜))) 0 := by
  rw [pglSecondJetTrivialization_apply_snd, pglSecondJetEquiv_apply]
  dsimp only
  rw [writtenInExtChartAt_chartMoebius_mul_smul hg]

/-- Read in the chart at `g • 0` itself, the second-jet trivialization of `g` is its second-jet
coordinates. -/
@[simp]
theorem pglSecondJetTrivialization_smul_zero (g : PGL(2, 𝕜)) :
    pglSecondJetTrivialization (g • ((0 : 𝕜) : OnePoint 𝕜)) g = pglSecondJetEquiv g := by
  have hg := mem_chart_source 𝕜 (g • ((0 : 𝕜) : OnePoint 𝕜))
  have hw : writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜) (fun y ↦ g • y) =
      fun z : 𝕜 ↦ chartAt 𝕜 (g • ((0 : 𝕜) : OnePoint 𝕜)) (g • (z : OnePoint 𝕜)) := by
    funext z
    simp [writtenInExtChartAt]
  refine Prod.ext (by rw [pglSecondJetEquiv_apply]; rfl) (Prod.ext (Units.ext ?_) ?_)
  · rw [val_pglSecondJetTrivialization_apply_snd_fst hg, pglSecondJetEquiv_apply, Units.val_mk0,
      hw]
  · rw [pglSecondJetTrivialization_apply_snd_snd hg, pglSecondJetEquiv_apply]
    dsimp only
    rw [hw]

/-- **Change of the target chart, first derivative.** When `g • 0 = p` is finite and nonzero,
the derivative of `g` at `0` read in the inverted chart at `∞` is `-v / p ^ 2`, where `v` is its
derivative read in the affine chart. -/
theorem val_pglSecondJetTrivialization_infty_apply_snd_fst {g : PGL(2, 𝕜)} {p : 𝕜} (hp0 : p ≠ 0)
    (hp : g • ((0 : 𝕜) : OnePoint 𝕜) = p) :
    ((pglSecondJetTrivialization ∞ g).2.1 : 𝕜) = -((pglSecondJetEquiv g).2.1 : 𝕜) / p ^ 2 := by
  rw [val_pglSecondJetTrivialization_apply_snd_fst (by simpa [hp] using hp0), chartAt_infty,
    deriv_invChart_pgl_smul_coe hp0 hp, pglSecondJetEquiv_apply, Units.val_mk0]

/-- **Change of the target chart, second derivative.** When `g • 0 = p` is finite and nonzero,
the second derivative of `g` at `0` read in the inverted chart at `∞` is
`2 v ^ 2 / p ^ 3 - w / p ^ 2`, where `v` and `w` are its first and second derivatives read in the
affine chart. -/
theorem pglSecondJetTrivialization_infty_apply_snd_snd {g : PGL(2, 𝕜)} {p : 𝕜} (hp0 : p ≠ 0)
    (hp : g • ((0 : 𝕜) : OnePoint 𝕜) = p) :
    (pglSecondJetTrivialization ∞ g).2.2 =
      2 * ((pglSecondJetEquiv g).2.1 : 𝕜) ^ 2 / p ^ 3 - (pglSecondJetEquiv g).2.2 / p ^ 2 := by
  rw [pglSecondJetTrivialization_apply_snd_snd (by simpa [hp] using hp0), chartAt_infty,
    iteratedDeriv_two_invChart_pgl_smul_coe hp0 hp, pglSecondJetEquiv_apply, Units.val_mk0]

end OnePoint
