/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.RegularPoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation.StdComplexLine

/-!
# The cylindrical coordinate Floer equation: zeros of `∂ₛu` and competitors on slices

Let `F` be a normed space, `J : ℝ × F → (F →L[ℝ] F)` a time-dependent field of endomorphisms and
`X : ℝ × F → F` a time-dependent vector field. This file studies solutions `u : ℝ × ℝ → F` of the
cylindrical coordinate Floer equation

`∂ₜu - X(t, u) = J(t, u) ∂ₛu`,

which is what the Floer equation `∂ₛu + J_t(u)(∂ₜu - X_{H_t}(u)) = 0` of a cylinder in a manifold
becomes in a chart, with `J` and the Hamiltonian vector field read in the chart. Its data depend on
`t` and on the point of `F`, but not on `s`. For a constant symplectic form these are the
statements on `TauCeti.SymplecticForm.floerOperator` used for the regular points of Floer, Hofer
and Salamon in `TauCeti.Geometry.Symplectic.Floer.Transversality.RegularPoint`; here the data are
arbitrary `C¹` fields, as in a chart of the atlas of a manifold.

* **The zeros of `∂ₛu`.** Differentiating the equation along `s`, where the data are invariant, the
  derivative `ξ = ∂ₛu` of a `C²` solution satisfies

  `∂ₛξ + J(t, u) ∂ₜξ = J(t, u) (dX(t, u)(0, ξ)) + J(t, u) (dJ(t, u)(0, ξ) ξ)`

  (`TauCeti.Floer.fderiv_fderiv_stdComplexLineReal_add_of_fderiv_stdComplexLineImag_sub`), so that
  `‖∂ₛξ + J(t, u) ∂ₜξ‖ ≤ M ‖ξ‖` near every point
  (`TauCeti.Floer.exists_eventually_norm_fderiv_fderiv_stdComplexLineReal_add_le`). By unique
  continuation for this Cauchy–Riemann inequality, on a connected open set the zeros of `∂ₛu` are
  isolated unless `∂ₛu` vanishes identically
  (`Floer.setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub`).
* **Competitors on slices.** If `u(φ(w), w.2) = u(w)` near `z` for a function `φ` continuous at
  `z`, with `∂ₛu(φ(z), z.2) ≠ 0`, then `φ` has derivative `(s, t) ↦ s` at `z`
  (`TauCeti.Floer.hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub`): the equations at `z` and at
  `(φ(z), z.2)` have the same data, since `u` takes the same value at the same time there, and
  `∂ₛu` and `J ∂ₛu` are linearly independent.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. **80** (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.3 (unique continuation).
-/

public section

open Filter Set Topology

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {J : ℝ × F → F →L[ℝ] F} {X : ℝ × F → F} {u : ℝ × ℝ → F} {Ω : Set (ℝ × ℝ)}

/-- **The derivative `∂ₛu` of a solution of the cylindrical coordinate Floer equation solves its
linearization.** Let `u` be `C²` at `z` and solve `∂ₜu - X(t, u) = J(t, u) ∂ₛu` near `z`, with `J`
and `X` differentiable at `(z.2, u z)` and `J(z.2, u z)² = -1`. Then `ξ = ∂ₛu` satisfies
`∂ₛξ + J ∂ₜξ = J (dX(0, ξ)) + J (dJ(0, ξ) ξ)` at `z`, the data and their derivatives being taken at
`(z.2, u z)`. -/
theorem fderiv_fderiv_stdComplexLineReal_add_of_fderiv_stdComplexLineImag_sub {z : ℝ × ℝ}
    (hJ : DifferentiableAt ℝ J (z.2, u z)) (hX : DifferentiableAt ℝ X (z.2, u z))
    (hJJ : J (z.2, u z) ∘L J (z.2, u z) = -ContinuousLinearMap.id ℝ F) (hu : ContDiffAt ℝ 2 u z)
    (hF : ∀ᶠ w in 𝓝 z, fderiv ℝ u w stdComplexLineImag - X (w.2, u w) =
      J (w.2, u w) (fderiv ℝ u w stdComplexLineReal)) :
    fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z stdComplexLineReal +
        J (z.2, u z) (fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z stdComplexLineImag) =
      J (z.2, u z) (fderiv ℝ X (z.2, u z) (0, fderiv ℝ u z stdComplexLineReal)) +
        J (z.2, u z) (fderiv ℝ J (z.2, u z) (0, fderiv ℝ u z stdComplexLineReal)
          (fderiv ℝ u z stdComplexLineReal)) := by
  set D2 := fderiv ℝ (fderiv ℝ u) z
  have hdu : HasFDerivAt (fderiv ℝ u) D2 z :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hu1 : HasFDerivAt u (fderiv ℝ u z) z :=
    (hu.differentiableAt (by norm_num)).hasFDerivAt
  -- The derivatives of `ξ = ∂ₛu` and of `∂ₜu`, read off the second derivative of `u`.
  have hξ := hdu.clm_apply (hasFDerivAt_const stdComplexLineReal z)
  have hη := hdu.clm_apply (hasFDerivAt_const stdComplexLineImag z)
  have hξ' (v : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z v = D2 v stdComplexLineReal := by
    simp [hξ.fderiv]
  have hsymm : D2 stdComplexLineReal stdComplexLineImag =
      D2 stdComplexLineImag stdComplexLineReal :=
    hu.isSymmSndFDerivAt (by simp) _ _
  -- Differentiate the equation `∂ₜu - X(Φ) - J(Φ) ξ = 0` along the graph `Φ(w) = (w.2, u w)`.
  have hΦ : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.2, u w))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ u z)) z :=
    hasFDerivAt_snd.prodMk hu1
  have hXΦ := hX.hasFDerivAt.comp z hΦ
  have hJξ := (hJ.hasFDerivAt.comp z hΦ).clm_apply hξ
  have hG := (hη.sub hXΦ).sub hJξ
  have h0 : HasFDerivAt (fun w ↦ fderiv ℝ u w stdComplexLineImag - X (w.2, u w) -
      J (w.2, u w) (fderiv ℝ u w stdComplexLineReal)) (0 : ℝ × ℝ →L[ℝ] F) z :=
    (hasFDerivAt_const (0 : F) z).congr_of_eventuallyEq
      (hF.mono fun w hw ↦ by simp only [hw, sub_self])
  have hkey := congr($(hG.unique h0) stdComplexLineReal)
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', stdComplexLineReal_snd,
    Function.comp_apply] at hkey
  -- With `A = J(Φ z)`, the identity reads `∂ₜξ - p - (A ∂ₛξ + q) = 0`; apply `A` and use `A² = -1`.
  set A := J (z.2, u z)
  have hA (w : F) : A (A w) = -w := by simpa using congr($hJJ w)
  rw [hξ', hξ', ← hsymm]
  have h' := congr(A $hkey)
  simp only [map_sub, map_add, hA, map_zero] at h'
  rw [← sub_eq_zero, ← h']
  abel

/-- **`∂ₛu` obeys a Cauchy–Riemann inequality.** Let `u` be `C²` on an open set `Ω` and solve the
cylindrical coordinate Floer equation `∂ₜu - X(t, u) = J(t, u) ∂ₛu` there, with `J` and `X` of class
`C¹` near the graph `{(z.2, u z)}` and `J(z.2, u z)² = -1` on `Ω`. Near every point of `Ω`, the
derivative `ξ = ∂ₛu` satisfies `‖∂ₛξ + J(t, u) ∂ₜξ‖ ≤ M ‖ξ‖` for some constant `M`. -/
theorem exists_eventually_norm_fderiv_fderiv_stdComplexLineReal_add_le (hΩ : IsOpen Ω)
    (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 1 J (z.2, u z)) (hX : ∀ z ∈ Ω, ContDiffAt ℝ 1 X (z.2, u z))
    (hJJ : ∀ z ∈ Ω, J (z.2, u z) ∘L J (z.2, u z) = -ContinuousLinearMap.id ℝ F)
    (hu : ContDiffOn ℝ 2 u Ω)
    (hF : ∀ z ∈ Ω, fderiv ℝ u z stdComplexLineImag - X (z.2, u z) =
      J (z.2, u z) (fderiv ℝ u z stdComplexLineReal)) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Ω) :
    ∃ M, ∀ᶠ z in 𝓝 z₀,
      ‖fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z stdComplexLineReal +
          J (z.2, u z) (fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z stdComplexLineImag)‖ ≤
        M * ‖fderiv ℝ u z stdComplexLineReal‖ := by
  have hΩz₀ := hΩ.mem_nhds hz₀
  have huc : ContinuousAt u z₀ := hu.continuousOn.continuousAt hΩz₀
  have hΦ : ContinuousAt (fun w : ℝ × ℝ ↦ (w.2, u w)) z₀ := continuousAt_snd.prodMk huc
  -- The structure, the derivatives of the data along the graph and `ξ` are bounded near `z₀`.
  have hJc : ContinuousAt (fun w : ℝ × ℝ ↦ J (w.2, u w)) z₀ :=
    ContinuousAt.comp (g := J) (hJ z₀ hz₀).continuousAt hΦ
  have hdJ : ContinuousAt (fun w : ℝ × ℝ ↦ ‖fderiv ℝ J (w.2, u w)‖) z₀ :=
    ContinuousAt.comp (g := fun p ↦ ‖fderiv ℝ J p‖)
      ((hJ z₀ hz₀).fderiv_right (m := 0) (by norm_num)).continuousAt.norm hΦ
  have hdX : ContinuousAt (fun w : ℝ × ℝ ↦ fderiv ℝ X (w.2, u w)) z₀ :=
    ContinuousAt.comp (g := fderiv ℝ X)
      ((hX z₀ hz₀).fderiv_right (m := 0) (by norm_num)).continuousAt hΦ
  have hξ : ContinuousAt (fun w ↦ fderiv ℝ u w stdComplexLineReal) z₀ :=
    (((hu.contDiffAt hΩz₀).fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply
      continuousAt_const
  set cJ := ‖J (z₀.2, u z₀)‖ + 1
  set cX := ‖fderiv ℝ X (z₀.2, u z₀)‖ + 1
  set cdJ := ‖fderiv ℝ J (z₀.2, u z₀)‖ + 1
  set cξ := ‖fderiv ℝ u z₀ stdComplexLineReal‖ + 1
  refine ⟨cJ * cX + cJ * (cdJ * cξ), ?_⟩
  filter_upwards [hΩz₀, hJc.norm.eventually (gt_mem_nhds (lt_add_one _)),
    hdJ.eventually (gt_mem_nhds (lt_add_one _)),
    hdX.norm.eventually (gt_mem_nhds (lt_add_one _)),
    hξ.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz hJz hdJz hdXz hξz
  set ξ := fderiv ℝ u z stdComplexLineReal
  have hJd : DifferentiableAt ℝ J (z.2, u z) :=
    (hJ z hz).differentiableAt one_ne_zero
  have hXd : DifferentiableAt ℝ X (z.2, u z) :=
    (hX z hz).differentiableAt one_ne_zero
  rw [fderiv_fderiv_stdComplexLineReal_add_of_fderiv_stdComplexLineImag_sub hJd hXd (hJJ z hz)
    (hu.contDiffAt (hΩ.mem_nhds hz)) (eventually_of_mem (hΩ.mem_nhds hz) hF)]
  -- The vector `(0, ξ)` has the norm of `ξ`.
  have h0ξ : ‖((0 : ℝ), ξ)‖ = ‖ξ‖ := by simp [Prod.norm_def]
  calc _ ≤ ‖J (z.2, u z)‖ * (‖fderiv ℝ X (z.2, u z)‖ * ‖ξ‖) +
          ‖J (z.2, u z)‖ * (‖fderiv ℝ J (z.2, u z)‖ * ‖ξ‖ * ‖ξ‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
          ((ContinuousLinearMap.le_opNorm _ _).trans ?_))
        · gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [h0ξ])
        · gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [h0ξ])
    _ ≤ cJ * (cX * ‖ξ‖) + cJ * (cdJ * cξ * ‖ξ‖) := by
        gcongr
    _ = (cJ * cX + cJ * (cdJ * cξ)) * ‖ξ‖ := by ring

variable [FiniteDimensional ℝ F]

/-- **The zeros of `∂ₛu` are isolated.** Let `u` be `C²` on a connected open set `Ω` and solve the
cylindrical coordinate Floer equation `∂ₜu - X(t, u) = J(t, u) ∂ₛu` there, with `J` and `X` of class
`C¹` near the graph `{(z.2, u z)}` and `J(z.2, u z)² = -1` on `Ω`. If `∂ₛu` does not vanish
identically on `Ω`, its zeros form a discrete subset of `Ω`. -/
theorem setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 1 J (z.2, u z))
    (hX : ∀ z ∈ Ω, ContDiffAt ℝ 1 X (z.2, u z))
    (hJJ : ∀ z ∈ Ω, J (z.2, u z) ∘L J (z.2, u z) = -ContinuousLinearMap.id ℝ F)
    (hu : ContDiffOn ℝ 2 u Ω)
    (hF : ∀ z ∈ Ω, fderiv ℝ u z stdComplexLineImag - X (z.2, u z) =
      J (z.2, u z) (fderiv ℝ u z stdComplexLineReal))
    (hne : ∃ z ∈ Ω, fderiv ℝ u z stdComplexLineReal ≠ 0) :
    {z | fderiv ℝ u z stdComplexLineReal ≠ 0} ∈ codiscreteWithin Ω := by
  have hJΩ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ J (z.2, u z)) Ω := fun z hz ↦
    ((hJ z hz).comp z (contDiffAt_snd.prodMk
      ((hu.contDiffAt (hΩ.mem_nhds hz)).of_le one_le_two))).contDiffWithinAt
  have hξ : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z stdComplexLineReal) Ω :=
    (hu.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  exact setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn_of_norm_fderiv_le hΩ hΩc hJΩ hJJ hξ
    (fun z hz _ ↦ exists_eventually_norm_fderiv_fderiv_stdComplexLineReal_add_le hΩ hJ hX hJJ hu
      hF hz) hne

/-- **A competitor on the slices of a solution is a translate to first order.** Let `u` solve the
cylindrical coordinate Floer equation `∂ₜu - X(t, u) = J(t, u) ∂ₛu` at `z` and at `(φ(z), z.2)`,
with `J(z.2, u z)² = -1`. Suppose that `φ` is continuous at `z`, that `u(φ(w), w.2) = u(w)` for all
`w` near `z`, and that `∂ₛu(φ(z), z.2) ≠ 0`. Then `φ` is differentiable at `z` with derivative
`(s, t) ↦ s`. -/
theorem hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub {φ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hJJ : J (z.2, u z) ∘L J (z.2, u z) = -ContinuousLinearMap.id ℝ F)
    (huz : DifferentiableAt ℝ u z) (huφ : DifferentiableAt ℝ u (φ z, z.2))
    (hFz : fderiv ℝ u z stdComplexLineImag - X (z.2, u z) =
      J (z.2, u z) (fderiv ℝ u z stdComplexLineReal))
    (hFφ : fderiv ℝ u (φ z, z.2) stdComplexLineImag - X (z.2, u (φ z, z.2)) =
      J (z.2, u (φ z, z.2)) (fderiv ℝ u (φ z, z.2) stdComplexLineReal))
    (hφ : ContinuousAt φ z) (heq : ∀ᶠ w in 𝓝 z, u (φ w, w.2) = u w)
    (hd : fderiv ℝ u (φ z, z.2) stdComplexLineReal ≠ 0) :
    HasFDerivAt φ (ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
  obtain ⟨φ', hφ', hL⟩ := exists_hasFDerivAt_of_eventually_slice_eq huz huφ hφ heq hd
  set L := fderiv ℝ u (φ z, z.2)
  set a := L stdComplexLineReal
  set l := φ' stdComplexLineReal
  set m := φ' stdComplexLineImag
  -- The chain rule gives `∂ₛu(z) = l a` and `∂ₜu(z) = m a + ∂ₜu(φ z, z.2)`.
  have hb : fderiv ℝ u z stdComplexLineReal = l • a := by
    rw [← hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ← map_smul]
    congr 1
    simp [l, stdComplexLineReal_eq]
  have hc : fderiv ℝ u z stdComplexLineImag = m • a + L stdComplexLineImag := by
    rw [← hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ← map_smul,
      ← map_add]
    congr 1
    ext <;> simp [m, stdComplexLineReal_eq, stdComplexLineImag_eq]
  -- Subtracting the equations at `z` and at `(φ z, z.2)`, where the data agree, gives
  -- `m a - (l - 1) J a = 0`. As `a ≠ 0` and `J² = -1`, `a` and `J a` are independent.
  let Jc : AlmostComplexStructure F :=
    ⟨(J (z.2, u z) : F →ₗ[ℝ] F), LinearMap.ext fun v ↦ by simpa using congr($hJJ v)⟩
  have hJc (v : F) : Jc v = J (z.2, u z) v := rfl
  have hkey : m • a + (1 - l) • Jc a = 0 := by
    rw [heq.self_of_nhds] at hFφ
    have h := congr($hFz - $hFφ)
    rw [hb, hc, ← map_sub] at h
    rw [hJc, ← map_smul (J (z.2, u z)) (1 - l) a]
    calc m • a + J (z.2, u z) ((1 - l) • a)
        = m • a + L stdComplexLineImag - X (z.2, u z) - (L stdComplexLineImag - X (z.2, u z)) -
            J (z.2, u z) (l • a - a) := by
          rw [show (1 - l) • a = -(l • a - a) by module, map_neg]
          abel
      _ = 0 := by rw [h, sub_self]
  obtain ⟨hm, hl⟩ := LinearIndependent.pair_iff.1 (Jc.linearIndependent_pair hd) _ _ hkey
  -- Hence `φ'` sends `(1, 0)` to `1` and `(0, 1)` to `0`.
  convert hφ' using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = v.1 • stdComplexLineReal + v.2 • stdComplexLineImag := by
    ext <;> simp [stdComplexLineReal_eq, stdComplexLineImag_eq]
  have hl' : φ' stdComplexLineReal = 1 := (sub_eq_zero.1 hl).symm
  have hm' : φ' stdComplexLineImag = 0 := hm
  rw [hv]
  simp only [map_add, map_smul, hl', hm']
  simp [stdComplexLineReal_eq, stdComplexLineImag_eq]

end TauCeti.Floer
