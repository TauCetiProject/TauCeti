/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MappingTorus.Isotopy
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.Motion
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Interval.Basic

/-!
# Fibre forms of mapping tori along a Hamiltonian isotopy of the monodromy

Let `φ, ψ : M ≃ₘ⟮I, I⟯ M` preserve a two-form `σ`, and let `Φ` be a Hamiltonian diffeotopy of
`(M, σ)` (`TauCeti.Diffeotopy.IsHamiltonian`) with `ψ ∘ Φ₁ = φ`. It induces a diffeomorphism
`G : Y_φ ≃ Y_ψ`, `[t, x] ↦ [t, g_t x]`, of the mapping tori over the circle
(`TauCeti.SmoothMappingTorus.congrDiffeotopy`), built from the equivariant family
`g_t = ψ ^ (-⌊t⌋) ∘ Φ_(c (t - ⌊t⌋)) ∘ φ ^ ⌊t⌋`, where `c` is the collared smooth transition
`TauCeti.collaredSmoothTransitionUnit`. The two-form `G^* σ_v` restricts to `σ` on every fibre of
`Y_φ`, like the fiber form `σ_v` of `σ` on `Y_φ`, but in general differs from it by terms
containing `dt`. This file shows that the difference is exact
(`TauCeti.SmoothMappingTorus.mpullback_congrDiffeotopy_fiberForm_sub_mem_exactForms`).

**On the cover `ℝ × M`.** Let `F` be a Hamiltonian of `Φ`, read along its motion. On the strip
`(k - 1/4, k + 1) × M` the family is `g_t = ψ ^ (-k) ∘ Φ_(c (t - k)) ∘ φ ^ k`
(`TauCeti.SmoothMappingTorus.diffeotopyFamily_eq_of_mem_Ioo`), the motion of `Φ` read through
`(t, x) ↦ (φ ^ k x, c (t - k))`. Since `ψ` and `φ` preserve `σ`, the pullback of `σ` along the
motion (`TauCeti.Diffeotopy.HasHamiltonian.eval₂_mpullback_cylinderMap`) shows that
`(t, x) ↦ g_t x` pulls `σ` back to `pr₂^* σ + dt ∧ dh` for the lifted Hamiltonian

`h (t, x) = c'(t - ⌊t⌋) F (φ ^ ⌊t⌋ x, c (t - ⌊t⌋))`,

which is smooth because `c'` vanishes near the integers.

**On `Y_φ`.** The function `h` is invariant under the deck transformations
`(t, x) ↦ (t + j, φ ^ (-j) x)`, and so is `dt`, so the one-form `h dt` descends to `Y_φ`. There
`G^* σ_v - σ_v = dt ∧ dh = d(-h dt)`. For the symplectic suspensions of `φ` and `ψ` this means that
a Hamiltonian perturbation of the monodromy moves the suspension form within its de Rham class
(`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_sub_suspensionIsotopyForm_mem_exactForms`).

## Main results

* `TauCeti.SmoothMappingTorus.mpullback_congrDiffeotopy_fiberForm_sub_mem_exactForms`: along a
  Hamiltonian isotopy of the monodromy, `G^* σ_v - σ_v` is exact.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Sections 6.3 (symplectic mapping tori) and 10.2 (Hamiltonian isotopies
  and the flux).
-/

public section

noncomputable section

open Function Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {φ ψ : M ≃ₘ⟮I, I⟯ M} {F : M × unitInterval → ℝ}

/-! ### The lifted Hamiltonian on `ℝ × M` -/

/-- The speed `c'(s)` of the collared smooth transition `c`, read in `ℝ`. -/
private def transitionSpeed (s : ℝ) : ℝ :=
  deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) s

/-- The speed of the collared smooth transition vanishes below `1 / 4`, where it is constant. -/
private theorem transitionSpeed_eq_zero_of_lt {s : ℝ} (hs : s < 1 / 4) : transitionSpeed s = 0 := by
  have h : (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) =ᶠ[𝓝 s] fun _ ↦ 0 :=
    eventually_of_mem (Iio_mem_nhds hs) fun r hr ↦ by
      dsimp only
      rw [collaredSmoothTransitionUnit_eq_zero_of_le (le_of_lt hr), Set.Icc.coe_zero]
  rw [transitionSpeed, h.deriv_eq, deriv_const]

/-- The speed of the collared smooth transition vanishes above `3 / 4`, where it is constant. -/
private theorem transitionSpeed_eq_zero_of_gt {s : ℝ} (hs : 3 / 4 < s) : transitionSpeed s = 0 := by
  have h : (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) =ᶠ[𝓝 s] fun _ ↦ 1 :=
    eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦ by
      dsimp only
      rw [collaredSmoothTransitionUnit_eq_one_of_ge (le_of_lt hr), Set.Icc.coe_one]
  rw [transitionSpeed, h.deriv_eq, deriv_const]

/-- The speed of the collared smooth transition is smooth. -/
private theorem contDiff_transitionSpeed : ContDiff ℝ ∞ transitionSpeed :=
  (contDiff_infty_iff_deriv.1 contDiff_coe_collaredSmoothTransitionUnit).2

variable (φ F) in
/-- The Hamiltonian of the family `g_t = ψ ^ (-⌊t⌋) ∘ Φ_(c (t - ⌊t⌋)) ∘ φ ^ ⌊t⌋` built from a
diffeotopy `Φ` with Hamiltonian `F`, read along the family on `ℝ × M`:
`(t, x) ↦ c'(t - ⌊t⌋) F (φ ^ ⌊t⌋ x, c (t - ⌊t⌋))`. -/
private def liftedHamiltonian (p : ℝ × M) : ℝ :=
  transitionSpeed (Int.fract p.1) *
    F ((φ ^ ⌊p.1⌋) p.2, collaredSmoothTransitionUnit (Int.fract p.1))

/-- Near the integer time `k`, on `(k - 1/4, k + 1)`, the lifted Hamiltonian is
`c'(t - k) F (φ ^ k x, c (t - k))`: on `(k - 1/4, k)` both expressions vanish. -/
private theorem liftedHamiltonian_eq_of_mem_Ioo (k : ℤ) {p : ℝ × M}
    (hp : p.1 ∈ Ioo ((k : ℝ) - 1 / 4) (k + 1)) :
    liftedHamiltonian φ F p =
      transitionSpeed (p.1 - k) * F ((φ ^ k) p.2, collaredSmoothTransitionUnit (p.1 - k)) := by
  rcases lt_or_ge p.1 k with hk | hk
  · have hfl : ⌊p.1⌋ = k - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [hp.1], by push_cast; linarith⟩
    rw [liftedHamiltonian, transitionSpeed_eq_zero_of_gt (by
        rw [← Int.self_sub_floor, hfl]; push_cast; linarith [hp.1]),
      transitionSpeed_eq_zero_of_lt (by linarith), zero_mul, zero_mul]
  · have hfl : ⌊p.1⌋ = k := Int.floor_eq_iff.2 ⟨hk, hp.2⟩
    rw [liftedHamiltonian, ← Int.self_sub_floor, hfl]

/-- The strip `(⌊t⌋ - 1/4, ⌊t⌋ + 1) × M`, on which the local formulas for the family hold, is a
neighbourhood of `(t, x)`. -/
private theorem strip_mem_nhds (p : ℝ × M) :
    Ioo ((⌊p.1⌋ : ℝ) - 1 / 4) (⌊p.1⌋ + 1) ×ˢ (univ : Set M) ∈ 𝓝 p :=
  prod_mem_nhds (Ioo_mem_nhds (by linarith [Int.floor_le p.1]) (Int.lt_floor_add_one p.1)) univ_mem

/-- The lifted Hamiltonian is smooth. -/
private theorem contMDiff_liftedHamiltonian (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (liftedHamiltonian φ F) := by
  intro p
  set k := ⌊p.1⌋
  have hsub : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun q : ℝ × M ↦ q.1 - k :=
    (contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst
  have hG : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun q : ℝ × M ↦
      transitionSpeed (q.1 - k) * F ((φ ^ k) q.2, collaredSmoothTransitionUnit (q.1 - k)) :=
    (contDiff_transitionSpeed.contMDiff.comp hsub).mul <| hF.comp <|
      ((φ ^ k).contMDiff.comp contMDiff_snd).prodMk
        ((contMDiff_collaredSmoothTransitionUnit le_rfl).comp hsub)
  have hmem := strip_mem_nhds p
  exact (hG p).congr_of_eventuallyEq <| eventually_of_mem hmem fun q hq ↦
    liftedHamiltonian_eq_of_mem_Ioo k hq.1

/-- The lifted Hamiltonian is invariant under the deck transformations
`(t, x) ↦ (t + j, φ ^ (-j) x)`. -/
private theorem liftedHamiltonian_add_intCast (j : ℤ) (t : ℝ) (x : M) :
    liftedHamiltonian φ F (t + j, (φ ^ (-j)) x) = liftedHamiltonian φ F (t, x) := by
  simp only [liftedHamiltonian, Int.fract_add_intCast, Int.floor_add_intCast]
  rw [zpow_add, Diffeomorph.mul_apply, ← Diffeomorph.mul_apply (φ ^ j), ← zpow_add,
    add_neg_cancel, zpow_zero, Diffeomorph.one_apply]

/-! ### The family read in the coordinates of the cylinder -/

variable (φ) in
/-- Near the integer time `k`, the map `(t, x) ↦ (φ ^ k x, c (t - k))` to the cylinder
`M × [0, 1]`, along which the family `g_t` is read as the motion of the diffeotopy. -/
private def stripCoord (k : ℤ) (q : ℝ × M) : M × unitInterval :=
  ((φ ^ k) q.2, collaredSmoothTransitionUnit (q.1 - k))

private theorem contMDiff_stripCoord (k : ℤ) :
    ContMDiff (𝓘(ℝ).prod I) (I.prod (𝓡∂ 1)) ∞ (stripCoord φ k) :=
  ((φ ^ k).contMDiff.comp contMDiff_snd).prodMk
    ((contMDiff_collaredSmoothTransitionUnit le_rfl).comp
      ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst))

/-- The derivative of `(t, x) ↦ (φ ^ k x, c (t - k))` on a tangent vector `w`: its spatial part is
`dφ ^ k` of the spatial part of `w`, and its time part, read in `ℝ`, is `c'(t - k)` times the time
part of `w`. -/
private theorem mfderiv_stripCoord (k : ℤ) (p : ℝ × M) (w : TangentSpace (𝓘(ℝ).prod I) p) :
    (mfderiv (𝓘(ℝ).prod I) (I.prod (𝓡∂ 1)) (stripCoord φ k) p w).1 =
        mfderiv I I (φ ^ k) p.2 w.2 ∧
      mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) (stripCoord φ k p).2
          (mfderiv (𝓘(ℝ).prod I) (I.prod (𝓡∂ 1)) (stripCoord φ k) p w).2 =
        transitionSpeed (p.1 - k) * w.1 := by
  have hφk : MDifferentiableAt (𝓘(ℝ).prod I) I (fun q : ℝ × M ↦ (φ ^ k) q.2) p :=
    ((φ ^ k).contMDiff.comp contMDiff_snd).mdifferentiableAt (by simp)
  have hsub : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) (fun q : ℝ × M ↦ q.1 - k) p :=
    (((contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun s : ℝ ↦ s - k).contMDiff).comp
      contMDiff_fst).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓘(ℝ).prod I) (𝓡∂ 1)
      (fun q : ℝ × M ↦ collaredSmoothTransitionUnit (q.1 - k)) p :=
    ((contMDiff_collaredSmoothTransitionUnit le_rfl).mdifferentiableAt (by simp)).comp p hsub
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ)
      (collaredSmoothTransitionUnit (p.1 - k)) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  rw [show stripCoord φ k = fun q ↦ ((φ ^ k) q.2, collaredSmoothTransitionUnit (q.1 - k)) from rfl,
    mfderiv_prodMk hφk hc]
  -- The derivative of the pair is the pair of the derivatives, componentwise.
  refine ⟨?_, ?_⟩
  · change mfderiv (𝓘(ℝ).prod I) I (fun q : ℝ × M ↦ (φ ^ k) q.2) p w = _
    rw [show (fun q : ℝ × M ↦ (φ ^ k) q.2) = (φ ^ k) ∘ Prod.snd from rfl, mfderiv_comp_snd]
    rfl
  · change mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ)
      (collaredSmoothTransitionUnit (p.1 - k)) (mfderiv (𝓘(ℝ).prod I) (𝓡∂ 1)
        (fun q : ℝ × M ↦ collaredSmoothTransitionUnit (q.1 - k)) p w) = _
    rw [← mvfderiv_comp_apply p hval hc,
      show (Subtype.val ∘ fun q : ℝ × M ↦ collaredSmoothTransitionUnit (q.1 - k)) =
        (fun s ↦ (collaredSmoothTransitionUnit (s - k) : ℝ)) ∘ Prod.fst from rfl,
      mvfderiv_comp_fst_apply, mvfderiv_eq_fderiv]
    -- `NormedSpace.fromTangentSpace` is the identity of `ℝ`.
    refine (fderiv_eq_smul_deriv (f := fun s ↦ (collaredSmoothTransitionUnit (s - k) : ℝ))
      (x := p.1) (w.1 : ℝ)).trans ?_
    rw [smul_eq_mul]
    exact (congrArg (w.1 * ·) (deriv_comp_sub_const
      (fun s : ℝ ↦ (collaredSmoothTransitionUnit s : ℝ)) (k : ℝ) p.1)).trans (mul_comm _ _)

/-- The derivative of the lifted Hamiltonian near the integer time `k`, where it is
`c'(t - k) F (φ ^ k x, c (t - k))`. -/
private theorem mvfderiv_transitionSpeed_mul (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) (k : ℤ)
    (p : ℝ × M) (u : TangentSpace (𝓘(ℝ).prod I) p) :
    mvfderiv (𝓘(ℝ).prod I) (fun q ↦ transitionSpeed (q.1 - k) * F (stripCoord φ k q)) p u =
      transitionSpeed (p.1 - k) * (mvfderiv (I.prod (𝓡∂ 1)) F (stripCoord φ k p)
          (mfderiv I I (φ ^ k) p.2 u.2, (0 : EuclideanSpace ℝ (Fin 1))) +
        transitionSpeed (p.1 - k) * u.1 * mvfderiv (I.prod (𝓡∂ 1)) F (stripCoord φ k p)
          ((0 : E), (1 : TangentSpace (𝓡∂ 1) (stripCoord φ k p).2))) +
      F (stripCoord φ k p) * (u.1 * deriv (fun s ↦ transitionSpeed (s - k)) p.1) := by
  have hB := (contMDiff_stripCoord (φ := φ) k).mdifferentiableAt (x := p) (by simp)
  have hFB : MDifferentiableAt (I.prod (𝓡∂ 1)) 𝓘(ℝ) F (stripCoord φ k p) :=
    hF.mdifferentiableAt (by simp)
  have hs : ContDiff ℝ ∞ fun s : ℝ ↦ transitionSpeed (s - k) :=
    contDiff_transitionSpeed.comp (contDiff_id.sub contDiff_const)
  have hsd : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) (fun q : ℝ × M ↦ transitionSpeed (q.1 - k)) p :=
    (hs.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)
  obtain ⟨h1, h2⟩ := mfderiv_stripCoord (φ := φ) k p u
  have hFBd : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) (fun q ↦ F (stripCoord φ k q)) p :=
    hFB.comp p hB
  rw [mvfderiv_fun_mul hsd hFBd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    show (fun q ↦ F (stripCoord φ k q)) = F ∘ stripCoord φ k from rfl,
    mvfderiv_comp_apply p hFB hB,
    (mvfderiv (I.prod (𝓡∂ 1)) F (stripCoord φ k p)).apply_eq_apply_add_smul_apply_one_Icc,
    h1, h2, smul_eq_mul,
    show (fun q : ℝ × M ↦ transitionSpeed (q.1 - k)) =
      (fun s : ℝ ↦ transitionSpeed (s - k)) ∘ Prod.fst from rfl,
    mvfderiv_comp_fst_apply, mvfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace` is the identity of `ℝ`.
  exact congrArg (_ + F (stripCoord φ k p) * ·)
    ((fderiv_eq_smul_deriv (f := fun s : ℝ ↦ transitionSpeed (s - k)) (x := p.1) (u.1 : ℝ)).trans
      (smul_eq_mul _ _))

/-! ### The pullback of `σ` along the family -/

variable [IsManifold I ∞ M] {Φ : Diffeotopy I ∞ M} {σ : SmoothForm I M ℝ 2}

/-- **The pullback of `σ` along the family, read on `ℝ × M`.** Let `ψ` and every `Φ_t` preserve
`σ`, let `F` be a Hamiltonian of `Φ` read along its motion, and let `g_t` be the family built from
`Φ` with `ψ ∘ Φ₁ = φ`. Then the pullback of `σ` along `(t, x) ↦ g_t x` evaluates on tangent vectors
`w = (a, v)` and `w' = (a', v')` of `ℝ × M` as `σ(v, v') + (a dh(w') - a' dh(w))`, where `h` is the
lifted Hamiltonian: the pullback is `pr₂^* σ + dt ∧ dh`. -/
private theorem eval₂_mpullback_diffeotopyFamily (hΦ : ψ * Φ.final = φ)
    (hφ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ)
    (hΦσ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) (hF : Φ.HasHamiltonian σ F)
    (p : ℝ × M) (w w' : TangentSpace (𝓘(ℝ).prod I) p) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (fun q : ℝ × M ↦ diffeotopyFamily φ ψ Φ q.1 q.2)
        (contMDiff_diffeotopyFamily hΦ le_rfl) σ) p w w' =
      SmoothBundleForm.eval₂ σ p.2 w.2 w'.2 +
        (w.1 * mvfderiv (𝓘(ℝ).prod I) (liftedHamiltonian φ F) p w' -
          w'.1 * mvfderiv (𝓘(ℝ).prod I) (liftedHamiltonian φ F) p w) := by
  set k := ⌊p.1⌋
  set B := stripCoord φ k
  have hB : ContMDiff (𝓘(ℝ).prod I) (I.prod (𝓡∂ 1)) ∞ B := contMDiff_stripCoord k
  have hA := (ψ ^ (-k)).contMDiff
  have hmem := strip_mem_nhds p
  -- Near `p` the family is `ψ ^ (-k) ∘ Φ ∘ B`, and the lifted Hamiltonian is `c'(t - k) F ∘ B`.
  have hΓ : (fun q : ℝ × M ↦ diffeotopyFamily φ ψ Φ q.1 q.2) =ᶠ[𝓝 p]
      (ψ ^ (-k)) ∘ Φ.cylinderMap ∘ B :=
    eventually_of_mem hmem fun q hq ↦ by
      dsimp only [comp_apply]
      rw [diffeotopyFamily_eq_of_mem_Ioo hΦ k hq.1, Diffeomorph.mul_apply, Diffeomorph.mul_apply,
        Diffeotopy.timeSlice_apply, Diffeotopy.cylinderMap_apply]
      rfl
  have hh : liftedHamiltonian φ F =ᶠ[𝓝 p] fun q ↦ transitionSpeed (q.1 - k) * F (B q) :=
    eventually_of_mem hmem fun q hq ↦ liftedHamiltonian_eq_of_mem_Ioo k hq.1
  -- So the pullback along the family is the pullback along `B` of the pullback along the motion.
  have hpull : SmoothBundleForm.eval₂ (SmoothForm.mpullback _
      (contMDiff_diffeotopyFamily hΦ le_rfl) σ) p w w' =
        SmoothBundleForm.eval₂ (SmoothForm.mpullback B hB
          (SmoothForm.mpullback Φ.cylinderMap Φ.contMDiff_cylinderMap σ)) p w w' := by
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback,
      hΓ.mpullback_eq, ← SmoothForm.coe_mpullback _ (hA.comp (Φ.contMDiff_cylinderMap.comp hB)),
      SmoothForm.mpullback_comp _ _ (Φ.contMDiff_cylinderMap.comp hB) hA, LinearMap.comp_apply,
      SmoothForm.mpullback_zpow_eq_self hψ, SmoothForm.mpullback_comp _ _ hB
        Φ.contMDiff_cylinderMap, LinearMap.comp_apply]
  obtain ⟨h1, h2⟩ := mfderiv_stripCoord (φ := φ) k p w
  obtain ⟨h1', h2'⟩ := mfderiv_stripCoord (φ := φ) k p w'
  have hσ : SmoothBundleForm.eval₂ σ (stripCoord φ k p).1 (mfderiv I I (φ ^ k) p.2 w.2)
      (mfderiv I I (φ ^ k) p.2 w'.2) = SmoothBundleForm.eval₂ σ p.2 w.2 w'.2 :=
    SmoothForm.eval₂_mfderiv_of_mem_diffeomorphStabilizer
      ((SmoothForm.diffeomorphStabilizer σ).zpow_mem (SmoothForm.mem_diffeomorphStabilizer.2 hφ) k)
      p.2 w.2 w'.2
  rw [hpull, SmoothForm.eval₂_mpullback, hF.eval₂_mpullback_cylinderMap hΦσ, h1, h1', h2, h2', hσ,
    hh.mvfderiv_eq, mvfderiv_transitionSpeed_mul hF.contMDiff,
    mvfderiv_transitionSpeed_mul hF.contMDiff]
  ring

/-! ### The primitive on the mapping torus -/

open Cover

variable [T2Space M] [LocallyCompactSpace M]

/-- On `ℝ × M`, the time form of `Y_φ` reads the real component of a tangent vector. -/
private theorem mpullback_uncurry_mk_timeForm_apply (p : ℝ × M)
    (w : TangentSpace (𝓘(ℝ).prod I) p) :
    (SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ)).val p ![w] =
      w.1 := by
  rw [SmoothForm.coe_mpullback, mpullback_apply_one]
  exact (timeForm_apply_mfderiv_uncurry_mk φ p.1 p.2 w).trans
    (congrArg Prod.fst (Manifold.tangentSpaceProdEquiv_apply p w))

variable (φ) in
/-- The one-form `h dt` on `ℝ × M`, for the lifted Hamiltonian `h` of `F`. -/
private def liftedPrimitive (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) :
    SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1 :=
  ⟨fun p ↦ liftedHamiltonian φ F p •
      (SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ)).val p,
    ((SmoothForm.isSmoothForm _).fun_smul (contMDiff_liftedHamiltonian hF)).mem_smoothBundleForms⟩

/-- The exterior derivative of `h dt` is `dh ∧ dt`. -/
private theorem eval₂_mextDerivₗ_liftedPrimitive (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F)
    (p : ℝ × M) (w w' : TangentSpace (𝓘(ℝ).prod I) p) :
    SmoothBundleForm.eval₂ (mextDerivₗ (𝓘(ℝ).prod I) 1 (liftedPrimitive φ hF)) p w w' =
      mvfderiv (𝓘(ℝ).prod I) (liftedHamiltonian φ F) p w * w'.1 -
        mvfderiv (𝓘(ℝ).prod I) (liftedHamiltonian φ F) p w' * w.1 := by
  set T := SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ)
  have hT : mextDeriv T.val = 0 :=
    (SmoothForm.isClosed_def _).1 ((isClosed_timeForm φ).mpullback _ _)
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
  refine (mextDeriv_fun_smul_apply ((contMDiff_liftedHamiltonian hF).mdifferentiableAt (by simp))
    (T.isSmoothForm.contMDiff.mdifferentiableAt (by simp)) w w').trans ?_
  rw [hT, mpullback_uncurry_mk_timeForm_apply, mpullback_uncurry_mk_timeForm_apply]
  simp

/-- The values of `h dt` on `ℝ × M`. -/
private theorem coe_liftedPrimitive (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) :
    (liftedPrimitive φ hF).val = fun p ↦ liftedHamiltonian φ F p •
      (SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ)).val p :=
  rfl

/-- The deck transformations `(t, x) ↦ (t + j, φ ^ (-j) x)` of `ℝ × M` preserve `h dt`. -/
private theorem mpullback_deck_liftedPrimitive (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) (j : ℤ)
    (hd : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ fun p : ℝ × M ↦ (p.1 + j, (φ ^ (-j)) p.2)) :
    SmoothForm.mpullback (fun p : ℝ × M ↦ (p.1 + j, (φ ^ (-j)) p.2)) hd (liftedPrimitive φ hF) =
      liftedPrimitive φ hF := by
  have hcomp : uncurry (mk φ) ∘ (fun p : ℝ × M ↦ (p.1 + j, (φ ^ (-j)) p.2)) = uncurry (mk φ) :=
    funext fun p ↦ by
      rw [comp_apply, uncurry_apply_pair, mk_add_intCast, ← Diffeomorph.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero, Diffeomorph.one_apply]
      rfl
  have hT : SmoothForm.mpullback _ hd
      (SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ)) =
        SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ) := by
    rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    simp only [hcomp]
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback, coe_liftedPrimitive, mpullback_fun_smul]
  funext p
  rw [liftedHamiltonian_add_intCast, ← SmoothForm.coe_mpullback _ hd, hT]

variable (φ) in
/-- The one-form `h dt` on the cover `ℝ × M` of `Y_φ`. -/
private def coverPrimitive (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) :
    SmoothForm (𝓘(ℝ).prod I) (Cover φ) ℝ 1 :=
  SmoothForm.mpullback (ofProd φ).symm (contMDiff_ofProd_symm φ ∞) (liftedPrimitive φ hF)

/-- The deck group preserves `h dt` on the cover. -/
private theorem mpullback_smul_coverPrimitive (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F)
    (j : Multiplicative ℤ) :
    SmoothForm.mpullback (j • · : Cover φ → Cover φ) (contMDiff_const_smul j)
      (coverPrimitive φ hF) = coverPrimitive φ hF := by
  have hd : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      fun p : ℝ × M ↦ (p.1 + j.toAdd, (φ ^ (-j.toAdd)) p.2) :=
    (((contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun t : ℝ ↦ t + j.toAdd).contMDiff).comp
      contMDiff_fst).prodMk ((φ ^ (-j.toAdd)).contMDiff.comp contMDiff_snd)
  have hcomp : (ofProd φ).symm ∘ (j • · : Cover φ → Cover φ) =
      (fun p : ℝ × M ↦ (p.1 + j.toAdd, (φ ^ (-j.toAdd)) p.2)) ∘ (ofProd φ).symm :=
    funext fun z ↦ ofProd_symm_smul φ j z
  rw [coverPrimitive, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [hcomp]
  rw [SmoothForm.mpullback_comp _ _ (contMDiff_ofProd_symm φ ∞) hd, LinearMap.comp_apply,
    mpullback_deck_liftedPrimitive hF _ hd]

variable (φ) in
/-- The one-form `h dt` on `Y_φ`, the descent of the one on the cover. -/
private def mappingTorusPrimitive (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) :
    SmoothForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ) ℝ 1 :=
  SmoothForm.descend (coverPrimitive φ hF) (mpullback_smul_coverPrimitive hF)

/-- The one-form `h dt` on `Y_φ` pulls back to `h dt` on `ℝ × M`. -/
private theorem mpullback_uncurry_mk_mappingTorusPrimitive
    (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) :
    SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (mappingTorusPrimitive φ hF) =
      liftedPrimitive φ hF := by
  have hmk : uncurry (mk φ) =
      Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (Cover φ)) ∘ ofProd φ :=
    funext fun p ↦ mk_def φ p.1 p.2
  have hid : (ofProd φ).symm ∘ ofProd φ = id := funext fun p ↦ by simp
  simp only [hmk]
  rw [SmoothForm.mpullback_comp _ _ (contMDiff_ofProd φ ∞) isLocalDiffeomorph_quotientMk.contMDiff,
    LinearMap.comp_apply, mappingTorusPrimitive, SmoothForm.mpullback_quotientMk_descend,
    coverPrimitive, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [hid, SmoothForm.mpullback_id, LinearMap.id_apply]

/-- On `ℝ × M`, the pullback of the fiber form of `σ` on `Y_ψ` along `G` is the pullback of `σ`
along the family `(t, x) ↦ g_t x`. -/
private theorem mpullback_uncurry_mk_mpullback_congrDiffeotopy (hΦ : ψ * Φ.final = φ)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ) :
    SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ)
        (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
          (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ)) =
      SmoothForm.mpullback (fun q : ℝ × M ↦ diffeotopyFamily φ ψ Φ q.1 q.2)
        (contMDiff_diffeotopyFamily hΦ le_rfl) σ := by
  have hΓ : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      fun q : ℝ × M ↦ (q.1, diffeotopyFamily φ ψ Φ q.1 q.2) :=
    contMDiff_fst.prodMk (contMDiff_diffeotopyFamily hΦ le_rfl)
  have hcomp : congrDiffeotopy Φ hΦ le_rfl ∘ uncurry (mk φ) =
      uncurry (mk ψ) ∘ fun q : ℝ × M ↦ (q.1, diffeotopyFamily φ ψ Φ q.1 q.2) :=
    funext fun q ↦ congrDiffeotopy_mk hΦ le_rfl q.1 q.2
  rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [hcomp]
  rw [SmoothForm.mpullback_comp _ _ hΓ (contMDiff_uncurry_mk ψ), LinearMap.comp_apply,
    mpullback_uncurry_mk_fiberForm, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  rfl

/-- **A Hamiltonian isotopy of the monodromy changes the fibre form by an exact form.** Let
`φ, ψ : M ≃ₘ⟮I, I⟯ M` preserve a two-form `σ`, and let `Φ` be a Hamiltonian diffeotopy of
`(M, σ)` with `ψ ∘ Φ₁ = φ`, inducing `G : Y_φ ≃ Y_ψ`, `[t, x] ↦ [t, g_t x]`
(`TauCeti.SmoothMappingTorus.congrDiffeotopy`). Then `G^* σ_v - σ_v` is exact on `Y_φ`, where
`σ_v` denotes the fiber forms of `σ` on `Y_ψ` and on `Y_φ`. -/
theorem mpullback_congrDiffeotopy_fiberForm_sub_mem_exactForms (hΦ : ψ * Φ.final = φ)
    (hH : Φ.IsHamiltonian σ) (hφ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ) :
    SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl) (congrDiffeotopy Φ hΦ le_rfl).contMDiff
        (fiberForm ψ σ hψ) - fiberForm φ σ hφ ∈
      exactForms (𝓘(ℝ).prod I) (SmoothMappingTorus φ) 2 := by
  obtain ⟨hΦσ, F, hF⟩ := Diffeotopy.isHamiltonian_iff.1 hH
  rw [exactForms_succ]
  refine LinearMap.mem_range.2 ⟨-mappingTorusPrimitive φ hF.contMDiff, ?_⟩
  have key : SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ)
      (mextDerivₗ (𝓘(ℝ).prod I) 1 (-mappingTorusPrimitive φ hF.contMDiff)) =
        SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ)
          (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
            (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ) - fiberForm φ σ hφ) := by
    rw [← SmoothForm.mextDerivₗ_mpullback, map_neg, mpullback_uncurry_mk_mappingTorusPrimitive,
      map_neg, map_sub, mpullback_uncurry_mk_mpullback_congrDiffeotopy,
      mpullback_uncurry_mk_fiberForm]
    refine SmoothBundleForm.ext_eval₂ fun p w w' ↦ ?_
    rw [SmoothBundleForm.eval₂_neg, eval₂_mextDerivₗ_liftedPrimitive, SmoothBundleForm.eval₂_sub,
      eval₂_mpullback_diffeotopyFamily hΦ hφ hψ hΦσ hF, SmoothForm.eval₂_mpullback_snd,
      Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
    ring
  refine Subtype.ext ((isLocalDiffeomorph_uncurry_mk φ).mpullback_injective (by simp)
    (uncurry_mk_surjective φ) ?_)
  simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val key

end TauCeti.SmoothMappingTorus
