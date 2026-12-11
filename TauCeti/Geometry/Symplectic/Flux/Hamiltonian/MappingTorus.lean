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
import TauCeti.Geometry.Manifold.Instances.MappingTorus.Lift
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

**On `Y_φ`.** The function `h` satisfies `h (t + 1, x) = h (t, φ x)`, so it descends to a smooth
function on `Y_φ` (`TauCeti.SmoothMappingTorus.lift`), and `h dt` is its product with the time form
`TauCeti.SmoothMappingTorus.timeForm`, which pulls back to `dt` on `ℝ × M`. There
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

variable (φ) in
/-- Near the integer time `k`, the map `(t, x) ↦ (φ ^ k x, c (t - k))` to the cylinder
`M × [0, 1]`, along which the family `g_t` is read as the motion of the diffeotopy. -/
private def stripCoord (k : ℤ) (q : ℝ × M) : M × unitInterval :=
  ((φ ^ k) q.2, collaredSmoothTransitionUnit (q.1 - k))

/-- The strip coordinates as a pair of maps, the form in which they are differentiated. -/
private theorem stripCoord_eq (k : ℤ) :
    stripCoord φ k = fun q ↦ ((φ ^ k) q.2, collaredSmoothTransitionUnit (q.1 - k)) :=
  rfl

private theorem contMDiff_stripCoord (k : ℤ) :
    ContMDiff (𝓘(ℝ).prod I) (I.prod (𝓡∂ 1)) ∞ (stripCoord φ k) :=
  ((φ ^ k).contMDiff.comp contMDiff_snd).prodMk
    ((contMDiff_collaredSmoothTransitionUnit le_rfl).comp
      ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst))

variable (φ F) in
/-- The Hamiltonian of the family `g_t = ψ ^ (-⌊t⌋) ∘ Φ_(c (t - ⌊t⌋)) ∘ φ ^ ⌊t⌋` built from a
diffeotopy `Φ` with Hamiltonian `F`, read along the family on `ℝ × M`:
`(t, x) ↦ c'(t - ⌊t⌋) F (φ ^ ⌊t⌋ x, c (t - ⌊t⌋))`. -/
private def liftedHamiltonian (p : ℝ × M) : ℝ :=
  deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (Int.fract p.1) *
    F ((φ ^ ⌊p.1⌋) p.2, collaredSmoothTransitionUnit (Int.fract p.1))

/-- Near the integer time `k`, on `(k - 1/4, k + 1)`, the lifted Hamiltonian is
`c'(t - k) F (φ ^ k x, c (t - k))`: on `(k - 1/4, k)` both expressions vanish. -/
private theorem liftedHamiltonian_eq_of_mem_Ioo (k : ℤ) {p : ℝ × M}
    (hp : p.1 ∈ Ioo ((k : ℝ) - 1 / 4) (k + 1)) :
    liftedHamiltonian φ F p =
      deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (p.1 - k) * F (stripCoord φ k p) := by
  rcases lt_or_ge p.1 k with hk | hk
  · have hfl : ⌊p.1⌋ = k - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [hp.1], by push_cast; linarith⟩
    rw [liftedHamiltonian, deriv_coe_collaredSmoothTransitionUnit_eq_zero_of_gt (by
        rw [← Int.self_sub_floor, hfl]; push_cast; linarith [hp.1]),
      deriv_coe_collaredSmoothTransitionUnit_eq_zero_of_lt (by linarith), zero_mul, zero_mul]
  · have hfl : ⌊p.1⌋ = k := Int.floor_eq_iff.2 ⟨hk, hp.2⟩
    rw [liftedHamiltonian, stripCoord, ← Int.self_sub_floor, hfl]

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
  have hG : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun q : ℝ × M ↦
      deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (q.1 - k) * F (stripCoord φ k q) :=
    ((contDiff_deriv_coe_collaredSmoothTransitionUnit.comp
      (contDiff_id.sub contDiff_const)).contMDiff.comp contMDiff_fst).mul
        (hF.comp (contMDiff_stripCoord k))
  exact (hG p).congr_of_eventuallyEq <| eventually_of_mem (strip_mem_nhds p) fun q hq ↦
    liftedHamiltonian_eq_of_mem_Ioo k hq.1

/-- The lifted Hamiltonian is compatible with the gluing `(t + 1, x) ∼ (t, φ x)` of `Y_φ`. -/
private theorem liftedHamiltonian_add_one (t : ℝ) (x : M) :
    liftedHamiltonian φ F (t + 1, x) = liftedHamiltonian φ F (t, φ x) := by
  simp only [liftedHamiltonian, Int.fract_add_one, Int.floor_add_one]
  rw [zpow_add_one, Diffeomorph.mul_apply]

/-! ### The family read in the coordinates of the cylinder -/

/-- The derivative of `(t, x) ↦ (φ ^ k x, c (t - k))` on a tangent vector `w`: its spatial part is
`dφ ^ k` of the spatial part of `w`, and its time part, read in `ℝ`, is `c'(t - k)` times the time
part of `w`. -/
private theorem mfderiv_stripCoord (k : ℤ) (p : ℝ × M) (w : TangentSpace (𝓘(ℝ).prod I) p) :
    (mfderiv (𝓘(ℝ).prod I) (I.prod (𝓡∂ 1)) (stripCoord φ k) p w).1 =
        mfderiv I I (φ ^ k) p.2 w.2 ∧
      mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) (stripCoord φ k p).2
          (mfderiv (𝓘(ℝ).prod I) (I.prod (𝓡∂ 1)) (stripCoord φ k) p w).2 =
        deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (p.1 - k) * w.1 := by
  have hφk : MDifferentiableAt I I (φ ^ k) p.2 := (φ ^ k).contMDiff.mdifferentiableAt (by simp)
  have hφk' : MDifferentiableAt (𝓘(ℝ).prod I) I (fun q : ℝ × M ↦ (φ ^ k) q.2) p :=
    hφk.comp p mdifferentiableAt_snd
  have hsub : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) (fun q : ℝ × M ↦ q.1 - k) p :=
    (((contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun s : ℝ ↦ s - k).contMDiff).comp
      contMDiff_fst).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓘(ℝ).prod I) (𝓡∂ 1)
      (fun q : ℝ × M ↦ collaredSmoothTransitionUnit (q.1 - k)) p :=
    ((contMDiff_collaredSmoothTransitionUnit le_rfl).mdifferentiableAt (by simp)).comp p hsub
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ)
      (collaredSmoothTransitionUnit (p.1 - k)) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  rw [stripCoord_eq, hφk'.mfderiv_prodMk_apply hc]
  refine ⟨?_, ?_⟩
  · -- The goal is the first component of a pair, and `q ↦ φ ^ k q.2` is `φ ^ k ∘ Prod.snd` by
    -- unfolding `Function.comp`.
    exact (mfderiv_comp_apply p hφk mdifferentiableAt_snd w).trans
      (congrArg _ (mfderiv_snd_apply p w))
  · rw [← mvfderiv_comp_apply p hval hc]
    -- `Subtype.val ∘ (q ↦ c (q.1 - k))` is `(s ↦ c (s - k)) ∘ Prod.fst` by unfolding
    -- `Function.comp`.
    refine (mvfderiv_comp_fst_apply_eq_smul_deriv
      (fun s ↦ (collaredSmoothTransitionUnit (s - k) : ℝ)) p w).trans ?_
    rw [deriv_comp_sub_const (fun s : ℝ ↦ (collaredSmoothTransitionUnit s : ℝ)), smul_eq_mul,
      mul_comm]

/-- The derivative of the lifted Hamiltonian near the integer time `k`, where it is
`c'(t - k) F (φ ^ k x, c (t - k))`. -/
private theorem mvfderiv_deriv_mul_comp_stripCoord (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F)
    (k : ℤ) (p : ℝ × M) (u : TangentSpace (𝓘(ℝ).prod I) p) :
    mvfderiv (𝓘(ℝ).prod I)
        (fun q ↦ deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (q.1 - k) *
          F (stripCoord φ k q)) p u =
      deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (p.1 - k) *
          (mvfderiv (I.prod (𝓡∂ 1)) F (stripCoord φ k p)
            (mfderiv I I (φ ^ k) p.2 u.2, (0 : EuclideanSpace ℝ (Fin 1))) +
          deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (p.1 - k) * u.1 *
            mvfderiv (I.prod (𝓡∂ 1)) F (stripCoord φ k p)
              ((0 : E), (1 : TangentSpace (𝓡∂ 1) (stripCoord φ k p).2))) +
        F (stripCoord φ k p) *
          (u.1 * deriv (fun s ↦ deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (s - k))
            p.1) := by
  have hB := (contMDiff_stripCoord (φ := φ) k).mdifferentiableAt (x := p) (by simp)
  have hFB : MDifferentiableAt (I.prod (𝓡∂ 1)) 𝓘(ℝ) F (stripCoord φ k p) :=
    hF.mdifferentiableAt (by simp)
  have hs : ContDiff ℝ ∞ fun s : ℝ ↦ deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (s - k) :=
    contDiff_deriv_coe_collaredSmoothTransitionUnit.comp (contDiff_id.sub contDiff_const)
  have hsd : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
      (fun q : ℝ × M ↦ deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (q.1 - k)) p :=
    (hs.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)
  obtain ⟨h1, h2⟩ := mfderiv_stripCoord (φ := φ) k p u
  -- The two factors are `(s ↦ c'(s - k)) ∘ Prod.fst` and `F ∘ stripCoord φ k`, by unfolding
  -- `Function.comp`.
  have hd : mvfderiv (𝓘(ℝ).prod I)
      (fun q : ℝ × M ↦ deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (q.1 - k)) p u =
        u.1 • deriv (fun s ↦ deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (s - k)) p.1 :=
    mvfderiv_comp_fst_apply_eq_smul_deriv
      (fun s ↦ deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (s - k)) p u
  have hFd : mvfderiv (𝓘(ℝ).prod I) (fun q ↦ F (stripCoord φ k q)) p u =
      mvfderiv (I.prod (𝓡∂ 1)) F (stripCoord φ k p)
        (mfderiv (𝓘(ℝ).prod I) (I.prod (𝓡∂ 1)) (stripCoord φ k) p u) :=
    mvfderiv_comp_apply p hFB hB u
  have hFBd : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) (fun q ↦ F (stripCoord φ k q)) p :=
    hFB.comp p hB
  rw [mvfderiv_fun_mul hsd hFBd, add_apply, smul_apply, smul_apply, hd, hFd,
    (mvfderiv (I.prod (𝓡∂ 1)) F (stripCoord φ k p)).apply_eq_apply_add_smul_apply_one_Icc,
    h1, h2]
  simp only [smul_eq_mul]

/-! ### The pullback of `σ` along the family -/

variable [IsManifold I ∞ M] {Φ : Diffeotopy I ∞ M} {σ : SmoothForm I M ℝ 2}

omit [IsManifold I ∞ M] in
/-- Near `(t, x)`, the family `g_t` is `ψ ^ (-⌊t⌋) ∘ Φ ∘ stripCoord φ ⌊t⌋`. -/
private theorem diffeotopyFamily_eventuallyEq (hΦ : ψ * Φ.final = φ) (p : ℝ × M) :
    (fun q : ℝ × M ↦ diffeotopyFamily φ ψ Φ q.1 q.2) =ᶠ[𝓝 p]
      (ψ ^ (-⌊p.1⌋)) ∘ Φ.cylinderMap ∘ stripCoord φ ⌊p.1⌋ :=
  eventually_of_mem (strip_mem_nhds p) fun q hq ↦ by
    dsimp only [comp_apply, stripCoord]
    rw [diffeotopyFamily_eq_of_mem_Ioo hΦ _ hq.1, Diffeomorph.mul_apply, Diffeomorph.mul_apply,
      Diffeotopy.timeSlice_apply, Diffeotopy.cylinderMap_apply]

/-- **The pullback of `σ` along the family, near `(t, x)`.** Since `ψ` preserves `σ`, the pullback
of `σ` along `(t, x) ↦ g_t x` agrees at `(t, x)` with the pullback along `stripCoord φ ⌊t⌋` of the
pullback of `σ` along the motion of `Φ`. -/
private theorem coe_mpullback_diffeotopyFamily_apply (hΦ : ψ * Φ.final = φ)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ) (p : ℝ × M) :
    (SmoothForm.mpullback (fun q : ℝ × M ↦ diffeotopyFamily φ ψ Φ q.1 q.2)
        (contMDiff_diffeotopyFamily hΦ le_rfl) σ).val p =
      (SmoothForm.mpullback (stripCoord φ ⌊p.1⌋) (contMDiff_stripCoord _)
        (SmoothForm.mpullback Φ.cylinderMap Φ.contMDiff_cylinderMap σ)).val p := by
  have hB := contMDiff_stripCoord (φ := φ) ⌊p.1⌋
  have hA := (ψ ^ (-⌊p.1⌋)).contMDiff
  rw [SmoothForm.coe_mpullback, (diffeotopyFamily_eventuallyEq hΦ p).mpullback_eq,
    ← SmoothForm.coe_mpullback _ (hA.comp (Φ.contMDiff_cylinderMap.comp hB)),
    SmoothForm.mpullback_comp _ _ (Φ.contMDiff_cylinderMap.comp hB) hA,
    SmoothForm.mpullback_comp _ _ hB Φ.contMDiff_cylinderMap]
  simp only [LinearMap.comp_apply, SmoothForm.mpullback_zpow_eq_self hψ]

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
  -- Near `p` the family is `ψ ^ (-⌊t⌋) ∘ Φ ∘ stripCoord φ ⌊t⌋`, so the pullback along it is the
  -- pullback along `stripCoord φ ⌊t⌋` of the pullback along the motion.
  rw [SmoothBundleForm.eval₂_apply, coe_mpullback_diffeotopyFamily_apply hΦ hψ,
    ← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback,
    hF.eval₂_mpullback_cylinderMap hΦσ]
  set k := ⌊p.1⌋
  have hh : liftedHamiltonian φ F =ᶠ[𝓝 p] fun q ↦
      deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) (q.1 - k) * F (stripCoord φ k q) :=
    eventually_of_mem (strip_mem_nhds p) fun q hq ↦ liftedHamiltonian_eq_of_mem_Ioo k hq.1
  obtain ⟨h1, h2⟩ := mfderiv_stripCoord (φ := φ) k p w
  obtain ⟨h1', h2'⟩ := mfderiv_stripCoord (φ := φ) k p w'
  have hσ : SmoothBundleForm.eval₂ σ (stripCoord φ k p).1 (mfderiv I I (φ ^ k) p.2 w.2)
      (mfderiv I I (φ ^ k) p.2 w'.2) = SmoothBundleForm.eval₂ σ p.2 w.2 w'.2 :=
    SmoothForm.eval₂_mfderiv_of_mem_diffeomorphStabilizer
      ((SmoothForm.diffeomorphStabilizer σ).zpow_mem (SmoothForm.mem_diffeomorphStabilizer.2 hφ) k)
      p.2 w.2 w'.2
  rw [hh.mvfderiv_eq]
  simp only [h1, h1', h2, h2', hσ, mvfderiv_deriv_mul_comp_stripCoord hF.contMDiff]
  ring

/-! ### The primitive on the mapping torus -/

variable [T2Space M] [LocallyCompactSpace M]

variable (φ) in
/-- The lifted Hamiltonian `h`, descended to the mapping torus: `[t, x] ↦ h (t, x)`. -/
private def mappingTorusHamiltonian (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) :
    C^∞⟮𝓘(ℝ).prod I, SmoothMappingTorus φ; ℝ⟯ :=
  ⟨lift φ (fun t x ↦ liftedHamiltonian φ F (t, x)) liftedHamiltonian_add_one,
    (contMDiff_lift_iff φ liftedHamiltonian_add_one le_rfl).2 (contMDiff_liftedHamiltonian hF)⟩

/-- On `ℝ × M`, the one-form `h dt` on `Y_φ` is `h` times the pullback of the time form. -/
private theorem coe_mpullback_uncurry_mk_funSMulₗ_timeForm
    (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) :
    (SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ)
        (SmoothForm.funSMulₗ (mappingTorusHamiltonian φ hF) (timeForm φ))).val =
      fun p ↦ liftedHamiltonian φ F p •
        (SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ)).val p := by
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_funSMulₗ, mpullback_fun_smul,
    SmoothForm.coe_mpullback]
  funext p
  rw [mappingTorusHamiltonian, ContMDiffMap.coeFn_mk, uncurry_apply_pair, lift_mk]

/-- The exterior derivative of `h dt`, read on `ℝ × M`, is `dh ∧ dt`. -/
private theorem eval₂_mextDerivₗ_mpullback_uncurry_mk_funSMulₗ_timeForm
    (hF : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) (p : ℝ × M)
    (w w' : TangentSpace (𝓘(ℝ).prod I) p) :
    SmoothBundleForm.eval₂ (mextDerivₗ (𝓘(ℝ).prod I) 1
        (SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ)
          (SmoothForm.funSMulₗ (mappingTorusHamiltonian φ hF) (timeForm φ)))) p w w' =
      mvfderiv (𝓘(ℝ).prod I) (liftedHamiltonian φ F) p w * w'.1 -
        mvfderiv (𝓘(ℝ).prod I) (liftedHamiltonian φ F) p w' * w.1 := by
  set T := SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ)
  have hT : mextDeriv T.val = 0 :=
    (SmoothForm.isClosed_def _).1 ((isClosed_timeForm φ).mpullback _ _)
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, coe_mpullback_uncurry_mk_funSMulₗ_timeForm]
  refine (mextDeriv_fun_smul_apply ((contMDiff_liftedHamiltonian hF).mdifferentiableAt (by simp))
    (T.isSmoothForm.contMDiff.mdifferentiableAt (by simp)) w w').trans ?_
  rw [hT, mpullback_uncurry_mk_timeForm_apply, mpullback_uncurry_mk_timeForm_apply]
  simp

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
  -- `Prod.snd ∘ (q ↦ (q.1, g_(q.1) q.2))` is `q ↦ g_(q.1) q.2` by unfolding `Function.comp`, and
  -- `SmoothForm.mpullback` does not depend on the smoothness proof.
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
  refine LinearMap.mem_range.2
    ⟨-SmoothForm.funSMulₗ (mappingTorusHamiltonian φ hF.contMDiff) (timeForm φ), ?_⟩
  have key : SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ)
      (mextDerivₗ (𝓘(ℝ).prod I) 1
        (-SmoothForm.funSMulₗ (mappingTorusHamiltonian φ hF.contMDiff) (timeForm φ))) =
        SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ)
          (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
            (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ) - fiberForm φ σ hφ) := by
    rw [← SmoothForm.mextDerivₗ_mpullback, map_neg, map_neg, map_sub,
      mpullback_uncurry_mk_mpullback_congrDiffeotopy, mpullback_uncurry_mk_fiberForm]
    refine SmoothBundleForm.ext_eval₂ fun p w w' ↦ ?_
    rw [SmoothBundleForm.eval₂_neg, eval₂_mextDerivₗ_mpullback_uncurry_mk_funSMulₗ_timeForm,
      SmoothBundleForm.eval₂_sub, eval₂_mpullback_diffeotopyFamily hΦ hφ hψ hΦσ hF,
      SmoothForm.eval₂_mpullback_snd, Manifold.tangentSpaceProdEquiv_apply,
      Manifold.tangentSpaceProdEquiv_apply]
    ring
  refine Subtype.ext ((isLocalDiffeomorph_uncurry_mk φ).mpullback_injective (by simp)
    (uncurry_mk_surjective φ) ?_)
  simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val key

end TauCeti.SmoothMappingTorus
