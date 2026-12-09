/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.Isotopy
public import TauCeti.Geometry.Symplectic.Annulus.PoincareBirkhoffLift
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Geometry.Symplectic.Annulus.AreaCorrection
import TauCeti.Topology.Instances.AddCircle.Annulus

/-!
# Two fixed points of an area-preserving annulus map isotopic to the identity

Let `t ↦ h_t`, `t ∈ ℝ`, be homeomorphisms of the plane, jointly `C⁴` in `(t, p)` and with `C³`
inverses for `t ∈ [0, 1]`, commuting with the deck translation `(x, y) ↦ (x + 1, y)`. For
`t ∈ [0, 1]` let `h_t` map the strip `ℝ × [0, 1]` onto itself and each of its boundary lines into
itself, with positive Jacobian determinant on the strip, and let `h_0` be the identity on the
strip. These are the lifts of a smooth isotopy of the closed annulus `(ℝ / ℤ) × [0, 1]` from the
identity through orientation-preserving diffeomorphisms preserving each boundary circle. Only the
endpoint `h_1` is assumed to preserve the area form `dx ∧ dy` on the strip. If `h_1` moves the
lower boundary line strictly to the left and the upper one strictly to the right, then `h_1` has
two fixed points in the fundamental domain `[0, 1) × (0, 1)` of the interior of the annulus
(`TauCeti.exists_ne_fixedPoints_of_isotopy_of_det_pos`), and these are distinct points of the
annulus.

The proof makes the isotopy area preserving. The Moser correction of the isotopy
(`TauCeti.exists_det_fderiv_comp_eq_one_of_bijOn`) gives `C³` diffeomorphisms `ψ_t` of the plane,
jointly `C³` with their inverses, commuting with the deck translation and preserving the strip and
both boundary lines, such that every `k_t = h_t ∘ ψ_t` preserves `dx ∧ dy` on the strip. Since
`h_0` is the identity on the strip, which has unique derivatives, `h_0` preserves area there, as
`h_1` does; so `ψ_0` and `ψ_1` are the identity on the strip. Hence `k_t` is an area-preserving
isotopy with `k_0 = id` and `k_1 = h_1` on the strip, and the theorem for area-preserving isotopies
(`TauCeti.exists_ne_fixedPoints_of_isotopy`) gives the two fixed points. Since `h_t` and `ψ_t` map
each boundary line into itself, so does `k_t`; as `k_t` commutes with the deck translation, it maps
each boundary line onto itself (`TauCeti.image_setOf_snd_eq_of_apply_add`).

For a Poincaré–Birkhoff lift `F` for the standard area form `dx ∧ dy`
(`TauCeti.IsPoincareBirkhoffLift`), it is enough that `h_1` agrees with `F` on the strip: the
derivatives of `h_1` and `F` then agree on the closed strip, which has unique derivatives, so `h_1`
preserves area there. For a Poincaré–Birkhoff lift `F` for an arbitrary density `ρ`, the density
may be taken smooth on the whole plane, `1`-periodic in `x` and bounded below by a positive constant
(`TauCeti.IsPoincareBirkhoffLift.exists_contDiff_density`). Its density normalization `Φ` is then a
diffeomorphism of the whole plane (`TauCeti.stripDensityNormalizationHomeomorph`) commuting with the
deck translation, mapping the strip onto itself and fixing its boundary lines, so the conjugates
`Φ ∘ h_t ∘ Φ⁻¹` form a smooth isotopy of the same kind, from the identity to the Poincaré–Birkhoff
lift `Φ ∘ F ∘ Φ⁻¹` for `dx ∧ dy` (`TauCeti.IsPoincareBirkhoffLift.isPoincareBirkhoffLift_one_conj`).
Its two fixed points in `[0, 1) × (0, 1)` are the images under `Φ` of two fixed points of `F` there
(`TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy`). No intermediate map of the
isotopy needs to preserve area, and the isotopy need not be Hamiltonian.

## Main results

* `TauCeti.exists_ne_fixedPoints_of_isotopy_of_det_pos`: the time-one map of a smooth isotopy of
  the annulus from the identity, area preserving at time one and displacing the boundary circles
  strictly in opposite directions, has two fixed points in `[0, 1) × (0, 1)`.
* `TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy`: a Poincaré–Birkhoff lift for
  a density `ρ`, smooth, positive and `1`-periodic on the closed strip, which is the time-one
  map, on the strip, of such an isotopy has two fixed points in `[0, 1) × (0, 1)`.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965),
  286–294.
* P. Le Calvez and J. Wang, *Some remarks on the Poincaré–Birkhoff theorem*, Proc. Amer. Math.
  Soc. 138 (2010), 703–715, Theorem 1.
-/

public section

open Function Set
open scoped ContDiff

namespace TauCeti

variable {h : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ}

/-- **Two fixed points of the time-one map of a smooth isotopy of the annulus.** Let `t ↦ h_t` be
homeomorphisms of the plane, jointly `C⁴` in `(t, p)`, with `C³` inverses for `t ∈ [0, 1]`, and
commuting with the deck translation `(x, y) ↦ (x + 1, y)`. For `t ∈ [0, 1]`, let `h_t` map the
strip `ℝ × [0, 1]` onto itself and each of its boundary lines into itself, with positive Jacobian
determinant on the strip, and let `h_0` be the identity on the strip. These are the lifts of a
smooth isotopy of the closed annulus from the identity through orientation-preserving
diffeomorphisms preserving each boundary circle. If `h_1` preserves the area form `dx ∧ dy` on the
strip, and moves the lower boundary line strictly to the left and the upper one strictly to the
right, then `h_1` has two fixed points in `[0, 1) × (0, 1)`, distinct points of the annulus. The
maps `h_t`, `0 < t < 1`, need not preserve area. -/
theorem exists_ne_fixedPoints_of_isotopy_of_det_pos
    (hh : ContDiff ℝ 4 (uncurry fun t ↦ ⇑(h t)))
    (hhs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (h t).symm)
    (hdeck : ∀ t p, h t (p + (1, 0)) = h t p + (1, 0))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, h t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (h t (x, 0)).2 = 0 ∧ (h t (x, 1)).2 = 1)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (h t) p).det)
    (h0 : EqOn (h 0) id (univ ×ˢ Icc 0 1))
    (hdet : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h 1) p).det = 1)
    (hlt₀ : ∀ x, (h 1 (x, 0)).1 < x) (hlt₁ : ∀ x, x < (h 1 (x, 1)).1) :
    ∃ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      p ≠ q ∧ h 1 p = p ∧ h 1 q = q := by
  have hht (t : ℝ) : ContDiff ℝ 4 (h t) := hh.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  -- The Moser correction `ψ` of the isotopy.
  obtain ⟨ψ, hψ, hψs, -, hψdeck, hψt⟩ := exists_det_fderiv_comp_eq_one_of_bijOn
    (r := 3) (by norm_num) (h := fun t ↦ ⇑(h t)) hh hdeck
    (fun t ht ↦ ⟨fun p hp ↦ hS t ht ▸ mem_image_of_mem _ hp, (h t).injective.injOn,
      (hS t ht).symm.subset⟩) hpos
  simp only [forall_and] at hψt
  obtain ⟨hψbot, hψtop, hψS, hdetk, hψid⟩ := hψt
  -- `h_0` is the identity on the strip, which has unique derivatives, so it preserves area there.
  have hdet0 (p : ℝ × ℝ) (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) : (fderiv ℝ (h 0) p).det = 1 := by
    rw [fderiv_eq_of_eqOn (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one) p hp) hp
      ((hht 0).differentiable (by norm_num) p) differentiableAt_id h0, fderiv_id]
    exact LinearMap.det_id
  -- `ψ_0` and `ψ_1` are the identity on the strip.
  have hψ0 : EqOn (ψ 0) id (univ ×ˢ Icc 0 1) := hψid 0 (left_mem_Icc.2 zero_le_one) hdet0
  have hψ1 : EqOn (ψ 1) id (univ ×ˢ Icc 0 1) := hψid 1 (right_mem_Icc.2 zero_le_one) hdet
  -- The corrected isotopy `k_t = h_t ∘ ψ_t`.
  set k : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ := fun t ↦ (ψ t).toHomeomorph.trans (h t)
  have hk (t : ℝ) : ⇑(k t) = h t ∘ ψ t := funext fun p ↦ by simp [k]
  have hk1 : EqOn (k 1) (h 1) (univ ×ˢ Icc 0 1) := fun p hp ↦ by rw [hk, comp_apply, hψ1 hp, id]
  have hkj : ContDiff ℝ 3 (uncurry fun t ↦ ⇑(k t)) :=
    (hh.of_le (by norm_num)).comp (contDiff_fst.prodMk hψ)
  have hkdeck (t : ℝ) (p : ℝ × ℝ) : k t (p + (1, 0)) = k t p + (1, 0) := by
    rw [hk, comp_apply, comp_apply, hψdeck, hdeck]
  obtain ⟨p, hp, q, hq, hpq, hpk, hqk⟩ := exists_ne_fixedPoints_of_isotopy (φ := k) isOpen_univ
    (subset_univ _)
    (fun t _ _ _ ↦ (((hht t).of_le (by norm_num)).comp
      (hψ.comp ((contDiff_const (c := t)).prodMk contDiff_id))).contDiffAt)
    (fun t ht _ _ ↦ ((hψs.comp ((contDiff_const (c := t)).prodMk contDiff_id)).comp
      (hhs t ht)).contDiffAt)
    (fun t _ p _ ↦ hkdeck t p)
    ((ContDiff.fderiv (f := fun (q : ℝ × (ℝ × ℝ)) ↦ ⇑(k q.1)) (n := 0)
      (hkj.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd
      (by norm_num)).continuous.continuousOn)
    (fun t ht ↦ by rw [hk, image_comp, (hψS t ht).image_eq, hS t ht])
    -- `k_t` maps each boundary line into itself, hence onto itself by the deck translation.
    (fun t ht y hy ↦ image_setOf_snd_eq_of_apply_add one_ne_zero
      (fun ⟨x, y⟩ ↦ by simpa [Prod.ext_iff] using hkdeck t (x, y)) (by fun_prop) fun x ↦ by
        rcases hy with rfl | rfl
        · rw [hk, comp_apply, ← Prod.mk.eta (p := ψ t (x, 0)), hψbot t ht x]
          exact (hline t ht _).1
        · rw [hk, comp_apply, ← Prod.mk.eta (p := ψ t (x, 1)), hψtop t ht x]
          exact (hline t ht _).2)
    hdetk
    (fun p hp ↦ by rw [hk, comp_apply, hψ0 hp, id, h0 hp, id])
    (fun x ↦ by rw [hk1 (by simp)]; exact hlt₀ x) (fun x ↦ by rw [hk1 (by simp)]; exact hlt₁ x)
  have hmem {p : ℝ × ℝ} (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) : p ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    ⟨mem_univ _, Ioo_subset_Icc_self hp.2⟩
  exact ⟨p, hp, q, hq, hpq, (hk1 (hmem hp)).symm.trans hpk, (hk1 (hmem hq)).symm.trans hqk⟩

/-- The case of the standard area form `dx ∧ dy` of
`TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy`. -/
private theorem exists_ne_fixedPoints_of_isotopy_of_density_one
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsPoincareBirkhoffLift (fun _ ↦ 1) F)
    (hh : ContDiff ℝ 4 (uncurry fun t ↦ ⇑(h t)))
    (hhs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (h t).symm)
    (hdeck : ∀ t p, h t (p + (1, 0)) = h t p + (1, 0))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, h t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (h t (x, 0)).2 = 0 ∧ (h t (x, 1)).2 = 1)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (h t) p).det)
    (h0 : EqOn (h 0) id (univ ×ˢ Icc 0 1)) (h1 : EqOn (h 1) F (univ ×ˢ Icc 0 1)) :
    ∃ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      p ≠ q ∧ F p = p ∧ F q = q := by
  have hstrip (x : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : (x, y) ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    ⟨mem_univ _, hy⟩
  -- The strip has unique derivatives, so `h_1` and `F` have the same derivative on it.
  have hdet (p : ℝ × ℝ) (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) : (fderiv ℝ (h 1) p).det = 1 := by
    have hd1 : DifferentiableAt ℝ (h 1) p :=
      ((hh.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).differentiable
        (by norm_num)) p
    have hdF : DifferentiableAt ℝ F p := (hF.contDiffOn.differentiableOn (by simp)).differentiableAt
      (F.open_source.mem_nhds (hF.subset_source hp))
    rw [fderiv_eq_of_eqOn (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one) p hp) hp hd1 hdF
      h1]
    simpa using hF.density_mul_det p hp
  obtain ⟨p, hp, q, hq, hpq, hph, hqh⟩ := exists_ne_fixedPoints_of_isotopy_of_det_pos hh hhs hdeck
    hS hline hpos h0 hdet (fun x ↦ h1 (hstrip x (y := 0) (by simp)) ▸ hF.fst_apply_mk_zero_lt x)
    (fun x ↦ h1 (hstrip x (y := 1) (by simp)) ▸ hF.lt_fst_apply_mk_one x)
  exact ⟨p, hp, q, hq, hpq, (h1 (hstrip p.1 (Ioo_subset_Icc_self hp.2))).symm.trans hph,
    (h1 (hstrip q.1 (Ioo_subset_Icc_self hq.2))).symm.trans hqh⟩

/-! ### Conjugating an isotopy by the density normalization -/

section Conj

variable {ρ : ℝ × ℝ → ℝ} {c : ℝ} {hρ₁ : ContDiff ℝ 1 ρ}
  {hper : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, ρ (x + 1, y) = ρ (x, y)} {hc : 0 < c} {hle : ∀ p, c ≤ ρ p}

/-- The conjugate `Φ ∘ h_t ∘ Φ⁻¹` of a family of homeomorphisms of the plane. -/
private def conjIsotopy (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (h : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ ≃ₜ ℝ × ℝ :=
  (Φ.symm.trans (h t)).trans Φ

private theorem coe_conjIsotopy (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (t : ℝ) :
    ⇑(conjIsotopy Φ h t) = Φ ∘ h t ∘ Φ.symm := by
  funext p
  simp [conjIsotopy]

private theorem coe_conjIsotopy_symm (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (t : ℝ) :
    ⇑(conjIsotopy Φ h t).symm = Φ ∘ (h t).symm ∘ Φ.symm := by
  funext p
  simp [conjIsotopy]

/-- Conjugating by the density normalization `Φ` of a `C⁴` density, `1`-periodic in `x` on the
plane and bounded below, keeps an isotopy jointly `C⁴`, with `C³` inverses, and commuting with the
deck translation. -/
private theorem conjIsotopy_contDiff_add_fst (hρ : ContDiff ℝ 4 ρ)
    (hper' : ∀ x y, ρ (x + 1, y) = ρ (x, y)) (hh : ContDiff ℝ 4 (uncurry fun t ↦ ⇑(h t)))
    (hhs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (h t).symm)
    (hdeck : ∀ t p, h t (p + (1, 0)) = h t p + (1, 0)) :
    ContDiff ℝ 4
        (uncurry fun t ↦ ⇑(conjIsotopy (stripDensityNormalizationHomeomorph hρ₁ hper hc hle) h t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3
        (conjIsotopy (stripDensityNormalizationHomeomorph hρ₁ hper hc hle) h t).symm) ∧
      ∀ t p, conjIsotopy (stripDensityNormalizationHomeomorph hρ₁ hper hc hle) h t (p + (1, 0)) =
        conjIsotopy (stripDensityNormalizationHomeomorph hρ₁ hper hc hle) h t p + (1, 0) := by
  have hcρ := hρ₁.continuous.continuousOn (s := univ ×ˢ Icc 0 1)
  have hΦ : ContDiff ℝ 4 (stripDensityNormalizationHomeomorph hρ₁ hper hc hle) := by
    rw [coe_stripDensityNormalizationHomeomorph]
    exact contDiff_stripDensityNormalization_of_forall hρ fun _ _ _ ↦ hc.trans_le (hle _)
  have hΦs := contDiff_stripDensityNormalizationHomeomorph_symm (hρ₁ := hρ₁) (hper := hper)
    (hc := hc) (hle := hle) hρ
  refine ⟨hΦ.comp (hh.comp (contDiff_fst.prodMk (hΦs.comp contDiff_snd))), fun t ht ↦ ?_,
    fun t p ↦ ?_⟩
  · rw [coe_conjIsotopy_symm]
    exact (hΦ.of_le (by norm_num)).comp ((hhs t ht).comp (hΦs.of_le (by norm_num)))
  · rw [coe_conjIsotopy, comp_apply, comp_apply, comp_apply, comp_apply,
      stripDensityNormalizationHomeomorph_symm_add_fst hper', hdeck,
      coe_stripDensityNormalizationHomeomorph, stripDensityNormalization_add_fst_of_forall hcρ hper'
        (annulusArea_pos_of_forall hcρ fun _ _ _ ↦ hc.trans_le (hle _)).ne']

/-- Conjugating by the density normalization `Φ` of a density bounded below keeps an isotopy
mapping the strip onto itself and each boundary line into itself, with positive Jacobian on the
strip, and starting at the identity on the strip. -/
private theorem conjIsotopy_strip (hh : ContDiff ℝ 4 (uncurry fun t ↦ ⇑(h t)))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, h t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (h t (x, 0)).2 = 0 ∧ (h t (x, 1)).2 = 1)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (h t) p).det)
    (h0 : EqOn (h 0) id (univ ×ˢ Icc 0 1)) :
    let k := conjIsotopy (stripDensityNormalizationHomeomorph hρ₁ hper hc hle) h
    (∀ t ∈ Icc (0 : ℝ) 1, k t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (k t (x, 0)).2 = 0 ∧ (k t (x, 1)).2 = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (k t) p).det) ∧
      EqOn (k 0) id (univ ×ˢ Icc 0 1) := by
  intro k
  set Φ := stripDensityNormalizationHomeomorph hρ₁ hper hc hle
  have hcρ := hρ₁.continuous.continuousOn (s := univ ×ˢ Icc 0 1)
  have hρpos (p : ℝ × ℝ) : 0 < ρ p := hc.trans_le (hle p)
  have hΦS : Φ.symm '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 :=
    stripDensityNormalizationHomeomorph_symm_image_univ_prod_Icc
  have hΦmem {q : ℝ × ℝ} (hq : q ∈ univ ×ˢ Icc (0 : ℝ) 1) : Φ.symm q ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    hΦS ▸ mem_image_of_mem _ hq
  refine ⟨fun t ht ↦ ?_, fun t ht x ↦ ?_, fun t ht q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [coe_conjIsotopy, image_comp, image_comp, hΦS, hS t ht]
    conv_lhs => rw [← hΦS]
    exact Φ.toEquiv.image_symm_image _
  · obtain ⟨x, rfl⟩ := stripAreaFraction_surjective hcρ hper
      (annulusArea_pos_of_forall hcρ fun _ _ _ ↦ hρpos _).ne' x
    rw [coe_conjIsotopy, comp_apply, comp_apply, stripDensityNormalizationHomeomorph_symm_mk_zero,
      comp_apply, comp_apply, stripDensityNormalizationHomeomorph_symm_mk_one,
      coe_stripDensityNormalizationHomeomorph, ← Prod.mk.eta (p := h t (x, 0)),
      ← Prod.mk.eta (p := h t (x, 1)), (hline t ht x).1, (hline t ht x).2]
    exact ⟨stripDensityNormalization_snd_mk_zero _, stripDensityNormalization_snd_mk_one
      (stripColumnMean_pos_of_forall hcρ (fun _ _ _ ↦ hρpos _) _).ne'⟩
  · -- The Jacobian of `k_t` at `Φ(p)` is `ρ(h_t p) det Dh_t(p) / ρ(p)`.
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ univ ×ˢ Icc (0 : ℝ) 1, Φ p = q :=
      ⟨Φ.symm q, hΦmem hq, Φ.apply_symm_apply q⟩
    have hht : ContDiff ℝ 4 (h t) := hh.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    rw [coe_conjIsotopy, coe_stripDensityNormalizationHomeomorph,
      coe_stripDensityNormalizationHomeomorph_symm (hpos := fun _ _ _ ↦ hρpos _),
      det_fderiv_stripDensityNormalization_comp_comp_symm hρ₁ (fun _ _ _ ↦ hρpos _)
        ((stripDensityNormalizationSource_eq_univ hρpos).symm ▸ mem_univ _)
        (hht.differentiable (by simp) _)]
    exact div_pos (mul_pos (hρpos _) (hpos t ht p hp)) (hρpos _)
  · rw [coe_conjIsotopy, comp_apply, comp_apply, h0 (hΦmem hq), id, Φ.apply_symm_apply, id]

end Conj

/-- **Two fixed points of a Poincaré–Birkhoff lift isotopic to the identity.** Let `F` be a
Poincaré–Birkhoff lift for a density `ρ`. Suppose that on the strip `F` is the time-one map of a
smooth isotopy of the annulus from the identity: homeomorphisms `h_t` of the plane, jointly `C⁴` in
`(t, p)`, with `C³` inverses for `t ∈ [0, 1]`, commuting with the deck translation, which for
`t ∈ [0, 1]` map the strip onto itself and each of its boundary lines into itself, with positive
Jacobian determinant on the strip, with `h_0` the identity and `h_1 = F` on the strip. Then `F` has
two fixed points in `[0, 1) × (0, 1)`, distinct points of the annulus. The maps `h_t`,
`0 < t < 1`, need not preserve `ρ dx ∧ dy`. -/
theorem IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy {ρ : ℝ × ℝ → ℝ}
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsPoincareBirkhoffLift ρ F)
    (hh : ContDiff ℝ 4 (uncurry fun t ↦ ⇑(h t)))
    (hhs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (h t).symm)
    (hdeck : ∀ t p, h t (p + (1, 0)) = h t p + (1, 0))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, h t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (h t (x, 0)).2 = 0 ∧ (h t (x, 1)).2 = 1)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (h t) p).det)
    (h0 : EqOn (h 0) id (univ ×ˢ Icc 0 1)) (h1 : EqOn (h 1) F (univ ×ˢ Icc 0 1)) :
    ∃ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      p ≠ q ∧ F p = p ∧ F q = q := by
  -- A density smooth on the plane, `1`-periodic and bounded below, equal to `ρ` on the strip.
  obtain ⟨ρ', hρ', -, hper, ⟨c, hc, hle⟩, hF'⟩ := hF.exists_contDiff_density
  have hρ₁ : ContDiff ℝ 1 ρ' := hρ'.of_le (by simp)
  -- Its normalization `Φ` conjugates `h_t` to an isotopy `k_t = Φ ∘ h_t ∘ Φ⁻¹` from the identity
  -- to the Poincaré–Birkhoff lift `Φ ∘ F ∘ Φ⁻¹` for `dx ∧ dy`.
  obtain ⟨hkd, hks, hkdeck⟩ := conjIsotopy_contDiff_add_fst (hρ₁ := hρ₁)
    (hper := hF'.density_add_one) (hc := hc) (hle := hle) (hρ'.of_le (by simp)) hper hh hhs hdeck
  obtain ⟨hkS, hkline, hkpos, hk0⟩ := conjIsotopy_strip (hρ₁ := hρ₁)
    (hper := hF'.density_add_one) (hc := hc) (hle := hle) hh hS hline hpos h0
  have hk1 : EqOn (conjIsotopy (stripDensityNormalizationHomeomorph hρ₁ hF'.density_add_one hc hle)
      h 1) (hF'.conj hρ₁) (univ ×ˢ Icc 0 1) := fun q hq ↦ by
    have hq' : (stripDensityNormalizationHomeomorph hρ₁ hF'.density_add_one hc hle).symm q ∈
        univ ×ˢ Icc (0 : ℝ) 1 :=
      stripDensityNormalizationHomeomorph_symm_image_univ_prod_Icc ▸ mem_image_of_mem _ hq
    rw [IsPoincareBirkhoffLift.coe_conj, coe_conjIsotopy, comp_apply, comp_apply, comp_apply,
      comp_apply, h1 hq', coe_stripDensityNormalizationHomeomorph,
      coe_stripDensityNormalizationHomeomorph_symm]
  obtain ⟨p, hp, q, hq, hpq, hpG, hqG⟩ := exists_ne_fixedPoints_of_isotopy_of_density_one
    (hF'.isPoincareBirkhoffLift_one_conj hρ₁ hρ') hkd hks hkdeck hkS hkline hkpos hk0 hk1
  -- The fixed points of the conjugate are the images under `Φ` of those of `F`.
  have hbij := hF'.bijOn_stripDensityNormalization_fixedPoints hρ₁
  obtain ⟨p', ⟨hp'F, hp'⟩, rfl⟩ := hbij.surjOn ⟨hpG, hp⟩
  obtain ⟨q', ⟨hq'F, hq'⟩, rfl⟩ := hbij.surjOn ⟨hqG, hq⟩
  exact ⟨p', hp', q', hq', fun h ↦ hpq (congrArg _ h), hp'F, hq'F⟩

end TauCeti
