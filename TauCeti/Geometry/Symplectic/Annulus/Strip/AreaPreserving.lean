/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.DensityNormalization
public import TauCeti.Geometry.Symplectic.Annulus.Strip.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Symplectic.Annulus.AreaCorrection
import TauCeti.Geometry.Symplectic.Annulus.FixedPoints
import TauCeti.Geometry.Symplectic.Annulus.Strip.Extension
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Instances.AddCircle.Annulus

/-!
# Area-preserving isotopies of the strip

Let `S = ℝ × [0, 1]` be the strip covering the closed annulus `(ℝ / ℤ) × [0, 1]`, and let
`ρ dx ∧ dy` be a smooth positive area form on `S`, invariant under the deck translation
`(x, y) ↦ (x + 1, y)`. This file proves that a lift `f` to `S` of a diffeomorphism of the annulus
which preserves `ρ dx ∧ dy` and each boundary circle is joined to the identity by a smooth isotopy
through lifts of diffeomorphisms *with the same two properties*
(`TauCeti.exists_isotopy_strip_mul_det_fderiv_eq`). The isotopy ends at the given lift `f`, not
only at a deck translate of it, and it is not assumed to be Hamiltonian.

For `dx ∧ dy`, start from any smooth isotopy from the identity to `f`
(`TauCeti.exists_isotopy_strip_eqOn`) and correct each of its maps by Moser's method
(`TauCeti.exists_det_fderiv_comp_eq_one_of_bijOn`). The correction is the identity where the map
already preserves area, so the endpoints do not change
(`TauCeti.exists_isotopy_strip_det_fderiv_eq_one`). A general density is reduced to `dx ∧ dy` by
conjugating with the density normalization `TauCeti.stripDensityNormalization ρ`, which pulls
`a dx ∧ dy` back to `ρ dx ∧ dy` for a constant `a > 0`.

## Main results

* `TauCeti.IsStripDiffeomorph.symm`: the inverse of a homeomorphism of the plane restricting to a
  lift of a diffeomorphism of the annulus restricts to such a lift.
* `TauCeti.isStripDiffeomorph_stripDensityNormalization`: the density normalization restricts to
  such a lift.
* `TauCeti.exists_isotopy_strip_det_fderiv_eq_one`: the correction of an isotopy of the strip, from
  the identity to a map preserving `dx ∧ dy`, to one through maps preserving `dx ∧ dy`.
* `TauCeti.exists_isotopy_strip_mul_det_fderiv_eq`: a lift preserving `ρ dx ∧ dy` is isotopic to
  the identity through lifts preserving `ρ dx ∧ dy`.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965), 286–294.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

/-- If a homeomorphism `e` of the plane satisfies `TauCeti.IsStripDiffeomorph` and its inverse is
differentiable at the points of the strip, then its inverse satisfies
`TauCeti.IsStripDiffeomorph`. -/
theorem IsStripDiffeomorph.symm {e : ℝ × ℝ ≃ₜ ℝ × ℝ} (he : IsStripDiffeomorph e)
    (hd : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, DifferentiableAt ℝ e.symm p) :
    IsStripDiffeomorph e.symm := by
  have hmaps : MapsTo e.symm (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := he.surjOn hp
    simpa using hq
  -- By the deck translation, `e` maps each boundary line onto itself.
  have hline {y : ℝ} (hy : ∀ x, (e (x, y)).2 = y) (x : ℝ) : (e.symm (x, y)).2 = y := by
    obtain ⟨q, hq, hqx⟩ := (image_setOf_snd_eq_of_apply_add (F := e) one_ne_zero
      (fun ⟨a, b⟩ ↦ by simpa [Prod.ext_iff] using he.add_int (a, b) 1) (by fun_prop) hy).ge
      (show ((x, y) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 = y} from rfl)
    rw [← hqx, e.symm_apply_apply]
    exact hq
  refine ⟨⟨fun p k ↦ ?_, hmaps, e.symm.injective.injOn, fun p hp ↦ ?_⟩, fun p hp ↦ ?_,
    hline he.snd_mk_zero, hline he.snd_mk_one⟩
  · rw [e.symm_apply_eq, he.add_int, e.apply_symm_apply]
  · refine (ContinuousLinearMap.isInvertible_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ?_)
    exact det_fderiv_ne_zero_of_eqOn_comp_id (S := univ) uniqueDiffWithinAt_univ (hd p hp)
      (differentiableAt_of_isInvertible_fderiv (he.isInvertible _ (hmaps hp)))
      (fun q _ ↦ e.apply_symm_apply q) (mem_univ p)
  · exact ⟨e p, he.mapsTo hp, e.symm_apply_apply p⟩

/-- A smooth family of maps satisfying `TauCeti.IsStripDiffeomorph` which starts at the identity
has positive Jacobian determinants on the strip. -/
theorem IsStripDiffeomorph.det_fderiv_pos {k : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hk : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ k q.1 q.2) (hS : ∀ t, IsStripDiffeomorph (k t))
    (h0 : k 0 = id) (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    0 < (fderiv ℝ (k t) p).det :=
  det_pos_of_continuous_of_forall_det_ne_zero (A := fun s ↦ fderiv ℝ (k s) p)
    (ContDiff.fderiv (f := fun s x ↦ k s x) (g := fun _ ↦ p) (n := 0) hk contDiff_const
      (by norm_num)).continuous
    (fun s ↦ ((ContinuousLinearMap.isInvertible_iff_isUnit_det _).1
      ((hS s).isInvertible p hp)).ne_zero)
    (x₀ := 0) (by simp [h0]) t

/-- **The area-preserving correction of an isotopy of the strip.** Let `k t`, `t ∈ ℝ`, be maps of
the plane, jointly smooth in `(t, p)`, which restrict to lifts of diffeomorphisms of the closed
annulus preserving each boundary circle, with `k 0 = id`. If `k 1` preserves `dx ∧ dy` on the strip,
then there is such a family `K t` with the same endpoints on the strip, all of whose maps preserve
`dx ∧ dy` there. -/
theorem exists_isotopy_strip_det_fderiv_eq_one {k : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hk : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ k q.1 q.2) (hS : ∀ t, IsStripDiffeomorph (k t))
    (h0 : k 0 = id) (h1 : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (k 1) p).det = 1) :
    ∃ K : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ K q.1 q.2) ∧ K 0 = id ∧
      EqOn (K 1) (k 1) (univ ×ˢ Icc 0 1) ∧ (∀ t, IsStripDiffeomorph (K t)) ∧
      ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (K t) p).det = 1 := by
  obtain ⟨ψ, hψ, -, hψid, hψdeck, hψt⟩ := exists_det_fderiv_comp_eq_one_of_bijOn (r := ⊤) le_top
    (h := k) (by simpa [uncurry_def] using hk) (fun t p ↦ by simpa using (hS t).add_int p 1)
    (fun t _ ↦ (hS t).bijOn)
    fun t _ p hp ↦ IsStripDiffeomorph.det_fderiv_pos (hk.of_le (by simp)) hS h0 t hp
  -- The correction is only controlled for `t ∈ [0, 1]`; reparametrize by `smoothTransition`.
  have hτ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hψS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsStripDiffeomorph (ψ t) := by
    obtain ⟨hbot, htop, hbij, -, -⟩ := hψt t ht
    refine ⟨⟨fun p n ↦ ?_, hbij.mapsTo, hbij.injOn, fun p _ ↦ ?_⟩, hbij.surjOn, hbot, htop⟩
    · exact apply_add_intCast_of_apply_add_on_band (J := univ) (fun q _ ↦ hψdeck t q) n
        (mem_univ _)
    · simpa [mfderiv_eq_fderiv] using (ψ t).isInvertible_mfderiv (by simp) (x := p)
  have hψ0 : ⇑(ψ 0) = id := hψid 0 fun p ↦ by simp [h0]
  refine ⟨fun t ↦ k (Real.smoothTransition t) ∘ ψ (Real.smoothTransition t), ?_, ?_, ?_,
    fun t ↦ (hS _).comp (hψS _ (hτ t)), fun t ↦ (hψt _ (hτ t)).2.2.2.1⟩
  · have hτs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact hk.comp (hτs.prodMk (hψ.comp (hτs.prodMk contDiff_snd)))
  · simp [h0, hψ0]
  · intro p hp
    simp [(hψt 1 (by simp)).2.2.2.2 h1 hp]

section Density

variable {ρ : ℝ × ℝ → ℝ} {c : ℝ}

/-- The density normalization `Φ` of a density `ρ` on the plane, `C¹`, `1`-periodic in `x` and
bounded below by a positive constant, restricts to a lift of a diffeomorphism of the closed annulus
preserving each boundary circle. -/
theorem isStripDiffeomorph_stripDensityNormalization (hρ : ContDiff ℝ 1 ρ)
    (hper : ∀ x y, ρ (x + 1, y) = ρ (x, y)) (hc : 0 < c) (hle : ∀ p, c ≤ ρ p) :
    IsStripDiffeomorph (stripDensityNormalization ρ) := by
  have hcρ := hρ.continuous.continuousOn (s := univ ×ˢ Icc 0 1)
  have hpos := density_pos_of_forall_le hc hle
  have hbij := bijOn_stripDensityNormalization hcρ (fun x y _ ↦ hper x y) hpos
  have hs := stripColumnMean_pos_of_forall hcρ hpos
  refine ⟨⟨fun p n ↦ ?_, hbij.mapsTo, hbij.injOn, fun p hp ↦ ?_⟩, hbij.surjOn,
    stripDensityNormalization_snd_mk_zero, fun x ↦ stripDensityNormalization_snd_mk_one (hs x).ne'⟩
  · exact apply_add_intCast_of_apply_add_on_band (J := univ)
      (fun q _ ↦ stripDensityNormalization_add_fst_of_forall hcρ hper
        (annulusArea_ne_zero_of_forall_le hcρ hc hle) q) n (mem_univ _)
  · exact (ContinuousLinearMap.isInvertible_iff_isUnit_det _).2 <| isUnit_iff_ne_zero.2
      (det_fderiv_stripDensityNormalization_pos hρ hpos
        (univ_prod_Icc_subset_stripDensityNormalizationSource hpos hp)).ne'

/-- If the density normalization `Φ` of `ρ` conjugates a map `u` of the plane to `v`, then `v`
preserves `dx ∧ dy` at `Φ p` exactly when `u` preserves `ρ dx ∧ dy` at `p`. -/
private theorem det_fderiv_eq_one_iff_of_stripDensityNormalization_conj (hρ : ContDiff ℝ 1 ρ)
    (hper : ∀ x y, ρ (x + 1, y) = ρ (x, y)) (hc : 0 < c) (hle : ∀ p, c ≤ ρ p)
    {u v : ℝ × ℝ → ℝ × ℝ} (huv : stripDensityNormalization ρ ∘ u = v ∘ stripDensityNormalization ρ)
    (hu : Differentiable ℝ u) (huS : MapsTo u (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hv : Differentiable ℝ v) {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    (fderiv ℝ v (stripDensityNormalization ρ p)).det = 1 ↔
      ρ (u p) * (fderiv ℝ u p).det = ρ p := by
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hq := (isStripDiffeomorph_stripDensityNormalization hρ hper hc hle).mapsTo hp
  rw [← (hv _).fderivWithin (hS _ hq), ← (hu p).fderivWithin (hS p hp)]
  exact det_fderivWithin_eq_one_iff_of_stripDensityNormalization_conj hρ.contDiffOn
    (density_pos_of_forall_le hc hle) huS (fun q _ ↦ congrFun huv q) hp
    (hu p).differentiableWithinAt (hv _).differentiableWithinAt

/-- **Area-preserving diffeomorphisms of the closed annulus are isotopic to the identity through
area-preserving diffeomorphisms**, in lifted form. Let `ρ` be a smooth positive density on the strip
`S = ℝ × [0, 1]`, `1`-periodic in `x`. Let `f` be a smooth injective map of `S` into itself,
commuting with the deck translation `(x, y) ↦ (x + 1, y)`, preserving each boundary line and the
area form `ρ dx ∧ dy`: a lift of a smooth diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]`
preserving `ρ dx ∧ dy` and each boundary circle. Then there are maps `H t` of the plane, jointly
smooth in `(t, p)`, with `H 0 = id` and `H 1 = f` on `S`, each of which restricts to a lift of a
diffeomorphism of the closed annulus preserving `ρ dx ∧ dy` and each boundary circle. The isotopy
ends at the given lift `f`, not only at a deck translate of it. -/
theorem exists_isotopy_strip_mul_det_fderiv_eq {f : ℝ × ℝ → ℝ × ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (univ ×ˢ Icc 0 1))
    (hper : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, ρ (x + 1, y) = ρ (x, y))
    (hpos : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, 0 < ρ (x, y))
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, f (p + (1, 0)) = f p + (1, 0))
    (hmaps : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn f (univ ×ˢ Icc 0 1))
    (h₀ : ∀ x : ℝ, (f (x, 0)).2 = 0) (h₁ : ∀ x : ℝ, (f (x, 1)).2 = 1)
    (hdet : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ρ (f p) * (fderivWithin ℝ f (univ ×ˢ Icc 0 1) p).det = ρ p) :
    ∃ H : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) ∧ H 0 = id ∧
      EqOn (H 1) f (univ ×ˢ Icc 0 1) ∧ (∀ t, IsStripDiffeomorph (H t)) ∧
      ∀ t, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, ρ (H t p) * (fderiv ℝ (H t) p).det = ρ p := by
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  -- Replace `ρ` by a density on the plane, bounded below; both agree on the strip.
  obtain ⟨ρ', hρ', hper', ⟨c, hc, hle⟩, hρρ'⟩ :=
    exists_contDiff_periodic_le_eqOn_univ_prod_Icc hρ hper hpos
  have hρ₁ : ContDiff ℝ 1 ρ' := hρ'.of_le (by simp)
  have hpos' := density_pos_of_forall_le hc hle
  let Φ := stripDensityNormalizationHomeomorph hρ₁ (fun x y _ ↦ hper' x y) hc hle
  have hΦc : ContDiff ℝ ∞ Φ := by
    simpa [Φ] using contDiff_stripDensityNormalization_of_forall hρ' hpos'
  have hΦc' : ContDiff ℝ ∞ Φ.symm := contDiff_stripDensityNormalizationHomeomorph_symm hρ'
  have hΦ : IsStripDiffeomorph Φ := by
    simpa [Φ] using isStripDiffeomorph_stripDensityNormalization hρ₁ hper' hc hle
  have hΦ' : IsStripDiffeomorph Φ.symm :=
    hΦ.symm fun p _ ↦ hΦc'.differentiable (by simp) p
  -- An isotopy `h` from the identity to `f`, not yet preserving area, and its conjugate by `Φ`.
  obtain ⟨h, hh, hh0, hh1, hhS⟩ := exists_isotopy_strip_eqOn hf hdeck hmaps hinj
    (fun p hp ↦ (ContinuousLinearMap.isInvertible_iff_isUnit_det _).2 <|
      isUnit_iff_ne_zero.2 fun h0 ↦ (hpos p.1 p.2 hp.2).ne'
        (by simpa [h0] using (hdet p hp).symm)) h₀ h₁
  have hconj {u v : ℝ × ℝ → ℝ × ℝ} (huv : Φ ∘ u = v ∘ Φ) (hu : Differentiable ℝ u)
      (huS : MapsTo u (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hv : Differentiable ℝ v)
      {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      (fderiv ℝ v (Φ p)).det = 1 ↔ ρ (u p) * (fderiv ℝ u p).det = ρ p := by
    rw [← hρρ' hp, ← hρρ' (huS hp)]
    simpa [Φ] using det_fderiv_eq_one_iff_of_stripDensityNormalization_conj hρ₁ hper' hc hle
      (by simpa [Φ] using huv) hu huS hv hp
  have hslice {u : ℝ → ℝ × ℝ → ℝ × ℝ} (hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2) (t : ℝ) :
      Differentiable ℝ (u t) :=
    (hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp)
  have hk : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ (Φ ∘ h q.1 ∘ Φ.symm) q.2 :=
    hΦc.comp (hh.comp (contDiff_fst.prodMk (hΦc'.comp contDiff_snd)))
  obtain ⟨K, hK, hK0, hK1, hKS, hKdet⟩ := exists_isotopy_strip_det_fderiv_eq_one hk
    (fun t ↦ hΦ.comp ((hhS t).comp hΦ')) (by ext p <;> simp [hh0]) fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := hΦ.surjOn hq
      refine (hconj (u := h 1) (v := Φ ∘ h 1 ∘ Φ.symm) (by ext q <;> simp)
        (hslice hh 1) (hhS 1).mapsTo (hslice (u := fun t ↦ Φ ∘ h t ∘ Φ.symm) hk 1) hp).2 ?_
      rw [← (hslice hh 1 p).fderivWithin (hS p hp), fderivWithin_congr hh1 (hh1 hp), hh1 hp]
      exact hdet p hp
  -- Conjugate the corrected isotopy back.
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ (Φ.symm ∘ K q.1 ∘ Φ) q.2 :=
    hΦc'.comp (hK.comp (contDiff_fst.prodMk (hΦc.comp contDiff_snd)))
  have hHS (t : ℝ) := hΦ'.comp ((hKS t).comp hΦ)
  refine ⟨fun t ↦ Φ.symm ∘ K t ∘ Φ, hH, by ext p <;> simp [hK0], fun p hp ↦ ?_, hHS,
    fun t p hp ↦ ?_⟩
  · simp [hK1 (hΦ.mapsTo hp), hh1 hp]
  · exact (hconj (u := Φ.symm ∘ K t ∘ Φ) (by ext q <;> simp)
      (hslice (u := fun t ↦ Φ.symm ∘ K t ∘ Φ) hH t) (hHS t).mapsTo (hslice hK t) hp).1
      (hKdet t _ (hΦ.mapsTo hp))

end Density

end TauCeti
