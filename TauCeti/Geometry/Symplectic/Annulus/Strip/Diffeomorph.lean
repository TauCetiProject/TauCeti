/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.BoundaryInterpolation
public import TauCeti.Geometry.Symplectic.Annulus.Strip.Normalization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Instances.AddCircle.Annulus

/-!
# Lifts of diffeomorphisms of the closed annulus

A diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` preserving orientation and each boundary
circle lifts to a map of the strip `S = ℝ × [0, 1]`. The predicate `TauCeti.IsStripDiffeomorph`
collects the conditions on a map of the plane which restricts to such a lift: it commutes with the
deck translations `(x, y) ↦ (x + k, y)`, maps `S` bijectively onto itself and each boundary line
into itself, and has invertible differential at the points of `S`. Nothing is required off `S`
except the commutation with the deck translations, so the predicate is suited to families of maps
of the plane which are only controlled on the strip.

## Main definitions

* `TauCeti.heightConj`: the conjugate of a map of the plane by an affine change of the height.
* `TauCeti.IsStripDiffeomorph`: the maps of the plane restricting to lifts of diffeomorphisms of
  the closed annulus which preserve each boundary circle.

## Main results

* `TauCeti.IsStripDiffeomorph.comp`: these maps are closed under composition.
* `TauCeti.IsStripDiffeomorph.congr`: the predicate depends only on the restriction to the strip,
  among differentiable maps commuting with the deck translations.
* `TauCeti.IsStripDiffeomorph.stripBoundaryInterpolation`: the boundary interpolation of two
  circle lifts with positive derivative is such a map.
* `TauCeti.IsStripDiffeomorph.heightConj`: so is, after an affine change of the height, a
  bijective map of the plane which preserves the height off a band `a < y < a + c`.
-/

public section

noncomputable section

open Set Function

namespace TauCeti

variable {f g : ℝ × ℝ → ℝ × ℝ}

/-- A map of the plane commuting with the deck translations `(x, y) ↦ (x + k, y)`, `k ∈ ℤ`,
mapping the strip `ℝ × [0, 1]` bijectively onto itself and each of its boundary lines into itself,
with invertible differential at every point of the strip: a lift of a diffeomorphism of the closed
annulus preserving each boundary circle, extended to the plane. -/
structure IsStripDiffeomorph (f : ℝ × ℝ → ℝ × ℝ) : Prop extends IsStripImmersion f where
  surjOn : SurjOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)
  snd_mk_zero : ∀ x : ℝ, (f (x, 0)).2 = 0
  snd_mk_one : ∀ x : ℝ, (f (x, 1)).2 = 1

/-- A map satisfying `TauCeti.IsStripDiffeomorph` maps the strip bijectively onto itself. -/
theorem IsStripDiffeomorph.bijOn (hf : IsStripDiffeomorph f) :
    BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
  ⟨hf.mapsTo, hf.injOn, hf.surjOn⟩

/-- Differentiable maps satisfying `TauCeti.IsStripDiffeomorph` are closed under composition. -/
theorem IsStripDiffeomorph.comp (hf : IsStripDiffeomorph f) (hg : IsStripDiffeomorph g)
    (hfd : Differentiable ℝ f) (hgd : Differentiable ℝ g) : IsStripDiffeomorph (f ∘ g) where
  toIsStripImmersion := hf.toIsStripImmersion.comp hg.toIsStripImmersion hfd hgd
  surjOn := hf.surjOn.comp hg.surjOn
  snd_mk_zero x := by
    rw [comp_apply, ← Prod.mk.eta (p := g (x, 0)), hg.snd_mk_zero, hf.snd_mk_zero]
  snd_mk_one x := by
    rw [comp_apply, ← Prod.mk.eta (p := g (x, 1)), hg.snd_mk_one, hf.snd_mk_one]

/-- Among differentiable maps commuting with the deck translations, `TauCeti.IsStripDiffeomorph`
depends only on the restriction to the strip. -/
theorem IsStripDiffeomorph.congr (hf : IsStripDiffeomorph f) (hfd : Differentiable ℝ f)
    (hgd : Differentiable ℝ g)
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0))
    (h : EqOn g f (univ ×ˢ Icc 0 1)) : IsStripDiffeomorph g where
  add_int := hg
  mapsTo := hf.mapsTo.congr h.symm
  injOn := hf.injOn.congr h.symm
  isInvertible p hp := by
    have hS := (uniqueDiffOn_univ (E := ℝ)).prod uniqueDiffOn_Icc_zero_one p hp
    rw [← (hgd p).fderivWithin hS, fderivWithin_congr h (h hp), (hfd p).fderivWithin hS]
    exact hf.isInvertible p hp
  surjOn := hf.surjOn.congr h.symm
  snd_mk_zero x := by rw [h ⟨mem_univ x, left_mem_Icc.2 zero_le_one⟩, hf.snd_mk_zero]
  snd_mk_one x := by rw [h ⟨mem_univ x, right_mem_Icc.2 zero_le_one⟩, hf.snd_mk_one]

/-- The boundary interpolation `B_t`, `t ∈ [0, 1]`, of two differentiable circle lifts with
positive derivatives satisfies `TauCeti.IsStripDiffeomorph`. -/
theorem IsStripDiffeomorph.stripBoundaryInterpolation {b₀ b₁ : CircleDeg1Lift}
    (hb₀ : Differentiable ℝ b₀) (hb₁ : Differentiable ℝ b₁) (h₀ : ∀ x, 0 < deriv b₀ x)
    (h₁ : ∀ x, 0 < deriv b₁ x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsStripDiffeomorph (stripBoundaryInterpolation b₀ b₁ t) := by
  have hbij := bijOn_stripBoundaryInterpolation b₀ b₁ hb₀.continuous hb₁.continuous
    (strictMono_of_deriv_pos h₀) (strictMono_of_deriv_pos h₁) ht
  refine ⟨⟨fun p k ↦ ?_, hbij.mapsTo, hbij.injOn, fun p hp ↦ ?_⟩, hbij.surjOn, by simp, by simp⟩
  · rw [← stripBoundaryInterpolation_mk_add_int, Prod.add_def, add_zero]
  · have hd : DifferentiableAt ℝ (TauCeti.stripBoundaryInterpolation b₀ b₁ t) p := by
      refine .prodMk (f₁ := fun q ↦ (TauCeti.stripBoundaryInterpolation b₀ b₁ t q).1)
        (f₂ := fun q ↦ (TauCeti.stripBoundaryInterpolation b₀ b₁ t q).2) ?_ ?_ <;>
      · simp only [stripBoundaryInterpolation_fst, stripBoundaryInterpolation_snd]
        fun_prop
    set L := fderiv ℝ (TauCeti.stripBoundaryInterpolation b₀ b₁ t) p
    have hs := stripBoundaryInterpolationSlope_pos b₀ b₁ h₀ h₁ ht hp.2 p.1
    -- The differential preserves the height, and is multiplication by the slope on `ℝ × {0}`.
    have hsnd (v : ℝ × ℝ) : (L v).2 = v.2 := by
      have h := (hd.hasFDerivAt.snd.congr_of_eventuallyEq (f₁ := Prod.snd)
        (.of_forall fun q ↦ by simp)).unique hasFDerivAt_snd
      exact congr($h v)
    have hfst : (L (1, 0)).1 = stripBoundaryInterpolationSlope b₀ b₁ t p.2 p.1 := by
      have h := (hd.hasFDerivAt.fst.comp_hasDerivAt p.1
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)))
      exact h.unique (hasDerivAt_stripBoundaryInterpolation_fst b₀ b₁ (hb₀ _) (hb₁ _) t p.2)
    have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦ by
      have hv2 : v.2 = 0 := by rw [← hsnd, hv, Prod.snd_zero]
      have hv1 : v = v.1 • (1, 0) := Prod.ext (by simp) (by simp [hv2])
      rw [hv1, map_smul] at hv
      have := congrArg Prod.fst hv
      rw [Prod.smul_fst, hfst, Prod.fst_zero, smul_eq_mul, mul_eq_zero_iff_right hs.ne'] at this
      rw [hv1, this, zero_smul]
    exact (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2 hinj

/-! ### Changing the height -/

/-- The conjugate `A⁻¹ ∘ F ∘ A` of a map `F` of the plane by the affine change of height
`A (x, y) = (x, a + c y)`, which carries the strip `ℝ × [0, 1]` to `ℝ × [a, a + c]` when
`0 < c`. -/
def heightConj (a c : ℝ) (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((F (p.1, a + c * p.2)).1, c⁻¹ * ((F (p.1, a + c * p.2)).2 - a))

/-- The defining formula of the conjugate. -/
theorem heightConj_apply (a c : ℝ) (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    heightConj a c F p = ((F (p.1, a + c * p.2)).1, c⁻¹ * ((F (p.1, a + c * p.2)).2 - a)) :=
  (rfl)

/-- Conjugating by the identity change of height does nothing. -/
@[simp]
theorem heightConj_zero_one (F : ℝ × ℝ → ℝ × ℝ) : heightConj 0 1 F = F := by
  ext p <;> simp [heightConj_apply]

/-- The conjugate of the identity is the identity. -/
theorem heightConj_id (a : ℝ) {c : ℝ} (hc : c ≠ 0) : heightConj a c id = id := by
  ext p <;> simp [heightConj_apply, hc]

/-- The conjugate is jointly as smooth as the parameters and the family of maps. -/
theorem _root_.ContDiff.heightConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {a c : E → ℝ} {F : E → ℝ × ℝ → ℝ × ℝ} (ha : ContDiff ℝ n a)
    (hc : ContDiff ℝ n c) (hc0 : ∀ t, c t ≠ 0)
    (hF : ContDiff ℝ n fun q : E × ℝ × ℝ ↦ F q.1 q.2) :
    ContDiff ℝ n fun q : E × ℝ × ℝ ↦ heightConj (a q.1) (c q.1) (F q.1) q.2 := by
  have h : ContDiff ℝ n fun q : E × ℝ × ℝ ↦ F q.1 (q.2.1, a q.1 + c q.1 * q.2.2) :=
    hF.comp (g := fun q : E × ℝ × ℝ ↦ F q.1 q.2)
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        ((ha.comp contDiff_fst).add ((hc.comp contDiff_fst).mul contDiff_snd.snd))))
  exact h.fst.prodMk (((hc.comp contDiff_fst).inv fun q ↦ hc0 q.1).mul
    (h.snd.sub (ha.comp contDiff_fst)))

/-- A bijective map preserving the height off the band `a < y < b` and commuting with the deck
translations preserves that band. -/
private theorem snd_apply_mem_Ioo_iff {F : ℝ × ℝ → ℝ × ℝ} (hF : Continuous F)
    (hdeck : ∀ (p : ℝ × ℝ) (k : ℤ), F (p + ((k : ℝ), 0)) = F p + ((k : ℝ), 0))
    (hinj : Injective F) {a b : ℝ} (hout : ∀ p : ℝ × ℝ, p.2 ∉ Ioo a b → (F p).2 = p.2)
    (p : ℝ × ℝ) : (F p).2 ∈ Ioo a b ↔ p.2 ∈ Ioo a b := by
  refine ⟨fun h ↦ by_contra fun hp ↦ hp (hout p hp ▸ h), fun hp ↦ by_contra fun h ↦ ?_⟩
  -- The horizontal line through `F p` is mapped onto itself, so `p` lies on it.
  have hline := image_setOf_snd_eq_of_apply_add (F := F) one_ne_zero
    (fun q ↦ by simpa [Prod.ext_iff, Prod.add_def] using hdeck q 1) (y := (F p).2)
    (by fun_prop) (fun x ↦ hout _ h)
  obtain ⟨q, hq, hqp⟩ := hline.symm.subset (show F p ∈ {q : ℝ × ℝ | q.2 = (F p).2} from rfl)
  rw [hinj hqp] at hq
  exact h (hq ▸ hp)

/-- Let `F` be a differentiable bijection of the plane with invertible differentials, commuting
with the deck translations and preserving the height off the band `a < y < a + c`. Then its
conjugate by `(x, y) ↦ (x, a + c y)` satisfies `TauCeti.IsStripDiffeomorph`. -/
theorem IsStripDiffeomorph.heightConj {F : ℝ × ℝ → ℝ × ℝ} (hF : Differentiable ℝ F)
    (hdeck : ∀ (p : ℝ × ℝ) (k : ℤ), F (p + ((k : ℝ), 0)) = F p + ((k : ℝ), 0))
    (hbij : Bijective F) (hinv : ∀ p, (fderiv ℝ F p).IsInvertible) {a c : ℝ} (hc : 0 < c)
    (hout : ∀ p : ℝ × ℝ, p.2 ∉ Ioo a (a + c) → (F p).2 = p.2) :
    IsStripDiffeomorph (heightConj a c F) := by
  have hc' := hc.ne'
  have hIoo := snd_apply_mem_Ioo_iff hF.continuous hdeck hbij.1 hout
  have hIcc (p : ℝ × ℝ) : (F p).2 ∈ Icc a (a + c) ↔ p.2 ∈ Icc a (a + c) := by
    by_cases hp : p.2 ∈ Ioo a (a + c)
    · exact iff_of_true (Ioo_subset_Icc_self ((hIoo p).2 hp)) (Ioo_subset_Icc_self hp)
    · rw [hout p hp]
  have hband (y : ℝ) : a + c * y ∈ Icc a (a + c) ↔ y ∈ Icc (0 : ℝ) 1 := by
    simp [mul_nonneg_iff_of_pos_left hc, mul_le_iff_le_one_right hc]
  have hsnd (p : ℝ × ℝ) : a + c * (TauCeti.heightConj a c F p).2 = (F (p.1, a + c * p.2)).2 := by
    simp [TauCeti.heightConj, hc']
  refine ⟨⟨fun p k ↦ ?_, fun p hp ↦ ⟨mem_univ _, ?_⟩, fun p _ q _ h ↦ ?_, fun p _ ↦ ?_⟩,
    fun q hq ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := hdeck (p.1, a + c * p.2) k
    simp only [Prod.mk_add_mk, add_zero] at h
    simp [TauCeti.heightConj, h]
  · rw [← hband, hsnd, hIcc, hband]
    exact hp.2
  · have h' : F (p.1, a + c * p.2) = F (q.1, a + c * q.2) :=
      Prod.ext (by simpa [TauCeti.heightConj] using congrArg Prod.fst h)
        (by rw [← hsnd, ← hsnd, h])
    simpa [Prod.ext_iff, hc'] using hbij.1 h'
  · -- The conjugating map is a linear equivalence `e` followed by a translation.
    let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc'))
    have he : TauCeti.heightConj a c F = fun p ↦ e.symm (F (e p + (0, a)) - (0, a)) := by
      funext p
      rw [eq_comm, e.symm_apply_eq]
      ext <;> simp [TauCeti.heightConj, e, add_comm, Units.smul_def, hc']
    have h : HasFDerivAt (fun p ↦ e.symm (F (e p + (0, a)) - (0, a))) _ p :=
      e.symm.hasFDerivAt.comp p
        (((hF _).hasFDerivAt.comp p (e.hasFDerivAt.add_const (0, a))).sub_const (0, a))
    rw [he, h.fderiv]
    simpa using hinv _
  · obtain ⟨p, hp⟩ := hbij.2 (q.1, a + c * q.2)
    have hpq : a + c * ((p.2 - a) / c) = p.2 := by field_simp; ring
    refine ⟨(p.1, (p.2 - a) / c), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← hband, hpq, ← hIcc, hp, hband]
      exact hq.2
    · simp [TauCeti.heightConj, hpq, hp, hc']
  · simp [TauCeti.heightConj, hout]
  · simp [TauCeti.heightConj, hout, hc']

end TauCeti
