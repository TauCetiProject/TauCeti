/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Symplectic.Annulus.Collar.JetRemoval
import TauCeti.Geometry.Symplectic.Annulus.Collar.Straightening

/-!
# Normalizing a diffeomorphism of the strip near both boundary lines

Let `h` be a diffeomorphism of the closed strip `S = ℝ × [0, 1]` commuting with the deck
translation `(x, y) ↦ (x + 1, y)` and fixing both boundary lines `y = 0` and `y = 1` pointwise,
such as the lift of a diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` fixing both boundary
circles pointwise. This file deforms `h`, through diffeomorphisms of the strip of the same kind,
into a map equal to the identity on collars `ℝ × [0, δ]` and `ℝ × [1 - δ, 1]` of the two lines
(`TauCeti.exists_isotopy_eq_self_on_strip_collars`). The deformation does not move `h` away from
the boundary: for a prescribed `η > 0` every map of the family agrees with `h` on the band
`η ≤ y ≤ 1 - η`.

The deformation runs in three stages, joined by smooth changes of time
(`Real.smoothTransition`), so the whole family is `C^n` jointly in the time and the point.

* **Jet removal.** Precomposing with the jet corrections of
  `TauCeti.exists_stripJetCorrection_hasFDerivAt_comp_one`, first along the line `y = 0` and then,
  after conjugating by the reflection `(x, y) ↦ (x, 1 - y)`, along the line `y = 1`, deforms `h`
  into a map tangent to the identity along both lines. Each correction is the identity outside a
  thin collar of its line, so the two do not interfere.
* **Straightening near `y = 0`.** The collar straightening `TauCeti.stripCollarStraightening`
  with a smooth bump as profile, injective on the strip by
  `TauCeti.exists_pos_forall_injOn_stripCollarStraightening`, deforms that map into one equal to
  the identity near `y = 0`, without changing it near `y = 1`.
* **Straightening near `y = 1`.** The same deformation, conjugated by the reflection, makes the
  map equal to the identity near `y = 1` too.

Every stage consists of maps commuting with the deck translations, fixing both lines pointwise,
injective on the strip, with invertible differential there. Such a continuous map maps the strip
onto itself (`TauCeti.bijOn_univ_prod_Icc_of_injOn`): it maps the open strip `ℝ × (0, 1)` onto a
subset of itself which is open, by invariance of domain, and closed in it, since modulo the deck
translations the strip is compact (`TauCeti.isClosed_image_univ_prod_Icc`). So the family runs
through diffeomorphisms of the strip.

In the proof that a diffeomorphism of the closed annulus preserving orientation and each boundary
component is isotopic to the identity, this makes the map the identity near both boundary circles.
Once it is also the identity near a segment `{0} × [0, 1]` joining them, it is a diffeomorphism of
the square equal to the identity near the boundary, to which Smale's theorem applies.

## Main results

* `TauCeti.isClosed_image_univ_prod_Icc`: a continuous map commuting with the deck translations
  maps the strip onto a closed set.
* `TauCeti.bijOn_univ_prod_Icc_of_injOn`: a continuous map commuting with the deck translations,
  fixing both boundary lines and injective on the strip maps the strip bijectively onto itself.
* `TauCeti.exists_isotopy_eq_self_on_strip_collars`: the deformation of a diffeomorphism of the
  strip fixing both boundary lines into one equal to the identity near them.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626
  (diffeomorphisms of the square that are the identity near the boundary).
* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace TauCeti

/-! ### Maps of the strip onto itself -/

/-- A continuous map of the plane commuting with the deck translations `(x, y) ↦ (x + k, y)`,
`k ∈ ℤ`, maps the strip `ℝ × [0, 1]` onto a closed set. -/
theorem isClosed_image_univ_prod_Icc {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0)) :
    IsClosed (f '' (univ ×ˢ Icc 0 1)) := by
  -- The horizontal displacement `(f p).1 - p.1` is bounded on the strip.
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, |(f p).1 - p.1| ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).image
      (continuous_fst.comp hf)).isBounded.exists_norm_le
    refine ⟨C + 1, fun p hp ↦ ?_⟩
    have hK : p + (((-⌊p.1⌋ : ℤ) : ℝ), 0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨fst_add_neg_floor_mem p, by simpa using hp.2⟩
    have h₁ := abs_le.1 (hC _ (mem_image_of_mem _ hK))
    have h₂ := fst_add_neg_floor_mem p
    have h₃ := congrArg Prod.fst (hper (p + (((-⌊p.1⌋ : ℤ) : ℝ), 0)) ⌊p.1⌋)
    rw [show p + (((-⌊p.1⌋ : ℤ) : ℝ), 0) + ((⌊p.1⌋ : ℝ), 0) = p by ext <;> simp] at h₃
    simp only [comp_apply, Prod.fst_add, Int.cast_neg, mem_Icc] at h₁ h₂ h₃
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  refine isClosed_of_closure_subset fun q hq ↦ ?_
  -- Near `q`, the image of the strip is the image of a compact piece of it.
  set K := Icc (q.1 - C - 1) (q.1 + C + 1) ×ˢ Icc (0 : ℝ) 1
  have hsub : Metric.ball q 1 ∩ f '' (univ ×ˢ Icc 0 1) ⊆ f '' K := by
    rintro _ ⟨hb, p, hp, rfl⟩
    have hd : |(f p).1 - q.1| < 1 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hb
      exact hb.1
    have := abs_le.1 (hC p hp)
    have := abs_lt.1 hd
    exact ⟨p, mem_prod.2 ⟨⟨by linarith, by linarith⟩, hp.2⟩, rfl⟩
  have hq' := closure_mono hsub
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hq⟩)
  rw [((isCompact_Icc.prod isCompact_Icc).image hf).isClosed.closure_eq] at hq'
  exact image_mono (fun p (hp : p ∈ K) ↦ (⟨mem_univ _, hp.2⟩ : p ∈ univ ×ˢ Icc (0 : ℝ) 1)) hq'

/-- **Maps of the strip onto itself.** A continuous map of the plane commuting with the deck
translations, fixing both boundary lines `y = 0` and `y = 1` of the strip `ℝ × [0, 1]` pointwise
and mapping the strip injectively into itself, maps the strip bijectively onto itself. -/
theorem bijOn_univ_prod_Icc_of_injOn {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0))
    (h₀ : ∀ x : ℝ, f (x, 0) = (x, 0)) (h₁ : ∀ x : ℝ, f (x, 1) = (x, 1))
    (hmaps : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn f (univ ×ˢ Icc 0 1)) :
    BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) := by
  set S := univ ×ˢ Icc (0 : ℝ) 1
  set U := univ ×ˢ Ioo (0 : ℝ) 1
  have hUS : U ⊆ S := prod_mono subset_rfl Ioo_subset_Icc_self
  -- The points of the strip off the open strip lie on a boundary line, so are fixed.
  have hfix : ∀ p ∈ S, p ∉ U → f p = p := by
    rintro ⟨x, y⟩ hp hpU
    simp only [S, U, mem_prod, mem_univ, true_and, mem_Ioo, mem_Icc, not_and_or,
      not_lt] at hp hpU
    rcases hpU with hy | hy
    · rw [le_antisymm hy hp.1, h₀]
    · rw [le_antisymm hp.2 hy, h₁]
  -- By injectivity, `f` maps the open strip into itself.
  have hmapsU : MapsTo f U U := fun p hp ↦ by
    by_contra hfp
    have := hinj (hmaps (hUS hp)) (hUS hp) (hfix _ (hmaps (hUS hp)) hfp)
    rw [this] at hfp
    exact hfp hp
  -- By invariance of domain, the image of the open strip is open.
  have hopen : IsOpen (f '' U) := (isOpen_univ.prod isOpen_Ioo).image_of_continuousOn_of_injOn
    (E := ℝ × ℝ) (F := ℝ × ℝ) hf.continuousOn (hinj.mono hUS) rfl
  -- It is also closed in the open strip, since the image of the strip is closed.
  have hclosed : closure (f '' U) ∩ U ⊆ f '' U := by
    rintro q ⟨hq, hqU⟩
    obtain ⟨p, hp, rfl⟩ := (isClosed_image_univ_prod_Icc hf hper).closure_subset
      (closure_mono (image_mono hUS) hq)
    by_cases hpU : p ∈ U
    · exact mem_image_of_mem f hpU
    · rw [hfix p hp hpU] at hqU
      exact absurd hqU hpU
  have hmid : ((0 : ℝ), (1 / 2 : ℝ)) ∈ U := ⟨mem_univ _, by norm_num, by norm_num⟩
  have hsurjU : U ⊆ f '' U :=
    (convex_univ.prod (convex_Ioo (0 : ℝ) 1)).isPreconnected.subset_of_closure_inter_subset hopen
      ⟨_, hmapsU hmid, mem_image_of_mem f hmid⟩ hclosed
  refine ⟨hmaps, hinj, fun q hq ↦ ?_⟩
  by_cases hqU : q ∈ U
  · exact image_mono hUS (hsurjU hqU)
  · exact ⟨q, hq, hfix q hq hqU⟩

/-! ### The reflection of the strip -/

/-- The reflection `(x, y) ↦ (x, 1 - y)` of the plane, which exchanges the two boundary lines of
the strip. -/
private def stripFlip (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, 1 - p.2)

/-- The differential of `stripFlip`, the reflection `(a, b) ↦ (a, -b)`. -/
private def stripFlipL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem stripFlip_mk (x y : ℝ) : stripFlip (x, y) = (x, 1 - y) :=
  (rfl)

private theorem stripFlip_snd (p : ℝ × ℝ) : (stripFlip p).2 = 1 - p.2 :=
  (rfl)

private theorem stripFlip_stripFlip (p : ℝ × ℝ) : stripFlip (stripFlip p) = p := by
  simp [stripFlip]

private theorem stripFlip_add_int (p : ℝ × ℝ) (k : ℤ) :
    stripFlip (p + ((k : ℝ), 0)) = stripFlip p + ((k : ℝ), 0) := by
  ext <;> simp [stripFlip]

private theorem mapsTo_stripFlip :
    MapsTo stripFlip (univ ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ Icc (0 : ℝ) 1) := fun p hp ↦
  ⟨mem_univ _, by rw [stripFlip_snd]; exact ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩

private theorem contDiff_stripFlip {n : WithTop ℕ∞} : ContDiff ℝ n stripFlip := by
  unfold stripFlip
  fun_prop

private theorem hasFDerivAt_stripFlip (p : ℝ × ℝ) : HasFDerivAt stripFlip stripFlipL p :=
  (hasFDerivAt_fst.prodMk ((hasFDerivAt_const (1 : ℝ) p).sub hasFDerivAt_snd)).congr_fderiv
    (by ext <;> simp [stripFlipL])

private theorem stripFlipL_comp_stripFlipL :
    stripFlipL ∘L stripFlipL = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  ext <;> simp [stripFlipL]

private theorem isInvertible_stripFlipL : stripFlipL.IsInvertible :=
  .of_inverse stripFlipL_comp_stripFlipL stripFlipL_comp_stripFlipL

/-- Conjugating by the reflection conjugates the differential by its differential. -/
private theorem hasFDerivAt_stripFlip_comp_comp {f : ℝ × ℝ → ℝ × ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    {p : ℝ × ℝ} (hf : HasFDerivAt f f' (stripFlip p)) :
    HasFDerivAt (stripFlip ∘ f ∘ stripFlip) (stripFlipL ∘L f' ∘L stripFlipL) p :=
  (hasFDerivAt_stripFlip _).comp p (hf.comp p (hasFDerivAt_stripFlip p))

/-- The conjugate of a map tangent to the identity at `stripFlip p` is tangent to the identity
at `p`. -/
private theorem hasFDerivAt_stripFlip_comp_comp_id {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (stripFlip p)) :
    HasFDerivAt (stripFlip ∘ f ∘ stripFlip) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
  have := hasFDerivAt_stripFlip_comp_comp hf
  rwa [ContinuousLinearMap.id_comp, stripFlipL_comp_stripFlipL] at this

/-- Conjugating a jointly `C^n` family of maps by the reflection gives a jointly `C^n` family. -/
private theorem contDiff_stripFlip_comp_comp {n : WithTop ℕ∞} {F : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) :
    ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ (stripFlip ∘ F q.1 ∘ stripFlip) q.2 :=
  contDiff_stripFlip.comp (hF.comp (contDiff_fst.prodMk (contDiff_stripFlip.comp contDiff_snd)))

/-! ### Maps of the strip fixing both boundary lines -/

/-- The maps through which the deformation runs: maps of the plane commuting with the deck
translations, fixing both boundary lines of the strip pointwise, mapping the strip injectively
into itself, with invertible differential at every point of the strip. -/
private structure IsStripMap (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  add_int : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0)
  mk_zero : ∀ x : ℝ, f (x, 0) = (x, 0)
  mk_one : ∀ x : ℝ, f (x, 1) = (x, 1)
  mapsTo : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)
  injOn : InjOn f (univ ×ˢ Icc 0 1)
  isInvertible : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ f p).IsInvertible

private theorem IsStripMap.comp {f g : ℝ × ℝ → ℝ × ℝ} (hf : IsStripMap f) (hg : IsStripMap g)
    (hfd : Differentiable ℝ f) (hgd : Differentiable ℝ g) : IsStripMap (f ∘ g) where
  add_int p k := by simp only [comp_apply, hg.add_int, hf.add_int]
  mk_zero x := by simp only [comp_apply, hg.mk_zero, hf.mk_zero]
  mk_one x := by simp only [comp_apply, hg.mk_one, hf.mk_one]
  mapsTo := hf.mapsTo.comp hg.mapsTo
  injOn := hf.injOn.comp hg.injOn hg.mapsTo
  isInvertible p hp := by
    rw [fderiv_comp p (hfd _) (hgd p)]
    exact (hf.isInvertible _ (hg.mapsTo hp)).comp (hg.isInvertible p hp)

private theorem IsStripMap.stripFlip_comp_comp {f : ℝ × ℝ → ℝ × ℝ} (hf : IsStripMap f)
    (hfd : Differentiable ℝ f) : IsStripMap (stripFlip ∘ f ∘ stripFlip) where
  add_int p k := by simp only [comp_apply, stripFlip_add_int, hf.add_int]
  mk_zero x := by simp [stripFlip_mk, hf.mk_one]
  mk_one x := by simp [stripFlip_mk, hf.mk_zero]
  mapsTo := mapsTo_stripFlip.comp (hf.mapsTo.comp mapsTo_stripFlip)
  injOn := by
    have hinj : InjOn stripFlip (univ ×ˢ Icc (0 : ℝ) 1) := fun p _ q _ hpq ↦ by
      rw [← stripFlip_stripFlip p, hpq, stripFlip_stripFlip]
    exact hinj.comp (hf.injOn.comp hinj mapsTo_stripFlip) (hf.mapsTo.comp mapsTo_stripFlip)
  isInvertible p hp := by
    rw [(hasFDerivAt_stripFlip_comp_comp (hfd _).hasFDerivAt).fderiv]
    exact isInvertible_stripFlipL.comp
      ((hf.isInvertible _ (mapsTo_stripFlip hp)).comp isInvertible_stripFlipL)

/-- A continuous map with the properties of `IsStripMap` maps the strip onto itself. -/
private theorem IsStripMap.bijOn {f : ℝ × ℝ → ℝ × ℝ} (hf : IsStripMap f) (hfc : Continuous f) :
    BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
  bijOn_univ_prod_Icc_of_injOn hfc hf.add_int hf.mk_zero hf.mk_one hf.mapsTo hf.injOn

/-! ### Jet removal along both lines -/

/-- Jet removal along the line `y = 0` for a map fixing both boundary lines: a jointly `C^n` family
of maps `K_s` fixing both lines, equal to the identity off the collar `|y| < η`, such that
`h ∘ K_1` is tangent to the identity along the line `y = 0`. -/
private theorem exists_isStripMap_jetCorrection {n : ℕ∞} (hn : 1 ≤ n)
    {h : ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ (n + 1) h) (hhs : IsStripMap h) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ K : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ K q.1 q.2) ∧ K 0 = id ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsStripMap (K s) ∧ ∀ p : ℝ × ℝ, η ≤ |p.2| → K s p = p) ∧
      ∀ x : ℝ, HasFDerivAt (h ∘ K 1) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 0) := by
  obtain ⟨α, β, w, ε, -, hα, hβ, hw, hαp, hβp, hw0, hK, hjet⟩ :=
    exists_stripJetCorrection_hasFDerivAt_comp_one (by exact_mod_cast hn) hh hhs.add_int
      hhs.mk_zero hhs.mapsTo
      (fun x ↦ hhs.isInvertible _ ⟨mem_univ _, le_rfl, zero_le_one⟩) hη
  refine ⟨stripJetCorrection α β w ε, contDiff_stripJetCorrection hα hβ
    (hw.of_le (by exact_mod_cast le_top)) ε,
    stripJetCorrection_zero α β w ε, fun s hs ↦ ?_, hjet⟩
  obtain ⟨hbij, hpre, hid, hinv⟩ := hK s hs
  exact ⟨{ add_int := stripJetCorrection_add_int hαp hβp
           mk_zero := stripJetCorrection_mk_zero hw0
           mk_one x := hid _ (by simpa using hη1)
           mapsTo p hp := by rwa [← hpre] at hp
           injOn := hbij.injective.injOn
           isInvertible p _ := hinv p }, hid⟩

/-- A slice of a jointly `C^n` family of maps is `C^n`. -/
private theorem contDiff_slice {n : WithTop ℕ∞} {F : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) (t : ℝ) : ContDiff ℝ n (F t) :=
  hF.comp (contDiff_prodMk_right t)

/-- Removing the first-order jets of `h` along both boundary lines: a jointly `C^n` family
`G_s = h ∘ K_s ∘ ρ ∘ K'_s ∘ ρ`, for the reflection `ρ (x, y) = (x, 1 - y)` and jet corrections
`K_s` of `h` along `y = 0` and `K'_s` of `ρ ∘ h ∘ ρ` along `y = 0`. Each `G_s` agrees with `h` on
the band `η ≤ y ≤ 1 - η`, and `G_1` is tangent to the identity along both lines. -/
private theorem exists_isStripMap_jetCorrections {n : ℕ∞} (hn : 1 ≤ n) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ (n + 1) h) (hhs : IsStripMap h) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ G : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2) ∧ G 0 = h ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsStripMap (G s) ∧
        ∀ p : ℝ × ℝ, η ≤ p.2 → p.2 ≤ 1 - η → G s p = h p) ∧
      (∀ x : ℝ, HasFDerivAt (G 1) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 0)) ∧
      ∀ x : ℝ, HasFDerivAt (G 1) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 1) := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hn)).ne'
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  have hh' : ContDiff ℝ n h := hh.of_le le_self_add
  obtain ⟨K, hKc, hK0, hK, hjet⟩ := exists_isStripMap_jetCorrection hn hh hhs hη (by linarith)
  obtain ⟨K', hK'c, hK'0, hK', hjet'⟩ := exists_isStripMap_jetCorrection hn
    (contDiff_stripFlip.comp (hh.comp contDiff_stripFlip)) (hhs.stripFlip_comp_comp hhd) hη
    (by linarith)
  have hφc := contDiff_stripFlip_comp_comp hK'c
  have hψc := hKc.comp (contDiff_fst.prodMk hφc)
  refine ⟨fun s ↦ h ∘ K s ∘ stripFlip ∘ K' s ∘ stripFlip, hh'.comp hψc, ?_,
    fun s hs ↦ ⟨?_, fun p hp₁ hp₂ ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · ext1 p
    simp [hK0, hK'0, stripFlip_stripFlip]
  · exact hhs.comp ((hK s hs).1.comp ((hK' s hs).1.stripFlip_comp_comp
      ((contDiff_slice hK'c s).differentiable hn0)) ((contDiff_slice hKc s).differentiable hn0)
      ((contDiff_slice (F := fun s ↦ stripFlip ∘ K' s ∘ stripFlip) hφc s).differentiable hn0)) hhd
      ((contDiff_slice (F := fun s ↦ K s ∘ stripFlip ∘ K' s ∘ stripFlip) hψc s).differentiable hn0)
  · -- On the band both corrections are the identity.
    simp only [comp_apply]
    rw [(hK' s hs).2 _ (by rw [stripFlip_snd, abs_of_nonneg (by linarith)]; linarith),
      stripFlip_stripFlip, (hK s hs).2 p (by rw [abs_of_nonneg (by linarith)]; exact hp₁)]
  · -- Near the line `y = 0`, the correction `ρ ∘ K'_1 ∘ ρ` is the identity.
    refine (hjet x).congr_of_eventuallyEq ?_
    have hx : ((x, 0) : ℝ × ℝ).2 < 1 - η := by simp only; linarith
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hx] with p hp
    have hp' : p.2 < 1 - η := hp
    have hflip : η ≤ |(stripFlip p).2| := by
      rw [stripFlip_snd, abs_of_pos (by linarith [hp'])]
      linarith [hp']
    simp only [comp_apply]
    rw [(hK' 1 ⟨zero_le_one, le_rfl⟩).2 _ hflip, stripFlip_stripFlip]
  · -- Near the line `y = 1`, the correction `K_1` is the identity, so `G_1` is the conjugate of
    -- `(ρ ∘ h ∘ ρ) ∘ K'_1` by `ρ`, which is tangent to the identity along `y = 0`.
    have hφx : (stripFlip ∘ K' 1 ∘ stripFlip) (x, 1) = (x, 1) := by
      simp [stripFlip_mk, (hK' 1 ⟨zero_le_one, le_rfl⟩).1.mk_zero]
    have hjet'' : HasFDerivAt ((stripFlip ∘ h ∘ stripFlip) ∘ K' 1)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (stripFlip (x, 1)) := by
      rw [stripFlip_mk, sub_self]
      exact hjet' x
    refine (hasFDerivAt_stripFlip_comp_comp_id hjet'').congr_of_eventuallyEq ?_
    have hx : η < ((stripFlip ∘ K' 1 ∘ stripFlip) (x, 1)).2 := by
      rw [hφx]
      linarith
    have hV : {q : ℝ × ℝ | η < q.2} ∈ 𝓝 ((stripFlip ∘ K' 1 ∘ stripFlip) (x, 1)) :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds hx
    filter_upwards [((contDiff_slice (F := fun s ↦ stripFlip ∘ K' s ∘ stripFlip) hφc
      1).continuous.continuousAt).preimage_mem_nhds hV] with p hp
    have hp' : η < ((stripFlip ∘ K' 1 ∘ stripFlip) p).2 := hp
    simp only [comp_apply, stripFlip_stripFlip] at hp' ⊢
    rw [(hK 1 ⟨zero_le_one, le_rfl⟩).2 _ (hp'.le.trans (le_abs_self _))]

/-! ### Straightening near both lines -/

/-- The cut-off profile of the collar straightenings: a smooth bump on `ℝ`, equal to `1` on
`[-1, 1]` and to `0` outside `(-2, 2)`. -/
private def collarProfile : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private theorem collarProfile_mem_Icc (u : ℝ) : collarProfile u ∈ Icc (0 : ℝ) 1 :=
  ⟨collarProfile.nonneg, collarProfile.le_one⟩

private theorem collarProfile_div_eq_one {ε y : ℝ} (hε : 0 < ε) (hy : |y| ≤ ε) :
    collarProfile (y / ε) = 1 :=
  collarProfile.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hε,
      div_le_iff₀ hε]
    simpa [collarProfile] using hy)

private theorem collarProfile_div_eq_zero {ε y : ℝ} (hε : 0 < ε) (hy : 2 * ε ≤ |y|) :
    collarProfile (y / ε) = 0 :=
  collarProfile.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hε, le_div_iff₀ hε]
    simpa [collarProfile] using hy)

/-- The collar straightening of a jointly `C^n` family of maps, with times given by a `C^n`
function, is a jointly `C^n` family. -/
private theorem contDiff_stripCollarStraightening_family {n : ℕ∞} {F : ℝ → ℝ × ℝ → ℝ × ℝ}
    {σ : ℝ → ℝ} (hF : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) (hσ : ContDiff ℝ n σ)
    (ε : ℝ) :
    ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦
      stripCollarStraightening (F q.1) collarProfile ε (σ q.1) q.2 := by
  simp only [stripCollarStraightening_apply]
  exact contDiff_snd.add ((contDiff_const.sub ((hσ.comp contDiff_fst).mul
    (collarProfile.contDiff.comp (contDiff_snd.snd.div_const ε)))).smul (hF.sub contDiff_snd))

/-- Straightening near the line `y = 0` a map tangent to the identity along it, through maps of
the kind `IsStripMap`, within the collar `y < η`. -/
private theorem exists_pos_forall_isStripMap_stripCollarStraightening {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ 1 g) (hgs : IsStripMap g)
    (hedge : ∀ x : ℝ, HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 0)) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ ε > 0, 2 * ε ≤ η ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsStripMap (stripCollarStraightening g collarProfile ε s) := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_pos_forall_injOn_stripCollarStraightening hg hgs.add_int
    hgs.mk_zero (fun x ↦ (hedge x).fderiv) hgs.injOn collarProfile.contDiff
    collarProfile.hasCompactSupport collarProfile_mem_Icc
  have hε : 0 < min ε₀ (η / 2) := by positivity
  have hεη : 2 * min ε₀ (η / 2) ≤ η := by linarith [min_le_right ε₀ (η / 2)]
  refine ⟨min ε₀ (η / 2), hε, hεη, fun s hs ↦ ?_⟩
  obtain ⟨hinj, hinv⟩ := H _ ⟨hε, min_le_left _ _⟩ s hs
  exact
    { add_int := stripCollarStraightening_add_int hgs.add_int
      mk_zero x := stripCollarStraightening_mk_zero (hgs.mk_zero x)
      mk_one x := by
        rw [stripCollarStraightening_of_eq_zero (collarProfile_div_eq_zero hε (by
          rw [abs_one]; linarith)), hgs.mk_one]
      mapsTo := mapsTo_stripCollarStraightening hgs.mapsTo collarProfile_mem_Icc hs
      injOn := hinj
      isInvertible p hp := hinv p hp (hgs.isInvertible p hp) }

/-- The two collar straightenings: the straightening of `X` near `y = 0` with width `ε₁` at time
`s₁`, followed by the straightening near `y = 1`, conjugated by the reflection, with width `ε₂`
at time `s₂`. -/
private def stripCollarsStraightening (ε₁ ε₂ : ℝ) (X : ℝ × ℝ → ℝ × ℝ) (s₁ s₂ : ℝ) :
    ℝ × ℝ → ℝ × ℝ :=
  stripFlip ∘ stripCollarStraightening
    (stripFlip ∘ stripCollarStraightening X collarProfile ε₁ s₁ ∘ stripFlip) collarProfile ε₂ s₂ ∘
    stripFlip

private theorem stripCollarsStraightening_right_zero (ε₁ ε₂ : ℝ) (X : ℝ × ℝ → ℝ × ℝ) (s : ℝ) :
    stripCollarsStraightening ε₁ ε₂ X s 0 = stripCollarStraightening X collarProfile ε₁ s := by
  ext1 p
  simp [stripCollarsStraightening, stripFlip_stripFlip]

private theorem stripCollarsStraightening_zero_zero (ε₁ ε₂ : ℝ) (X : ℝ × ℝ → ℝ × ℝ) :
    stripCollarsStraightening ε₁ ε₂ X 0 0 = X := by
  rw [stripCollarsStraightening_right_zero, stripCollarStraightening_zero]

/-- Away from both collars, the two straightenings do not change the map. -/
private theorem stripCollarsStraightening_apply_of_mem {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (X : ℝ × ℝ → ℝ × ℝ) (s₁ s₂ : ℝ) {p : ℝ × ℝ} (hp₁ : 2 * ε₁ ≤ p.2)
    (hp₂ : 2 * ε₂ ≤ 1 - p.2) : stripCollarsStraightening ε₁ ε₂ X s₁ s₂ p = X p := by
  simp only [stripCollarsStraightening, comp_apply]
  rw [stripCollarStraightening_of_eq_zero (p := stripFlip p) (collarProfile_div_eq_zero hε₂
    (by rw [stripFlip_snd]; exact hp₂.trans (le_abs_self _)))]
  simp only [comp_apply, stripFlip_stripFlip]
  exact stripCollarStraightening_of_eq_zero (collarProfile_div_eq_zero hε₁
    (hp₁.trans (le_abs_self _)))

/-- Near the line `y = 0`, the two straightenings at time `1` are the identity. -/
private theorem stripCollarsStraightening_one_one_of_le {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (X : ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ} (hp₀ : 0 ≤ p.2) (hp₁ : p.2 ≤ ε₁)
    (hp₂ : 2 * ε₂ ≤ 1 - p.2) : stripCollarsStraightening ε₁ ε₂ X 1 1 p = p := by
  simp only [stripCollarsStraightening, comp_apply]
  rw [stripCollarStraightening_of_eq_zero (p := stripFlip p) (collarProfile_div_eq_zero hε₂
    (by rw [stripFlip_snd]; exact hp₂.trans (le_abs_self _)))]
  simp only [comp_apply, stripFlip_stripFlip]
  exact stripCollarStraightening_one_of_eq_one (collarProfile_div_eq_one hε₁
    (by rwa [abs_of_nonneg hp₀]))

/-- Near the line `y = 1`, the two straightenings at time `1` are the identity. -/
private theorem stripCollarsStraightening_one_one_of_ge {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (X : ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ} (hp₁ : p.2 ≤ 1) (hp₂ : 1 - ε₂ ≤ p.2) :
    stripCollarsStraightening ε₁ ε₂ X 1 1 p = p := by
  simp only [stripCollarsStraightening, comp_apply]
  rw [stripCollarStraightening_one_of_eq_one (p := stripFlip p) (collarProfile_div_eq_one hε₂
    (by rw [stripFlip_snd, abs_of_nonneg (by linarith)]; linarith)), stripFlip_stripFlip]

/-- The two straightenings of a jointly `C^n` family, at times given by `C^n` functions, form a
jointly `C^n` family. -/
private theorem contDiff_stripCollarsStraightening {n : ℕ∞} {ε₁ ε₂ : ℝ}
    {F : ℝ → ℝ × ℝ → ℝ × ℝ} {σ₁ σ₂ : ℝ → ℝ} (hF : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2)
    (hσ₁ : ContDiff ℝ n σ₁) (hσ₂ : ContDiff ℝ n σ₂) :
    ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦
      stripCollarsStraightening ε₁ ε₂ (F q.1) (σ₁ q.1) (σ₂ q.1) q.2 :=
  contDiff_stripFlip_comp_comp (F := fun t ↦ stripCollarStraightening
      (stripFlip ∘ stripCollarStraightening (F t) collarProfile ε₁ (σ₁ t) ∘ stripFlip)
      collarProfile ε₂ (σ₂ t))
    (contDiff_stripCollarStraightening_family
      (F := fun t ↦ stripFlip ∘ stripCollarStraightening (F t) collarProfile ε₁ (σ₁ t) ∘ stripFlip)
      (contDiff_stripFlip_comp_comp
      (F := fun t ↦ stripCollarStraightening (F t) collarProfile ε₁ (σ₁ t))
      (contDiff_stripCollarStraightening_family hF hσ₁ ε₁)) hσ₂ ε₂)

/-- Straightening near both lines a map tangent to the identity along both: for suitable widths,
the straightenings near `y = 0` at times `s ∈ [0, 1]`, and then near `y = 1` at times
`s ∈ [0, 1]`, run through maps of the kind `IsStripMap`. -/
private theorem exists_isStripMap_stripCollarsStraightening {n : ℕ∞} (hn : 1 ≤ n)
    {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ n g) (hgs : IsStripMap g)
    (h₀ : ∀ x : ℝ, HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 0))
    (h₁ : ∀ x : ℝ, HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 1)) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ ε₁ > 0, ∃ ε₂ > 0, 2 * ε₁ ≤ η ∧ 2 * ε₂ ≤ η ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      IsStripMap (stripCollarsStraightening ε₁ ε₂ g s 0) ∧
        IsStripMap (stripCollarsStraightening ε₁ ε₂ g 1 s) := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  obtain ⟨ε₁, hε₁, h2ε₁, H₁⟩ :=
    exists_pos_forall_isStripMap_stripCollarStraightening (hg.of_le hn1) hgs h₀ hη hη1
  -- The straightened map `g₁` agrees with `g` near `y = 1`, so it is tangent to the identity there.
  set g₁ := stripCollarStraightening g collarProfile ε₁ 1
  have hg₁c : ContDiff ℝ n g₁ :=
    contDiff_slice (contDiff_stripCollarStraightening hg collarProfile.contDiff ε₁) 1
  have hg₁ (x : ℝ) : HasFDerivAt g₁ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 1) := by
    refine (h₁ x).congr_of_eventuallyEq ?_
    have hx : (1 / 2 : ℝ) < ((x, 1) : ℝ × ℝ).2 := by norm_num
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hx] with p hp
    have hp' : 1 / 2 < p.2 := hp
    have hp'' : 2 * ε₁ ≤ |p.2| := by
      rw [abs_of_pos (by linarith [hp'])]
      linarith [hp']
    exact stripCollarStraightening_of_eq_zero (collarProfile_div_eq_zero hε₁ hp'')
  have hg₁d : Differentiable ℝ g₁ := hg₁c.differentiable (by positivity)
  have hg₂ (x : ℝ) : HasFDerivAt (stripFlip ∘ g₁ ∘ stripFlip)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 0) :=
    hasFDerivAt_stripFlip_comp_comp_id (by rw [stripFlip_mk, sub_zero]; exact hg₁ x)
  have hg₂c : ContDiff ℝ n (stripFlip ∘ g₁ ∘ stripFlip) :=
    contDiff_stripFlip.comp (hg₁c.comp contDiff_stripFlip)
  obtain ⟨ε₂, hε₂, h2ε₂, H₂⟩ := exists_pos_forall_isStripMap_stripCollarStraightening
    (hg₂c.of_le hn1) ((H₁ 1 ⟨zero_le_one, le_rfl⟩).stripFlip_comp_comp hg₁d) hg₂ hη hη1
  refine ⟨ε₁, hε₁, ε₂, hε₂, h2ε₁, h2ε₂, fun s hs ↦ ⟨?_, ?_⟩⟩
  · rw [stripCollarsStraightening_right_zero]
    exact H₁ s hs
  · exact (H₂ s hs).stripFlip_comp_comp ((contDiff_slice (contDiff_stripCollarStraightening hg₂c
      collarProfile.contDiff ε₂) s).differentiable (by positivity))

/-! ### The deformation -/

/-- The change of time of the `i`-th stage of the deformation, running from `0` to `1` while
`3 t` runs from `i` to `i + 1`. -/
private def stageTime (i : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t - i)

private theorem stageTime_mem_Icc (i : ℕ) (t : ℝ) : stageTime i t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem contDiff_stageTime {n : ℕ∞} (i : ℕ) : ContDiff ℝ n (stageTime i) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem stageTime_zero (i : ℕ) : stageTime i 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

private theorem stageTime_one {i : ℕ} (hi : i ≤ 2) : stageTime i 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
    linarith)

/-- A stage has finished once the next one has started. -/
private theorem stageTime_eq_one_of_ne_zero {i : ℕ} {t : ℝ} (h : stageTime (i + 1) t ≠ 0) :
    stageTime i t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  by_contra hlt
  exact h (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))

/-- At every time the deformation is in one of its three stages, each running through maps of
the kind `IsStripMap`. -/
private theorem isStripMap_stripCollarsStraightening_stageTime {ε₁ ε₂ : ℝ}
    {G : ℝ → ℝ × ℝ → ℝ × ℝ} (hG : ∀ s ∈ Icc (0 : ℝ) 1, IsStripMap (G s))
    (hT : ∀ s ∈ Icc (0 : ℝ) 1, IsStripMap (stripCollarsStraightening ε₁ ε₂ (G 1) s 0) ∧
      IsStripMap (stripCollarsStraightening ε₁ ε₂ (G 1) 1 s)) (t : ℝ) :
    IsStripMap (stripCollarsStraightening ε₁ ε₂ (G (stageTime 0 t)) (stageTime 1 t)
      (stageTime 2 t)) := by
  rcases eq_or_ne (stageTime 1 t) 0 with h1 | h1
  · -- The jet removal: the straightenings have not started.
    have h2 : stageTime 2 t = 0 := by
      by_contra h2
      have := stageTime_eq_one_of_ne_zero h2
      rw [h1] at this
      exact zero_ne_one this
    rw [h1, h2, stripCollarsStraightening_zero_zero]
    exact hG _ (stageTime_mem_Icc 0 t)
  rw [stageTime_eq_one_of_ne_zero h1]
  rcases eq_or_ne (stageTime 2 t) 0 with h2 | h2
  · -- The straightening near `y = 0`.
    rw [h2]
    exact (hT _ (stageTime_mem_Icc 1 t)).1
  · -- The straightening near `y = 1`.
    rw [stageTime_eq_one_of_ne_zero h2]
    exact (hT _ (stageTime_mem_Icc 2 t)).2

/-- **Normalizing a diffeomorphism of the strip near both boundary lines.** Let `h` be a
`C^(n + 1)` map of the plane, `n ≥ 1`, commuting with the deck translations
`(x, y) ↦ (x + k, y)`, fixing both boundary lines `y = 0` and `y = 1` of the strip `ℝ × [0, 1]`
pointwise, mapping the strip injectively into itself, with invertible differential at every
point of the strip. For every `η > 0` there is a family `H_t` of maps, jointly `C^n` in the time
and the point, from `H_0 = h` to a map `H_1` equal to the identity on the collars `y ≤ δ` and
`y ≥ 1 - δ` of the two lines, for some `δ > 0`, such that every `H_t`, `t ∈ [0, 1]`, commutes
with the deck translations, fixes both lines pointwise, maps the strip bijectively onto itself
with invertible differential at every point of the strip, and agrees with `h` on the band
`η ≤ y ≤ 1 - η`. -/
theorem exists_isotopy_eq_self_on_strip_collars {n : ℕ∞} (hn : 1 ≤ n) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ (n + 1) h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (h₀ : ∀ x : ℝ, h (x, 0) = (x, 0)) (h₁ : ∀ x : ℝ, h (x, 1) = (x, 1))
    (hmaps : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn h (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible) {η : ℝ} (hη : 0 < η) :
    ∃ (H : ℝ → ℝ × ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧ (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) ∧
      H 0 = h ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∀ (p : ℝ × ℝ) (k : ℤ), H t (p + ((k : ℝ), 0)) = H t p + ((k : ℝ), 0)) ∧
        (∀ x : ℝ, H t (x, 0) = (x, 0)) ∧ (∀ x : ℝ, H t (x, 1) = (x, 1)) ∧
        BijOn (H t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧
        (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (H t) p).IsInvertible) ∧
        ∀ p : ℝ × ℝ, η ≤ p.2 → p.2 ≤ 1 - η → H t p = h p) ∧
      ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → H 1 p = p := by
  have hη₀ : 0 < min η (1 / 2) := by positivity
  have hη₀1 : min η (1 / 2) ≤ 1 / 2 := min_le_right _ _
  -- First remove the jets along both lines, then straighten near `y = 0`, then near `y = 1`.
  obtain ⟨G, hGc, hG0, hG, hG₀, hG₁⟩ := exists_isStripMap_jetCorrections hn hh
    ⟨hper, h₀, h₁, hmaps, hinj, hinv⟩ hη₀ hη₀1
  obtain ⟨ε₁, hε₁, ε₂, hε₂, h2ε₁, h2ε₂, hT⟩ := exists_isStripMap_stripCollarsStraightening hn
    (contDiff_slice hGc 1) (hG 1 ⟨zero_le_one, le_rfl⟩).1 hG₀ hG₁ hη₀ hη₀1
  have hHc : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ stripCollarsStraightening ε₁ ε₂
      (G (stageTime 0 q.1)) (stageTime 1 q.1) (stageTime 2 q.1) q.2 :=
    contDiff_stripCollarsStraightening (F := fun t ↦ G (stageTime 0 t))
      (hGc.comp (((contDiff_stageTime 0).comp contDiff_fst).prodMk contDiff_snd))
      (contDiff_stageTime 1) (contDiff_stageTime 2)
  refine ⟨fun t ↦ stripCollarsStraightening ε₁ ε₂ (G (stageTime 0 t)) (stageTime 1 t)
    (stageTime 2 t), min ε₁ ε₂, by positivity, hHc, ?_, fun t _ ↦ ?_, fun p hp hp' ↦ ?_⟩
  · simp only [stageTime_zero, stripCollarsStraightening_zero_zero, hG0]
  · have hs := isStripMap_stripCollarsStraightening_stageTime (fun s hs ↦ (hG s hs).1) hT t
    refine ⟨hs.add_int, hs.mk_zero, hs.mk_one, hs.bijOn ((contDiff_slice
      (F := fun t ↦ stripCollarsStraightening ε₁ ε₂ (G (stageTime 0 t)) (stageTime 1 t)
        (stageTime 2 t)) hHc t).continuous),
      hs.isInvertible, fun p hp₁ hp₂ ↦ ?_⟩
    have hp₁' : min η (1 / 2) ≤ p.2 := (min_le_left _ _).trans hp₁
    have hp₂' : p.2 ≤ 1 - min η (1 / 2) := hp₂.trans (by linarith [min_le_left η (1 / 2)])
    beta_reduce
    rw [stripCollarsStraightening_apply_of_mem hε₁ hε₂ _ _ _ (by linarith) (by linarith)]
    exact (hG _ (stageTime_mem_Icc 0 t)).2 p hp₁' hp₂'
  · -- At time `1` both straightenings are complete.
    simp only [stageTime_one (by norm_num : 0 ≤ 2), stageTime_one (by norm_num : 1 ≤ 2),
      stageTime_one le_rfl]
    rcases hp' with hp' | hp'
    · exact stripCollarsStraightening_one_one_of_le hε₁ hε₂ _ hp.2.1
        (hp'.trans (min_le_left _ _)) (by linarith [min_le_left ε₁ ε₂, hη₀1])
    · exact stripCollarsStraightening_one_one_of_ge hε₂ _ hp.2.2
        (by linarith [min_le_right ε₁ ε₂])

end TauCeti
