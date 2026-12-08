/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Geometry.Symplectic.Annulus.BoundaryInterpolation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Dynamics.Circle.RotationNumber.Displacement
import TauCeti.Geometry.Symplectic.Annulus.Collar
import TauCeti.Geometry.Symplectic.Annulus.Collar.Normalization
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Reducing a diffeomorphism of the strip to one equal to the identity near the boundary

Let `f` be a smooth map of the closed strip `S = ℝ × [0, 1]` into itself, injective with
invertible differential, commuting with the deck translation `(x, y) ↦ (x + 1, y)` and preserving
each boundary line: a lift of a diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` which
preserves each boundary circle. This file writes `f`, up to an isotopy, as a boundary interpolation
followed by a map equal to the identity near both boundary lines.

* **Boundary lifts.** The restriction of `f` to the boundary line at height `c ∈ {0, 1}` is
  `x ↦ (b x, c)` for a lift `b` of a degree one circle map (`CircleDeg1Lift`)
  (`TauCeti.exists_circleDeg1Lift_forall_apply_mk_eq`). No orientation hypothesis is needed: a
  continuous injective map commuting with `x ↦ x + 1` is increasing. The lift `b` is as smooth as
  `f` (`TauCeti.contDiff_of_forall_apply_mk_eq`), and its derivative is positive
  (`TauCeti.deriv_pos_of_forall_apply_mk_eq`): it is nonnegative since `b` is increasing, and
  nonzero since the differential of `f` maps the horizontal vector `(1, 0)` to `(b' x, 0)` and is
  injective.
* **Interpolation and collar normalization.** Let `B_t` be the boundary interpolation
  (`TauCeti.stripBoundaryInterpolation`) between the identity and the maps `b₀`, `b₁` of the two
  boundary lines. Since `b₀' > 0` and `b₁' > 0`, the inverse of `B_1` is smooth near the strip, so
  `g = B_1⁻¹ ∘ f` is a smooth map of the strip which fixes both boundary lines pointwise, commutes
  with the deck translation and is injective; its differential is invertible because that of
  `B_1 ∘ g = f` is. The normalization of maps fixing both lines
  (`TauCeti.exists_isotopy_eq_self_on_strip_collars`) then deforms `g`, through maps of the same
  kind, into a map equal to the identity on collars `ℝ × [0, δ]` and `ℝ × [1 - δ, 1]`
  (`TauCeti.exists_isotopy_stripBoundaryInterpolation_comp_eq_self_on_strip_collars`).

So `f = B_1 ∘ H_0` on the strip for an isotopy `H_t`, `t ∈ [0, 1]`, of deck-equivariant
diffeomorphisms of the strip fixing both boundary lines, with `H_1` equal to the identity near
both lines, while `B_t` joins the identity to `B_1`. This is the reduction of the isotopy problem
for diffeomorphisms of the closed annulus preserving each boundary circle to maps equal to the
identity near the boundary.

## Main results

* `TauCeti.exists_circleDeg1Lift_forall_apply_mk_eq`: the boundary maps of `f` lift to
  `CircleDeg1Lift`s.
* `TauCeti.contDiff_of_forall_apply_mk_eq`, `TauCeti.deriv_pos_of_forall_apply_mk_eq`: these lifts
  are as smooth as `f`, with positive derivative.
* `TauCeti.exists_isotopy_stripBoundaryInterpolation_comp_eq_self_on_strip_collars`: `f` is the
  boundary interpolation `B_1` composed with a map isotopic, through deck-equivariant
  diffeomorphisms of the strip fixing both boundary lines, to a map equal to the identity near
  both lines.

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107
  (isotopies of surface diffeomorphisms to the identity).
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Set Function
open scoped ContDiff

namespace TauCeti

variable {f : ℝ × ℝ → ℝ × ℝ} {c : ℝ}

/-! ### The boundary lifts -/

/-- **The boundary maps of a lift are circle lifts.** Let `f` be continuous and injective on the
strip `ℝ × [0, 1]` and commute with the deck translation there, and let it preserve the horizontal
line at a height `c ∈ [0, 1]`. Then its restriction to that line is `x ↦ (b x, c)` for a lift `b`
of a degree one circle map. -/
theorem exists_circleDeg1Lift_forall_apply_mk_eq (hc : c ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn f (univ ×ˢ Icc 0 1)) (hinj : InjOn f (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, f (p + (1, 0)) = f p + (1, 0))
    (hfc : ∀ x, (f (x, c)).2 = c) :
    ∃ b : CircleDeg1Lift, ∀ x, f (x, c) = (b x, c) := by
  have hmem (x : ℝ) : ((x, c) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ x, hc⟩
  have hcont : Continuous fun x ↦ (f (x, c)).1 :=
    continuous_fst.comp (hf.comp_continuous (continuous_id.prodMk continuous_const) hmem)
  have hinj' : Injective fun x ↦ (f (x, c)).1 := fun x x' h ↦ by
    have : f (x, c) = f (x', c) := Prod.ext h (by rw [hfc, hfc])
    exact congr_arg Prod.fst (hinj (hmem x) (hmem x') this)
  have hadd (x : ℝ) : (f (x + 1, c)).1 = (f (x, c)).1 + 1 := by
    simpa using congr_arg Prod.fst (hdeck _ (hmem x))
  exact ⟨CircleDeg1Lift.ofInjective _ hcont hinj' hadd, fun x ↦ Prod.ext (by simp) (hfc x)⟩

/-- A map of the line read off a map of the strip along a horizontal line at a height in `[0, 1]`
is as smooth as the map of the strip. -/
theorem contDiff_of_forall_apply_mk_eq {n : WithTop ℕ∞} {b : ℝ → ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hf : ContDiffOn ℝ n f (univ ×ˢ Icc 0 1)) (hb : ∀ x, f (x, c) = (b x, c)) :
    ContDiff ℝ n b := by
  have h : ContDiff ℝ n fun x ↦ f (x, c) :=
    hf.comp_contDiff (contDiff_id.prodMk contDiff_const) fun x ↦ ⟨mem_univ x, hc⟩
  convert contDiff_fst.comp h using 1
  ext x
  simp [hb]

/-- **Boundary lifts have positive derivative.** If a map `f` of the strip `ℝ × [0, 1]` has
invertible differential within the strip at `(x, c)` and restricts to the horizontal line at
height `c` as `x ↦ (b x, c)` for a circle lift `b`, then `b' x > 0`. Neither differentiability of
`f` at `(x, c)` nor `c ∈ [0, 1]` is assumed: both follow from the invertibility, since
`fderivWithin` is `0` at a point where either fails. -/
theorem deriv_pos_of_forall_apply_mk_eq {b : CircleDeg1Lift} {x : ℝ}
    (hinv : (fderivWithin ℝ f (univ ×ˢ Icc 0 1) (x, c)).IsInvertible)
    (hb : ∀ x, f (x, c) = (b x, c)) : 0 < deriv b x := by
  have hne : fderivWithin ℝ f (univ ×ˢ Icc 0 1) (x, c) ≠ 0 := fun h ↦ by
    rw [h, ContinuousLinearMap.isInvertible_zero_iff] at hinv
    simpa using hinv.1.elim (1, 0) 0
  have hc : c ∈ Icc (0 : ℝ) 1 := by
    by_contra hc
    refine hne (fderivWithin_zero_of_notMem_closure ?_)
    rw [(isClosed_univ.prod isClosed_Icc).closure_eq]
    exact fun h ↦ hc h.2
  have hf : DifferentiableWithinAt ℝ f (univ ×ˢ Icc 0 1) (x, c) := by
    by_contra hf
    exact hne (fderivWithin_zero_of_not_differentiableWithinAt hf)
  set v := fderivWithin ℝ f (univ ×ˢ Icc 0 1) (x, c) (1, 0)
  -- Along the line, `f` has derivative `v`, the image of the horizontal vector `(1, 0)`.
  have hline : HasDerivAt (fun x' ↦ f (x', c)) v x := by
    have h := hf.hasFDerivWithinAt.comp_hasDerivWithinAt x
      (((hasDerivAt_id' x).prodMk (hasDerivAt_const x c)).hasDerivWithinAt (s := univ))
      fun x' _ ↦ (⟨mem_univ x', hc⟩ : ((x', c) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1)
    exact hasDerivWithinAt_univ.1 h
  simp only [hb] at hline
  -- `Prod.fst ∘ (b ·, c)` is `b`, and the projections of `v` are `v.1` and `v.2`, by definition.
  have hfst : HasDerivAt b v.1 x := by
    convert (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hline using 1 <;> rfl
  have hsnd : v.2 = 0 := by
    have h : HasDerivAt (fun _ : ℝ ↦ c) v.2 x := by
      convert (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hline using 1 <;> rfl
    exact h.unique (hasDerivAt_const x c)
  refine b.monotone.deriv_nonneg.lt_of_ne fun h ↦ ?_
  -- If `b' x = 0`, the injective differential would kill `(1, 0)`.
  have hv : v = 0 := Prod.ext (by rw [← hfst.deriv, ← h]; rfl) hsnd
  have := hinv.injective (hv.trans (map_zero _).symm)
  simp at this

/-! ### The reduction -/

/-- If `B ∘ G` agrees on the strip with `F`, all three differentiable at a point `p` of the strip
where `F` has invertible differential, then `G` has invertible differential at `p`: the strip has
unique derivatives, so `DB ∘ DG = DF` at `p`, and `DG` is injective. -/
private theorem isInvertible_fderiv_of_eqOn_comp {B F G : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) (hB : DifferentiableAt ℝ B (G p))
    (hG : DifferentiableAt ℝ G p) (hF : DifferentiableAt ℝ F p)
    (h : EqOn (B ∘ G) F (univ ×ˢ Icc 0 1)) (hFinv : (fderiv ℝ F p).IsInvertible) :
    (fderiv ℝ G p).IsInvertible := by
  have hcomp : fderiv ℝ B (G p) ∘L fderiv ℝ G p = fderiv ℝ F p :=
    ((uniqueDiffOn_univ (E := ℝ)).prod uniqueDiffOn_Icc_zero_one p hp).eq
      (hB.hasFDerivAt.comp p hG.hasFDerivAt).hasFDerivWithinAt
      (hF.hasFDerivAt.hasFDerivWithinAt.congr (fun _ hq ↦ h hq) (h hp))
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2 fun w w' hw ↦ ?_
  apply hFinv.injective
  rw [← hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hw]

/-- **Undoing the boundary interpolation.** For a map `f` of the strip as in
`TauCeti.exists_isotopy_stripBoundaryInterpolation_comp_eq_self_on_strip_collars`, with boundary
lifts `b₀`, `b₁` of class `C^m` with positive derivatives, the map `g = B_1⁻¹ ∘ f` is `C^m` on the
strip, satisfies `B_1 ∘ g = f` there, maps the strip injectively into itself, commutes with the
deck translation and fixes both boundary lines pointwise. -/
private theorem exists_contDiffOn_stripBoundaryInterpolation_comp_eq {m : WithTop ℕ∞}
    (hm : 1 ≤ m) (hf : ContDiffOn ℝ m f (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, f (p + (1, 0)) = f p + (1, 0))
    (hmaps : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn f (univ ×ˢ Icc 0 1))
    {b₀ b₁ : CircleDeg1Lift} (hb₀c : ContDiff ℝ m b₀) (hb₁c : ContDiff ℝ m b₁)
    (hb₀' : ∀ x, 0 < deriv b₀ x) (hb₁' : ∀ x, 0 < deriv b₁ x)
    (hb₀ : ∀ x, f (x, 0) = (b₀ x, 0)) (hb₁ : ∀ x, f (x, 1) = (b₁ x, 1)) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ m g (univ ×ˢ Icc 0 1) ∧
      (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripBoundaryInterpolation b₀ b₁ 1 (g p) = f p) ∧
      MapsTo g (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧ InjOn g (univ ×ˢ Icc 0 1) ∧
      (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, g (p + (1, 0)) = g p + (1, 0)) ∧
      (∀ x, g (x, 0) = (x, 0)) ∧ ∀ x, g (x, 1) = (x, 1) := by
  -- `g p` is the point component of `Ψ⁻¹ (1, f p)`, for the track `Ψ (t, p) = (t, B_t p)`.
  set Ψ := stripBoundaryInterpolationPartialDiffeomorph b₀ b₁ hb₀c hb₁c hm
  set D := stripBoundaryInterpolationDomain b₀ b₁
  have hD : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, ((1 : ℝ), f p) ∈ D := fun p hp ↦
    Icc_prod_subset_stripBoundaryInterpolationDomain b₀ b₁ hb₀' hb₁'
      ⟨right_mem_Icc.2 zero_le_one, hmaps hp⟩
  have hBg : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
      stripBoundaryInterpolation b₀ b₁ 1 (Ψ.symm (1, f p)).2 = f p := fun p hp ↦ by
    have h := stripBoundaryInterpolationPartialDiffeomorph_apply_symm_apply hb₀c hb₁c hm (hD p hp)
    rw [stripBoundaryInterpolationPartialDiffeomorph_apply,
      stripBoundaryInterpolationPartialDiffeomorph_symm_apply_fst hb₀c hb₁c hm (hD p hp)] at h
    exact congr_arg Prod.snd h
  have hΨ : ContDiffOn ℝ m Ψ.symm D := by
    have := Ψ.symm.contMDiffOn
    rw [contMDiffOn_iff_contDiffOn] at this
    simpa [Ψ, D] using this
  refine ⟨fun p ↦ (Ψ.symm (1, f p)).2,
    contDiff_snd.comp_contDiffOn (hΨ.comp (contDiffOn_const.prodMk hf) hD), hBg,
    fun p hp ↦ ⟨mem_univ _, ?_⟩,
    fun p hp p' hp' h ↦ hinj hp hp' (by simp only at h; rw [← hBg p hp, ← hBg p' hp', h]),
    fun p hp ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [stripBoundaryInterpolationPartialDiffeomorph_symm_apply_snd_snd hb₀c hb₁c hm (hD p hp)]
    exact (hmaps hp).2
  · have hD' := hD p hp
    beta_reduce
    rw [hdeck p hp]
    rcases hq : f p with ⟨a, y⟩
    rw [hq] at hD'
    have h : Ψ.symm (1, a + 1, y) = Ψ.symm (1, a, y) + (0, 1, 0) := by
      have := stripBoundaryInterpolationPartialDiffeomorph_symm_apply_mk_add_int hb₀c hb₁c hm hD' 1
      push_cast at this
      exact this
    rw [Prod.mk_add_mk, add_zero, h]
    simp
  · have h : Ψ.symm (1, b₀ x, 0) = (1, x, 0) :=
      stripBoundaryInterpolationPartialDiffeomorph_symm_apply_one_mk_zero hb₀c hb₁c hm hb₀' x
    simp only [hb₀, h]
  · have h : Ψ.symm (1, b₁ x, 1) = (1, x, 1) :=
      stripBoundaryInterpolationPartialDiffeomorph_symm_apply_one_mk_one hb₀c hb₁c hm hb₁' x
    simp only [hb₁, h]

/-- **Reduction to a map equal to the identity near the boundary.** Let `f` be a `C^(n + 1)` map
of the strip `S = ℝ × [0, 1]` into itself, `1 ≤ n`, injective with invertible differential on `S`
and commuting with the deck translation there, which restricts to the boundary lines as
`(x, 0) ↦ (b₀ x, 0)` and `(x, 1) ↦ (b₁ x, 1)`. Let `B_t` be the boundary interpolation of `b₀` and
`b₁`. Then there are a jointly `C^n` family `H_t` of maps of the plane and `δ > 0` such that

* `f = B_1 ∘ H_0` on `S`;
* for `t ∈ [0, 1]`, `H_t` commutes with the deck translations, fixes both boundary lines
  pointwise, maps `S` bijectively onto itself with invertible differential there, and agrees with
  `H_0` on the band `η ≤ y ≤ 1 - η` of a prescribed `η > 0`;
* `H_1` is the identity on the collars `y ≤ δ` and `y ≥ 1 - δ` of the strip. -/
theorem exists_isotopy_stripBoundaryInterpolation_comp_eq_self_on_strip_collars {n : ℕ∞}
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ (n + 1) f (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, f (p + (1, 0)) = f p + (1, 0))
    (hmaps : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn f (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderivWithin ℝ f (univ ×ˢ Icc 0 1) p).IsInvertible)
    {b₀ b₁ : CircleDeg1Lift} (hb₀ : ∀ x, f (x, 0) = (b₀ x, 0)) (hb₁ : ∀ x, f (x, 1) = (b₁ x, 1))
    {η : ℝ} (hη : 0 < η) :
    ∃ (H : ℝ → ℝ × ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧ (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) ∧
      (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripBoundaryInterpolation b₀ b₁ 1 (H 0 p) = f p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∀ (p : ℝ × ℝ) (k : ℤ), H t (p + ((k : ℝ), 0)) = H t p + ((k : ℝ), 0)) ∧
        (∀ x : ℝ, H t (x, 0) = (x, 0)) ∧ (∀ x : ℝ, H t (x, 1) = (x, 1)) ∧
        BijOn (H t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧
        (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (H t) p).IsInvertible) ∧
        ∀ p : ℝ × ℝ, η ≤ p.2 → p.2 ≤ 1 - η → H t p = H 0 p) ∧
      ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → H 1 p = p := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_self
  have hn0 : (n + 1 : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le hn1).ne'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- The boundary lifts are as smooth as `f`, with positive derivative.
  have hb₀c := contDiff_of_forall_apply_mk_eq h0 hf hb₀
  have hb₁c := contDiff_of_forall_apply_mk_eq h1 hf hb₁
  obtain ⟨g, hgc, hBg, hgS, hginj, hgdeck, hg₀, hg₁⟩ :=
    exists_contDiffOn_stripBoundaryInterpolation_comp_eq hn1 hf hdeck hmaps hinj hb₀c hb₁c
      (fun x ↦ deriv_pos_of_forall_apply_mk_eq (hinv _ ⟨mem_univ x, h0⟩) hb₀)
      (fun x ↦ deriv_pos_of_forall_apply_mk_eq (hinv _ ⟨mem_univ x, h1⟩) hb₁) hb₀ hb₁
  -- Extend `f` and `g` to smooth maps `F` and `G` of the plane commuting with the deck
  -- translations, and normalize `G` near both boundary lines.
  obtain ⟨u, hu, huf, -⟩ := exists_contDiff_add_eqOn_univ_prod_Icc (n := n + 1)
    (by simpa using hf) hdeck
  obtain ⟨v, hv, hvg, hvper⟩ := exists_contDiff_add_eqOn_univ_prod_Icc (n := n + 1)
    (by simpa using hgc) hgdeck
  have hFc : ContDiff ℝ (n + 1) fun p ↦ p + u p := contDiff_id.add (by simpa using hu)
  have hGc : ContDiff ℝ (n + 1) fun p ↦ p + v p := contDiff_id.add (by simpa using hv)
  have hBc : ContDiff ℝ (n + 1) (stripBoundaryInterpolation b₀ b₁ 1) :=
    (contDiff_stripBoundaryInterpolation b₀ b₁ hb₀c hb₁c).comp (contDiff_const.prodMk contDiff_id)
  have hGinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (fun p ↦ p + v p) p).IsInvertible :=
    fun p hp ↦ by
      have hFd := hFc.differentiable hn0 p
      refine isInvertible_fderiv_of_eqOn_comp hp (hBc.differentiable hn0 _)
        (hGc.differentiable hn0 p) hFd (fun q hq ↦ ?_) ?_
      · simp only [comp_apply, hvg hq, hBg q hq, huf hq]
      · rw [← (hFd.hasFDerivAt.hasFDerivWithinAt.congr (fun _ hq ↦ (huf hq).symm)
          (huf hp).symm).fderivWithin (((uniqueDiffOn_univ (E := ℝ)).prod
            uniqueDiffOn_Icc_zero_one) p hp)]
        exact hinv p hp
  obtain ⟨H, δ, hδ, hHc, hH0, hH, hH1⟩ := exists_isotopy_eq_self_on_strip_collars hn hGc
    (fun p k ↦ by simp only [hvper]; abel)
    (fun x ↦ (hvg ⟨mem_univ x, h0⟩).trans (hg₀ x)) (fun x ↦ (hvg ⟨mem_univ x, h1⟩).trans (hg₁ x))
    (hgS.congr hvg.symm) (hginj.congr hvg.symm) hGinv hη
  refine ⟨H, δ, hδ, hHc, fun p hp ↦ ?_, fun t ht ↦ ?_, hH1⟩
  · rw [hH0, hvg hp, hBg p hp]
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hH t ht
    exact ⟨h₁, h₂, h₃, h₄, h₅, fun p hp₁ hp₂ ↦ by rw [h₆ p hp₁ hp₂, hH0]⟩

end TauCeti
