/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Bundle
import all TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Bundle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.Basic
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The normal disc map of a line subbundle

Near an embedded pseudoholomorphic curve `C` in an almost complex four-manifold `X`, Taubes reads
the fields in a tube around `C` foliated by pseudoholomorphic discs normal to `C`: the tube is the
image of a disc bundle of the normal bundle `N_C` under a map `Φ` which maps each `ξ ∈ N_C` over `z`
into a pseudoholomorphic disc through `z`, with first jet the given normal direction. Locally `Φ` is
built from a unit normal frame `s`, as `Φ(w s(z)) = u_{z, s(z)}(w)` for the discs `u_{z, ξ}` with
centre `z` and first jet `ξ`. This file constructs `Φ` on the whole disc bundle, before composition
with exponential coordinates on `X`, that is as a map into the total space of `TX|_C`.

Let `E → B` be a complex vector bundle with a continuous fibre norm and `J` a smooth family of
almost complex structures on its fibres, standard along the zero section, as in
`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Bundle`. The **normal disc map**
(`TauCeti.normalDiscMap`) sends `ξ ∈ E_b` to the point

`u_{b, c ξ / ‖ξ‖}(‖ξ‖ / c) ∈ E_b`

of the disc `u_{b, c ξ / ‖ξ‖}` in the direction of `ξ`, where the small number `c` normalizes the
first jets. It involves no choice of a frame. Because the discs are equivariant under rotations for
small `c` and `t`, for every unit vector `s` it is then the disc `w ↦ u_{b, c s}(w / c)`, with first
jet `s`, on the complex line spanned by `s` (`TauCeti.normalDiscMap_mk_smul`). The formula contains
the direction `ξ / ‖ξ‖`, which is singular at `ξ = 0`, but on a line subbundle `ν : L → E` this
singularity cancels: there `Φ(ν (w s(b))) = u_{b, c ν s(b)}(w / c)` for any local unit frame `s` of
`L`, which can be chosen as smooth as `L`. Hence, for suitable `c` and `t`, `Φ ∘ ν` is `C^n` on a
disc bundle of `L` of small radius, including the zero section, over a compact set of base points,
if `n ≠ 0`, `B`, `E` and `J` are of class `C^(n+2)`, and `L`, `ν` and the squared fibre norm of `L`
are of class `C^n` (`TauCeti.exists_pos_contMDiffAt_normalDiscMap`). For `L = N_C ⊆ TX|_C` this is
the global patching of the families of normal discs of all local unit frames.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Bundle Complex Metric Set Function Filter
open scoped NNReal Topology Manifold ContDiff

namespace TauCeti

universe u v

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ EB H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type v} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace ℂ (E b)] [∀ b, FiniteDimensional ℂ (E b)]

/-! ### The normal disc map -/

/-- The **normal disc map** of a family `J` of almost complex structures on the fibres of a bundle,
with rescaling factor `t` and normalization `c`: it sends `ξ ∈ E_b` to the point
`u_{b, c ξ / ‖ξ‖}(‖ξ‖ / c)` of the fibre `E_b`, where `u_{b, ζ}` is the pseudoholomorphic disc of
`J b` with rescaling factor `t` and first jet `ζ` (`TauCeti.pseudoholomorphicDisc`). Suppose that
`J` is of class `C³` near the zero vectors over a compact set `K`, with `J b 0 = i` and
`(J b x)² = -1` near them. Then for suitable small `c` and `t` it maps a disc around `0` in the
complex line spanned by a unit vector `s` over `K`, of radius `c t / 2`, to a pseudoholomorphic disc
with first jet `s` (`TauCeti.exists_pos_contMDiffAt_normalDiscMap`). -/
def normalDiscMap (J : ∀ b, E b → E b →L[ℝ] E b) (t c : ℝ) (v : TotalSpace F E) :
    TotalSpace F E :=
  ⟨v.proj, pseudoholomorphicDisc (J v.proj) t ((c * ‖v.snd‖⁻¹) • v.snd) (‖v.snd‖ / c : ℝ)⟩

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace (TotalSpace F E)] in
/-- The definition of `TauCeti.normalDiscMap` in terms of the discs in the fibres. -/
theorem normalDiscMap_mk (J : ∀ b, E b → E b →L[ℝ] E b) (t c : ℝ) (b : B) (ξ : E b) :
    normalDiscMap J t c (⟨b, ξ⟩ : TotalSpace F E) =
      ⟨b, pseudoholomorphicDisc (J b) t ((c * ‖ξ‖⁻¹) • ξ) (‖ξ‖ / c : ℝ)⟩ :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace (TotalSpace F E)] in
/-- The normal disc map preserves the fibres. -/
@[simp]
theorem normalDiscMap_proj (J : ∀ b, E b → E b →L[ℝ] E b) (t c : ℝ) (v : TotalSpace F E) :
    (normalDiscMap J t c v).proj = v.proj :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace (TotalSpace F E)] in
/-- The normal disc map is the identity on the zero section. -/
@[simp]
theorem normalDiscMap_mk_zero (J : ∀ b, E b → E b →L[ℝ] E b) (t c : ℝ) (b : B) :
    normalDiscMap J t c (⟨b, 0⟩ : TotalSpace F E) = ⟨b, 0⟩ := by
  simp [normalDiscMap]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace (TotalSpace F E)] in
/-- **The normal disc map on a complex line.** On the line spanned by a unit vector `s`, the normal
disc map is the disc with first jet `c s`, reparametrized by `c⁻¹`: `Φ(a s) = u_{b, c s}(c⁻¹ a)`.
The hypothesis is the rotation law `u_{b, a c s}(z) = u_{b, c s}(a z)` for `|a| = 1`, which holds
for small `c` and `t` by `TauCeti.exists_pos_forall_contMDiffAt_pseudoholomorphicDisc`. -/
theorem normalDiscMap_mk_smul {J : ∀ b, E b → E b →L[ℝ] E b} {t c : ℝ} {b : B} {s : E b}
    (hrot : ∀ a : ℂ, ‖a‖ = 1 → ∀ z, pseudoholomorphicDisc (J b) t (a • c • s) z =
      pseudoholomorphicDisc (J b) t (c • s) (a * z))
    (hs : ‖s‖ = 1) (a : ℂ) : normalDiscMap J t c (⟨b, a • s⟩ : TotalSpace F E) =
      ⟨b, pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)⟩ := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  have ha' : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  have h1 : (c * ‖a • s‖⁻¹) • a • s = (a / ‖a‖) • c • s := by
    simp only [norm_smul, hs, mul_one, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [normalDiscMap, h1, hrot _ (by simp [ha])]
  congr 2
  simp only [norm_smul, hs, mul_one, Complex.real_smul]
  push_cast
  rw [← mul_div_assoc, div_mul_cancel₀ _ ha', div_eq_inv_mul]

section Properties

variable [FiberBundle F E]

/-- For a unit vector `s`, the disc `a ↦ u_{b, c s}(c⁻¹ a)`, which is the normal disc map on the
line spanned by `s`, is a pseudoholomorphic disc with first jet `s`. -/
private theorem IsDiscPoint.disc_comp_inv_smul {J : ∀ b, E b → E b →L[ℝ] E b} {n : ℕ}
    {c₀ c t : ℝ} {b : B} (h : IsDiscPoint (F := F) I J n c₀ t b) (hc : 0 < c) (hc₀ : c ≤ c₀)
    {s : E b} (hs : ‖s‖ = 1) :
    ContDiffOn ℝ 1 (fun a ↦ pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a))
        (ball 0 (c * (t / 2))) ∧
      fderiv ℝ (fun a ↦ pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)) 0 1 = s ∧
      ∀ z ∈ ball (0 : ℂ) (c * (t / 2)),
        fderiv ℝ (fun a ↦ pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)) z 1 +
          J b (pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • z))
            (fderiv ℝ (fun a ↦ pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)) z Complex.I) =
              0 := by
  have hcs : ‖c • s‖ ≤ c₀ := by rwa [norm_smul, hs, mul_one, Real.norm_of_nonneg hc.le]
  obtain ⟨hC, h1, hCR, -⟩ := h.disc _ hcs
  have hmaps (z : ℂ) (hz : z ∈ ball (0 : ℂ) (c * (t / 2))) : c⁻¹ • z ∈ ball (0 : ℂ) (t / 2) := by
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc]
  have hd (z w : ℂ) : fderiv ℝ (fun a ↦ pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)) z w =
      c⁻¹ • fderiv ℝ (pseudoholomorphicDisc (J b) t (c • s)) (c⁻¹ • z) w := by
    rw [fderiv_comp_smul_apply, map_smul]
  refine ⟨hC.comp (contDiff_const_smul c⁻¹).contDiffOn hmaps, ?_, fun z hz ↦ ?_⟩
  · rw [hd, smul_zero, h1, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  · rw [hd, hd, map_smul, ← smul_add, hCR _ (hmaps z hz), smul_zero]

end Properties

/-! ### Line subbundles -/

section Line

variable [FiberBundle F E] {L : B → Type*} [TopologicalSpace (TotalSpace ℂ L)]
  [∀ b, NormedAddCommGroup (L b)] [∀ b, NormedSpace ℂ (L b)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L]

/-- On a complex line bundle with an isometric embedding `ν` into `E`, in the local frame
`σ b = e.symm b 1` of a trivialization `e`, the normal disc map sends `ν v`, with `v = z σ b`, to
the point `c⁻¹ ‖σ b‖ z` of the disc with first jet `ν (c σ b / ‖σ b‖)`. -/
private theorem normalDiscMap_mk_eq_of_mem_baseSet {J : ∀ b, E b → E b →L[ℝ] E b} {n : ℕ}
    {c₀ c t : ℝ} (hc : 0 < c) (hc₀ : c ≤ c₀) (ν : ∀ b, L b →ₗᵢ[ℂ] E b) {b₀ : B} {v : TotalSpace ℂ L}
    (hv : v.proj ∈ (trivializationAt ℂ L b₀).baseSet)
    (hd : IsDiscPoint (F := F) I J n c₀ t v.proj) :
    normalDiscMap J t c (⟨v.proj, ν v.proj v.snd⟩ : TotalSpace F E) =
      ⟨v.proj, pseudoholomorphicDisc (J v.proj) t (ν v.proj ((trivializationAt ℂ L b₀).symm v.proj
        ((c / ‖(trivializationAt ℂ L b₀).symm v.proj 1‖ : ℝ) : ℂ)))
          (c⁻¹ • ((‖(trivializationAt ℂ L b₀).symm v.proj 1‖ : ℂ) *
            (trivializationAt ℂ L b₀ v).2))⟩ := by
  set e := trivializationAt ℂ L b₀
  -- In the line bundle, `e.symm b z = z • σ b` for the local frame `σ b = e.symm b 1`.
  have hsymm (z : ℂ) : e.symm v.proj z = z • e.symm v.proj 1 := by
    rw [← e.symm_apply_smul hv, smul_eq_mul, mul_one]
  set N : ℝ := ‖e.symm v.proj 1‖
  have hN0 : N ≠ 0 := norm_ne_zero_iff.2 ((e.symm_apply_ne_zero_iff ℂ hv).2 one_ne_zero)
  have hNv : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hs1 : ‖ν v.proj ((N : ℂ)⁻¹ • e.symm v.proj 1)‖ = 1 := by
    rw [(ν v.proj).norm_map, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ hN0
  have h1 : ν v.proj v.snd = (N * (e v).2) • ν v.proj ((N : ℂ)⁻¹ • e.symm v.proj 1) := by
    rw [← map_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hNv, one_mul, ← hsymm]
    exact congrArg _ (e.symm_apply_apply_mk hv v.snd).symm
  have h2 : c • ν v.proj ((N : ℂ)⁻¹ • e.symm v.proj 1) =
      ν v.proj (e.symm v.proj ((c / N : ℝ) : ℂ)) := by
    rw [hsymm ((c / N : ℝ) : ℂ), ← LinearMapClass.map_smul_of_tower (ν v.proj),
      ← Complex.coe_smul, smul_smul, Complex.ofReal_div, div_eq_mul_inv]
  have hcs : ‖c • ν v.proj ((N : ℂ)⁻¹ • e.symm v.proj 1)‖ ≤ c₀ := by
    rwa [norm_smul, hs1, mul_one, Real.norm_of_nonneg hc.le]
  rw [h1, normalDiscMap_mk_smul (hd.disc _ hcs).2.2.2 hs1, h2]

variable [VectorBundle ℝ ℂ L]

/-- The normal disc map is `C^n`, `n ≠ 0`, on the disc bundle of a line subbundle, near the vectors
over a point near which the fibrewise discs have the properties `IsDiscPoint`. The embedding `ν` and
the square of the fibre norm need only be `C^n` at the vectors over that point. -/
private theorem contMDiffAt_normalDiscMap_of_isDiscPoint {n : ℕ} (hn : n ≠ 0)
    [ContMDiffVectorBundle n ℂ L I] {J : ∀ b, E b → E b →L[ℝ] E b} {c₀ c t : ℝ} (hc : 0 < c)
    (hc₀ : c < c₀) {v₀ : TotalSpace ℂ L}
    (h : ∀ᶠ b in 𝓝 v₀.proj, IsDiscPoint (F := F) I J n c₀ t b) (ν : ∀ b, L b →ₗᵢ[ℂ] E b)
    (hν : ∀ s : L v₀.proj, ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) n
      (fun v : TotalSpace ℂ L ↦ (⟨v.proj, ν v.proj v.snd⟩ : TotalSpace F E)) ⟨v₀.proj, s⟩)
    (hL : ∀ s : L v₀.proj, ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) n
      (fun v : TotalSpace ℂ L ↦ ‖v.snd‖ ^ 2) ⟨v₀.proj, s⟩)
    (hv₀ : ‖v₀.snd‖ < c * (t / 2)) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) n (fun v : TotalSpace ℂ L ↦
      normalDiscMap J t c (⟨v.proj, ν v.proj v.snd⟩ : TotalSpace F E)) v₀ := by
  set e := trivializationAt ℂ L v₀.proj
  have hb₀ : v₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt ℂ L v₀.proj
  have hsymm (z : ℂ) : e.symm v₀.proj z = z • e.symm v₀.proj 1 := by
    rw [← e.symm_apply_smul hb₀, smul_eq_mul, mul_one]
  have hne : ‖e.symm v₀.proj 1‖ ≠ 0 :=
    norm_ne_zero_iff.2 ((e.symm_apply_ne_zero_iff ℂ hb₀).2 one_ne_zero)
  -- The local frame `σ b = e.symm b 1`, its norm `N` and its rescaling `c σ / N` are `C^n`.
  have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, ℂ)) n (fun b ↦ (⟨b, e.symm b 1⟩ : TotalSpace ℂ L)) v₀.proj :=
    e.contMDiffAt_of_eventuallyEq_mk_symm contMDiffAt_id hb₀ contMDiffAt_const
      (.of_forall fun _ ↦ rfl)
  set N : B → ℝ := fun b ↦ ‖e.symm b 1‖
  have hN : ContMDiffAt I 𝓘(ℝ, ℝ) n N v₀.proj :=
    ((Real.contDiffAt_sqrt (n := n) (pow_ne_zero 2 hne)).contMDiffAt.comp v₀.proj
      ((hL (e.symm v₀.proj 1)).comp v₀.proj h1)).congr_of_eventuallyEq
        (.of_forall fun b ↦ (Real.sqrt_sq (norm_nonneg _)).symm)
  have hs : ContMDiffAt I (I.prod 𝓘(ℝ, ℂ)) n
      (fun b ↦ (⟨b, e.symm b ((c / N b : ℝ) : ℂ)⟩ : TotalSpace ℂ L)) v₀.proj :=
    e.contMDiffAt_of_eventuallyEq_mk_symm contMDiffAt_id hb₀
      (((Complex.ofRealCLM.contDiff.contDiffAt.comp (N v₀.proj)
        (contDiffAt_const.div contDiffAt_id hne)).contMDiffAt).comp v₀.proj hN)
      (.of_forall fun _ ↦ rfl)
  have hproj : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) I n (fun v : TotalSpace ℂ L ↦ v.proj) v₀ :=
    contMDiffAt_proj L
  have hcoord : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) n
      (fun v : TotalSpace ℂ L ↦ c⁻¹ • ((N v.proj : ℂ) * (e v).2)) v₀ := by
    have hsmul : ContDiff ℝ n fun p : ℝ × ℂ ↦ c⁻¹ • ((p.1 : ℂ) * p.2) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd).const_smul c⁻¹
    exact hsmul.contMDiff.contMDiffAt.comp v₀ ((hN.comp v₀ hproj).prodMk_space
      (e.contMDiffAt (e.mem_source.2 hb₀)).snd)
  have hξ : ‖ν v₀.proj (e.symm v₀.proj ((c / N v₀.proj : ℝ) : ℂ))‖ < c₀ := by
    rw [(ν _).norm_map, hsymm, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hc.le (norm_nonneg _))]
    exact (div_mul_cancel₀ c hne).trans_lt hc₀
  have hz : c⁻¹ • ((N v₀.proj : ℂ) * (e v₀).2) ∈ ball (0 : ℂ) (t / 2) := by
    rw [← (e.symm_apply_apply_mk hb₀ v₀.snd), hsymm, norm_smul, mul_comm] at hv₀
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le),
      inv_mul_lt_iff₀ hc, norm_mul, Complex.norm_real, norm_norm]
    exact hv₀
  have hjoint := h.self_of_nhds.contMDiffAt hn _ hξ _ hz
  refine (hjoint.comp v₀ (((hν _).comp v₀ (hs.comp v₀ hproj)).prodMk
    hcoord)).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj ℂ L).continuousAt.eventually
    (h.and (e.open_baseSet.mem_nhds hb₀))] with v hv
  exact normalDiscMap_mk_eq_of_mem_baseSet hc hc₀.le ν hv.2 hv.1

/-- **The global family of pseudoholomorphic normal discs of a line subbundle.** Let `B` be a
finite-dimensional manifold without boundary of class `C^(n+2)`, `n ≠ 0`, let `E → B` be a complex
vector bundle of class `C^(n+2)` with finite-dimensional model fibre and continuous fibre norm, and
let `J b x`, for `x ∈ E_b`, be real endomorphisms of its fibres. Let `K ⊆ B` be compact, such that
`J b 0 = i` for `b` near `K` and, near the zero vectors over `K`, `J` is of class `C^(n+2)` and
`J b x` has square `-1`. Let `ν : L → E` be a fibrewise isometric embedding of a `C^n` complex line
bundle such that `ν` and the square of the fibre norm of `L` are `C^n` at the vectors over `K`; for
an embedded
pseudoholomorphic curve `C` in an almost complex four-manifold `X`, `L` is its normal bundle in
`E = TX|_C`. Then there are a normalization `c > 0`, a rescaling factor `t > 0` and a radius `R > 0`
such that the normal disc map `Φ = normalDiscMap J t c` has the following properties.

* For every unit vector `s` of `E` over a point `b ∈ K`, the map `a ↦ Φ(a s)` into `E_b` is the
  reparametrized disc `u(a) = pseudoholomorphicDisc (J b) t (c s) (c⁻¹ a)`, and `u` is a
  pseudoholomorphic disc with first jet `s`: on the disc of radius `R` it is `C¹` and solves
  `∂ₛu + J b (u) ∂ₜu = 0`, with `∂ₛu(0) = s`. In particular this holds for the images `ν s` of the
  unit vectors `s` of `L`.
* The map `Φ ∘ ν` from the total space of `L` to that of `E` is `C^n` at all vectors over `K` of
  norm less than `R`, including the zero vectors.

It covers the identity of `B` (`TauCeti.normalDiscMap_proj`) and is the identity on the zero section
(`TauCeti.normalDiscMap_mk_zero`). -/
theorem exists_pos_contMDiffAt_normalDiscMap {n : ℕ} (hn : n ≠ 0)
    [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [FiniteDimensional ℂ F] [I.Boundaryless] [FiniteDimensional ℝ EB] [ContinuousFiberNorm F E]
    [IsManifold I (n + 2) B] [ContMDiffVectorBundle (n + 2) F E I]
    [ContMDiffVectorBundle n ℂ L I] {J : ∀ b, E b → E b →L[ℝ] E b} {K : Set B} (hK : IsCompact K)
    (hJ : ∀ b ∈ K, ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) (n + 2)
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b, 0⟩)
    (hJ0 : ∀ᶠ b in 𝓝ˢ K, ∀ v, J b 0 v = Complex.I • v)
    (hJJ : ∀ b ∈ K, ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b, 0⟩,
      ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w)
    (ν : ∀ b, L b →ₗᵢ[ℂ] E b)
    (hν : ∀ v : TotalSpace ℂ L, v.proj ∈ K → ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) n
      (fun v : TotalSpace ℂ L ↦ (⟨v.proj, ν v.proj v.snd⟩ : TotalSpace F E)) v)
    (hL : ∀ v : TotalSpace ℂ L, v.proj ∈ K → ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) n
      (fun v : TotalSpace ℂ L ↦ ‖v.snd‖ ^ 2) v) :
    ∃ c > 0, ∃ t > 0, ∃ R > 0,
      (∀ b ∈ K, ∀ s : E b, ‖s‖ = 1 →
        (∀ a : ℂ, normalDiscMap J t c (⟨b, a • s⟩ : TotalSpace F E) =
          ⟨b, pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)⟩) ∧
        ContDiffOn ℝ 1 (fun a ↦ pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)) (ball 0 R) ∧
        fderiv ℝ (fun a ↦ pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)) 0 1 = s ∧
        ∀ z ∈ ball (0 : ℂ) R,
          fderiv ℝ (fun a ↦ pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)) z 1 +
            J b (pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • z))
              (fderiv ℝ (fun a ↦ pseudoholomorphicDisc (J b) t (c • s) (c⁻¹ • a)) z
                Complex.I) = 0) ∧
      ∀ v : TotalSpace ℂ L, v.proj ∈ K → ‖v.snd‖ < R →
        ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) n
          (fun v : TotalSpace ℂ L ↦
            normalDiscMap J t c (⟨v.proj, ν v.proj v.snd⟩ : TotalSpace F E)) v := by
  obtain ⟨c₀, hc₀, t, ht, h⟩ := exists_pos_forall_isDiscPoint hK hJ hJ0 hJJ
  replace h := h.mono fun b hb ↦ hb t ⟨ht, le_rfl⟩
  have hc : 0 < c₀ / 2 := half_pos hc₀
  refine ⟨c₀ / 2, hc, t, ht, c₀ / 2 * (t / 2), by positivity, fun b hb s hs ↦ ?_,
    fun v hv hvR ↦ contMDiffAt_normalDiscMap_of_isDiscPoint hn hc (half_lt_self hc₀)
      (h.filter_mono (nhds_le_nhdsSet hv)) ν (fun _ ↦ hν _ hv) (fun _ ↦ hL _ hv) hvR⟩
  have hb' := h.self_of_nhdsSet b hb
  have hcs : ‖(c₀ / 2) • s‖ ≤ c₀ := by
    rw [norm_smul, hs, mul_one, Real.norm_of_nonneg hc.le]
    exact half_le_self hc₀.le
  exact ⟨normalDiscMap_mk_smul (hb'.disc _ hcs).2.2.2 hs,
    hb'.disc_comp_inv_smul hc (half_le_self hc₀.le) hs⟩

end Line

end TauCeti
