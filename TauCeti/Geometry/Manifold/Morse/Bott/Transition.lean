/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Morse.Bott.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.Vertical.Linearization

/-!
# The transition between two Morse–Bott normal forms

Let `i : S → M` be a critical submanifold of a function `f`, with normal bundle `ν` and normal
Hessian `Hessₛ`. A Morse–Bott normal form of `f` along `i` is a partial diffeomorphism `Θ` from a
neighbourhood of the zero section of `ν` to `M`, sending `0_s` to `i s`, in which
`f (Θ v) = c + ½ Hessₛ (v, v)`. Crossing the level `c`, such a normal form attaches the negative
disc bundle of `ν` to the lower sublevel. This file compares the maps of two normal forms `Θ₀` and
`Θ₁` of the same submanifold, as Milnor's comparison of the cells attached by two Morse charts
does for a critical point.

The transition `T = Θ₀⁻¹ ∘ Θ₁` fixes the zero section and preserves the fibre quadratic form
`v ↦ ½ Hessₛ (v, v)`, since both normal forms put `f` in the same normal form. Its rescalings
`t⁻¹ • T (t • v)` therefore preserve that form as well, and as `t → 0` they tend to the vertical
linearization `L = TauCeti.verticalLinearization T` of `T` along the zero section, a continuous
linear endomorphism of each normal space (`TauCeti.tendsto_verticalRescale`). Read through `Θ₀`,
this rescaling is a homotopy from `Θ₁` to `Θ₀ ∘ L` on a neighbourhood `W` of the zero section,
along which `f` is constant at each point:
`f (H (t, v)) = f (Θ₁ v)` for all `t`
(`exists_homotopy_normalForm_verticalLinearization`, in the namespace
`TauCeti.SmoothEmbedding.IsCriticalSubmanifold`). In particular the negative sphere bundle stays on
the level `c - ε` and the negative disc bundle stays below the level `c`. The consequence for the
attaching maps needs further hypotheses: when the submanifold is compact and nondegenerate, `f` is
smooth and the normal bundle carries a fibre metric, the small negative disc bundles lie in `W`
(`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_pos_negativeDiscBundle_subset`),
so the homotopy restricts to a homotopy of the maps of pairs
`(D_ε(ν⁻), S_ε(ν⁻)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` through which `Θ₁` and `Θ₀ ∘ L` attach the
negative disc bundle (`exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization`, in the
namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`, in
`TauCeti.Geometry.Manifold.Morse.Bott.Thom.Transition`). The vertical linearization preserves the
normal Hessian (`normalHessian_verticalLinearization`, in the namespace
`TauCeti.SmoothEmbedding.IsCriticalSubmanifold`), so it maps the negative normal spaces to
subspaces on which the normal Hessian is negative definite.

## Main results

In the namespace `TauCeti.SmoothEmbedding.IsCriticalSubmanifold`:

* `exists_homotopy_normalForm_verticalLinearization`: for two normal forms `Θ₀` and `Θ₁` of the
  same critical submanifold, `Θ₁` is homotopic, near the zero section and through maps along which
  `f` is constant, to `Θ₀` composed with the vertical linearization of `Θ₀⁻¹ ∘ Θ₁`.
* `normalHessian_verticalLinearization`: the vertical linearization of `Θ₀⁻¹ ∘ Θ₁` preserves the
  normal Hessian.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding.IsCriticalSubmanifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {E' H' S P : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J 1 S] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {f : M → ℝ} {n k : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)

/-- Rescaling a quadratic value: if `c + ½ x = c + ½ t² y` with `t ≠ 0`, then
`c + ½ t⁻² x = c + ½ y`. -/
private theorem rescale_quadratic {c t x y : ℝ} (ht : t ≠ 0)
    (h : c + 2⁻¹ * (t * (t * y)) = c + 2⁻¹ * x) : c + 2⁻¹ * (t⁻¹ * (t⁻¹ * x)) = c + 2⁻¹ * y := by
  obtain rfl : x = t * (t * y) := by linarith
  field_simp

/-- The rescalings of the transition `Θ₀⁻¹ ∘ Θ₁` between two normal forms, on a neighbourhood `W`
of the zero section: they are jointly continuous for `t ∈ [0, 1]`, stay in the source of `Θ₀`,
and read through `Θ₀` they keep the value of `f`. -/
private theorem exists_verticalRescale_normalForm (h : i.IsCriticalSubmanifold f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hk : 1 ≤ k)
    (Θ₀ Θ₁ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M k)
    (hΘ₀z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₀.source)
    (hΘ₁z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₁.source)
    (hΘ₀i : ∀ s, Θ₀ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₁i : ∀ s, Θ₁ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₀f : ∀ x ∈ Θ₀.source, f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ₁f : ∀ x ∈ Θ₁.source, f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ W : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn), IsOpen W ∧
      (∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ W) ∧
      (∀ v ∈ W, v ∈ Θ₁.source ∧ Θ₁ v ∈ Θ₀.target) ∧
      ContinuousOn (uncurry (verticalRescale fun v ↦ Θ₀.symm (Θ₁ v))) (Icc 0 1 ×ˢ W) ∧
      ∀ v ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, verticalRescale (fun v ↦ Θ₀.symm (Θ₁ v)) t v ∈ Θ₀.source ∧
        f (Θ₀ (verticalRescale (fun v ↦ Θ₀.symm (Θ₁ v)) t v)) = f (Θ₁ v) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  set T := fun v ↦ Θ₀.symm (Θ₁ v)
  set O := Θ₀.source ∩ (Θ₁.source ∩ Θ₁ ⁻¹' Θ₀.target)
  have hΘ₁₀ (s : S) : Θ₁ (zeroSection P _ s) = Θ₀ (zeroSection P _ s) :=
    (hΘ₁i s).trans (hΘ₀i s).symm
  have hzO (s : S) : zeroSection P _ s ∈ O := ⟨hΘ₀z s, hΘ₁z s, by
    rw [mem_preimage, hΘ₁₀]
    exact Θ₀.map_source (hΘ₀z s)⟩
  have hT0 (s : S) : T (zeroSection P _ s) = zeroSection P _ s := by
    simp only [T]
    rw [hΘ₁₀]
    exact Θ₀.left_inv (hΘ₀z s)
  have hT (s : S) : ContMDiffAt (J.prod 𝓘(ℝ, P)) (J.prod 𝓘(ℝ, P)) 1 T (zeroSection P _ s) :=
    ((Θ₀.symm.contMDiffOn.contMDiffAt (Θ₀.open_target.mem_nhds (hzO s).2.2)).comp _
      (Θ₁.contMDiffOn.contMDiffAt (Θ₁.open_source.mem_nhds (hΘ₁z s)))).of_le hk
  obtain ⟨W, hWo, hzW, hWO, hWs, hWc, hWm⟩ := exists_isOpen_continuousOn_verticalRescale hT hT0
    (Θ₀.open_source.inter (Θ₁.toOpenPartialHomeomorph.isOpen_inter_preimage Θ₀.open_target))
    hzO
  -- Along the rescalings, `f` read through `Θ₀` keeps its value at `t = 1`, which is `f ∘ Θ₁`.
  have hfR (v) (hv : v ∈ W) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      f (Θ₀ (verticalRescale T t v)) = f (Θ₁ v) := by
    have hw := hWO (hWs v hv t (Ioc_subset_Icc_self ht))
    have hq : T ⟨v.proj, t • v.snd⟩ ∈ Θ₀.source := Θ₀.map_target hw.2.2
    have hTq : Θ₀ (T ⟨v.proj, t • v.snd⟩) = Θ₁ ⟨v.proj, t • v.snd⟩ := Θ₀.right_inv hw.2.2
    have hR : verticalRescale T t v ∈ Θ₀.source :=
      (hWm (mk_mem_prod (Ioc_subset_Icc_self ht) hv)).1
    have h₀ := hΘ₀f _ hR
    have h₁ := hΘ₀f _ hq
    rw [hTq, hΘ₁f _ hw.2.1] at h₁
    rw [h₀, hΘ₁f _ (hWO hv).2.1, verticalRescale_of_ne_zero T ht.1.ne']
    dsimp only at h₁ ⊢
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h₁ ⊢
    exact rescale_quadratic ht.1.ne' h₁
  refine ⟨W, hWo, hzW, fun v hv ↦ (hWO hv).2, hWc, fun v hv t ht ↦
    ⟨(hWm (mk_mem_prod ht hv)).1, ?_⟩⟩
  -- At `t = 0` the value follows by continuity in `t`: read through `Θ₀`, `f` is the continuous
  -- function `c + ½ Hessₛ (v, v)` of the normal vector.
  have : IsManifold I (0 + 2) M := by rwa [zero_add]
  have : IsManifold J (0 + 1) S := by rwa [zero_add]
  have hg : ContinuousOn (fun t ↦ f (Θ₀ (verticalRescale T t v))) (Icc 0 1) :=
    ((continuous_const.add (continuous_const.mul (h.contMDiff_normalHessian_apply_self hn (k := 0)
      (by simpa using ENat.one_le_iff_ne_zero_withTop.mpr hn) (by simpa using h.contMDiffAt)
      hdim).continuous)).comp_continuousOn
      (hWc.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hv⟩)).congr
      fun t ht ↦ hΘ₀f _ (hWm (mk_mem_prod ht hv)).1
  refine Set.EqOn.of_subset_closure (fun t ht ↦ hfR v hv t ht) hg continuousOn_const
    Ioc_subset_Icc_self ?_ ht
  rw [closure_Ioc zero_ne_one]

/-- **Two Morse–Bott normal forms differ, near the zero section, by the vertical linearization of
their transition.** Let `i : S → M` be a critical submanifold of a function `f`, and let
`Θ₀` and `Θ₁` be `C^k` partial diffeomorphisms (`k ≥ 1`) from the total space of its normal bundle
to `M`, each defined on a neighbourhood of the zero section and sending `0_s` to `i s`, which put
`f` in the Morse–Bott normal form `f (Θ v) = c + ½ Hessₛ (v, v)`. Let `L` be the vertical
linearization of the transition `Θ₀⁻¹ ∘ Θ₁` along the zero section. Then on some open
neighbourhood `W` of the zero section there is a homotopy `H` from `Θ₁` to `v ↦ Θ₀ (L v)` along
which `f` is constant at each point: `f (H (t, v)) = f (Θ₁ v)`. -/
theorem exists_homotopy_normalForm_verticalLinearization (h : i.IsCriticalSubmanifold f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hk : 1 ≤ k)
    (Θ₀ Θ₁ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M k)
    (hΘ₀z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₀.source)
    (hΘ₁z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₁.source)
    (hΘ₀i : ∀ s, Θ₀ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₁i : ∀ s, Θ₁ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₀f : ∀ x ∈ Θ₀.source, f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ₁f : ∀ x ∈ Θ₁.source, f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ W : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn), IsOpen W ∧
      (∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ W) ∧
      ∃ H : C(unitInterval × W, M), (∀ v, H (0, v) = Θ₁ v) ∧
        (∀ v : W, H (1, v) = Θ₀ ⟨v.val.proj,
          verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) v.val.proj v.val.snd⟩) ∧
        ∀ t v, f (H (t, v)) = f (Θ₁ v) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  obtain ⟨W, hWo, hzW, hWO, hWc, hWm⟩ := exists_verticalRescale_normalForm hn h hdim hk Θ₀ Θ₁
    hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f
  set T := fun w ↦ Θ₀.symm (Θ₁ w)
  have hmem (p : unitInterval × W) : ((unitInterval.symm p.1 : ℝ), (p.2 : TotalSpace P _)) ∈
      Icc (0 : ℝ) 1 ×ˢ W := ⟨(unitInterval.symm p.1).property, p.2.property⟩
  refine ⟨W, hWo, hzW, ⟨fun p ↦ Θ₀ (verticalRescale T (unitInterval.symm p.1) p.2), ?_⟩, ?_, ?_,
    fun t v ↦ (hWm v v.property _ (unitInterval.symm t).property).2⟩
  · have hR : Continuous fun p : unitInterval × W ↦ verticalRescale T (unitInterval.symm p.1) p.2 :=
      (hWc.comp_continuous (by fun_prop) hmem).congr fun p ↦ by
        rw [comp_apply, uncurry_apply_pair]
    exact Θ₀.contMDiffOn.continuousOn.comp_continuous hR
      fun p ↦ (hWm _ p.2.property _ (unitInterval.symm p.1).property).1
  · intro v
    simp only [ContinuousMap.coe_mk, unitInterval.symm_zero, Set.Icc.coe_one, verticalRescale_one]
    exact Θ₀.right_inv (hWO v v.property).2
  · intro v
    simp only [ContinuousMap.coe_mk, unitInterval.symm_one, Set.Icc.coe_zero, verticalRescale_zero]

/-- **The vertical linearization of the transition between two Morse–Bott normal forms preserves
the normal Hessian.** Under the hypotheses of
`exists_homotopy_normalForm_verticalLinearization`, the vertical linearization `L` of
`Θ₀⁻¹ ∘ Θ₁` along the zero section satisfies `Hessₛ (L u, L u) = Hessₛ (u, u)` for every normal
vector `u` at every point `s`. -/
theorem normalHessian_verticalLinearization (h : i.IsCriticalSubmanifold f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hk : 1 ≤ k)
    (Θ₀ Θ₁ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M k)
    (hΘ₀z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₀.source)
    (hΘ₁z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₁.source)
    (hΘ₀i : ∀ s, Θ₀ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₁i : ∀ s, Θ₁ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₀f : ∀ x ∈ Θ₀.source, f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ₁f : ∀ x ∈ Θ₁.source, f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (s : S) (u : i.isImmersion.NormalSpace s hn) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    h.normalHessian hn s (verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) s u)
      (verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) s u) = h.normalHessian hn s u u := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  obtain ⟨W, hWo, hzW, hWO, -, hWm⟩ := exists_verticalRescale_normalForm hn h hdim hk Θ₀ Θ₁
    hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f
  set T := fun w ↦ Θ₀.symm (Θ₁ w)
  set e := trivializationAt P (fun s ↦ i.isImmersion.NormalSpace s hn) s
  have hs : s ∈ e.baseSet := mem_baseSet_trivializationAt P _ s
  -- Some nonzero multiple `a • u` lies in `W`.
  have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, (⟨s, a • u⟩ : TotalSpace P _) ∈ W := by
    have hσ : ContinuousAt (fun a : ℝ ↦ (⟨s, e.symm s (a • (e ⟨s, u⟩).2)⟩ :
        TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)) 0 :=
      (e.continuousAt_mk_symm hs ((0 : ℝ) • (e ⟨s, u⟩).2)).comp
        (f := fun a : ℝ ↦ (s, a • (e ⟨s, u⟩).2)) (by fun_prop)
    have h0 : (⟨s, e.symm s ((0 : ℝ) • (e ⟨s, u⟩).2)⟩ : TotalSpace P _) ∈ W := by
      rw [zero_smul, e.mk_symm_zero ℝ hs]
      exact hzW s
    filter_upwards [nhdsWithin_le_nhds (hσ.preimage_mem_nhds (hWo.mem_nhds h0))] with a ha
    rwa [mem_preimage, e.symm_apply_smul hs, e.symm_apply_apply_mk hs] at ha
  obtain ⟨a, ha, ha0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h₀ := (hWm _ ha 0 ⟨le_rfl, zero_le_one⟩)
  rw [verticalRescale_zero] at h₀
  rw [hΘ₀f _ h₀.1, hΘ₁f _ (hWO _ ha).1] at h₀
  dsimp only at h₀
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h₀
  have ha2 : a * a ≠ 0 := mul_ne_zero ha0 ha0
  have h₂ : a * a * h.normalHessian hn s (verticalLinearization T s u)
      (verticalLinearization T s u) = a * a * h.normalHessian hn s u u := by
    linear_combination 2 * h₀.2
  exact mul_left_cancel₀ ha2 h₂

end TauCeti.SmoothEmbedding.IsCriticalSubmanifold
