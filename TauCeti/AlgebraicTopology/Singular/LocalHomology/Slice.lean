/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Local homology of a slice cut out by a normal coordinate

Let `e : T → V × F` be a chart of a space `T` around a point `x`, with values in a product of
real normed spaces of finite dimensions `a` and `b`, and let `C ⊆ T` be the slice which `e` cuts
out by its first, *normal*, coordinate: on the source of `e`, a point lies in `C` exactly when its
normal coordinate is `0`. Then `C` is a topological manifold of dimension `b` near `x`, with the
chart `y ↦ (e y).2`.

Let `h : T → T` be a continuous map fixing `x`, with `x` its only preimage of `x`, mapping `C` into
itself, and preserving the normal coordinate: `(e (h y)).1 = (e y).1` wherever both sides are
defined. This file proves that `h` acts on the local orientation line `H_b(C, C ∖ {x}; ℤ)` of the
slice as it acts on the local orientation line `H_(a+b)(T, T ∖ {x}; ℤ)` of `T`
(`TauCeti.localHomologyMap_uliftInt_slice_eq_smul`): if one is multiplication by an integer `ε`,
so is the other. This is the topological content of the statement that a transverse preimage
`ν⁻¹(0)` of a map `ν : T → V` invariant under a symmetry carries the orientation behaviour of the
ambient space: the symmetry acts trivially on the normal line, so its local degree on `T` is its
local degree on the slice. It is how the local orientability of the fiber product of two implicit
atlases, cut out of their product by the normal coordinate of the diagonal composed with the
matching maps, follows from that of the product.

More generally, let `h` transform the normal coordinate by an injective linear map `L`,
`(e (h y)).1 = L (e y).1`, as a symmetry acting linearly on the normal directions does. If `h`
acts on the local orientation line of the slice by `ε`, then it acts on that of `T` by
`sign (det L) * ε` (`TauCeti.localHomologyMap_uliftInt_eq_sign_det_mul_smul_of_slice`): the local
orientation line of `T` along `C` is that of `C` times that of the normal directions, on which
`L` acts by the sign of its determinant
(`TauCeti.localHomologyMap_continuousLinearMap_eq_sign_det_smul`). This is how a symmetry of an
implicit atlas compares on the thickening `X_J` and on the zero set of the extra obstruction
`s_(J ∖ I)`, which `Γ_J` transforms through its representation on `E_(J ∖ I)`.

Two general statements about local degrees with coefficients `ℤ` make up the argument.

* **Comparison through a chart up to homotopy**
  (`TauCeti.localHomologyMap_uliftInt_eq_smul_of_homotopy_chart`). If `Φ : Z → T` is a chart with
  `Φ w₀ = x`, and `Φ ∘ p` and `f ∘ Φ` are homotopic near `w₀` through maps sending no point other
  than `w₀` to `x`, then `p` acts on the local homology of `Z` at `w₀` as `f` acts on that of `T`
  at `x`. For the slice, `Φ(v, c) = e⁻¹(v, (e c).2)` is a chart of `T` on `V × C`, and since `h`
  preserves the normal coordinate, `(τ, v, c) ↦ e⁻¹(v, (e (h (e⁻¹(τ v, (e c).2)))).2)` is such a
  homotopy from `Φ ∘ (id × h|_C)` to `h ∘ Φ`.
* **Cancelling an identity factor** (`TauCeti.localHomologyMap_uliftInt_eq_smul_of_prodMap_id`).
  If `id_V × g` acts on the local homology of `V × Y` at `(0, y)` as multiplication by `ε`, so
  does `g` on the local homology of `Y` at `y`. This is the converse of the product rule
  `TauCeti.localHomologyMap_uliftInt_prodMap_eq_smul` for an identity factor, and is proved beside
  it in `TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod`.

For a linear `L`, the same chart and homotopy compare `h` with `L × k`, and the product rule
`TauCeti.localHomologyMap_uliftInt_prodMap_eq_smul` computes the action of `L × k`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, local homology and local orientations, and
  Section 3.B, the Künneth formula for relative homology.
-/

public section

noncomputable section

open CategoryTheory Set Topology Module Metric

namespace TauCeti

variable {T V F : Type} [TopologicalSpace T] [T1Space T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [T1Space T] [FiniteDimensional ℝ V] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Near a point `x` of the source of a chart `e : T → V × F` whose first coordinate vanishes at
`x`, and fixed by a continuous map `h`, and for a continuous linear map `L` of `V`: there is
`δ > 0` such that for `‖v‖ < δ`, `dist y (e x).2 < δ` and `t ∈ [0, 1]`, the point `(t v, y)` lies
in the target of `e`, `h` sends `e⁻¹(t v, y)` into the source of `e`, and
`(L v, (e (h (e⁻¹(t v, y)))).2)` lies in the target of `e`. -/
private theorem exists_pos_forall_mem_target (e : OpenPartialHomeomorph T (V × F)) {x : T}
    (hx : x ∈ e.source) (hx₁ : (e x).1 = 0) {h : C(T, T)} (hxx : h x = x) (L : V →L[ℝ] V) :
    ∃ δ > 0, ∀ v : V, ‖v‖ < δ → ∀ y : F, dist y (e x).2 < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      (t • v, y) ∈ e.target ∧ h (e.symm (t • v, y)) ∈ e.source ∧
        (L v, (e (h (e.symm (t • v, y)))).2) ∈ e.target := by
  -- Membership in a ball about `e x`, whose first coordinate is `0`.
  have hmem : ∀ (w : V × F) (s : ℝ), w ∈ ball (e x) s ↔ ‖w.1‖ < s ∧ dist w.2 (e x).2 < s :=
    fun w s ↦ by rw [mem_ball, Prod.dist_eq, max_lt_iff, hx₁, dist_zero_right]
  -- A ball about `e x` on which `h ∘ e⁻¹` lands in the source of `e`, with image under `e` in a
  -- ball inside the target of `e`.
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  have hval : h (e.symm (e x)) = x := by rw [e.left_inv hx, hxx]
  have hc₁ : ContinuousAt (fun z ↦ h (e.symm z)) (e x) :=
    h.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source hx))
  have hc₂ : ContinuousAt (fun z ↦ e (h (e.symm z))) (e x) :=
    ContinuousAt.comp_of_eq (e.continuousAt hx) hc₁ hval
  have hc₃ : ContinuousAt (fun z : V × F ↦ (L z.1, z.2)) (e x) := by fun_prop
  have hval₃ : (L (e x).1, (e x).2) = e x := Prod.ext (by simp [hx₁]) rfl
  have hev : ∀ᶠ z in 𝓝 (e x), ((h (e.symm z) ∈ e.source ∧ e (h (e.symm z)) ∈ ball (e x) r) ∧
      z ∈ ball (e x) r) ∧ (L z.1, z.2) ∈ ball (e x) r :=
    Filter.Eventually.and (Filter.Eventually.and (Filter.Eventually.and
      (hc₁.preimage_mem_nhds (by rw [hval]; exact e.open_source.mem_nhds hx))
      (hc₂.preimage_mem_nhds (by simpa [hval] using ball_mem_nhds (e x) hr)))
      (ball_mem_nhds _ hr))
      (hc₃.preimage_mem_nhds (by rw [hval₃]; exact ball_mem_nhds _ hr))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨δ, hδ, fun v hv y hy t ht ↦ ?_⟩
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, (s • v, y) ∈ ball (e x) δ := fun s hs ↦ by
    refine (hmem _ _).2 ⟨?_, hy⟩
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hv
  obtain ⟨⟨⟨hs, hb⟩, hbr⟩, -⟩ := hδs _ (hball t ht)
  have h1 := (hδs _ (hball 1 ⟨zero_le_one, le_rfl⟩)).2
  exact ⟨hrt hbr, hs, hrt ((hmem _ _).2 ⟨by simpa using ((hmem _ _).1 h1).1, ((hmem _ _).1 hb).2⟩)⟩

/-- **Comparing local degrees through a chart, up to homotopy.** Let `Φ : Z → T` be a chart, let
`U` be an open subset of its source containing `w₀`, with `Φ w₀ = x`, and let `f : T → T` and
`p : Z → Z` have no preimages of `x` and of `w₀` other than `x` and `w₀`, with `p` mapping `U` into
the source of `Φ`. Suppose that `Φ ∘ p` and `f ∘ Φ` are homotopic on `U` through maps sending no
point other than `w₀` to `x`. If `f` acts on `Hₖ(T, T ∖ {x}; ℤ)` as multiplication by an integer
`ε`, then `p` acts on `Hₖ(Z, Z ∖ {w₀}; ℤ)` as multiplication by `ε`. -/
theorem localHomologyMap_uliftInt_eq_smul_of_homotopy_chart {Z : Type} [TopologicalSpace Z]
    [T1Space Z] (Φ : OpenPartialHomeomorph Z T) {U : Set Z} (hU : IsOpen U)
    (hUΦ : U ⊆ Φ.source) {w₀ : Z} (hw₀ : w₀ ∈ U) {x : T} (hΦx : Φ w₀ = x) {f : C(T, T)}
    (hf : f ⁻¹' {x} ⊆ {x}) {p : C(Z, Z)} (hp : p ⁻¹' {w₀} ⊆ {w₀})
    (hpU : ∀ w ∈ U, p w ∈ Φ.source) (G : C(unitInterval × U, T))
    (hG₀ : ∀ w : U, G (0, w) = Φ (p w)) (hG₁ : ∀ w : U, G (1, w) = f (Φ w))
    (hGx : ∀ (τ : unitInterval) (w : U), G (τ, w) = x → (w : Z) = w₀) {k : ℕ} {ε : ℤ}
    (hε : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf k = ε • 𝟙 _) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) p hp k = ε • 𝟙 _ := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  -- The maps between `U`, the source of `Φ`, `Z` and `T`, and the homotopy `G`.
  have hΦemb : IsOpenEmbedding (Φ.source.domRestrict Φ) := Φ.isOpenEmbedding_restrict
  let ΦS : C(Φ.source, T) := ⟨Φ.source.domRestrict Φ, hΦemb.continuous⟩
  let incl : C(U, Φ.source) := ⟨fun w ↦ ⟨w.val, hUΦ w.property⟩, continuous_subtypeVal.subtype_mk _⟩
  let PU : C(U, Φ.source) :=
    ⟨fun w ↦ ⟨p w.val, hpU w.val w.property⟩,
      (p.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let ιU : C(U, Z) := ⟨Subtype.val, continuous_subtypeVal⟩
  let ιS : C(Φ.source, Z) := ⟨Subtype.val, continuous_subtypeVal⟩
  let H : ContinuousMap.Homotopy (ΦS.comp PU) (f.comp (ΦS.comp incl)) :=
    { toContinuousMap := G, map_zero_left := hG₀, map_one_left := hG₁ }
  -- The preimages of the base points.
  set u₀ : U := ⟨w₀, hw₀⟩
  set s₀ : Φ.source := ⟨w₀, hUΦ hw₀⟩
  have h₀ : (ΦS.comp PU) ⁻¹' {x} ⊆ {u₀} := fun w hw ↦ Subtype.ext (hGx 0 w ((hG₀ w).trans hw))
  have h₁ : (f.comp (ΦS.comp incl)) ⁻¹' {x} ⊆ {u₀} := fun w hw ↦
    Subtype.ext (hGx 1 w ((hG₁ w).trans hw))
  have hΦpre : ΦS ⁻¹' {x} = {s₀} := by
    ext s
    refine ⟨fun hs ↦ Subtype.ext (Φ.injOn s.property (hUΦ hw₀) ((mem_singleton_iff.1 hs).trans
      hΦx.symm)), fun hs ↦ by rw [mem_singleton_iff.1 hs]; exact hΦx⟩
  have hincl : incl ⁻¹' {s₀} ⊆ {u₀} := fun w hw ↦
    Subtype.ext (congrArg Subtype.val (hw : incl w = s₀) : (w : Z) = w₀)
  have hPU : PU ⁻¹' {s₀} ⊆ {u₀} := fun w hw ↦
    Subtype.ext (hp (congrArg Subtype.val (hw : PU w = s₀)))
  have hιU : ιU ⁻¹' {w₀} = {u₀} := by ext; simp [ιU, u₀, Subtype.ext_iff]
  have hιS : ιS ⁻¹' {w₀} = {s₀} := by ext; simp [ιS, s₀, Subtype.ext_iff]
  -- The open embeddings `Φ` and `U ⊆ Z` induce isomorphisms of local homology.
  have : IsIso (localHomologyMap R ΦS hΦpre.subset k) :=
    isIso_localHomologyMap R ΦS hΦemb hΦpre isClosed_singleton (singleton_subset_iff.2 ⟨s₀, hΦx⟩) k
  have : IsIso (localHomologyMap R ιU hιU.subset k) :=
    isIso_localHomologyMap R ιU hU.isOpenEmbedding_subtypeVal hιU isClosed_singleton
      (singleton_subset_iff.2 ⟨u₀, rfl⟩) k
  -- By the homotopy, `p` on `U` acts as `ε` times the inclusion, read in the source of `Φ`.
  have hPU_eq : localHomologyMap R PU hPU k = ε • localHomologyMap R incl hincl k := by
    rw [← cancel_mono (localHomologyMap R ΦS hΦpre.subset k), localHomologyMap_comp,
      localHomologyMap_eq_of_homotopy R H (fun τ w hw hHw ↦ hw (Subtype.ext (hGx τ w hHw))) h₀ h₁]
    have e1 : localHomologyMap R incl hincl k ≫ localHomologyMap R ΦS hΦpre.subset k ≫
        localHomologyMap R f hf k = localHomologyMap R (f.comp (ΦS.comp incl)) h₁ k := by
      simp only [localHomologyMap_comp]
      exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k
    rw [← e1, hε]
    simp
  -- Read in `Z`, through the isomorphism induced by the open embedding `U ⊆ Z`.
  rw [← cancel_epi (localHomologyMap R ιU hιU.subset k)]
  have e2 : localHomologyMap R PU hPU k ≫ localHomologyMap R ιS hιS.subset k =
      localHomologyMap R ιU hιU.subset k ≫ localHomologyMap R p hp k := by
    simp only [localHomologyMap_comp]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k
  have e3 : localHomologyMap R incl hincl k ≫ localHomologyMap R ιS hιS.subset k =
      localHomologyMap R ιU hιU.subset k := by
    simp only [localHomologyMap_comp]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k
  rw [← e2, hPU_eq, ← e3]
  simp

omit [T1Space T] [FiniteDimensional ℝ V] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The homotopy `(τ, v, c) ↦ e⁻¹(L v, (e (h (e⁻¹(τ v, (e c).2)))).2)` on a set `U ⊆ V × C` where
it is defined, for `h` transforming the first coordinate of `e` by an injective continuous linear
map `L`: it runs from `(v, c) ↦ e⁻¹(L v, (e (h c)).2)` to `(v, c) ↦ h (e⁻¹(v, (e c).2))`, and
sends no point other than `(0, x)` to the point `x` of the slice `C` fixed by `h`. -/
private theorem exists_sliceHomotopy (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : T} (hxC : x ∈ C) (hx : x ∈ e.source)
    {h : C(T, T)} (hh : h ⁻¹' {x} ⊆ {x}) {L : V →L[ℝ] V} (hL : Function.Injective L)
    (hν : ∀ y ∈ e.source, h y ∈ e.source → (e (h y)).1 = L (e y).1) {k : C(C, C)}
    (hk : ∀ y, (k y : T) = h y) {U : Set (V × C)} (hU : ∀ w ∈ U, (w.2 : T) ∈ e.source)
    (hkey : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t • w.1, (e w.2).2) ∈ e.target ∧
      h (e.symm (t • w.1, (e w.2).2)) ∈ e.source ∧
      (L w.1, (e (h (e.symm (t • w.1, (e w.2).2)))).2) ∈ e.target) :
    ∃ G : C(unitInterval × U, T), (∀ w : U, G (0, w) = e.symm (L w.val.1, (e (k w.val.2)).2)) ∧
      (∀ w : U, G (1, w) = h (e.symm (w.val.1, (e w.val.2).2))) ∧
      ∀ (τ : unitInterval) (w : U), G (τ, w) = x → (w : V × C) = (0, ⟨x, hxC⟩) := by
  -- On the slice, `e⁻¹(0, (e c).2) = c`.
  have hslice : ∀ c : C, (c : T) ∈ e.source → e.symm (0, (e c).2) = c := fun c hc ↦ by
    have : ((0 : V), (e c).2) = e c := Prod.ext ((hC c hc).1 c.property).symm rfl
    rw [this, e.left_inv hc]
  -- Continuity, as a composition of maps continuous where they are evaluated.
  have hψc : Continuous fun w : U ↦ (e w.val.2).2 :=
    continuous_snd.comp (e.continuousOn.comp_continuous
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))
      fun w ↦ hU _ w.property)
  have hβ : Continuous fun p : unitInterval × U ↦ e.symm ((p.1 : ℝ) • p.2.val.1, (e p.2.val.2).2) :=
    e.continuousOn_symm.comp_continuous (((continuous_subtypeVal.comp continuous_fst).smul
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))).prodMk
      (hψc.comp continuous_snd)) fun p ↦ (hkey _ p.2.property _ p.1.property).1
  have hγ : Continuous fun p : unitInterval × U ↦
      e (h (e.symm ((p.1 : ℝ) • p.2.val.1, (e p.2.val.2).2))) :=
    e.continuousOn.comp_continuous (h.continuous.comp hβ) fun p ↦
      (hkey _ p.2.property _ p.1.property).2.1
  refine ⟨⟨fun p ↦ e.symm (L p.2.val.1, (e (h (e.symm ((p.1 : ℝ) • p.2.val.1,
      (e p.2.val.2).2)))).2), e.continuousOn_symm.comp_continuous
      ((L.continuous.comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))).prodMk
        (continuous_snd.comp hγ)) fun p ↦ (hkey _ p.2.property _ p.1.property).2.2⟩,
    fun w ↦ ?_, fun w ↦ ?_, fun τ w hw ↦ ?_⟩
  · simp [hk, hslice _ (hU _ w.property)]
  · -- At `τ = 1`, `h` sends the first coordinate `v` of `e⁻¹(v, (e c).2)` to `L v`.
    obtain ⟨ht, hs, -⟩ := hkey _ w.property 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at ht hs
    have h1 : (L w.val.1, (e (h (e.symm (w.val.1, (e w.val.2).2)))).2) =
        e (h (e.symm (w.val.1, (e w.val.2).2))) :=
      Prod.ext (by rw [hν _ (e.map_target ht) hs, e.right_inv ht]) rfl
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, one_smul]
    rw [h1, e.left_inv hs]
  · -- A point sent to `x` has first coordinate `0`, so it is `(0, c)` with `h c = x`.
    obtain ⟨-, hs, ht⟩ := hkey _ w.property τ τ.property
    have he := congrArg e hw
    simp only [ContinuousMap.coe_mk] at he
    rw [e.right_inv ht, ← Prod.mk.eta (p := e x), (hC x hx).1 hxC, Prod.mk.injEq] at he
    obtain ⟨hLv, hy⟩ := he
    have hv : w.val.1 = 0 := hL (hLv.trans (map_zero L).symm)
    rw [hv, smul_zero, hslice _ (hU _ w.property)] at hy hs
    have hkC : h w.val.2 ∈ C := by rw [← hk]; exact (k w.val.2).property
    have hex : e (h w.val.2) = e x :=
      Prod.ext (((hC _ hs).1 hkC).trans ((hC x hx).1 hxC).symm) hy
    exact Prod.ext hv (Subtype.ext (mem_singleton_iff.1 (hh (e.injOn hs hx hex))))

omit [FiniteDimensional ℝ V] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The comparison behind the slice theorems. Let `e : T → V × F` be a chart around `x ∈ C`, on
whose source `C` is the zero set of the first coordinate, and let `h : T → T` fix `x`, with no
other preimage of `x`, restrict to a map `k : C → C`, and transform the first coordinate of `e` by
an injective continuous linear map `L`. Then the slice has a chart `ψ` at `x`, and whenever `h`
acts on `Hⱼ(T, T ∖ {x}; ℤ)` as multiplication by `ε`, so does `L × k` on
`Hⱼ(V × C, V × C ∖ {(0, x)}; ℤ)`: through the chart `Φ(v, c) = e⁻¹(v, (e c).2)` of `T` on `V × C`,
the maps `Φ ∘ (L × k)` and `h ∘ Φ` are homotopic near `(0, x)` (`exists_sliceHomotopy`). -/
private theorem exists_chart_forall_localHomologyMap_eq_smul_of_slice
    (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : T} (hxC : x ∈ C) (hx : x ∈ e.source)
    {h : C(T, T)} (hxx : h x = x) (hh : h ⁻¹' {x} ⊆ {x}) {L : V →L[ℝ] V}
    (hL : Function.Injective L)
    (hν : ∀ y ∈ e.source, h y ∈ e.source → (e (h y)).1 = L (e y).1) {k : C(C, C)}
    (hk : ∀ y, (k y : T) = h y) {P : C(V × C, V × C)} (hPw : ∀ w, P w = (L w.1, k w.2))
    (hP : P ⁻¹' {((0 : V), ⟨x, hxC⟩)} ⊆ {((0 : V), ⟨x, hxC⟩)}) :
    ∃ ψ : OpenPartialHomeomorph C F, ⟨x, hxC⟩ ∈ ψ.source ∧ ∀ (j : ℕ) (ε : ℤ),
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h hh j = ε • 𝟙 _ →
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) P hP j = ε • 𝟙 _ := by
  -- The chart `ψ c = (e c).2` of the slice, and the chart `Φ(v, c) = e⁻¹(v, (e c).2)` of `T`.
  have : Nonempty C := ⟨⟨x, hxC⟩⟩
  let ψ : OpenPartialHomeomorph C F := (e.subtypeFst (t := {(0 : V)}) fun y hy ↦
    (hC y hy).trans mem_singleton_iff.symm).transHomeomorph (Homeomorph.uniqueProd _ _)
  have hψ : ∀ c : C, ψ c = (e c).2 := fun c ↦ by simp [ψ]
  have hψs : ψ.source = Subtype.val ⁻¹' e.source := by simp [ψ]
  let Φ : OpenPartialHomeomorph (V × C) T :=
    ((OpenPartialHomeomorph.refl V).prod ψ).trans e.symm
  have hΦ : ∀ w, Φ w = e.symm (w.1, (e w.2).2) := fun w ↦ by simp [Φ, hψ]
  have hΦs : ∀ w : V × C, w ∈ Φ.source ↔ (w.2 : T) ∈ e.source ∧ (w.1, (e w.2).2) ∈ e.target :=
    fun w ↦ by simp [Φ, hψs, hψ]
  refine ⟨ψ, by rw [hψs]; exact hx, fun j ε hε ↦ ?_⟩
  -- The neighbourhood `U` of `(0, x)` in `V × C` on which the homotopy is defined.
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_forall_mem_target e hx (hC x hx |>.1 hxC) hxx L
  let U : Set (V × C) := ball (0 : V) δ ×ˢ (ψ.source ∩ ψ ⁻¹' ball (e x).2 δ)
  have memU : ∀ w : V × C, w ∈ U ↔ ‖w.1‖ < δ ∧ (w.2 : T) ∈ e.source ∧ dist (e w.2).2 (e x).2 < δ :=
    fun w ↦ by simp [U, hψs, hψ, mem_ball, dist_zero_right]
  have hkey : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t • w.1, (e w.2).2) ∈ e.target ∧
      h (e.symm (t • w.1, (e w.2).2)) ∈ e.source ∧
      (L w.1, (e (h (e.symm (t • w.1, (e w.2).2)))).2) ∈ e.target := fun w hw ↦
    hδs _ ((memU w).1 hw).1 _ ((memU w).1 hw).2.2
  have hsrc : ∀ w ∈ U, (w.2 : T) ∈ e.source := fun w hw ↦ ((memU w).1 hw).2.1
  obtain ⟨G, hG₀, hG₁, hGx⟩ := exists_sliceHomotopy e hC hxC hx hh hL hν hk hsrc hkey
  have hΦx : Φ ((0 : V), ⟨x, hxC⟩) = x := by
    have h0 : ((0 : V), (e x).2) = e x := Prod.ext ((hC x hx).1 hxC).symm rfl
    rw [hΦ]
    dsimp only
    rw [h0, e.left_inv hx]
  -- Through `Φ`, `h` is homotopic to `P = L × k`, which therefore acts on local homology by `ε`.
  refine localHomologyMap_uliftInt_eq_smul_of_homotopy_chart Φ
    (isOpen_ball.prod (ψ.isOpen_inter_preimage isOpen_ball))
    (fun w hw ↦ (hΦs w).2 ⟨hsrc w hw, by simpa using (hkey w hw 1 ⟨zero_le_one, le_rfl⟩).1⟩)
    ((memU _).2 ⟨by simp [hδ], hx, by simp [hδ]⟩)
    hΦx hh hP (fun w hw ↦ ?_) G (fun w ↦ (hG₀ w).trans (by rw [hΦ, hPw]))
    (fun w ↦ (hG₁ w).trans (congrArg h (hΦ _).symm)) hGx hε
  -- `P` maps `U` into the source of `Φ`.
  obtain ⟨-, hs, ht⟩ := hkey w hw 0 ⟨le_rfl, zero_le_one⟩
  have h0 : e.symm ((0 : ℝ) • w.1, (e w.2).2) = w.2 := by
    rw [zero_smul, ← (Prod.ext ((hC _ (hsrc w hw)).1 w.2.property) rfl :
      e w.2 = ((0 : V), (e w.2).2)), e.left_inv (hsrc w hw)]
  rw [h0] at hs ht
  rw [hPw]
  exact (hΦs _).2 ⟨by simpa [hk] using hs, by simpa [hk] using ht⟩

/-- **A map preserving a normal coordinate acts on the local homology of the slice as on the
ambient space.** Let `e : T → V × F` be a chart around `x ∈ C`, where `V` and `F` have finite
dimensions `a` and `b`, and on whose source `C` is the zero set of the first coordinate. Let
`h : T → T` fix `x`, with no other preimage of `x`, restrict to a map `k : C → C`, and preserve the
first coordinate of `e`. If `h` acts on `H_(a+b)(T, T ∖ {x}; ℤ)` as multiplication by `ε`, then
`k` acts on `H_b(C, C ∖ {x}; ℤ)` as multiplication by `ε`. -/
theorem localHomologyMap_uliftInt_slice_eq_smul (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : T} (hxC : x ∈ C) (hx : x ∈ e.source)
    {h : C(T, T)} (hxx : h x = x) (hh : h ⁻¹' {x} ⊆ {x})
    (hν : ∀ y ∈ e.source, h y ∈ e.source → (e (h y)).1 = (e y).1) {k : C(C, C)}
    (hk : ∀ y, (k y : T) = h y) (hk' : k ⁻¹' {⟨x, hxC⟩} ⊆ {⟨x, hxC⟩}) {a b : ℕ}
    (ha : finrank ℝ V = a) (hb : finrank ℝ F = b) {ε : ℤ}
    (hε : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h hh (a + b) = ε • 𝟙 _) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) k hk' b = ε • 𝟙 _ := by
  subst ha hb
  have hP : (ContinuousMap.id V).prodMap k ⁻¹' {((0 : V), ⟨x, hxC⟩)} ⊆ {((0 : V), ⟨x, hxC⟩)} :=
    fun w hw ↦ by
      simp only [mem_preimage, mem_singleton_iff, ContinuousMap.prodMap_apply, Prod.map,
        ContinuousMap.id_apply, Prod.mk.injEq] at hw
      exact Prod.ext hw.1 (hk' hw.2)
  -- Through the chart, `id × k` acts on local homology as `h` does, by `ε`; cancel the identity.
  obtain ⟨ψ, hψx, hcomp⟩ := exists_chart_forall_localHomologyMap_eq_smul_of_slice e hC hxC hx hxx
    hh (L := ContinuousLinearMap.id ℝ V) Function.injective_id
    (fun y hy hhy ↦ by simpa using hν y hy hhy) hk (fun _ ↦ rfl) hP
  exact localHomologyMap_uliftInt_eq_smul_of_prodMap_id ψ hψx hk' hP rfl rfl (hcomp _ _ hε)

/-- **A map transforming a normal coordinate linearly acts on the ambient local homology as on the
slice, times the sign of the linear map.** Let `e : T → V × F` be a chart around `x ∈ C`, where
`V` and `F` have finite dimensions `a` and `b`, and on whose source `C` is the zero set of the
first coordinate. Let `h : T → T` fix `x`, with no other preimage of `x`, restrict to a map
`k : C → C`, and transform the first coordinate of `e` by an injective continuous linear map `L`:
`(e (h y)).1 = L (e y).1`. If `k` acts on `H_b(C, C ∖ {x}; ℤ)` as multiplication by `ε`, then `h`
acts on `H_(a+b)(T, T ∖ {x}; ℤ)` as multiplication by `sign (det L) * ε`.

This is the normal factor of a local orientation of `T` along `C`: near `C`, the local
orientation line of `T` is that of `C` tensored with that of the normal directions `V`, on which
`h` acts by the sign of `det L` (`TauCeti.localHomologyMap_continuousLinearMap_eq_sign_det_smul`).
For `L` the identity it is the converse of `TauCeti.localHomologyMap_uliftInt_slice_eq_smul`. -/
theorem localHomologyMap_uliftInt_eq_sign_det_mul_smul_of_slice
    (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : T} (hxC : x ∈ C) (hx : x ∈ e.source)
    {h : C(T, T)} (hxx : h x = x) (hh : h ⁻¹' {x} ⊆ {x}) {L : V →L[ℝ] V}
    (hL : Function.Injective L)
    (hν : ∀ y ∈ e.source, h y ∈ e.source → (e (h y)).1 = L (e y).1) {k : C(C, C)}
    (hk : ∀ y, (k y : T) = h y) (hk' : k ⁻¹' {⟨x, hxC⟩} ⊆ {⟨x, hxC⟩}) {a b : ℕ}
    (ha : finrank ℝ V = a) (hb : finrank ℝ F = b) {ε : ℤ}
    (hε : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) k hk' b = ε • 𝟙 _) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h hh (a + b) =
      ((SignType.sign L.det : ℤ) * ε) • 𝟙 _ := by
  subst ha hb
  have hL0 : ContinuousMap.ofClass L ⁻¹' {0} ⊆ {0} := fun v hv ↦
    hL ((mem_singleton_iff.1 hv).trans (map_zero L).symm)
  have hP : (ContinuousMap.ofClass L).prodMap k ⁻¹' {((0 : V), ⟨x, hxC⟩)} ⊆
      {((0 : V), ⟨x, hxC⟩)} := fun w hw ↦ by
    simp only [mem_preimage, mem_singleton_iff, ContinuousMap.prodMap_apply, Prod.map,
      Prod.mk.injEq] at hw
    exact Prod.ext (hL0 hw.1) (hk' hw.2)
  obtain ⟨ψ, hψx, hcomp⟩ := exists_chart_forall_localHomologyMap_eq_smul_of_slice e hC hxC hx hxx
    hh hL hν hk (fun _ ↦ rfl) hP
  -- `h` acts on the local homology of `T` at `x`, free of rank one, by an integer `c`.
  obtain ⟨c, hc, -⟩ := Iso.existsUnique_eq_zsmul_id_of_uliftInt
    (singularHomologyComplSingletonFinrankIso _ e hx) (localHomologyMap _ h hh (finrank ℝ (V × F)))
  rw [Module.finrank_prod] at hc
  -- By the product rule, `L × k` acts by `sign (det L) * ε`; through the chart it acts by `c`.
  have hprod := localHomologyMap_uliftInt_prodMap_eq_smul (OpenPartialHomeomorph.refl V)
    (mem_univ 0) ψ hψx rfl rfl hL0 hk' hP
    (localHomologyMap_continuousLinearMap_eq_sign_det_smul _ L hL0 _) hε
  have hiso := singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ))
    ((OpenPartialHomeomorph.refl V).prod ψ) (x := ((0 : V), ⟨x, hxC⟩)) (by simp [hψx])
  rw [Module.finrank_prod] at hiso
  obtain ⟨c', -, hc'⟩ := hiso.existsUnique_eq_zsmul_id_of_uliftInt
    (localHomologyMap _ ((ContinuousMap.ofClass L).prodMap k) hP (finrank ℝ V + finrank ℝ F))
  rw [hc, hc' _ (hcomp _ _ hc), hc' _ hprod]

end TauCeti
