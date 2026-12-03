/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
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
  `TauCeti.localHomologyMap_uliftInt_prodMap_eq_smul` for an identity factor.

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

/-- On a module isomorphic to `ULift ℤ`, every endomorphism is multiplication by an integer, and
the integer is unique. -/
private theorem existsUnique_eq_smul_of_iso {Q : ModuleCat.{0} ℤ}
    (i : Q ≅ ModuleCat.of ℤ (ULift.{0} ℤ)) (f : Q ⟶ Q) : ∃! c : ℤ, f = c • 𝟙 Q := by
  -- Transport `f` to `ULift ℤ`, where it is multiplication by its value at `1`.
  set g := i.inv ≫ f ≫ i.hom
  have hg : g = (g.hom ⟨1⟩).down • 𝟙 _ := by
    ext ⟨n⟩
    have : (⟨n⟩ : ULift.{0} ℤ) = n • (⟨1⟩ : ULift.{0} ℤ) := by ext; simp
    rw [this, map_zsmul]
    simp [mul_comm]
  have key : ∀ c : ℤ, f = c • 𝟙 Q ↔ g = c • 𝟙 _ := fun c ↦ by
    constructor
    · rintro rfl
      simp [g]
    · intro h
      have : f = i.hom ≫ g ≫ i.inv := by simp [g]
      rw [this, h]
      simp
  refine ⟨(g.hom ⟨1⟩).down, (key _).2 hg, fun c hc ↦ ?_⟩
  have h1 := congrArg (fun φ : _ ⟶ _ ↦ (φ.hom ⟨1⟩).down) ((key c).1 hc)
  simpa using h1.symm

/-- **Cancelling the identity of a vector space from a product map.** Let `y ∈ Y` have a chart to
a real normed space of finite dimension `b`, and let `g : Y → Y` have no preimage of `y` other
than `y`. If `id_V × g` acts on `H_(a+b)(V × Y, V × Y ∖ {(0, y)}; ℤ)`, where `a = dim V`, as
multiplication by an integer `ε`, then `g` acts on `H_b(Y, Y ∖ {y}; ℤ)` as multiplication by `ε`.
This is the converse of the product rule `TauCeti.localHomologyMap_uliftInt_prodMap_eq_smul` for
a factor acting by the identity. -/
theorem localHomologyMap_uliftInt_eq_smul_of_prodMap_id {Y : Type} [TopologicalSpace Y]
    [T1Space Y] (ψ : OpenPartialHomeomorph Y F) {y : Y} (hy : y ∈ ψ.source) {g : C(Y, Y)}
    (hg : g ⁻¹' {y} ⊆ {y})
    (hP : (ContinuousMap.id V).prodMap g ⁻¹' {((0 : V), y)} ⊆ {((0 : V), y)}) {a b : ℕ}
    (ha : finrank ℝ V = a) (hb : finrank ℝ F = b) {ε : ℤ}
    (h : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ((ContinuousMap.id V).prodMap g) hP
      (a + b) = ε • 𝟙 _) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg b = ε • 𝟙 _ := by
  subst ha hb
  -- `g` acts on the local homology of `Y` at `y`, free of rank one, by an integer `c`; by the
  -- product rule `id × g` acts by `1 * c`, and the integer by which it acts is unique.
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_of_iso
    (singularHomologyComplSingletonFinrankIso _ ψ hy) (localHomologyMap _ g hg (finrank ℝ F))
  have hiso := singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ))
    ((OpenPartialHomeomorph.refl V).prod ψ) (x := ((0 : V), y)) (by simp [hy])
  rw [Module.finrank_prod] at hiso
  have hprod := localHomologyMap_uliftInt_prodMap_eq_smul (OpenPartialHomeomorph.refl V)
    (mem_univ 0) ψ hy rfl rfl (f := ContinuousMap.id V) (g := g) (fun _ hv ↦ hv) hg hP
    (a := 1) (by rw [one_smul]; exact localHomologyMap_eq_id _ rfl _ _) hc
  obtain ⟨c', -, hc'⟩ := existsUnique_eq_smul_of_iso hiso _
  rw [hc, ← one_mul c, hc' _ hprod, hc' _ h]

omit [T1Space T] [FiniteDimensional ℝ V] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Near a point `x` of the source of a chart `e : T → V × F` whose first coordinate vanishes at
`x`, and fixed by a continuous map `h`: there is `δ > 0` such that for `‖v‖ < δ`,
`dist y (e x).2 < δ` and `t ∈ [0, 1]`, the point `(t v, y)` lies in the target of `e`, `h` sends
`e⁻¹(t v, y)` into the source of `e`, and `(v, (e (h (e⁻¹(t v, y)))).2)` lies in the target
of `e`. -/
private theorem exists_pos_forall_mem_target (e : OpenPartialHomeomorph T (V × F)) {x : T}
    (hx : x ∈ e.source) (hx₁ : (e x).1 = 0) {h : C(T, T)} (hxx : h x = x) :
    ∃ δ > 0, ∀ v : V, ‖v‖ < δ → ∀ y : F, dist y (e x).2 < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      (t • v, y) ∈ e.target ∧ h (e.symm (t • v, y)) ∈ e.source ∧
        (v, (e (h (e.symm (t • v, y)))).2) ∈ e.target := by
  have hex : e x = (0, (e x).2) := Prod.ext hx₁ rfl
  -- A ball about `e x` on which `h ∘ e⁻¹` lands in the source of `e`, with image under `e` in a
  -- ball inside the target of `e`.
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  have hval : h (e.symm (e x)) = x := by rw [e.left_inv hx, hxx]
  have hc₁ : ContinuousAt (fun z ↦ h (e.symm z)) (e x) :=
    h.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source hx))
  have hc₂ : ContinuousAt (fun z ↦ e (h (e.symm z))) (e x) :=
    ContinuousAt.comp_of_eq (e.continuousAt hx) hc₁ hval
  have hev : ∀ᶠ z in 𝓝 (e x), (h (e.symm z) ∈ e.source ∧ e (h (e.symm z)) ∈ ball (e x) r) ∧
      z ∈ ball (e x) r :=
    Filter.Eventually.and (Filter.Eventually.and
      (hc₁.preimage_mem_nhds (by rw [hval]; exact e.open_source.mem_nhds hx))
      (hc₂.preimage_mem_nhds (by simpa [hval] using ball_mem_nhds (e x) hr)))
      (ball_mem_nhds _ hr)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨δ, hδ, fun v hv y hy t ht ↦ ?_⟩
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, (s • v, y) ∈ ball (e x) δ := fun s hs ↦ by
    rw [hex, mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hs.1]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hv, hy⟩
  obtain ⟨⟨hs, hb⟩, hbr⟩ := hδs _ (hball t ht)
  have h1 := (hδs _ (hball 1 ⟨zero_le_one, le_rfl⟩)).2
  rw [hex, mem_ball, Prod.dist_eq, max_lt_iff] at hb h1
  refine ⟨hrt hbr, hs, hrt ?_⟩
  rw [hex, mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa using h1.1, hb.2⟩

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
      rfl
    rw [← e1, hε]
    simp
  -- Read in `Z`, through the isomorphism induced by the open embedding `U ⊆ Z`.
  rw [← cancel_epi (localHomologyMap R ιU hιU.subset k)]
  have e2 : localHomologyMap R PU hPU k ≫ localHomologyMap R ιS hιS.subset k =
      localHomologyMap R ιU hιU.subset k ≫ localHomologyMap R p hp k := by
    simp only [localHomologyMap_comp]
    rfl
  have e3 : localHomologyMap R incl hincl k ≫ localHomologyMap R ιS hιS.subset k =
      localHomologyMap R ιU hιU.subset k := by
    simp only [localHomologyMap_comp]
    rfl
  rw [← e2, hPU_eq, ← e3]
  simp

omit [T1Space T] [FiniteDimensional ℝ V] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The homotopy `(τ, v, c) ↦ e⁻¹(v, (e (h (e⁻¹(τ v, (e c).2)))).2)` on a set `U ⊆ V × C` where it
is defined, for `h` preserving the first coordinate of `e`: it runs from
`(v, c) ↦ e⁻¹(v, (e (h c)).2)` to `(v, c) ↦ h (e⁻¹(v, (e c).2))`, and sends no point other than
`(0, x)` to the point `x` of the slice `C` fixed by `h`. -/
private theorem exists_sliceHomotopy (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : T} (hxC : x ∈ C) (hx : x ∈ e.source)
    {h : C(T, T)} (hh : h ⁻¹' {x} ⊆ {x})
    (hν : ∀ y ∈ e.source, h y ∈ e.source → (e (h y)).1 = (e y).1) {k : C(C, C)}
    (hk : ∀ y, (k y : T) = h y) {U : Set (V × C)} (hU : ∀ w ∈ U, (w.2 : T) ∈ e.source)
    (hkey : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t • w.1, (e w.2).2) ∈ e.target ∧
      h (e.symm (t • w.1, (e w.2).2)) ∈ e.source ∧
      (w.1, (e (h (e.symm (t • w.1, (e w.2).2)))).2) ∈ e.target) :
    ∃ G : C(unitInterval × U, T), (∀ w : U, G (0, w) = e.symm (w.val.1, (e (k w.val.2)).2)) ∧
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
  refine ⟨⟨fun p ↦ e.symm (p.2.val.1, (e (h (e.symm ((p.1 : ℝ) • p.2.val.1,
      (e p.2.val.2).2)))).2), e.continuousOn_symm.comp_continuous
      ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
        (continuous_snd.comp hγ)) fun p ↦ (hkey _ p.2.property _ p.1.property).2.2⟩,
    fun w ↦ ?_, fun w ↦ ?_, fun τ w hw ↦ ?_⟩
  · simp [hk, hslice _ (hU _ w.property)]
  · -- At `τ = 1`, `h` preserves the first coordinate of `e⁻¹(v, (e c).2)`.
    obtain ⟨ht, hs, -⟩ := hkey _ w.property 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at ht hs
    have h1 : (w.val.1, (e (h (e.symm (w.val.1, (e w.val.2).2)))).2) =
        e (h (e.symm (w.val.1, (e w.val.2).2))) :=
      Prod.ext (by rw [hν _ (e.map_target ht) hs, e.right_inv ht]) rfl
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, one_smul]
    rw [h1, e.left_inv hs]
  · -- A point sent to `x` has first coordinate `0`, so it is `(0, c)` with `h c = x`.
    obtain ⟨-, hs, ht⟩ := hkey _ w.property τ τ.property
    have he := congrArg e hw
    simp only [ContinuousMap.coe_mk] at he
    rw [e.right_inv ht, ← Prod.mk.eta (p := e x), (hC x hx).1 hxC, Prod.mk.injEq] at he
    obtain ⟨hv, hy⟩ := he
    rw [hv, smul_zero, hslice _ (hU _ w.property)] at hy hs
    have hkC : h w.val.2 ∈ C := by rw [← hk]; exact (k w.val.2).property
    have hex : e (h w.val.2) = e x :=
      Prod.ext (((hC _ hs).1 hkC).trans ((hC x hx).1 hxC).symm) hy
    exact Prod.ext hv (Subtype.ext (mem_singleton_iff.1 (hh (e.injOn hs hx hex))))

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
  -- The neighbourhood `U` of `(0, x)` in `V × C` on which the homotopy is defined.
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_forall_mem_target e hx (hC x hx |>.1 hxC) hxx
  let U : Set (V × C) := ball (0 : V) δ ×ˢ (ψ.source ∩ ψ ⁻¹' ball (e x).2 δ)
  have memU : ∀ w : V × C, w ∈ U ↔ ‖w.1‖ < δ ∧ (w.2 : T) ∈ e.source ∧ dist (e w.2).2 (e x).2 < δ :=
    fun w ↦ by simp [U, hψs, hψ, mem_ball, dist_zero_right]
  have hkey : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t • w.1, (e w.2).2) ∈ e.target ∧
      h (e.symm (t • w.1, (e w.2).2)) ∈ e.source ∧
      (w.1, (e (h (e.symm (t • w.1, (e w.2).2)))).2) ∈ e.target := fun w hw ↦
    hδs _ ((memU w).1 hw).1 _ ((memU w).1 hw).2.2
  have hsrc : ∀ w ∈ U, (w.2 : T) ∈ e.source := fun w hw ↦ ((memU w).1 hw).2.1
  obtain ⟨G, hG₀, hG₁, hGx⟩ := exists_sliceHomotopy e hC hxC hx hh hν hk hsrc hkey
  -- Through `Φ`, `h` is homotopic to `id × k`, which therefore acts on local homology by `ε`.
  have hP : (ContinuousMap.id V).prodMap k ⁻¹' {((0 : V), ⟨x, hxC⟩)} ⊆ {((0 : V), ⟨x, hxC⟩)} :=
    fun w hw ↦ by
      simp only [mem_preimage, mem_singleton_iff, ContinuousMap.prodMap_apply, Prod.map,
        ContinuousMap.id_apply, Prod.mk.injEq] at hw
      exact Prod.ext hw.1 (hk' hw.2)
  have hΦx : Φ ((0 : V), ⟨x, hxC⟩) = x := by
    have h0 : ((0 : V), (e x).2) = e x := Prod.ext ((hC x hx).1 hxC).symm rfl
    rw [hΦ]
    dsimp only
    rw [h0, e.left_inv hx]
  have hP_eq := localHomologyMap_uliftInt_eq_smul_of_homotopy_chart Φ
    (isOpen_ball.prod (ψ.isOpen_inter_preimage isOpen_ball))
    (fun w hw ↦ (hΦs w).2 ⟨hsrc w hw, by simpa using (hkey w hw 1 ⟨zero_le_one, le_rfl⟩).1⟩)
    ((memU _).2 ⟨by simp [hδ], hx, by simp [hδ]⟩)
    hΦx hh hP (fun w hw ↦ ?_) G (fun w ↦ (hG₀ w).trans (hΦ ((w : V × C).1, k (w : V × C).2)).symm)
    (fun w ↦ (hG₁ w).trans (congrArg h (hΦ _).symm)) hGx hε
  · -- Cancelling the identity of `V`, `k` acts on the local homology of `C` at `x` by `ε`.
    exact localHomologyMap_uliftInt_eq_smul_of_prodMap_id ψ (by rw [hψs]; exact hx) hk' hP rfl rfl
      hP_eq
  · -- `id × k` maps `U` into the source of `Φ`.
    obtain ⟨-, hs, ht⟩ := hkey w hw 0 ⟨le_rfl, zero_le_one⟩
    have h0 : e.symm ((0 : ℝ) • w.1, (e w.2).2) = w.2 := by
      rw [zero_smul, ← (Prod.ext ((hC _ (hsrc w hw)).1 w.2.property) rfl :
        e w.2 = ((0 : V), (e w.2).2)), e.left_inv (hsrc w hw)]
    rw [h0] at hs ht
    exact (hΦs _).2 ⟨by simpa [hk] using hs, by simpa [hk] using ht⟩

end TauCeti
