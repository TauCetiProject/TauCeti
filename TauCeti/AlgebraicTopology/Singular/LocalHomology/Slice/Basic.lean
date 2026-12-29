/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Left
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenPartialHomeomorph
public import TauCeti.Topology.OpenPartialHomeomorph.ZeroSlice
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear

/-!
# Local homology of a slice cut out by a normal coordinate

Let `e : T → V × F` be a chart of a space `T` around a point `x`, with values in a product of
real normed spaces, and let `C ⊆ T` be the slice which `e` cuts out by its first, *normal*,
coordinate: on the source of `e`, a point lies in `C` exactly when its normal coordinate is `0`.
Then `C` has the chart `c ↦ (e c).2` near `x` (`OpenPartialHomeomorph.zeroSliceChart`), and `T` has
the chart `(v, c) ↦ e⁻¹(v, (e c).2)` on `V × C` (`OpenPartialHomeomorph.zeroSliceProdChart`).

**The cross product with a normal class**
(`OpenPartialHomeomorph.localHomologySliceCross`). For a class `o` of `Hₘ(V, V ∖ {0}; ℤ)`, the
local cross product with `o` on `V × C`, carried to `T` by this chart, is a map

`Hₖ(C, C ∖ {x}; ℤ) ⟶ Hₘ₊ₖ(T, T ∖ {x}; ℤ)`, `c ↦ o × c`.

It is additive in `o`. When `V` and `F` are finite-dimensional and `o` is a local orientation of
`V` it is an isomorphism (`OpenPartialHomeomorph.isIso_localHomologySliceCross`): the local
orientation line of `T` along `C` is that of the normal directions tensored with that of `C`.

It carries families of classes of `C` which are locally represented by a single class to such
families of classes of `T` (`TauCeti.IsLocallyRepresentedAt.sliceCross`).

**Naturality** (`OpenPartialHomeomorph.localHomologySliceCross_comp_localHomologyMap`). Let
`h : T → T'` map `C` to `C'`, with `x` the only preimage of `x'`, and carry the normal coordinate
of `e` to that of a chart `e'` of `T'` at `x'` by an injective linear map `L`:
`(e' (h y)).1 = L (e y).1`. Then `h_*(o × c) = L_* o × h_* c`. Indeed, in the charts on `V × C`
and `V' × C'` the map `h` is homotopic to `L × h|_C`, through
`(τ, v, c) ↦ (L v, (e' (h (e⁻¹(τ v, (e c).2)))).2)`, and the cross product is natural. For `h` the
identity this says that the cross product with `o` depends on the chart only through its normal
coordinate (`OpenPartialHomeomorph.localHomologySliceCross_eq`). For `V' = V`, `L` acts on the
classes of `V` by the sign of its determinant
(`TauCeti.localHomologyMap_continuousLinearMap_eq_sign_det_smul`), so
`h_*(o × c) = sign (det L) • (o × h_* c)`
(`OpenPartialHomeomorph.localHomologySliceCross_comp_localHomologyMap_eq_sign_det_smul`).

**Local degrees.** Let `h : T → T` fix `x`, with `x` its only preimage of `x`, and map `C` into
itself.

* If `h` preserves the normal coordinate, it acts on the local orientation line of the slice as it
  acts on that of `T` (`TauCeti.localHomologyMap_uliftInt_slice_eq_smul`): if `h` is multiplication
  by an integer `ε` on `T`, so it is on the slice. This is the topological content of the statement
  that a transverse preimage `ν⁻¹(0)` of a map `ν : T → V` invariant under a symmetry carries the
  orientation behaviour of the ambient space. It is how the local orientability of the fiber product
  of two implicit atlases, cut out of their product by the normal coordinate of the diagonal
  composed with the matching maps, follows from that of the product.
* If `h` transforms the normal coordinate by an injective linear map `L`, as a symmetry acting
  linearly on the normal directions does, and acts on the local orientation line of the slice by
  `ε`, then it acts on that of `T` by `sign (det L) * ε`
  (`TauCeti.localHomologyMap_uliftInt_eq_sign_det_mul_smul_of_slice`). This is how a symmetry of an
  implicit atlas compares on the thickening `X_J` and on the zero set of the extra obstruction
  `s_(J ∖ I)`, which `Γ_J` transforms through its representation on `E_(J ∖ I)`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, local homology and local orientations, and
  Section 3.B, the Künneth formula for relative homology.
-/

public section

noncomputable section

open CategoryTheory Set Topology Module Metric

namespace TauCeti

variable {T T' V V' F F' : Type} [TopologicalSpace T] [TopologicalSpace T']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-! ### The homotopy between a map and its product model -/

/-- Let `e` and `e'` be charts of `T` and `T'` at `x` and `h x`, whose first coordinates vanish
there, let `h : T → T'` be continuous, and let `L : V → V'` be a continuous linear map. There are
`δ > 0` and an open neighbourhood `W` of `(e x).2` such that for `‖v‖ < δ`, `y ∈ W` and
`t ∈ [0, 1]`, the point `(t v, y)` lies in the target of `e`, `h` sends `e⁻¹(t v, y)` into the
source of `e'`, and `(L v, (e' (h (e⁻¹(t v, y)))).2)` lies in the target of `e'`. -/
private theorem exists_pos_forall_mem_target [TopologicalSpace F] [TopologicalSpace F']
    (e : OpenPartialHomeomorph T (V × F)) (e' : OpenPartialHomeomorph T' (V' × F')) {x : T}
    {h : C(T, T')} (hx : x ∈ e.source) (hx₁ : (e x).1 = 0) (hx' : h x ∈ e'.source)
    (hx₁' : (e' (h x)).1 = 0) (L : V →L[ℝ] V') :
    ∃ δ > 0, ∃ W : Set F, IsOpen W ∧ (e x).2 ∈ W ∧
      ∀ v : V, ‖v‖ < δ → ∀ y ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
        (t • v, y) ∈ e.target ∧ h (e.symm (t • v, y)) ∈ e'.source ∧
          (L v, (e' (h (e.symm (t • v, y)))).2) ∈ e'.target := by
  -- A product neighbourhood `A' × W'` inside the target of `e'`.
  have htgt : e'.target ∈ 𝓝 (e' (h x)) := e'.open_target.mem_nhds (e'.map_source hx')
  rw [show e' (h x) = (0, (e' (h x)).2) from Prod.ext hx₁' rfl] at htgt
  obtain ⟨A', hA', W', hW', hAW'⟩ := mem_nhds_prod_iff.1 htgt
  -- Near `e x`, `h ∘ e⁻¹` lands in the source of `e'`, with second coordinate in `W'`.
  have hval : h (e.symm (e x)) = h x := by rw [e.left_inv hx]
  have hc₁ : ContinuousAt (fun z ↦ h (e.symm z)) (e x) :=
    h.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source hx))
  have hc₂ : ContinuousAt (fun z ↦ (e' (h (e.symm z))).2) (e x) :=
    continuousAt_snd.comp (ContinuousAt.comp_of_eq (e'.continuousAt hx') hc₁ hval)
  have hev : ∀ᶠ z in 𝓝 (e x),
      z ∈ e.target ∧ h (e.symm z) ∈ e'.source ∧ (e' (h (e.symm z))).2 ∈ W' := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),
      hc₁.preimage_mem_nhds (by rw [hval]; exact e'.open_source.mem_nhds hx'),
      hc₂.preimage_mem_nhds (by rwa [hval])] with z h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  rw [show e x = (0, (e x).2) from Prod.ext hx₁ rfl] at hev
  obtain ⟨A, hA, W, hW, hAW⟩ := mem_nhds_prod_iff.1 hev
  -- A ball inside `A` which `L` maps into `A'`.
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hA
    (L.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])))
  refine ⟨δ, hδ, interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW,
    fun v hv y hy t ht ↦ ?_⟩
  have htv : t • v ∈ ball (0 : V) δ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  obtain ⟨h₁, h₂, h₃⟩ := hAW (mk_mem_prod (hδs htv).1 (interior_subset hy))
  exact ⟨h₁, h₂, hAW' (mk_mem_prod (hδs (mem_ball_zero_iff.2 hv)).2 h₃)⟩

/-- The homotopy `(τ, v, c) ↦ e'⁻¹(L v, (e' (h (e⁻¹(τ v, (e c).2)))).2)` on a set `U ⊆ V × C` where
it is defined, for `h` carrying the first coordinate of `e` to that of `e'` by an injective
continuous linear map `L`: it runs from `(v, c) ↦ e'⁻¹(L v, (e' (h c)).2)` to
`(v, c) ↦ h (e⁻¹(v, (e c).2))`, and sends no point other than `(0, x)` to `h x`. -/
private theorem exists_sliceHomotopy [TopologicalSpace F] [TopologicalSpace F']
    (e : OpenPartialHomeomorph T (V × F)) (e' : OpenPartialHomeomorph T' (V' × F')) {C : Set T}
    {C' : Set T'} (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0)
    (hC' : ∀ y ∈ e'.source, y ∈ C' ↔ (e' y).1 = 0) {x : C} {x' : C'} (hx' : (x' : T') ∈ e'.source)
    {h : C(T, T')} (hh : h ⁻¹' {(x' : T')} ⊆ {(x : T)}) {L : V →L[ℝ] V'}
    (hL : Function.Injective L)
    (hν : ∀ y ∈ e.source, h y ∈ e'.source → (e' (h y)).1 = L (e y).1) {k : C(C, C')}
    (hk : ∀ y, (k y : T') = h y) {U : Set (V × C)} (hU : ∀ w ∈ U, (w.2 : T) ∈ e.source)
    (hkey : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t • w.1, (e w.2).2) ∈ e.target ∧
      h (e.symm (t • w.1, (e w.2).2)) ∈ e'.source ∧
      (L w.1, (e' (h (e.symm (t • w.1, (e w.2).2)))).2) ∈ e'.target) :
    ∃ G : C(unitInterval × U, T'),
      (∀ w : U, G (0, w) = e'.symm (L w.val.1, (e' (k w.val.2)).2)) ∧
      (∀ w : U, G (1, w) = h (e.symm (w.val.1, (e w.val.2).2))) ∧
      ∀ (τ : unitInterval) (w : U), G (τ, w) = x' → (w : V × C) = (0, x) := by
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
      e' (h (e.symm ((p.1 : ℝ) • p.2.val.1, (e p.2.val.2).2))) :=
    e'.continuousOn.comp_continuous (h.continuous.comp hβ) fun p ↦
      (hkey _ p.2.property _ p.1.property).2.1
  refine ⟨⟨fun p ↦ e'.symm (L p.2.val.1, (e' (h (e.symm ((p.1 : ℝ) • p.2.val.1,
      (e p.2.val.2).2)))).2), e'.continuousOn_symm.comp_continuous
      ((L.continuous.comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))).prodMk
        (continuous_snd.comp hγ)) fun p ↦ (hkey _ p.2.property _ p.1.property).2.2⟩,
    fun w ↦ ?_, fun w ↦ ?_, fun τ w hw ↦ ?_⟩
  · simp [hk, hslice _ (hU _ w.property)]
  · -- At `τ = 1`, `h` sends the first coordinate `v` of `e⁻¹(v, (e c).2)` to `L v`.
    obtain ⟨ht, hs, -⟩ := hkey _ w.property 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at ht hs
    have h1 : (L w.val.1, (e' (h (e.symm (w.val.1, (e w.val.2).2)))).2) =
        e' (h (e.symm (w.val.1, (e w.val.2).2))) :=
      Prod.ext (by rw [hν _ (e.map_target ht) hs, e.right_inv ht]) rfl
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, one_smul]
    rw [h1, e'.left_inv hs]
  · -- A point sent to `x'` has first coordinate `0`, so it is `(0, c)` with `h c = x'`.
    obtain ⟨-, hs, ht⟩ := hkey _ w.property τ τ.property
    have he := congrArg e' hw
    simp only [ContinuousMap.coe_mk] at he
    rw [e'.right_inv ht, ← Prod.mk.eta (p := e' x'), (hC' x' hx').1 x'.property,
      Prod.mk.injEq] at he
    obtain ⟨hLv, hy⟩ := he
    have hv : w.val.1 = 0 := hL (hLv.trans (map_zero L).symm)
    rw [hv, smul_zero, hslice _ (hU _ w.property)] at hy hs
    have hkC : h w.val.2 ∈ C' := by rw [← hk]; exact (k w.val.2).property
    have hex : e' (h w.val.2) = e' x' :=
      Prod.ext (((hC' _ hs).1 hkC).trans ((hC' x' hx').1 x'.property).symm) hy
    exact Prod.ext hv (Subtype.ext (mem_singleton_iff.1 (hh (e'.injOn hs hx' hex))))

end TauCeti

/-! ### The cross product with a normal class -/

namespace OpenPartialHomeomorph

open TauCeti

variable {T T' V V' F F' : Type} [TopologicalSpace T] [TopologicalSpace T'] [T1Space T]
  [T1Space T'] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- **The cross product with a normal class.** Let `e : T ⇀ V × F` be a chart at a point `x` of a
subset `C`, on whose source `C` is the zero set of the first coordinate. For a class `o` of
`Hₘ(V, V ∖ {0}; ℤ)`, the cross product `c ↦ o × c` of `V × C`, carried to `T` by the chart
`(v, c) ↦ e⁻¹(v, (e c).2)`, is a map `Hₖ(C, C ∖ {x}; ℤ) ⟶ Hₘ₊ₖ(T, T ∖ {x}; ℤ)`. It depends on `e`
only through its first coordinate near `x` (`OpenPartialHomeomorph.localHomologySliceCross_eq`). -/
def localHomologySliceCross [TopologicalSpace F] (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : C} (hx : (x : T) ∈ e.source) {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (k : ℕ) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set C) k ⟶
      localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({(x : T)} : Set T)
        (m + k) :=
  haveI : Nonempty C := ⟨x⟩
  localHomologyCrossLeft 0 o k x ≫
    ((e.zeroSliceProdChart hC).localHomologyIso _ (e.mk_zero_mem_zeroSliceProdChart_source hC hx)
      (e.zeroSliceProdChart_mk_zero hC hx) (m + k)).hom

omit [NormedSpace ℝ V] in
theorem localHomologySliceCross_def [TopologicalSpace F] (e : OpenPartialHomeomorph T (V × F))
    {C : Set T} [Nonempty C] (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : C}
    (hx : (x : T) ∈ e.source) {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (k : ℕ) :
    e.localHomologySliceCross hC hx o k = localHomologyCrossLeft 0 o k x ≫
      ((e.zeroSliceProdChart hC).localHomologyIso _ (e.mk_zero_mem_zeroSliceProdChart_source hC hx)
        (e.zeroSliceProdChart_mk_zero hC hx) (m + k)).hom :=
  (rfl)

omit [NormedSpace ℝ V] in
/-- The cross product with a normal class is additive in the class. -/
@[simp]
theorem localHomologySliceCross_add [TopologicalSpace F] (e : OpenPartialHomeomorph T (V × F))
    {C : Set T} (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : C} (hx : (x : T) ∈ e.source)
    {m : ℕ}
    (o o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (k : ℕ) :
    e.localHomologySliceCross hC hx (o + o') k =
      e.localHomologySliceCross hC hx o k + e.localHomologySliceCross hC hx o' k := by
  rw [localHomologySliceCross, localHomologySliceCross, localHomologySliceCross,
    localHomologyCrossLeft_add, Preadditive.add_comp]

omit [NormedSpace ℝ V] in
/-- The cross product with a normal class is linear in the class. -/
@[simp]
theorem localHomologySliceCross_zsmul [TopologicalSpace F] (e : OpenPartialHomeomorph T (V × F))
    {C : Set T} (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : C} (hx : (x : T) ∈ e.source)
    {m : ℕ} (c : ℤ)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (k : ℕ) :
    e.localHomologySliceCross hC hx (c • o) k = c • e.localHomologySliceCross hC hx o k := by
  rw [localHomologySliceCross, localHomologySliceCross, localHomologyCrossLeft_zsmul,
    Preadditive.zsmul_comp]

omit [NormedSpace ℝ V] in
/-- Reversing the normal class reverses the cross product with it. -/
@[simp]
theorem localHomologySliceCross_neg [TopologicalSpace F] (e : OpenPartialHomeomorph T (V × F))
    {C : Set T} (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : C} (hx : (x : T) ∈ e.source)
    {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (k : ℕ) :
    e.localHomologySliceCross hC hx (-o) k = -e.localHomologySliceCross hC hx o k := by
  simpa using e.localHomologySliceCross_zsmul hC hx (-1) o k

/-- The identity of `V`, as a continuous linear map, fixes the local homology classes at `0`. -/
private theorem localHomologyMap_ofClass_id_apply
    (hL : ContinuousMap.ofClass (ContinuousLinearMap.id ℝ V) ⁻¹' {0} ⊆ {0}) {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.ofClass (ContinuousLinearMap.id ℝ V)) hL m o = o :=
  (ConcreteCategory.congr_hom (localHomologyMap_eq_id _ rfl hL m) o).trans
    (ConcreteCategory.id_apply o)

section Naturality

variable [TopologicalSpace F] [TopologicalSpace F']

/-- **Naturality of the cross product with a normal class.** Let `e` and `e'` be charts of `T` and
`T'` at points `x ∈ C` and `x' ∈ C'`, on whose sources `C` and `C'` are the zero sets of the first
coordinates. Let `h : T → T'` send `x` to `x'` and no other point to `x'`, restrict to a map
`k : C → C'`, and carry the first coordinate of `e` to that of `e'` by an injective continuous
linear map `L`: `(e' (h y)).1 = L (e y).1`. Then `h_*(o × c) = L_* o × k_* c`. -/
@[reassoc]
theorem localHomologySliceCross_comp_localHomologyMap (e : OpenPartialHomeomorph T (V × F))
    (e' : OpenPartialHomeomorph T' (V' × F')) {C : Set T} {C' : Set T'}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) (hC' : ∀ y ∈ e'.source, y ∈ C' ↔ (e' y).1 = 0)
    {x : C} {x' : C'} (hx : (x : T) ∈ e.source) (hx' : (x' : T') ∈ e'.source) {h : C(T, T')}
    (hxx : h x = x') (hh : h ⁻¹' {(x' : T')} ⊆ {(x : T)}) {L : V →L[ℝ] V'}
    (hL : ContinuousMap.ofClass L ⁻¹' {0} ⊆ {0})
    (hν : ∀ y ∈ e.source, h y ∈ e'.source → (e' (h y)).1 = L (e y).1) {k : C(C, C')}
    (hk : ∀ y, (k y : T') = h y) {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (j : ℕ) (hk' : k ⁻¹' {x'} ⊆ {x} :=
      fun w hw ↦ Subtype.ext (hh ((hk w).symm.trans (congrArg Subtype.val hw)))) :
    e.localHomologySliceCross hC hx o j ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h hh (m + j) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) k hk' j ≫
        e'.localHomologySliceCross hC' hx'
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass L) hL m o) j := by
  have : Nonempty C := ⟨x⟩
  have : Nonempty C' := ⟨x'⟩
  have hLinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦ hL hv
  -- The neighbourhood `U` of `(0, x)` in `V × C` on which the homotopy is defined.
  obtain ⟨δ, hδ, W, hW, hxW, hδs⟩ := TauCeti.exists_pos_forall_mem_target e e' hx
    ((hC x hx).1 x.property) (hxx ▸ hx') (hxx ▸ (hC' x' hx').1 x'.property) L
  let ψ := e.zeroSliceChart hC
  let U : Set (V × C) := Metric.ball (0 : V) δ ×ˢ (ψ.source ∩ ψ ⁻¹' W)
  have memU : ∀ w : V × C, w ∈ U ↔ ‖w.1‖ < δ ∧ (w.2 : T) ∈ e.source ∧ (e w.2).2 ∈ W :=
    fun w ↦ by simp [U, ψ]
  have hkey : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t • w.1, (e w.2).2) ∈ e.target ∧
      h (e.symm (t • w.1, (e w.2).2)) ∈ e'.source ∧
      (L w.1, (e' (h (e.symm (t • w.1, (e w.2).2)))).2) ∈ e'.target := fun w hw ↦
    hδs _ ((memU w).1 hw).1 _ ((memU w).1 hw).2.2
  have hsrc : ∀ w ∈ U, (w.2 : T) ∈ e.source := fun w hw ↦ ((memU w).1 hw).2.1
  obtain ⟨G, hG₀, hG₁, hGx⟩ :=
    TauCeti.exists_sliceHomotopy e e' hC hC' hx' hh hLinj hν hk hsrc hkey
  have hP : (ContinuousMap.ofClass L).prodMap k ⁻¹' {((0 : V'), x')} ⊆ {((0 : V), x)} :=
    fun w hw ↦ by
      simp only [mem_preimage, mem_singleton_iff, ContinuousMap.prodMap_apply, Prod.map,
        Prod.mk.injEq] at hw
      exact Prod.ext (hL hw.1) (hk' hw.2)
  -- Through the charts of `T` and `T'`, `h` is homotopic to `L × k`, and the cross product is
  -- natural.
  rw [localHomologySliceCross_def, localHomologySliceCross_def, Category.assoc,
    (e.zeroSliceProdChart hC).localHomologyIso_hom_comp_localHomologyMap_of_homotopy _
      (e'.zeroSliceProdChart hC') (Metric.isOpen_ball.prod (ψ.isOpen_inter_preimage hW))
      (fun w hw ↦ (e.mem_zeroSliceProdChart_source hC).2 ⟨hsrc w hw, by
        simpa using (hkey w hw 1 ⟨zero_le_one, le_rfl⟩).1⟩)
      ((memU _).2 ⟨by simpa using hδ, hx, hxW⟩) _
      (e'.mk_zero_mem_zeroSliceProdChart_source hC' hx') (e'.zeroSliceProdChart_mk_zero hC' hx')
      hh hP (fun w hw ↦ ?_) G (fun w ↦ (hG₀ w).trans (by simp [Prod.map]))
      (fun w ↦ (hG₁ w).trans (by simp)) hGx (m + j),
    localHomologyCrossLeft_comp_localHomologyMap_assoc _ _ _ _ _ _ _ hP]
  -- `L × k` maps `U` into the source of the chart of `T'`.
  obtain ⟨-, hs, ht⟩ := hkey w hw 0 ⟨le_rfl, zero_le_one⟩
  have h0 : e.symm ((0 : ℝ) • w.1, (e w.2).2) = w.2 := by
    rw [zero_smul, ← (Prod.ext ((hC _ (hsrc w hw)).1 w.2.property) rfl :
      e w.2 = ((0 : V), (e w.2).2)), e.left_inv (hsrc w hw)]
  rw [h0] at hs ht
  exact (e'.mem_zeroSliceProdChart_source hC').2 ⟨by simpa [hk] using hs, by simpa [hk] using ht⟩

/-- Naturality for a map preserving the normal coordinate, the case `L = id` of
`OpenPartialHomeomorph.localHomologySliceCross_comp_localHomologyMap`: `h_*(o × c) = o × k_* c`. -/
private theorem localHomologySliceCross_comp_localHomologyMap_of_fst_eq
    (e : OpenPartialHomeomorph T (V × F)) (e' : OpenPartialHomeomorph T' (V × F')) {C : Set T}
    {C' : Set T'} (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0)
    (hC' : ∀ y ∈ e'.source, y ∈ C' ↔ (e' y).1 = 0) {x : C} {x' : C'} (hx : (x : T) ∈ e.source)
    (hx' : (x' : T') ∈ e'.source) {h : C(T, T')} (hxx : h x = x')
    (hh : h ⁻¹' {(x' : T')} ⊆ {(x : T)})
    (hν : ∀ y ∈ e.source, h y ∈ e'.source → (e' (h y)).1 = (e y).1) {k : C(C, C')}
    (hk : ∀ y, (k y : T') = h y) {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (j : ℕ) (hk' : k ⁻¹' {x'} ⊆ {x}) :
    e.localHomologySliceCross hC hx o j ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h hh (m + j) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) k hk' j ≫
        e'.localHomologySliceCross hC' hx' o j := by
  have hL : ContinuousMap.ofClass (ContinuousLinearMap.id ℝ V) ⁻¹' {0} ⊆ {0} :=
    fun v hv ↦ by simpa using hv
  rw [e.localHomologySliceCross_comp_localHomologyMap e' hC hC' hx hx' hxx hh hL
    (fun y hy hy' ↦ by simpa using hν y hy hy') hk o j hk', localHomologyMap_ofClass_id_apply]

/-- **A normal coordinate transformed by a linear map multiplies the cross product by the sign of
its determinant.** In the situation of
`OpenPartialHomeomorph.localHomologySliceCross_comp_localHomologyMap`, with `V' = V`
finite-dimensional, `L` acts on the classes of `V` by the sign of its determinant
(`TauCeti.localHomologyMap_continuousLinearMap_eq_sign_det_smul`), so
`h_*(o × c) = sign (det L) • (o × k_* c)`. -/
theorem localHomologySliceCross_comp_localHomologyMap_eq_sign_det_smul [FiniteDimensional ℝ V]
    (e : OpenPartialHomeomorph T (V × F)) (e' : OpenPartialHomeomorph T' (V × F')) {C : Set T}
    {C' : Set T'} (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0)
    (hC' : ∀ y ∈ e'.source, y ∈ C' ↔ (e' y).1 = 0) {x : C} {x' : C'} (hx : (x : T) ∈ e.source)
    (hx' : (x' : T') ∈ e'.source) {h : C(T, T')} (hxx : h x = x')
    (hh : h ⁻¹' {(x' : T')} ⊆ {(x : T)}) {L : V →L[ℝ] V} (hL : Function.Injective L)
    (hν : ∀ y ∈ e.source, h y ∈ e'.source → (e' (h y)).1 = L (e y).1) {k : C(C, C')}
    (hk : ∀ y, (k y : T') = h y) {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (j : ℕ) (hk' : k ⁻¹' {x'} ⊆ {x} :=
      fun w hw ↦ Subtype.ext (hh ((hk w).symm.trans (congrArg Subtype.val hw)))) :
    e.localHomologySliceCross hC hx o j ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h hh (m + j) =
      (SignType.sign L.det : ℤ) • (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) k hk' j ≫
        e'.localHomologySliceCross hC' hx' o j) := by
  have hL0 : ContinuousMap.ofClass L ⁻¹' {0} ⊆ {0} := fun v hv ↦
    hL ((mem_singleton_iff.1 hv).trans (map_zero L).symm)
  rw [e.localHomologySliceCross_comp_localHomologyMap e' hC hC' hx hx' hxx hh hL0 hν hk o j hk',
    localHomologyMap_continuousLinearMap_eq_sign_det_smul]
  -- `(c • 𝟙) o = c • o`, and the cross product is linear in the class.
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    localHomologySliceCross_zsmul, Preadditive.comp_zsmul]

/-- **The cross product with a normal class depends only on the normal coordinate.** Two charts at
`x ∈ C` whose first coordinates agree where both are defined, and cut out `C`, define the same
cross product with a normal class. -/
theorem localHomologySliceCross_eq (e : OpenPartialHomeomorph T (V × F))
    (e' : OpenPartialHomeomorph T (V × F')) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) (hC' : ∀ y ∈ e'.source, y ∈ C ↔ (e' y).1 = 0)
    {x : C} (hx : (x : T) ∈ e.source) (hx' : (x : T) ∈ e'.source)
    (hν : ∀ y ∈ e.source, y ∈ e'.source → (e' y).1 = (e y).1) {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (j : ℕ) : e.localHomologySliceCross hC hx o j = e'.localHomologySliceCross hC' hx' o j := by
  have hT : ContinuousMap.id T ⁻¹' {(x : T)} ⊆ {(x : T)} := subset_rfl
  have hid : ContinuousMap.id C ⁻¹' {x} ⊆ {x} := subset_rfl
  have h := e.localHomologySliceCross_comp_localHomologyMap_of_fst_eq e' hC hC' hx hx' rfl hT hν
    (fun _ ↦ rfl) o j hid
  rwa [localHomologyMap_eq_id _ rfl hT, localHomologyMap_eq_id _ rfl hid, Category.comp_id,
    Category.id_comp] at h

end Naturality

omit [NormedSpace ℝ V] in
/-- **The cross product with a normal class preserves locally represented families.** Let `α` be a
family of local homology classes of the slice `C` along `p`, locally represented at `y₀`, where
`p y₀` lies in the source of `e`. Then every family of local homology classes of `T` which for `y`
near `y₀` is the cross product `o × α` is locally represented at `y₀`. -/
theorem _root_.TauCeti.IsLocallyRepresentedAt.sliceCross [TopologicalSpace F] [T2Space T]
    {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {p : Y → C} {k : ℕ}
    {α : ∀ y, (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {p y} k :
      ModuleCat.{0} ℤ)} {y₀ : Y}
    (h : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) p k α y₀) (hp : ContinuousAt p y₀)
    {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    {α' : ∀ y, (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      {(p y : T)} (m + k) : ModuleCat.{0} ℤ)}
    (hα' : ∀ᶠ y in 𝓝 y₀, ∃ hy : (p y : T) ∈ e.source,
      e.localHomologySliceCross hC hy o k (α y) = α' y) :
    IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (p y : T)) (m + k) α' y₀ := by
  have : Nonempty C := ⟨p y₀⟩
  refine (h.crossLeft 0 o).localHomologyIso (continuousAt_const.prodMk hp)
    (e.zeroSliceProdChart hC) (hα'.mono fun y ⟨hy, hyα⟩ ↦
      ⟨e.mk_zero_mem_zeroSliceProdChart_source hC hy, e.zeroSliceProdChart_mk_zero hC hy, ?_⟩)
  rw [← hyα, localHomologySliceCross_def, ConcreteCategory.comp_apply]

variable [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The cross product with a normal orientation is bijective.** If `o` is a local orientation of
`V` at the origin, of degree `m = dim V`, the cross product `c ↦ o × c` is an isomorphism from the
local homology of the slice at `x` to that of `T`, in every degree. -/
theorem isIso_localHomologySliceCross (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : C} (hx : (x : T) ∈ e.source) {m : ℕ}
    (hm : finrank ℝ V = m)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m}
    (ho : IsLocalOrientation 0 m o) (k : ℕ) : IsIso (e.localHomologySliceCross hC hx o k) := by
  have : Nonempty C := ⟨x⟩
  have : IsIso (localHomologyCrossLeft 0 o k x) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_localHomologyCrossLeft 0 hm ho (e.zeroSliceChart hC) (by simpa using hx) k)
  rw [localHomologySliceCross_def]
  infer_instance

/-- Some normal class has an invertible cross product: a local orientation of `V` at the origin. -/
private theorem exists_isIso_localHomologySliceCross (e : OpenPartialHomeomorph T (V × F))
    {C : Set T} (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : C} (hx : (x : T) ∈ e.source)
    (k : ℕ) :
    ∃ o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V)
      (finrank ℝ V), IsIso (e.localHomologySliceCross hC hx o k) :=
  ⟨_, e.isIso_localHomologySliceCross hC hx rfl (isLocalOrientation_inv_one
    (singularHomologyComplSingletonFinrankIso _ (OpenPartialHomeomorph.refl V) (mem_univ 0))) k⟩

end OpenPartialHomeomorph

namespace TauCeti

variable {T V F : Type} [TopologicalSpace T] [T1Space T] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A map transforming a normal coordinate linearly acts on the ambient local homology as on the
slice, times the sign of the linear map.** Let `e : T → V × F` be a chart around `x ∈ C`, where
`V` has finite dimension `a`, and on whose source `C` is the zero set of the first coordinate. Let
`h : T → T` fix `x`, with no other preimage of `x`, restrict to a map `k : C → C`, and transform
the first coordinate of `e` by an injective continuous linear map `L`: `(e (h y)).1 = L (e y).1`.
If `k` acts on `H_b(C, C ∖ {x}; ℤ)` as multiplication by `ε`, then `h` acts on
`H_(a+b)(T, T ∖ {x}; ℤ)` as multiplication by `sign (det L) * ε`: the classes of `T` are the
products `o × c`, and `h_*(o × c) = sign (det L) • (o × k_* c)`
(`OpenPartialHomeomorph.localHomologySliceCross_comp_localHomologyMap_eq_sign_det_smul`). For `L`
the identity it is the converse of `TauCeti.localHomologyMap_uliftInt_slice_eq_smul`. -/
theorem localHomologyMap_uliftInt_eq_sign_det_mul_smul_of_slice
    (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : T} (hxC : x ∈ C) (hx : x ∈ e.source)
    {h : C(T, T)} (hxx : h x = x) (hh : h ⁻¹' {x} ⊆ {x}) {L : V →L[ℝ] V}
    (hL : Function.Injective L)
    (hν : ∀ y ∈ e.source, h y ∈ e.source → (e (h y)).1 = L (e y).1) {k : C(C, C)}
    (hk : ∀ y, (k y : T) = h y) (hk' : k ⁻¹' {⟨x, hxC⟩} ⊆ {⟨x, hxC⟩}) {a b : ℕ}
    (ha : finrank ℝ V = a) {ε : ℤ}
    (hε : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) k hk' b = ε • 𝟙 _) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h hh (a + b) =
      ((SignType.sign L.det : ℤ) * ε) • 𝟙 _ := by
  subst ha
  obtain ⟨o, _⟩ := e.exists_isIso_localHomologySliceCross hC (x := ⟨x, hxC⟩) hx b
  rw [← cancel_epi (e.localHomologySliceCross hC (x := ⟨x, hxC⟩) hx o b),
    e.localHomologySliceCross_comp_localHomologyMap_eq_sign_det_smul e hC hC hx hx hxx hh hL hν
      hk o b hk',
    hε, Preadditive.zsmul_comp, Category.id_comp, smul_smul, Preadditive.comp_zsmul,
    Category.comp_id]

/-- **A map preserving a normal coordinate acts on the local homology of the slice as on the
ambient space.** Let `e : T → V × F` be a chart around `x ∈ C`, where `V` has finite dimension `a`,
and on whose source `C` is the zero set of the first coordinate. Let `h : T → T` fix `x`, with no
other preimage of `x`, restrict to a map `k : C → C`, and preserve the first coordinate of `e`. If
`h` acts on `H_(a+b)(T, T ∖ {x}; ℤ)` as multiplication by `ε`, then `k` acts on
`H_b(C, C ∖ {x}; ℤ)` as multiplication by `ε`. -/
theorem localHomologyMap_uliftInt_slice_eq_smul (e : OpenPartialHomeomorph T (V × F)) {C : Set T}
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) {x : T} (hxC : x ∈ C) (hx : x ∈ e.source)
    {h : C(T, T)} (hxx : h x = x) (hh : h ⁻¹' {x} ⊆ {x})
    (hν : ∀ y ∈ e.source, h y ∈ e.source → (e (h y)).1 = (e y).1) {k : C(C, C)}
    (hk : ∀ y, (k y : T) = h y) (hk' : k ⁻¹' {⟨x, hxC⟩} ⊆ {⟨x, hxC⟩}) {a b : ℕ}
    (ha : finrank ℝ V = a) {ε : ℤ}
    (hε : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h hh (a + b) = ε • 𝟙 _) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) k hk' b = ε • 𝟙 _ := by
  subst ha
  obtain ⟨o, _⟩ := e.exists_isIso_localHomologySliceCross hC (x := ⟨x, hxC⟩) hx b
  rw [← cancel_mono (e.localHomologySliceCross hC (x := ⟨x, hxC⟩) hx o b),
    ← e.localHomologySliceCross_comp_localHomologyMap_of_fst_eq e hC hC hx hx hxx hh hν hk o b hk',
    hε, Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp, Category.id_comp]

end TauCeti
