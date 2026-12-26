/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Assoc
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Slice.Basic
public import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.OpenPartialHomeomorph.SubtypeMap

/-!
# Iterated cross products with normal classes

Let `C ⊆ T` be cut out near a point `x` by the first coordinate of a chart of `T` with values in
`V × F`. The cross product with a class `o` of `Hₚ(V, V ∖ {0}; ℤ)` in the directions normal to `C`
is a map `Hₖ(C, C ∖ {x}; ℤ) ⟶ Hₚ₊ₖ(T, T ∖ {x}; ℤ)`
(`OpenPartialHomeomorph.localHomologySliceCross`). This file proves two compatibilities of these
maps.

* **Naturality.** An open partial homeomorphism `Ψ : T ⇀ T'` which matches `C` with `C' ⊆ T'`, and
  the normal coordinate of `T` with that of `T'`, intertwines the cross products with `o` in `T` and
  in `T'` (`OpenPartialHomeomorph.localHomologySliceCross_comp_localHomologyIso_hom`). On the slices
  it acts by its restriction `C ⇀ C'` (`OpenPartialHomeomorph.subtypeMap`).
* **Composition.** Let `D ⊆ C ⊆ T`, where `C` is cut out in `T` by a coordinate in `V`, `D` is cut
  out in `C` by a coordinate in `W`, and `D` is cut out in `T` by a coordinate in `U ≃ V × W` whose
  two components are these. Then crossing with `o'` in `C` and with `o` in `T` is crossing with
  `o × o'` in `T` (`OpenPartialHomeomorph.localHomologySliceCross_comp_localHomologySliceCross`).

Since the cross product with a normal class depends only on the normal coordinate, the second
statement reduces to the charts of `T` and `C` obtained from one chart with values in `(V × W) × F`.
There it follows from the associativity of the local cross product
(`TauCeti.localHomologyCrossLeft_comp_localHomologyCrossLeft`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory Set Topology TauCeti

namespace OpenPartialHomeomorph

variable {T T' V W U F F' F'' : Type} [TopologicalSpace T] [TopologicalSpace T'] [T1Space T]
  [T1Space T'] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace F] [TopologicalSpace F'] [TopologicalSpace F'']

/-- **The cross product with a normal class commutes with the isomorphisms of open partial
homeomorphisms.** Let `Ψ : T ⇀ T'` match the subsets `C` and `C'`, and let the charts `e` and `e'`
have the same normal coordinate, read through `Ψ`. Then crossing with `o` in `T` and moving to `T'`
by `Ψ` is moving from `C` to `C'` by the restriction of `Ψ` and crossing with `o` in `T'`. -/
@[reassoc]
theorem localHomologySliceCross_comp_localHomologyIso_hom (Ψ : OpenPartialHomeomorph T T')
    {C : Set T} {C' : Set T'} [Nonempty C] [Nonempty C'] (hΨ : Ψ.IsImage C C')
    (e : OpenPartialHomeomorph T (V × F)) (e' : OpenPartialHomeomorph T' (V × F'))
    (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) (hC' : ∀ y ∈ e'.source, y ∈ C' ↔ (e' y).1 = 0)
    {x : C} {x' : C'} (hx : (x : T) ∈ e.source) (hx' : (x' : T') ∈ e'.source)
    (hxΨ : (x : T) ∈ Ψ.source) (hxx : Ψ x = x')
    (hν : ∀ y ∈ e.source, y ∈ Ψ.source → Ψ y ∈ e'.source → (e' (Ψ y)).1 = (e y).1) {m : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) m)
    (k : ℕ) (hxC : x ∈ (Ψ.subtypeMap hΨ).source :=
      (Ψ.subtypeMap_source hΨ).symm ▸ hxΨ)
    (hxx' : Ψ.subtypeMap hΨ x = x' :=
      Subtype.ext ((Ψ.coe_subtypeMap_apply hΨ hxΨ).trans hxx)) :
    e.localHomologySliceCross hC hx o k ≫
        (Ψ.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hxΨ hxx (m + k)).hom =
      ((Ψ.subtypeMap hΨ).localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hxC hxx' k).hom ≫
        e'.localHomologySliceCross hC' hx' o k := by
  -- Compute the cross product of `T` in the chart `e₀ = e' ∘ Ψ`.
  let e₀ := Ψ.trans e'
  have he₀ (y : T) (hy : y ∈ e₀.source) : y ∈ Ψ.source ∧ Ψ y ∈ e'.source := by
    simpa [e₀] using hy
  have hC₀ : ∀ y ∈ e₀.source, y ∈ C ↔ (e₀ y).1 = 0 := fun y hy ↦
    (hΨ.apply_mem_iff (he₀ y hy).1).symm.trans (hC' _ (he₀ y hy).2)
  have hx₀ : (x : T) ∈ e₀.source := by simpa [e₀, hxx] using ⟨hxΨ, hx'⟩
  rw [e.localHomologySliceCross_eq e₀ hC hC₀ hx hx₀
    (fun y hy hy' ↦ hν y hy (he₀ y hy').1 (he₀ y hy').2), localHomologySliceCross_def,
    localHomologySliceCross_def, Category.assoc,
    ← localHomologyCrossLeft_comp_localHomologyIso_hom_assoc 0 (Ψ.subtypeMap hΨ) hxC hxx' o k,
    ← Iso.trans_hom, ← Iso.trans_hom,
    ← localHomologyIso_trans _ _ _ (e₀.mk_zero_mem_zeroSliceProdChart_source hC₀ hx₀),
    ← localHomologyIso_trans]
  congr 2
  refine localHomologyIso_congr _ ?_ _ _ _ _
  -- Near `(0, x)` both charts are `(v, c) ↦ e'⁻¹(v, (e' (Ψ c)).2)`.
  filter_upwards [(e₀.zeroSliceProdChart hC₀).open_source.mem_nhds
    (e₀.mk_zero_mem_zeroSliceProdChart_source hC₀ hx₀)] with w hw
  obtain ⟨hw₁, hw₂⟩ := (e₀.mem_zeroSliceProdChart_source hC₀).1 hw
  have hc := Ψ.coe_subtypeMap_apply hΨ (he₀ _ hw₁).1
  have ht : e'.symm (w.1, (e' (Ψ w.2)).2) ∈ Ψ.target := by
    simpa [e₀] using hw₂.2
  simp [e₀, hc, Ψ.right_inv ht]

/-- Two composites of open partial homeomorphisms with the same germ at a point `z` induce the same
map on its local homology, up to equalities of degrees. -/
private theorem localHomologyIso_hom_comp_eq {Z₁ Z₂ Z₃ Z₄ : Type} [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] [TopologicalSpace Z₃] [TopologicalSpace Z₄] [T1Space Z₁] [T1Space Z₂]
    [T1Space Z₃] [T1Space Z₄] {P : OpenPartialHomeomorph Z₁ Z₂} {Q : OpenPartialHomeomorph Z₂ Z₃}
    {S : OpenPartialHomeomorph Z₃ T} {J : OpenPartialHomeomorph Z₁ Z₄}
    {K : OpenPartialHomeomorph Z₄ T} {z₁ : Z₁} {z₂ : Z₂} {z₃ : Z₃} {z₄ : Z₄} {x : T}
    (hP : z₁ ∈ P.source) (hP' : P z₁ = z₂) (hQ : z₂ ∈ Q.source) (hQ' : Q z₂ = z₃)
    (hS : z₃ ∈ S.source) (hS' : S z₃ = x) (hJ : z₁ ∈ J.source) (hJ' : J z₁ = z₄)
    (hK : z₄ ∈ K.source) (hK' : K z₄ = x) (h : ∀ᶠ w in 𝓝 z₁, S (Q (P w)) = K (J w)) {m n : ℕ}
    (hmn : m = n)
    (h₁ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {z₂} m =
      localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {z₂} n)
    (h₂ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {x} m =
      localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {x} n) :
    (P.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hP hP' m).hom ≫ eqToHom h₁ ≫
        (Q.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hQ hQ' n).hom ≫
          (S.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hS hS' n).hom =
      (J.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hJ hJ' m).hom ≫
        (K.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hK hK' m).hom ≫ eqToHom h₂ := by
  subst hmn
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, ← Iso.trans_hom,
    ← Iso.trans_hom, ← Iso.trans_hom, ← localHomologyIso_trans, ← localHomologyIso_trans,
    ← localHomologyIso_trans]
  exact congrArg Iso.hom (localHomologyIso_congr _ h _ _ _ _)

section prodAssoc

omit [T1Space T] [NormedSpace ℝ V] [NormedSpace ℝ W]

/-! A chart `e` with values in `(V × W) × F`, read in `V × (W × F)`. `Homeomorph.prodAssoc`
reassociates the coordinates by definition. -/

variable (e : OpenPartialHomeomorph T ((V × W) × F))

private theorem transHomeomorph_prodAssoc_apply (y : T) :
    e.transHomeomorph (Homeomorph.prodAssoc V W F) y = ((e y).1.1, (e y).1.2, (e y).2) := by
  rw [transHomeomorph_apply]
  rfl

private theorem mem_transHomeomorph_prodAssoc_target {v : V} {w : W} {f : F} :
    (v, w, f) ∈ (e.transHomeomorph (Homeomorph.prodAssoc V W F)).target ↔
      ((v, w), f) ∈ e.target := by
  rw [transHomeomorph_target]
  rfl

private theorem transHomeomorph_prodAssoc_symm_apply (v : V) (w : W) (f : F) :
    (e.transHomeomorph (Homeomorph.prodAssoc V W F)).symm (v, w, f) = e.symm ((v, w), f) := by
  rw [transHomeomorph_symm_apply]
  rfl

end prodAssoc

omit [T1Space T] [NormedSpace ℝ V] [NormedSpace ℝ W] in
/-- Let `a` be the chart `e` of `T` with values in `(V × W) × F`, read in `V × (W × F)`, and `b` the
chart with values in `W × F` which it induces on the slice `C`. Near `((0, 0), x)`, the point of
`T` with coordinates `(v, w)` over `c` is found by moving `c` by `w` in `C` through `b`, and then by
`v` in `T` through `a`. -/
private theorem eventually_zeroSliceProdChart_eq (e : OpenPartialHomeomorph T ((V × W) × F))
    {C D : Set T} [Nonempty C] [Nonempty D] (hD : ∀ y ∈ e.source, y ∈ D ↔ (e y).1 = 0)
    [Nonempty (Subtype.val ⁻¹' D : Set C)] {x : (Subtype.val ⁻¹' D : Set C)}
    (hx : (x : T) ∈ e.source) {a : OpenPartialHomeomorph T (V × W × F)}
    (haa : a = e.transHomeomorph (Homeomorph.prodAssoc V W F))
    (ha : ∀ y ∈ a.source, y ∈ C ↔ (a y).1 = 0)
    (hb : ∀ c ∈ (a.zeroSliceChart ha).source, c ∈ (Subtype.val ⁻¹' D : Set C) ↔
      (a.zeroSliceChart ha c).1 = 0) :
    ∀ᶠ w in 𝓝 (((0 : V), (0 : W)), x),
      a.zeroSliceProdChart ha (w.1.1, (a.zeroSliceChart ha).zeroSliceProdChart hb (w.1.2, w.2)) =
        e.zeroSliceProdChart hD (w.1, ⟨w.2.val.val, w.2.property⟩) := by
  have hxZ : ∀ᶠ w in 𝓝 (((0 : V), (0 : W)), x), (((0 : V), w.1.2), (e (w.2 : T)).2) ∈ e.target := by
    have hc : ContinuousAt (fun w : (V × W) × (Subtype.val ⁻¹' D : Set C) ↦
        (((0 : V), w.1.2), (e (w.2 : T)).2)) ((0, 0), x) :=
      ContinuousAt.prodMk (by fun_prop) (continuousAt_snd.comp
        (ContinuousAt.comp
          (f := fun w : (V × W) × (Subtype.val ⁻¹' D : Set C) ↦ ((w.2 : C) : T))
          (e.continuousAt hx) (by fun_prop)))
    have h0 : (((0 : V), (0 : W)), (e (x : T)).2) = e x :=
      Prod.ext ((hD _ hx).1 x.property).symm rfl
    exact hc.eventually_mem (e.open_target.mem_nhds (h0 ▸ e.map_source hx))
  filter_upwards [hxZ] with ⟨⟨v, w⟩, c⟩ hw
  have hw' : ((0 : V), w, (e (c : T)).2) ∈ a.target := by
    rw [haa, mem_transHomeomorph_prodAssoc_target]
    exact hw
  have hac : (a (c : T)).2.2 = (e (c : T)).2 := by
    rw [haa, transHomeomorph_prodAssoc_apply]
  have key : a ((a.zeroSliceChart ha).symm (w, (e (c : T)).2)) = (0, w, (e (c : T)).2) := by
    rw [a.coe_zeroSliceChart_symm_apply ha hw', a.right_inv hw']
  rw [zeroSliceProdChart_apply, zeroSliceProdChart_apply, zeroSliceProdChart_apply,
    zeroSliceChart_apply]
  dsimp only
  rw [hac, key, haa, transHomeomorph_prodAssoc_symm_apply]

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
/-- Iterated cross products in the two charts obtained from one chart with values in
`(V × W) × F`. -/
private theorem localHomologySliceCross_comp_of_prodAssoc
    (e : OpenPartialHomeomorph T ((V × W) × F)) {C D : Set T} [Nonempty C]
    (hD : ∀ y ∈ e.source, y ∈ D ↔ (e y).1 = 0) (hDC : D ⊆ C) {x : (Subtype.val ⁻¹' D : Set C)}
    (hx : (x : T) ∈ e.source) (a : OpenPartialHomeomorph T (V × W × F))
    (haa : a = e.transHomeomorph (Homeomorph.prodAssoc V W F))
    (ha : ∀ y ∈ a.source, y ∈ C ↔ (a y).1 = 0) (hxa : (x : T) ∈ a.source)
    (hb : ∀ c ∈ (a.zeroSliceChart ha).source, c ∈ (Subtype.val ⁻¹' D : Set C) ↔
      (a.zeroSliceChart ha c).1 = 0)
    (hxb : (x : C) ∈ (a.zeroSliceChart ha).source) {p q : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) p)
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set W) q)
    (k : ℕ) (hi : (Homeomorph.Set.preimageVal hDC).toContinuousMap ⁻¹'
      {(⟨(x : C).val, x.property⟩ : D)} ⊆ {x}) :
    (a.zeroSliceChart ha).localHomologySliceCross hb hxb o' k ≫
        a.localHomologySliceCross ha hxa o (q + k) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Homeomorph.Set.preimageVal hDC).toContinuousMap hi k ≫
        e.localHomologySliceCross hD (x := (⟨(x : C).val, x.property⟩ : D)) hx
          (localHomologyCrossLeft 0 o q 0 o') k ≫
          eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {(x : C).val})
            (Nat.add_assoc p q k)) := by
  set b := a.zeroSliceChart ha
  let i := Homeomorph.Set.preimageVal hDC
  have : Nonempty (Subtype.val ⁻¹' D : Set C) := ⟨x⟩
  have : Nonempty D := ⟨⟨x, x.property⟩⟩
  have hV : ContinuousMap.id (V × W) ⁻¹' {0} ⊆ {0} := subset_rfl
  have hJ := localHomologyCrossLeft_comp_localHomologyMap (0 : V × W) (ContinuousMap.id (V × W))
    i.toContinuousMap hV hi (localHomologyCrossLeft 0 o q 0 o') k
  rw [localHomologyMap_eq_id _ rfl hV, ConcreteCategory.id_apply] at hJ
  rw [localHomologySliceCross_def, localHomologySliceCross_def, localHomologySliceCross_def,
    Category.assoc, Category.assoc, ← reassoc_of% hJ,
    ← localHomologyCrossLeft_comp_localHomologyIso_hom_assoc 0 (b.zeroSliceProdChart hb)
      (b.mk_zero_mem_zeroSliceProdChart_source hb hxb) (b.zeroSliceProdChart_mk_zero hb hxb) o,
    localHomologyCrossLeft_comp_localHomologyCrossLeft_assoc]
  refine congrArg (localHomologyCrossLeft 0 _ k x ≫ ·) ?_
  -- Both sides are now composites of isomorphisms of open partial homeomorphisms.
  let A := (Homeomorph.prodAssoc V W (Subtype.val ⁻¹' D : Set C)).toOpenPartialHomeomorph
  let J := ((Homeomorph.refl (V × W)).prodCongr i).toOpenPartialHomeomorph
  have hA : ((0, 0), x) ∈ A.source := by simp [A]
  have hA' : A ((0, 0), x) = (0, 0, x) := rfl
  have hJ₀ : ((0 : V × W), x) ∈ J.source := by simp [J]
  have hJ' : J ((0 : V × W), x) = (0, (⟨(x : C).val, x.property⟩ : D)) := by
    simp [J, i]
  refine (congrArg (· ≫ _) (A.localHomologyIso_hom_eq_localHomologyMap _ hA hA'
    (Filter.Eventually.of_forall fun _ ↦ rfl) _ _).symm).trans (Eq.trans ?_ (congrArg (· ≫ _)
      (J.localHomologyIso_hom_eq_localHomologyMap _ hJ₀ hJ'
        (Filter.Eventually.of_forall fun _ ↦ rfl) _ _)))
  refine localHomologyIso_hom_comp_eq _ _ _ _ _ _ _ _ _ _ ?_ (Nat.add_assoc p q k) _ _
  filter_upwards [e.eventually_zeroSliceProdChart_eq hD hx haa ha hb] with w hw
  have hJw : J w = (w.1, (⟨(w.2 : C).val, w.2.property⟩ : D)) := by simp [J, i, Prod.map]
  rw [hJw]
  exact hw

/-- **Iterated cross products with normal classes.** Let `D ⊆ C ⊆ T`. Suppose that `e₂` cuts out `C`
in `T` by a coordinate in `V`, `e₁` cuts out `D` in `C` by a coordinate in `W`, and `e` cuts out `D`
in `T` by a coordinate in `U`, and that `L : V × W ≃ U` relates the three coordinates. Then crossing
with `o'` in `C` and with `o` in `T` is crossing with `L_*(o × o')` in `T`, where `D` is
regarded as a subset of `C` on the left and of `T` on the right. -/
theorem localHomologySliceCross_comp_localHomologySliceCross (e : OpenPartialHomeomorph T (U × F))
    (e₂ : OpenPartialHomeomorph T (V × F')) {C D : Set T} (hDC : D ⊆ C)
    (hC : ∀ y ∈ e₂.source, y ∈ C ↔ (e₂ y).1 = 0) (hD : ∀ y ∈ e.source, y ∈ D ↔ (e y).1 = 0)
    (e₁ : OpenPartialHomeomorph C (W × F''))
    (hD₁ : ∀ c ∈ e₁.source, c ∈ (Subtype.val ⁻¹' D : Set C) ↔ (e₁ c).1 = 0)
    {x : (Subtype.val ⁻¹' D : Set C)} (hx : (x : T) ∈ e.source) (hx₁ : (x : C) ∈ e₁.source)
    (hx₂ : (x : T) ∈ e₂.source) (L : (V × W) ≃L[ℝ] U)
    (h₁ : ∀ c : C, (c : T) ∈ e.source → c ∈ e₁.source → (e₁ c).1 = (L.symm (e c).1).2)
    (h₂ : ∀ y ∈ e.source, y ∈ e₂.source → (e₂ y).1 = (L.symm (e y).1).1) {p q : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) p)
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set W) q)
    (k : ℕ)
    (hi : (Homeomorph.Set.preimageVal hDC).toContinuousMap ⁻¹'
      {(⟨(x : C).val, x.property⟩ : D)} ⊆ {x} :=
      Homeomorph.preimage_singleton_subset_of_apply_eq (Homeomorph.Set.preimageVal_apply hDC x))
    (hL : L.toHomeomorph.toContinuousMap ⁻¹' {0} ⊆ {((0 : V), (0 : W))} :=
      Homeomorph.preimage_singleton_subset_of_apply_eq (map_zero L)) :
    e₁.localHomologySliceCross hD₁ hx₁ o' k ≫ e₂.localHomologySliceCross hC hx₂ o (q + k) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Homeomorph.Set.preimageVal hDC).toContinuousMap hi k ≫
        e.localHomologySliceCross hD (x := (⟨(x : C).val, x.property⟩ : D)) hx
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) L.toHomeomorph.toContinuousMap hL (p + q)
            (localHomologyCrossLeft 0 o q 0 o')) k ≫
          eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {(x : C).val})
            (Nat.add_assoc p q k)) := by
  have : Nonempty C := ⟨x⟩
  -- Read the first coordinate of `e` in `V × W`, on the part of its source where `e₂` is defined.
  let e' := (e.restrOpen e₂.source e₂.open_source).transHomeomorph
    (L.symm.toHomeomorph.prodCongr (Homeomorph.refl F))
  have he' (y : T) (hy : y ∈ e'.source) : y ∈ e.source ∧ y ∈ e₂.source := by simpa [e'] using hy
  have he₁ (y : T) : (e' y).1 = L.symm (e y).1 := by simp [e']
  have hC' : ∀ y ∈ e'.source, y ∈ C ↔ (e' y).1.1 = 0 := fun y hy ↦ by
    rw [hC y (he' y hy).2, he₁, h₂ y (he' y hy).1 (he' y hy).2]
  have hD' : ∀ y ∈ e'.source, y ∈ D ↔ (e' y).1 = 0 := fun y hy ↦ by
    rw [hD y (he' y hy).1, he₁, map_eq_zero_iff _ L.symm.injective]
  have hx' : (x : T) ∈ e'.source := by simpa [e'] using ⟨hx, hx₂⟩
  let a := e'.transHomeomorph (Homeomorph.prodAssoc V W F)
  have ha' (y : T) : (a y).1 = (e' y).1.1 := by rw [transHomeomorph_prodAssoc_apply]
  have ha : ∀ y ∈ a.source, y ∈ C ↔ (a y).1 = 0 := fun y hy ↦ hC' y (by simpa [a] using hy)
  let b := a.zeroSliceChart ha
  have hbs (c : C) (hc : c ∈ b.source) : (c : T) ∈ e'.source := by simpa [b, a] using hc
  have hb₁ (c : C) : (b c).1 = (e' c).1.2 := by
    rw [zeroSliceChart_apply, transHomeomorph_prodAssoc_apply]
  have hb : ∀ c ∈ b.source, c ∈ (Subtype.val ⁻¹' D : Set C) ↔ (b c).1 = 0 := fun c hc ↦ by
    rw [mem_preimage, hD' c (hbs c hc), hb₁, Prod.ext_iff]
    exact and_iff_right ((hC' c (hbs c hc)).1 c.property)
  have hxa : (x : T) ∈ a.source := by simpa [a] using hx'
  have hxb : (x : C) ∈ b.source := by simpa [b] using hxa
  let x' : D := ⟨(x : C).val, x.property⟩
  -- Pass from `e'` to `e` along `L`.
  have hid : ContinuousMap.id T ⁻¹' {(x' : T)} ⊆ {(x' : T)} := subset_rfl
  have hid' : ContinuousMap.id D ⁻¹' {x'} ⊆ {x'} := subset_rfl
  -- The continuous linear map `L` and the homeomorphism `L` have the same underlying map.
  have hLmap : ContinuousMap.ofClass (L : V × W →L[ℝ] U) = L.toHomeomorph.toContinuousMap :=
    ContinuousMap.ext fun _ ↦ rfl
  have hL' : ContinuousMap.ofClass (L : V × W →L[ℝ] U) ⁻¹' {0} ⊆ {((0 : V), (0 : W))} := by
    rw [hLmap]
    exact hL
  have hLe := e'.localHomologySliceCross_comp_localHomologyMap e hD' hD (x := x') (x' := x') hx' hx
    (h := ContinuousMap.id T) rfl hid hL' (fun y _ _ ↦ by simp [he₁]) (k := ContinuousMap.id D)
    (fun _ ↦ rfl) (localHomologyCrossLeft 0 o q 0 o') k hid'
  rw [localHomologyMap_eq_id _ rfl hid, localHomologyMap_eq_id _ rfl hid', Category.comp_id,
    Category.id_comp, localHomologyMap_congr _ hLmap hL' (p + q)] at hLe
  rw [e₁.localHomologySliceCross_eq b hD₁ hb hx₁ hxb fun c hc hc' ↦ by
      rw [hb₁, he₁, h₁ c (he' c (hbs c hc')).1 hc],
    e₂.localHomologySliceCross_eq a hC ha hx₂ hxa fun y hy hy' ↦ by
      rw [ha', he₁, h₂ y (he' y (by simpa [a] using hy')).1 hy],
    e'.localHomologySliceCross_comp_of_prodAssoc hD' hDC hx' a rfl ha hxa hb hxb o o' k hi,
    hLe]

end OpenPartialHomeomorph
