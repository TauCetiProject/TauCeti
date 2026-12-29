/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocallyRepresented
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod

/-!
# The local cross product with a fixed class

Let `x` be a point of a space `M` and let `o ∈ Hₘ(M, M ∖ {x}; ℤ)` be a local homology class of `M`
at `x`. For every point `y` of a space `N` the local cross product with `o`
(`TauCeti.localHomologyCross`), read at the point `(x, y)` of the slice `{x} × N`, is a map

`Hₖ(N, N ∖ {y}; ℤ) ⟶ Hₘ₊ₖ(M × N, M × N ∖ {(x, y)}; ℤ)`, `a ↦ o × a`

(`TauCeti.localHomologyCrossLeft`). It is additive in `o` (`TauCeti.localHomologyCrossLeft_add`),
commutes with the restriction of local homology
(`TauCeti.localHomologyCrossLeft_localHomologyRestriction`), is natural in both factors
(`TauCeti.localHomologyCrossLeft_comp_localHomologyMap`, and
`TauCeti.localHomologyCrossLeft_comp_localHomologyMap_prodMap_id` for the second factor alone),
commutes with the isomorphisms of open partial homeomorphisms of `N`
(`TauCeti.localHomologyCrossLeft_comp_localHomologyIso_hom`), carries locally represented families
of classes to locally represented families (`TauCeti.IsLocallyRepresentedAt.crossLeft`), and is
bijective when `o` is a local orientation and `y` has a chart
(`TauCeti.bijective_localHomologyCrossLeft`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set

namespace TauCeti

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N] {m : ℕ} (x : M)

/-- **The local cross product with a fixed class.** The local cross product with `o` on the left at
a point `y` of `N`, read at the point `(x, y)` of the slice `{x} × N`: the map
`Hₖ(N, N ∖ {y}; ℤ) ⟶ Hₘ₊ₖ(M × N, M × N ∖ {(x, y)}; ℤ)`, `a ↦ o × a`. -/
def localHomologyCrossLeft
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : N) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) k ⟶
      localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({(x, y)} : Set (M × N)) (m + k) :=
  (λ_ _).inv ≫ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ o) ▷ _) ≫
    localHomologyCross {x} {y} m k ≫
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (m + k)

/-- The map `localHomologyCrossLeft` sends `a` to the local cross product `o × a`, read at the point
`(x, y)`. -/
lemma localHomologyCrossLeft_apply
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : N)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) k) :
    localHomologyCrossLeft x o k y a =
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (m + k)
        (localHomologyCross {x} {y} m k (o ⊗ₜ a)) := by
  simp only [localHomologyCrossLeft, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]

/-- The local cross product is additive in the class `o`. -/
@[simp]
lemma localHomologyCrossLeft_add
    (o o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : N) :
    localHomologyCrossLeft x (o + o') k y =
      localHomologyCrossLeft x o k y + localHomologyCrossLeft x o' k y := by
  ext a
  simp only [ModuleCat.hom_add, LinearMap.add_apply, localHomologyCrossLeft_apply,
    TensorProduct.add_tmul, map_add]

/-- The local cross product is linear in the class `o`: a multiple of `o` multiplies it. -/
@[simp]
lemma localHomologyCrossLeft_zsmul (c : ℤ)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : N) :
    localHomologyCrossLeft x (c • o) k y = c • localHomologyCrossLeft x o k y :=
  map_zsmul (AddMonoidHom.mk' (localHomologyCrossLeft x · k y)
    (localHomologyCrossLeft_add x · · k y)) c o

/-- Reversing the class `o` reverses the local cross product with it. -/
@[simp]
lemma localHomologyCrossLeft_neg
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : N) :
    localHomologyCrossLeft x (-o) k y = -localHomologyCrossLeft x o k y := by
  simpa using localHomologyCrossLeft_zsmul x (-1) o k y

/-- Restricting the local cross product of `o` with a class along `S ⊆ N` to a point `(x, y)` with
`y ∈ S` is the cross product of `o` with the restriction of the class to `y`. -/
lemma localHomologyCrossLeft_localHomologyRestriction
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) {S : Set N} {y : N} (hy : y ∈ S)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S k) :
    localHomologyCrossLeft x o k y
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hy) k a) =
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mk_mem_prod (mem_singleton x) hy)) (m + k)
        (localHomologyCross {x} S m k (o ⊗ₜ a)) := by
  have h := congrArg (fun f ↦ f (o ⊗ₜ a))
    (localHomologyCross_comp_localHomologyRestriction (subset_refl ({x} : Set M))
      (singleton_subset_iff.2 hy) m k)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    localHomologyRestriction_refl, ConcreteCategory.id_apply] at h
  rw [localHomologyCrossLeft_apply, ← h, ← ConcreteCategory.comp_apply,
    localHomologyRestriction_comp]

/-- **The local cross product with a fixed class preserves locally represented families.** If a
family `α` of local homology classes of `N` along `p` is locally represented at `y₀`, so is the
family `o × α` along `y ↦ (x, p y)`. -/
theorem IsLocallyRepresentedAt.crossLeft [T2Space M] [T2Space N] {Y : Type*} [TopologicalSpace Y]
    {p : Y → N} {k : ℕ} {α : ∀ y, (localHomology (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) {p y} k : ModuleCat.{0} ℤ)} {y₀ : Y}
    (h : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) p k α y₀)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m) :
    IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (x, p y)) (m + k)
      (fun y ↦ localHomologyCrossLeft x o k (p y) (α y)) y₀ := by
  obtain ⟨U, hU, β, hβ⟩ := isLocallyRepresentedAt_def.1 h
  -- The class `o × β` lives along `{x} × U`; it extends to a neighbourhood of this set.
  obtain ⟨V, hV, γ, hγ⟩ := exists_mem_nhdsSet_localHomologyRestriction_eq _ (m + k)
    (localHomologyCross {x} U m k (o ⊗ₜ β))
  refine isLocallyRepresentedAt_def.2 ⟨V, mem_nhdsSet_iff_forall.1 hV _
    (mk_mem_prod (mem_singleton x) (mem_of_mem_nhds hU)), γ, hβ.mono fun y ⟨hyU, hy⟩ ↦ ?_⟩
  have hxy : ({(x, p y)} : Set (M × N)) ⊆ {x} ×ˢ U :=
    singleton_subset_iff.2 (mk_mem_prod (mem_singleton x) hyU)
  refine ⟨subset_of_mem_nhdsSet hV (singleton_subset_iff.1 hxy), ?_⟩
  rw [← hy, localHomologyCrossLeft_localHomologyRestriction x o k hyU, ← hγ,
    localHomologyRestriction_comp_apply]

/-- **Naturality of the local cross product with a fixed class.** For `f : M → M'` with
`f⁻¹(x') ⊆ {x}` and `g : N → N'` with `g⁻¹(y') ⊆ {y}`, the cross product with `o` followed by the
map of local homology induced by `f × g` is the map induced by `g` followed by the cross product
with `f_* o`. -/
@[reassoc]
theorem localHomologyCrossLeft_comp_localHomologyMap {M' N' : Type} [TopologicalSpace M']
    [TopologicalSpace N'] (f : C(M, M')) (g : C(N, N')) {x' : M'} {y : N} {y' : N'}
    (hf : f ⁻¹' {x'} ⊆ {x}) (hg : g ⁻¹' {y'} ⊆ {y})
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (hfg : f.prodMap g ⁻¹' {(x', y')} ⊆ {(x, y)} :=
      fun _ hw ↦ Prod.ext (hf (congrArg Prod.fst hw)) (hg (congrArg Prod.snd hw))) :
    localHomologyCrossLeft x o k y ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMap g) hfg (m + k) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg k ≫
        localHomologyCrossLeft x' (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf m o) k
          y' := by
  ext a
  simp only [ConcreteCategory.comp_apply, localHomologyCrossLeft_apply]
  exact (localHomologyRestriction_localHomologyCross_localHomologyMap_tmul f g hf hg
    singleton_prod_singleton.ge hfg o a).symm

/-- **Naturality of the local cross product in the second factor.** For `g : N → N'` with
`g⁻¹(y') ⊆ {y}`, the cross product with `o` at `y` followed by the map induced by `id × g` is the
map induced by `g` followed by the cross product with `o` at `y'`. -/
@[reassoc]
theorem localHomologyCrossLeft_comp_localHomologyMap_prodMap_id {N' : Type} [TopologicalSpace N']
    (g : C(N, N')) {y : N} {y' : N'} (hg : g ⁻¹' {y'} ⊆ {y})
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (hfg : (ContinuousMap.id M).prodMap g ⁻¹' {(x, y')} ⊆ {(x, y)} :=
      fun w hw ↦ by
        simp only [mem_preimage, ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map,
          mem_singleton_iff, Prod.ext_iff] at hw ⊢
        exact ⟨hw.1, mem_singleton_iff.1 (hg hw.2)⟩) :
    localHomologyCrossLeft x o k y ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ((ContinuousMap.id M).prodMap g) hfg
          (m + k) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg k ≫ localHomologyCrossLeft x o k y' := by
  have hid : ContinuousMap.id M ⁻¹' {x} ⊆ {x} := subset_rfl
  rw [localHomologyCrossLeft_comp_localHomologyMap x (ContinuousMap.id M) g hid hg o k hfg,
    localHomologyMap_eq_id _ rfl hid, ConcreteCategory.id_apply]

/-- **The local cross product with a fixed class commutes with the isomorphisms of open partial
homeomorphisms.** For an open partial homeomorphism `Φ : N ⇀ N'` with `Φ y = y'`, the cross product
with `o` at `y` followed by the isomorphism of `id × Φ` is the isomorphism of `Φ` followed by the
cross product with `o` at `y'`. -/
@[reassoc]
theorem localHomologyCrossLeft_comp_localHomologyIso_hom [T1Space M] [T1Space N] {N' : Type}
    [TopologicalSpace N'] [T1Space N'] (Φ : OpenPartialHomeomorph N N') {y : N} {y' : N'}
    (hy : y ∈ Φ.source) (hy' : Φ y = y')
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (hxy : (x, y) ∈ ((OpenPartialHomeomorph.refl M).prod Φ).source :=
      (OpenPartialHomeomorph.prod_source (OpenPartialHomeomorph.refl M) Φ).symm ▸
        mk_mem_prod ((OpenPartialHomeomorph.refl_source (X := M)).symm ▸ mem_univ x) hy)
    (hxy' : (OpenPartialHomeomorph.refl M).prod Φ (x, y) = (x, y') :=
      (congrFun (OpenPartialHomeomorph.prod_apply (OpenPartialHomeomorph.refl M) Φ) (x, y)).trans
        (congrArg (Prod.mk x) hy')) :
    localHomologyCrossLeft x o k y ≫
        (((OpenPartialHomeomorph.refl M).prod Φ).localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ))
          hxy hxy' (m + k)).hom =
      (Φ.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hy hy' k).hom ≫
        localHomologyCrossLeft x o k y' := by
  -- By excision, it suffices to compare the two maps on the source of `Φ`.
  subst hy'
  refine localHomology_hom_ext_of_isOpen _ Φ.open_source hy fun hι ↦ ?_
  have hφ : Φ.sourceRestrict ⁻¹' {Φ y} ⊆ {⟨y, hy⟩} := fun w hw ↦
    Subtype.ext (Φ.sourceRestrict_preimage hy hw)
  rw [← localHomologyCrossLeft_comp_localHomologyMap_prodMap_id_assoc x
      (ContinuousMap.subtypeVal Φ.source) hι o k,
    Φ.localHomologyMap_comp_localHomologyIso_hom_assoc _ hy rfl
      (j := Φ.sourceRestrict) (fun w ↦ w.property) (fun w ↦ (Φ.sourceRestrict_apply w).symm) hι hφ,
    ← localHomologyCrossLeft_comp_localHomologyMap_prodMap_id x Φ.sourceRestrict hφ o k]
  congr 1
  exact ((OpenPartialHomeomorph.refl M).prod Φ).localHomologyMap_comp_localHomologyIso_hom _ hxy
    hxy' (fun w ↦ by simp) (fun w ↦ by simp [Prod.map]) _ _ (m + k)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The cross product with a local orientation is bijective.** Let `M` be an `m`-manifold with a
local orientation `o` at `x`, and let `y` be a point of `N` with a chart. In degree `dim F` the
cross product with `o` carries a generator of a copy of `ℤ` to a generator of a copy of `ℤ`, and in
the other degrees both local homology groups vanish. -/
theorem bijective_localHomologyCrossLeft [T1Space M] [ChartedSpace E M] [T1Space N]
    (hm : finrank ℝ E = m)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m}
    (ho : IsLocalOrientation x m o) (φ : OpenPartialHomeomorph N F) {y : N} (hy : y ∈ φ.source)
    (k : ℕ) : Function.Bijective (localHomologyCrossLeft x o k y) := by
  let Φ := (chartAt E x).prod φ
  have hΦ : (x, y) ∈ Φ.source := ⟨mem_chart_source E x, hy⟩
  have hmn : finrank ℝ (E × F) = m + finrank ℝ F := by rw [Module.finrank_prod, hm]
  by_cases hk : k = finrank ℝ F
  · subst hk
    let e := singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hy
    let e' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({(x, y)} : Set (M × N)) (m + finrank ℝ F) ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
      hmn ▸ singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ)) Φ hΦ
    have hg := isLocalOrientation_inv_one e
    have hfg : IsLocalOrientation (x, y) (m + finrank ℝ F)
        (localHomologyCrossLeft x o _ y (e.inv 1)) := by
      rw [localHomologyCrossLeft_apply]
      exact ho.localHomologyCross hm hg
    exact hg.bijective_of_map e' (localHomologyCrossLeft x o _ y).hom hfg
  · have h₁ := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hy rfl hk)
    have h₂ := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{0} ℤ)) Φ hΦ hmn (k := m + k) (by omega))
    exact ⟨fun a b _ ↦ h₁.elim a b, fun b ↦ ⟨0, h₂.elim _ b⟩⟩

end TauCeti
