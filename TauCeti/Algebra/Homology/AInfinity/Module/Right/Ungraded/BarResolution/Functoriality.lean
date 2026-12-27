/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.BarResolution.Normalized
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# Functoriality of the bar resolutions of `A∞` right modules

Let `f : M → M'` be a morphism of ungraded `A∞` right modules over a differential algebra `(A, d)`,
over a ring of characteristic two. It induces a map of bar resolutions
(`TauCeti.UngradedAInfinityRightModuleHom.barMap`)

`B f : B M → B M'`, `[m | a₀ | … | aₙ] ↦ ∑_{k ≤ n} [f_{k+1}(m, a₀, …, aₖ₋₁) | aₖ | … | aₙ]`,

which is a chain map of differential right modules, with no higher components. This makes the bar
resolution a functor from `A∞` modules and their morphisms to differential modules and equivariant
chain maps, and the section `s : M → B M` is natural: `B f ∘ s = s ∘ f`.

When `f` is strictly unital for a family `ι` of elements of `A`, the map `B f` sends a word with a
unit before its coefficient to a sum of such words, so it descends to the normalized bar resolutions
(`TauCeti.UngradedAInfinityRightModuleHom.normalizedBarMap`), with the same properties.

## Main definitions

* `TauCeti.UngradedAInfinityRightModuleHom.barMap`: the map of bar resolutions induced by a
  morphism.
* `TauCeti.UngradedAInfinityRightModuleHom.normalizedBarMap`: the map of normalized bar resolutions
  induced by a strictly unital morphism.

## Main results

* `TauCeti.UngradedAInfinityRightModuleHom.barMap_barDifferential` and
  `TauCeti.UngradedAInfinityRightModuleHom.normalizedBarMap_normalizedBarDifferential`: the induced
  maps are chain maps.
* `TauCeti.UngradedAInfinityRightModuleHom.barMap_comp` and
  `TauCeti.UngradedAInfinityRightModuleHom.normalizedBarMap_comp`: they respect composition.
* `TauCeti.UngradedAInfinityRightModuleHom.barMap_comp_barSection` and
  `TauCeti.UngradedAInfinityRightModuleHom.normalizedBarMap_comp_normalizedBarSection`: the sections
  are natural.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, [arXiv:math/9910179](https://arxiv.org/abs/math/9910179), Section 4 (the bar
  construction of an `A∞` module).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (strictly unital `A∞` modules over `𝔽₂` and their morphisms).
-/

public section

open Finset MulOpposite

open scoped TensorProduct DirectSum

namespace TauCeti

open UngradedAInfinityRightModuleHom UngradedBarCarrier

variable {R A M M' M'' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M''] {d : A →ₗ[R] A}
  {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d M'}
  {Mm'' : UngradedAInfinityRightModule d M''}

namespace UngradedAInfinityRightModuleHom

/-! ### The bar resolution -/

/-- The components of `f` followed by the generators, on a word with a coefficient. The term in
which `f` takes the whole word vanishes, there being no word without a coefficient. -/
private theorem compMap_gen_seqBlock
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (b : ℕ → A)
    (n : ℕ) (m : M) :
    compMap (gen R A M') φ (n + 1) (seqBlock b 0 (n + 1)) m =
      ∑ k ∈ range (n + 1), gen R A M' (n - k + 1) (seqBlock b k (n - k + 1))
        (φ k (seqBlock b 0 k) m) := by
  have h0 : gen R A M' (n + 1 - (n + 1)) = 0 := by rw [Nat.sub_self, gen_zero]
  rw [compMap_seqBlock, sum_range_succ, h0, _root_.zero_apply, LinearMap.zero_apply, add_zero]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [zero_add, multilinearFamily_congr_seqBlock (gen R A M')
    (show n + 1 - k = n - k + 1 by omega) fun _ _ => rfl]

/-- The **map of bar resolutions** induced by a morphism `f` of `A∞` modules, which applies the
components of `f` to the initial parts of a word:
`[m | a₀ | … | aₙ] ↦ ∑_{k ≤ n} [f_{k+1}(m, a₀, …, aₖ₋₁) | aₖ | … | aₙ]`. It is equivariant, since
the coefficient `aₙ` is never an input of `f`. -/
noncomputable def barMap (f : UngradedAInfinityRightModuleHom Mm Mm') :
    UngradedBarCarrier R A M →ₗ[Aᵐᵒᵖ] UngradedBarCarrier R A M' where
  toFun := lift (compMap (gen R A M') f.map)
  map_add' := map_add _
  map_smul' c x := by
    induction c using MulOpposite.rec' with | _ c =>
    suffices h : lift (compMap (gen R A M') f.map) ∘ₗ
          Algebra.lsmul R R (UngradedBarCarrier R A M) (op c) =
        Algebra.lsmul R R (UngradedBarCarrier R A M') (op c) ∘ₗ
          lift (compMap (gen R A M') f.map) from congr($h x)
    refine hom_ext fun n a m => ?_
    obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe]
    rw [op_smul_gen_seqBlock, lift_gen, lift_gen, compMap_gen_seqBlock, compMap_gen_seqBlock,
      Finset.smul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [op_smul_gen_seqBlock, zero_add, show k + (n - k) = n by omega,
      seqBlock_update_of_le (i := 0) (j := k) _ (by omega)]

/-- The induced map on a generator, in every length: both sides vanish on the empty word. -/
@[simp]
theorem barMap_gen (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ) (a : Fin n → A) (m : M) :
    f.barMap (gen R A M n a m) = compMap (gen R A M') f.map n a m := by
  cases n with
  | zero => simp [compMap_apply]
  | succ n => exact lift_gen _ n a m

/-- The induced map of bar resolutions commutes with the differentials. -/
theorem barMap_barDifferential [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (x : UngradedBarCarrier R A M) :
    f.barMap (Mm.barDifferential x) = Mm'.barDifferential (f.barMap x) := by
  suffices h : f.barMap.restrictScalars R ∘ₗ Mm.barDifferential =
      Mm'.barDifferential ∘ₗ f.barMap.restrictScalars R from congr($h x)
  refine hom_ext fun n a m => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, barMap_gen,
    UngradedAInfinityRightModule.barDifferential_gen]
  -- Both sides are the relation of the family `gen ∘ f`, by the Leibniz rule for the relation.
  have h := relation_apply_of_semiconj (Mm := Mm) (Nm := Mm) (Mm' := 0) (Nm' := 0) (gen R A M)
    (compMap (gen R A M') f.map) LinearMap.id (f.barMap.restrictScalars R) (by simp)
    (by simp [UngradedAInfinityRightModule.zero_act]) (fun k a m => (f.barMap_gen k a m).symm)
    (n + 1) a m
  rw [relation_compMap (Mm' := Mm')] at h
  have hf : relation Mm Mm' f.map = 0 := funext f.relation_eq_zero
  rw [hf, compMap_zero_right, zero_add] at h
  refine h.symm.trans ?_
  simp only [compMap_apply, map_sum, LinearMap.id_apply,
    UngradedAInfinityRightModule.barDifferential_gen]

/-- The identity morphism induces the identity of the bar resolution. -/
@[simp]
theorem barMap_id [CharP R 2] :
    (UngradedAInfinityRightModuleHom.id Mm).barMap = LinearMap.id := by
  refine LinearMap.restrictScalars_injective R (hom_ext fun n a m => ?_)
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  simp only [LinearMap.coe_restrictScalars, LinearMap.id_apply]
  rw [barMap_gen, compMap_gen_seqBlock, sum_range_succ', sum_eq_zero fun k _ => by simp, zero_add,
    id_map_zero, Nat.sub_zero]

/-- The map of bar resolutions induced by a composite is the composite of the induced maps. -/
theorem barMap_comp [CharP R 2] (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm') : (g.comp f).barMap = g.barMap ∘ₗ f.barMap := by
  refine LinearMap.restrictScalars_injective R (hom_ext fun n a m => ?_)
  simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply, barMap_gen, comp_map]
  rw [← compMap_assoc]
  simp only [compMap_apply (gen R A M'), compMap_apply (compMap (gen R A M'') g.map), map_sum,
    barMap_gen]

/-- **The section of the bar resolution is natural**: `B f ∘ s = s ∘ f` as morphisms of `A∞`
modules from `M` to `B M'`. -/
theorem barMap_comp_barSection [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (f : UngradedAInfinityRightModuleHom Mm Mm') :
    ((Mm.isUngradedDGRightModule_barDifferential hd).toUngradedAInfinityRightModuleHom
        (Mm'.isUngradedDGRightModule_barDifferential hd) f.barMap f.barMap_barDifferential).comp
          (Mm.barSection hd) =
      (Mm'.barSection hd).comp f := by
  refine UngradedAInfinityRightModuleHom.ext <| funext fun n => MultilinearMap.ext fun a =>
    LinearMap.ext fun m => ?_
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  rw [IsUngradedDGRightModule.toUngradedAInfinityRightModuleHom_comp_map_apply,
    UngradedAInfinityRightModule.barSection_map_apply, snoc_seqBlock, barMap_gen,
    compMap_gen_seqBlock, comp_map, compMap_seqBlock]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [UngradedAInfinityRightModule.barSection_map_apply, snoc_seqBlock, zero_add, zero_add,
    show k + (n - k) = n by omega, seqBlock_update_of_le (i := 0) (j := k) _ (by omega)]

/-! ### The normalized bar resolution -/

variable {S : Type*} {ι : S → A}

/-- A strictly unital morphism sends a degenerate generator to a sum of degenerate ones: a unit
before the coefficient is either an input of a component of the morphism, which then vanishes, or
stays in the word. -/
private theorem barMap_mem_span_degenerate {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) {x : UngradedBarCarrier R A M} (hx : x ∈ degenerate R M ι) :
    f.barMap x ∈ Submodule.span R (degenerate R M' ι) := by
  obtain ⟨n, a, i, s, m, h, rfl⟩ := mem_degenerate_iff.mp hx
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  rw [seqBlock_apply, zero_add, Fin.val_castSucc] at h
  rw [barMap_gen, compMap_gen_seqBlock]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hik : (i : ℕ) < k
  · rw [hf.map_eq_zero (i := ⟨i, hik⟩) (s := s) (by simpa using h), LinearMap.zero_apply, map_zero]
    exact zero_mem _
  · have := i.isLt
    refine Submodule.subset_span (gen_mem_degenerate (i := ⟨i - k, by omega⟩) (s := s) ?_ _)
    rw [seqBlock_apply, Fin.val_castSucc, show k + ((i : ℕ) - k) = i by omega, h]

/-- The map of bar resolutions induced by a strictly unital morphism preserves the degenerate
submodules. -/
theorem barMap_mem_barDegenerate [CharP R 2] {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) {x : UngradedBarCarrier R A M} (hx : x ∈ Mm.barDegenerate ι) :
    f.barMap x ∈ Mm'.barDegenerate ι := by
  rw [UngradedAInfinityRightModule.barDegenerate_def] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain hx | ⟨x, hx, rfl⟩ := hx
    · exact Submodule.span_subset_span R Aᵐᵒᵖ _
        (Submodule.span_mono Set.subset_union_left (barMap_mem_span_degenerate hf hx))
    · rw [barMap_barDifferential]
      refine Submodule.span_subset_span R Aᵐᵒᵖ _ (Submodule.span_mono Set.subset_union_right ?_)
      rw [Submodule.span_image]
      exact Submodule.mem_map_of_mem (barMap_mem_span_degenerate hf hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The **map of normalized bar resolutions** induced by a strictly unital morphism of `A∞`
modules, the map which `TauCeti.UngradedAInfinityRightModuleHom.barMap` induces on the quotients. -/
noncomputable def normalizedBarMap [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hf : f.IsStrictlyUnital ι) : Mm.NormalizedBarCarrier ι →ₗ[Aᵐᵒᵖ] Mm'.NormalizedBarCarrier ι :=
  (Mm.barDegenerate ι).mapQ (Mm'.barDegenerate ι) f.barMap fun _ => barMap_mem_barDegenerate hf

variable [CharP R 2] {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ι)

/-- The induced map on the projection of an element. -/
@[simp]
theorem normalizedBarMap_mk (x : UngradedBarCarrier R A M) :
    f.normalizedBarMap hf (Mm.normalizedBarMk ι x) = Mm'.normalizedBarMk ι (f.barMap x) := by
  rw [UngradedAInfinityRightModule.normalizedBarMk_apply,
    UngradedAInfinityRightModule.normalizedBarMk_apply, normalizedBarMap, Submodule.mapQ_apply]

/-- The induced map of normalized bar resolutions commutes with the differentials. -/
theorem normalizedBarMap_normalizedBarDifferential (hd : IsUngradedDGAlgebra d)
    (z : Mm.NormalizedBarCarrier ι) :
    f.normalizedBarMap hf (Mm.normalizedBarDifferential ι hd z) =
      Mm'.normalizedBarDifferential ι hd (f.normalizedBarMap hf z) := by
  obtain ⟨x, rfl⟩ := Mm.normalizedBarMk_surjective z
  simp [barMap_barDifferential]

/-- The identity morphism induces the identity of the normalized bar resolution. -/
@[simp]
theorem normalizedBarMap_id (h : (UngradedAInfinityRightModuleHom.id Mm).IsStrictlyUnital ι) :
    (UngradedAInfinityRightModuleHom.id Mm).normalizedBarMap h = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := Mm.normalizedBarMk_surjective z
  simp

/-- The map of normalized bar resolutions induced by a composite is the composite of the induced
maps. -/
theorem normalizedBarMap_comp {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    (hg : g.IsStrictlyUnital ι) :
    (g.comp f).normalizedBarMap (hg.comp hf) = g.normalizedBarMap hg ∘ₗ f.normalizedBarMap hf := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := Mm.normalizedBarMk_surjective z
  simp [barMap_comp]

/-- **The section of the normalized bar resolution is natural** for strictly unital morphisms:
`B f ∘ s = s ∘ f` as morphisms of `A∞` modules from `M` to the normalized bar resolution of
`M'`. -/
theorem normalizedBarMap_comp_normalizedBarSection (hd : IsUngradedDGAlgebra d) :
    ((Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd).toUngradedAInfinityRightModuleHom
        (Mm'.isUngradedDGRightModule_normalizedBarDifferential ι hd) (f.normalizedBarMap hf)
          (normalizedBarMap_normalizedBarDifferential hf hd)).comp (Mm.normalizedBarSection ι hd) =
      (Mm'.normalizedBarSection ι hd).comp f := by
  refine UngradedAInfinityRightModuleHom.ext <| funext fun n => MultilinearMap.ext fun a =>
    LinearMap.ext fun m => ?_
  have h := congr(($(f.barMap_comp_barSection hd)).map n a m)
  rw [IsUngradedDGRightModule.toUngradedAInfinityRightModuleHom_comp_map_apply] at h ⊢
  rw [UngradedAInfinityRightModule.normalizedBarSection_map_apply, normalizedBarMap_mk,
    ← UngradedAInfinityRightModule.barSection_map_apply _ hd, h]
  simp only [comp_map_apply, map_sum, UngradedAInfinityRightModule.barSection_map_apply,
    UngradedAInfinityRightModule.normalizedBarSection_map_apply]

end UngradedAInfinityRightModuleHom

end TauCeti
