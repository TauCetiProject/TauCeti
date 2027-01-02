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

The formula for `B f` makes sense for any family `φ` of components from `M` to `M'`, with no
relation assumed (`TauCeti.UngradedBarCarrier.mapFamily`). In this generality `∂ ∘ B φ + B φ ∘ ∂` is
the map induced by the relation of `φ`, and `B` sends the composite terms of two families to the
composite map. The statements for morphisms are the special case in which the relation vanishes. The
general case is used for the left operations of an `A∞` bimodule, which are not morphisms of right
modules one at a time.

When `f` is strictly unital for a family `ι` of elements of `A`, the map `B f` sends a word with a
unit before its coefficient to a sum of such words, so it descends to the normalized bar resolutions
(`TauCeti.UngradedAInfinityRightModuleHom.normalizedBarMap`), with the same properties.

## Main definitions

* `TauCeti.UngradedBarCarrier.mapFamily`: the map of bar resolutions induced by a family of
  components.
* `TauCeti.UngradedAInfinityRightModuleHom.barMap`: the map of bar resolutions induced by a
  morphism.
* `TauCeti.UngradedAInfinityRightModuleHom.normalizedBarMap`: the map of normalized bar resolutions
  induced by a strictly unital morphism.

## Main results

* `TauCeti.UngradedBarCarrier.mapFamily_add`, `TauCeti.UngradedBarCarrier.mapFamily_sum` and
  `TauCeti.UngradedBarCarrier.mapFamily_smul`: the induced map is linear in the family.
* `TauCeti.UngradedBarCarrier.mapFamily_compMap`,
  `TauCeti.UngradedBarCarrier.mapFamily_barDifferential_add` and
  `TauCeti.UngradedBarCarrier.extend_compMap`: the maps induced by families are compatible with
  composite terms, with relations and with the extension of families to the bar resolution.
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

/-! ### Maps of bar resolutions induced by families of components -/

namespace UngradedBarCarrier

/-- The components of `φ` followed by the generators, on a word with a coefficient. The term in
which `φ` takes the whole word vanishes, there being no word without a coefficient. -/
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

/-- The **map of bar resolutions** induced by a family `φ` of components from `M` to `M'`, not
assumed to satisfy any relation, which applies the components of `φ` to the initial parts of a word:
`[m | a₀ | … | aₙ] ↦ ∑_{k ≤ n} [φ_{k+1}(m, a₀, …, aₖ₋₁) | aₖ | … | aₙ]`. It is equivariant, since
the coefficient `aₙ` is never an input of `φ`. -/
noncomputable def mapFamily
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) :
    UngradedBarCarrier R A M →ₗ[Aᵐᵒᵖ] UngradedBarCarrier R A M' where
  toFun := lift (compMap (gen R A M') φ)
  map_add' := map_add _
  map_smul' c x := by
    induction c using MulOpposite.rec' with | _ c =>
    suffices h : lift (compMap (gen R A M') φ) ∘ₗ
          Algebra.lsmul R R (UngradedBarCarrier R A M) (op c) =
        Algebra.lsmul R R (UngradedBarCarrier R A M') (op c) ∘ₗ
          lift (compMap (gen R A M') φ) from congr($h x)
    refine hom_ext fun n a m => ?_
    obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe]
    rw [op_smul_gen_seqBlock, lift_gen, lift_gen, compMap_gen_seqBlock, compMap_gen_seqBlock,
      Finset.smul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [op_smul_gen_seqBlock, zero_add, show k + (n - k) = n by omega,
      seqBlock_update_of_le (i := 0) (j := k) _ (by omega)]

variable (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))

/-- The induced map on a generator, in every length: both sides vanish on the empty word. -/
@[simp]
theorem mapFamily_gen (n : ℕ) (a : Fin n → A) (m : M) :
    mapFamily φ (gen R A M n a m) = compMap (gen R A M') φ n a m := by
  cases n with
  | zero => simp [compMap_apply]
  | succ n => exact lift_gen _ n a m

/-- The zero family induces the zero map. -/
@[simp]
theorem mapFamily_zero :
    mapFamily (0 : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) =
      0 :=
  LinearMap.restrictScalars_injective R (hom_ext fun n a m => by simp)

/-- The map induced by a sum of families is the sum of the induced maps. -/
@[simp]
theorem mapFamily_add
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) :
    mapFamily (fun n => φ n + ψ n) = mapFamily φ + mapFamily ψ :=
  LinearMap.restrictScalars_injective R
    (hom_ext fun n a m => by simp [compMap_apply, sum_add_distrib])

/-- The map induced by a finite sum of families is the sum of the induced maps. -/
@[simp]
theorem mapFamily_sum {I : Type*} (t : Finset I)
    (ψ : I → (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) :
    mapFamily (fun n => ∑ i ∈ t, ψ i n) = ∑ i ∈ t, mapFamily (ψ i) :=
  LinearMap.restrictScalars_injective R <| hom_ext fun n a m => by
    simp only [LinearMap.coe_restrictScalars, LinearMap.sum_apply, mapFamily_gen, compMap_apply,
      _root_.sum_apply, map_sum]
    exact sum_comm

/-- The map induced by a scalar multiple of a family is the scalar multiple of the induced map. -/
@[simp]
theorem mapFamily_smul (c : R) : mapFamily (fun n => c • φ n) = c • mapFamily φ :=
  LinearMap.restrictScalars_injective R (hom_ext fun n a m => by simp [compMap_apply, smul_sum])

/-- The composite terms of a family `ψ` after `φ` induce the composite of the induced maps. -/
theorem mapFamily_compMap
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] M'')) :
    mapFamily (compMap ψ φ) = mapFamily ψ ∘ₗ mapFamily φ := by
  refine LinearMap.restrictScalars_injective R (hom_ext fun n a m => ?_)
  simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply, mapFamily_gen]
  rw [← compMap_assoc]
  simp only [compMap_apply (gen R A M'), compMap_apply (compMap (gen R A M'') ψ), map_sum,
    mapFamily_gen]

/-- **The boundary of an induced map** is the map induced by the relation: `∂ ∘ B φ + B φ ∘ ∂` is
`B` of the relation of `φ`. So `B φ` is a chain map when `φ` is a morphism. -/
theorem mapFamily_barDifferential_add [CharP R 2] (Mm : UngradedAInfinityRightModule d M)
    (Mm' : UngradedAInfinityRightModule d M') (x : UngradedBarCarrier R A M) :
    mapFamily φ (Mm.barDifferential x) + Mm'.barDifferential (mapFamily φ x) =
      mapFamily (relation Mm Mm' φ) x := by
  suffices h : (mapFamily φ).restrictScalars R ∘ₗ Mm.barDifferential +
      Mm'.barDifferential ∘ₗ (mapFamily φ).restrictScalars R =
        (mapFamily (relation Mm Mm' φ)).restrictScalars R from congr($h x)
  refine hom_ext fun n a m => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    mapFamily_gen, UngradedAInfinityRightModule.barDifferential_gen]
  -- The first term is the relation of the family `gen ∘ φ`, by the Leibniz rule for the relation.
  have h := relation_apply_of_semiconj (Mm := Mm) (Nm := Mm) (Mm' := 0) (Nm' := 0) (gen R A M)
    (compMap (gen R A M') φ) LinearMap.id ((mapFamily φ).restrictScalars R) (by simp)
    (by simp [UngradedAInfinityRightModule.zero_act]) (fun k a m => (mapFamily_gen φ k a m).symm)
    (n + 1) a m
  rw [relation_compMap (Mm' := Mm')] at h
  have h' : Mm'.barDifferential (compMap (gen R A M') φ (n + 1) a m) =
      compMap (relation Mm' 0 (gen R A M')) φ (n + 1) a m := by
    simp only [compMap_apply, map_sum, UngradedAInfinityRightModule.barDifferential_gen]
  rw [h']
  simp only [LinearMap.id_apply, LinearMap.coe_restrictScalars, _root_.add_apply,
    LinearMap.add_apply] at h
  rw [← h, add_assoc, add_self_eq_zero_of_charTwo R, add_zero]

/-- **The extension of composite terms**, `E (ψ ∘ φ) = ψ ∘ E φ + E ψ ∘ B φ`: the component of `φ`
either takes the whole word, or an initial part of it which leaves the coefficient. -/
theorem extend_compMap
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] M'')) (k : ℕ)
    (c : Fin k → A) (x : UngradedBarCarrier R A M) :
    extend (compMap ψ φ) k c x = compMap ψ (extend φ) k c x + extend ψ k c (mapFamily φ x) := by
  suffices h : extend (compMap ψ φ) k c = compMap ψ (extend φ) k c +
      extend ψ k c ∘ₗ (mapFamily φ).restrictScalars R from congr($h x)
  refine hom_ext fun n a m => ?_
  obtain ⟨b, rfl, rfl⟩ := exists_eq_seqBlock_and_eq_seqBlock a c
  have h0 := append_seqBlock b 0 (n + 1) k
  rw [zero_add] at h0
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    mapFamily_gen, extend_gen, compMap_gen_seqBlock, map_sum]
  rw [h0, compMap_seqBlock, compMap_seqBlock, show n + 1 + k + 1 = n + 1 + (k + 1) by omega,
    sum_range_add, add_comm]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have h := append_seqBlock b 0 (n + 1) j
    rw [zero_add] at h
    rw [extend_gen, h, zero_add,
      multilinearFamily_congr_seqBlock ψ (show n + 1 + k - (n + 1 + j) = k - j by omega)
        fun _ _ => rfl]
  · refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have h := append_seqBlock b j (n - j + 1) k
    rw [show j + (n - j + 1) = n + 1 by omega] at h
    rw [h, zero_add, multilinearFamily_congr_seqBlock ψ
      (show n + 1 + k - j = n - j + 1 + k by omega) fun _ _ => rfl]

/-- The induced map on a word with coefficient `1`. Over a ring of characteristic two, this is the
naturality `B φ ∘ s = s ∘ φ` of the section `s` of the bar resolution
(`TauCeti.UngradedAInfinityRightModule.barSection`). -/
theorem mapFamily_gen_snoc_one (n : ℕ) (a : Fin n → A) (m : M) :
    mapFamily φ (gen R A M (n + 1) (Fin.snoc a 1) m) =
      ∑ k : Fin (n + 1), gen R A M' (n - k + 1)
        (Fin.snoc (fun l : Fin (n - k) => a ⟨k + l, by omega⟩) 1)
          (φ k (fun l => a ⟨l, by omega⟩) m) := by
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  rw [snoc_seqBlock, mapFamily_gen, compMap_gen_seqBlock, ← Fin.sum_univ_eq_sum_range
    (fun k => gen R A M' (n - k + 1) (seqBlock (Function.update b (0 + n) 1) k (n - k + 1))
      (φ k (seqBlock (Function.update b (0 + n) 1) 0 k) m))]
  refine sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have h := snoc_seqBlock b k (n - k) 1
  rw [show (k : ℕ) + (n - k) = 0 + n by omega] at h
  rw [← h, seqBlock_update_of_le (i := 0) (j := k) _ (by omega)]
  congr <;> ext l <;> simp

variable {S : Type*} {ι : S → A} {φ}

/-- A family of components vanishing on units sends a degenerate generator to a sum of degenerate
ones: a unit before the coefficient is either an input of a component of the family, which then
vanishes, or stays in the word. -/
theorem mapFamily_mem_span_degenerate
    (hφ : ∀ n (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → φ n a = 0)
    {x : UngradedBarCarrier R A M} (hx : x ∈ Submodule.span R (degenerate R M ι)) :
    mapFamily φ x ∈ Submodule.span R (degenerate R M' ι) := by
  suffices h : Submodule.span R (degenerate R M ι) ≤
      (Submodule.span R (degenerate R M' ι)).comap ((mapFamily φ).restrictScalars R) from h hx
  refine Submodule.span_le.mpr fun x hx => ?_
  obtain ⟨n, a, i, s, m, h, rfl⟩ := mem_degenerate_iff.mp hx
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  rw [seqBlock_apply, zero_add, Fin.val_castSucc] at h
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars, mapFamily_gen,
    compMap_gen_seqBlock]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hik : (i : ℕ) < k
  · rw [hφ k _ ⟨i, hik⟩ s (by simpa using h), LinearMap.zero_apply, map_zero]
    exact zero_mem _
  · have := i.isLt
    refine Submodule.subset_span (gen_mem_degenerate (i := ⟨i - k, by omega⟩) (s := s) ?_ _)
    rw [seqBlock_apply, Fin.val_castSucc, show k + ((i : ℕ) - k) = i by omega, h]

end UngradedBarCarrier

namespace UngradedAInfinityRightModule

variable (Mm) in
/-- The differential of the bar resolution is the map induced by the operations of the module, plus
the differential of the bar resolution of the zero structure. -/
theorem barDifferential_eq_mapFamily_add (x : UngradedBarCarrier R A M) :
    Mm.barDifferential x = mapFamily Mm.act x +
      (0 : UngradedAInfinityRightModule d M).barDifferential x := by
  suffices h : Mm.barDifferential = (mapFamily Mm.act).restrictScalars R +
      (0 : UngradedAInfinityRightModule d M).barDifferential from congr($h x)
  refine hom_ext fun n a m => ?_
  rw [LinearMap.add_apply, LinearMap.coe_restrictScalars, Mm.barDifferential_gen,
    barDifferential_gen, mapFamily_gen, relation_eq_compMap_add Mm 0]
  simp [zero_act]

end UngradedAInfinityRightModule

namespace UngradedAInfinityRightModuleHom

/-! ### The bar resolution -/

/-- The **map of bar resolutions** induced by a morphism `f` of `A∞` modules, which applies the
components of `f` to the initial parts of a word:
`[m | a₀ | … | aₙ] ↦ ∑_{k ≤ n} [f_{k+1}(m, a₀, …, aₖ₋₁) | aₖ | … | aₙ]`. -/
noncomputable def barMap (f : UngradedAInfinityRightModuleHom Mm Mm') :
    UngradedBarCarrier R A M →ₗ[Aᵐᵒᵖ] UngradedBarCarrier R A M' :=
  mapFamily f.map

/-- The map of bar resolutions induced by a morphism is the map induced by its components, so the
lemmas about `TauCeti.UngradedBarCarrier.mapFamily` apply to it. -/
theorem barMap_eq_mapFamily (f : UngradedAInfinityRightModuleHom Mm Mm') :
    f.barMap = mapFamily f.map :=
  (rfl)

/-- The induced map on a generator, in every length: both sides vanish on the empty word. -/
@[simp]
theorem barMap_gen (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ) (a : Fin n → A) (m : M) :
    f.barMap (gen R A M n a m) = compMap (gen R A M') f.map n a m :=
  mapFamily_gen f.map n a m

/-- The induced map of bar resolutions commutes with the differentials. -/
theorem barMap_barDifferential [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (x : UngradedBarCarrier R A M) :
    f.barMap (Mm.barDifferential x) = Mm'.barDifferential (f.barMap x) := by
  have h := mapFamily_barDifferential_add f.map Mm Mm' x
  have hf : relation Mm Mm' f.map = 0 := funext f.relation_eq_zero
  rwa [hf, mapFamily_zero, LinearMap.zero_apply, add_eq_zero_iff_eq_of_charTwo R] at h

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
  rw [barMap_eq_mapFamily, comp_map, mapFamily_compMap, barMap_eq_mapFamily, barMap_eq_mapFamily]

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
  rw [IsUngradedDGRightModule.toUngradedAInfinityRightModuleHom_comp_map_apply,
    UngradedAInfinityRightModule.barSection_map_apply, barMap_eq_mapFamily, mapFamily_gen_snoc_one,
    comp_map_apply]
  simp only [UngradedAInfinityRightModule.barSection_map_apply]

/-! ### The normalized bar resolution -/

variable {S : Type*} {ι : S → A}

/-- A strictly unital morphism sends a degenerate generator to a sum of degenerate ones. -/
private theorem barMap_mem_span_degenerate {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) {x : UngradedBarCarrier R A M} (hx : x ∈ degenerate R M ι) :
    f.barMap x ∈ Submodule.span R (degenerate R M' ι) :=
  mapFamily_mem_span_degenerate (fun _ _ _ _ h => hf.map_eq_zero h) (Submodule.subset_span hx)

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
