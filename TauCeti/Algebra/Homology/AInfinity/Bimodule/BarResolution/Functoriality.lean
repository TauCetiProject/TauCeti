/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.BarResolution.Normalized
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.OfLeft
import TauCeti.Data.Fin.SplitSum

/-!
# Functoriality of the bar resolutions of `A∞` bimodules

Let `f : M → M'` be a morphism of ungraded `A∞` bimodules, left over `(B, dB)` and right over a
differential algebra `(A, dA)`, over a ring of characteristic two. It induces a morphism of the bar
resolutions in the right variable (`TauCeti.UngradedAInfinityBimoduleHom.barMap`), with components

`(Bar f)_{i,1,0}(b₁, …, bᵢ, [m | a₀ | … | aₙ]) =`
`  ∑_{k ≤ n} [f_{i,1,k}(b₁, …, bᵢ, m, a₀, …, aₖ₋₁) | aₖ | … | aₙ]`

and no component with a right input. Its relation is the sum, over the initial parts of a word, of
the relations of `f`. With no left input it is the map of bar resolutions of the underlying right
modules (`TauCeti.UngradedAInfinityRightModuleHom.barMap`,
`TauCeti.UngradedAInfinityBimoduleHom.barMap_map_zero_zero`), but it has higher components in `B`
as soon as `f` does.

When `f` is strictly unital, `Bar f` descends to the normalized bar resolutions
(`TauCeti.UngradedAInfinityBimoduleHom.normalizedBarMap`). There the sections `s : M → Bar M` are
natural: `Bar f ∘ s = s ∘ f`
(`TauCeti.UngradedAInfinityBimoduleHom.normalizedBarMap_comp_normalizedBarSection`).

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom.barMap`: the morphism of bar resolutions induced by a
  morphism of bimodules.
* `TauCeti.UngradedAInfinityBimoduleHom.normalizedBarMap`: the morphism of normalized bar
  resolutions induced by a strictly unital morphism of bimodules.

## Main results

* `TauCeti.UngradedAInfinityBimoduleHom.barMap_id`,
  `TauCeti.UngradedAInfinityBimoduleHom.barMap_comp`,
  `TauCeti.UngradedAInfinityBimoduleHom.normalizedBarMap_id` and
  `TauCeti.UngradedAInfinityBimoduleHom.normalizedBarMap_comp`: functoriality.
* `TauCeti.UngradedAInfinityBimoduleHom.isStrictlyUnital_normalizedBarMap`: the induced morphism is
  strictly unital.
* `TauCeti.UngradedAInfinityBimoduleHom.normalizedBarMap_comp_normalizedBarSection`: the section is
  natural.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (the bar resolution and the `A∞` tensor
  product of type `AA` bimodules).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, [arXiv:math/9910179](https://arxiv.org/abs/math/9910179), Section 4 (the bar
  construction of an `A∞` module).
-/

public section

open Finset MulOpposite

namespace TauCeti

open UngradedAInfinityBimodule UngradedBarCarrier
open UngradedAInfinityRightModuleHom (compMap compMap_apply relation relation_zero_zero_apply
  barMap_gen)

variable {R A B M M' M'' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'} {Mm'' : UngradedAInfinityBimodule dB dA M''}

namespace UngradedAInfinityBimoduleHom

/-! ### The bar resolution -/

/-- The relation of a morphism of bimodules, with its composite terms arranged by the distribution
of the left inputs and its terms in the right inputs as a relation between zero structures. -/
private theorem stasheff_eq (f : UngradedAInfinityBimoduleHom Mm Mm') (i j : ℕ) (b : Fin i → B)
    (a : Fin j → A) (m : M) :
    ∑ p : Fin (i + 1), compMap (fun n => f.map p n fun l => b ⟨l, by omega⟩)
        (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩) j a m +
      ∑ p : Fin (i + 1), compMap (fun n => Mm'.act p n fun l => b ⟨l, by omega⟩)
        (fun n => f.map (i - p) n fun l => b ⟨p + l, by omega⟩) j a m +
      ungradedStasheffDiff (ungradedBimoduleLeftFamily f.map j a) dB i b m +
      ungradedStasheffMul (ungradedBimoduleLeftFamily f.map j a) i b m +
      relation (0 : UngradedAInfinityRightModule dA M) (0 : UngradedAInfinityRightModule dA M')
        (fun n => f.map i n b) j a m = 0 := by
  rw [← ungradedBimoduleComp_eq_sum_compMap, ← ungradedBimoduleComp_eq_sum_compMap,
    relation_zero_zero_apply, ← add_assoc]
  exact f.stasheff i j b a m

/-- The components of the morphism of bar resolutions induced by a morphism of bimodules. -/
private noncomputable def barMapLeft (f : UngradedAInfinityBimoduleHom Mm Mm') (i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M') :=
  MultilinearMap.mk'
    (fun b => (mapFamily fun n => f.map i n b).restrictScalars R)
    (fun b l x y => by
      simp only [MultilinearMap.map_update_add, mapFamily_add, LinearMap.restrictScalars_add])
    (fun b l c x => by
      simp only [MultilinearMap.map_update_smul, mapFamily_smul, LinearMap.restrictScalars_smul])

private theorem barMapLeft_apply (f : UngradedAInfinityBimoduleHom Mm Mm') (i : ℕ) (b : Fin i → B)
    (x : UngradedBarCarrier R A M) :
    f.barMapLeft i b x = mapFamily (fun n => f.map i n b) x :=
  rfl

section Bar

variable [CharP R 2] (hd : IsUngradedDGAlgebra dA)

/-- The composite terms of the components of `Bar f` with the left operations of the bar
resolutions: those induced by the composite terms of `f`, and by the terms of the relation of `f` in
the right inputs. -/
private theorem sum_barMapLeft_barLeftAct_add (f : UngradedAInfinityBimoduleHom Mm Mm') (i : ℕ)
    (b : Fin i → B) (x : UngradedBarCarrier R A M) :
    ∑ p : Fin (i + 1), f.barMapLeft p (fun l => b ⟨l, by omega⟩)
        (Mm.barLeftAct (i - p) (fun l => b ⟨p + l, by omega⟩) x) +
      ∑ p : Fin (i + 1), Mm'.barLeftAct p (fun l => b ⟨l, by omega⟩)
        (f.barMapLeft (i - p) (fun l => b ⟨p + l, by omega⟩) x) =
      ∑ p : Fin (i + 1), mapFamily (compMap (fun n => f.map p n fun l => b ⟨l, by omega⟩)
          (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩)) x +
        ∑ p : Fin (i + 1), mapFamily (compMap (fun n => Mm'.act p n fun l => b ⟨l, by omega⟩)
          (fun n => f.map (i - p) n fun l => b ⟨p + l, by omega⟩)) x +
        mapFamily (relation (0 : UngradedAInfinityRightModule dA M)
          (0 : UngradedAInfinityRightModule dA M') fun n => f.map i n b) x := by
  -- The differential of the zero structure occurs once in each sum, where the operation of the bar
  -- resolution has no left input.
  have h1 : ∑ p : Fin (i + 1), mapFamily (fun n => f.map p n fun l => b ⟨l, by omega⟩)
        (if i - (p : ℕ) = 0 then (0 : UngradedAInfinityRightModule dA M).barDifferential x else 0) =
      mapFamily (fun n => f.map i n b)
        ((0 : UngradedAInfinityRightModule dA M).barDifferential x) := by
    simp only [apply_ite (mapFamily _), map_zero]
    exact sum_ite_sub_val_eq_zero (fun k b' => mapFamily (fun n => f.map k n b')
      ((0 : UngradedAInfinityRightModule dA M).barDifferential x)) i b
  have h2 : ∑ p : Fin (i + 1), (if (p : ℕ) = 0 then
        (0 : UngradedAInfinityRightModule dA M').barDifferential
          (mapFamily (fun n => f.map (i - p) n fun l => b ⟨p + l, by omega⟩) x) else 0) =
      (0 : UngradedAInfinityRightModule dA M').barDifferential
        (mapFamily (fun n => f.map i n b) x) :=
    sum_ite_val_eq_zero (fun k b' => (0 : UngradedAInfinityRightModule dA M').barDifferential
      (mapFamily (fun n => f.map k n b') x)) i b
  rw [← mapFamily_barDifferential_add, ← h1, ← h2]
  simp only [barMapLeft_apply, barLeftAct_eq_mapFamily_add, map_add, sum_add_distrib,
    mapFamily_compMap, LinearMap.comp_apply]
  abel

/-- The components of `Bar f` satisfy the relations of a morphism of left modules. -/
private theorem barMapLeft_stasheff (f : UngradedAInfinityBimoduleHom Mm Mm') (i : ℕ)
    (b : Fin i → B) (x : UngradedBarCarrier R A M) :
    ∑ p : Fin (i + 1), f.barMapLeft p (fun l => b ⟨l, by omega⟩)
        (Mm.barLeftAct (i - p) (fun l => b ⟨p + l, by omega⟩) x) +
      ∑ p : Fin (i + 1), Mm'.barLeftAct p (fun l => b ⟨l, by omega⟩)
        (f.barMapLeft (i - p) (fun l => b ⟨p + l, by omega⟩) x) +
      ungradedStasheffDiff (V := UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M')
        f.barMapLeft dB i b x +
      ungradedStasheffMul (V := UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M')
        f.barMapLeft i b x = 0 := by
  have h := mapFamily_add_ungradedStasheffDiff_add_ungradedStasheffMul
    (fun i _ => f.barMapLeft_apply i) (b := b)
    (Ψ := fun n => ∑ p : Fin (i + 1), compMap (fun n => f.map p n fun l => b ⟨l, by omega⟩)
        (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩) n +
      ∑ p : Fin (i + 1), compMap (fun n => Mm'.act p n fun l => b ⟨l, by omega⟩)
        (fun n => f.map (i - p) n fun l => b ⟨p + l, by omega⟩) n +
      relation (0 : UngradedAInfinityRightModule dA M) (0 : UngradedAInfinityRightModule dA M')
        (fun n => f.map i n b) n)
    (fun k a m => by
      rw [← f.stasheff_eq i k b a m]
      simp only [_root_.add_apply, LinearMap.add_apply, _root_.sum_apply, LinearMap.sum_apply]
      abel) x
  rw [mapFamily_add, mapFamily_add, mapFamily_sum, mapFamily_sum] at h
  simp only [LinearMap.add_apply, LinearMap.sum_apply] at h
  rw [sum_barMapLeft_barLeftAct_add, h]

/-- The **morphism of bar resolutions induced by a morphism `f` of `A∞` bimodules**: its components
apply those of `f` to the initial parts of a word,
`(b₁, …, bᵢ, [m | a₀ | … | aₙ]) ↦ ∑_{k ≤ n} [f_{i,1,k}(b₁, …, bᵢ, m, a₀, …, aₖ₋₁) | aₖ | … | aₙ]`,
and it has no component with a right input. -/
noncomputable def barMap (f : UngradedAInfinityBimoduleHom Mm Mm') :
    UngradedAInfinityBimoduleHom (Mm.barResolution hd) (Mm'.barResolution hd) :=
  ofLeftFamily (Mm.isRightDG_barResolution hd) (Mm'.isRightDG_barResolution hd) f.barMapLeft
    (fun i b c x => by rw [barMapLeft_apply, barMapLeft_apply, map_smul])
    (fun i b x => by
      simp only [barResolution_act_zero_right]
      exact f.barMapLeft_stasheff i b x)

/-- The components of the induced morphism with no right input are the maps of bar resolutions
induced by the components of `f`. -/
@[simp]
theorem barMap_map_zero_right (f : UngradedAInfinityBimoduleHom Mm Mm') (i : ℕ) (b : Fin i → B)
    (a : Fin 0 → A) (x : UngradedBarCarrier R A M) :
    (f.barMap hd).map i 0 b a x = mapFamily (fun n => f.map i n b) x := by
  rw [barMap, ofLeftFamily_map_zero_right, barMapLeft_apply]

/-- The components of the induced morphism with a right input vanish. -/
@[simp]
theorem barMap_map_add_one_right (f : UngradedAInfinityBimoduleHom Mm Mm') (i j : ℕ) :
    (f.barMap hd).map i (j + 1) = 0 :=
  ofLeftFamily_map_add_one_right ..

/-- The component of the induced morphism with no algebra input is the map of bar resolutions
induced by the underlying morphism of right modules. -/
theorem barMap_map_zero_zero (f : UngradedAInfinityBimoduleHom Mm Mm') (b : Fin 0 → B)
    (a : Fin 0 → A) (x : UngradedBarCarrier R A M) :
    (f.barMap hd).map 0 0 b a x = f.toRightModuleHom.barMap x := by
  rw [barMap_map_zero_right, UngradedAInfinityRightModuleHom.barMap_eq_mapFamily,
    Subsingleton.elim b Fin.elim0, funext f.toRightModuleHom_map]

/-- The identity morphism induces the identity of the bar resolution. -/
@[simp]
theorem barMap_id : (UngradedAInfinityBimoduleHom.id Mm).barMap hd = .id (Mm.barResolution hd) := by
  refine ext_of_map_add_one_right (barMap_map_add_one_right hd _)
    (fun i j => id_map_eq_zero (by omega)) fun i b x => ?_
  rw [barMap_map_zero_right]
  cases i with
  | zero =>
    have h : (fun n => (UngradedAInfinityBimoduleHom.id Mm).map 0 n b) =
        (UngradedAInfinityRightModuleHom.id Mm.toRightModule).map := by
      rw [← toRightModuleHom_id]
      exact funext fun n => by rw [toRightModuleHom_map, Subsingleton.elim b Fin.elim0]
    rw [h, ← UngradedAInfinityRightModuleHom.barMap_eq_mapFamily,
      UngradedAInfinityRightModuleHom.barMap_id, LinearMap.id_apply, id_map_zero_zero]
  | succ i =>
    simp only [id_map_add_one, _root_.zero_apply, LinearMap.zero_apply]
    exact congr($(mapFamily_zero) x)

/-- The morphism of bar resolutions induced by a composite is the composite of the induced
morphisms. -/
theorem barMap_comp (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm') :
    (g.comp f).barMap hd = (g.barMap hd).comp (f.barMap hd) := by
  refine ext_of_map_add_one_right (barMap_map_add_one_right hd _)
    (comp_map_add_one_right (g.barMap_map_add_one_right hd) (f.barMap_map_add_one_right hd))
    fun i b x => ?_
  rw [barMap_map_zero_right, comp_map_eq_sum_compMap, mapFamily_sum, LinearMap.sum_apply,
    comp_map_zero_right]
  simp only [barMap_map_zero_right, mapFamily_compMap, LinearMap.comp_apply]

end Bar

/-! ### The normalized bar resolution -/

section Normalized

variable [CharP R 2] {S T : Type*} {ιB : S → B} {ιA : T → A} (hMm : Mm.IsStrictlyUnital ιB ιA)
  (hMm' : Mm'.IsStrictlyUnital ιB ιA) (hMm'' : Mm''.IsStrictlyUnital ιB ιA)
  (hd : IsUngradedDGAlgebra dA)
  {f : UngradedAInfinityBimoduleHom Mm Mm'} (hf : f.IsStrictlyUnital ιB ιA)

include hMm hMm' hd hf in
/-- The components of the morphism induced by a strictly unital morphism send the degenerate
submodule to the degenerate submodule. -/
private theorem normalizedBarMk_barMapLeft_eq_zero (i : ℕ) (b : Fin i → B)
    {x : UngradedBarCarrier R A M} (hx : x ∈ Mm.toRightModule.barDegenerate ιA) :
    Mm'.toRightModule.normalizedBarMk ιA (f.barMapLeft i b x) = 0 := by
  have hdeg {k : ℕ} (b' : Fin k → B) {y : UngradedBarCarrier R A M}
      (hy : y ∈ Submodule.span R (degenerate R M ιA)) :
      Mm'.toRightModule.normalizedBarMk ιA (f.barMapLeft k b' y) = 0 :=
    Mm'.toRightModule.normalizedBarMk_eq_zero_of_mem_span
      (mapFamily_mem_span_degenerate (fun _ _ _ _ h => hf.map_eq_zero_of_right b' h) hy)
  refine Mm.toRightModule.map_eq_zero_of_mem_barDegenerate hd
    (Mm'.toRightModule.normalizedBarMk ιA ∘ₗ f.barMapLeft i b)
    (fun y hy => hdeg b (Submodule.subset_span hy)) (fun y hy => ?_) hx
  -- In the relation of `Bar f` on `y`, every term but this one is degenerate.
  have hy := Submodule.subset_span (R := R) hy
  have h := congrArg (Mm'.toRightModule.normalizedBarMk ιA) (f.barMapLeft_stasheff i b y)
  -- The differential and product terms are those of the zero family, which vanish.
  have h0 (k : ℕ) (_ : k ≠ 0) (b' : Fin k → B) :
      (0 : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B)
        (UngradedBarCarrier R A M →ₗ[R] Mm'.toRightModule.NormalizedBarCarrier ιA)) k b' y =
      Mm'.toRightModule.normalizedBarMk ιA (f.barMapLeft k b' y) := by
    rw [hdeg b' hy]
    rfl
  rw [map_add, map_add, ← ungradedStasheffDiff_apply_eq_map_of_apply_eq_map _ _ _ h0,
    ← ungradedStasheffMul_apply_eq_map_of_apply_eq_map _ _ _ h0,
    add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero _ fun _ _ _ _ => rfl,
    map_zero, map_add, map_sum, map_sum, Fin.sum_univ_castSucc, sum_eq_zero fun p _ => ?_, zero_add,
    sum_eq_zero fun p _ => ?_, add_zero] at h
  · rw [← h, LinearMap.comp_apply,
      ← Mm.barLeftAct_of_eq_zero (Nat.sub_self i) fun l => b ⟨i + l, by omega⟩]
    -- The remaining term of `h` is this one for `p = Fin.last i`, whose value is `i` by definition;
    -- its tuple `fun l => b ⟨l, _⟩` of left inputs is `b` by eta.
    rfl
  · rw [← normalizedBarLeftAct_mk hMm' hd, hdeg _ hy, map_zero]
  · have hp := p.isLt
    refine hdeg _ ?_
    rw [Mm.barLeftAct_of_ne_zero (by rw [Fin.val_castSucc]; omega)]
    exact mapFamily_mem_span_degenerate
      (fun n a l t hl => hMm.act_eq_zero_of_right (by have := l.isLt; simp; omega) _ hl) hy

/-- The components of the morphism of normalized bar resolutions induced by a strictly unital
morphism of bimodules. -/
private noncomputable def normalizedBarMapLeft (i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (Mm.toRightModule.NormalizedBarCarrier ιA →ₗ[R]
        Mm'.toRightModule.NormalizedBarCarrier ιA) :=
  MultilinearMap.mk'
    (fun b => Mm.toRightModule.normalizedBarLift
      (Mm'.toRightModule.normalizedBarMk ιA ∘ₗ f.barMapLeft i b)
        fun _ hx => normalizedBarMk_barMapLeft_eq_zero hMm hMm' hd hf i b hx)
    (fun b l x y => LinearMap.ext fun z => by
      obtain ⟨z, rfl⟩ := Mm.toRightModule.normalizedBarMk_surjective z
      simp)
    (fun b l r x => LinearMap.ext fun z => by
      obtain ⟨z, rfl⟩ := Mm.toRightModule.normalizedBarMk_surjective z
      simp)

private theorem normalizedBarMapLeft_mk (i : ℕ) (b : Fin i → B) (x : UngradedBarCarrier R A M) :
    normalizedBarMapLeft hMm hMm' hd hf i b (Mm.toRightModule.normalizedBarMk ιA x) =
      Mm'.toRightModule.normalizedBarMk ιA (f.barMapLeft i b x) :=
  Mm.toRightModule.normalizedBarLift_mk _ _ x

/-- The **morphism of normalized bar resolutions induced by a strictly unital morphism of `A∞`
bimodules**, which `TauCeti.UngradedAInfinityBimoduleHom.barMap` induces on the quotients. It has no
component with a right input. -/
noncomputable def normalizedBarMap :
    UngradedAInfinityBimoduleHom (normalizedBarResolution hMm hd)
      (normalizedBarResolution hMm' hd) :=
  ofLeftFamily (isRightDG_normalizedBarResolution hMm hd)
    (isRightDG_normalizedBarResolution hMm' hd) (normalizedBarMapLeft hMm hMm' hd hf)
    (fun i b c z => by
      obtain ⟨x, rfl⟩ := Mm.toRightModule.normalizedBarMk_surjective z
      rw [← UngradedAInfinityRightModule.normalizedBarMk_smul, normalizedBarMapLeft_mk,
        normalizedBarMapLeft_mk, barMapLeft_apply, map_smul, ← barMapLeft_apply,
        UngradedAInfinityRightModule.normalizedBarMk_smul])
    (fun i b z => by
      obtain ⟨x, rfl⟩ := Mm.toRightModule.normalizedBarMk_surjective z
      have h := congrArg (Mm'.toRightModule.normalizedBarMk ιA) (f.barMapLeft_stasheff i b x)
      have hL (k : ℕ) (_ : k ≠ 0) (b' : Fin k → B) :=
        normalizedBarMapLeft_mk hMm hMm' hd hf k b' x
      rw [map_zero, map_add, map_add, map_add, map_sum, map_sum,
        ← ungradedStasheffDiff_apply_eq_map_of_apply_eq_map _ _ _ hL,
        ← ungradedStasheffMul_apply_eq_map_of_apply_eq_map _ _ _ hL] at h
      simpa only [normalizedBarResolution_act_zero_right, normalizedBarLeftAct_mk,
        normalizedBarMapLeft_mk] using h)

/-- The components of the induced morphism with no right input, on the projection of an element. -/
@[simp]
theorem normalizedBarMap_map_mk (i : ℕ) (b : Fin i → B) (a : Fin 0 → A)
    (x : UngradedBarCarrier R A M) :
    (normalizedBarMap hMm hMm' hd hf).map i 0 b a (Mm.toRightModule.normalizedBarMk ιA x) =
      Mm'.toRightModule.normalizedBarMk ιA (mapFamily (fun n => f.map i n b) x) := by
  rw [normalizedBarMap, ofLeftFamily_map_zero_right, normalizedBarMapLeft_mk, barMapLeft_apply]

/-- The components of the induced morphism with a right input vanish. -/
@[simp]
theorem normalizedBarMap_map_add_one_right (i j : ℕ) :
    (normalizedBarMap hMm hMm' hd hf).map i (j + 1) = 0 :=
  ofLeftFamily_map_add_one_right ..

/-- The component of the induced morphism with no algebra input is the map of normalized bar
resolutions induced by the underlying morphism of right modules. -/
theorem normalizedBarMap_map_zero_zero
    (b : Fin 0 → B) (a : Fin 0 → A) (z : Mm.toRightModule.NormalizedBarCarrier ιA) :
    (normalizedBarMap hMm hMm' hd hf).map 0 0 b a z =
      f.toRightModuleHom.normalizedBarMap hf.toRightModuleHom z := by
  obtain ⟨x, rfl⟩ := Mm.toRightModule.normalizedBarMk_surjective z
  rw [normalizedBarMap_map_mk, UngradedAInfinityRightModuleHom.normalizedBarMap_mk,
    UngradedAInfinityRightModuleHom.barMap_eq_mapFamily, Subsingleton.elim b Fin.elim0,
    funext f.toRightModuleHom_map]

/-- The morphism of normalized bar resolutions induced by a strictly unital morphism is strictly
unital, for the units of `B` and for any family of elements of `A`. -/
theorem isStrictlyUnital_normalizedBarMap {T' : Type*} (κ : T' → A) :
    (normalizedBarMap hMm hMm' hd hf).IsStrictlyUnital ιB κ :=
  isStrictlyUnital_ofLeftFamily _ _ _ _ fun i b l s hl => LinearMap.ext fun z => by
    obtain ⟨x, rfl⟩ := Mm.toRightModule.normalizedBarMk_surjective z
    rw [normalizedBarMapLeft_mk, barMapLeft_apply,
      show (fun n => f.map i n b) = 0 from funext fun n => MultilinearMap.ext fun a =>
        hf.map_eq_zero_of_left a hl, mapFamily_zero, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]

/-- The identity morphism induces the identity of the normalized bar resolution. -/
@[simp]
theorem normalizedBarMap_id (h : (UngradedAInfinityBimoduleHom.id Mm).IsStrictlyUnital ιB ιA) :
    normalizedBarMap hMm hMm hd h = .id (normalizedBarResolution hMm hd) := by
  refine ext_of_map_add_one_right (normalizedBarMap_map_add_one_right hMm hMm hd h)
    (fun i j => id_map_eq_zero (by omega)) fun i b z => ?_
  obtain ⟨x, rfl⟩ := Mm.toRightModule.normalizedBarMk_surjective z
  rw [normalizedBarMap_map_mk, ← barMap_map_zero_right hd _ i b Fin.elim0, barMap_id]
  cases i with
  | zero => rw [id_map_zero_zero, id_map_zero_zero]
  | succ i => simp only [id_map_add_one, _root_.zero_apply, LinearMap.zero_apply, map_zero]

/-- The morphism of normalized bar resolutions induced by a composite is the composite of the
induced morphisms. -/
theorem normalizedBarMap_comp {g : UngradedAInfinityBimoduleHom Mm' Mm''}
    (hg : g.IsStrictlyUnital ιB ιA) :
    normalizedBarMap hMm hMm'' hd (hg.comp hf) =
      (normalizedBarMap hMm' hMm'' hd hg).comp (normalizedBarMap hMm hMm' hd hf) := by
  refine ext_of_map_add_one_right (normalizedBarMap_map_add_one_right hMm hMm'' hd (hg.comp hf))
    (comp_map_add_one_right (normalizedBarMap_map_add_one_right hMm' hMm'' hd hg)
      (normalizedBarMap_map_add_one_right hMm hMm' hd hf)) fun i b z => ?_
  obtain ⟨x, rfl⟩ := Mm.toRightModule.normalizedBarMk_surjective z
  rw [normalizedBarMap_map_mk, ← barMap_map_zero_right hd _ i b Fin.elim0, barMap_comp,
    comp_map_zero_right, comp_map_zero_right, map_sum]
  simp only [barMap_map_zero_right, normalizedBarMap_map_mk]

/-- **The section of the normalized bar resolution is natural** for strictly unital morphisms of
`A∞` bimodules: `Bar f ∘ s = s ∘ f` as morphisms of bimodules from `M` to the normalized bar
resolution of `M'`. -/
theorem normalizedBarMap_comp_normalizedBarSection :
    (normalizedBarMap hMm hMm' hd hf).comp (normalizedBarSection hMm hd) =
      (normalizedBarSection hMm' hd).comp f := by
  ext i j b a m
  rw [comp_normalizedBarSection_map_apply, normalizedBarSection_comp_map_apply,
    UngradedAInfinityRightModuleHom.compMap_apply_of_map_add_one_eq_zero_left _ _ fun n => by
      rw [normalizedBarMap_map_add_one_right]; rfl,
    UngradedAInfinityRightModule.normalizedBarSection_map_apply, normalizedBarMap_map_mk,
    mapFamily_gen_snoc_one, compMap_apply, map_sum]
  simp only [UngradedAInfinityRightModule.normalizedBarSection_map_apply]

end Normalized

end UngradedAInfinityBimoduleHom

end TauCeti
