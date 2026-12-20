/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Reye.RadicalFixing
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Symplectic.Generation

/-!
# The T246 reflection group maps onto the symplectic group `Sp₈(F₂)`

The T246 Coxeter group `W` (`TauCeti.reyeDiagram`) acts on the eight-dimensional symplectic
quotient `V = H / rad(b)` of `H = R / 2R = F₂¹⁰` (`TauCeti.reyeSymplecticAction`), the simple
generator `sᵢ` acting as the symplectic transvection `T_{[eᵢ]}` along the class of the simple root
`eᵢ`. This file proves that this action is onto the isometry group `Sp(V)` of the induced
alternating form `b` (`TauCeti.reyeSymplecticAction_surjective`).

Since the symplectic transvections generate `Sp(V)`
(`LinearMap.BilinForm.IsAlt.eq_top_of_symplecticTransvection_mem`), it suffices that every
transvection `T_v` is the action of an element of `W`
(`TauCeti.symplecticTransvection_mem_range_reyeSymplecticAction`). The vectors `v` with this
property form a set `T` containing the `[eᵢ]` and stable under every `T_t` with `t ∈ T`, because
`g T_v g⁻¹ = T_{g v}`; in particular `t + v ∈ T` whenever `t, v ∈ T` and `b(t, v) = 1`.

To see that `T` is everything we use the permutation model of `V`. The nodes `1, …, 8` of T246
form a chain of type `A₈`, whose classes `[e₁], …, [e₈]` are a basis of `V`. For `a = 0, …, 8` put
`gₐ = ∑_{1 ≤ j ≤ a, j odd} eⱼ + ∑_{a < j ≤ 8, j even} eⱼ`, so that `gₐ₋₁ + gₐ = eₐ`, the sum of all
nine `gₐ` vanishes, and the reflection `s_{a+1}` exchanges `gₐ` and `gₐ₊₁` and fixes the others.
Thus `V` is the quotient of the permutation module `F₂⁹` of the symmetric group `S₉ = W(A₈)` by the
all-ones vector, a subset `S` of `{0, …, 8}` giving the class `g_S = [∑_{a ∈ S} gₐ]`. As the
adjacent transpositions generate `S₉`, the subsets `S` with `g_S ∈ T` are stable under all
permutations, so membership depends only on `|S|`, and `g_S = g_{Sᶜ}`. The remaining two simple
roots supply the missing sizes: `[e₀] = g_{0,1,2,3}` and `[e₉] = g_{8}`. The subsets of size six
follow from `g_{0,1,2,4,5,6} = g_{0,1,2,3} + g_{3,4,5,6}`, with `b(g_{0,1,2,3}, g_{3,4,5,6}) = 1`.

## Main results

* `TauCeti.reyeSymplecticAction_simple`: the simple generator `sᵢ` acts on `V` as the symplectic
  transvection `T_{[eᵢ]}`.
* `TauCeti.symplecticTransvection_mem_range_reyeSymplecticAction`: every symplectic transvection of
  `V` is the action of an element of `W`.
* `TauCeti.reyeSymplecticAction_surjective`: `W` maps onto `Sp(V) ≅ Sp₈(F₂)`.
* `TauCeti.reyeSymplecticQuotientEquiv`: the isomorphism `W / Wbar(2) ≃ Sp(V)`, where `Wbar(2)`
  is the kernel of the action on `V`.

## References

* F. Cossec, I. Dolgachev, *On automorphisms of nodal Enriques surfaces*, Bull. Amer. Math. Soc.
  12 (1985), 247–249, §2 and Proposition 1.
-/

public section

open QuadraticMap
open scoped Pointwise

namespace TauCeti

/-- The polar form induced on `H / rad(b)` is an alternating bilinear form. This is
`QuadraticMap.isAlt_polarQuotientBilin`, stated for `LinearMap.BilinForm.IsAlt` so that the
symplectic transvections `LinearMap.BilinForm.IsAlt.symplecticTransvection` of this form can be
named. -/
theorem isAlt_polarQuotientBilin_reyeQuadratic :
    LinearMap.BilinForm.IsAlt (polarQuotientBilin reyeQuadratic) :=
  isAlt_polarQuotientBilin reyeQuadratic

/-- **The simple generators act on the symplectic quotient as symplectic transvections**: `sᵢ`
acts on `H / rad(b)` as the transvection `T_{[eᵢ]} : y ↦ y + b([eᵢ], y) [eᵢ]` of the induced
alternating form `b`. -/
theorem reyeSymplecticAction_simple (i : Fin 10) :
    reyeSymplecticAction (reyeDiagram.simple i) =
      LinearMap.BilinForm.IsAlt.symplecticTransvection isAlt_polarQuotientBilin_reyeQuadratic
        (Submodule.Quotient.mk (Pi.single i 1)) 1 := by
  refine Subtype.ext <| LinearEquiv.ext fun y ↦ ?_
  induction y using Submodule.Quotient.induction_on with | H x => ?_
  rw [reyeSymplecticAction_simple_apply, LinearMap.BilinForm.IsAlt.symplecticTransvection_apply,
    one_mul, polarQuotientBilin_mk, polarQuotientBilin_mk, polar_comm]

/-! ### The transvections in the image -/

/-- The vectors `v` of `H / rad(b)` whose symplectic transvection `T_v` is the action of an element
of `W`. -/
private def transvectionSet : Set ReyeSymplecticQuotient :=
  {v | LinearMap.BilinForm.IsAlt.symplecticTransvection isAlt_polarQuotientBilin_reyeQuadratic v 1 ∈
    reyeSymplecticAction.range}

private theorem zero_mem_transvectionSet : (0 : ReyeSymplecticQuotient) ∈ transvectionSet := by
  rw [transvectionSet, Set.mem_ofPred_eq,
    LinearMap.BilinForm.IsAlt.symplecticTransvection_zero_left]
  exact one_mem _

private theorem mk_single_mem_transvectionSet (i : Fin 10) :
    Submodule.Quotient.mk (Pi.single i 1) ∈ transvectionSet :=
  ⟨reyeDiagram.simple i, reyeSymplecticAction_simple i⟩

/-- `T` is stable under `T_t` for `t ∈ T`, since `T_t T_v T_t⁻¹ = T_{T_t v}`. -/
private theorem symplecticTransvection_apply_mem_transvectionSet {t v : ReyeSymplecticQuotient}
    (ht : t ∈ transvectionSet) (hv : v ∈ transvectionSet) :
    (LinearMap.BilinForm.IsAlt.symplecticTransvection isAlt_polarQuotientBilin_reyeQuadratic t 1 :
      ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient) v ∈ transvectionSet := by
  rw [transvectionSet, Set.mem_ofPred_eq,
    ← LinearMap.BilinForm.IsAlt.mul_symplecticTransvection_mul_inv]
  exact mul_mem (mul_mem ht hv) (inv_mem ht)

/-- If `t, v ∈ T` and `b(t, v) = 1` then `t + v ∈ T`. -/
private theorem add_mem_transvectionSet {t v : ReyeSymplecticQuotient}
    (ht : t ∈ transvectionSet) (hv : v ∈ transvectionSet)
    (htv : polarQuotientBilin reyeQuadratic t v = 1) : t + v ∈ transvectionSet := by
  have h := symplecticTransvection_apply_mem_transvectionSet ht hv
  rwa [LinearMap.BilinForm.IsAlt.symplecticTransvection_apply, htv, one_mul, one_smul,
    add_comm] at h

/-! ### The permutation model -/

/-- The vector `gₐ = ∑_{1 ≤ j ≤ a, j odd} eⱼ + ∑_{a < j ≤ 8, j even} eⱼ` of `F₂¹⁰`, for
`a = 0, …, 8`. -/
private def modelVector (a : Fin 9) : ReyeReduction := fun j ↦
  if j = 0 ∨ j = 9 then 0 else if (j.val ≤ a.val ↔ j.val % 2 = 1) then 1 else 0

/-- The reflection `s_{i+1}` exchanges `gᵢ` and `gᵢ₊₁` and fixes the other `gₐ`. -/
private theorem modelVector_add_polar_smul (i : Fin 8) (a : Fin 9) :
    modelVector a + polar reyeQuadratic (Pi.single i.succ.castSucc 1) (modelVector a) •
        Pi.single i.succ.castSucc 1 =
      modelVector (Equiv.swap i.castSucc i.succ a) := by
  rw [polar_reyeQuadratic]
  revert i a
  decide

/-- The sum of the nine vectors `gₐ` vanishes. -/
private theorem sum_modelVector : ∑ a, modelVector a = 0 := by
  decide

/-- The class `g_S = [∑_{a ∈ S} gₐ]` of a subset `S` of `{0, …, 8}`. -/
private noncomputable def modelClass (s : Finset (Fin 9)) : ReyeSymplecticQuotient :=
  (LinearMap.ker (polarBilin reyeQuadratic)).mkQ (∑ a ∈ s, modelVector a)

/-- A subset and its complement have the same class, since the sum of all `gₐ` vanishes. -/
private theorem modelClass_compl (s : Finset (Fin 9)) : modelClass sᶜ = modelClass s := by
  have h := Finset.sum_compl_add_sum s modelVector
  rw [sum_modelVector, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self] at h
  rw [modelClass, h, modelClass]

/-- The adjacent transposition `(i, i + 1)` acts on classes as the transvection `T_{[e_{i+1}]}`. -/
private theorem modelClass_swap_smul (i : Fin 8) (s : Finset (Fin 9)) :
    modelClass (Equiv.swap i.castSucc i.succ • s) =
      (LinearMap.BilinForm.IsAlt.symplecticTransvection isAlt_polarQuotientBilin_reyeQuadratic
        (Submodule.Quotient.mk (Pi.single i.succ.castSucc 1)) 1 :
          ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient) (modelClass s) := by
  rw [modelClass, modelClass, Finset.smul_finset_def]
  simp only [Equiv.Perm.smul_def]
  rw [Finset.sum_image fun a _ b _ h ↦ (Equiv.swap i.castSucc i.succ).injective h, map_sum,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply,
    LinearMap.BilinForm.IsAlt.symplecticTransvection_apply, one_mul, polarQuotientBilin_mk,
    ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, modelVector_add_polar_smul]

/-- The subsets whose class lies in `T` are stable under every permutation of `{0, …, 8}`. -/
private theorem modelClass_smul_mem_transvectionSet (σ : Equiv.Perm (Fin 9))
    {s : Finset (Fin 9)} (hs : modelClass s ∈ transvectionSet) :
    modelClass (σ • s) ∈ transvectionSet := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 8 ↦ Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction generalizing s with
  | mem _ hσ =>
    obtain ⟨i, rfl⟩ := hσ
    rw [modelClass_swap_smul]
    exact symplecticTransvection_apply_mem_transvectionSet (mk_single_mem_transvectionSet _) hs
  | one => rwa [one_smul]
  | mul σ τ _ _ hσ hτ => rw [mul_smul]; exact hσ (hτ hs)

/-- Membership of `g_S` in `T` depends only on the size of `S`. -/
private theorem modelClass_mem_transvectionSet_of_card_eq {s t : Finset (Fin 9)}
    (hst : t.card = s.card) (ht : modelClass t ∈ transvectionSet) :
    modelClass s ∈ transvectionSet := by
  obtain ⟨σ, hσ⟩ := (Set.powersetCard.isPretransitive (α := Fin 9) (n := s.card)).exists_smul_eq
    ⟨t, hst⟩ ⟨s, rfl⟩
  have h : σ • t = s := by
    have h := congrArg Subtype.val hσ
    rw [Set.powersetCard.coe_smul] at h
    exact h
  rw [← h]
  exact modelClass_smul_mem_transvectionSet σ ht

/-- Two vectors of `F₂¹⁰` differing by `a u + b z` have the same class. -/
private theorem mk_eq_mk_of_sub_eq {x y : ReyeReduction} (a b : ZMod 2)
    (h : x - y = a • reyeRadicalU + b • reyeRadicalZ) :
    (Submodule.Quotient.mk x : ReyeSymplecticQuotient) = Submodule.Quotient.mk y := by
  rw [Submodule.Quotient.eq, h, ker_polarBilin_reyeQuadratic, Submodule.mem_span_pair]
  exact ⟨a, b, rfl⟩

/-- **Every subset has its class in `T`**: the classes of the subsets of sizes `0`, `1`, `2` and `4`
are `0`, `[e₉]`, `[e₁]` and `[e₀]`, those of size `6` follow by addition, and the others by
complementation. -/
private theorem modelClass_mem_transvectionSet (s : Finset (Fin 9)) :
    modelClass s ∈ transvectionSet := by
  have h0 : modelClass ∅ ∈ transvectionSet := by
    rw [modelClass, Finset.sum_empty, map_zero]
    exact zero_mem_transvectionSet
  have h1 : modelClass {8} ∈ transvectionSet := by
    rw [modelClass, Submodule.mkQ_apply, mk_eq_mk_of_sub_eq (y := Pi.single 9 1) 0 1 (by decide)]
    exact mk_single_mem_transvectionSet 9
  have h2 : modelClass {0, 1} ∈ transvectionSet := by
    rw [modelClass, Submodule.mkQ_apply, mk_eq_mk_of_sub_eq (y := Pi.single 1 1) 0 0 (by decide)]
    exact mk_single_mem_transvectionSet 1
  have h4 : modelClass {0, 1, 2, 3} ∈ transvectionSet := by
    rw [modelClass, Submodule.mkQ_apply, mk_eq_mk_of_sub_eq (y := Pi.single 0 1) 1 1 (by decide)]
    exact mk_single_mem_transvectionSet 0
  have h6 : modelClass {0, 1, 2, 4, 5, 6} ∈ transvectionSet := by
    have h := add_mem_transvectionSet h4
      (modelClass_mem_transvectionSet_of_card_eq (s := {3, 4, 5, 6}) (by decide) h4)
      (by rw [modelClass, modelClass, Submodule.mkQ_apply, Submodule.mkQ_apply,
        polarQuotientBilin_mk, polar_reyeQuadratic]; decide)
    rw [modelClass, modelClass, ← map_add, Submodule.mkQ_apply,
      mk_eq_mk_of_sub_eq (y := ∑ a ∈ {0, 1, 2, 4, 5, 6}, modelVector a) 0 0 (by decide)] at h
    rwa [modelClass, Submodule.mkQ_apply]
  have hsmall {t : Finset (Fin 9)}
      (ht : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 4 ∨ t.card = 6) :
      modelClass t ∈ transvectionSet := by
    rcases ht with ht | ht | ht | ht | ht
    · exact modelClass_mem_transvectionSet_of_card_eq (by rw [ht]; rfl) h0
    · exact modelClass_mem_transvectionSet_of_card_eq (by rw [ht]; rfl) h1
    · exact modelClass_mem_transvectionSet_of_card_eq (by rw [ht]; rfl) h2
    · exact modelClass_mem_transvectionSet_of_card_eq (by rw [ht]; rfl) h4
    · exact modelClass_mem_transvectionSet_of_card_eq (by rw [ht]; rfl) h6
  have hcard : sᶜ.card + s.card = 9 := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  obtain hs | hs : (s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 4 ∨ s.card = 6) ∨
      (sᶜ.card = 0 ∨ sᶜ.card = 1 ∨ sᶜ.card = 2 ∨ sᶜ.card = 4 ∨ sᶜ.card = 6) := by
    omega
  · exact hsmall hs
  · rw [← modelClass_compl]
    exact hsmall hs

/-- Every class of `H / rad(b)` is the class `g_S` of a subset `S`. -/
private theorem exists_modelClass_eq (v : ReyeSymplecticQuotient) : ∃ s, modelClass s = v := by
  -- The classes `g_S` are the values of the linear map `y ↦ [∑ₐ yₐ gₐ]` on `F₂⁹`.
  let L := (LinearMap.ker (polarBilin reyeQuadratic)).mkQ ∘ₗ
    Fintype.linearCombination (ZMod 2) modelVector
  have hL (y : Fin 9 → ZMod 2) : L y = modelClass {a | y a ≠ 0} := by
    simp only [L, LinearMap.comp_apply, Fintype.linearCombination_apply, modelClass,
      Submodule.mkQ_apply, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain h | h : y a = 0 ∨ y a = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (y a)
    all_goals simp [h]
  -- The image of `L` contains every `[eᵢ]`, hence is everything.
  have hsingle (i : Fin 10) : Submodule.Quotient.mk (Pi.single i 1) ∈ LinearMap.range L := by
    obtain ⟨s, hs⟩ : ∃ s : Finset (Fin 9), (Submodule.Quotient.mk (∑ a ∈ s, modelVector a) :
        ReyeSymplecticQuotient) = Submodule.Quotient.mk (Pi.single i 1) := by
      fin_cases i
      · exact ⟨{0, 1, 2, 3}, mk_eq_mk_of_sub_eq 1 1 (by decide)⟩
      · exact ⟨{0, 1}, mk_eq_mk_of_sub_eq 0 0 (by decide)⟩
      · exact ⟨{1, 2}, mk_eq_mk_of_sub_eq 0 0 (by decide)⟩
      · exact ⟨{2, 3}, mk_eq_mk_of_sub_eq 0 0 (by decide)⟩
      · exact ⟨{3, 4}, mk_eq_mk_of_sub_eq 0 0 (by decide)⟩
      · exact ⟨{4, 5}, mk_eq_mk_of_sub_eq 0 0 (by decide)⟩
      · exact ⟨{5, 6}, mk_eq_mk_of_sub_eq 0 0 (by decide)⟩
      · exact ⟨{6, 7}, mk_eq_mk_of_sub_eq 0 0 (by decide)⟩
      · exact ⟨{7, 8}, mk_eq_mk_of_sub_eq 0 0 (by decide)⟩
      · exact ⟨{8}, mk_eq_mk_of_sub_eq 0 1 (by decide)⟩
    refine ⟨fun a ↦ if a ∈ s then 1 else 0, ?_⟩
    have hfilter : ({a | (if a ∈ s then 1 else 0 : ZMod 2) ≠ 0} : Finset (Fin 9)) = s := by
      ext a
      by_cases ha : a ∈ s <;> simp [ha]
    rw [hL, hfilter, ← hs, modelClass, Submodule.mkQ_apply]
  induction v using Submodule.Quotient.induction_on with | H x => ?_
  obtain ⟨y, hy⟩ : Submodule.Quotient.mk x ∈ LinearMap.range L := by
    rw [pi_eq_sum_univ' x, ← Submodule.mkQ_apply, map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul, Submodule.mkQ_apply]
      exact Submodule.smul_mem _ _ (hsingle i)
  exact ⟨_, (hL y).symm.trans hy⟩

/-! ### The image is the symplectic group -/

/-- **Every symplectic transvection of `H / rad(b)` is the action of an element of the T246 Coxeter
group**: for every vector `v` and scalar `r`, the transvection `y ↦ y + r b(v, y) v` of the induced
alternating form `b` lies in the image of `W`. -/
theorem symplecticTransvection_mem_range_reyeSymplecticAction (v : ReyeSymplecticQuotient)
    (r : ZMod 2) :
    LinearMap.BilinForm.IsAlt.symplecticTransvection isAlt_polarQuotientBilin_reyeQuadratic v r ∈
      reyeSymplecticAction.range := by
  obtain rfl | rfl : r = 0 ∨ r = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) r
  · rw [LinearMap.BilinForm.IsAlt.symplecticTransvection_zero_right]
    exact one_mem _
  · obtain ⟨s, rfl⟩ := exists_modelClass_eq v
    exact modelClass_mem_transvectionSet s

/-- **The T246 Coxeter group maps onto the symplectic group `Sp₈(F₂)`**: every isometry of the
nondegenerate alternating form induced by the polar form on `H / rad(b)` is the action of an
element of `W`. -/
theorem reyeSymplecticAction_surjective : Function.Surjective reyeSymplecticAction :=
  MonoidHom.range_eq_top.mp <|
    isAlt_polarQuotientBilin_reyeQuadratic.eq_top_of_symplecticTransvection_mem
      (nondegenerate_polarQuotientBilin reyeQuadratic)
      symplecticTransvection_mem_range_reyeSymplecticAction

/-- **`W / Wbar(2) ≃ Sp(V)`**: the quotient of the T246 Coxeter group by the kernel `Wbar(2)` of its
action on `H / rad(b)` is isomorphic to the symplectic group of the induced alternating form. -/
noncomputable def reyeSymplecticQuotientEquiv :
    reyeDiagram.Group ⧸ reyeSymplecticAction.ker ≃*
      (polarQuotientBilin reyeQuadratic).isometryGroup :=
  QuotientGroup.quotientKerEquivOfSurjective _ reyeSymplecticAction_surjective

/-- The class of `w` in `W / Wbar(2)` corresponds to the action of `w` on `H / rad(b)`. -/
@[simp]
theorem reyeSymplecticQuotientEquiv_mk (w : reyeDiagram.Group) :
    reyeSymplecticQuotientEquiv (w : reyeDiagram.Group ⧸ reyeSymplecticAction.ker) =
      reyeSymplecticAction w :=
  (rfl)

end TauCeti
