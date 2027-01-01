/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import TauCeti.CategoryTheory.Exact.BaseChange
import TauCeti.CategoryTheory.Exact.YonedaExt.LongExact

/-!
# Universal extensions and iterated extensions for directed families

In an `R`-linear exact category with a zero object and binary biproducts, if `Ext¹_E(X, N)` is
finitely generated over `R`, then `N` admits a universal extension from above by a finite direct
sum of copies of `X`: a conflation `N ⟶ Y ⟶ Xⁿ` whose connecting map `Hom(X, Xⁿ) → Ext¹_E(X, N)`
is surjective. Dually, finite generation of `Ext¹_E(N, X)` yields a universal extension from below.

For a finite family `Θ : I → C` indexed by a preorder with `Ext¹_E(Θ i, Θ j) = 0` whenever
`¬ i < j`, iterating universal extensions over a finite downward-closed subset `s` (more generally
any finite subset `s` with no strict arrow from `sᶜ` into `s`) kills all first extensions from
`Θ` while producing a cokernel filtered by `{Θ i | i ∈ s}`. The dual iteration produces an
extension from below killing all first extensions into `Θ`.

## Main results

* `TauCeti.ExactStructure.exists_universalExtension_above`: universal extension from above.
* `TauCeti.ExactStructure.exists_universalExtension_below`: universal extension from below.
* `TauCeti.ExactStructure.exists_extension_ext1_right_eq_zero_of_directed`: iterated extension from
  above killing `Ext¹_E(Θ j, -)` (Ringel, Lemma 4).
* `TauCeti.ExactStructure.exists_extension_ext1_left_eq_zero_of_directed`: dual iterated extension
  from below killing `Ext¹_E(-, Θ j)`.

## References

* C. M. Ringel, *The category of modules with good filtrations over a quasi-hereditary algebra has
  almost split sequences*, Mathematische Zeitschrift **208** (1991), 209–223, Lemmas 3–4.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits ZeroObject

universe r v u w

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

/-! ### Vanishing of `Ext¹` along finite flags -/

/-- If `Ext¹_E(Z, -)` vanishes on a class `P`, it vanishes on every object with a finite
`P`-flag. -/
theorem hasFiniteFlag.ext1_right_eq_zero {P : ObjectProperty C} {Z Q : C}
    (hQ : E.hasFiniteFlag P Q) (hP : ∀ ⦃Y : C⦄, P Y → ∀ ξ : E.Ext1 Z Y, ξ = 0)
    (ξ : E.Ext1 Z Q) : ξ = 0 := by
  refine hQ.induction_on (motive := fun Q ↦ ∀ ξ : E.Ext1 Z Q, ξ = 0) ?_ ?_ ξ
  · intro X hX ξ
    have h0 : 𝟙 X = 0 := hX.eq_of_src _ _
    rw [← ξ.pushout_id, h0, Ext1.pushout_zero]
  · intro S hS ih h₃ ξ
    let e : E.Extension _ _ := ⟨_, _, _, _, hS⟩
    have hg : ξ.pushout e.g = 0 := hP h₃ _
    obtain ⟨η, rfl⟩ := (Ext1.pushout_g_eq_zero_iff e ξ).mp hg
    rw [ih η, Ext1.zero_pushout]

/-- If `Ext¹_E(-, Z)` vanishes on a class `P`, it vanishes on every object with a finite
`P`-flag. -/
theorem hasFiniteFlag.ext1_left_eq_zero {P : ObjectProperty C} {Q Z : C}
    (hQ : E.hasFiniteFlag P Q) (hP : ∀ ⦃Y : C⦄, P Y → ∀ ξ : E.Ext1 Y Z, ξ = 0)
    (ξ : E.Ext1 Q Z) : ξ = 0 := by
  refine hQ.induction_on (motive := fun Q ↦ ∀ ξ : E.Ext1 Q Z, ξ = 0) ?_ ?_ ξ
  · intro X hX ξ
    have h0 : 𝟙 X = 0 := hX.eq_of_src _ _
    rw [← ξ.pullback_id, h0, Ext1.pullback_zero]
  · intro S hS ih h₃ ξ
    let e : E.Extension _ _ := ⟨_, _, _, _, hS⟩
    have hf : ξ.pullback e.f = 0 := ih _
    obtain ⟨η, rfl⟩ := (Ext1.pullback_f_eq_zero_iff e ξ).mp hf
    rw [hP h₃ η, Ext1.zero_pullback]

/-! ### Universal extensions -/

section Universal

variable (R : Type r) [Semiring R] [Linear R C]

/-- A biproduct of `n + 1` copies of `X` splits off its first summand. -/
private noncomputable def biproductConstSuccIso [HasFiniteBiproducts C] (X : C) (n : ℕ) :
    (⨁ fun _ : Fin (n + 1) ↦ X) ≅ X ⊞ ⨁ fun _ : Fin n ↦ X :=
  biproduct.whiskerEquiv (g := fun _ : Option (Fin n) ↦ X) (finSuccEquiv n) (fun _ ↦ Iso.refl X) ≪≫
    biproductOptionIso fun _ ↦ X

private theorem hasFiniteFlag_singleton_biproduct_const [HasFiniteBiproducts C] (X : C) (n : ℕ) :
    E.hasFiniteFlag (ObjectProperty.singleton X) (⨁ fun _ : Fin n ↦ X) :=
  (E.hasFiniteFlag _).prop_of_isColimit_cofan (biproduct.isColimit _)
    fun _ ↦ E.le_hasFiniteFlag _ _ ((ObjectProperty.singleton_iff X X).mpr rfl)

private theorem exists_extension_pullback_covers [HasFiniteBiproducts C] (X N : C)
    (L : List (E.Ext1 X N)) :
    ∃ (n : ℕ) (e : E.Extension (⨁ fun _ : Fin n ↦ X) N),
      ∀ ξ ∈ L, ∃ u : X ⟶ ⨁ fun _ : Fin n ↦ X, (Ext1.mk e).pullback u = ξ := by
  induction L with
  | nil => exact ⟨0, Extension.trivial E _ N, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons ξ L ih =>
    obtain ⟨n, e, hL⟩ := ih
    induction ξ using Ext1.induction with
    | h eξ =>
      let φ := biproductConstSuccIso X n
      refine ⟨n + 1, ((eξ.biprod e).pushout (Limits.biprod.desc (𝟙 N) (𝟙 N))).pullback φ.hom, ?_⟩
      -- It suffices to realise a class by a map into `X ⊞ ⨁ X`.
      suffices h : ∀ η ∈ Ext1.mk eξ :: L, ∃ u : X ⟶ X ⊞ ⨁ fun _ : Fin n ↦ X,
          (((Ext1.mk eξ).biprod (Ext1.mk e)).pushout
            (Limits.biprod.desc (𝟙 N) (𝟙 N))).pullback u = η by
        intro η hη
        obtain ⟨u, hu⟩ := h η hη
        refine ⟨u ≫ φ.inv, ?_⟩
        rw [← Ext1.pullback_mk, ← Ext1.pushout_mk, ← Ext1.biprod_mk, Ext1.pullback_pullback,
          Category.assoc, φ.inv_hom_id, Category.comp_id, hu]
      intro η hη
      rcases List.mem_cons.mp hη with rfl | hmem
      · refine ⟨Limits.biprod.inl, ?_⟩
        rw [Ext1.pushout_pullback, Ext1.biprod_pullback_inl, Ext1.pushout_pushout,
          Limits.biprod.inl_desc, Ext1.pushout_id]
      · obtain ⟨u, hu⟩ := hL η hmem
        refine ⟨u ≫ Limits.biprod.inr, ?_⟩
        rw [Ext1.pushout_pullback, ← Ext1.pullback_pullback, Ext1.biprod_pullback_inr,
          ← Ext1.pushout_pullback, Ext1.pushout_pushout, Limits.biprod.inr_desc, Ext1.pushout_id,
          hu]

private theorem exists_extension_pushout_covers [HasFiniteBiproducts C] (N X : C)
    (L : List (E.Ext1 N X)) :
    ∃ (n : ℕ) (e : E.Extension N (⨁ fun _ : Fin n ↦ X)),
      ∀ ξ ∈ L, ∃ v : (⨁ fun _ : Fin n ↦ X) ⟶ X, (Ext1.mk e).pushout v = ξ := by
  induction L with
  | nil => exact ⟨0, Extension.trivial E N _, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons ξ L ih =>
    obtain ⟨n, e, hL⟩ := ih
    induction ξ using Ext1.induction with
    | h eξ =>
      let φ := biproductConstSuccIso X n
      refine ⟨n + 1, ((eξ.biprod e).pullback (Limits.biprod.lift (𝟙 N) (𝟙 N))).pushout φ.inv, ?_⟩
      -- It suffices to realise a class by a map out of `X ⊞ ⨁ X`.
      suffices h : ∀ η ∈ Ext1.mk eξ :: L, ∃ v : (X ⊞ ⨁ fun _ : Fin n ↦ X) ⟶ X,
          (((Ext1.mk eξ).biprod (Ext1.mk e)).pullback
            (Limits.biprod.lift (𝟙 N) (𝟙 N))).pushout v = η by
        intro η hη
        obtain ⟨v, hv⟩ := h η hη
        refine ⟨φ.hom ≫ v, ?_⟩
        rw [← Ext1.pushout_mk, ← Ext1.pullback_mk, ← Ext1.biprod_mk, Ext1.pushout_pushout,
          φ.inv_hom_id_assoc, hv]
      intro η hη
      rcases List.mem_cons.mp hη with rfl | hmem
      · refine ⟨Limits.biprod.fst, ?_⟩
        rw [← Ext1.pushout_pullback, Ext1.biprod_pushout_fst, Ext1.pullback_pullback,
          Limits.biprod.lift_fst, Ext1.pullback_id]
      · obtain ⟨v, hv⟩ := hL η hmem
        refine ⟨Limits.biprod.snd ≫ v, ?_⟩
        rw [← Ext1.pushout_pullback, ← Ext1.pushout_pushout, Ext1.biprod_pushout_snd,
          Ext1.pushout_pullback, Ext1.pullback_pullback, Limits.biprod.lift_snd, Ext1.pullback_id,
          hv]

/-- **Universal extension from above.** If `Ext¹_E(X, N)` is finitely generated over `R`, there is a
conflation `N ⟶ Y ⟶ Xⁿ`, with `Xⁿ` a finite biproduct of copies of `X`, whose connecting map
`u ↦ u^* [e]` is surjective onto `Ext¹_E(X, N)`. -/
theorem exists_universalExtension_above [HasFiniteBiproducts C] (X N : C)
    [Module.Finite R (E.Ext1 X N)] :
    ∃ (n : ℕ) (e : E.Extension (⨁ fun _ : Fin n ↦ X) N),
      ∀ η : E.Ext1 X N, ∃ u : X ⟶ ⨁ fun _ : Fin n ↦ X, (Ext1.mk e).pullback u = η := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := E.Ext1 X N)
  obtain ⟨n, e, hcov⟩ := exists_extension_pullback_covers X N S.toList
  let δ : (X ⟶ ⨁ fun _ : Fin n ↦ X) →ₗ[R] E.Ext1 X N :=
    { toFun := fun u ↦ (Ext1.mk e).pullback u
      map_add' := fun u₁ u₂ ↦ Ext1.pullback_add _ u₁ u₂
      map_smul' := fun r u ↦ Ext1.pullback_smul r _ u }
  have htop : LinearMap.range δ = ⊤ := by
    rw [eq_top_iff, ← hS, Submodule.span_le]
    intro ξ hξ
    exact hcov ξ (Finset.mem_toList.mpr hξ)
  exact ⟨n, e, fun η ↦ by
    have : η ∈ LinearMap.range δ := htop.symm ▸ Submodule.mem_top
    exact this⟩

/-- **Universal extension from below.** If `Ext¹_E(N, X)` is finitely generated over `R`, there is a
conflation `Xⁿ ⟶ Y ⟶ N`, with `Xⁿ` a finite biproduct of copies of `X`, whose connecting map
`v ↦ v_* [e]` is surjective onto `Ext¹_E(N, X)`. -/
theorem exists_universalExtension_below [HasFiniteBiproducts C] (N X : C)
    [Module.Finite R (E.Ext1 N X)] :
    ∃ (n : ℕ) (e : E.Extension N (⨁ fun _ : Fin n ↦ X)),
      ∀ η : E.Ext1 N X, ∃ v : (⨁ fun _ : Fin n ↦ X) ⟶ X, (Ext1.mk e).pushout v = η := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := E.Ext1 N X)
  obtain ⟨n, e, hcov⟩ := exists_extension_pushout_covers N X S.toList
  let δ : ((⨁ fun _ : Fin n ↦ X) ⟶ X) →ₗ[R] E.Ext1 N X :=
    { toFun := fun v ↦ (Ext1.mk e).pushout v
      map_add' := fun v₁ v₂ ↦ Ext1.pushout_add _ v₁ v₂
      map_smul' := fun r v ↦ Ext1.pushout_smul r _ v }
  have htop : LinearMap.range δ = ⊤ := by
    rw [eq_top_iff, ← hS, Submodule.span_le]
    intro ξ hξ
    exact hcov ξ (Finset.mem_toList.mpr hξ)
  exact ⟨n, e, fun η ↦ by
    have : η ∈ LinearMap.range δ := htop.symm ▸ Submodule.mem_top
    exact this⟩

/-! ### Ringel's iterated extensions for directed families -/

private theorem ext1_right_eq_zero_of_step {X N Q : C} (e : E.Extension Q N)
    (hQ : E.hasFiniteFlag (ObjectProperty.singleton X) Q)
    (hsurj : ∀ η : E.Ext1 X N, ∃ u : X ⟶ Q, (Ext1.mk e).pullback u = η)
    (hself : ∀ ξ : E.Ext1 X X, ξ = 0) :
    (∀ ξ : E.Ext1 X e.obj, ξ = 0) ∧
    ∀ Z : C, (∀ ξ : E.Ext1 Z N, ξ = 0) → (∀ ξ : E.Ext1 Z X, ξ = 0) →
      ∀ ξ : E.Ext1 Z e.obj, ξ = 0 := by
  constructor
  · intro ξ
    have hq : ξ.pushout e.g = 0 := hQ.ext1_right_eq_zero (fun _ hY ↦ by
      obtain rfl := (ObjectProperty.singleton_iff X _).mp hY; exact hself) _
    obtain ⟨η, rfl⟩ := (Ext1.pushout_g_eq_zero_iff e ξ).mp hq
    obtain ⟨u, rfl⟩ := hsurj η
    exact (Ext1.pushout_f_eq_zero_iff e _).mpr ⟨u, rfl⟩
  · intro Z hZN hZX ξ
    have hq : ξ.pushout e.g = 0 := hQ.ext1_right_eq_zero (fun _ hY ↦ by
      obtain rfl := (ObjectProperty.singleton_iff X _).mp hY; exact hZX) _
    obtain ⟨η, rfl⟩ := (Ext1.pushout_g_eq_zero_iff e ξ).mp hq
    rw [hZN η, Ext1.zero_pushout]

private theorem ext1_left_eq_zero_of_step {N X Q : C} (e : E.Extension N Q)
    (hQ : E.hasFiniteFlag (ObjectProperty.singleton X) Q)
    (hsurj : ∀ η : E.Ext1 N X, ∃ v : Q ⟶ X, (Ext1.mk e).pushout v = η)
    (hself : ∀ ξ : E.Ext1 X X, ξ = 0) :
    (∀ ξ : E.Ext1 e.obj X, ξ = 0) ∧
    ∀ Z : C, (∀ ξ : E.Ext1 N Z, ξ = 0) → (∀ ξ : E.Ext1 X Z, ξ = 0) →
      ∀ ξ : E.Ext1 e.obj Z, ξ = 0 := by
  constructor
  · intro ξ
    have hf : ξ.pullback e.f = 0 := hQ.ext1_left_eq_zero (fun _ hY ↦ by
      obtain rfl := (ObjectProperty.singleton_iff X _).mp hY; exact hself) _
    obtain ⟨η, rfl⟩ := (Ext1.pullback_f_eq_zero_iff e ξ).mp hf
    obtain ⟨v, rfl⟩ := hsurj η
    exact (Ext1.pullback_g_eq_zero_iff e _).mpr ⟨v, rfl⟩
  · intro Z hNZ hXZ ξ
    have hf : ξ.pullback e.f = 0 := hQ.ext1_left_eq_zero (fun _ hY ↦ by
      obtain rfl := (ObjectProperty.singleton_iff X _).mp hY; exact hXZ) _
    obtain ⟨η, rfl⟩ := (Ext1.pullback_f_eq_zero_iff e ξ).mp hf
    rw [hNZ η, Ext1.zero_pullback]

private theorem ext1_trivial_right_eq_zero {Z N : C}
    (h : ∀ ξ : E.Ext1 Z N, ξ = 0) (ξ : E.Ext1 Z (Extension.trivial E 0 N).obj) : ξ = 0 := by
  have eiso : N ≅ (Extension.trivial E 0 N).obj :=
    { hom := Limits.biprod.inl
      inv := Limits.biprod.fst
      hom_inv_id := Limits.biprod.inl_fst
      inv_hom_id := Limits.biprod.hom_ext' _ _ (by simp) ((isZero_zero C).eq_of_src _ _) }
  simpa [Ext1.pushout_pushout] using congrArg (·.pushout eiso.hom) (h (ξ.pushout eiso.inv))

private theorem ext1_trivial_left_eq_zero {N Z : C}
    (h : ∀ ξ : E.Ext1 N Z, ξ = 0) (ξ : E.Ext1 (Extension.trivial E N 0).obj Z) : ξ = 0 := by
  have eiso : N ≅ (Extension.trivial E N 0).obj :=
    { hom := Limits.biprod.inr
      inv := Limits.biprod.snd
      hom_inv_id := Limits.biprod.inr_snd
      inv_hom_id := Limits.biprod.hom_ext' _ _ ((isZero_zero C).eq_of_src _ _) (by simp) }
  simpa [Ext1.pullback_pullback] using congrArg (·.pullback eiso.inv) (h (ξ.pullback eiso.hom))

/-- **Iterated universal extension from above** (Ringel, Lemma 4). Given a directed family `Θ`
indexed by a preorder and a finite set `s` receiving no strict arrows from outside `s`, every
object `N` already right-orthogonal to `Θ` outside `s` embeds in an extension `N ⟶ Y ⟶ X` with
`X` filtered by `{Θ i | i ∈ s}` and `Y` right-orthogonal to all of `Θ`. -/
theorem exists_extension_ext1_right_eq_zero_of_directed {I : Type w} [Preorder I]
    (Θ : I → C) (hdir : ∀ i j, ¬ i < j → ∀ ξ : E.Ext1 (Θ i) (Θ j), ξ = 0)
    (s : Finset I) (hs : ∀ a ∈ s, ∀ b ∉ s, ¬ b < a)
    (hfin : ∀ i ∈ s, ∀ M : C, Module.Finite R (E.Ext1 (Θ i) M))
    (N : C) (hN : ∀ j ∉ s, ∀ ξ : E.Ext1 (Θ j) N, ξ = 0) :
    ∃ (X : C) (e : E.Extension X N),
      E.hasFiniteFlag (ObjectProperty.ofObjOn Θ (s : Set I)) X ∧
      ∀ j : I, ∀ ξ : E.Ext1 (Θ j) e.obj, ξ = 0 := by
  classical
  induction hcard : s.card generalizing s N with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp hcard
    exact ⟨0, Extension.trivial E 0 N, (E.hasFiniteFlag _).prop_of_isZero (isZero_zero C),
      fun j ↦ ext1_trivial_right_eq_zero (hN j (Finset.notMem_empty j))⟩
  | succ k ih =>
    obtain ⟨t, ht, hmax⟩ := s.exists_maximal (Finset.card_pos.mp (hcard ▸ Nat.succ_pos k))
    have : Module.Finite R (E.Ext1 (Θ t) N) := hfin t ht N
    have := hasFiniteBiproducts_of_hasBinaryBiproducts (C := C)
    obtain ⟨n, e₁, hsurj⟩ := exists_universalExtension_above (E := E) R (Θ t) N
    have hQ := hasFiniteFlag_singleton_biproduct_const (E := E) (Θ t) n
    obtain ⟨hself_t, hother⟩ :=
      ext1_right_eq_zero_of_step e₁ hQ hsurj (hdir t t (lt_irrefl t))
    have hs' : ∀ a ∈ s.erase t, ∀ b ∉ s.erase t, ¬ b < a := fun a ha b hb ↦ by
      rcases Finset.mem_erase.mp ha with ⟨_, has⟩
      by_cases hbt : b = t
      · subst hbt; exact fun hta ↦ hta.not_ge (hmax has hta.le)
      · exact hs a has b fun hbs ↦ hb (Finset.mem_erase.mpr ⟨hbt, hbs⟩)
    have hN' : ∀ j ∉ s.erase t, ∀ ξ : E.Ext1 (Θ j) e₁.obj, ξ = 0 := fun j hj ↦ by
      by_cases hjt : j = t
      · subst hjt; exact hself_t
      · have hjs : j ∉ s := fun h ↦ hj (Finset.mem_erase.mpr ⟨hjt, h⟩)
        exact hother (Θ j) (hN j hjs) (hdir j t (hs t ht j hjs))
    obtain ⟨X', e₂, hX', hY⟩ := ih (s.erase t) hs'
      (fun i hi ↦ hfin i (Finset.mem_of_mem_erase hi)) e₁.obj hN'
      (by rw [Finset.card_erase_of_mem ht, hcard]; simp)
    obtain ⟨X, c, _, _, hc, _, he, hXseq, -, -⟩ :=
      E.exists_conflation_comp e₁.conflation e₂.conflation
    have hQ' : E.hasFiniteFlag (ObjectProperty.ofObjOn Θ (s : Set I))
        (⨁ fun _ : Fin n ↦ Θ t) :=
      E.hasFiniteFlag_monotone (fun Z hZ ↦ by
        obtain rfl := (ObjectProperty.singleton_iff _ _).mp hZ
        exact ObjectProperty.ofObjOn_apply Θ ht) _ hQ
    have hX'' : E.hasFiniteFlag (ObjectProperty.ofObjOn Θ (s : Set I)) X' :=
      E.hasFiniteFlag_monotone
        (ObjectProperty.ofObjOn_monotone Θ (Finset.coe_subset.mpr (Finset.erase_subset t s)))
        X' hX'
    exact ⟨X, ⟨e₂.obj, e₁.f ≫ e₂.f, c, hc, he⟩,
      (E.isExtensionClosed_hasFiniteFlag _).prop_X₂ hXseq hQ' hX'', hY⟩

/-- **Iterated universal extension from below** (dual of Ringel, Lemma 4). Given a directed family
`Θ` indexed by a preorder and a finite set `s` emitting no strict arrows to outside `s`, every
object `N` already left-orthogonal to `Θ` outside `s` is a quotient in an extension `X ⟶ Y ⟶ N`
with `X` filtered by `{Θ i | i ∈ s}` and `Y` left-orthogonal to all of `Θ`. -/
theorem exists_extension_ext1_left_eq_zero_of_directed {I : Type w} [Preorder I]
    (Θ : I → C) (hdir : ∀ i j, ¬ i < j → ∀ ξ : E.Ext1 (Θ i) (Θ j), ξ = 0)
    (s : Finset I) (hs : ∀ a ∈ s, ∀ b ∉ s, ¬ a < b)
    (hfin : ∀ i ∈ s, ∀ M : C, Module.Finite R (E.Ext1 M (Θ i)))
    (N : C) (hN : ∀ j ∉ s, ∀ ξ : E.Ext1 N (Θ j), ξ = 0) :
    ∃ (X : C) (e : E.Extension N X),
      E.hasFiniteFlag (ObjectProperty.ofObjOn Θ (s : Set I)) X ∧
      ∀ j : I, ∀ ξ : E.Ext1 e.obj (Θ j), ξ = 0 := by
  classical
  induction hcard : s.card generalizing s N with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp hcard
    exact ⟨0, Extension.trivial E N 0, (E.hasFiniteFlag _).prop_of_isZero (isZero_zero C),
      fun j ↦ ext1_trivial_left_eq_zero (hN j (Finset.notMem_empty j))⟩
  | succ k ih =>
    obtain ⟨t, ht, hmin⟩ := s.exists_minimal (Finset.card_pos.mp (hcard ▸ Nat.succ_pos k))
    have : Module.Finite R (E.Ext1 N (Θ t)) := hfin t ht N
    have := hasFiniteBiproducts_of_hasBinaryBiproducts (C := C)
    obtain ⟨n, e₁, hsurj⟩ := exists_universalExtension_below (E := E) R N (Θ t)
    have hQ := hasFiniteFlag_singleton_biproduct_const (E := E) (Θ t) n
    obtain ⟨hself_t, hother⟩ :=
      ext1_left_eq_zero_of_step e₁ hQ hsurj (hdir t t (lt_irrefl t))
    have hs' : ∀ a ∈ s.erase t, ∀ b ∉ s.erase t, ¬ a < b := fun a ha b hb ↦ by
      rcases Finset.mem_erase.mp ha with ⟨_, has⟩
      by_cases hbt : b = t
      · subst hbt; exact fun hat ↦ hat.not_ge (hmin has hat.le)
      · exact hs a has b fun hbs ↦ hb (Finset.mem_erase.mpr ⟨hbt, hbs⟩)
    have hN' : ∀ j ∉ s.erase t, ∀ ξ : E.Ext1 e₁.obj (Θ j), ξ = 0 := fun j hj ↦ by
      by_cases hjt : j = t
      · subst hjt; exact hself_t
      · have hjs : j ∉ s := fun h ↦ hj (Finset.mem_erase.mpr ⟨hjt, h⟩)
        exact hother (Θ j) (hN j hjs) (hdir t j (hs t ht j hjs))
    obtain ⟨X', e₂, hX', hY⟩ := ih (s.erase t) hs'
      (fun i hi ↦ hfin i (Finset.mem_of_mem_erase hi)) e₁.obj hN'
      (by rw [Finset.card_erase_of_mem ht, hcard]; simp)
    obtain ⟨X, c, _, _, hc, _, he, hXseq, -, -⟩ :=
      E.exists_conflation_comp' e₁.conflation e₂.conflation
    have hQ' : E.hasFiniteFlag (ObjectProperty.ofObjOn Θ (s : Set I))
        (⨁ fun _ : Fin n ↦ Θ t) :=
      E.hasFiniteFlag_monotone (fun Z hZ ↦ by
        obtain rfl := (ObjectProperty.singleton_iff _ _).mp hZ
        exact ObjectProperty.ofObjOn_apply Θ ht) _ hQ
    have hX'' : E.hasFiniteFlag (ObjectProperty.ofObjOn Θ (s : Set I)) X' :=
      E.hasFiniteFlag_monotone
        (ObjectProperty.ofObjOn_monotone Θ (Finset.coe_subset.mpr (Finset.erase_subset t s)))
        X' hX'
    exact ⟨X, ⟨e₂.obj, c, e₂.g ≫ e₁.g, hc, he⟩,
      (E.isExtensionClosed_hasFiniteFlag _).prop_X₂ hXseq hX'' hQ', hY⟩

end Universal

end TauCeti.ExactStructure
