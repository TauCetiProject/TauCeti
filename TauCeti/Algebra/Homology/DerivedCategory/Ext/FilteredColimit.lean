/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Algebra.Category.Grp.FilteredColimits
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# `Ext` and filtered colimits in the second variable

Let `c` be a cocone on a filtered diagram `K` in an abelian category. This file gives a criterion
for `Extⁿ(M, -)` to send `c` to a colimit cocone, for every `n`.

The input is a class `G` of objects and a class `P` of finite biproducts of objects of `G` such that
* `Hom(X, -)` sends `c` to a colimit cocone for `X` in `G`;
* every class of positive degree on `X` in `G` is killed by an epimorphism `X' ⟶ X` with `X'`
  in `P`, whose kernel has a resolution by objects of `P`.

Then `Extⁿ(M, -)` sends `c` to a colimit cocone for every `n` and every `M` with a resolution by
objects of `P`. The proof is by induction on `n`, using the contravariant long exact sequences of
short exact sequences `0 ⟶ N ⟶ X ⟶ M ⟶ 0` with `X` in `P`. It needs neither injective nor
projective objects.

## Main definitions

* `CategoryTheory.ObjectProperty.IsResolved`: the objects `M` with an infinite resolution
  `⋯ ⟶ X₁ ⟶ X₀ ⟶ M ⟶ 0` by objects of `P`, given by its syzygies.
* `CategoryTheory.Abelian.Ext.IsColimitOn`: the elementwise form of `Extⁿ(M, c.pt)` being the
  filtered colimit of the groups `Extⁿ(M, K_i)`.

## Main results

* `CategoryTheory.Abelian.Ext.isColimitOn_of_isResolved`: the criterion.
* `CategoryTheory.Abelian.Ext.IsColimitOn.isColimit`: the elementwise form gives a colimit cocone.
-/

public section

noncomputable section

universe w w₁ v u v' u'

namespace CategoryTheory

open Limits Abelian

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace ObjectProperty

/-- An object `M` is resolved by a class `P` of objects if there are short exact sequences
`0 ⟶ Z (n + 1) ⟶ X n ⟶ Z n ⟶ 0` for all `n`, with `X n` in `P` and `Z 0 = M`. Splicing them gives
a resolution `⋯ ⟶ X 1 ⟶ X 0 ⟶ M ⟶ 0` by objects of `P`. -/
@[expose]
def IsResolved (P : ObjectProperty A) : ObjectProperty A := fun M ↦
  ∃ Z : ℕ → A, Z 0 = M ∧ ∀ n, ∃ (X : A) (f : Z (n + 1) ⟶ X) (g : X ⟶ Z n) (w : f ≫ g = 0),
    P X ∧ (ShortComplex.mk f g w).ShortExact

variable {P : ObjectProperty A}

/-- A resolved object is a quotient of an object of `P` by a resolved object. -/
lemma IsResolved.exists_shortExact {M : A} (hM : P.IsResolved M) :
    ∃ (N X : A) (f : N ⟶ X) (g : X ⟶ M) (w : f ≫ g = 0),
      P.IsResolved N ∧ P X ∧ (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨Z, rfl, hZ⟩ := hM
  obtain ⟨X, f, g, w, hX, hS⟩ := hZ 0
  exact ⟨Z 1, X, f, g, w, ⟨fun n ↦ Z (n + 1), rfl, fun n ↦ hZ (n + 1)⟩, hX, hS⟩

/-- The quotient of an object of `P` by a resolved object is resolved. -/
lemma IsResolved.of_shortExact {N X M : A} {f : N ⟶ X} {g : X ⟶ M} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hN : P.IsResolved N) (hX : P X) :
    P.IsResolved M := by
  obtain ⟨Z, rfl, hZ⟩ := hN
  refine ⟨fun n ↦ Nat.casesOn n M Z, rfl, fun n ↦ ?_⟩
  cases n with
  | zero => exact ⟨X, f, g, w, hX, hS⟩
  | succ n => exact hZ n

end ObjectProperty

namespace Abelian.Ext

variable [HasExt.{w} A] {I : Type u'} [Category.{v'} I] {K : I ⥤ A}

/-- The elementwise form, for a cocone `c` on a filtered diagram `K`, of `Extⁿ(M, c.pt)` being the
colimit of the groups `Extⁿ(M, K_i)`: every class with coefficients in `c.pt` comes from some
`K_i`, and a class with coefficients in `K_i` which vanishes in `c.pt` vanishes in some `K_j`. -/
structure IsColimitOn (c : Cocone K) (M : A) (n : ℕ) : Prop where
  /-- Every class with coefficients in the cocone point comes from a member of the diagram. -/
  surj (x : Ext M c.pt n) :
    ∃ (i : I) (y : Ext M (K.obj i) n), y.comp (mk₀ (c.ι.app i)) (add_zero n) = x
  /-- A class which vanishes in the cocone point vanishes at a later stage of the diagram. -/
  inj (i : I) (y : Ext M (K.obj i) n) : y.comp (mk₀ (c.ι.app i)) (add_zero n) = 0 →
    ∃ (j : I) (φ : i ⟶ j), y.comp (mk₀ (K.map φ)) (add_zero n) = 0

variable {c : Cocone K}

/-- Moving a class along the diagram does not change its image in the cocone point. -/
lemma comp_mk₀_map_comp_mk₀_ι {M : A} {n : ℕ} {i j : I} (y : Ext M (K.obj i) n) (φ : i ⟶ j) :
    (y.comp (mk₀ (K.map φ)) (add_zero n)).comp (mk₀ (c.ι.app j)) (add_zero n) =
      y.comp (mk₀ (c.ι.app i)) (add_zero n) := by
  rw [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, c.w]

namespace IsColimitOn

/-- If `Extⁿ(M, c.pt)` is the colimit of the groups `Extⁿ(M, K_i)` in the elementwise sense, then
`Extⁿ(M, -)` sends `c` to a colimit cocone. -/
def isColimit [IsFiltered I] {M : A} {n : ℕ} (h : IsColimitOn c M n)
    [ReflectsColimitsOfShape I (forget AddCommGrpCat.{w})] :
    IsColimit ((extFunctorObj M n).mapCocone c) :=
  isColimitOfReflects (forget AddCommGrpCat)
    (Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ (h.surj x).imp fun _ ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩)
      fun i (x y : Ext M (K.obj i) n) hxy ↦ by
        obtain ⟨j, φ, hφ⟩ := h.inj i (x - y) (by
          rw [sub_comp, sub_eq_zero]
          exact hxy)
        rw [sub_comp, sub_eq_zero] at hφ
        exact ⟨j, φ, hφ⟩)

/-- The elementwise form for the members of a finite family gives it for their biproduct. -/
lemma of_isBilimit [IsFiltered I] {J : Type*} [Finite J] {X : J → A} {b : Bicone X}
    (hb : b.IsBilimit) {n : ℕ} (h : ∀ j, IsColimitOn c (X j) n) : IsColimitOn c b.pt n := by
  classical
  have := Fintype.ofFinite J
  refine ⟨fun x ↦ ?_, fun i y hy ↦ ?_⟩
  · choose i y hy using fun j ↦ (h j).surj ((mk₀ (b.ι j)).comp x (zero_add n))
    obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
    let φ (j : J) : i j ⟶ k := (hk (Finset.mem_image_of_mem i (Finset.mem_univ j))).some
    refine ⟨k, (biproductAddEquiv hb (K.obj k) n).symm fun j ↦
      (y j).comp (mk₀ (K.map (φ j))) (add_zero n), (biproductAddEquiv hb c.pt n).injective ?_⟩
    ext j
    have h₀ := congrFun ((biproductAddEquiv hb (K.obj k) n).apply_symm_apply fun j ↦
      (y j).comp (mk₀ (K.map (φ j))) (add_zero n)) j
    refine (comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).symm.trans ?_
    exact (congrArg (fun z ↦ z.comp (mk₀ (c.ι.app k)) (add_zero n)) h₀).trans
      ((comp_mk₀_map_comp_mk₀_ι (y j) (φ j)).trans (hy j))
  · choose k φ hφ using fun j ↦ (h j).inj i ((mk₀ (b.ι j)).comp y (zero_add n)) (by
      rw [comp_assoc_of_third_deg_zero, hy, comp_zero])
    obtain ⟨m, ψ, hψ⟩ : ∃ (m : I) (ψ : i ⟶ m), ∀ j, ∃ θ : k j ⟶ m, φ j ≫ θ = ψ := by
      obtain ⟨m, α, β, hβ⟩ := IsFiltered.wideSpan (fun j ↦ φ j)
      exact ⟨m, α, fun j ↦ ⟨β j, hβ j⟩⟩
    refine ⟨m, ψ, (biproductAddEquiv hb (K.obj m) n).injective ?_⟩
    rw [map_zero]
    ext j
    obtain ⟨θ, hθ⟩ := hψ j
    -- `biproductAddEquiv` has no computation lemma. By definition its component at `j` is
    -- precomposition with `b.ι j`.
    change (mk₀ (b.ι j)).comp (y.comp (mk₀ (K.map ψ)) (add_zero n)) (zero_add n) = 0
    rw [← comp_assoc_of_third_deg_zero, ← hθ, K.map_comp, ← mk₀_comp_mk₀,
      ← comp_assoc_of_third_deg_zero, hφ, zero_comp]

end IsColimitOn

/-- Let `z` be a class on `S.X₁` of degree `m`. If its connecting image on `S.X₃` vanishes in
`c.pt`, then it vanishes at a later stage of the diagram. -/
private lemma exists_extClass_comp_comp_eq_zero [IsFiltered I] {S : ShortComplex A}
    (hS : S.ShortExact) {m : ℕ} (h₁ : IsColimitOn c S.X₁ m) (h₂ : IsColimitOn c S.X₂ m)
    {i : I} (z : Ext S.X₁ (K.obj i) m)
    (hz : (hS.extClass.comp z (add_comm 1 m)).comp (mk₀ (c.ι.app i)) (add_zero (m + 1)) = 0) :
    ∃ (j : I) (φ : i ⟶ j),
      (hS.extClass.comp z (add_comm 1 m)).comp (mk₀ (K.map φ)) (add_zero (m + 1)) = 0 := by
  -- The image of `z` in `c.pt` extends to a class on `S.X₂`, which comes from a class `s`.
  obtain ⟨t, ht⟩ := contravariant_sequence_exact₁ hS c.pt
    (z.comp (mk₀ (c.ι.app i)) (add_zero m)) (add_comm 1 m) (by
      rw [← comp_assoc_of_third_deg_zero, hz])
  obtain ⟨k, s, rfl⟩ := h₂.surj t
  -- At a later stage, `s` extends `z`.
  let α : i ⟶ IsFiltered.max i k := IsFiltered.leftToMax i k
  let β : k ⟶ IsFiltered.max i k := IsFiltered.rightToMax i k
  obtain ⟨p, γ, hγ⟩ := h₁.inj _
    (z.comp (mk₀ (K.map α)) (add_zero m) -
      (mk₀ S.f).comp (s.comp (mk₀ (K.map β)) (add_zero m)) (zero_add m)) (by
    rw [sub_comp, comp_mk₀_map_comp_mk₀_ι, comp_assoc_of_third_deg_zero,
      comp_mk₀_map_comp_mk₀_ι, ht, sub_self])
  refine ⟨p, α ≫ γ, ?_⟩
  rw [sub_comp, sub_eq_zero] at hγ
  rw [K.map_comp, ← mk₀_comp_mk₀, ← comp_assoc_of_third_deg_zero,
    comp_assoc_of_third_deg_zero hS.extClass, comp_assoc_of_third_deg_zero hS.extClass, hγ,
    comp_assoc_of_third_deg_zero (mk₀ S.f), hS.extClass_comp_assoc]

/-- Injectivity in degree `n` for the quotient `S.X₃`, from both properties in degree `n - 1` for
`S.X₁` and `S.X₂`, and injectivity in degree `n` for `S.X₂`. -/
private lemma inj_X₃ [IsFiltered I] {S : ShortComplex A} (hS : S.ShortExact) {n : ℕ}
    (h₁ : ∀ m, m + 1 = n → IsColimitOn c S.X₁ m) (h₂ : ∀ m ≤ n, IsColimitOn c S.X₂ m)
    (i : I) (y : Ext S.X₃ (K.obj i) n) (hy : y.comp (mk₀ (c.ι.app i)) (add_zero n) = 0) :
    ∃ (j : I) (φ : i ⟶ j), y.comp (mk₀ (K.map φ)) (add_zero n) = 0 := by
  -- Restricted to `S.X₂`, the class vanishes at a later stage `j`.
  obtain ⟨j, φ, hφ⟩ := (h₂ n le_rfl).inj i ((mk₀ S.g).comp y (zero_add n)) (by
    rw [comp_assoc_of_third_deg_zero, hy, comp_zero])
  rw [comp_assoc_of_third_deg_zero] at hφ
  cases n with
  | zero =>
    have := hS.epi_g
    exact ⟨j, φ, (precomp_mk₀_injective_of_epi _ S.g) (by simpa using hφ)⟩
  | succ m =>
    -- So it comes from a class on `S.X₁`.
    obtain ⟨z, hz⟩ := contravariant_sequence_exact₃ hS _ _ hφ (add_comm 1 m)
    obtain ⟨k, ψ, hψ⟩ := exists_extClass_comp_comp_eq_zero hS (h₁ m rfl) (h₂ m m.le_succ) z (by
      rw [hz, comp_mk₀_map_comp_mk₀_ι, hy])
    refine ⟨k, φ ≫ ψ, ?_⟩
    rw [K.map_comp, ← mk₀_comp_mk₀, ← comp_assoc_of_third_deg_zero, ← hz, hψ]

/-- Surjectivity in degree `n` for the quotient `S.X₃`, from surjectivity in degree `n - 1` for
`S.X₁` and in degree `n` for `S.X₂`, and injectivity in degree `n` for `S.X₁`. -/
private lemma surj_X₃ [IsFiltered I] {S : ShortComplex A} (hS : S.ShortExact) {n : ℕ}
    (h₁ : ∀ m, m + 1 = n → IsColimitOn c S.X₁ m) (h₂ : IsColimitOn c S.X₂ n)
    (h : ∀ (i : I) (y : Ext S.X₁ (K.obj i) n), y.comp (mk₀ (c.ι.app i)) (add_zero n) = 0 →
      ∃ (j : I) (φ : i ⟶ j), y.comp (mk₀ (K.map φ)) (add_zero n) = 0)
    (x : Ext S.X₃ c.pt n) :
    ∃ (i : I) (y : Ext S.X₃ (K.obj i) n), y.comp (mk₀ (c.ι.app i)) (add_zero n) = x := by
  -- Restricted to `S.X₂`, the class comes from a class `y` at some stage, which can be chosen to
  -- vanish on `S.X₁`, so to come from a class `z` on `S.X₃`.
  obtain ⟨i, y, hy⟩ := h₂.surj ((mk₀ S.g).comp x (zero_add n))
  obtain ⟨j, φ, hφ⟩ := h i ((mk₀ S.f).comp y (zero_add n)) (by
    rw [comp_assoc_of_third_deg_zero, hy, mk₀_comp_mk₀_assoc, S.zero, mk₀_zero, zero_comp])
  rw [comp_assoc_of_third_deg_zero] at hφ
  obtain ⟨z, hz⟩ := contravariant_sequence_exact₂ hS _ _ hφ
  let z' : Ext S.X₃ c.pt n := z.comp (mk₀ (c.ι.app j)) (add_zero n)
  have hxz : (mk₀ S.g).comp (x - z') (zero_add n) = 0 := by
    rw [sub_eq_add_neg, comp_add, comp_neg, ← sub_eq_add_neg, ← comp_assoc_of_third_deg_zero, hz,
      comp_mk₀_map_comp_mk₀_ι, hy, sub_self]
  cases n with
  | zero =>
    have := hS.epi_g
    refine ⟨j, z, (sub_eq_zero.1 ((precomp_mk₀_injective_of_epi _ S.g) ?_)).symm⟩
    simpa using hxz
  | succ m =>
    -- The difference comes from a class on `S.X₁` of degree one less.
    obtain ⟨t, ht⟩ := contravariant_sequence_exact₃ hS _ _ hxz (add_comm 1 m)
    obtain ⟨k, s, rfl⟩ := (h₁ m rfl).surj t
    let α : j ⟶ IsFiltered.max j k := IsFiltered.leftToMax j k
    let β : k ⟶ IsFiltered.max j k := IsFiltered.rightToMax j k
    refine ⟨IsFiltered.max j k, z.comp (mk₀ (K.map α)) (add_zero _) +
      (hS.extClass.comp s (add_comm 1 m)).comp (mk₀ (K.map β)) (add_zero _), ?_⟩
    rw [add_comp, comp_mk₀_map_comp_mk₀_ι, comp_mk₀_map_comp_mk₀_ι,
      comp_assoc_of_third_deg_zero, ht, add_sub_cancel]

/-- **`Ext` commutes with filtered colimits on resolved objects.** Let `G` and `P` be classes of
objects such that every object of `P` is a finite biproduct of objects of `G`. Suppose that
`Hom(X, -)` sends the cocone `c` on a filtered diagram to a colimit for `X` in `G`, and that every
class of positive degree on an object `X` of `G` is killed by an epimorphism onto `X` from an
object of `P` with kernel resolved by `P`. Then `Extⁿ(M, c.pt)` is the colimit of the groups
`Extⁿ(M, K_i)` for every `n` and every `M` resolved by `P`. -/
theorem isColimitOn_of_isResolved [IsFiltered I] {G P : ObjectProperty A}
    (hPG : ∀ X, P X → ∃ (J : Type w₁) (_ : Finite J) (Y : J → A) (b : Bicone Y),
      Nonempty b.IsBilimit ∧ (∀ j, G (Y j)) ∧ b.pt = X)
    (hG₀ : ∀ X, G X → IsColimitOn c X 0)
    (hG : ∀ X, G X → ∀ (n : ℕ) (F : A) (x : Ext X F (n + 1)),
      ∃ (N X' : A) (f : N ⟶ X') (g : X' ⟶ X) (w : f ≫ g = 0), P.IsResolved N ∧ P X' ∧
        (ShortComplex.mk f g w).ShortExact ∧ (mk₀ g).comp x (zero_add (n + 1)) = 0)
    (n : ℕ) {M : A} (hM : P.IsResolved M) : IsColimitOn c M n := by
  have hP (m : ℕ) (h : ∀ X, G X → IsColimitOn c X m) (X : A) (hX : P X) : IsColimitOn c X m := by
    obtain ⟨J, _, Y, b, ⟨hb⟩, hY, rfl⟩ := hPG X hX
    exact .of_isBilimit hb fun j ↦ h _ (hY j)
  have hres (X : A) (hX : G X) : P.IsResolved X := by
    obtain ⟨N, X', f, g, w, hN, hX', hS, -⟩ := hG X hX 0 X 0
    exact .of_shortExact hS hN hX'
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    -- First the objects of `G`: a class of positive degree is a connecting image of a class of
    -- lower degree.
    have hGn (X : A) (hX : G X) : IsColimitOn c X n := by
      cases n with
      | zero => exact hG₀ X hX
      | succ m =>
        refine ⟨fun x ↦ ?_, fun i y hy ↦ ?_⟩
        · obtain ⟨N, X', f, g, w, hN, -, hS, hx⟩ := hG X hX m _ x
          obtain ⟨z, rfl⟩ := contravariant_sequence_exact₃ hS _ _ hx (add_comm 1 m)
          obtain ⟨i, s, rfl⟩ := (ih m m.lt_succ_self hN).surj z
          exact ⟨i, hS.extClass.comp s (add_comm 1 m), comp_assoc_of_third_deg_zero _ _ _ _⟩
        · obtain ⟨N, X', f, g, w, hN, hX', hS, hx⟩ := hG X hX m _ y
          obtain ⟨z, rfl⟩ := contravariant_sequence_exact₃ hS _ _ hx (add_comm 1 m)
          exact exists_extClass_comp_comp_eq_zero hS (ih m m.lt_succ_self hN)
            (hP m (fun Y hY ↦ ih m m.lt_succ_self (hres Y hY)) X' hX') z hy
    have hPle (X : A) (hX : P X) (m : ℕ) (hm : m ≤ n) : IsColimitOn c X m := by
      obtain hm | rfl := hm.lt_or_eq
      exacts [hP m (fun Y hY ↦ ih m hm (hres Y hY)) X hX, hP m hGn X hX]
    have hinj {M : A} (hM : P.IsResolved M) (i : I) (y : Ext M (K.obj i) n) :
        y.comp (mk₀ (c.ι.app i)) (add_zero n) = 0 →
          ∃ (j : I) (φ : i ⟶ j), y.comp (mk₀ (K.map φ)) (add_zero n) = 0 := by
      obtain ⟨N, X, f, g, w, hN, hX, hS⟩ := hM.exists_shortExact
      exact inj_X₃ (c := c) hS (fun m hm ↦ ih m (by omega) hN) (hPle X hX) i y
    obtain ⟨N, X, f, g, w, hN, hX, hS⟩ := hM.exists_shortExact
    exact ⟨surj_X₃ hS (fun m hm ↦ ih m (by omega) hN) (hPle X hX n le_rfl) (hinj hN), hinj hM⟩

end Abelian.Ext

end CategoryTheory
