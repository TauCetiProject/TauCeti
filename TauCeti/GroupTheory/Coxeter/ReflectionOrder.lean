/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.Weight
public import TauCeti.GroupTheory.Coxeter.Geometric.Reflection
import Mathlib.Algebra.Order.Module.Synonym
import Mathlib.Analysis.Convex.Segment
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Data.Finsupp.Order
import TauCeti.Data.Finsupp.Weight

/-!
# Reflection orders

Let `cs : CoxeterSystem M W` be a Coxeter system with positive roots `Φ⁺ ⊆ I →₀ ℝ` in its
geometric representation, and write `t_β` for the reflection of a positive root `β`
(`CoxeterSystem.posGeometricRootsEquiv`). A **reflection order** is a strict total order `≺` on
the reflections of `W` that is *convex* for the positive roots: whenever a positive root is a
positive combination of two others,

```text
γ = a α + b β,  a, b > 0,  t_α ≺ t_β   ⟹   t_α ≺ t_γ ≺ t_β.
```

Through the bijection `β ↦ t_β` this is the same as a total order on the positive roots in
which every positive root lying in the open cone spanned by two others lies between them.
Reflection orders label the edges `x → x t` of the directed Bruhat graph, and the paths of that
graph whose labels increase compute the tilde-R polynomials.

The order reversed is again a reflection order (`CoxeterSystem.ReflectionOrder.reverse`).

**Existence.** Choose a linear order on `I`. Normalise each positive root `β` to
`β / ht β`, where `ht β = Σᵢ βᵢ > 0` is its height (`Finsupp.degree`), and compare the
normalised roots lexicographically (`CoxeterSystem.ReflectionOrder.lex`). If
`γ = a α + b β`, then `γ / ht γ` is a proper convex combination of `α / ht α` and
`β / ht β`, and the lexicographic order of a real vector space is convex, so this is a
reflection order. Distinct positive roots have distinct normalisations, since no positive
multiple of a root other than itself is a root. As every type has a linear order, every
Coxeter system has a reflection order, `W` finite or not.

**Conjugation by a simple reflection.** A simple reflection `s = sᵢ` permutes the positive
roots other than `αᵢ`. If `s` is the least element of a reflection order `≺`, then moving `s`
to the top and comparing the other reflections after conjugation by `s`,

```text
t ≺' t'  ↔  s t s ≺ s t' s   (t, t' ≠ s),      t ≺' s   (t ≠ s),
```

is again a reflection order (`CoxeterSystem.ReflectionOrder.upperConj`), and symmetrically
when `s` is the greatest element (`CoxeterSystem.ReflectionOrder.lowerConj`). The two
operations are mutually inverse. For the lexicographic order, the simple reflection of the
least index is the greatest element (`CoxeterSystem.ReflectionOrder.lex_lt_simple`).

## Main definitions

* `CoxeterSystem.ReflectionOrder`: reflection orders.
* `CoxeterSystem.ReflectionOrder.reverse`: the reversed reflection order.
* `CoxeterSystem.ReflectionOrder.lex`: the lexicographic reflection order of normalised positive
  roots, for a linear order on `I`.
* `CoxeterSystem.ReflectionOrder.upperConj` and `CoxeterSystem.ReflectionOrder.lowerConj`:
  conjugation by a simple reflection that is the least, respectively greatest, element.

## Main results

* `CoxeterSystem.ReflectionOrder.instNonempty`: every Coxeter system has a reflection order.
* `CoxeterSystem.ReflectionOrder.lowerConj_upperConj` and
  `CoxeterSystem.ReflectionOrder.upperConj_lowerConj`: the two conjugation laws are mutually
  inverse.

## References

* M. J. Dyer, *Hecke algebras and shellings of Bruhat intervals*, Compositio Math. 89 (1993),
  91–115, Section 2.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 5.2.
-/

public section

namespace CoxeterSystem

variable {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)

/-! ### Reflection orders -/

/-- A **reflection order** of a Coxeter system: a strict total order `≺` on its reflections
which is convex for the positive roots. Whenever a positive root `γ = a α + b β` is a positive
combination (`a, b > 0`) of positive roots `α` and `β` with `t_α ≺ t_β`, its reflection lies
strictly between, `t_α ≺ t_γ ≺ t_β`. Through the bijection `β ↦ t_β` of
`CoxeterSystem.posGeometricRootsEquiv` this is the same as a convex total order on the positive
roots. -/
@[ext]
structure ReflectionOrder where
  /-- The strict order `t ≺ t'` of the reflection order. -/
  lt : {t : W | cs.IsReflection t} → {t : W | cs.IsReflection t} → Prop
  /-- A reflection order is a strict total order. -/
  isStrictTotalOrder : IsStrictTotalOrder _ lt
  /-- **Convexity**: the reflection of a positive combination of two positive roots lies strictly
  between their reflections. -/
  lt_and_lt_of_eq_smul_add_smul {α β γ : I →₀ ℝ} (hα : α ∈ cs.posGeometricRoots)
    (hβ : β ∈ cs.posGeometricRoots) (hγ : γ ∈ cs.posGeometricRoots) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hγab : γ = a • α + b • β) :
    lt (cs.posGeometricRootsEquiv ⟨α, hα⟩) (cs.posGeometricRootsEquiv ⟨β, hβ⟩) →
      lt (cs.posGeometricRootsEquiv ⟨α, hα⟩) (cs.posGeometricRootsEquiv ⟨γ, hγ⟩) ∧
        lt (cs.posGeometricRootsEquiv ⟨γ, hγ⟩) (cs.posGeometricRootsEquiv ⟨β, hβ⟩)

namespace ReflectionOrder

attribute [instance] isStrictTotalOrder

variable {cs}

/-! ### The reversed order -/

/-- The **reverse** `t ≺' t' ↔ t' ≺ t` of a reflection order is a reflection order. -/
def reverse (o : cs.ReflectionOrder) : cs.ReflectionOrder where
  lt t t' := o.lt t' t
  isStrictTotalOrder :=
    { trichotomous a b h₁ h₂ := Std.Trichotomous.trichotomous a b h₂ h₁
      irrefl a := Std.Irrefl.irrefl (r := o.lt) a
      trans _ _ _ h₁ h₂ := _root_.trans h₂ h₁ }
  lt_and_lt_of_eq_smul_add_smul hα hβ hγ _ _ ha hb hγab h :=
    (o.lt_and_lt_of_eq_smul_add_smul hβ hα hγ hb ha (by rw [hγab, add_comm]) h).symm

@[simp]
theorem reverse_lt (o : cs.ReflectionOrder) (t t' : {t : W | cs.IsReflection t}) :
    o.reverse.lt t t' ↔ o.lt t' t :=
  Iff.rfl

@[simp]
theorem reverse_reverse (o : cs.ReflectionOrder) : o.reverse.reverse = o := by
  ext
  simp

/-! ### Existence: the lexicographic order of normalised roots -/

/-- **Normalised positive roots determine the root**: two positive roots with proportional
normalisations are equal, since no positive multiple of a root other than itself is a root. -/
private theorem eq_of_degree_inv_smul_eq {α β : I →₀ ℝ} (hα : α ∈ cs.posGeometricRoots)
    (hβ : β ∈ cs.posGeometricRoots) (h : (α.degree)⁻¹ • α = (β.degree)⁻¹ • β) : α = β := by
  obtain ⟨hαr, hαp⟩ := cs.mem_posGeometricRoots.1 hα
  obtain ⟨hβr, hβp⟩ := cs.mem_posGeometricRoots.1 hβ
  have hα₀ := Finsupp.degree_pos hαp
  have hβ₀ := Finsupp.degree_pos hβp
  set c := α.degree * (β.degree)⁻¹
  have hc : α = c • β := by
    calc α = α.degree • ((α.degree)⁻¹ • α) := by
          rw [smul_smul, mul_inv_cancel₀ hα₀.ne', one_smul]
      _ = c • β := by rw [h, smul_smul]
  rcases cs.eq_one_or_eq_neg_one_of_smul_mem_geometricRoots hβr (hc ▸ hαr) with hc₁ | hc₁
  · rw [hc, hc₁, one_smul]
  · have hcpos : 0 < c := mul_pos hα₀ (inv_pos.2 hβ₀)
    linarith

/-- The normalised positive root `β / ht β` of a reflection `t = t_β`. -/
private noncomputable def normRoot (t : {t : W | cs.IsReflection t}) : I →₀ ℝ :=
  ((cs.posGeometricRootsEquiv.symm t : I →₀ ℝ).degree)⁻¹ •
    (cs.posGeometricRootsEquiv.symm t : I →₀ ℝ)

private theorem normRoot_posGeometricRootsEquiv {β : I →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) :
    normRoot (cs.posGeometricRootsEquiv ⟨β, hβ⟩) = (β.degree)⁻¹ • β := by
  simp [normRoot]

private theorem normRoot_injective : Function.Injective (normRoot (cs := cs)) := by
  intro t t' h
  apply cs.posGeometricRootsEquiv.symm.injective
  exact Subtype.ext (eq_of_degree_inv_smul_eq (cs.posGeometricRootsEquiv.symm t).property
    (cs.posGeometricRootsEquiv.symm t').property h)

private theorem isStrictTotalOrder_lex [LinearOrder I] :
    IsStrictTotalOrder {t : W | cs.IsReflection t}
      (fun t t' ↦ toLex (normRoot t) < toLex (normRoot t')) where
  trichotomous _ _ h₁ h₂ := normRoot_injective (toLex.injective (not_lt.1 h₂ |>.antisymm
    (not_lt.1 h₁)))
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans

private theorem lt_and_lt_lex [LinearOrder I] {α β γ : I →₀ ℝ} (hα : α ∈ cs.posGeometricRoots)
    (hβ : β ∈ cs.posGeometricRoots) (hγ : γ ∈ cs.posGeometricRoots) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hγab : γ = a • α + b • β)
    (h : toLex ((α.degree)⁻¹ • α) < toLex ((β.degree)⁻¹ • β)) :
    toLex ((α.degree)⁻¹ • α) < toLex ((γ.degree)⁻¹ • γ) ∧
      toLex ((γ.degree)⁻¹ • γ) < toLex ((β.degree)⁻¹ • β) := by
  have hα₀ := Finsupp.degree_pos (cs.mem_posGeometricRoots.1 hα).2
  have hβ₀ := Finsupp.degree_pos (cs.mem_posGeometricRoots.1 hβ).2
  have hγ₀ := Finsupp.degree_pos (cs.mem_posGeometricRoots.1 hγ).2
  have hdeg : γ.degree = a * α.degree + b * β.degree := by
    rw [hγab, map_add, Finsupp.degree_smul, Finsupp.degree_smul]
  -- the normalised `γ` is a proper convex combination of the normalised `α` and `β`
  have hcomb : (γ.degree)⁻¹ • γ = (a * α.degree / γ.degree) • ((α.degree)⁻¹ • α) +
      (b * β.degree / γ.degree) • ((β.degree)⁻¹ • β) := by
    rw [smul_smul, smul_smul, hγab, smul_add, smul_smul, smul_smul]
    congr 2 <;> field_simp
  have hsum : a * α.degree / γ.degree + b * β.degree / γ.degree = 1 := by
    rw [← add_div, ← hdeg, div_self hγ₀.ne']
  rw [hcomb, toLex_add, toLex_smul, toLex_smul]
  exact openSegment_subset_Ioo h ⟨_, _, div_pos (mul_pos ha hα₀) hγ₀,
    div_pos (mul_pos hb hβ₀) hγ₀, hsum, rfl⟩

variable (cs) in
/-- The **lexicographic reflection order** for a linear order on `I`: reflections are compared
through the lexicographic order (`Finsupp.Lex`) of their normalised positive roots `β / ht β`,
where the height `ht β = Σᵢ βᵢ` is `Finsupp.degree β`. -/
noncomputable def lex [LinearOrder I] : cs.ReflectionOrder where
  lt t t' := toLex (normRoot t) < toLex (normRoot t')
  isStrictTotalOrder := isStrictTotalOrder_lex
  lt_and_lt_of_eq_smul_add_smul hα hβ hγ _ _ ha hb hγab h := by
    simpa only [normRoot_posGeometricRootsEquiv] using
      lt_and_lt_lex hα hβ hγ ha hb hγab (by simpa only [normRoot_posGeometricRootsEquiv] using h)

/-- The lexicographic reflection order compares the normalised positive roots `β / ht β`
lexicographically. -/
theorem lex_lt_iff [LinearOrder I] {α β : I →₀ ℝ} (hα : α ∈ cs.posGeometricRoots)
    (hβ : β ∈ cs.posGeometricRoots) :
    (lex cs).lt (cs.posGeometricRootsEquiv ⟨α, hα⟩) (cs.posGeometricRootsEquiv ⟨β, hβ⟩) ↔
      toLex ((α.degree)⁻¹ • α) < toLex ((β.degree)⁻¹ • β) := by
  simp only [lex, normRoot_posGeometricRootsEquiv]

/-- **Every Coxeter system has a reflection order**, `W` finite or not: the lexicographic order
for any linear order on `I`. -/
instance instNonempty : Nonempty cs.ReflectionOrder := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨lex cs⟩

/-! ### Conjugation by a simple reflection -/

/-- The relation of `CoxeterSystem.ReflectionOrder.upperConj`: `sᵢ` is the greatest element, and
the other reflections are compared after conjugation by `sᵢ`. -/
private def UpperConjLt (o : cs.ReflectionOrder) (i : I) (t t' : {t : W | cs.IsReflection t}) :
    Prop :=
  (t : W) ≠ cs.simple i ∧
    ((t' : W) = cs.simple i ∨
      o.lt (cs.conjReflection (cs.simple i) t) (cs.conjReflection (cs.simple i) t'))

private theorem isStrictTotalOrder_upperConjLt (o : cs.ReflectionOrder) (i : I) :
    IsStrictTotalOrder {t : W | cs.IsReflection t} (UpperConjLt o i) where
  trichotomous t t' h₁ h₂ := by
    by_cases ht : (t : W) = cs.simple i
    · by_cases ht' : (t' : W) = cs.simple i
      · exact Subtype.ext (ht.trans ht'.symm)
      · exact absurd ⟨ht', Or.inl ht⟩ h₂
    · by_cases ht' : (t' : W) = cs.simple i
      · exact absurd ⟨ht, Or.inl ht'⟩ h₁
      · have := Std.Trichotomous.trichotomous (r := o.lt) _ _ (fun h ↦ h₁ ⟨ht, Or.inr h⟩)
          (fun h ↦ h₂ ⟨ht', Or.inr h⟩)
        simpa using congrArg (cs.conjReflection (cs.simple i)) this
  irrefl _ h := h.2.elim h.1 (Std.Irrefl.irrefl _)
  trans _ _ _ h₁ h₂ := ⟨h₁.1, h₂.2.imp_right fun h ↦ _root_.trans (h₁.2.resolve_left h₂.1) h⟩

/-- The case of `CoxeterSystem.ReflectionOrder.upperConj` where the larger root is `αᵢ`: if `sᵢ`
is least for `o` and `γ = a α + b αᵢ`, then `s t_α s ≺ s t_γ s`, because
`s α = (b / a) αᵢ + a⁻¹ s γ` is a positive combination of `αᵢ` and `s γ`. -/
private theorem lt_conj_of_eq_smul_add_smul_single (o : cs.ReflectionOrder) (i : I)
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt ⟨cs.simple i, cs.isReflection_simple i⟩ t)
    {α γ : I →₀ ℝ} (hγ : γ ∈ cs.posGeometricRoots) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγab : γ = a • α + b • Finsupp.single i 1)
    (hγi : γ ≠ Finsupp.single i 1)
    (hσα : cs.geometricRepresentation (cs.simple i) α ∈ cs.posGeometricRoots)
    (hσγ : cs.geometricRepresentation (cs.simple i) γ ∈ cs.posGeometricRoots) :
    o.lt (cs.posGeometricRootsEquiv ⟨_, hσα⟩) (cs.posGeometricRootsEquiv ⟨_, hσγ⟩) := by
  have hσi : cs.geometricRepresentation (cs.simple i) (Finsupp.single i 1) =
      -Finsupp.single i 1 := by
    rw [geometricRepresentation_simple, M.geometricReflection_apply_single_self]
  have hσ : cs.geometricRepresentation (cs.simple i) α = (b / a) • Finsupp.single i 1 +
      a⁻¹ • cs.geometricRepresentation (cs.simple i) γ := by
    rw [hγab, map_add, map_smul, map_smul, hσi]
    match_scalars
    · field_simp
    · field_simp
      ring
  have hσγi : cs.geometricRepresentation (cs.simple i) γ ≠ Finsupp.single i 1 := by
    obtain ⟨hγr, hγp⟩ := cs.mem_posGeometricRoots.1 hγ
    rw [geometricRepresentation_simple]
    exact ((cs.bijOn_geometricReflection_geometricRoots i).mapsTo ⟨hγr, hγp, hγi⟩).2.2
  have hmin := h (cs.posGeometricRootsEquiv ⟨_, hσγ⟩) (by
    rwa [ne_eq, coe_posGeometricRootsEquiv, reflectionOfRoot_eq_simple_iff])
  rw [← posGeometricRootsEquiv_single] at hmin
  exact (o.lt_and_lt_of_eq_smul_add_smul (cs.single_mem_posGeometricRoots i) hσγ hσα
    (div_pos hb ha) (inv_pos.2 ha) hσ hmin).2

/-- Convexity of the order of `CoxeterSystem.ReflectionOrder.upperConj`. The simple reflection
`s = sᵢ` permutes the positive roots other than `αᵢ`, so away from `αᵢ` this is the convexity of
`o`. When the larger root is `αᵢ`, the inequality `s t_α s ≺ s t_γ s` is
`CoxeterSystem.ReflectionOrder.lt_conj_of_eq_smul_add_smul_single`. -/
private theorem lt_and_lt_upperConjLt (o : cs.ReflectionOrder) (i : I)
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt ⟨cs.simple i, cs.isReflection_simple i⟩ t)
    {α β γ : I →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots)
    (hγ : γ ∈ cs.posGeometricRoots) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγab : γ = a • α + b • β)
    (hlt : UpperConjLt o i (cs.posGeometricRootsEquiv ⟨α, hα⟩)
      (cs.posGeometricRootsEquiv ⟨β, hβ⟩)) :
    UpperConjLt o i (cs.posGeometricRootsEquiv ⟨α, hα⟩) (cs.posGeometricRootsEquiv ⟨γ, hγ⟩) ∧
      UpperConjLt o i (cs.posGeometricRootsEquiv ⟨γ, hγ⟩)
        (cs.posGeometricRootsEquiv ⟨β, hβ⟩) := by
  simp only [UpperConjLt, ne_eq, coe_posGeometricRootsEquiv, cs.reflectionOfRoot_eq_simple_iff hα,
    cs.reflectionOfRoot_eq_simple_iff hβ, cs.reflectionOfRoot_eq_simple_iff hγ] at hlt ⊢
  obtain ⟨hαi, hβlt⟩ := hlt
  have hγi : γ ≠ Finsupp.single i 1 := fun hγi ↦
    hαi (cs.eq_single_of_single_eq_smul_add_smul hα (cs.mem_posGeometricRoots.1 hβ).2.le ha
      hb.le (hγi ▸ hγab))
  have hσα := cs.geometricRepresentation_simple_mem_posGeometricRoots hα hαi
  have hσγ := cs.geometricRepresentation_simple_mem_posGeometricRoots hγ hγi
  rw [conjReflection_posGeometricRootsEquiv _ _ hα hσα,
    conjReflection_posGeometricRootsEquiv _ _ hγ hσγ]
  rw [conjReflection_posGeometricRootsEquiv _ _ hα hσα] at hβlt
  refine ⟨⟨hαi, Or.inr ?_⟩, hγi, ?_⟩ <;> by_cases hβi : β = Finsupp.single i 1
  · subst hβi
    exact lt_conj_of_eq_smul_add_smul_single o i h hγ ha hb hγab hγi hσα hσγ
  · have hσβ := cs.geometricRepresentation_simple_mem_posGeometricRoots hβ hβi
    rw [conjReflection_posGeometricRootsEquiv _ _ hβ hσβ] at hβlt
    exact (o.lt_and_lt_of_eq_smul_add_smul hσα hσβ hσγ ha hb
      (by rw [hγab, map_add, map_smul, map_smul]) (hβlt.resolve_left hβi)).1
  · exact Or.inl hβi
  · have hσβ := cs.geometricRepresentation_simple_mem_posGeometricRoots hβ hβi
    rw [conjReflection_posGeometricRootsEquiv _ _ hβ hσβ] at hβlt ⊢
    exact Or.inr (o.lt_and_lt_of_eq_smul_add_smul hσα hσβ hσγ ha hb
      (by rw [hγab, map_add, map_smul, map_smul]) (hβlt.resolve_left hβi)).2

/-- **Raising a least simple reflection.** If the simple reflection `s = sᵢ` is the least element
of the reflection order `≺`, then moving `s` to the top and comparing the other reflections after
conjugation by `s`, `t ≺' t' ↔ s t s ≺ s t' s` for `t, t' ≠ s`, gives a reflection order. -/
def upperConj (o : cs.ReflectionOrder) (i : I)
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt ⟨cs.simple i, cs.isReflection_simple i⟩ t) :
    cs.ReflectionOrder where
  lt := UpperConjLt o i
  isStrictTotalOrder := isStrictTotalOrder_upperConjLt o i
  lt_and_lt_of_eq_smul_add_smul hα hβ hγ _ _ ha hb hγab :=
    lt_and_lt_upperConjLt o i h hα hβ hγ ha hb hγab

/-- **Lowering a greatest simple reflection.** If the simple reflection `s = sᵢ` is the greatest
element of the reflection order `≺`, then moving `s` to the bottom and comparing the other
reflections after conjugation by `s`, `t ≺' t' ↔ s t s ≺ s t' s` for `t, t' ≠ s`, gives a
reflection order. -/
def lowerConj (o : cs.ReflectionOrder) (i : I)
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt t ⟨cs.simple i, cs.isReflection_simple i⟩) :
    cs.ReflectionOrder :=
  (o.reverse.upperConj i h).reverse

variable (o : cs.ReflectionOrder) (i : I)

/-- In `CoxeterSystem.ReflectionOrder.upperConj`, `sᵢ` is the greatest element, and the other
reflections are compared after conjugation by `sᵢ`. -/
theorem upperConj_lt_iff
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt ⟨cs.simple i, cs.isReflection_simple i⟩ t)
    (t t' : {t : W | cs.IsReflection t}) :
    (o.upperConj i h).lt t t' ↔ (t : W) ≠ cs.simple i ∧
      ((t' : W) = cs.simple i ∨
        o.lt (cs.conjReflection (cs.simple i) t) (cs.conjReflection (cs.simple i) t')) :=
  Iff.rfl

/-- In `CoxeterSystem.ReflectionOrder.lowerConj`, `sᵢ` is the least element, and the other
reflections are compared after conjugation by `sᵢ`. -/
theorem lowerConj_lt_iff
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt t ⟨cs.simple i, cs.isReflection_simple i⟩)
    (t t' : {t : W | cs.IsReflection t}) :
    (o.lowerConj i h).lt t t' ↔ (t' : W) ≠ cs.simple i ∧
      ((t : W) = cs.simple i ∨
        o.lt (cs.conjReflection (cs.simple i) t) (cs.conjReflection (cs.simple i) t')) :=
  Iff.rfl

/-- The simple reflection `sᵢ` is the greatest element of
`CoxeterSystem.ReflectionOrder.upperConj`. -/
theorem upperConj_lt_simple
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt ⟨cs.simple i, cs.isReflection_simple i⟩ t)
    {t : {t : W | cs.IsReflection t}} (ht : (t : W) ≠ cs.simple i) :
    (o.upperConj i h).lt t ⟨cs.simple i, cs.isReflection_simple i⟩ :=
  ⟨ht, Or.inl rfl⟩

/-- The simple reflection `sᵢ` is the least element of
`CoxeterSystem.ReflectionOrder.lowerConj`. -/
theorem simple_lt_lowerConj
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt t ⟨cs.simple i, cs.isReflection_simple i⟩)
    {t : {t : W | cs.IsReflection t}} (ht : (t : W) ≠ cs.simple i) :
    (o.lowerConj i h).lt ⟨cs.simple i, cs.isReflection_simple i⟩ t :=
  ⟨ht, Or.inl rfl⟩

/-- **Lowering undoes raising**: `CoxeterSystem.ReflectionOrder.lowerConj` is inverse to
`CoxeterSystem.ReflectionOrder.upperConj`. -/
theorem lowerConj_upperConj
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt ⟨cs.simple i, cs.isReflection_simple i⟩ t) :
    (o.upperConj i h).lowerConj i (fun _ ht ↦ o.upperConj_lt_simple i h ht) = o := by
  ext t t'
  simp only [lowerConj_lt_iff, upperConj_lt_iff, conjReflection_simple_conjReflection_simple,
    ne_eq, coe_conjReflection_eq_self_iff]
  constructor
  · rintro ⟨ht', ht | ⟨-, ht'' | hlt⟩⟩
    · rw [(Subtype.ext ht : t = ⟨cs.simple i, cs.isReflection_simple i⟩)]
      exact h t' ht'
    · exact absurd ht'' ht'
    · exact hlt
  · intro hlt
    have ht' : (t' : W) ≠ cs.simple i := by
      intro ht'
      rw [(Subtype.ext ht' : t' = ⟨cs.simple i, cs.isReflection_simple i⟩)] at hlt
      by_cases ht : (t : W) = cs.simple i
      · rw [(Subtype.ext ht : t = ⟨cs.simple i, cs.isReflection_simple i⟩)] at hlt
        exact Std.Irrefl.irrefl (r := o.lt) _ hlt
      · exact Std.Irrefl.irrefl (r := o.lt) _ (_root_.trans hlt (h t ht))
    by_cases ht : (t : W) = cs.simple i
    · exact ⟨ht', Or.inl ht⟩
    · exact ⟨ht', Or.inr ⟨ht, Or.inr hlt⟩⟩

/-- **Raising undoes lowering**: `CoxeterSystem.ReflectionOrder.upperConj` is inverse to
`CoxeterSystem.ReflectionOrder.lowerConj`. -/
theorem upperConj_lowerConj
    (h : ∀ t : {t : W | cs.IsReflection t}, (t : W) ≠ cs.simple i →
      o.lt t ⟨cs.simple i, cs.isReflection_simple i⟩) :
    (o.lowerConj i h).upperConj i (fun _ ht ↦ o.simple_lt_lowerConj i h ht) = o := by
  have := congrArg reverse (o.reverse.lowerConj_upperConj i h)
  rwa [reverse_reverse] at this

/-- For the lexicographic reflection order, the simple reflection of the least index is the
greatest element: every other normalised positive root has a smaller coefficient there. -/
theorem lex_lt_simple [LinearOrder I] {i : I} (hi : ∀ j, i ≤ j)
    {t : {t : W | cs.IsReflection t}} (ht : (t : W) ≠ cs.simple i) :
    (lex cs).lt t ⟨cs.simple i, cs.isReflection_simple i⟩ := by
  obtain ⟨⟨β, hβ⟩, rfl⟩ := cs.posGeometricRootsEquiv.surjective t
  rw [ne_eq, coe_posGeometricRootsEquiv, cs.reflectionOfRoot_eq_simple_iff hβ] at ht
  obtain ⟨hβr, hβp⟩ := cs.mem_posGeometricRoots.1 hβ
  rw [← posGeometricRootsEquiv_single, lex_lt_iff, Finsupp.degree_single, inv_one, one_smul]
  -- the coefficients of `β` away from `i` have positive sum
  have herase : 0 < β.erase i := by
    refine lt_of_le_of_ne (fun j ↦ ?_) fun h0 ↦ ht ?_
    · rw [Finsupp.erase_apply]
      split_ifs
      · exact le_rfl
      · exact hβp.le j
    · refine (cs.eq_single_or_eq_neg_single_of_mem_geometricRoots hβr fun j hj ↦ ?_).resolve_right
        fun hneg ↦ (Finsupp.single_nonneg.mpr zero_le_one).not_gt (neg_pos.1 (hneg ▸ hβp))
      simpa [Finsupp.erase_apply, hj] using congrArg (· j) h0.symm
  have hdeg : β.degree = (β.erase i).degree + β i := by
    conv_lhs => rw [← Finsupp.erase_add_single i β]
    rw [map_add, Finsupp.degree_single]
  have hpos := Finsupp.degree_pos herase
  have hβi : 0 ≤ β i := hβp.le i
  refine Finsupp.Lex.lt_iff.2 ⟨i, fun j hj ↦ absurd (hi j) (not_le.2 hj), ?_⟩
  rw [ofLex_toLex, ofLex_toLex, smul_apply, smul_eq_mul, Finsupp.single_eq_same,
    inv_mul_lt_one₀ (by linarith)]
  linarith

end ReflectionOrder

end CoxeterSystem
