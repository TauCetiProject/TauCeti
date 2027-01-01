/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function
import Mathlib.Data.Sym.Sym2

/-!
# Injectivity on a union, involutions, ranges of iterates and invariant sets of injective maps

* `Set.InjOn.union_of_disjoint_image`: a map injective on two sets with disjoint images is
  injective on their union.
* `Set.InjOn.setOf_exists_mem_eq_apply` and `Set.setOf_exists_mem_eq_empty_of_notMem_image`:
  the union of a family of sets over a singleton or empty fiber.
* `Set.MapsTo.preimage_eq_of_mapsTo_compl`: a map sending `s` into `t` and `sᶜ` into `tᶜ` has
  preimage `f ⁻¹' t = s`.
* `Set.MapsTo.image_eq_of_involutive`: an involution mapping a set into itself maps it onto
  itself.
* `Set.MapsTo.image_inter_eq_preimage_of_involutive`: such an involution carries `s ∩ t` onto
  `s ∩ f ⁻¹' t`.
* `Set.mapsTo_preimage_of_apply_eq`: a map compatible with maps `q` and `q'` to a common type
  carries preimages under `q` into preimages under `q'`.
* `Set.mem_univ_pi_sdiff_update_iff`: membership in `univ.pi A \ univ.pi (Function.update A k B)`.
* `Set.bijOn_preimage_iff`: a map restricts to a bijection from the preimage of `t` onto `t` if
  and only if it is injective on that preimage and `t` is contained in its range.
* `Set.BijOn.preimage_eq_of_injective`: an injective map carrying `s` bijectively onto `t` has
  `f ⁻¹' t = s`.
* `Set.BijOn.insert_exchange`: exchanging a point of the domain of a bijection for another point
  with the same image keeps a bijection.
* `Set.EqOn.eq_of_notMem`: functions that agree on `s` and both vanish off `s` are equal.
* `Set.exists_subset_one_side_of_involutive`: chooses a one-sided section above a set `S ⊆ range f`
  disjoint from the fixed points of an involution `conj`.
* `Set.exists_bijOn_disjoint_image_union_image_eq_preimage`: a map whose fibres are the pairs
  `{x, σ x}`, for a map `σ` without fixed points, has a set of representatives of the pairs over
  each set in its range.
* `Function.involutive_of_forall_apply_eq_iff`: such a map `σ` is an involution.
* `Function.Semiconj.surjective_of_forall_exists_iterate_mem_range`: let `f` intertwine a self-map
  `T` with an injective self-map `S`. If the ranges of the iterates of `T` stop, then `f` is
  surjective as soon as some iterate of `S` carries any given element into its range.
* `Function.Injective.mapsTo_of_eq_self`: an injective self-map fixing every point outside a
  set `K` maps `K` into itself.
* `Function.Injective.apply_mem_iff_of_eq_self`: such a map preserves membership in every set
  containing `K`.
* `Function.Injective.apply_notMem_pair`: an injective map sends a point other than `b` and `c`
  outside the pair `{f b, f c}`.
* `Function.eq_of_comp_eq_of_eqOn_compl`: two functions agreeing after precomposition with `f`
  and outside `Set.range f` are equal.
* `Function.eq_of_fst_invFunOn_eq`: for a map `G : α × β → γ` recording the second coordinate
  through `π : γ → β`, two points of `G '' K` with the same image under `π` whose preimages chosen
  by `invFunOn G K` have the same first coordinate are equal, by Mathlib's
  `Function.invFunOn_injOn_image`.
* `Function.Injective.extend_mem_of_notMem_image`: extending `f` along an injective map `e`
  with a fallback taking values in `V` outside `Set.range e` lands in `V` off `e '' K` whenever
  `Kᶜ ⊆ f ⁻¹' V`.
* `Function.Injective.val_mem_of_subset_insert`: an injective map into a set `T ⊆ insert z₀ S`
  sends every point other than a preimage of `z₀` into `S`.
* `Function.Injective.eq_of_apply_eq_of_range_inter_subset_singleton`: if `f` is injective,
  `range f ∩ range g ⊆ {z}`, `f x₀ = z`, and `f x = g y`, then `x = x₀`.
-/

public section

namespace Set

/-- If `f` maps `s` into `t` and the complement of `s` into the complement of `t`, then `s` is the
preimage of `t`. -/
theorem MapsTo.preimage_eq_of_mapsTo_compl {α β : Type*} {f : α → β} {s : Set α} {t : Set β}
    (h : MapsTo f s t) (hc : MapsTo f sᶜ tᶜ) : f ⁻¹' t = s :=
  ext fun _ ↦ h.mem_iff hc

variable {α β : Type*} {f : α → β} {s t : Set α}

/-- A map injective on two sets whose images are disjoint is injective on their union. -/
theorem InjOn.union_of_disjoint_image (hs : InjOn f s) (ht : InjOn f t)
    (h : Disjoint (f '' s) (f '' t)) : InjOn f (s ∪ t) :=
  (injOn_union h.of_image).2 ⟨hs, ht, fun _ hx _ hy hxy ↦
    disjoint_left.1 h (mem_image_of_mem f hx) (hxy ▸ mem_image_of_mem f hy)⟩

/-- If `f` is injective on `s` and `a ∈ s`, the union of the sets `A b` over
the fiber of `f a` in `s` is `A a`. -/
theorem InjOn.setOf_exists_mem_eq_apply {γ : Type*} (hf : InjOn f s) {a : α}
    (ha : a ∈ s) (A : α → Set γ) :
    {z | ∃ b ∈ s, f b = f a ∧ z ∈ A b} = A a := by
  ext z
  exact ⟨fun ⟨b, hb, h, hz⟩ ↦ hf hb ha h ▸ hz, fun hz ↦ ⟨a, ha, rfl, hz⟩⟩

/-- If `y` lies outside `f '' s`, the union of the sets `A b` over the fiber of `y`
in `s` is empty. -/
theorem setOf_exists_mem_eq_empty_of_notMem_image {γ : Type*} {y : β} (hy : y ∉ f '' s)
    (A : α → Set γ) : {z | ∃ b ∈ s, f b = y ∧ z ∈ A b} = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro z ⟨b, hb, h, _⟩
  exact hy ⟨b, hb, h⟩

/-- An involution mapping a set into itself maps it onto itself. -/
theorem MapsTo.image_eq_of_involutive {f : α → α} {s : Set α} (hf : Function.Involutive f)
    (h : MapsTo f s s) : f '' s = s :=
  h.image_subset.antisymm fun x hx => ⟨f x, h hx, hf x⟩

/-- An involution mapping a set `s` into itself carries `s ∩ t` onto `s ∩ f ⁻¹' t`. -/
theorem MapsTo.image_inter_eq_preimage_of_involutive {f : α → α} {s : Set α}
    (hf : Function.Involutive f) (h : MapsTo f s s) : f '' (s ∩ t) = s ∩ f ⁻¹' t := by
  have hs : f ⁻¹' s = s := by rw [← hf.image_eq_preimage_symm, h.image_eq_of_involutive hf]
  rw [hf.image_eq_preimage_symm, preimage_inter, hs]

/-- A map `f` compatible with maps `q` and `q'` to a common type, that is with `q' ∘ f = q`,
carries preimages under `q` into preimages under `q'`. -/
theorem mapsTo_preimage_of_apply_eq {γ : Type*} (f : α → β) {q : α → γ} {q' : β → γ}
    (hf : ∀ x, q' (f x) = q x) (S : Set γ) : MapsTo f (q ⁻¹' S) (q' ⁻¹' S) :=
  fun x hx ↦ by rw [mem_preimage, hf]; exact hx

/-- Removing from a full product `univ.pi A` the subproduct with coordinate `k` updated to `B`
leaves the tuples in `univ.pi A` whose `k`-th coordinate lies outside `B`. -/
theorem mem_univ_pi_sdiff_update_iff {ι : Type*} [DecidableEq ι] {γ : ι → Type*}
    (A : ∀ i, Set (γ i)) (k : ι) (B : Set (γ k)) {x : ∀ i, γ i} :
    x ∈ univ.pi A \ univ.pi (Function.update A k B) ↔ (∀ i, x i ∈ A i) ∧ x k ∉ B := by
  rw [mem_sdiff, mem_univ_pi, mem_univ_pi]
  refine and_congr_right fun hx ↦ not_congr ?_
  refine ⟨fun h ↦ by simpa only [Function.update_self] using h k, fun h i ↦ ?_⟩
  rcases eq_or_ne i k with rfl | hik
  · simpa only [Function.update_self] using h
  · simpa only [Function.update_of_ne hik] using hx i

/-- A map restricts to a bijection from the preimage of `t` onto `t` if and only if it is
injective on that preimage and `t` is contained in its range. -/
theorem bijOn_preimage_iff {t : Set β} :
    BijOn f (f ⁻¹' t) t ↔ InjOn f (f ⁻¹' t) ∧ t ⊆ range f :=
  ⟨fun h ↦ ⟨h.injOn, h.surjOn.trans (image_subset_range _ _)⟩, fun ⟨hinj, hsub⟩ ↦ by
    simpa only [image_preimage_eq_of_subset hsub] using hinj.bijOn_image⟩

/-- An injective map carrying `s` bijectively onto `t` has `f ⁻¹' t = s`. -/
theorem BijOn.preimage_eq_of_injective {t : Set β} (h : BijOn f s t)
    (hf : Function.Injective f) : f ⁻¹' t = s := by
  rw [← h.image_eq, preimage_image_eq _ hf]

-- `Insert.insert`, since `insert` would resolve to `Set.BijOn.insert` in this namespace.
/-- Exchanging the point `a` of a domain `insert a s` of a bijection for a point `b` with the same
image keeps a bijection onto the same set. -/
theorem BijOn.insert_exchange {t : Set β} {a b : α} (h : BijOn f (Insert.insert a s) t)
    (ha : a ∉ s) (hf : f b = f a) : BijOn f (Insert.insert b s) t := by
  have hb : b ∉ s := fun hb ↦ ha (h.injOn (mem_insert_of_mem a hb) (mem_insert a s) hf ▸ hb)
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · rintro x (rfl | hx)
    · exact hf ▸ h.mapsTo (mem_insert a s)
    · exact h.mapsTo (mem_insert_of_mem a hx)
  · rw [injOn_insert hb, hf]
    exact (injOn_insert ha).mp h.injOn
  · obtain ⟨x, hx, rfl⟩ := h.surjOn hy
    rcases hx with rfl | hx
    · exact ⟨b, mem_insert b s, hf⟩
    · exact ⟨x, mem_insert_of_mem b hx, rfl⟩

/-- Functions that agree on `s` and are both one off `s` are equal. -/
@[to_additive EqOn.eq_of_notMem
  /-- Functions that agree on `s` and both vanish off `s` are equal. -/]
theorem EqOn.eq_of_one_off [One β] {g : α → β} (hfg : EqOn f g s) (hf : ∀ x ∉ s, f x = 1)
    (hg : ∀ x ∉ s, g x = 1) : f = g :=
  funext fun x ↦ by
    by_cases hx : x ∈ s
    · exact hfg hx
    · rw [hf x hx, hg x hx]

/-- Given a map `f : α → β`, an involution `conj : β → β`, and a set `S ⊆ range f` disjoint from
the fixed points of `conj`, there exists `V : Set α` choosing exactly one preimage above each
conjugate pair `{w, conj w}` (`w ∈ S`). -/
theorem exists_subset_one_side_of_involutive {S : Set β} (hf : S ⊆ range f) {conj : β → β}
    (hconj : Function.Involutive conj) (hS : ∀ w ∈ S, conj w ≠ w) :
    ∃ V : Set α, (∀ u ∈ V, f u ∈ S) ∧ InjOn f V ∧
      (∀ w ∈ f '' V, conj w ∉ f '' V) ∧ S ∪ conj '' S = f '' V ∪ conj '' (f '' V) := by
  let pair : α → Sym2 β := fun u ↦ s(f u, conj (f u))
  obtain ⟨V, hV, hbij⟩ := exists_subset_bijOn (f ⁻¹' S) pair
  have hcover : ∀ w ∈ S, ∃ v ∈ V, f v = w ∨ f v = conj w := fun w hw ↦ by
    obtain ⟨u, rfl⟩ := hf hw
    obtain ⟨v, hv, hp⟩ := hbij.surjOn (mem_image_of_mem pair hw)
    rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨v, hv, .inl h1⟩
    · exact ⟨v, hv, .inr h1⟩
  have hinj : InjOn f V := InjOn.of_comp (g := fun w : β ↦ s(w, conj w)) hbij.injOn
  refine ⟨V, fun _ hu ↦ hV hu, hinj, ?_, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have hp : pair v = pair u := by simp only [pair, hvu, hconj (f u), Sym2.eq_swap]
    exact hS (f u) (hV hu) (hvu.symm.trans (congrArg f (hbij.injOn hv hu hp)))
  · rintro w (hw | ⟨w', hw', rfl⟩)
    · obtain ⟨v, hv, h1 | h2⟩ := hcover w hw
      · exact .inl ⟨v, hv, h1⟩
      · exact .inr ⟨f v, ⟨v, hv, rfl⟩, by rw [h2, hconj]⟩
    · obtain ⟨v, hv, h1 | h2⟩ := hcover w' hw'
      · exact .inr ⟨f v, ⟨v, hv, rfl⟩, h1 ▸ rfl⟩
      · exact .inl ⟨v, hv, h2⟩
  · rintro w (⟨v, hv, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
    · exact .inl (hV hv)
    · exact .inr ⟨f v, hV hv, rfl⟩

/-- **Representatives of the fibres of a two-to-one map.** Let the fibres of `f : α → β` be the
pairs `{x, σ x}`, for a map `σ` without fixed points. Then every set `B` in the range of `f` is
the bijective image of a set `T`, and the preimage of `B` is the disjoint union of `T` and its
image under `σ`. -/
theorem exists_bijOn_disjoint_image_union_image_eq_preimage {σ : α → α} {B : Set β}
    (hf : ∀ x y, f x = f y ↔ x = y ∨ x = σ y) (hσ : ∀ x, σ x ≠ x) (hB : B ⊆ range f) :
    ∃ T : Set α, BijOn f T B ∧ Disjoint T (σ '' T) ∧ T ∪ σ '' T = f ⁻¹' B := by
  obtain ⟨T, -, hT⟩ := SurjOn.exists_bijOn_subset (s := univ) fun b hb ↦ by
    simpa using hB hb
  have hfσ (x : α) : f (σ x) = f x := (hf (σ x) x).mpr (Or.inr rfl)
  refine ⟨T, hT, disjoint_left.mpr ?_, Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · rintro _ ht' ⟨t, ht, rfl⟩
    exact hσ t (hT.injOn ht' ht (hfσ t))
  · rintro (hx | ⟨t, ht, rfl⟩)
    · exact hT.mapsTo hx
    · exact mem_preimage.mpr (hfσ t ▸ hT.mapsTo ht)
  · obtain ⟨t, ht, htx⟩ := hT.surjOn hx
    obtain rfl | rfl := (hf x t).mp htx.symm
    · exact Or.inl ht
    · exact Or.inr ⟨t, ht, rfl⟩

end Set

open Set

namespace Function

/-- A map `σ` without fixed points such that the fibres of a map `f` are the pairs `{x, σ x}` is
an involution: `σ (σ x)` lies in the fibre of `x` and is not `σ x`. -/
theorem involutive_of_forall_apply_eq_iff {α β : Type*} {f : α → β} {σ : α → α}
    (hf : ∀ x y, f x = f y ↔ x = y ∨ x = σ y) (hσ : ∀ x, σ x ≠ x) : Involutive σ := fun x ↦
  ((hf _ _).mp (((hf (σ (σ x)) (σ x)).mpr (Or.inr rfl)).trans
    ((hf (σ x) x).mpr (Or.inr rfl)))).resolve_right (hσ (σ x))

/-- Two functions agreeing after precomposition with `f` and outside `Set.range f` are equal. -/
theorem eq_of_comp_eq_of_eqOn_compl {ι : Sort*} {α β : Type*} (f : ι → α) {g₁ g₂ : α → β}
    (h₁ : g₁ ∘ f = g₂ ∘ f) (h₂ : EqOn g₁ g₂ (range f)ᶜ) : g₁ = g₂ :=
  (eqOn_univ g₁ g₂).mp <| union_compl_self (range f) ▸ (eqOn_range.mpr h₁).union h₂

/-- **Points of an image determined by the first coordinate of their chosen preimages.** Let
`G : α × β → γ` record the second coordinate of its argument, `π (G s) = s.2`. Two points of
`G '' K` with the same image under `π`, whose preimages chosen in `K` by `invFunOn G K` have the
same first coordinate, are equal. -/
theorem eq_of_fst_invFunOn_eq {α β γ : Type*} [Nonempty (α × β)] {G : α × β → γ} {π : γ → β}
    (hG : ∀ s, π (G s) = s.2) {K : Set (α × β)} {e e' : γ} (he : e ∈ G '' K)
    (he' : e' ∈ G '' K) (hfst : (invFunOn G K e).1 = (invFunOn G K e').1) (hsnd : π e = π e') :
    e = e' :=
  -- The chosen preimages also have the same second coordinate, `π e = π e'`.
  invFunOn_injOn_image G K he he' <| Prod.ext hfst <| by
    rw [← hG (invFunOn G K e), ← hG (invFunOn G K e'), invFunOn_eq he, invFunOn_eq he', hsnd]

/-- Let `f : α → β` intertwine a self-map `T` of `α` with an injective self-map `S` of `β`, and
suppose that the decreasing chain of the ranges of the iterates of `T` stops. If every element of
`β` is carried into the range of `f` by some iterate of `S`, then `f` is surjective. -/
theorem Semiconj.surjective_of_forall_exists_iterate_mem_range {α β : Type*} {f : α → β}
    {T : α → α} {S : β → β} (hf : Semiconj f T S) (hT : ∃ n, range T^[n + 1] = range T^[n])
    (hS : Injective S) (hsurj : ∀ y, ∃ k, S^[k] y ∈ range f) : Surjective f := by
  intro y
  obtain ⟨n, hn⟩ := hT
  obtain ⟨k, x, hx⟩ := hsurj y
  have hs : SurjOn T (range T^[n]) (range T^[n]) := by
    rw [SurjOn, ← range_comp, ← iterate_succ', hn]
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hs.iterate k (mem_range_self x)
  refine ⟨z, hS.iterate n (hS.iterate k ?_)⟩
  rw [← (hf.iterate_right n).eq, ← (hf.iterate_right k).eq, hz, (hf.iterate_right n).eq, hx,
    ← iterate_add_apply, ← iterate_add_apply, add_comm]

namespace Injective

/-- Extending `f : α → γ` along an injective map `e : α → β` with fallback `g' : β → γ` lands in
`V` at every `z ∉ e '' K` provided `Kᶜ ⊆ f ⁻¹' V` and `g'` takes values in `V` outside
`Set.range e`. -/
theorem extend_mem_of_notMem_image {α β γ : Type*} {e : α → β} (he : Injective e)
    (f : α → γ) (g' : β → γ) {V : Set γ} {K : Set α} {z : β}
    (hKV : Kᶜ ⊆ f ⁻¹' V) (hg' : ∀ y ∉ range e, g' y ∈ V) (hz : z ∉ e '' K) :
    extend e f g' z ∈ V := by
  by_cases hze : z ∈ range e
  · obtain ⟨x, rfl⟩ := hze
    rw [he.extend_apply]
    exact hKV fun hx => hz (mem_image_of_mem e hx)
  · rw [extend_apply' f g' z hze]
    exact hg' z hze

/-- An injective map fixing every point outside `K` maps `K` into itself. -/
theorem mapsTo_of_eq_self {α : Type*} {f : α → α} (hf : Injective f) {K : Set α}
    (h : ∀ p ∉ K, f p = p) : MapsTo f K K := by
  have hs : SurjOn f Kᶜ Kᶜ := fun p hp ↦ ⟨p, hp, h p hp⟩
  simpa using hs.mapsTo_compl hf

/-- An injective map fixing every point outside `K` preserves membership in every set `s`
containing `K`. -/
theorem apply_mem_iff_of_eq_self {α : Type*} {f : α → α} (hf : Injective f) {K s : Set α}
    (h : ∀ p ∉ K, f p = p) (hKs : K ⊆ s) (x : α) : f x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ K
  · exact iff_of_true (hKs (hf.mapsTo_of_eq_self h hx)) (hKs hx)
  · rw [h x hx]

/-- An injective map sends a point other than `b` and `c` outside the pair `{f b, f c}`. -/
theorem apply_notMem_pair {α : Sort*} {β : Type*} {f : α → β} (hf : Injective f) {a b c : α}
    (hb : a ≠ b) (hc : a ≠ c) : f a ∉ ({f b, f c} : Set β) := by
  simp [hf.ne hb, hf.ne hc]

/-- An injective map `e` into a set `T ⊆ insert z₀ S` with `e a₀ = z₀` sends every `a ≠ a₀`
into `S`. -/
theorem val_mem_of_subset_insert {α : Sort*} {β : Type*} {T S : Set β} {z₀ : β} {e : α → T}
    (he : Injective e) (hT : T ⊆ insert z₀ S) {a₀ a : α} (he₀ : (e a₀).val = z₀)
    (ha : a ≠ a₀) : (e a).val ∈ S :=
  mem_of_mem_insert_of_ne (hT (e a).property) fun h ↦ ha (he (Subtype.ext (h.trans he₀.symm)))

/-- If `f` is injective, `range f ∩ range g ⊆ {z}`, `f x₀ = z`, and `f x = g y`, then `x = x₀`. -/
theorem eq_of_apply_eq_of_range_inter_subset_singleton {α β : Sort*} {γ : Type*}
    {f : α → γ} {g : β → γ} (hf : Injective f) {z : γ} {x₀ x : α} {y : β}
    (hfg : range f ∩ range g ⊆ {z}) (hx₀ : f x₀ = z) (h : f x = g y) : x = x₀ :=
  hf ((mem_singleton_iff.mp (hfg ⟨mem_range_self x, h ▸ mem_range_self y⟩)).trans hx₀.symm)

end Function.Injective
