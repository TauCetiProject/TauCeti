/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-!
# The kernel and range of a product or coproduct of linear maps

Mathlib identifies the kernel of `f.prod g : M → M₂ × M₃` with `ker f ⊓ ker g`
(`LinearMap.ker_prod`). This file records the membership criterion that this gives and the two
inclusions of `ker (f.prod g)` into the kernels of the components.

It also computes the range of `P.prod d₁` when `d₁` is the second map of a complex
`G --d₀--> B --d₁--> C` (so `d₁ ∘ d₀ = 0`) and `P ∘ d₀` is onto: then `ker P ⊔ ker d₁ = ⊤`, and
Mathlib's `LinearMap.range_prod_eq` gives the range `⊤ × range d₁`.

For arbitrary `f` and `g` the range of `f.prod g` lies in `⊤ × range g`, and it fills this subspace
up to vectors `(t, 0)` with `t` in a submodule `T` exactly when `f (ker g) ⊔ T = ⊤`. This is how an
operator, corrected by the directions of `T`, is solved under finitely many side conditions `g`.

Finally, the kernel of `f.coprod g : M × M₂ → M₃` is the module of relations `f x + g y = 0`
between the two maps. For injective `f` and `g` such a relation is determined by the common value
`f x = -g y`, so the kernel is `range f ⊓ range g`.

## Main results

* `LinearMap.mem_ker_prod`: `x ∈ ker (f.prod g)` exactly when `f x = 0` and `g x = 0`.
* `LinearMap.ker_prod_le_ker_left`, `LinearMap.ker_prod_le_ker_right`: the kernel of `f.prod g`
  lies in the kernels of `f` and of `g`.
* `LinearMap.ker_sup_ker_eq_top_of_surjective_comp`: if `d₁ ∘ d₀ = 0` and `P ∘ d₀` is onto, then
  `ker P ⊔ ker d₁ = ⊤`.
* `LinearMap.range_prod_eq_prod_top_range`: under the same hypotheses, the range of `P.prod d₁` is
  `⊤ × range d₁`.
* `LinearMap.range_prod_sup_prod_bot_eq_iff`: the range of `f.prod g` and `T × 0` together span
  `⊤ × range g` exactly when `f (ker g)` and `T` together span the target of `f`.
* `LinearMap.range_prod_comp_sup_prod_bot_eq_top`: if the range of `f.prod g` and `T × 0` span
  `⊤ × N` and `k` maps `N` onto its target, the range of `f.prod (k ∘ g)` and `T × 0` span
  everything.
* `LinearMap.comap_inl_range_prod`: `f (ker g)` is the preimage of the range of `f.prod g` under
  the inclusion of the first factor.
* `LinearMap.kerCoprodEquivOfInjective`: for injective `f` and `g`, the kernel of `f.coprod g` is
  `range f ⊓ range g`.
* `TauCeti.Submodule.span_singleton_one_zero_eq_fst`: in `R × M` the first factor `R × 0`, the
  kernel of the second projection, is spanned by `(1, 0)`.
-/

public section

namespace LinearMap

variable {R M M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂]
  [Module R M₂] [AddCommMonoid M₃] [Module R M₃]

/-- A vector lies in the kernel of `f.prod g` exactly when both `f` and `g` vanish on it. -/
theorem mem_ker_prod {f : M →ₗ[R] M₂} {g : M →ₗ[R] M₃} {x : M} :
    x ∈ ker (f.prod g) ↔ f x = 0 ∧ g x = 0 := by
  rw [ker_prod, Submodule.mem_inf, mem_ker, mem_ker]

/-- The kernel of `f.prod g` lies in the kernel of `f`. -/
theorem ker_prod_le_ker_left (f : M →ₗ[R] M₂) (g : M →ₗ[R] M₃) : ker (f.prod g) ≤ ker f :=
  (ker_prod f g).trans_le inf_le_left

/-- The kernel of `f.prod g` lies in the kernel of `g`. -/
theorem ker_prod_le_ker_right (f : M →ₗ[R] M₂) (g : M →ₗ[R] M₃) : ker (f.prod g) ≤ ker g :=
  (ker_prod f g).trans_le inf_le_right

/-- The vectors `x` with `(x, 0)` in the range of the augmented map `f.prod g` are the values of `f`
on the kernel of `g`. -/
theorem comap_inl_range_prod (f : M →ₗ[R] M₂) (g : M →ₗ[R] M₃) :
    (range (f.prod g)).comap (inl R M₂ M₃) = (ker g).map f := by
  ext x
  simp [and_comm]

/-- **Weakening the side conditions of an augmented map.** Suppose that the range of `f.prod g` and
`T × 0` together span `M₂ × N`, and that `k` maps `N` onto its target. Then the range of
`f.prod (k ∘ g)` and `T × 0` together span everything. -/
theorem range_prod_comp_sup_prod_bot_eq_top {P : Type*} [AddCommMonoid P] [Module R P]
    {f : M →ₗ[R] M₂} {g : M →ₗ[R] M₃} {T : Submodule R M₂} {N : Submodule R M₃}
    {k : M₃ →ₗ[R] P} (h : range (f.prod g) ⊔ T.prod ⊥ = (⊤ : Submodule R M₂).prod N)
    (hk : N.map k = ⊤) :
    range (f.prod (k ∘ₗ g)) ⊔ T.prod ⊥ = ⊤ := by
  -- The image of `h` under `id × k`.
  simpa only [Submodule.map_sup, ← range_comp, prodMap_comp_prod, prodMap_map_prod,
    Submodule.map_id, Submodule.map_bot, id_comp, hk, Submodule.prod_top] using
    congrArg (Submodule.map (LinearMap.id.prodMap k)) h

section Ring

variable {R : Type*} [Ring R] {G B A C : Type*} [AddCommGroup G] [Module R G] [AddCommGroup B]
  [Module R B] [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] {d₀ : G →ₗ[R] B}
  {d₁ : B →ₗ[R] C} {P : B →ₗ[R] A}

/-- If `d₁ ∘ d₀ = 0` and `P ∘ d₀` is onto, every vector is a sum of an element of `ker P` and an
element of `ker d₁`; indeed `b = (b - d₀ g) + d₀ g` for any `g` with `P (d₀ g) = P b`. -/
theorem ker_sup_ker_eq_top_of_surjective_comp (h : d₁ ∘ₗ d₀ = 0)
    (hP : Function.Surjective (P ∘ₗ d₀)) : ker P ⊔ ker d₁ = ⊤ := by
  refine eq_top_iff.2 fun b _ ↦ ?_
  obtain ⟨g, hg⟩ := hP (P b)
  rw [← sub_add_cancel b (d₀ g)]
  refine Submodule.add_mem_sup (mem_ker.2 ?_) (mem_ker.2 (LinearMap.congr_fun h g))
  rw [map_sub, ← comp_apply, hg, sub_self]

/-- If `d₁ ∘ d₀ = 0` and `P ∘ d₀` is onto, the range of `P.prod d₁` is `⊤ × range d₁`. -/
theorem range_prod_eq_prod_top_range (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Surjective (P ∘ₗ d₀)) :
    range (P.prod d₁) = (⊤ : Submodule R A).prod (range d₁) := by
  rw [range_prod_eq (ker_sup_ker_eq_top_of_surjective_comp h hP),
    range_eq_top.2 (Function.Surjective.of_comp (f := P) hP)]

/-- **The range of an augmented map, up to a subspace of the first factor.** The range of
`f.prod g` and `T × 0` together span `A × range g`, the largest possible subspace, exactly when the
values of `f` on the kernel of `g` and `T` together span `A`. -/
theorem range_prod_sup_prod_bot_eq_iff {f : B →ₗ[R] A} {g : B →ₗ[R] C}
    {T : Submodule R A} :
    range (f.prod g) ⊔ T.prod ⊥ = (⊤ : Submodule R A).prod (range g) ↔
      (ker g).map f ⊔ T = ⊤ := by
  constructor
  · refine fun h ↦ Submodule.eq_top_iff'.2 fun x ↦ ?_
    have hx : (x, (0 : C)) ∈ range (f.prod g) ⊔ T.prod ⊥ := h ▸ ⟨trivial, zero_mem _⟩
    obtain ⟨_, ⟨m, rfl⟩, ⟨t, b⟩, ⟨ht, hb⟩, hmt⟩ := Submodule.mem_sup.1 hx
    obtain rfl : b = 0 := hb
    exact Submodule.mem_sup.2 ⟨f m, Submodule.mem_map_of_mem (mem_ker.2 (by
      simpa using congrArg Prod.snd hmt)), t, ht, congrArg Prod.fst hmt⟩
  · refine fun h ↦ le_antisymm (sup_le ?_ (Submodule.prod_mono le_top bot_le)) ?_
    · rintro _ ⟨m, rfl⟩
      exact ⟨trivial, mem_range_self g m⟩
    · rintro ⟨x, _⟩ ⟨-, m, rfl⟩
      -- Correct `m` within the kernel of `g`, up to an element of `T`.
      obtain ⟨_, ⟨k, hk, rfl⟩, t, ht, hkt⟩ := Submodule.mem_sup.1 (h ▸ trivial :
        x - f m ∈ (ker g).map f ⊔ T)
      refine Submodule.mem_sup.2 ⟨_, mem_range_self _ (m + k), (t, 0), ⟨ht, rfl⟩, Prod.ext ?_ ?_⟩
      · simp [add_assoc, hkt]
      · simp [mem_ker.1 hk]

/-- **The relations between two injective linear maps are the intersection of their ranges**: for
injective `f` and `g`, a pair `(x, y)` with `f x + g y = 0` is determined by the vector
`f x = -g y`, and every vector of `range f ⊓ range g` arises. -/
noncomputable def kerCoprodEquivOfInjective {f : G →ₗ[R] A} {g : B →ₗ[R] A}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ker (f.coprod g) ≃ₗ[R] ↥(range f ⊓ range g) :=
  LinearEquiv.ofBijective
    ((f ∘ₗ fst R G B ∘ₗ (ker (f.coprod g)).subtype).codRestrict (range f ⊓ range g) fun x ↦
      ⟨mem_range_self _ _, -x.val.2, by
        have hx : f x.val.1 + g x.val.2 = 0 := mem_ker.1 x.property
        simpa using (eq_neg_of_add_eq_zero_left hx).symm⟩) <| by
    constructor
    · intro x y hxy
      have h₁ : x.val.1 = y.val.1 := hf (congrArg Subtype.val hxy)
      have hx : f x.val.1 + g x.val.2 = 0 := mem_ker.1 x.property
      have hy : f y.val.1 + g y.val.2 = 0 := mem_ker.1 y.property
      exact Subtype.ext (Prod.ext h₁ (hg (add_left_cancel (hx.trans (h₁ ▸ hy.symm)))))
    · rintro ⟨_, ⟨x, rfl⟩, y, hy⟩
      exact ⟨⟨(x, -y), by simp [hy]⟩, rfl⟩

@[simp]
theorem coe_kerCoprodEquivOfInjective_apply {f : G →ₗ[R] A} {g : B →ₗ[R] A}
    (hf : Function.Injective f) (hg : Function.Injective g) (x : ker (f.coprod g)) :
    (kerCoprodEquivOfInjective hf hg x : A) = f x.val.1 :=
  (rfl)

end Ring

end LinearMap

namespace TauCeti

/-- The first factor `R × 0` of `R × M`, the kernel of the second projection, is spanned by
`(1, 0)`. -/
@[simp]
theorem Submodule.span_singleton_one_zero_eq_fst (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] : Submodule.span R {((1, 0) : R × M)} = Submodule.fst R R M := by
  ext w
  rw [Submodule.mem_span_singleton, Submodule.mem_fst]
  refine ⟨?_, fun hw ↦ ⟨w.1, Prod.ext (by simp) (by simp [hw])⟩⟩
  rintro ⟨c, rfl⟩
  simp

end TauCeti
