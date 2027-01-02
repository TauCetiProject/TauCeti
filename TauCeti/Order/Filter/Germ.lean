/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Order.Filter.Germ.Algebra
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Algebras of germs

Composition along a map or germ tending to a filter is a ring or algebra homomorphism on germs.
For germs of algebra-valued functions this file uses Mathlib's pointwise algebra structure
`Filter.Germ.instAlgebra` and the projection `Filter.Germ.coeAlgHom`, so subalgebras of germs
retain the same scalars as their representatives. Along a nontrivial filter the
canonical map into germs is a local homomorphism, and constant germs of regular elements remain
regular.

The file also gives the basic categorical laws for `Filter.Germ.compTendsto'`
(`Filter.Germ.Tendsto.compTendsto'`, `Filter.Germ.compTendsto'_id`,
`Filter.Germ.compTendsto'_assoc`, `Filter.Germ.eq_of_compTendsto'_eq_id`), the monoid
`Filter.Germ.End l` of germs along `l` of self-maps tending to `l` under composition, the
equality criterion for Mathlib's reduced product `Filter.Product`
(`Filter.productSetoid_apply`, `Filter.Product.coe_eq_coe`), and the analogous equivalence
relation on families defined on a set of the filter (`Filter.partialSectionSetoid`).
-/

public section

namespace Filter.Germ

/-- Composition of germs along a map tending to the target filter, as a ring homomorphism. -/
def compTendstoRingHom {α β R : Type*} [Semiring R] {l : Filter α} {l' : Filter β}
    (f : α → β) (hf : Tendsto f l l') : Germ l' R →+* Germ l R where
  toFun s := s.compTendsto f hf
  map_one' := const_compTendsto (1 : R) hf
  map_mul' s t := by
    -- On representatives, composition preserves pointwise multiplication by definition.
    exact inductionOn₂ s t fun _ _ ↦ rfl
  map_zero' := const_compTendsto (0 : R) hf
  map_add' s t := by
    -- On representatives, composition preserves pointwise addition by definition.
    exact inductionOn₂ s t fun _ _ ↦ rfl

/-- The ring homomorphism on germs acts by composition. -/
@[simp]
theorem compTendstoRingHom_apply {α β R : Type*} [Semiring R]
    {l : Filter α} {l' : Filter β} (f : α → β) (hf : Tendsto f l l') (s : Germ l' R) :
    compTendstoRingHom (R := R) f hf s = s.compTendsto f hf := (rfl)

variable {α R A : Type*} {l : Filter α}
  [CommSemiring R] [Semiring A] [Algebra R A]

/-- The scalar map to germs is represented by the pointwise scalar map. -/
theorem algebraMap_eq (r : R) :
    algebraMap R (Germ l A) r = (fun _ : α ↦ algebraMap R A r : Germ l A) := (rfl)

/-- Composition of algebra-valued germs along a germ tending to the target filter, as an algebra
homomorphism. -/
def compTendsto'AlgHom {β : Type*} {l' : Filter β} (g : Germ l β) (hg : g.Tendsto l') :
    Germ l' A →ₐ[R] Germ l A where
  toFun f := f.compTendsto' g hg
  map_one' := const_compTendsto' (1 : A) hg
  map_mul' f₁ f₂ := by
    revert hg
    exact inductionOn₂ f₁ f₂ fun _ _ ↦ inductionOn g fun _ _ ↦ rfl
  map_zero' := const_compTendsto' (0 : A) hg
  map_add' f₁ f₂ := by
    revert hg
    exact inductionOn₂ f₁ f₂ fun _ _ ↦ inductionOn g fun _ _ ↦ rfl
  commutes' r := const_compTendsto' (algebraMap R A r) hg

/-- The algebra homomorphism on germs acts by germ composition. -/
@[simp]
theorem compTendsto'AlgHom_apply {β : Type*} {l' : Filter β} (g : Germ l β)
    (hg : g.Tendsto l') (f : Germ l' A) :
    compTendsto'AlgHom (R := R) g hg f = f.compTendsto' g hg := (rfl)

section CompTendsto

variable {α β γ δ : Type*} {l₁ : Filter α} {l₂ : Filter β} {l₃ : Filter γ}

/-- The composite of two tending germs tends to the target filter. -/
theorem Tendsto.compTendsto' {g : Germ l₂ γ} {f : Germ l₁ β} (hg : g.Tendsto l₃)
    (hf : f.Tendsto l₂) : (g.compTendsto' f hf).Tendsto l₃ := by
  revert hg hf
  refine inductionOn g fun _ hg ↦ inductionOn f fun _ hf ↦ ?_
  exact coe_tendsto.2 ((coe_tendsto.1 hg).comp (coe_tendsto.1 hf))

/-- Right identity law for `Filter.Germ.compTendsto'`. -/
@[simp]
theorem compTendsto'_id (g : Germ l₁ β) :
    g.compTendsto' ((id : α → α) : Germ l₁ α) Filter.tendsto_id.germ_tendsto = g :=
  inductionOn g fun _ ↦ rfl

/-- Associativity of `Filter.Germ.compTendsto'`. -/
theorem compTendsto'_assoc (h : Germ l₃ δ) {g : Germ l₂ γ} {f : Germ l₁ β}
    (hf : f.Tendsto l₂) (hg : g.Tendsto l₃) :
    (h.compTendsto' g hg).compTendsto' f hf =
      h.compTendsto' (g.compTendsto' f hf) (hg.compTendsto' hf) := by
  revert hf hg
  refine inductionOn h fun _ ↦ inductionOn g fun _ ↦ inductionOn f fun _ _ _ ↦ rfl

/-- Changing the inner germ in `Filter.Germ.compTendsto'` along an equality preserves the
composite. -/
theorem compTendsto'_congr_right (g : Germ l₂ γ) {f₁ f₂ : Germ l₁ β} (h : f₁ = f₂)
    (hf₁ : f₁.Tendsto l₂) :
    g.compTendsto' f₁ hf₁ = g.compTendsto' f₂ (h ▸ hf₁) := by
  cases h
  rfl

/-- Uniqueness of inverses for `Filter.Germ.compTendsto'`: if `g₁ ∘ f = id` and `f ∘ g₂ = id`,
then `g₁ = g₂`. -/
theorem eq_of_compTendsto'_eq_id {f : Germ l₁ β} {g₁ g₂ : Germ l₂ α}
    (hf : f.Tendsto l₂) (hg₂ : g₂.Tendsto l₁)
    (h₁ : g₁.compTendsto' f hf = ((id : α → α) : Germ l₁ α))
    (h₂ : f.compTendsto' g₂ hg₂ = ((id : β → β) : Germ l₂ β)) : g₁ = g₂ :=
  calc g₁ = g₁.compTendsto' ((id : β → β) : Germ l₂ β) Filter.tendsto_id.germ_tendsto :=
          (compTendsto'_id g₁).symm
    _ = g₁.compTendsto' (f.compTendsto' g₂ hg₂) (hf.compTendsto' hg₂) :=
          compTendsto'_congr_right g₁ h₂.symm _
    _ = (g₁.compTendsto' f hf).compTendsto' g₂ hg₂ :=
          (compTendsto'_assoc g₁ hg₂ hf).symm
    _ = ((id : α → α) : Germ l₁ α).compTendsto' g₂ hg₂ := by rw [h₁]
    _ = g₂ := by simp only [coe_compTendsto', map_id, id_eq]

end CompTendsto

section SelfMap

variable {α : Type*} {l : Filter α}

/-- The **germs of self-maps** along `l` that tend to `l`, the germ analogue of Mathlib's
`Function.End`: a monoid under composition, `f * g` being the germ of `f ∘ g`
(`Filter.Germ.End.germ_mul`). For `l = 𝓝 x` in a `T₁` space these are the germs at `x` of maps
fixing `x` and continuous at `x`, and the units are the germs at `x` that have an inverse germ. -/
@[ext]
structure End (l : Filter α) where
  /-- The underlying germ of a self-map. -/
  germ : Germ l α
  /-- The germ tends to `l`, so that it can be composed with germs along `l`. -/
  tendsto : germ.Tendsto l

namespace End

instance : One (End l) :=
  ⟨⟨((id : α → α) : Germ l α), tendsto_id.germ_tendsto⟩⟩

instance : Mul (End l) :=
  ⟨fun f g ↦ ⟨f.germ.compTendsto' g.germ g.tendsto, f.tendsto.compTendsto' g.tendsto⟩⟩

/-- The identity of `Filter.Germ.End l` is the germ of the identity map. -/
@[simp]
theorem germ_one : (1 : End l).germ = ((id : α → α) : Germ l α) :=
  (rfl)

/-- The product `f * g` in `Filter.Germ.End l` is the composite germ `f ∘ g`. -/
@[simp]
theorem germ_mul (f g : End l) : (f * g).germ = f.germ.compTendsto' g.germ g.tendsto :=
  (rfl)

/-- The germs of self-maps along `l` tending to `l` form a monoid under composition. -/
instance : Monoid (End l) where
  mul_assoc f g h := End.ext (compTendsto'_assoc f.germ h.tendsto g.tendsto)
  one_mul f := End.ext <| by
    rw [germ_mul, germ_one, coe_compTendsto', map_id, id_eq]
  mul_one f := End.ext (compTendsto'_id f.germ)

end End

end SelfMap

end Filter.Germ

/-- The canonical algebra map `U →+* l.Germ U` is a local homomorphism whenever `l` is
nontrivial. -/
theorem Filter.Germ.isLocalHom_algebraMap {α U : Type*} [CommSemiring U] {l : Filter α}
    [l.NeBot] : IsLocalHom (algebraMap U (l.Germ U)) :=
  ⟨fun z ⟨v, hv⟩ ↦ by
    obtain ⟨w, hw⟩ : ∃ w : α → U, (w : l.Germ U) = v.inv :=
      Filter.Germ.inductionOn v.inv fun w ↦ ⟨w, rfl⟩
    have hv' : (v : l.Germ U) = ((fun _ : α ↦ z) : l.Germ U) := by
      simpa [Filter.Germ.algebraMap_eq] using hv
    have h1 : ∀ᶠ i in l, z * w i = 1 :=
      Filter.Germ.coe_eq.mp ((Filter.Germ.coe_mul (fun _ ↦ z) w).trans <| by
        rw [hw, ← hv', v.val_inv]; exact Filter.Germ.coe_one.symm)
    have h2 : ∀ᶠ i in l, w i * z = 1 :=
      Filter.Germ.coe_eq.mp ((Filter.Germ.coe_mul w (fun _ ↦ z)).trans <| by
        rw [hw, ← hv', v.inv_val]; exact Filter.Germ.coe_one.symm)
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    exact ⟨⟨z, w i, hi1, hi2⟩, rfl⟩⟩

/-- The constant germ of a regular element is regular along any filter. -/
theorem IsRegular.germ_const {α U : Type*} [Mul U] {l : Filter α} {u : U} (hu : IsRegular u) :
    IsRegular (u : l.Germ U) := by
  have hu_eq : (u : l.Germ U) = ((fun _ : α ↦ u) : l.Germ U) := rfl
  refine ⟨fun x y hxy ↦ Filter.Germ.inductionOn₂ x y (fun a b hab ↦ ?_) hxy,
    fun x y hxy ↦ Filter.Germ.inductionOn₂ x y (fun a b hab ↦ ?_) hxy⟩
  · dsimp only at hab
    rw [hu_eq, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul] at hab
    exact Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_eq.mp hab).mono fun _ h ↦ hu.left h)
  · dsimp only at hab
    rw [hu_eq, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul] at hab
    exact Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_eq.mp hab).mono fun _ h ↦ hu.right h)

namespace Filter

variable {α : Type*} {ε : α → Type*} {l : Filter α}

/-- Two families are related by the setoid of the reduced product exactly when they agree on a
set of the filter. -/
@[simp]
theorem productSetoid_apply (l : Filter α) (f g : ∀ a, ε a) :
    l.productSetoid ε f g ↔ ∀ᶠ a in l, f a = g a :=
  Iff.rfl

/-- Two families have the same class in the reduced product exactly when they agree on a set of
the filter. This is no `simp` lemma: `simp` reaches the right side by `Quotient.eq'` and
`productSetoid_apply`. -/
theorem Product.coe_eq_coe {f g : ∀ a, ε a} :
    (f : l.Product ε) = (g : l.Product ε) ↔ ∀ᶠ a in l, f a = g a :=
  (Quotient.eq (r := l.productSetoid ε)).trans (productSetoid_apply l f g)

/-- Agreement on a set of `l`, as an equivalence relation on the partial sections of `ε`, that is,
on the families defined on a set belonging to `l`. -/
def partialSectionSetoid (l : Filter α) (ε : α → Type*) :
    Setoid (Σ J : {J : Set α // J ∈ l}, ∀ a : J.val, ε a.val) where
  r s t := ∀ᶠ a in l, ∀ (hs : a ∈ s.1.val) (ht : a ∈ t.1.val), s.2 ⟨a, hs⟩ = t.2 ⟨a, ht⟩
  iseqv :=
    { refl := fun _ => Eventually.of_forall fun _ _ _ => rfl
      symm := fun h => h.mono fun _ ha ht hs => (ha hs ht).symm
      trans := fun {_ t _} h h' => by
        filter_upwards [h, h', t.1.property] with a ha ha' ht hs hr
        exact (ha hs ht).trans (ha' ht hr) }

/-- Two partial sections are related exactly when they agree on a set of the filter. -/
@[simp]
theorem partialSectionSetoid_apply (l : Filter α)
    (s t : Σ J : {J : Set α // J ∈ l}, ∀ a : J.val, ε a.val) :
    l.partialSectionSetoid ε s t ↔
      ∀ᶠ a in l, ∀ (hs : a ∈ s.1.val) (ht : a ∈ t.1.val), s.2 ⟨a, hs⟩ = t.2 ⟨a, ht⟩ :=
  Iff.rfl

end Filter
