/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective

/-!
# Schanuel's lemma for projective presentations

Schanuel's lemma compares two surjections `π : P → M` and `ρ : Q → M` from projective modules: their
kernels agree after adding `Q` and `P`. This file proves it in the stronger *automorphism form*
that also records the maps: `π ∘ fst` and `ρ ∘ snd` are two maps `P × Q → M` which differ by an
automorphism of `P × Q`. The argument is that of Schanuel's lemma — lift each map through the other
and shear — and it needs no surjectivity, only that the two maps have the same range
(`TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp`).

The second shear follows the shear argument in the proof of `Submodule.minorsIdeal_ker_eq_prod_top`
in `TauCeti/RingTheory/FittingIdeal/Basic.lean`.

Applied twice, once to the surjections `P₀ → M` and `Q₀ → M` and once to the first maps of two
projective presentations `P₁ → P₀ → M → 0` and `Q₁ → Q₀ → M → 0`, it shows that any two
projective presentations of the same module become isomorphic as arrows once each is enlarged by
the identity of the other's middle term and by a zero map out of the remaining projectives
(`TauCeti.exists_linearEquiv_comp_prodMap_comp_fst_eq`). This is what makes a construction from a
projective presentation that is additive in the arrow — the Auslander–Bridger transpose, for
instance — independent of the presentation up to summands built from projectives.

## Main results

* `TauCeti.exists_comp_eq_of_range_le`: a map from a projective module factors through any map
  whose range contains its range.
* `TauCeti.exists_lift_projective_presentation`: module maps lift to commutative squares between
  projective presentations.
* `TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp`: two maps from projective modules with
  equal ranges differ, after stabilisation, by an automorphism.
* `TauCeti.nonempty_ker_prod_linearEquiv_of_range_eq`: Schanuel's lemma `ker a × B ≃ₗ[R] A × ker b`
  for two maps from projective modules with equal ranges.
* `TauCeti.exists_linearEquiv_comp_prodMap_comp_fst_eq`: two exact pairs ending in maps with equal
  ranges (in particular, two projective presentations of the same module) are stably isomorphic as
  arrows.
* `LinearMap.projective_ker_of_range_eq`: whether the kernel of a map from a projective module is
  projective depends only on its range.
* `LinearMap.projective_ker_of_surjective`: the kernel of a surjection between projective modules
  is projective.

## References

* M. Auslander, M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969), Section 2.1.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer (1999),
  (5.1) (Schanuel's lemma).
-/

public section

namespace TauCeti

open LinearMap

variable {R : Type*} [Semiring R]

section EqualRange

variable {A B E : Type*} [AddCommMonoid E] [Module R E]

/-- A map from a projective module factors through any map whose range contains its range. This
is the lifting property of projective modules, applied to the corestriction onto the range. -/
theorem exists_comp_eq_of_range_le [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [Module.Projective R A] {a : A →ₗ[R] E}
    {b : B →ₗ[R] E} (h : range a ≤ range b) : ∃ α : A →ₗ[R] B, b ∘ₗ α = a := by
  obtain ⟨α, hα⟩ := Module.projective_lifting_property b.rangeRestrict
    (a.codRestrict (range b) fun x => h (mem_range_self a x)) b.surjective_rangeRestrict
  refine ⟨α, LinearMap.ext fun x => ?_⟩
  simpa using congrArg Subtype.val (LinearMap.congr_fun hα x)

/-- **Schanuel's lemma in automorphism form.** If `a : A → E` and `b : B → E` are maps from
projective modules with the same range, then `a ∘ fst` and `b ∘ snd`, as maps `A × B → E`, differ by
an automorphism of `A × B`.

For surjective `a` and `b` this yields Schanuel's lemma
(`TauCeti.nonempty_ker_prod_linearEquiv_of_range_eq`): the automorphism carries
`ker (a ∘ fst) = ker a × B` onto `ker (b ∘ snd) = A × ker b`. -/
theorem exists_linearEquiv_comp_fst_eq_comp_snd_comp [AddCommGroup A] [Module R A]
    [AddCommMonoid B] [Module R B] [Module.Projective R A] [Module.Projective R B]
    {a : A →ₗ[R] E} {b : B →ₗ[R] E} (h : range a = range b) :
    ∃ e : (A × B) ≃ₗ[R] (A × B), a ∘ₗ fst R A B = b ∘ₗ snd R A B ∘ₗ e.toLinearMap := by
  obtain ⟨α, hα⟩ := exists_comp_eq_of_range_le h.le
  obtain ⟨β, hβ⟩ := exists_comp_eq_of_range_le h.ge
  -- The shears `(x, y) ↦ (x, y + α x)` (inverted using `α (-x)`) and `(x, y) ↦ (x + β y, y)`
  -- both turn the two maps into `a.coprod b`.
  let θ₁ : (A × B) ≃ₗ[R] (A × B) :=
    { toFun := fun p => (p.1, p.2 + α p.1)
      map_add' := fun p q => Prod.ext rfl (by simp [add_add_add_comm])
      map_smul' := fun r p => Prod.ext rfl (by simp [smul_add])
      invFun := fun p => (p.1, p.2 + α (-p.1))
      left_inv := fun p => Prod.ext rfl (by simp [add_assoc, ← map_add])
      right_inv := fun p => Prod.ext rfl (by simp [add_assoc, ← map_add]) }
  let θ₂ : (A × B) ≃ₗ[R] (A × B) :=
    ((LinearEquiv.prodComm R A B).trans ((LinearEquiv.refl R B).skewProd (.refl R A) β)).trans
      (LinearEquiv.prodComm R B A)
  have h₁ : b ∘ₗ snd R A B ∘ₗ θ₁.toLinearMap = a.coprod b := by
    ext x <;> simp [θ₁, ← hα]
  have h₂ : a ∘ₗ fst R A B ∘ₗ θ₂.toLinearMap = a.coprod b := by
    ext x <;> simp [θ₂, ← hβ]
  refine ⟨θ₂.symm.trans θ₁, LinearMap.ext fun x => ?_⟩
  have := LinearMap.congr_fun (h₂.trans h₁.symm) (θ₂.symm x)
  simpa using this

/-- **Schanuel's lemma.** If `a : A → E` and `b : B → E` are maps from projective modules with the
same range, then `ker a × B ≃ₗ[R] A × ker b`. -/
theorem nonempty_ker_prod_linearEquiv_of_range_eq [AddCommGroup A] [Module R A]
    [AddCommMonoid B] [Module R B] [Module.Projective R A] [Module.Projective R B]
    {a : A →ₗ[R] E} {b : B →ₗ[R] E} (h : range a = range b) :
    Nonempty ((ker a × B) ≃ₗ[R] (A × ker b)) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_fst_eq_comp_snd_comp h
  have he' (x : A × B) : a x.1 = b (e x).2 := LinearMap.congr_fun he x
  refine ⟨{
    toFun := fun p => ((e (p.1, p.2)).1, ⟨(e (p.1, p.2)).2, by simp [← he']⟩)
    invFun := fun q => (⟨(e.symm (q.1, q.2)).1, by simp [he']⟩, (e.symm (q.1, q.2)).2)
    map_add' := fun p q => by ext <;> simp [← Prod.mk_add_mk]
    map_smul' := fun r p => by ext <;> simp [← Prod.smul_mk]
    left_inv := fun p => by simp
    right_inv := fun q => by simp }⟩

end EqualRange

section LiftPresentation

variable {M N P₀ P₁ Q₀ Q₁ : Type*}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P₀] [Module R P₀] [AddCommMonoid P₁] [Module R P₁]
  [AddCommMonoid Q₀] [Module R Q₀] [AddCommMonoid Q₁] [Module R Q₁]
  {p : P₁ →ₗ[R] P₀} {q : Q₁ →ₗ[R] Q₀} {π : P₀ →ₗ[R] M} {ρ : Q₀ →ₗ[R] N}

/-- A map to a presented module lifts to a square from any complex with projective terms.
In particular, module maps lift to squares between projective presentations. The source needs
only a zero composite, and the target needs exactness and a surjective augmentation. -/
theorem exists_lift_projective_presentation [Module.Projective R P₀] [Module.Projective R P₁]
    (hp : π ∘ₗ p = 0) (hq : Function.Exact q ρ) (hρ : Function.Surjective ρ)
    (f : M →ₗ[R] N) :
    ∃ (f₀ : P₀ →ₗ[R] Q₀) (f₁ : P₁ →ₗ[R] Q₁),
      ρ ∘ₗ f₀ = f ∘ₗ π ∧ f₀ ∘ₗ p = q ∘ₗ f₁ := by
  obtain ⟨f₀, hf₀⟩ := Module.projective_lifting_property ρ (f ∘ₗ π) hρ
  have hrange : range (f₀ ∘ₗ p) ≤ range q := by
    rw [← LinearMap.exact_iff.mp hq]
    rintro _ ⟨x, rfl⟩
    simp only [mem_ker, comp_apply]
    rw [← comp_apply, hf₀]
    simp only [comp_apply, ← comp_apply π p, hp, LinearMap.zero_apply, map_zero]
  obtain ⟨f₁, hf₁⟩ := exists_comp_eq_of_range_le hrange
  exact ⟨f₀, f₁, hf₀, hf₁.symm⟩

end LiftPresentation

section Presentation

variable {M P₀ P₁ Q₀ Q₁ : Type*} [AddCommMonoid M] [Module R M]
  [AddCommGroup P₀] [Module R P₀] [AddCommMonoid P₁] [Module R P₁]
  [AddCommMonoid Q₀] [Module R Q₀] [AddCommGroup Q₁] [Module R Q₁]
  [Module.Projective R P₀] [Module.Projective R P₁]
  [Module.Projective R Q₀] [Module.Projective R Q₁]

/-- **Two projective presentations are stably isomorphic arrows.** Let `P₁ → P₀ → M` and
`Q₁ → Q₀ → M` be exact pairs of maps from projective modules whose second maps have the same range
(for instance, two projective presentations of `M`), with first maps `f` and `g`. Enlarge `f` to
`(f ⊕ id_{Q₀}) ∘ fst : (P₁ × Q₀) × (P₀ × Q₁) → P₀ × Q₀` and `g` to `(id_{P₀} ⊕ g) ∘ snd`, on the
same source and target. These two arrows are isomorphic: there are automorphisms `e₀` of the target
and `e₁` of the source with `e₀ ∘ (f ⊕ id) ∘ fst = (id ⊕ g) ∘ snd ∘ e₁`.

The presentations need not be finite, and the target module is arbitrary. -/
theorem exists_linearEquiv_comp_prodMap_comp_fst_eq {f : P₁ →ₗ[R] P₀} {π : P₀ →ₗ[R] M}
    {g : Q₁ →ₗ[R] Q₀} {ρ : Q₀ →ₗ[R] M} (hf : Function.Exact f π) (hg : Function.Exact g ρ)
    (h : range π = range ρ) :
    ∃ (e₀ : (P₀ × Q₀) ≃ₗ[R] (P₀ × Q₀))
      (e₁ : ((P₁ × Q₀) × (P₀ × Q₁)) ≃ₗ[R] ((P₁ × Q₀) × (P₀ × Q₁))),
      e₀.toLinearMap ∘ₗ f.prodMap id ∘ₗ fst R (P₁ × Q₀) (P₀ × Q₁) =
        (id : P₀ →ₗ[R] P₀).prodMap g ∘ₗ snd R (P₁ × Q₀) (P₀ × Q₁) ∘ₗ e₁.toLinearMap := by
  -- Schanuel's lemma on `π` and `ρ`.
  obtain ⟨e₀, he₀⟩ := exists_linearEquiv_comp_fst_eq_comp_snd_comp h
  -- `e₀` carries `ker (π ∘ fst) = range f × Q₀` onto `ker (ρ ∘ snd) = P₀ × range g`.
  have hrange : range ((id : P₀ →ₗ[R] P₀).prodMap g) =
      range (e₀.toLinearMap ∘ₗ f.prodMap (id : Q₀ →ₗ[R] Q₀)) := by
    ext y
    obtain ⟨x, rfl⟩ := e₀.surjective y
    have hx : π x.1 = ρ (e₀ x).2 := LinearMap.congr_fun he₀ x
    simp [range_comp, Submodule.mem_map_equiv, range_prodMap,
      ← hf.linearMap_ker_eq, ← hg.linearMap_ker_eq, hx]
  -- Schanuel's lemma again on the two first maps, which now have the same range.
  obtain ⟨e₁', he₁'⟩ := exists_linearEquiv_comp_fst_eq_comp_snd_comp hrange
  let c := LinearEquiv.prodComm R (P₁ × Q₀) (P₀ × Q₁)
  refine ⟨e₀, (c.trans e₁'.symm).trans c.symm, LinearMap.ext fun x => ?_⟩
  simpa [c] using (LinearMap.congr_fun he₁' (e₁'.symm (c x))).symm

end Presentation

section Kernel

variable {M P Q : Type*} [AddCommMonoid M] [Module R M]
  [AddCommGroup P] [Module R P] [AddCommMonoid Q] [Module R Q]
  [Module.Projective R P] [Module.Projective R Q]

/-- **Projectivity of the kernel depends only on the range.** If `f : P → M` and `g : Q → M` are
maps from projective modules with the same range and `ker g` is projective, then so is `ker f`. -/
theorem _root_.LinearMap.projective_ker_of_range_eq (f : P →ₗ[R] M) (g : Q →ₗ[R] M)
    (h : range f = range g) [Module.Projective R (ker g)] : Module.Projective R (ker f) := by
  obtain ⟨e⟩ := nonempty_ker_prod_linearEquiv_of_range_eq h
  exact .of_split (e.toLinearMap ∘ₗ inl R (ker f) Q)
    (fst R (ker f) Q ∘ₗ e.symm.toLinearMap) (by ext; simp)

/-- **The kernel of a surjection between projective modules is projective.** -/
theorem _root_.LinearMap.projective_ker_of_surjective {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Projective R N] (f : P →ₗ[R] N) (hf : Function.Surjective f) :
    Module.Projective R (ker f) :=
  have : Module.Projective R (ker (id : N →ₗ[R] N)) :=
    .of_split (0 : _ →ₗ[R] PUnit.{1}) 0 (LinearMap.ext fun x ↦ Subtype.ext
        (mem_ker.mp x.property).symm)
  f.projective_ker_of_range_eq id (by rw [range_eq_top.mpr hf, range_id])

end Kernel

end TauCeti
