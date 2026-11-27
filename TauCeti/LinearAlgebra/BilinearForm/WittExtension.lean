/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Witt's extension theorem for alternating forms

Let `B₁` and `B₂` be nondegenerate alternating bilinear forms on finite-dimensional vector spaces
`V` and `W` of the same dimension, over an arbitrary field `K`. Let `S` be a subspace of `V` and
`f : S → W` an injective linear map preserving the restricted forms, `B₂ (f x) (f y) = B₁ x y`.
**Witt's extension theorem** says that `f` is the restriction of an isometry `V ≃ W`
(`LinearMap.BilinForm.IsAlt.exists_isometryEquiv_extend`). The subspace `S` is arbitrary: the
restricted form may be degenerate of any rank. Nothing divides by two, so the field may have
characteristic two, and it may be finite.

The proof extends `f` one vector at a time, as a partial linear map `V →ₗ.[K] W`, until its domain
is all of `V`. Write `T` for the image of `f`. Given `v ∉ S`, a vector `v' ∉ T` with
`B₂ (f s) v' = B₁ s v` for all `s ∈ S` lets `f` extend to `S ⊕ K v` by `v ↦ v'`, injectively and
isometrically. Such a pair exists for a suitable `v`:

* if `S` contains its orthogonal complement, any `v ∉ S` works: nondegeneracy of `B₂` gives a
  `v'` with the prescribed pairings, and `v' = f s₀` would put `v - s₀` in the orthogonal
  complement of `S`, hence in `S`;
* otherwise pick `v` in the orthogonal complement of `S` outside `S`, and `v'` in the orthogonal
  complement of `T` outside `T`. Such a `v'` exists because `f` carries the radical of `S` onto
  the radical of `T`, and the two orthogonal complements have the same dimension, so `S` contains
  its orthogonal complement exactly when `T` does.

## Main results

* `LinearMap.BilinForm.IsAlt.exists_isometryEquiv_extend`: an injective linear map from a
  subspace preserving the forms extends to an isometry.

## References

* E. Artin, *Geometric Algebra*, Interscience, 1957, Chapter III, Theorem 3.9 (Witt's theorem).
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {B₁ : BilinForm K V} {B₂ : BilinForm K W}

/-- Through an injective linear map `f` into a finite-dimensional space with a nondegenerate
alternating form, every linear functional on the source is paired against some vector:
`B₂ (f u) w = φ u`. -/
private lemma IsAlt.exists_apply_eq_of_injective [FiniteDimensional K W] (hB₂ : B₂.IsAlt)
    (hn₂ : B₂.Nondegenerate) {U : Type*} [AddCommGroup U] [Module K U] (f : U →ₗ[K] W)
    (hf : Function.Injective f) (φ : U →ₗ[K] K) : ∃ w, ∀ u, B₂ (f u) w = φ u := by
  obtain ⟨h, hh⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  refine ⟨-(B₂.toDual hn₂).symm (φ ∘ₗ h), fun u => ?_⟩
  simp only [map_neg, hB₂.neg_eq, LinearMap.BilinForm.apply_toDual_symm_apply,
    LinearMap.comp_apply, ← LinearMap.comp_apply h f, hh, LinearMap.id_apply]

section PartialIsometry

variable (g : V →ₗ.[K] W)

/-- An injective form-preserving partial map carries the radical of its domain onto the radical
of its image. -/
private lemma map_radical_eq (hiso : ∀ x y : g.domain, B₂ (g x) (g y) = B₁ x y) :
    ((g.domain ⊓ B₁.orthogonal g.domain).comap g.domain.subtype).map g.toFun =
      LinearMap.range g.toFun ⊓ B₂.orthogonal (LinearMap.range g.toFun) := by
  ext w
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_inf,
    LinearMap.mem_range, LinearPMap.toFun_eq_coe]
  constructor
  · rintro ⟨s, ⟨-, hs⟩, rfl⟩
    refine ⟨⟨s, rfl⟩, mem_orthogonal_iff.2 ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [LinearPMap.toFun_eq_coe, hiso]
    exact mem_orthogonal_iff.1 hs t t.property
  · rintro ⟨⟨s, rfl⟩, hw⟩
    refine ⟨s, ⟨s.property, mem_orthogonal_iff.2 fun y hy => ?_⟩, rfl⟩
    rw [← hiso ⟨y, hy⟩ s]
    exact mem_orthogonal_iff.1 hw _ (LinearMap.mem_range_self g.toFun _)

/-- If an injective form-preserving partial map between spaces of the same finite dimension with
nondegenerate forms has an image that contains its orthogonal complement, so does its domain. -/
private lemma orthogonal_domain_le [FiniteDimensional K V] [FiniteDimensional K W]
    (hn₁ : B₁.Nondegenerate) (hn₂ : B₂.Nondegenerate) (hdim : finrank K V = finrank K W)
    (hinj : Function.Injective g) (hiso : ∀ x y : g.domain, B₂ (g x) (g y) = B₁ x y)
    (hT : B₂.orthogonal (LinearMap.range g.toFun) ≤ LinearMap.range g.toFun) :
    B₁.orthogonal g.domain ≤ g.domain := by
  set S := g.domain
  set T := LinearMap.range g.toFun
  set R := (S ⊓ B₁.orthogonal S).comap S.subtype
  have hR : finrank K R = finrank K ↥(S ⊓ B₁.orthogonal S) :=
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hRT : finrank K R = finrank K ↥(T ⊓ B₂.orthogonal T) := by
    rw [← map_radical_eq g hiso]
    exact (R.equivMapOfInjective g.toFun hinj).finrank_eq
  have hST : finrank K S = finrank K T := (LinearEquiv.ofInjective g.toFun hinj).finrank_eq
  have hS := B₁.finrank_orthogonal hn₁ S
  have hTo := B₂.finrank_orthogonal hn₂ T
  rw [inf_eq_right.2 hT] at hRT
  exact inf_eq_right.1 <| Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)

/-- A partial isometry whose domain is not everything admits a vector `v` outside the domain
`S` and a vector `v'` outside the image `T` with `B₂ (g s) v' = B₁ s v` for all `s ∈ S`. -/
private lemma IsAlt.exists_extension_pair [FiniteDimensional K V] [FiniteDimensional K W]
    (hn₁ : B₁.Nondegenerate) (hB₂ : B₂.IsAlt) (hn₂ : B₂.Nondegenerate)
    (hdim : finrank K V = finrank K W) (hinj : Function.Injective g)
    (hiso : ∀ x y : g.domain, B₂ (g x) (g y) = B₁ x y) (htop : g.domain ≠ ⊤) :
    ∃ v ∉ g.domain, ∃ v' ∉ LinearMap.range g.toFun, ∀ s : g.domain, B₂ (g s) v' = B₁ s v := by
  by_cases hco : B₁.orthogonal g.domain ≤ g.domain
  · obtain ⟨v, hv⟩ : ∃ v, v ∉ g.domain := by
      by_contra! h
      exact htop (eq_top_iff.2 fun x _ => h x)
    obtain ⟨v', hv'⟩ := hB₂.exists_apply_eq_of_injective hn₂ g.toFun hinj
      (B₁.flip v ∘ₗ g.domain.subtype)
    refine ⟨v, hv, v', ?_, hv'⟩
    rintro ⟨s₀, hs₀⟩
    apply hv
    have hmem : v - s₀ ∈ B₁.orthogonal g.domain := mem_orthogonal_iff.2 fun y hy => by
      have h₁ : B₂ (g ⟨y, hy⟩) v' = B₁ y v := by simpa using hv' ⟨y, hy⟩
      have h₂ : B₂ (g ⟨y, hy⟩) v' = B₁ y s₀ := by
        rw [← hs₀, LinearPMap.toFun_eq_coe, hiso]
      simp only [map_sub]
      exact sub_eq_zero.2 (h₁.symm.trans h₂)
    simpa using add_mem (hco hmem) s₀.property
  · obtain ⟨v, hv, hvS⟩ := IsConcreteLE.not_le_iff_exists.1 hco
    obtain ⟨v', hv', hv'T⟩ := IsConcreteLE.not_le_iff_exists.1
      (mt (orthogonal_domain_le g hn₁ hn₂ hdim hinj hiso) hco)
    exact ⟨v, hvS, v', hv'T, fun s => (mem_orthogonal_iff.1 hv' _
      (LinearMap.mem_range_self g.toFun s)).trans (mem_orthogonal_iff.1 hv _ s.property).symm⟩

/-- Extending a form-preserving partial map by `v ↦ v'`, where `v'` has the pairings with the
image prescribed by `v`, again preserves the forms. -/
private lemma IsAlt.supSpanSingleton_isometry (hB₁ : B₁.IsAlt) (hB₂ : B₂.IsAlt)
    (hiso : ∀ x y : g.domain, B₂ (g x) (g y) = B₁ x y)
    {v : V} {v' : W} (hv : v ∉ g.domain) (hpair : ∀ s : g.domain, B₂ (g s) v' = B₁ s v)
    (x y : (g.supSpanSingleton v v' hv).domain) :
    B₂ (g.supSpanSingleton v v' hv x) (g.supSpanSingleton v v' hv y) = B₁ x y := by
  obtain ⟨s, c, hx, hgx⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton g v' hv x
  obtain ⟨t, d, hy, hgy⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton g v' hv y
  simp only [RingHom.id_apply] at hgx hgy
  rw [hgx, hgy, hx, hy]
  have h₁ := hpair s
  have h₂ : B₂ v' (g t) = B₁ v t := by rw [← hB₂.neg_eq, hpair t, hB₁.neg_eq]
  have h₃ := hiso s t
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB₁.self_eq_zero, hB₂.self_eq_zero] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

end PartialIsometry

/-- The induction behind Witt's theorem, on the codimension `n` of the domain of the partial
isometry. -/
private theorem IsAlt.exists_extend_aux [FiniteDimensional K V] [FiniteDimensional K W]
    (hB₁ : B₁.IsAlt) (hn₁ : B₁.Nondegenerate) (hB₂ : B₂.IsAlt) (hn₂ : B₂.Nondegenerate)
    (hdim : finrank K V = finrank K W) (n : ℕ) :
    ∀ g : V →ₗ.[K] W, finrank K V - finrank K g.domain = n → Function.Injective g →
      (∀ x y : g.domain, B₂ (g x) (g y) = B₁ x y) →
      ∃ e : V ≃ₗ[K] W, (∀ x y, B₂ (e x) (e y) = B₁ x y) ∧ ∀ x : g.domain, e x = g x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hinj hiso
  by_cases htop : g.domain = ⊤
  · -- A partial isometry defined everywhere is an injective linear map between spaces of the
    -- same dimension, hence a linear equivalence.
    have hG : Function.Injective (g.toFun ∘ₗ (LinearEquiv.ofTop g.domain htop).symm.toLinearMap) :=
      hinj.comp (LinearEquiv.injective _)
    have he : ∀ x : g.domain, LinearMap.linearEquivOfInjective _ hG hdim x = g x := fun x =>
      congr_arg g ((LinearEquiv.ofTop _ htop).symm_apply_apply x)
    have hmem : ∀ x : V, x ∈ g.domain := fun x => htop ▸ Submodule.mem_top
    refine ⟨_, fun x y => ?_, he⟩
    rw [he ⟨x, hmem x⟩, he ⟨y, hmem y⟩, hiso]
  · obtain ⟨v, hv, v', hv', hpair⟩ :=
      hB₂.exists_extension_pair g hn₁ hn₂ hdim hinj hiso htop
    have hlt : g.domain < (g.supSpanSingleton v v' hv).domain :=
      lt_of_le_of_ne le_sup_left fun h =>
        hv (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    have hle := (g.supSpanSingleton v v' hv).domain.finrank_le
    obtain ⟨e, he, hext⟩ := ih _ (by omega) _ rfl
      (LinearPMap.supSpanSingleton_injective hinj hv hv')
      (hB₁.supSpanSingleton_isometry g hB₂ hiso hv hpair)
    exact ⟨e, he, fun x => (hext ⟨x, Submodule.mem_sup_left x.property⟩).trans
      (LinearPMap.supSpanSingleton_apply_mk_of_mem g v' hv x.property)⟩

/-- **Witt's extension theorem** for alternating forms over a field. Between two
finite-dimensional vector spaces of the same dimension with nondegenerate alternating forms, an
injective linear map from an arbitrary subspace `S` preserving the restricted forms extends to an
isometry. The restricted form may be degenerate of any rank, and the field is arbitrary. -/
theorem IsAlt.exists_isometryEquiv_extend [FiniteDimensional K V] [FiniteDimensional K W]
    (hB₁ : B₁.IsAlt) (hn₁ : B₁.Nondegenerate) (hB₂ : B₂.IsAlt) (hn₂ : B₂.Nondegenerate)
    (hdim : finrank K V = finrank K W) {S : Submodule K V} (f : S →ₗ[K] W)
    (hf : Function.Injective f) (hB : ∀ x y : S, B₂ (f x) (f y) = B₁ x y) :
    ∃ e : B₁.IsometryEquiv B₂, ∀ x : S, e x = f x := by
  obtain ⟨e, he, hext⟩ := hB₁.exists_extend_aux hn₁ hB₂ hn₂ hdim _ ⟨S, f⟩ rfl hf hB
  exact ⟨{ e with map_app' := he }, hext⟩

end LinearMap.BilinForm
