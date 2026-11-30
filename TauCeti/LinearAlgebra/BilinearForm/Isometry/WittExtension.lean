/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Witt's extension theorem for alternating forms

Let `B₁` and `B₂` be nondegenerate alternating bilinear forms on finite-dimensional vector spaces
`V` and `W` of the same dimension, over an arbitrary field `K`. Let `S` be a subspace of `V` and
`f : S → W` an injective linear map preserving the restricted forms, `B₂ (f x) (f y) = B₁ x y`.
**Witt's extension theorem** says that `f` is the restriction of an isometry `V ≃ W`
(`LinearMap.BilinForm.IsAlt.exists_isometryEquiv_extend`). The subspace `S` is arbitrary: the
restricted form may be degenerate, and no hypothesis on its rank is needed. Nothing divides by two,
so the field may have characteristic two, and it may be finite.

The proof extends `f` one vector at a time, as a partial linear map `V →ₗ.[K] W`, until its domain
is all of `V`. Write `T` for the image of `f`. Given `v ∉ S`, a vector `v' ∉ T` with
`B₂ (f s) v' = B₁ s v` for all `s ∈ S` lets `f` extend to `S ⊕ K v` by `v ↦ v'`, injectively and
isometrically. Such a pair exists for a suitable `v`:

* if the orthogonal complement of `T` is not contained in `T`, any `v ∉ S` works: nondegeneracy
  of `B₂` gives a `v'` with the prescribed pairings, and adding a vector of the orthogonal
  complement of `T` outside `T` keeps those pairings and, if needed, moves `v'` out of `T`;
* otherwise `T ≠ W` by dimension, so the orthogonal complement of `T` contains some nonzero
  `f s₀ ∈ T`. Pick `v ∉ S` with `B₁ s₀ v ≠ 0`. Then `v' ∈ T` is impossible, since
  `B₂ (f s₀) v' = B₁ s₀ v` is nonzero while `f s₀` is orthogonal to `T`.

The real symplectic case is `TauCeti.SymplecticForm.exists_isSymplectomorphism_extend`; the
argument here generalizes the Tau Ceti proof of that case from the real field to an arbitrary one.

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

section PartialIsometry

variable (g : V →ₗ.[K] W)

/-- An injective partial map whose domain is not everything, between spaces of the same finite
dimension with nondegenerate forms, admits a vector `v` outside the domain `S` and a vector `v'`
outside the image `T` with `B₂ (g s) v' = B₁ s v` for all `s ∈ S`. -/
private lemma IsRefl.exists_extension_pair [FiniteDimensional K V] (hn₁ : B₁.Nondegenerate)
    (hB₂ : B₂.IsRefl) (hn₂ : B₂.Nondegenerate) (hdim : finrank K V = finrank K W)
    (hinj : Function.Injective g) (htop : g.domain ≠ ⊤) :
    ∃ v ∉ g.domain, ∃ v' ∉ LinearMap.range g.toFun, ∀ s : g.domain, B₂ (g s) v' = B₁ s v := by
  obtain ⟨v₂, hv₂⟩ := SetLike.exists_notMem_of_ne_top g.domain htop
  have : Nontrivial V := nontrivial_of_ne v₂ 0 fun h => hv₂ (h ▸ zero_mem _)
  have : FiniteDimensional K W := Module.finite_of_finrank_pos (hdim ▸ Module.finrank_pos)
  -- Nondegeneracy of `B₂` gives a vector `v'` with any prescribed pairings with `T`.
  have hpair (v : V) : ∃ v', ∀ s : g.domain, B₂ (g s) v' = B₁ s v := by
    obtain ⟨v', hv'⟩ := ((LinearMap.dualMap_surjective_of_injective hinj).comp
      (B₂.flip.toDual hn₂.flip).surjective) (B₁.flip v ∘ₗ g.domain.subtype)
    refine ⟨v', fun s => ?_⟩
    simpa [LinearMap.dualMap_apply, toDual_def] using LinearMap.congr_fun hv' s
  set T := LinearMap.range g.toFun
  by_cases hT : B₂.orthogonal T ≤ T
  · -- `T ≠ W` by dimension, so its orthogonal complement has a nonzero vector `g s₀`.
    have hST : finrank K g.domain = finrank K T := (LinearEquiv.ofInjective g.toFun hinj).finrank_eq
    have hlt := Submodule.finrank_lt htop
    have hTo := B₂.finrank_orthogonal hn₂ T
    obtain ⟨t₀, ht₀, ht₀0⟩ := (B₂.orthogonal T).exists_mem_ne_zero_of_ne_bot fun h => by
      rw [h, finrank_bot] at hTo
      have := T.finrank_le
      omega
    obtain ⟨s₀, rfl⟩ := hT ht₀
    have hs₀ : s₀ ≠ 0 := by rintro rfl; exact ht₀0 (map_zero _)
    obtain ⟨v₁, hv₁⟩ : ∃ v₁, B₁ s₀ v₁ ≠ 0 := by
      by_contra! h
      exact hs₀ (Subtype.ext (hn₁.1 _ h))
    -- A vector `v ∉ S` with `B₁ s₀ v ≠ 0`: one of `v₁`, `v₂`, `v₁ + v₂`.
    obtain ⟨v, hv, hvs₀⟩ : ∃ v ∉ g.domain, B₁ s₀ v ≠ 0 := by
      by_cases h₁ : v₁ ∈ g.domain
      · by_cases h₂ : B₁ s₀ v₂ = 0
        · refine ⟨v₁ + v₂, fun h => hv₂ ?_, by simpa [h₂] using hv₁⟩
          simpa using sub_mem h h₁
        · exact ⟨v₂, hv₂, h₂⟩
      · exact ⟨v₁, h₁, hv₁⟩
    obtain ⟨v', hv'⟩ := hpair v
    refine ⟨v, hv, v', ?_, hv'⟩
    rintro ⟨s', rfl⟩
    exact hvs₀ ((hv' s₀).symm.trans
      (hB₂ _ _ (mem_orthogonal_iff.1 ht₀ _ (LinearMap.mem_range_self g.toFun s'))))
  · -- Shift a solution by a vector `u` of the orthogonal complement of `T` outside `T`.
    obtain ⟨u, hu, huT⟩ := IsConcreteLE.not_le_iff_exists.1 hT
    obtain ⟨v', hv'⟩ := hpair v₂
    by_cases hv'T : v' ∈ T
    · refine ⟨v₂, hv₂, v' + u, fun h => huT (by simpa using sub_mem h hv'T), fun s => ?_⟩
      rw [map_add, show B₂ (g s) u = 0 from
        mem_orthogonal_iff.1 hu _ (LinearMap.mem_range_self g.toFun s), add_zero]
      exact hv' s
    · exact ⟨v₂, hv₂, v', hv'T, hv'⟩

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

/-- The induction behind Witt's theorem: an injective form-preserving partial linear map whose
domain has codimension `n` extends to a form-preserving linear equivalence. -/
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
    have he : ∀ x : g.domain, LinearMap.linearEquivOfInjective _ hG hdim x = g x := fun x => by
      rw [LinearMap.linearEquivOfInjective_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ← LinearEquiv.ofTop_apply g.domain (h := htop) x, LinearEquiv.symm_apply_apply,
        LinearPMap.toFun_eq_coe]
    have hmem : ∀ x : V, x ∈ g.domain := fun x => htop ▸ Submodule.mem_top
    refine ⟨_, fun x y => ?_, he⟩
    rw [he ⟨x, hmem x⟩, he ⟨y, hmem y⟩, hiso]
  · obtain ⟨v, hv, v', hv', hpair⟩ := hB₂.isRefl.exists_extension_pair g hn₁ hn₂ hdim hinj htop
    have hlt : g.domain < (g.supSpanSingleton v v' hv).domain :=
      Submodule.lt_sup_iff_notMem.mpr hv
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
isometry. The restricted form may be degenerate, with no hypothesis on its rank, and the field is
arbitrary. -/
theorem IsAlt.exists_isometryEquiv_extend [FiniteDimensional K V] [FiniteDimensional K W]
    (hB₁ : B₁.IsAlt) (hn₁ : B₁.Nondegenerate) (hB₂ : B₂.IsAlt) (hn₂ : B₂.Nondegenerate)
    (hdim : finrank K V = finrank K W) {S : Submodule K V} (f : S →ₗ[K] W)
    (hf : Function.Injective f) (hB : ∀ x y : S, B₂ (f x) (f y) = B₁ x y) :
    ∃ e : B₁.IsometryEquiv B₂, ∀ x : S, e x = f x := by
  obtain ⟨e, he, hext⟩ := hB₁.exists_extend_aux hn₁ hB₂ hn₂ hdim _ ⟨S, f⟩ rfl hf hB
  exact ⟨{ e with map_app' := he }, hext⟩

end LinearMap.BilinForm
