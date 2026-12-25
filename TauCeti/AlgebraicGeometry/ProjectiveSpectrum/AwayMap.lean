/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The standard charts under a map of graded rings

A map `f : 𝒜 ⟶ ℬ` of graded rings induces `Proj.map f : Proj ℬ ⟶ Proj 𝒜`. For `t = f s`, it maps the
chart `Spec ℬ_(t)` to the chart `Spec 𝒜_(s)` by the ring map sending `a / sⁿ` to `f a / tⁿ`
(`AlgebraicGeometry.Proj.exists_awayι_comp_map`).
-/

public section

open CategoryTheory HomogeneousLocalization

universe u

namespace AlgebraicGeometry.Proj

/-- The standard chart of `Proj ℬ` at `t = f s` followed by `Proj.map f` factors through the chart
at `s` by the map sending `a / sⁿ` to `f a / tⁿ`. This is `Proj.awayι_comp_map` for an element `t`
that is only propositionally equal to `f s`. -/
theorem exists_awayι_comp_map {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A]
    [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
    [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) {s : A} {t : B}
    {d : ℕ} (hd : 0 < d) (hs : s ∈ 𝒜 d) (ht : t ∈ ℬ d) (hst : f s = t) :
    ∃ θ : Away 𝒜 s →+* Away ℬ t,
      Proj.awayι ℬ t ht hd ≫ Proj.map f hf =
          Spec.map (CommRingCat.ofHom θ) ≫ Proj.awayι 𝒜 s hs hd ∧
        ∀ (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)),
          θ (Away.mk 𝒜 hs n a ha) = Away.mk ℬ ht n (f a) (f.map_mem ha) := by
  subst hst
  exact ⟨Away.map f s, Proj.awayι_comp_map f hf hd s hs, fun n a ha ↦ Away.map_mk f s hs n a ha⟩

end AlgebraicGeometry.Proj
