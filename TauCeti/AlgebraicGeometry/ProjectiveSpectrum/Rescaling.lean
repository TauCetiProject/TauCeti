/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Equality

/-!
# Rescaling of graded projective maps

Graded maps differing in each degree `n` by a factor `r n` induce the same scheme morphism on
projective spectra. The factors need not be units: since both maps cover the irrelevant ideal,
comparing powers of a homogeneous element of positive degree shows that the relevant factors
lie outside every relevant homogeneous prime. The result includes the maps on structure
sheaves, so it applies over nonreduced coefficient rings. In particular, with `r n = cⁿ`, it
supplies the scalar invariance required to pass from linear to projective transformations.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
-/

public section

open CategoryTheory HomogeneousLocalization

namespace AlgebraicGeometry.ProjectiveSpectrum

variable {A B σ τ : Type*} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Rescaling homogeneous elements of degree `n` by `r n` leaves the projective point map
unchanged. -/
theorem comap_eq_of_rescaling (f g : 𝒜 →+*ᵍ ℬ) (r : ℕ → B)
    (h : ∀ n, ∀ a ∈ 𝒜 n, g a = r n * f a)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (p : ProjectiveSpectrum ℬ) : comap f hf p = comap g hg p := by
  -- The contraction along `g` is relevant, so some homogeneous `s` of positive degree `d`
  -- has `g s ∉ p`.
  obtain ⟨d, hd, s, hs, hgs⟩ : ∃ d > 0, ∃ s ∈ 𝒜 d, g s ∉ p.asHomogeneousIdeal.toIdeal :=
    (comap g hg p).exists_le_mem_notMem 1
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro n a ha
  -- Membership in the contracted homogeneous ideal is membership of the image.
  change f a ∈ p.asHomogeneousIdeal.toIdeal ↔ g a ∈ p.asHomogeneousIdeal.toIdeal
  -- Comparing `s ^ n` and `a ^ d` in degree `d * n`: the factor `r (d * n)` lies outside `p`.
  have hr : r (d * n) ∉ p.asHomogeneousIdeal.toIdeal := by
    intro hr
    apply hgs
    apply p.isPrime.mem_of_pow_mem n
    rw [← map_pow, h (d * n) _ (mul_comm n d ▸ SetLike.pow_mem_graded n hs)]
    exact Ideal.mul_mem_right _ _ hr
  rw [← p.isPrime.pow_mem_iff_mem (r := f a) d hd, ← p.isPrime.pow_mem_iff_mem (r := g a) d hd,
    ← map_pow f, ← map_pow g, h (d * n) _ (SetLike.pow_mem_graded d ha),
    p.isPrime.mul_mem_iff_mem_or_mem, or_iff_right hr]

end AlgebraicGeometry.ProjectiveSpectrum

namespace AlgebraicGeometry.Proj

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The pullback along `Proj.map f hf` of a section, restricted to an open `V` of the preimage,
is given pointwise by `Proj.comapStructureSheafFun`. -/
private theorem val_map_app_map (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (U : (Proj 𝒜).Opens) {V : (Proj ℬ).Opens} (i : V ⟶ map f hf ⁻¹ᵁ U) (s : Γ(Proj 𝒜, U)) :
    (((map f hf).app U ≫ (Proj ℬ).presheaf.map i.op).hom s).val =
      comapStructureSheafFun f hf U V i.le s.val :=
  rfl

/-- The pullback along `Proj.map f hf` of a section is given pointwise by
`Proj.comapStructureSheafFun`. -/
private theorem val_map_app (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (U : (Proj 𝒜).Opens) (s : Γ(Proj 𝒜, U)) :
    (((map f hf).app U).hom s).val = comapStructureSheafFun f hf U _ subset_rfl s.val :=
  rfl

/-- Multiplying a graded map in each degree `n` by `r n` does not change its induced scheme
morphism on `Proj`. -/
theorem map_eq_of_rescaling (f g : 𝒜 →+*ᵍ ℬ) (r : ℕ → B)
    (h : ∀ n, ∀ a ∈ 𝒜 n, g a = r n * f a)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g) :
    map f hf = map g hg := by
  have hb : (map f hf).base = (map g hg).base := by
    ext p
    exact ProjectiveSpectrum.comap_eq_of_rescaling f g r h hf hg p
  apply Scheme.Hom.ext hb
  intro U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  apply Subtype.ext
  -- Both sections are given pointwise by the homogeneous local-ring maps.
  rw [val_map_app_map, val_map_app]
  funext p
  apply val_injective
  let pf : U := ⟨ProjectiveSpectrum.comap f hf p.val, by
    rw [ProjectiveSpectrum.comap_eq_of_rescaling f g r h hf hg]
    exact p.property⟩
  let pg : U := ⟨ProjectiveSpectrum.comap g hg p.val, p.property⟩
  have hp : pf = pg := Subtype.ext (ProjectiveSpectrum.comap_eq_of_rescaling f g r h hf hg p.val)
  simp only [comapStructureSheafFun]
  have hl (q q' : U) (hq : q = q')
      (hqf : q.val.asHomogeneousIdeal.toIdeal = p.val.asHomogeneousIdeal.toIdeal.comap f)
      (hqg : q'.val.asHomogeneousIdeal.toIdeal = p.val.asHomogeneousIdeal.toIdeal.comap g) :
      letI := q.val.isPrime
      letI := q'.val.isPrime
      (localRingHom f _ _ hqf (s.val q)).val =
        (localRingHom g _ _ hqg (s.val q')).val := by
    subst q'
    apply congrArg val
    exact DFunLike.congr_fun
      (HomogeneousLocalization.map_eq_of_rescaling f g r h
        (Localization.le_comap_primeCompl_iff.mpr (hqf ▸ le_rfl))
        (Localization.le_comap_primeCompl_iff.mpr (hqg ▸ le_rfl))) (s.val q)
  exact hl pf pg hp rfl rfl

end AlgebraicGeometry.Proj
