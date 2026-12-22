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

Graded maps differing in degree `n` by a factor `cⁿ` induce the same scheme morphism on
projective spectra. The scalar `c` need not be a unit: since both maps cover the irrelevant
ideal, `c` lies outside every relevant homogeneous prime. The result includes the maps on
structure sheaves, so it applies over nonreduced coefficient rings. In particular it supplies
the scalar invariance required to pass from linear to projective transformations.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
-/

public section

open CategoryTheory HomogeneousLocalization

namespace AlgebraicGeometry.Proj

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Rescaling homogeneous elements of degree `n` by `cⁿ` leaves the projective point map
unchanged. -/
theorem comap_eq_of_rescaling (f g : 𝒜 →+*ᵍ ℬ) (c : B)
    (h : ∀ n, ∀ a ∈ 𝒜 n, g a = c ^ n * f a)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (p : ProjectiveSpectrum ℬ) : ProjectiveSpectrum.comap f hf p =
      ProjectiveSpectrum.comap g hg p := by
  -- The contraction along `g` is relevant, so `c` lies outside `p`.
  have hc : c ∉ p.asHomogeneousIdeal.toIdeal := by
    intro hc
    apply (ProjectiveSpectrum.comap g hg p).not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le]
    intro n hn a ha
    change g a ∈ p.asHomogeneousIdeal.toIdeal
    rw [h n a ha]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hc n hn)
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro n a ha
  -- Membership in the contracted homogeneous ideal is membership of the image.
  change f a ∈ p.asHomogeneousIdeal.toIdeal ↔ g a ∈ p.asHomogeneousIdeal.toIdeal
  rw [h n a ha, p.isPrime.mul_mem_iff_mem_or_mem,
    or_iff_right (mt (p.isPrime.mem_of_pow_mem n) hc)]

/-- Multiplying a degree-`n` graded map by `cⁿ` does not change its induced scheme morphism
on `Proj`. -/
theorem map_eq_of_rescaling (f g : 𝒜 →+*ᵍ ℬ) (c : B)
    (h : ∀ n, ∀ a ∈ 𝒜 n, g a = c ^ n * f a)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g) :
    map f hf = map g hg := by
  have hb : (map f hf).base = (map g hg).base := by
    ext p
    exact comap_eq_of_rescaling f g c h hf hg p
  apply Scheme.Hom.ext hb
  intro U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  apply Subtype.ext
  funext p
  apply val_injective
  let pf : U := ⟨ProjectiveSpectrum.comap f hf p.val, by
    rw [comap_eq_of_rescaling f g c h hf hg]
    exact p.property⟩
  let pg : U := ⟨ProjectiveSpectrum.comap g hg p.val, p.property⟩
  have hp : pf = pg := Subtype.ext (comap_eq_of_rescaling f g c h hf hg p.val)
  -- Unfold the section maps: restriction transports the evaluation point, and
  -- projective pullback applies the homogeneous local-ring map to its value.
  change (localRingHom f _ _ rfl (s.val pf)).val =
    (localRingHom g _ _ rfl (s.val pg)).val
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
      (HomogeneousLocalization.map_eq_of_rescaling f g (c ^ ·) h
        (Localization.le_comap_primeCompl_iff.mpr (hqf ▸ le_rfl))
        (Localization.le_comap_primeCompl_iff.mpr (hqg ▸ le_rfl))) (s.val q)
  exact hl pf pg hp rfl rfl

end AlgebraicGeometry.Proj
