/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Ring.DirectLimit

/-!
# The Berkovich spectrum of a completed direct limit

Let `(A i, f i j)` be a directed system of seminormed rings whose transition maps do not increase
the norm. Its colimit among complete normed rings with contractive homomorphisms is the separated
completion of `TauCeti.SeminormedDirectLimit f hf`, the algebraic direct limit with the infimum
seminorm. This file proves that the Berkovich spectrum turns this colimit into a limit: restriction
to the stages is a homeomorphism from the spectrum of the completed direct limit onto the space of
compatible families of points of the spectra `M(A i)`.

## Main definitions

* `TauCeti.Spectrum.compatibleFamilies`: the inverse limit of the spectra of a directed system, as
  a subspace of their product.
* `TauCeti.Spectrum.directLimitHomeomorph`: the spectrum of the seminormed direct limit is the
  inverse limit of the spectra.
* `TauCeti.Spectrum.completionDirectLimitHomeomorph`: the same for the completed direct limit.

## Main results

* `TauCeti.Spectrum.directLimitHomeomorph_comap_map`,
  `TauCeti.Spectrum.completionDirectLimitHomeomorph_comap_mapRingHom`: the homeomorphisms are
  natural in the directed system.

## References

* P. Scholze, *Berkovich motives*, preprint, 2024, Proposition 3.2,
  <https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf>.
* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.2.
-/

public section

noncomputable section

open UniformSpace

namespace TauCeti

namespace Spectrum

variable {ι : Type*} [Preorder ι] {A : ι → Type*} [∀ i, SeminormedRing (A i)]

/-- The inverse limit of the Berkovich spectra of a system of seminormed rings along homomorphisms
that do not increase the norm: the families of points `x i` of `M(A i)` such that `x j` restricts
to `x i` for all `i ≤ j`. -/
def compatibleFamilies (f : ∀ i j, i ≤ j → A i →+* A j)
    (hf : ∀ i j h (a : A i), ‖f i j h a‖ ≤ ‖a‖) : Set (∀ i, Spectrum (A i)) :=
  {x | ∀ i j h, comap (f i j h) (RingHom.isBounded_of_norm_le (hf i j h)) (x j) = x i}

/-- A family of points is compatible exactly when its values are preserved by the transition
maps. -/
theorem mem_compatibleFamilies {f : ∀ i j, i ≤ j → A i →+* A j}
    {hf : ∀ i j h (a : A i), ‖f i j h a‖ ≤ ‖a‖} {x : ∀ i, Spectrum (A i)} :
    x ∈ compatibleFamilies f hf ↔ ∀ i j h a, x j (f i j h a) = x i a := by
  simp [compatibleFamilies, DFunLike.ext_iff]

variable [IsDirectedOrder ι] [Nonempty ι] {f : ∀ i j, i ≤ j → A i →+* A j}
  [DirectedSystem A (f · · ·)] {hf : ∀ i j h (a : A i), ‖f i j h a‖ ≤ ‖a‖}

open SeminormedDirectLimit

/-! ### Descent of compatible families -/

/-- The common value of a compatible family on the representatives of an element. -/
private def descend (x : compatibleFamilies f hf) (z : SeminormedDirectLimit f hf) : ℝ :=
  _root_.DirectLimit.lift f (fun i a ↦ x.val i a)
    (fun i j h a ↦ (mem_compatibleFamilies.1 x.property i j h a).symm) (ringEquiv f hf z)

private theorem descend_of (x : compatibleFamilies f hf) (i : ι) (a : A i) :
    descend x (of f hf i a) = x.val i a := by
  simp [descend]

private theorem descend_zero (x : compatibleFamilies f hf) : descend x 0 = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← map_zero (of f hf i), descend_of, map_zero]

private theorem descend_one (x : compatibleFamilies f hf) : descend x 1 = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← map_one (of f hf i), descend_of, map_one]

private theorem descend_neg (x : compatibleFamilies f hf) (z : SeminormedDirectLimit f hf) :
    descend x (-z) = descend x z := by
  obtain ⟨i, a, rfl⟩ := exists_of z
  rw [← map_neg, descend_of, descend_of, map_neg_eq_map]

private theorem descend_mul (x : compatibleFamilies f hf) (z w : SeminormedDirectLimit f hf) :
    descend x (z * w) = descend x z * descend x w := by
  obtain ⟨i, a, b, rfl, rfl⟩ := exists_of₂ z w
  rw [← map_mul, descend_of, descend_of, descend_of, map_mul]

private theorem descend_add_le (x : compatibleFamilies f hf) (z w : SeminormedDirectLimit f hf) :
    descend x (z + w) ≤ descend x z + descend x w := by
  obtain ⟨i, a, b, rfl, rfl⟩ := exists_of₂ z w
  rw [← map_add, descend_of, descend_of, descend_of]
  exact map_add_le_add _ _ _

private theorem descend_le_norm (x : compatibleFamilies f hf) (z : SeminormedDirectLimit f hf) :
    descend x z ≤ ‖z‖ :=
  le_norm_of_forall fun i a ha ↦ by
    rw [← ha, descend_of]
    exact (x.val i).apply_le_norm a

/-- The point of the spectrum of the direct limit defined by a compatible family of points. -/
def ofCompatibleFamily (x : compatibleFamilies f hf) : Spectrum (SeminormedDirectLimit f hf) where
  toMulRingSeminorm :=
    { toFun := descend x
      map_zero' := descend_zero x
      add_le' := descend_add_le x
      neg' := descend_neg x
      map_one' := descend_one x
      map_mul' := descend_mul x }
  apply_le_norm' := descend_le_norm x

/-- The point defined by a compatible family takes the value `x i a` at the image of `a : A i`. -/
@[simp]
theorem ofCompatibleFamily_of (x : compatibleFamilies f hf) (i : ι) (a : A i) :
    ofCompatibleFamily x (of f hf i a) = x.val i a :=
  descend_of x i a

/-! ### The homeomorphisms -/

/-- Restriction to the stages, as an equivalence. -/
private def directLimitEquiv :
    Spectrum (SeminormedDirectLimit f hf) ≃ compatibleFamilies f hf where
  toFun y := ⟨fun i ↦ comap (of f hf i) (RingHom.isBounded_of_norm_le (norm_of_le i)) y,
    mem_compatibleFamilies.2 fun i j h a ↦ by simp⟩
  invFun := ofCompatibleFamily
  left_inv y := ext fun z ↦ by
    obtain ⟨i, a, rfl⟩ := exists_of z
    simp
  right_inv x := Subtype.ext <| funext fun i ↦ ext fun a ↦ by simp

/-- Restriction to the stages is a homeomorphism from the Berkovich spectrum of the seminormed
direct limit onto the inverse limit of the spectra of the stages. -/
def directLimitHomeomorph :
    Spectrum (SeminormedDirectLimit f hf) ≃ₜ compatibleFamilies f hf :=
  Continuous.homeoOfEquivCompactToT2 (f := directLimitEquiv) <|
    Continuous.subtype_mk (continuous_pi fun i ↦
      (comap (of f hf i) (RingHom.isBounded_of_norm_le (norm_of_le i))).continuous) _

/-- The components of `directLimitHomeomorph` are the restrictions along the canonical maps. -/
@[simp]
theorem directLimitHomeomorph_apply (y : Spectrum (SeminormedDirectLimit f hf)) (i : ι) :
    (directLimitHomeomorph y).val i =
      comap (of f hf i) (RingHom.isBounded_of_norm_le (norm_of_le i)) y :=
  (rfl)

/-- The inverse of `directLimitHomeomorph` descends a compatible family to the direct limit. -/
@[simp]
theorem directLimitHomeomorph_symm_apply (x : compatibleFamilies f hf) :
    directLimitHomeomorph.symm x = ofCompatibleFamily x :=
  (rfl)

/-- **The Berkovich spectrum of a completed direct limit.** Restriction to the stages is a
homeomorphism from the spectrum of the completion of the seminormed direct limit onto the inverse
limit of the spectra of the stages. -/
def completionDirectLimitHomeomorph :
    Spectrum (Completion (SeminormedDirectLimit f hf)) ≃ₜ compatibleFamilies f hf :=
  completionHomeomorph.trans directLimitHomeomorph

/-- The components of `completionDirectLimitHomeomorph` are the restrictions along the canonical
maps from the stages into the completed direct limit. -/
@[simp]
theorem completionDirectLimitHomeomorph_apply
    (y : Spectrum (Completion (SeminormedDirectLimit f hf))) (i : ι) (a : A i) :
    (completionDirectLimitHomeomorph y).val i a = y (of f hf i a) := by
  simp [completionDirectLimitHomeomorph]

/-- The inverse of `completionDirectLimitHomeomorph` descends a compatible family to the direct
limit and extends it by continuity. -/
@[simp]
theorem completionDirectLimitHomeomorph_symm_apply (x : compatibleFamilies f hf) :
    completionDirectLimitHomeomorph.symm x = (ofCompatibleFamily x).extendCompletion := by
  simp [completionDirectLimitHomeomorph]

/-! ### Naturality -/

section Naturality

variable {A' : ι → Type*} [∀ i, SeminormedRing (A' i)] {f' : ∀ i j, i ≤ j → A' i →+* A' j}
  [DirectedSystem A' (f' · · ·)] {hf' : ∀ i j h (a : A' i), ‖f' i j h a‖ ≤ ‖a‖}
  (φ : ∀ i, A i →+* A' i) (hφ : ∀ i j h a, φ j (f i j h a) = f' i j h (φ i a))
  (hφn : ∀ i a, ‖φ i a‖ ≤ ‖a‖)

/-- `directLimitHomeomorph` is natural for morphisms of directed systems that do not increase the
norms. -/
theorem directLimitHomeomorph_comap_map (y : Spectrum (SeminormedDirectLimit f' hf')) (i : ι) :
    (directLimitHomeomorph (comap (map (hf := hf) φ hφ)
      (RingHom.isBounded_of_norm_le (norm_map_le φ hφ hφn)) y)).val i =
      comap (φ i) (RingHom.isBounded_of_norm_le (hφn i)) ((directLimitHomeomorph y).val i) :=
  ext fun a ↦ by simp

/-- `completionDirectLimitHomeomorph` is natural for morphisms of directed systems that do not
increase the norms. -/
theorem completionDirectLimitHomeomorph_comap_mapRingHom
    (y : Spectrum (Completion (SeminormedDirectLimit f' hf'))) (i : ι) :
    (completionDirectLimitHomeomorph (comap
      (Completion.mapRingHom (map (hf := hf) φ hφ)
        (RingHom.continuous_of_norm_le (norm_map_le φ hφ hφn)))
      (Completion.isBounded_mapRingHom (RingHom.isBounded_of_norm_le (norm_map_le φ hφ hφn))
        (RingHom.continuous_of_norm_le (norm_map_le φ hφ hφn))) y)).val i =
      comap (φ i) (RingHom.isBounded_of_norm_le (hφn i))
        ((completionDirectLimitHomeomorph y).val i) :=
  ext fun a ↦ by
    simp only [completionDirectLimitHomeomorph_apply, comap_apply, Completion.mapRingHom_coe,
      map_of]

end Naturality

end Spectrum

end TauCeti
