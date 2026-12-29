/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-!
# Perturbing an almost complex structure near finitely many disjoint compact sets

Transversality for finitely many disjoint compact pseudoholomorphic curves is achieved by changing
the almost complex structure `J` near one curve at a time, away from the others. This file proves
the general form of this argument,
`TauCeti.SmoothAlmostComplexStructure.exists_mem_nhds_forall_of_pairwise_disjoint`. Let `K i` be
finitely many pairwise disjoint compact sets, and let `P J i` and `R J i` be conditions which depend
only on `J` near `K i`, for example that `K i` is a pseudoholomorphic curve, and that this curve is
regular. Suppose that for each single `i` a structure with `P` can be perturbed, near `K i` and
without changing it on `K i`, to one with `R`. Then a structure which satisfies `P` for all `i` has
a perturbation which satisfies `R` for all `i` at once.

The perturbations stay in a given set `𝒜` of structures, such as the structures compatible with a
two-form, and "arbitrarily small" refers to any given topology on the space of structures, such as
the `C^∞` topology `TauCeti.SmoothAlmostComplexStructure.frameTopology`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.2 (transversality by variation of the almost complex
  structure).
-/

public section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [T2Space X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- **Perturbing near finitely many disjoint compact sets at once.** Let `K i` be finitely many
pairwise disjoint compact subsets of an open set `O`, and let `P J i` and `R J i` be conditions on
an almost complex structure `J` which depend only on `J` near `K i`. Suppose that every structure
`J₁ ∈ 𝒜` with `P J₁ i` has, in each of its neighbourhoods, a structure `J₂ ∈ 𝒜` with `R J₂ i` that
is equal to `J₁` on `K i` and outside a given neighbourhood of `K i`. If `J ∈ 𝒜` satisfies `P J i`
for all `i`, then every neighbourhood of `J` contains a structure `J' ∈ 𝒜`, equal to `J` on all
`K i` and outside `O`, with `R J' i` for all `i`. -/
theorem exists_mem_nhds_forall_of_pairwise_disjoint
    [TopologicalSpace (SmoothAlmostComplexStructure I X)] {ι : Type*} [Finite ι] {K : ι → Set X}
    {O : Set X} {𝒜 : Set (SmoothAlmostComplexStructure I X)}
    {P R : SmoothAlmostComplexStructure I X → ι → Prop} (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise fun i j ↦ Disjoint (K i) (K j)) (hO : IsOpen O) (hKO : ∀ i, K i ⊆ O)
    (hP : ∀ {J J' i}, (∀ᶠ z in 𝓝ˢ (K i), J'.toEndomorphism z = J.toEndomorphism z) →
      P J i → P J' i)
    (hR : ∀ {J J' i}, (∀ᶠ z in 𝓝ˢ (K i), J'.toEndomorphism z = J.toEndomorphism z) →
      R J i → R J' i)
    (hstep : ∀ i, ∀ J₁ ∈ 𝒜, P J₁ i → ∀ V, IsOpen V → K i ⊆ V → ∀ 𝒰 ∈ 𝓝 J₁, ∃ J₂ ∈ 𝒰, J₂ ∈ 𝒜 ∧
      (∀ z ∉ V, J₂.toEndomorphism z = J₁.toEndomorphism z) ∧
      (∀ z ∈ K i, J₂.toEndomorphism z = J₁.toEndomorphism z) ∧ R J₂ i)
    {J : SmoothAlmostComplexStructure I X} (hJ : J ∈ 𝒜) (hPJ : ∀ i, P J i) :
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, J' ∈ 𝒜 ∧ (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      ∀ i, (∀ z ∈ K i, J'.toEndomorphism z = J.toEndomorphism z) ∧ R J' i := by
  intro 𝒰 h𝒰
  obtain ⟨𝒰', h𝒰', ho, hJ𝒰'⟩ := mem_nhds_iff.1 h𝒰
  -- Treat the sets `K i` one after the other: `s` is the set of indices already treated.
  suffices ∃ J' ∈ 𝒰', J' ∈ 𝒜 ∧ (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      (∀ i, ∀ z ∈ K i, J'.toEndomorphism z = J.toEndomorphism z) ∧
        (∀ i ∈ univ, R J' i) ∧ ∀ i ∉ univ, P J' i from
    let ⟨J', hJ', h𝒜, hJ'O, hval, hreg, _⟩ := this
    ⟨J', h𝒰' hJ', h𝒜, hJ'O, fun i ↦ ⟨hval i, hreg i (mem_univ i)⟩⟩
  refine finite_univ.induction_on (motive := fun s _ ↦ ∃ J' ∈ 𝒰', J' ∈ 𝒜 ∧
    (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      (∀ i, ∀ z ∈ K i, J'.toEndomorphism z = J.toEndomorphism z) ∧
        (∀ i ∈ s, R J' i) ∧ ∀ i ∉ s, P J' i) _
    ⟨J, hJ𝒰', hJ, by simp, by simp, by simp, fun i _ ↦ hPJ i⟩ ?_
  rintro i s hi - ⟨J₁, hJ₁𝒰, h𝒜₁, hJ₁O, hval₁, hR₁, hP₁⟩
  -- Separate `K i` from the other sets, and change `J₁` only near `K i`.
  obtain ⟨V, V', hV, hV', hKV, hKV', hd⟩ := SeparatedNhds.of_isCompact_isCompact (hK i)
    ((toFinite {j | j ≠ i}).isCompact_biUnion fun j _ ↦ hK j)
    (disjoint_iUnion₂_right.2 fun j hj ↦ hdisj (Ne.symm hj))
  obtain ⟨J₂, hJ₂𝒰, h𝒜₂, hJ₂O, hval₂, hR₂⟩ := hstep i J₁ h𝒜₁ (hP₁ i hi) (O ∩ V) (hO.inter hV)
    (subset_inter (hKO i) hKV) 𝒰' (ho.mem_nhds hJ₁𝒰)
  -- Near the other sets `J₂` is `J₁`.
  have hnear {j} (hj : j ≠ i) :
      ∀ᶠ z in 𝓝ˢ (K j), J₂.toEndomorphism z = J₁.toEndomorphism z :=
    mem_of_superset (hV'.mem_nhdsSet.2 fun z hz ↦ hKV' (mem_biUnion hj hz)) fun z hz ↦
      hJ₂O z fun h ↦ hd.le_bot ⟨h.2, hz⟩
  refine ⟨J₂, hJ₂𝒰, h𝒜₂, fun z hz ↦ (hJ₂O z fun h ↦ hz h.1).trans (hJ₁O z hz), fun j z hz ↦ ?_,
    forall_mem_insert.2 ⟨hR₂, fun j hj ↦ hR (hnear (ne_of_mem_of_not_mem hj hi)) (hR₁ j hj)⟩,
    fun j hj ↦ ?_⟩
  · rcases eq_or_ne j i with rfl | hne
    · exact (hval₂ z hz).trans (hval₁ j z hz)
    · exact ((hnear hne).self_of_nhdsSet z hz).trans (hval₁ j z hz)
  · rw [mem_insert_iff, not_or] at hj
    exact hP (hnear hj.1) (hP₁ j hj.2)

end TauCeti.SmoothAlmostComplexStructure
