/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Support containment loci

For a universally closed family of closed subschemes, the parameters over which the
support lies in a specified open subscheme form an open locus. A morphism of parameter
schemes lands in this locus exactly when the pulled-back subscheme lies in the
inverse image of that open.

## References

* The Stacks Project, *Hilbert scheme of points*, Tag 0B9A.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {S X : Scheme.{u}} (D : X.IdealSheafData) (f : X ⟶ S)

/-- The open locus of points whose fibres in `D` lie in `U`. -/
noncomputable def supportContainmentLocus [UniversallyClosed (D.subschemeι ≫ f)]
    (U : X.Opens) : S.Opens :=
  ⟨((D.subschemeι ≫ f) '' (D.subschemeι ⁻¹' (U : Set X)ᶜ))ᶜ,
    ((D.subschemeι ≫ f).isClosedMap _
      (U.isOpen.isClosed_compl.preimage D.subschemeι.continuous)).isOpen_compl⟩

/-- A parameter belongs to the open locus exactly when every point of the support over
that parameter lies in the given open subscheme. -/
@[simp]
lemma mem_supportContainmentLocus_iff [UniversallyClosed (D.subschemeι ≫ f)]
    (U : X.Opens) (s : S) :
    s ∈ D.supportContainmentLocus f U ↔
      ∀ x ∈ D.support, f x = s → x ∈ U := by
  have hrange (x : X) : x ∈ Set.range D.subschemeι ↔ x ∈ (D.support : Set X) := by
    rw [D.range_subschemeι]
  constructor
  · intro hs x hx hxs
    by_contra hU
    obtain ⟨y, rfl⟩ := (hrange x).mpr hx
    exact hs ⟨y, hU, hxs⟩
  · rintro h ⟨y, hy, rfl⟩
    exact hy (h _ ((hrange _).mp ⟨y, rfl⟩) rfl)

/-- A base change of `D` is supported in the preimage of `U` exactly when the parameter
morphism lands in the support containment locus. -/
lemma range_subset_supportContainmentLocus_iff [UniversallyClosed (D.subschemeι ≫ f)]
    (U : X.Opens) {T X' : Scheme.{u}} {g : T ⟶ S} {p : X' ⟶ X} {q : X' ⟶ T}
    (h : IsPullback p q f g) :
    Set.range g ⊆ D.supportContainmentLocus f U ↔
      ((D.comap p).support : Set X') ⊆ p ⁻¹' (U : Set X) := by
  have hpq (z : X') : f (p z) = g (q z) := by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  rw [support_comap, TopologicalSpace.Closeds.coe_preimage]
  constructor
  · intro H z hz
    exact (D.mem_supportContainmentLocus_iff f U (g (q z))).mp
      (H ⟨q z, rfl⟩) (p z) hz (hpq z)
  · rintro H _ ⟨t, rfl⟩
    refine (D.mem_supportContainmentLocus_iff f U (g t)).mpr fun x hx hxt ↦ ?_
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback h x t hxt
    have hz' : p z ∈ (D.support : Set X) := hz ▸ hx
    exact hz ▸ H hz'

end AlgebraicGeometry.Scheme.IdealSheafData
