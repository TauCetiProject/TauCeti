/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Fppf
import TauCeti.AlgebraicGeometry.Sites.Fppf.Field
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Fppf covers of an algebraically closed field

Let `K` be an algebraically closed field. Every fppf covering of `Spec K` has a section: it is
refined by a finite extension of `K`
(`AlgebraicGeometry.Scheme.exists_finite_extension_of_mem_fppfTopology`), which is `K` itself. Hence
the only fppf covering sieve of `Spec K` is the maximal sieve.

The same holds on the affine fppf site `(CommAlgCat K)ᵒᵖ`, whose object `K` is `Spec K`. In
particular a section of an fppf sheafification over `K` is already a section of the original
presheaf, and two sections of the presheaf over `K` are identified by sheafification only if
they are equal. This identifies the `K`-points of fppf quotient sheaves, such as homogeneous
spaces of affine groups, with the pointwise quotients.

## Main results

* `AlgebraicGeometry.Scheme.eq_top_of_mem_fppfTopology_of_isAlgClosed`: the only fppf covering
  sieve of `Spec K` is the maximal sieve.
* `AlgebraicGeometry.Scheme.eq_top_of_mem_fppfTopology_over_of_isAlgClosed`: the same for a
  geometric point `Spec K ⟶ S` in the fppf topology on schemes over `S`.
* `TauCeti.CommAlgCat.eq_top_of_mem_fppfTopology_of_isAlgClosed`: the same statement on the
  affine fppf site.
* `AlgebraicGeometry.Scheme.Cover.exists_comp_eq_id_of_isAlgClosed`: some member of every fppf
  cover of `Spec K` has a section.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 5, quotient sheaves of affine groups and
  their rational points.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe v u

namespace AlgebraicGeometry.Scheme

variable (K : Type u) [Field K] [IsAlgClosed K]

/-- **Fppf covers of an algebraically closed field split.** The only fppf covering sieve of
`Spec K` is the maximal sieve. -/
theorem eq_top_of_mem_fppfTopology_of_isAlgClosed (S : Sieve (Spec (.of K)))
    (hS : S ∈ fppfTopology (Spec (.of K))) : S = ⊤ := by
  -- A finite extension of `K` is `K` itself, so the refinement of `S` by a finite extension is an
  -- isomorphism.
  obtain ⟨L, _, _, _, hL⟩ := exists_finite_extension_of_mem_fppfTopology K hS
  let e : CommRingCat.of K ≅ CommRingCat.of L :=
    (RingEquiv.ofBijective _
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L))).toCommRingCatIso
  rw [← Sieve.id_mem_iff_eq_top]
  convert S.downward_closed hL (Spec.map e.inv) using 1
  exact ((Spec.map_comp e.hom e.inv).symm.trans (by rw [e.hom_inv_id, Spec.map_id])).symm

/-- **Fppf covers of a geometric point split over any base.** For a morphism
`g : Spec K ⟶ S` from the spectrum of an algebraically closed field, the only covering sieve of
`g` in the fppf topology on schemes over `S` is the maximal sieve. -/
theorem eq_top_of_mem_fppfTopology_over_of_isAlgClosed {S : Scheme.{u}} (g : Spec (.of K) ⟶ S)
    (R : Sieve (Over.mk g)) (hR : R ∈ (fppfTopology.over S) (Over.mk g)) : R = ⊤ :=
  (fppfTopology.forall_mem_over_eq_top_iff (Over.mk g)).2
    (eq_top_of_mem_fppfTopology_of_isAlgClosed K) R hR

variable {K} in
/-- **Fppf covers of an algebraically closed field split, cover form.** Some member of every
fppf cover of `Spec K` has a section. -/
theorem Cover.exists_comp_eq_id_of_isAlgClosed (𝒰 : Cover.{v} fppfPrecoverage (Spec (.of K))) :
    ∃ (i : 𝒰.I₀) (s : Spec (.of K) ⟶ 𝒰.X i), s ≫ 𝒰.f i = 𝟙 _ := by
  obtain ⟨_, s, _, ⟨i⟩, hs⟩ := Sieve.id_mem_iff_eq_top.mpr
    (eq_top_of_mem_fppfTopology_of_isAlgClosed K (Sieve.generate 𝒰.presieve₀)
      (Precoverage.generate_mem_toGrothendieck 𝒰.mem₀))
  exact ⟨i, s, hs⟩

end AlgebraicGeometry.Scheme

namespace TauCeti.CommAlgCat

variable (K : Type u) [Field K] [IsAlgClosed K]

/-- **Fppf covers of an algebraically closed field split, affine form.** On the affine fppf
site over `K`, the only covering sieve of `K` itself is the maximal sieve. -/
theorem eq_top_of_mem_fppfTopology_of_isAlgClosed (S : Sieve (op (CommAlgCat.of K K)))
    (hS : S ∈ fppfTopology K (op (CommAlgCat.of K K))) : S = ⊤ := by
  let _ : (algSpec (CommRingCat.of K)).Full :=
    (algSpec.fullyFaithful (R := CommRingCat.of K)).full
  let _ : (algSpec (CommRingCat.of K)).Faithful :=
    (algSpec.fullyFaithful (R := CommRingCat.of K)).faithful
  rw [fppfTopology_def, Functor.mem_inducedTopology_iff_of_isCoverDense,
    GrothendieckTopology.mem_over_iff] at hS
  have htop : Sieve.overEquiv _ (S.functorPushforward (algSpec (CommRingCat.of K))) = ⊤ :=
    Scheme.eq_top_of_mem_fppfTopology_of_isAlgClosed K _ hS
  -- A fully faithful functor recovers a sieve from its pushforward.
  rw [← Sieve.functorPullback_functorPushforward_eq (F := algSpec (CommRingCat.of K)) (S := S),
    ← (Sieve.overEquiv _).symm_apply_apply (Sieve.functorPushforward _ S), htop,
    OrderIso.map_top]
  exact Sieve.functorPullback_top _ _

end TauCeti.CommAlgCat
