/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Representability
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Representability of the Hilbert functor of points from a relatively ample class

Let `f : X ⟶ S` be a proper morphism with a relatively ample line-bundle class. Over an affine open
of `S` the scheme `X` is projective, so a finite set of points in a fibre of `f` has a common affine
neighborhood (`LineBundleClass.IsRelativelyAmple.exists_affineOpens_superset`). The affine Hilbert
charts therefore cover, and the functor of finite locally free closed subschemes of degree `d` is
representable for every `d`, over an arbitrary base scheme
(`Hilbert.isRepresentable_hilbertFunctor_of_isRelativelyAmple`).

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.2.
* N. Nitsure, *Construction of Hilbert and Quot schemes*, in *FGA Explained*.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] {a : LineBundleClass X}

/-- If a proper morphism has a relatively ample line-bundle class, every finite set of points in one
of its fibres lies in an affine open of the source. -/
theorem LineBundleClass.IsRelativelyAmple.exists_affineOpens_superset (ha : a.IsRelativelyAmple f)
    {s : S} {A : Set X} (hA : A.Finite) (hAs : A ⊆ f ⁻¹' {s}) :
    ∃ U : X.affineOpens, A ⊆ U.val := by
  obtain ⟨V, hV, hsV, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  let _ := f.preimageOverAffineOpen hV
  have : IsProper ((f ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(S, V))) :=
    f.property_preimageOverAffineOpen hV @IsProper inferInstance
  have := Scheme.IsProjectiveOver.of_isAmple Γ(S, V) (ha.isAmple_pullback V hV)
  have hAV : A ⊆ Set.range (f ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    have hxs : f x = s := hAs hx
    exact (Scheme.Hom.mem_preimage f).mpr (hxs.symm ▸ hsV)
  obtain ⟨U, hU, hAU, -⟩ := Scheme.exists_isAffineOpen_superset_of_isProjectiveOver Γ(S, V)
    (hA.preimage (f ⁻¹ᵁ V).ι.isOpenEmbedding.injective.injOn) (W := ⊤) (Set.subset_univ _)
  refine ⟨⟨(f ⁻¹ᵁ V).ι ''ᵁ U, hU.image_of_isOpenImmersion _⟩, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hAV hx
  exact ⟨y, hAU hx, rfl⟩

/-- **Hilbert schemes of points of a family with a relatively ample class.** If a proper morphism
has a relatively ample line-bundle class, its functor of finite locally free closed subschemes of
degree `d` is representable for every `d`. The base is arbitrary. -/
theorem Hilbert.isRepresentable_hilbertFunctor_of_isRelativelyAmple (ha : a.IsRelativelyAmple f)
    (d : ℕ) : (hilbertFunctor f d).IsRepresentable :=
  isRepresentable_hilbertFunctor_of_forall_subset_affineOpens f d fun _ _ hA hAs _ ↦
    ha.exists_affineOpens_superset hA hAs

end TauCeti.AlgebraicGeometry
