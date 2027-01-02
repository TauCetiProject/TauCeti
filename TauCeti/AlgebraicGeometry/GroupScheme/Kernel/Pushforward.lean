/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# The direct image of the structure sheaf along a homomorphism of group schemes

Let `f : G ⟶ H` be a finite locally free homomorphism of group schemes over `S`, with kernel `K`.
The kernel pair `G ×_H G` of `f` is `G × K`, by translation along the kernel. So by flat base change
`f^* f_* 𝒪_G` is the direct image of the structure sheaf along the first projection `G × K ⟶ G`,
which is a base change of the structure morphism `π_K : K ⟶ S`:

`f^* f_* 𝒪_G ≅ π_G^* (π_K)_* 𝒪_K`.

In particular `f^* f_* 𝒪_G` is free if `S` is the spectrum of a semilocal ring, for instance of a
field, and `f` has constant degree.

## Main declarations

* `TauCeti.GroupScheme.nonempty_pullback_pushforward_unit_iso_pullback_pushforward_kernel`:
  `f^* f_* 𝒪_G ≅ π_G^* (π_K)_* 𝒪_K`.
* `TauCeti.GroupScheme.nonempty_pullback_pushforward_unit_iso_free`: `f^* f_* 𝒪_G` is free over a
  semilocal base.

## References

* D. Mumford, *Abelian Varieties*, §12, Theorem 2.
-/

public section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

/-- **The direct image of the structure sheaf, pulled back to the source.** Let `f : G ⟶ H` be a
finite locally free homomorphism of group schemes over `S`, with kernel `K`, and let `π_G` and `π_K`
be the structure morphisms of `G` and `K`. Then `f^* f_* 𝒪_G ≅ π_G^* (π_K)_* 𝒪_K`. -/
theorem nonempty_pullback_pushforward_unit_iso_pullback_pushforward_kernel {S : Scheme.{u}}
    {G H : Grp (Over S)} (f : G ⟶ H) [IsFinite f.hom.hom.left]
    [Flat f.hom.hom.left] [LocallyOfFinitePresentation f.hom.hom.left] :
    Nonempty ((FiniteLocallyFreeSheaf.pullback f.hom.hom.left).obj
        ((FiniteLocallyFreeSheaf.pushforward f.hom.hom.left).obj (𝟙_ _)) ≅
      (FiniteLocallyFreeSheaf.pullback G.X.hom).obj
        ((FiniteLocallyFreeSheaf.pushforward (kernel f).X.hom).obj (𝟙_ _))) := by
  -- The first projection `q : G × K ⟶ G` is the base change of `f` along itself, by translation
  -- along the kernel, and a base change of the structure morphism of the kernel.
  let q := CartesianMonoidalCategory.fst G.X (kernel f).X
  have hk : IsPullback (rightTranslationAlong (kernel.ι f).hom.hom).left q.left
      f.hom.hom.left f.hom.hom.left := by
    simpa only [Over.forget_map, Over.forget_obj] using
      ((isKernelPair_rightTranslationAlong_of_isPullback_one f.hom.hom (kernel.ι f).hom.hom
        (isPullback_kernel_hom f)).map (Over.forget _)).flip
  have hq := Over.isPullback_snd_left_fst_left G.X (kernel f).X
  have : IsFinite q.left := MorphismProperty.of_isPullback hq inferInstance
  have : Flat q.left := MorphismProperty.of_isPullback hq inferInstance
  have : LocallyOfFinitePresentation q.left := MorphismProperty.of_isPullback hq inferInstance
  exact ⟨FiniteLocallyFreeSheaf.pullbackPushforwardIso _ hk _ ≪≫
    (FiniteLocallyFreeSheaf.pushforward q.left).mapIso
      (FiniteLocallyFreeSheaf.pullbackUnitIso _ ≪≫
        (FiniteLocallyFreeSheaf.pullbackUnitIso _).symm) ≪≫
    (FiniteLocallyFreeSheaf.pullbackPushforwardIso _ hq _).symm⟩

/-- **Over a semilocal base, the direct image of the structure sheaf becomes free on the source.**
Let `f : G ⟶ H` be a finite locally free homomorphism of group schemes over the spectrum of a ring
with finitely many maximal ideals, for instance a local ring, of constant degree `n`. Then
`f^* f_* 𝒪_G ≅ 𝒪_G^n`. Over a general base this fails: if `H` is trivial, the pullback of
`f^* f_* 𝒪_G` along the unit section of `G` is the direct image of `𝒪_G` on the base, which need not
be free. -/
theorem nonempty_pullback_pushforward_unit_iso_free {R : CommRingCat.{u}}
    [Finite (MaximalSpectrum R)]
    {G H : Grp (Over (Spec R))} (f : G ⟶ H) [IsFinite f.hom.hom.left] [Flat f.hom.hom.left]
    [LocallyOfFinitePresentation f.hom.hom.left] {n : ℕ}
    (hn : ∀ s, degree f s = n) :
    Nonempty ((FiniteLocallyFreeSheaf.pullback f.hom.hom.left).obj
        ((FiniteLocallyFreeSheaf.pushforward f.hom.hom.left).obj (𝟙_ _)) ≅
      FiniteLocallyFreeSheaf.free G.X.left (ULift.{u} (Fin n))) := by
  obtain ⟨e⟩ := nonempty_pullback_pushforward_unit_iso_pullback_pushforward_kernel f
  -- The vector bundle `(π_K)_* 𝒪_K` on the base is free, of rank `n`.
  obtain ⟨e'⟩ := FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum
    ((FiniteLocallyFreeSheaf.pushforward (kernel f).X.hom).obj (𝟙_ _)) (n := n) fun s ↦
      (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply _ _).trans
        ((degree_apply f _).symm.trans (hn s))
  exact ⟨e ≪≫ (FiniteLocallyFreeSheaf.pullback G.X.hom).mapIso e' ≪≫
    FiniteLocallyFreeSheaf.pullbackFreeIso _ _⟩

end TauCeti.GroupScheme
