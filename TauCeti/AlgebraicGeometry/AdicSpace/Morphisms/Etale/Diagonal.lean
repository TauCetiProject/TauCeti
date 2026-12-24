/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Separated
public import Mathlib.CategoryTheory.MorphismProperty.Comma
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Section
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Cancellation
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Section
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FiniteType.Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Etale
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import TauCeti.CategoryTheory.MorphismProperty.Over

/-!
# The diagonal of an étale morphism of adic spaces

Let `f : X ⟶ S` be an étale morphism of analytic adic spaces with `X` locally stably sheafy, so
that `X ×_S X` exists and its projections to `X` are étale. The diagonal `X ⟶ X ×_S X` is a section
of a projection, so it is an open immersion. If `f` is finite étale, the diagonal is also a closed
immersion, so `f` is separated.

Two consequences are drawn.

* The equalizer of two morphisms `u v : Y ⟶ X` over `S` is the base change of the diagonal along
  `(u, v) : Y ⟶ X ×_S X`. So it exists and is the open subspace `(u, v)⁻¹(Δ)` of `Y`, which is also
  closed if `f` is separated, for instance if `f` is finite étale. It is in general smaller than the
  set of points at which `u` and `v` agree as maps of topological spaces. If `S` is locally stably
  sheafy, it follows that the category of étale adic spaces over `S` has equalizers.
* If `h ≫ f` and `f` are étale, then so is `h : Y ⟶ X`: it is the graph `Y ⟶ Y ×_S X`, a section of
  the étale projection to `Y` and hence an open immersion, followed by the étale projection to `X`.

## Main results

* `TauCeti.AdicSpace.IsEtaleLocalDescription.isOpenImmersion_diagonal`,
  `TauCeti.AdicSpace.IsFiniteEtale.isClosedImmersion_diagonal`: the diagonal of an étale morphism is
  an open immersion, and that of a finite étale morphism is also a closed immersion.
* `TauCeti.AdicSpace.IsFiniteEtale.diagonal`, `TauCeti.AdicSpace.IsFiniteEtale.equalizer_ι`: the
  diagonal of a finite étale morphism, and equalizers of morphisms into a finite étale adic space
  over `S`, are finite étale.
* `TauCeti.AdicSpace.IsFiniteEtale.isSeparated`: finite étale morphisms are separated.
* `TauCeti.AdicSpace.IsEtaleLocalDescription.hasEqualizer`,
  `TauCeti.AdicSpace.IsEtaleLocalDescription.isOpenImmersion_equalizer_ι`: morphisms over `S` into
  an étale adic space over `S` have an equalizer, which is an open subspace.
* `TauCeti.AdicSpace.hasEqualizers_over_isEtaleLocalDescription`: the category of étale adic spaces
  over a locally stably sheafy base has equalizers.
* `TauCeti.AdicSpace.IsEtaleLocalDescription.of_comp`: cancellation for étale morphisms.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §1.2, Definition 1.2.2, §2.6, Proposition 2.6.4, and §8.2, Definition 8.2.16.
* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §6, after Definition 6.2, and §14,
  proof of Proposition 14.3.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Lecture 7, Proposition 7.5.2(3).
-/

public section

open CategoryTheory Limits

namespace TauCeti.AdicSpace

universe u

variable {X Y Z S : AdicSpace.{u}} {f : X ⟶ S}

/-! ### The diagonal -/

section Diagonal

variable {p q : Z ⟶ X}

/-- **The diagonal of an étale morphism is an open immersion**, for any fibre product square
`IsPullback p q f f`. -/
theorem IsEtaleLocalDescription.isOpenImmersion_lift_id_id (hs : IsPullback p q f f)
    (hf : IsEtaleLocalDescription f) (hX : X.IsLocallyStablySheafy) :
    PreAdicSpace.IsOpenImmersion (hs.lift (𝟙 X) (𝟙 X) rfl).hom :=
  (hf.of_isPullback_flip hs hX).isOpenImmersion_of_comp_eq_id (hs.lift_fst _ _ _)

/-- **The diagonal of an étale morphism is an open immersion**, for the chosen fibre product
`X ×_S X`, which exists by `IsEtaleLocalDescription.hasPullback`. -/
theorem IsEtaleLocalDescription.isOpenImmersion_diagonal [HasPullback f f]
    (hf : IsEtaleLocalDescription f) (hX : X.IsLocallyStablySheafy) :
    PreAdicSpace.IsOpenImmersion (pullback.diagonal f).hom :=
  (hf.pullback_fst hX).isOpenImmersion_of_comp_eq_id (pullback.diagonal_fst f)

/-- **The diagonal of a finite étale morphism is a closed immersion**, for any fibre product square
`IsPullback p q f f`. It is also an open immersion, by
`IsEtaleLocalDescription.isOpenImmersion_lift_id_id`. -/
theorem IsFiniteEtale.isClosedImmersion_lift_id_id (hs : IsPullback p q f f)
    (hf : IsFiniteEtale f) (hX : X.IsLocallyStablySheafy) :
    PreAdicSpace.IsClosedImmersion (hs.lift (𝟙 X) (𝟙 X) rfl).hom :=
  (hf.of_isPullback_flip hs hX).isClosedImmersion_of_comp_eq_id (hs.lift_fst _ _ _)

/-- **The diagonal of a finite étale morphism is a closed immersion**, for the chosen fibre product
`X ×_S X`. It is also an open immersion, by `IsEtaleLocalDescription.isOpenImmersion_diagonal`. -/
theorem IsFiniteEtale.isClosedImmersion_diagonal [HasPullback f f] (hf : IsFiniteEtale f)
    (hX : X.IsLocallyStablySheafy) :
    PreAdicSpace.IsClosedImmersion (pullback.diagonal f).hom :=
  (hf.pullback_fst hX).isClosedImmersion_of_comp_eq_id (pullback.diagonal_fst f)

/-- **The diagonal of a finite étale morphism is finite étale**, by cancellation applied to a
projection of `X ×_S X`. -/
theorem IsFiniteEtale.diagonal [HasPullback f f] (hf : IsFiniteEtale f)
    (hX : X.IsLocallyStablySheafy) : IsFiniteEtale (pullback.diagonal f) :=
  .of_comp (q := pullback.fst f f)
    (by simpa using hf.isAnalytic_source) (hf.pullback_fst hX)

/-- **Finite étale morphisms are separated.** -/
theorem IsFiniteEtale.isSeparated (hf : IsFiniteEtale f) (hX : X.IsLocallyStablySheafy) :
    IsSeparated f := by
  have := hf.hasPullback f hX
  exact (isSeparated_iff f).mpr ⟨hf.isFinite.locallyOfFiniteType.locallyOfWeaklyFiniteType, hX,
    (hf.isClosedImmersion_diagonal hX).isClosedEmbedding.isClosed_range⟩

end Diagonal

/-! ### Equalizers -/

section Equalizer

variable {u v : Y ⟶ X}

/-- **Morphisms into an étale adic space over `S` have equalizers.** If `f : X ⟶ S` is étale and `X`
is locally stably sheafy, two morphisms `u v : Y ⟶ X` over `S` have an equalizer. -/
theorem IsEtaleLocalDescription.hasEqualizer (hf : IsEtaleLocalDescription f)
    (hX : X.IsLocallyStablySheafy) (h : u ≫ f = v ≫ f) : HasEqualizer u v := by
  have := hf.hasPullback f hX
  have := hf.isOpenImmersion_diagonal hX
  exact hasEqualizer_of_hasPullback_diagonal f h

/-- **The equalizer of two morphisms into an étale adic space over `S` is an open subspace.** -/
theorem IsEtaleLocalDescription.isOpenImmersion_equalizer_ι [HasEqualizer u v]
    (hf : IsEtaleLocalDescription f) (hX : X.IsLocallyStablySheafy) (h : u ≫ f = v ≫ f) :
    PreAdicSpace.IsOpenImmersion (equalizer.ι u v).hom := by
  have := hf.hasPullback f hX
  have := hf.isOpenImmersion_diagonal hX
  exact isOpenImmersion_fst_of_isPullback (isPullback_equalizer_diagonal f h)

/-- The equalizer of two morphisms `u v : Y ⟶ X` over `S` into an étale adic space over `S` is the
open subspace `(u, v)⁻¹(Δ)`, where `Δ ⊆ X ×_S X` is the image of the diagonal. -/
theorem IsEtaleLocalDescription.range_equalizer_ι [HasPullback f f] [HasEqualizer u v]
    (hf : IsEtaleLocalDescription f) (hX : X.IsLocallyStablySheafy) (h : u ≫ f = v ≫ f) :
    Set.range (equalizer.ι u v).hom.base =
      (pullback.lift u v h).hom.base ⁻¹' Set.range (pullback.diagonal f).hom.base := by
  have := hf.isOpenImmersion_diagonal hX
  have hs := isPullback_equalizer_diagonal f h
  rw [← range_pullback_fst_of_isOpenImmersion_right, ← hs.isoPullback_hom_fst, comp_hom_base,
    (isHomeomorph_hom_base_of_isIso hs.isoPullback.hom).surjective.range_comp]

/-- **The equalizer of two morphisms into a separated étale adic space over `S` is open and
closed.** By `IsFiniteEtale.isSeparated`, this applies to finite étale adic spaces over `S`. -/
theorem IsEtaleLocalDescription.isClopen_range_equalizer_ι [HasEqualizer u v]
    (hf : IsEtaleLocalDescription f) (hsep : IsSeparated f) (h : u ≫ f = v ≫ f) :
    IsClopen (Set.range (equalizer.ι u v).hom.base) := by
  have := hsep.hasPullback
  refine ⟨?_, (hf.isOpenImmersion_equalizer_ι hsep.isLocallyStablySheafy h).base_open.isOpen_range⟩
  rw [hf.range_equalizer_ι hsep.isLocallyStablySheafy h]
  exact hsep.isClosed_range_diagonal.preimage (pullback.lift u v h).hom.base.hom.continuous

/-- **The equalizer of two morphisms into a finite étale adic space over `S` is finite étale** over
their source, if that is locally stably sheafy. -/
theorem IsFiniteEtale.equalizer_ι [HasEqualizer u v] (hf : IsFiniteEtale f)
    (hX : X.IsLocallyStablySheafy) (hY : Y.IsLocallyStablySheafy) (h : u ≫ f = v ≫ f) :
    IsFiniteEtale (equalizer.ι u v) := by
  have := hf.hasPullback f hX
  exact .of_isPullback_flip (isPullback_equalizer_diagonal f h) (hf.diagonal hX) hY

/-- **The category of étale adic spaces over a locally stably sheafy adic space has equalizers.** -/
theorem hasEqualizers_over_isEtaleLocalDescription (hS : S.IsLocallyStablySheafy) :
    HasEqualizers ((@IsEtaleLocalDescription.{u}).Over ⊤ S) := by
  have key {A B : (@IsEtaleLocalDescription.{u}).Over ⊤ S} (a b : A ⟶ B) : HasEqualizer a b := by
    have hB : B.left.IsLocallyStablySheafy := hS.of_locallyOfFiniteType B.prop.locallyOfFiniteType
    have h : a.left ≫ B.hom = b.left ≫ B.hom := by simp
    have := B.prop.hasEqualizer hB h
    have := B.prop.isOpenImmersion_equalizer_ι hB h
    exact MorphismProperty.Over.hasEqualizer a b (A.prop.isOpenImmersion_comp _)
  have {A B : (@IsEtaleLocalDescription.{u}).Over ⊤ S} {a b : A ⟶ B} :
      HasLimit (parallelPair a b) := key a b
  exact hasEqualizers_of_hasLimit_parallelPair _

end Equalizer

/-! ### Cancellation -/

/-- **The graph of a morphism into an étale adic space over `S` is an open immersion**: for
`f : X ⟶ S` étale and any `h : Y ⟶ X` with `Y` locally stably sheafy, the morphism
`(𝟙, h) : Y ⟶ Y ×_S X` is an open immersion. -/
theorem IsEtaleLocalDescription.isOpenImmersion_graph (hf : IsEtaleLocalDescription f)
    (hY : Y.IsLocallyStablySheafy) (h : Y ⟶ X) [HasPullback (h ≫ f) f] :
    PreAdicSpace.IsOpenImmersion
      (pullback.lift (𝟙 Y) h (Category.id_comp _) : Y ⟶ pullback (h ≫ f) f).hom :=
  (hf.pullback_fst hY).isOpenImmersion_of_comp_eq_id (pullback.lift_fst _ _ _)

/-- **Cancellation for étale morphisms.** If `f : X ⟶ S` and `h ≫ f : Y ⟶ S` are étale and `X` is
locally stably sheafy, then `h : Y ⟶ X` is étale. In particular every morphism over `S` between
étale adic spaces over a locally stably sheafy `S` is étale. -/
theorem IsEtaleLocalDescription.of_comp {h : Y ⟶ X} (hhf : IsEtaleLocalDescription (h ≫ f))
    (hf : IsEtaleLocalDescription f) (hX : X.IsLocallyStablySheafy) :
    IsEtaleLocalDescription h := by
  have hY : Y.IsLocallyStablySheafy := hX.of_locallyOfFiniteType (.of_comp hhf.locallyOfFiniteType)
  have := hhf.hasPullback f hX
  have := hf.isOpenImmersion_graph hY h
  rw [← pullback.lift_snd (f := h ≫ f) (g := f) (𝟙 Y) h (Category.id_comp _)]
  exact (hhf.pullback_snd hX).isOpenImmersion_comp _

end TauCeti.AdicSpace
