/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.BaseChange
public import TauCeti.AlgebraicGeometry.NashBlowup.UniversalProperty

/-!
# Checks for the universal property and the base change of the Nash blowup

* Over the smooth locus of dimension `d` the Nash blowup is the smooth locus itself.
* The Nash blowup commutes with every extension of the ground field, which need not be finite,
  algebraic or separable, for every scheme locally of finite type.
* The lift of the projection `ν` of the Nash blowup defined by the Nash cotangent bundle is the
  identity.
* For `X` smooth of relative dimension `d` and any `h : Z ⟶ X`, the lift defined by a quotient of
  `h^* Ω_{X/R}` is `h` under the identification of `X` with its Nash blowup.
* For `X` pure of dimension `d` over a field and reduced `Z`, density of the inverse image of the
  smooth locus is enough for the universal property.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.NashBlowupExample

section Smooth

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ)

-- **Check.** The Nash blowup of the smooth locus of dimension `d` is the smooth locus.
example : IsIso (nashBlowupHom R (smoothLocusOfDim R X d) d) :=
  inferInstance

-- **Check.** If `X` is smooth of relative dimension `d`, every lift to the Nash blowup of `X` is
-- determined by the given morphism to `X`.
example [SmoothOfRelativeDimension d (X ↘ Spec (.of R))] {Z : Scheme.{u}} (h : Z ⟶ X)
    [IsSchemeTheoreticallyDominant (h ⁻¹ᵁ smoothLocusOfDim R X d).ι] {Q : FiniteLocallyFreeSheaf Z}
    (q : (Scheme.Modules.pullback h).obj (X.relativeDifferentials R) ⟶ Q.obj) [Epi q]
    (hq : ∀ x, Q.rank x = d) :
    nashBlowupLift R d h q hq = h ≫ inv (nashBlowupHom R X d) := by
  rw [IsIso.eq_comp_inv, Scheme.Modules.nashModificationLift_toBase]

-- **Check.** The Nash cotangent bundle defines the identity of the Nash blowup.
example [IsSchemeTheoreticallyDominant (nashBlowupHom R X d ⁻¹ᵁ smoothLocusOfDim R X d).ι] :
    nashBlowupLift R d (nashBlowupHom R X d) (nashCotangentπ R X d)
      (Scheme.Modules.rank_nashModificationQuotient _ _ _ _ _) = 𝟙 _ :=
  (Scheme.Modules.eq_nashModificationLift _ _ _ _ _ _ _ _ _ (Category.id_comp _)).symm

end Smooth

-- **Check.** The universal property for `X` pure of dimension `d` over a field and a reduced scheme
-- `Z` over `X` in which the inverse image of the smooth locus is dense.
example (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ} (hd : IsPureDimensional d X) {Z : Scheme.{u}}
    [IsReduced Z] (h : Z ⟶ X) (hZ : Dense (h ⁻¹ᵁ (X ↘ Spec (.of k)).smoothLocus : Set Z))
    {Q : FiniteLocallyFreeSheaf Z}
    (q : (Scheme.Modules.pullback h).obj (X.relativeDifferentials k) ⟶ Q.obj) [Epi q]
    (hq : ∀ x, Q.rank x = d) :
    ∃! l : Z ⟶ nashBlowup k X d, ∃ hl : l ≫ nashBlowupHom k X d = h,
      ∃ e : Q.obj ≅ (Scheme.Modules.pullback l).obj (nashCotangent k X d).obj,
        q ≫ e.hom = (Scheme.Modules.pullbackCongr hl.symm).hom.app _ ≫
          (Scheme.Modules.pullbackComp l (nashBlowupHom k X d)).inv.app _ ≫
          (Scheme.Modules.pullback l).map (nashCotangentπ k X d) :=
  have := isSchemeTheoreticallyDominant_preimage_smoothLocusOfDim_ι k hd h hZ
  existsUnique_comp_nashBlowupHom_eq k d h q hq

-- **Check.** The Nash blowup commutes with every extension of the ground field.
example {k K : Type u} [Field k] [Field K] [Algebra k K] {X' X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X'.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X' ↘ Spec (.of K))] {g : X' ⟶ X}
    (H : IsPullback g (X' ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (d : ℕ) :
    Nonempty (nashBlowup K X' d ≅ pullback (nashBlowup k X d ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  ⟨nashBlowupBaseChangeIso H d⟩

end TauCeti.NashBlowupExample
