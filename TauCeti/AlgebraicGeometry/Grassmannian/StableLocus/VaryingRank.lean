/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.Basic
public import TauCeti.RingTheory.Grassmannian.VaryingRank
public import TauCeti.AlgebraicGeometry.Scheme.Rank
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.BaseChange
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Limits.Sigma

/-!
# Classifying stable quotients of varying rank

A finite projective quotient need not have constant rank. Its clopen rank fibres decompose the
coefficient ring into a finite product. On each factor its kernel gives a point of the native
fixed-rank stable Grassmannian. These classifying maps assemble into a morphism to the finite
coproduct of stable Grassmannians.

The construction retains arbitrary, possibly nonreduced test algebras. Only the quotient stalk
ranks need a specified bound; a finite flat ambient module of bounded stalk rank supplies such a
bound. The finite index set includes ranks whose fibres are empty, with zero factor rings.

An arbitrary affine point of the coproduct has a canonical clopen decomposition given by its
summand labels. On each piece it classifies a native fixed-rank stable kernel. These local
kernels uniquely recover the original morphism and commute with arbitrary coefficient maps.
For a morphism obtained from a global quotient, its label is the stalk rank of that quotient.
The assembly of the extracted local kernels into a global finite projective quotient and the
resulting global inverse equivalence are not asserted here.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1,
  for stable quotient Grassmannians in finite lattice charts.
* The Stacks Project, Tags 00EE and 089R, for clopen decompositions and quotient Grassmannians.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct PrimeSpectrum Submodule

attribute [local instance] Module.finitePresentation_of_projective

namespace Module.Grassmannian

variable {R M A : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A] [Algebra R A]

section ClassifyingMap

variable (d : ℕ) (t : Module.End R M)

/-- The finite coproduct of the stable quotient Grassmannians of ranks from zero to `d`. -/
noncomputable abbrev schemeStableLocusCoproduct : Scheme.{u} :=
  ∐ fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme

/-- The structure morphism of the finite coproduct of stable quotient Grassmannians. -/
noncomputable def schemeStableLocusCoproductToSpec :
    schemeStableLocusCoproduct d t ⟶ Spec (.of R) :=
  Sigma.desc fun r : Fin (d + 1) ↦
    (schemeStableLocus (r : ℕ) t).subschemeι ≫ toSpec R M r

/-- The structure morphism restricts to the native structure morphism on each rank summand. -/
@[reassoc (attr := simp)]
theorem ι_schemeStableLocusCoproductToSpec (r : Fin (d + 1)) :
    Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r ≫
        schemeStableLocusCoproductToSpec d t =
      (schemeStableLocus (r : ℕ) t).subschemeι ≫ toSpec R M r :=
  Sigma.ι_comp_desc _ _

variable (N : Submodule A (A ⊗[R] M)) [Module.Finite A ((A ⊗[R] M) ⧸ N)]
  [Module.Projective A ((A ⊗[R] M) ⧸ N)]
  (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] M) ⧸ N) p ≤ d)

/-- The classifying morphism of a stable kernel with finite projective, possibly varying-rank
quotient, obtained from the classifying morphisms on its canonical rank factors. -/
noncomputable def stableQuotientToScheme
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A)) :
    Spec (.of A) ⟶ schemeStableLocusCoproduct d t :=
  have := Module.isIso_rankSpecCover A ((A ⊗[R] M) ⧸ N) d hd
  inv (Module.rankSpecCover A ((A ⊗[R] M) ⧸ N) d) ≫ Limits.Sigma.map fun r : Fin (d + 1) ↦
    (schemeStableLocusHomEquiv (r : ℕ) t (Module.rankRing A ((A ⊗[R] M) ⧸ N) r)
      ⟨quotientRankPoint N r, quotientRankPoint_mem_invtSubmodule N hN r⟩).val

/-- On the rank-`r` factor the classifying morphism is the native fixed-rank classifying map
followed by the inclusion of the rank-`r` summand. -/
-- Rewrite before simp normalizes the quotient algebra map to `Ideal.Quotient.mk`.
@[reassoc (attr := simp↓)]
theorem specMap_comp_stableQuotientToScheme
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A)) (r : Fin (d + 1)) :
    Spec.map (CommRingCat.ofHom (algebraMap A (Module.rankRing A ((A ⊗[R] M) ⧸ N) r))) ≫
        stableQuotientToScheme d t N hd hN =
      (schemeStableLocusHomEquiv (r : ℕ) t (Module.rankRing A ((A ⊗[R] M) ⧸ N) r)
        ⟨quotientRankPoint N r, quotientRankPoint_mem_invtSubmodule N hN r⟩).val ≫
          Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r := by
  have := Module.isIso_rankSpecCover A ((A ⊗[R] M) ⧸ N) d hd
  rw [← Module.ι_rankSpecCover A ((A ⊗[R] M) ⧸ N) d r]
  simp only [stableQuotientToScheme, Category.assoc, IsIso.hom_inv_id_assoc,
    Sigma.ι_map]

/-- The rank-`r` factor is the scheme-theoretic pullback of the rank-`r` summand along the
varying-rank classifying morphism. -/
theorem isPullback_specMap_stableQuotientToScheme
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A)) (r : Fin (d + 1)) :
    IsPullback
      (schemeStableLocusHomEquiv (r : ℕ) t (Module.rankRing A ((A ⊗[R] M) ⧸ N) r)
        ⟨quotientRankPoint N r, quotientRankPoint_mem_invtSubmodule N hN r⟩).val
      (Spec.map (CommRingCat.ofHom (algebraMap A (Module.rankRing A ((A ⊗[R] M) ⧸ N) r))))
      (Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r)
      (stableQuotientToScheme d t N hd hN) := by
  have := Module.isIso_rankSpecCover A ((A ⊗[R] M) ⧸ N) d hd
  exact (isPullback_sigmaι_sigmaι_sigmaMap
    (fun r : Fin (d + 1) ↦
      (schemeStableLocusHomEquiv (r : ℕ) t (Module.rankRing A ((A ⊗[R] M) ⧸ N) r)
        ⟨quotientRankPoint N r, quotientRankPoint_mem_invtSubmodule N hN r⟩).val) r).of_iso
    (Iso.refl _) (Iso.refl _) (asIso (Module.rankSpecCover A ((A ⊗[R] M) ⧸ N) d)) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp [stableQuotientToScheme])

/-- The inverse image of the rank-`r` summand is exactly the quotient-rank-`r` fibre. -/
@[simp]
theorem stableQuotientToScheme_preimage_range_ι
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A)) (r : Fin (d + 1)) :
    stableQuotientToScheme d t N hd hN ⁻¹'
        Set.range (Sigma.ι (fun r : Fin (d + 1) ↦
          (schemeStableLocus (r : ℕ) t).subscheme) r) =
      {p | Module.rankAtStalk ((A ⊗[R] M) ⧸ N) p = r} := by
  have h := isPullback_specMap_stableQuotientToScheme d t N hd hN r
  have hrange :
      (Spec.map (CommRingCat.ofHom
        (algebraMap A (Module.rankRing A ((A ⊗[R] M) ⧸ N) r)))).opensRange =
        stableQuotientToScheme d t N hd hN ⁻¹ᵁ
          (Sigma.ι (fun r : Fin (d + 1) ↦
            (schemeStableLocus (r : ℕ) t).subscheme) r).opensRange := by
    simpa only [h.isoPullback_hom_snd, Scheme.Hom.opensRange_pullbackSnd] using
      Scheme.Hom.opensRange_comp_of_isIso h.isoPullback.hom (pullback.snd _ _)
  rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_preimage, ← hrange]
  rw [Scheme.Hom.coe_opensRange]
  rw [LocallyConstant.range_specMap_fiberRing
    (Module.rankLocallyConstant A ((A ⊗[R] M) ⧸ N)) (r : ℕ)]
  ext p
  simp

/-- The varying-rank classifying morphism lies over the ground ring. -/
@[reassoc (attr := simp)]
theorem stableQuotientToScheme_toSpec
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A)) :
    stableQuotientToScheme d t N hd hN ≫ schemeStableLocusCoproductToSpec d t =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  have := Module.isIso_rankSpecCover A ((A ⊗[R] M) ⧸ N) d hd
  apply (cancel_epi (Module.rankSpecCover A ((A ⊗[R] M) ⧸ N) d)).1
  apply Sigma.hom_ext
  intro r
  rw [Module.ι_rankSpecCover_assoc, Module.ι_rankSpecCover_assoc,
    specMap_comp_stableQuotientToScheme_assoc]
  simp only [schemeStableLocusCoproductToSpec, Sigma.ι_comp_desc]
  rw [(schemeStableLocusHomEquiv (r : ℕ) t (Module.rankRing A ((A ⊗[R] M) ⧸ N) r) _).property,
    ← Spec.map_comp]
  rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- The classifying morphism is uniquely specified by its native fixed-rank restrictions on
the canonical quotient-rank factors. -/
theorem eq_stableQuotientToScheme_iff
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A))
    (f : Spec (.of A) ⟶ schemeStableLocusCoproduct d t) :
    f = stableQuotientToScheme d t N hd hN ↔
      ∀ r : Fin (d + 1),
        Spec.map (CommRingCat.ofHom (algebraMap A (Module.rankRing A ((A ⊗[R] M) ⧸ N) r))) ≫ f =
          (schemeStableLocusHomEquiv (r : ℕ) t (Module.rankRing A ((A ⊗[R] M) ⧸ N) r)
            ⟨quotientRankPoint N r,
              quotientRankPoint_mem_invtSubmodule N hN r⟩).val ≫
                Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r := by
  have := Module.isIso_rankSpecCover A ((A ⊗[R] M) ⧸ N) d hd
  rw [← cancel_epi (Module.rankSpecCover A ((A ⊗[R] M) ⧸ N) d), Sigma.hom_ext_iff]
  simp only [Module.ι_rankSpecCover_assoc, specMap_comp_stableQuotientToScheme]

end ClassifyingMap

section LocalKernels

variable (d : ℕ) (t : Module.End R M)

variable (f : Spec (.of A) ⟶ schemeStableLocusCoproduct d t)

/-- The locally constant rank label of an affine point of the stable Grassmannian coproduct. -/
noncomputable def stableCoproductRank : LocallyConstant (PrimeSpectrum A) (Fin (d + 1)) :=
  (TauCeti.AlgebraicGeometry.sigmaIndex fun r : Fin (d + 1) ↦
    (schemeStableLocus (r : ℕ) t).subscheme).comap ⟨f, f.continuous⟩

omit [Algebra R A] in
/-- The rank label of an affine point at a prime is the summand index of its image.
Not a simp lemma: it would rewrite the left-hand side of
`stableCoproductRank_stableQuotientToScheme`. -/
theorem stableCoproductRank_apply (p : PrimeSpectrum A) :
    stableCoproductRank d t f p =
      TauCeti.AlgebraicGeometry.sigmaIndex
        (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) (f p) :=
  (rfl)

omit [Algebra R A] in
/-- The rank-labelled clopen piece of an affine point is its inverse image of that summand. -/
theorem stableCoproductRank_fiber (r : Fin (d + 1)) :
    stableCoproductRank d t f ⁻¹' {r} =
      f ⁻¹' Set.range (Sigma.ι (fun r : Fin (d + 1) ↦
        (schemeStableLocus (r : ℕ) t).subscheme) r) := by
  ext p
  rw [Set.mem_preimage, stableCoproductRank_apply, ← Set.mem_preimage,
    TauCeti.AlgebraicGeometry.sigmaIndex_fiber]
  exact Set.mem_preimage.symm

/-- The coefficient ring of the rank-`r` clopen piece of an affine coproduct-valued point. -/
noncomputable abbrev stableCoproductRing (r : Fin (d + 1)) :=
  (stableCoproductRank d t f).fiberRing r

/-- The canonical clopen coefficient pieces cover the whole test spectrum isomorphically. -/
instance isIso_specCover_stableCoproductRank :
    IsIso ((stableCoproductRank d t f).specCover (Function.Embedding.refl _)) :=
  LocallyConstant.isIso_specCover _ _ (fun a _ ↦ ⟨a, rfl⟩)

omit [Algebra R A] in
/-- On its rank-`r` coefficient piece, an affine point lands in the rank-`r` summand. -/
private theorem range_specMap_comp_stableCoproduct_subset (r : Fin (d + 1)) :
    Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap A (stableCoproductRing d t f r))) ≫ f) ⊆
        Set.range (Sigma.ι (fun r : Fin (d + 1) ↦
          (schemeStableLocus (r : ℕ) t).subscheme) r) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    LocallyConstant.range_specMap_fiberRing, stableCoproductRank_fiber]
  exact Set.image_preimage_subset _ _

/-- The restriction of an affine coproduct-valued point to its rank-`r` coefficient piece. -/
noncomputable def stableCoproductPiece (r : Fin (d + 1)) :
    Spec (.of (stableCoproductRing d t f r)) ⟶ (schemeStableLocus (r : ℕ) t).subscheme :=
  IsOpenImmersion.lift _ _ (range_specMap_comp_stableCoproduct_subset d t f r)

omit [Algebra R A] in
/-- The local restriction recovers the original point after inclusion of its summand. -/
@[reassoc (attr := simp)]
theorem stableCoproductPiece_comp_ι (r : Fin (d + 1)) :
    stableCoproductPiece d t f r ≫
        Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r =
      Spec.map (CommRingCat.ofHom (algebraMap A (stableCoproductRing d t f r))) ≫ f :=
  IsOpenImmersion.lift_fac _ _ _

variable (hf : f ≫ schemeStableLocusCoproductToSpec d t =
  Spec.map (CommRingCat.ofHom (algebraMap R A)))

include hf in
/-- Each clopen restriction lies over the ground ring. -/
@[reassoc (attr := simp)]
theorem stableCoproductPiece_toSpec (r : Fin (d + 1)) :
    stableCoproductPiece d t f r ≫ (schemeStableLocus (r : ℕ) t).subschemeι ≫ toSpec R M r =
      Spec.map (CommRingCat.ofHom (algebraMap R (stableCoproductRing d t f r))) := by
  rw [← ι_schemeStableLocusCoproductToSpec, stableCoproductPiece_comp_ι_assoc, hf,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- The native fixed-rank stable kernel classified by an affine point on its rank-`r` piece. -/
noncomputable def stableCoproductLocalPoint (r : Fin (d + 1)) :
    {N : G((r : ℕ), stableCoproductRing d t f r ⊗[R] M; stableCoproductRing d t f r) //
      N.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange (stableCoproductRing d t f r))} :=
  (schemeStableLocusHomEquiv (r : ℕ) t (stableCoproductRing d t f r)).symm
    ⟨stableCoproductPiece d t f r, stableCoproductPiece_toSpec d t f hf r⟩

/-- The local stable kernel classifies the restriction of the original morphism. -/
@[simp]
theorem schemeStableLocusHomEquiv_stableCoproductLocalPoint (r : Fin (d + 1)) :
    (schemeStableLocusHomEquiv (r : ℕ) t (stableCoproductRing d t f r)
      (stableCoproductLocalPoint d t f hf r)).val = stableCoproductPiece d t f r := by
  simp [stableCoproductLocalPoint]

/-- The local stable kernel is the unique native fixed-rank point whose classifying map
restricts the given affine morphism to its rank piece. -/
theorem eq_stableCoproductLocalPoint_iff (r : Fin (d + 1))
    (N : {N : G((r : ℕ), stableCoproductRing d t f r ⊗[R] M; stableCoproductRing d t f r) //
      N.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange (stableCoproductRing d t f r))}) :
    N = stableCoproductLocalPoint d t f hf r ↔
      (schemeStableLocusHomEquiv (r : ℕ) t (stableCoproductRing d t f r) N).val ≫
          Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r =
        Spec.map (CommRingCat.ofHom (algebraMap A (stableCoproductRing d t f r))) ≫ f := by
  rw [← stableCoproductPiece_comp_ι d t f r, cancel_mono,
    ← schemeStableLocusHomEquiv_stableCoproductLocalPoint d t f hf r]
  exact ⟨fun h ↦ congrArg (fun N ↦
      (schemeStableLocusHomEquiv (r : ℕ) t (stableCoproductRing d t f r) N).val) h, fun h ↦
    (schemeStableLocusHomEquiv (r : ℕ) t _).injective (Subtype.ext h)⟩

/-- The morphism is reconstructed from its fixed-rank stable kernels on the canonical clopen
coefficient pieces. -/
theorem inv_specCover_comp_sigmaMap_stableCoproductLocalPoint :
    inv ((stableCoproductRank d t f).specCover (Function.Embedding.refl _)) ≫
        Limits.Sigma.map (fun r : Fin (d + 1) ↦
          (schemeStableLocusHomEquiv (r : ℕ) t (stableCoproductRing d t f r)
            (stableCoproductLocalPoint d t f hf r)).val) = f := by
  apply (cancel_epi ((stableCoproductRank d t f).specCover (Function.Embedding.refl _))).mp
  apply Sigma.hom_ext
  intro r
  simp only [IsIso.hom_inv_id_assoc, LocallyConstant.ι_specCover_assoc]
  dsimp only [Function.Embedding.refl, Function.Embedding.coeFn_mk, id_eq]
  -- Normalize the identity embedding in the dependent family of quotient-ring instances.
  erw [Sigma.ι_map, schemeStableLocusHomEquiv_stableCoproductLocalPoint,
    stableCoproductPiece_comp_ι]
  -- The sides differ only in writing the coefficient ring as the abbreviation
  -- `stableCoproductRing d t f r` or as its unfolding `(stableCoproductRank d t f).fiberRing r`.
  rfl

variable {B : Type u} [CommRing B] [Algebra R B]

omit [Algebra R A] [Algebra R B] in
/-- The clopen rank labels pull back under every coefficient map. -/
@[simp]
theorem stableCoproductRank_specMap_comp (φ : A →+* B) :
    stableCoproductRank d t (Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f) =
      (stableCoproductRank d t f).comap ⟨PrimeSpectrum.comap (φ : A →+* B),
        continuous_comap (φ : A →+* B)⟩ := by
  refine LocallyConstant.ext fun p ↦ ?_
  rw [LocallyConstant.coe_comap_apply, stableCoproductRank_apply, stableCoproductRank_apply]
  exact congrArg (TauCeti.AlgebraicGeometry.sigmaIndex _)
    ((Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (φ : A →+* B))) f p).trans
      (congrArg f (Spec.map_apply (CommRingCat.ofHom (φ : A →+* B)) p)))

/-- The induced coefficient map between corresponding clopen rank pieces of an affine point
and its base change. -/
noncomputable def stableCoproductRingMap (φ : A →ₐ[R] B) (r : Fin (d + 1)) :
    stableCoproductRing d t f r →ₐ[R]
      stableCoproductRing d t (Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f) r :=
  (stableCoproductRank d t f).fiberRingMap φ
    (stableCoproductRank_specMap_comp d t f (φ : A →+* B)) r

/-- The coefficient map on rank pieces commutes with the quotient maps from the test rings. -/
-- Rewrite before simp normalizes the quotient algebra map to `Ideal.Quotient.mk`.
@[simp↓]
theorem stableCoproductRingMap_algebraMap (φ : A →ₐ[R] B) (r : Fin (d + 1)) (a : A) :
    stableCoproductRingMap d t f φ r (algebraMap A (stableCoproductRing d t f r) a) =
      algebraMap B
        (stableCoproductRing d t (Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f) r) (φ a) :=
  LocallyConstant.fiberRingMap_algebraMap _ _ _ _ _

include hf in
/-- Base changing an affine coproduct-valued point preserves its structure morphism. -/
theorem specMap_comp_stableCoproduct_toSpec (φ : A →ₐ[R] B) :
    (Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f) ≫
        schemeStableLocusCoproductToSpec d t =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [Category.assoc, hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.comp_algebraMap]

/-- The spectra of the corresponding rank pieces form a commuting square with the test
coefficient map. -/
@[reassoc]
theorem specMap_stableCoproductRingMap_comp (φ : A →ₐ[R] B) (r : Fin (d + 1)) :
    Spec.map (CommRingCat.ofHom (stableCoproductRingMap d t f φ r : _ →+* _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (stableCoproductRing d t f r))) =
      Spec.map (CommRingCat.ofHom (algebraMap B
        (stableCoproductRing d t (Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f) r))) ≫
          Spec.map (CommRingCat.ofHom (φ : A →+* B)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact stableCoproductRingMap_algebraMap d t f φ r a

/-- The restrictions to the rank pieces commute with arbitrary coefficient maps. -/
@[reassoc]
theorem specMap_comp_stableCoproductPiece (φ : A →ₐ[R] B) (r : Fin (d + 1)) :
    Spec.map (CommRingCat.ofHom (stableCoproductRingMap d t f φ r : _ →+* _)) ≫
        stableCoproductPiece d t f r =
      stableCoproductPiece d t (Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f) r := by
  apply (cancel_mono (Sigma.ι
    (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r)).mp
  rw [Category.assoc, stableCoproductPiece_comp_ι, stableCoproductPiece_comp_ι,
    ← Category.assoc, specMap_stableCoproductRingMap_comp, Category.assoc]

/-- The native local stable kernels commute with arbitrary, possibly nonflat base change. -/
theorem map_stableCoproductLocalPoint (φ : A →ₐ[R] B) (r : Fin (d + 1)) :
    map (stableCoproductRingMap d t f φ r) (stableCoproductLocalPoint d t f hf r).val =
      (stableCoproductLocalPoint d t
        (Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f)
        (specMap_comp_stableCoproduct_toSpec d t f hf φ) r).val := by
  apply toSchemeHom_injective
  have hA := schemeStableLocusHomEquiv_apply_comp_subschemeι t
    (stableCoproductLocalPoint d t f hf r)
  have hB := schemeStableLocusHomEquiv_apply_comp_subschemeι t
    (stableCoproductLocalPoint d t (Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f)
      (specMap_comp_stableCoproduct_toSpec d t f hf φ) r)
  rw [schemeStableLocusHomEquiv_stableCoproductLocalPoint] at hA hB
  rw [toSchemeHom_map, ← hA, ← hB, ← Category.assoc, specMap_comp_stableCoproductPiece]

end LocalKernels

section QuotientRanks

variable (d : ℕ) (t : Module.End R M) (N : Submodule A (A ⊗[R] M))
  [Module.Finite A ((A ⊗[R] M) ⧸ N)] [Module.Projective A ((A ⊗[R] M) ⧸ N)]
  (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] M) ⧸ N) p ≤ d)
  (hN : N ∈ Module.End.invtSubmodule (t.baseChange A))

/-- The label of the classifying morphism is the actual stalk rank of its quotient. -/
@[simp]
theorem stableCoproductRank_stableQuotientToScheme (p : PrimeSpectrum A) :
    (stableCoproductRank d t (stableQuotientToScheme d t N hd hN) p).val =
      Module.rankAtStalk ((A ⊗[R] M) ⧸ N) p := by
  have h : p ∈ stableCoproductRank d t (stableQuotientToScheme d t N hd hN) ⁻¹'
      {stableCoproductRank d t (stableQuotientToScheme d t N hd hN) p} := rfl
  rw [stableCoproductRank_fiber, stableQuotientToScheme_preimage_range_ι] at h
  exact h.symm

end QuotientRanks

end Module.Grassmannian
