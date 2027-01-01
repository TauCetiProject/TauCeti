/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.Basic
public import TauCeti.RingTheory.Grassmannian.VaryingRank
public import TauCeti.AlgebraicGeometry.Scheme.Rank
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.BaseChange
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.CategoryTheory.Limits.Shapes.Products.OverClass
public import TauCeti.RingTheory.Spectrum.Prime.Rank.Surjective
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

The local kernels glue to a global stable kernel with finite projective quotient,
`Module.Grassmannian.stableCoproductKernel`, whose stalk rank is the summand label. The two
constructions are inverse to each other, so for a finite flat module of stalk ranks at most `d`
the coproduct represents the stable kernels with finite projective quotient of varying rank
(`Module.Grassmannian.stableQuotientEquiv`). Both directions commute with arbitrary base change
(`Module.Grassmannian.stableQuotientToScheme_ker_baseChangeMkQ` and
`Module.Grassmannian.stableCoproductKernel_specMap_comp`), and the kernel over the larger algebra is
spanned by the image of the original one
(`Module.Grassmannian.stableCoproductKernel_specMap_comp_eq_span`). In particular a morphism from a
scheme `Y` over `Spec R` to the coproduct classifies compatible kernels over the affine opens of `Y`
(`Module.Grassmannian.stableCoproductKernel_fromSpec_eq_span`), and these are natural in `Y`
(`Module.Grassmannian.stableCoproductKernel_fromSpec_comp_eq_span`). For `d = 0` every affine point
classifies the whole module, so there is at most one affine point over each test algebra.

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

/-- A morphism over `Spec R` to the summand of rank `r` gives a morphism over `Spec R` to the
coproduct. -/
theorem comp_sigmaι_schemeStableLocusCoproductToSpec {Y : Scheme.{u}} {π : Y ⟶ Spec (.of R)}
    (r : Fin (d + 1)) (c : Y ⟶ (schemeStableLocus (r : ℕ) t).subscheme)
    (hc : c ≫ (schemeStableLocus (r : ℕ) t).subschemeι ≫ toSpec R M r = π) :
    (c ≫ Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r) ≫
      schemeStableLocusCoproductToSpec d t = π := by
  rw [Category.assoc, ι_schemeStableLocusCoproductToSpec, hc]

/-- The structure morphism of the coproduct over `Spec R`, descended from its summands, is
`schemeStableLocusCoproductToSpec`. -/
theorem over_schemeStableLocusCoproduct :
    schemeStableLocusCoproduct d t ↘ Spec (.of R) = schemeStableLocusCoproductToSpec d t := by
  rw [over_sigma]
  exact Sigma.hom_ext _ _ fun r ↦ by
    rw [Sigma.ι_comp_desc, ι_schemeStableLocusCoproductToSpec,
      Scheme.IdealSheafData.over_eq_subschemeι_comp, over_scheme]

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

section Kernel

variable (d : ℕ) (t : Module.End R M)

/-- The native fixed-rank stable point over `C` whose kernel is the base change of a kernel `K`
over `B` along an `A`-algebra map `χ : B → C` is classified by the composite with `Spec χ`. -/
private theorem specMap_comp_schemeStableLocusHomEquiv_of_ker {B C : Type u} [CommRing B]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] [CommRing C] [Algebra R C] [Algebra A C]
    [IsScalarTower R A C] {k : ℕ} (K : Submodule A (A ⊗[R] M)) (χ : B →ₐ[A] C)
    (L : {L : G(k, B ⊗[R] M; B) // L.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange B)})
    (hL : L.val.toSubmodule = (baseChangeMkQ B K).ker)
    (P : {P : G(k, C ⊗[R] M; C) // P.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange C)})
    (hP : P.val.toSubmodule = (baseChangeMkQ C K).ker) :
    Spec.map (CommRingCat.ofHom (χ : B →+* C)) ≫ (schemeStableLocusHomEquiv k t B L).val =
      (schemeStableLocusHomEquiv k t C P).val := by
  obtain ⟨P, hPt⟩ := P
  obtain rfl : map (χ.restrictScalars R) L.val = P := Grassmannian.ext <| by
    rw [map_toSubmodule_eq_span, hL, hP]
    exact span_rTensor_image_ker_baseChangeMkQ K χ
  exact (schemeStableLocusHomEquiv_map t (χ.restrictScalars R) L hPt).symm

variable (N : Submodule A (A ⊗[R] M)) [Module.Finite A ((A ⊗[R] M) ⧸ N)]
  [Module.Projective A ((A ⊗[R] M) ⧸ N)]
  (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] M) ⧸ N) p ≤ d)
  (hN : N ∈ Module.End.invtSubmodule (t.baseChange A))

/-- Over a test algebra `C` on which the quotient has constant rank `r`, the classifying
morphism of a varying-rank stable kernel is the native fixed-rank classifying morphism of its
base change followed by the inclusion of the rank-`r` summand. -/
theorem specMap_comp_stableQuotientToScheme_of_ker {C : Type u} [CommRing C] [Algebra R C]
    [Algebra A C] [IsScalarTower R A C] (r : Fin (d + 1))
    (P : {P : G((r : ℕ), C ⊗[R] M; C) //
      P.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange C)})
    (hP : P.val.toSubmodule = (baseChangeMkQ C N).ker) :
    Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ stableQuotientToScheme d t N hd hN =
      (schemeStableLocusHomEquiv (r : ℕ) t C P).val ≫
        Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r := by
  -- the spectrum of `C` lies in the rank-`r` fibre, so `C` is an algebra over the rank factor
  have hC (q : PrimeSpectrum C) :
      Module.rankLocallyConstant A ((A ⊗[R] M) ⧸ N) (q.comap (algebraMap A C)) = r := by
    rw [Module.coe_rankLocallyConstant, ← rankAtStalk_quotient_ker_baseChangeMkQ, ← hP]
    exact P.val.rankAtStalk_eq q
  obtain ⟨χ⟩ := LocallyConstant.nonempty_algHom_fiberRing _ hC
  rw [← χ.comp_algebraMap, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    specMap_comp_stableQuotientToScheme, ← Category.assoc]
  congr 1
  exact specMap_comp_schemeStableLocusHomEquiv_of_ker t N χ _ (quotientRankPoint_toSubmodule N r)
    P hP

/-- On a quotient of constant rank `r`, the varying-rank classifying morphism is the native
fixed-rank classifying morphism followed by the inclusion of the rank-`r` summand. -/
theorem stableQuotientToScheme_toSubmodule (r : Fin (d + 1))
    (P : {P : G((r : ℕ), A ⊗[R] M; A) //
      P.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange A)})
    (hd : ∀ p : PrimeSpectrum A,
      Module.rankAtStalk ((A ⊗[R] M) ⧸ P.val.toSubmodule) p ≤ d) :
    stableQuotientToScheme d t P.val.toSubmodule hd P.property =
      (schemeStableLocusHomEquiv (r : ℕ) t A P).val ≫
        Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r := by
  have h := specMap_comp_stableQuotientToScheme_of_ker d t P.val.toSubmodule hd P.property r P
    (ker_baseChangeMkQ_self _).symm
  rwa [Spec.map_algebraMap_self, Category.id_comp] at h

/-- The classifying morphism of a stable kernel commutes with arbitrary base change. -/
theorem stableQuotientToScheme_ker_baseChangeMkQ {B : Type u} [CommRing B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B]
    (hdB : ∀ q : PrimeSpectrum B,
      Module.rankAtStalk ((B ⊗[R] M) ⧸ (baseChangeMkQ B N).ker) q ≤ d) :
    stableQuotientToScheme d t (baseChangeMkQ B N).ker hdB
        (ker_baseChangeMkQ_mem_invtSubmodule hN) =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ stableQuotientToScheme d t N hd hN := by
  refine ((eq_stableQuotientToScheme_iff d t _ hdB _ _).2 fun r ↦ ?_).symm
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]
  refine specMap_comp_stableQuotientToScheme_of_ker d t N hd hN r
    ⟨_, quotientRankPoint_mem_invtSubmodule _ (ker_baseChangeMkQ_mem_invtSubmodule hN) r⟩ ?_
  rw [quotientRankPoint_toSubmodule, ker_baseChangeMkQ_ker_baseChangeMkQ]

end Kernel

section Inverse

variable (d : ℕ) (t : Module.End R M) (f : Spec (.of A) ⟶ schemeStableLocusCoproduct d t)
  (hf : f ≫ schemeStableLocusCoproductToSpec d t =
    Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The native local kernels of an affine point glue uniquely. -/
private theorem existsUnique_stableCoproductKernel :
    ∃! K : Submodule A (A ⊗[R] M), Module.Finite A ((A ⊗[R] M) ⧸ K) ∧
      Module.Projective A ((A ⊗[R] M) ⧸ K) ∧
        K ∈ Module.End.invtSubmodule (t.baseChange A) ∧
          ∀ r, (baseChangeMkQ (stableCoproductRing d t f r) K).ker =
            (stableCoproductLocalPoint d t f hf r).val.toSubmodule :=
  existsUnique_stable_quotient_of_fiberRing (stableCoproductRank d t f)
    (fun r ↦ (stableCoproductLocalPoint d t f hf r).val.toSubmodule)
    fun r ↦ (stableCoproductLocalPoint d t f hf r).property

/-- The stable kernel classified by an affine point of the finite stable Grassmannian coproduct.
It is the unique stable kernel with finite projective quotient whose base change to each
clopen rank piece is the native local kernel (`eq_stableCoproductKernel_iff`). -/
noncomputable def stableCoproductKernel : Submodule A (A ⊗[R] M) :=
  (existsUnique_stableCoproductKernel d t f hf).exists.choose

/-- The classified kernel has finite quotient. -/
instance finite_quotient_stableCoproductKernel :
    Module.Finite A ((A ⊗[R] M) ⧸ stableCoproductKernel d t f hf) :=
  (existsUnique_stableCoproductKernel d t f hf).exists.choose_spec.1

/-- The classified kernel has projective quotient. -/
instance projective_quotient_stableCoproductKernel :
    Module.Projective A ((A ⊗[R] M) ⧸ stableCoproductKernel d t f hf) :=
  (existsUnique_stableCoproductKernel d t f hf).exists.choose_spec.2.1

/-- The classified kernel is stable. -/
theorem stableCoproductKernel_mem_invtSubmodule :
    stableCoproductKernel d t f hf ∈ Module.End.invtSubmodule (t.baseChange A) :=
  (existsUnique_stableCoproductKernel d t f hf).exists.choose_spec.2.2.1

/-- On each clopen rank piece the classified kernel is the native local kernel. -/
@[simp]
theorem ker_baseChangeMkQ_stableCoproductKernel (r : Fin (d + 1)) :
    (baseChangeMkQ (stableCoproductRing d t f r) (stableCoproductKernel d t f hf)).ker =
      (stableCoproductLocalPoint d t f hf r).val.toSubmodule :=
  (existsUnique_stableCoproductKernel d t f hf).exists.choose_spec.2.2.2 r

/-- The classified kernel is characterized by its native local kernels on the clopen rank
pieces. -/
theorem eq_stableCoproductKernel_iff (K : Submodule A (A ⊗[R] M))
    [Module.Finite A ((A ⊗[R] M) ⧸ K)] [Module.Projective A ((A ⊗[R] M) ⧸ K)]
    (hK : K ∈ Module.End.invtSubmodule (t.baseChange A)) :
    K = stableCoproductKernel d t f hf ↔
      ∀ r, (baseChangeMkQ (stableCoproductRing d t f r) K).ker =
        (stableCoproductLocalPoint d t f hf r).val.toSubmodule := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    exact ker_baseChangeMkQ_stableCoproductKernel d t f hf
  · exact (existsUnique_stableCoproductKernel d t f hf).unique ⟨inferInstance, inferInstance, hK, h⟩
      (existsUnique_stableCoproductKernel d t f hf).exists.choose_spec

/-- The stalk rank of the classified quotient is the summand label of the point. -/
@[simp]
theorem rankAtStalk_stableCoproductKernel (p : PrimeSpectrum A) :
    Module.rankAtStalk ((A ⊗[R] M) ⧸ stableCoproductKernel d t f hf) p =
      stableCoproductRank d t f p := by
  have key (r : Fin (d + 1)) (q : PrimeSpectrum (stableCoproductRing d t f r)) :
      Module.rankAtStalk ((A ⊗[R] M) ⧸ stableCoproductKernel d t f hf)
        (q.comap (algebraMap A _)) = r := by
    rw [← rankAtStalk_quotient_ker_baseChangeMkQ, ker_baseChangeMkQ_stableCoproductKernel]
    exact (stableCoproductLocalPoint d t f hf r).val.rankAtStalk_eq q
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap
      (algebraMap A (stableCoproductRing d t f (stableCoproductRank d t f p)))) := by
    rw [LocallyConstant.range_comap_fiberRing]
    exact rfl
  calc _ = Module.rankAtStalk ((A ⊗[R] M) ⧸ stableCoproductKernel d t f hf)
        (q.comap (algebraMap A _)) := by rw [hq]
    _ = _ := key _ q

/-- The stalk ranks of the classified quotient are bounded by `d`. -/
theorem rankAtStalk_stableCoproductKernel_le (p : PrimeSpectrum A) :
    Module.rankAtStalk ((A ⊗[R] M) ⧸ stableCoproductKernel d t f hf) p ≤ d := by
  rw [rankAtStalk_stableCoproductKernel]
  exact Fin.is_le _

/-- Over a test algebra `C` on which the point has label `r`, the point is the native
fixed-rank classifying morphism of the base change of the classified kernel. -/
theorem specMap_comp_eq_of_ker_baseChangeMkQ_stableCoproductKernel {C : Type u} [CommRing C]
    [Algebra R C] [Algebra A C] [IsScalarTower R A C] (r : Fin (d + 1))
    (P : {P : G((r : ℕ), C ⊗[R] M; C) //
      P.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange C)})
    (hP : P.val.toSubmodule = (baseChangeMkQ C (stableCoproductKernel d t f hf)).ker) :
    Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ f =
      (schemeStableLocusHomEquiv (r : ℕ) t C P).val ≫
        Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r := by
  -- the spectrum of `C` lies in the rank-`r` piece, so `C` is an algebra over it
  have hC (q : PrimeSpectrum C) : stableCoproductRank d t f (q.comap (algebraMap A C)) = r := by
    refine Fin.ext ?_
    rw [← rankAtStalk_stableCoproductKernel d t f hf, ← rankAtStalk_quotient_ker_baseChangeMkQ,
      ← hP]
    exact P.val.rankAtStalk_eq q
  obtain ⟨χ⟩ := LocallyConstant.nonempty_algHom_fiberRing _ hC
  rw [← χ.comp_algebraMap, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    ← stableCoproductPiece_comp_ι, ← schemeStableLocusHomEquiv_stableCoproductLocalPoint d t f hf,
    ← Category.assoc]
  congr 1
  exact specMap_comp_schemeStableLocusHomEquiv_of_ker t _ χ _
    (ker_baseChangeMkQ_stableCoproductKernel d t f hf r).symm P hP

/-- The classifying morphism of the classified kernel is the original point. -/
@[simp]
theorem stableQuotientToScheme_stableCoproductKernel :
    stableQuotientToScheme d t (stableCoproductKernel d t f hf)
        (rankAtStalk_stableCoproductKernel_le d t f hf)
        (stableCoproductKernel_mem_invtSubmodule d t f hf) = f :=
  ((eq_stableQuotientToScheme_iff d t _ _ _ f).2 fun r ↦
    specMap_comp_eq_of_ker_baseChangeMkQ_stableCoproductKernel d t f hf r
      ⟨_, quotientRankPoint_mem_invtSubmodule _ (stableCoproductKernel_mem_invtSubmodule d t f hf)
        r⟩ (quotientRankPoint_toSubmodule _ r)).symm

/-- Varying-rank classifying morphisms depend only on the kernel. -/
private theorem stableQuotientToScheme_congr {N N' : Submodule A (A ⊗[R] M)} (h : N = N')
    [Module.Finite A ((A ⊗[R] M) ⧸ N)] [Module.Projective A ((A ⊗[R] M) ⧸ N)]
    [Module.Finite A ((A ⊗[R] M) ⧸ N')] [Module.Projective A ((A ⊗[R] M) ⧸ N')]
    (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] M) ⧸ N) p ≤ d)
    (hd' : ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] M) ⧸ N') p ≤ d)
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A))
    (hN' : N' ∈ Module.End.invtSubmodule (t.baseChange A)) :
    stableQuotientToScheme d t N hd hN = stableQuotientToScheme d t N' hd' hN' := by
  subst h
  rfl

/-- An affine point of the coproduct is determined by its classified kernel. -/
theorem stableCoproductKernel_inj {g : Spec (.of A) ⟶ schemeStableLocusCoproduct d t}
    (hg : g ≫ schemeStableLocusCoproductToSpec d t =
      Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    stableCoproductKernel d t f hf = stableCoproductKernel d t g hg ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [← stableQuotientToScheme_stableCoproductKernel d t f hf,
    ← stableQuotientToScheme_stableCoproductKernel d t g hg]
  exact stableQuotientToScheme_congr d t h _ _ _ _

variable (N : Submodule A (A ⊗[R] M)) [Module.Finite A ((A ⊗[R] M) ⧸ N)]
  [Module.Projective A ((A ⊗[R] M) ⧸ N)]
  (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] M) ⧸ N) p ≤ d)
  (hN : N ∈ Module.End.invtSubmodule (t.baseChange A))

/-- The kernel classified by the classifying morphism of a stable kernel is that kernel. -/
@[simp]
theorem stableCoproductKernel_stableQuotientToScheme :
    stableCoproductKernel d t (stableQuotientToScheme d t N hd hN)
      (stableQuotientToScheme_toSpec d t N hd hN) = N := by
  set g := stableQuotientToScheme d t N hd hN
  refine ((eq_stableCoproductKernel_iff d t g _ N hN).2 fun r ↦ ?_).symm
  -- the quotient has constant rank `r` on the rank-`r` piece of its classifying morphism
  have hrank (q : PrimeSpectrum (stableCoproductRing d t g r)) :
      Module.rankAtStalk (stableCoproductRing d t g r ⊗[A] ((A ⊗[R] M) ⧸ N)) q = r := by
    rw [Module.rankAtStalk_baseChange, ← stableCoproductRank_stableQuotientToScheme d t N hd hN]
    exact congrArg Fin.val ((Set.ext_iff.mp (LocallyConstant.range_comap_fiberRing _ r) _).mp
      ⟨q, rfl⟩)
  have h := (eq_stableCoproductLocalPoint_iff d t g (stableQuotientToScheme_toSpec d t N hd hN) r
    ⟨ofSurjective _ (baseChangeMkQ_surjective N) hrank, by
      rw [toSubmodule_ofSurjective]
      exact ker_baseChangeMkQ_mem_invtSubmodule hN⟩).2
    (specMap_comp_stableQuotientToScheme_of_ker d t N hd hN r _
      (toSubmodule_ofSurjective _ _ _)).symm
  rw [← h, toSubmodule_ofSurjective]

/-- A native fixed-rank stable point placed in its summand lies over the ground ring. -/
theorem schemeStableLocusHomEquiv_comp_ι_toSpec (r : Fin (d + 1))
    (P : {P : G((r : ℕ), A ⊗[R] M; A) //
      P.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange A)}) :
    ((schemeStableLocusHomEquiv (r : ℕ) t A P).val ≫
        Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r) ≫
          schemeStableLocusCoproductToSpec d t =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
  comp_sigmaι_schemeStableLocusCoproductToSpec d t r _
    (schemeStableLocusHomEquiv (r : ℕ) t A P).property

/-- The classified kernel of a native fixed-rank point placed in its summand is its kernel. -/
@[simp]
theorem stableCoproductKernel_schemeStableLocusHomEquiv_comp_ι (r : Fin (d + 1))
    (P : {P : G((r : ℕ), A ⊗[R] M; A) //
      P.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange A)}) :
    stableCoproductKernel d t _ (schemeStableLocusHomEquiv_comp_ι_toSpec d t r P) =
      P.val.toSubmodule := by
  have hd (p : PrimeSpectrum A) :
      Module.rankAtStalk ((A ⊗[R] M) ⧸ P.val.toSubmodule) p ≤ d := by
    rw [P.val.rankAtStalk_eq]
    exact Fin.is_le r
  have key (g : Spec (.of A) ⟶ schemeStableLocusCoproduct d t) (hg)
      (h : g = stableQuotientToScheme d t P.val.toSubmodule hd P.property) :
      stableCoproductKernel d t g hg = P.val.toSubmodule := by
    subst h
    exact stableCoproductKernel_stableQuotientToScheme d t _ hd P.property
  exact key _ _ (stableQuotientToScheme_toSubmodule d t r P hd).symm

/-- The classified kernel commutes with arbitrary base change. -/
theorem stableCoproductKernel_specMap_comp {B : Type u} [CommRing B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B]
    (hf' : (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f) ≫
        schemeStableLocusCoproductToSpec d t = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    stableCoproductKernel d t (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f) hf' =
      (baseChangeMkQ B (stableCoproductKernel d t f hf)).ker := by
  have hdB (q : PrimeSpectrum B) : Module.rankAtStalk
      ((B ⊗[R] M) ⧸ (baseChangeMkQ B (stableCoproductKernel d t f hf)).ker) q ≤ d := by
    rw [rankAtStalk_quotient_ker_baseChangeMkQ]
    exact rankAtStalk_stableCoproductKernel_le d t f hf _
  have h := stableQuotientToScheme_ker_baseChangeMkQ d t _
    (rankAtStalk_stableCoproductKernel_le d t f hf)
    (stableCoproductKernel_mem_invtSubmodule d t f hf) hdB
  rw [stableQuotientToScheme_stableCoproductKernel] at h
  have key (g : Spec (.of B) ⟶ schemeStableLocusCoproduct d t) (hg)
      (hg' : g = stableQuotientToScheme d t _ hdB
        (ker_baseChangeMkQ_mem_invtSubmodule (stableCoproductKernel_mem_invtSubmodule d t f hf))) :
      stableCoproductKernel d t g hg = (baseChangeMkQ B (stableCoproductKernel d t f hf)).ker := by
    subst hg'
    exact stableCoproductKernel_stableQuotientToScheme d t _ hdB _
  exact key _ hf' h.symm

/-- The kernel classified by the composite of `f` with the morphism of an algebra homomorphism `φ`
is spanned by the image of the kernel classified by `f`. -/
theorem stableCoproductKernel_specMap_comp_eq_span {B : Type u} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) {f' : Spec (.of B) ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t =
      Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : f' = Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f) :
    stableCoproductKernel d t f' hf' =
      Submodule.span B (φ.toLinearMap.rTensor M '' stableCoproductKernel d t f hf) := by
  subst h
  algebraize [(φ : A →+* B)]
  have : IsScalarTower R A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  exact (stableCoproductKernel_specMap_comp d t f hf hf').trans (ker_baseChangeMkQ _)

end Inverse

section AffineOpens

variable (d : ℕ) (t : Module.End R M) {Y : Scheme.{u}} {π : Y ⟶ Spec (.of R)}
  (f : Y ⟶ schemeStableLocusCoproduct d t) (hf : f ≫ schemeStableLocusCoproductToSpec d t = π)

/-- **Naturality of the classified kernels.** For a morphism `g : Y' ⟶ Y` and affine opens `U` of
`Y` and `V ≤ g⁻¹ U` of `Y'`, the kernel classified by the restriction of `g ≫ f` to `V` is spanned
by the image of the kernel classified by the restriction of `f` to `U`. -/
theorem stableCoproductKernel_fromSpec_comp_eq_span {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) (hπ : g ≫ π = π') {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f')
    (U : Y.affineOpens) (V : Y'.affineOpens) (hVU : V.val ≤ g ⁻¹ᵁ U.val) :
    letI := π.sectionsAlgebra U
    letI := π'.sectionsAlgebra V
    stableCoproductKernel d t (V.property.fromSpec ≫ f')
        (by rw [Category.assoc, hf', π'.fromSpec_toSpec V.property]) =
      Submodule.span Γ(Y', V) ((Scheme.Hom.appLEₐ g hπ hVU).toLinearMap.rTensor M ''
        stableCoproductKernel d t (U.property.fromSpec ≫ f)
          (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property])) := by
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  refine stableCoproductKernel_specMap_comp_eq_span d t _ _ (Scheme.Hom.appLEₐ g hπ hVU) _ ?_
  rw [← h, ← AlgHom.toRingHom_eq_coe, Scheme.Hom.appLEₐ_toRingHom, CommRingCat.ofHom_hom,
    IsAffineOpen.SpecMap_appLE_fromSpec_assoc g U.property V.property hVU]

/-- For affine opens `V ≤ U` of `Y`, the kernel classified by the restriction of `f` to `V` is
spanned by the image of the kernel classified by the restriction of `f` to `U`. -/
theorem stableCoproductKernel_fromSpec_eq_span {U V : Y.affineOpens} (h : V.val ≤ U.val) :
    letI := π.sectionsAlgebra U
    letI := π.sectionsAlgebra V
    stableCoproductKernel d t (V.property.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec V.property]) =
      Submodule.span Γ(Y, V) ((π.resₐ h).toLinearMap.rTensor M ''
        stableCoproductKernel d t (U.property.fromSpec ≫ f)
          (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property])) := by
  let := π.sectionsAlgebra U
  let := π.sectionsAlgebra V
  refine stableCoproductKernel_specMap_comp_eq_span d t _ _ (π.resₐ h) _ ?_
  rw [← AlgHom.toRingHom_eq_coe, Scheme.Hom.resₐ_toRingHom, CommRingCat.ofHom_hom,
    U.property.map_fromSpec_assoc V.property (homOfLE h).op]

end AffineOpens

section Equiv

variable (d : ℕ) (t : Module.End R M) [Module.Finite R M] [Module.Flat R M]
  (hM : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p ≤ d)

variable (A) in
/-- **The finite stable Grassmannian coproduct represents stable quotients of varying rank.**
For a finite flat module `M` of stalk ranks at most `d`, the stable kernels in `A ⊗[R] M` with
finite projective quotient, of arbitrary and possibly nonconstant rank, correspond to the
morphisms from `Spec A` to the coproduct of the stable quotient Grassmannians of ranks `0` to `d`
over `Spec R`. Nothing is assumed about `A`, which may be nonreduced. -/
noncomputable def stableQuotientEquiv :
    {N : Submodule A (A ⊗[R] M) // Module.Finite A ((A ⊗[R] M) ⧸ N) ∧
      Module.Projective A ((A ⊗[R] M) ⧸ N) ∧ N ∈ Module.End.invtSubmodule (t.baseChange A)} ≃
      {f : Spec (.of A) ⟶ schemeStableLocusCoproduct d t //
        f ≫ schemeStableLocusCoproductToSpec d t =
          Spec.map (CommRingCat.ofHom (algebraMap R A))} where
  toFun N :=
    have := N.property.left
    have := N.property.right.left
    have hd := Module.rankAtStalk_quotient_tensorProduct_le N.val hM
    ⟨stableQuotientToScheme d t N.val hd N.property.right.right,
      stableQuotientToScheme_toSpec d t N.val hd N.property.right.right⟩
  invFun f := ⟨stableCoproductKernel d t f.val f.property, inferInstance, inferInstance,
    stableCoproductKernel_mem_invtSubmodule d t f.val f.property⟩
  left_inv N := by
    obtain ⟨N, hfin, hproj, hN⟩ := N
    exact Subtype.ext (stableCoproductKernel_stableQuotientToScheme d t N
      (Module.rankAtStalk_quotient_tensorProduct_le N hM) hN)
  right_inv f := Subtype.ext (stableQuotientToScheme_stableCoproductKernel d t f.val f.property)

/-- The equivalence sends a stable kernel to its classifying morphism. -/
@[simp]
theorem stableQuotientEquiv_apply_coe (N : Submodule A (A ⊗[R] M))
    [Module.Finite A ((A ⊗[R] M) ⧸ N)] [Module.Projective A ((A ⊗[R] M) ⧸ N)]
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A)) :
    (stableQuotientEquiv A d t hM ⟨N, inferInstance, inferInstance, hN⟩).val =
      stableQuotientToScheme d t N (Module.rankAtStalk_quotient_tensorProduct_le N hM) hN :=
  (rfl)

/-- The inverse equivalence sends an affine point to its classified kernel. -/
@[simp]
theorem stableQuotientEquiv_symm_apply_coe
    (f : {f : Spec (.of A) ⟶ schemeStableLocusCoproduct d t //
      f ≫ schemeStableLocusCoproductToSpec d t =
        Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    ((stableQuotientEquiv A d t hM).symm f).val = stableCoproductKernel d t f.val f.property :=
  (rfl)

end Equiv

section RankZero

variable (t : Module.End R M)

/-- For `d = 0` every affine point of the coproduct classifies the whole module: the quotient
vanishes. -/
theorem stableCoproductKernel_eq_top (f : Spec (.of A) ⟶ schemeStableLocusCoproduct 0 t)
    (hf : f ≫ schemeStableLocusCoproductToSpec 0 t =
      Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    stableCoproductKernel 0 t f hf = ⊤ := by
  rw [← Submodule.Quotient.subsingleton_iff,
    ← Module.rankAtStalk_eq_zero_iff_subsingleton (R := A)]
  funext p
  rw [rankAtStalk_stableCoproductKernel, Fin.val_eq_zero, Pi.zero_apply]

/-- For `d = 0` there is at most one affine point of the coproduct over `Spec R`. -/
instance subsingleton_stableCoproduct_zero :
    Subsingleton {f : Spec (.of A) ⟶ schemeStableLocusCoproduct 0 t //
      f ≫ schemeStableLocusCoproductToSpec 0 t =
        Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  ⟨fun f g ↦ Subtype.ext ((stableCoproductKernel_inj 0 t f.val f.property g.property).1
    ((stableCoproductKernel_eq_top t f.val f.property).trans
      (stableCoproductKernel_eq_top t g.val g.property).symm))⟩

end RankZero

end Module.Grassmannian
