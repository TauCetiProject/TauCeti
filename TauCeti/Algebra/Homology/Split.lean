/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.Algebra.Homology.Boundaries
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential

/-!
# Split complexes are homotopy equivalent to complexes with zero differential

Let `K` be a homological complex, of any shape, in an abelian category.  Write `Zᵢ` for its cycles
and `Hᵢ` for its homology.  Suppose that in every degree the inclusion `Zᵢ ⟶ Kᵢ` of the cycles is
a split monomorphism and the projection `Zᵢ ⟶ Hᵢ` onto the homology is a split epimorphism.  Then
`K` is chain homotopy equivalent to the complex with terms `Hᵢ` and zero differentials
(`HomologicalComplex.homotopyEquivHomologyComplex`).

Both hypotheses hold for every complex of vector spaces, and more generally of semisimple modules
(see `TauCeti.Algebra.Homology.Semisimple`).  The second holds whenever the homology objects are
projective (`HomologicalComplex.isSplitEpi_homologyπ_of_projective`).  The first holds for a
complex of projective modules over a principal ideal domain, since the image of the differential
out of `Kᵢ` is then projective (`HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing`);
mathematically, the same argument works over any hereditary ring.  The result therefore reduces
statements about the homology of such complexes, such as the Künneth theorem, to complexes with
zero differential.

It also shows that a quasi-isomorphism `f : K ⟶ L` between two complexes satisfying both
hypotheses is a homotopy equivalence with underlying morphism `f` (`HomotopyEquiv.ofQuasiIso`).
Both complexes are homotopy equivalent to their complexes of homology objects, `f` induces a
quasi-isomorphism between these, and a quasi-isomorphism between complexes with zero differentials
is an isomorphism (`HomologicalComplex.isIso_of_quasiIso_of_d_eq_zero`).  So for complexes of
vector spaces, for instance real singular chains and their subcomplexes, quasi-isomorphisms and
homotopy equivalences are the same morphisms
(`HomologicalComplex.quasiIso_iff_homotopyEquivalences`).

For a chain complex indexed by `ℕ` whose terms and homology objects are projective, both
hypotheses hold over any ring.  The projection of the cycles `Zₙ` onto the projective homology
splits, so the boundaries `Bₙ = ker (Zₙ ⟶ Hₙ)` are a retract of `Zₙ`; and `Kₙ₊₁ ⟶ Bₙ` is the
cokernel of `Zₙ₊₁ ⟶ Kₙ₊₁`, so `Zₙ₊₁` splits off `Kₙ₊₁` once `Bₙ` is projective.  Starting from
`Z₀ = K₀`, induction on `n` shows that every `Zₙ` is projective and splits off
(`ChainComplex.isSplitMono_iCycles_of_projective_homology`).  This is what makes the Künneth and
universal coefficient theorems collapse over an arbitrary commutative ring for singular chains with
projective homology.  The induction up to degree `n` only uses projectivity of the homology below
`n` (`ChainComplex.isSplitMono_iCycles_of_projective_homology_lt`), so it applies for instance to a
complex which is exact below `n`.

For a bounded above cochain complex indexed by `ℤ` whose terms and homology objects are
projective, the analogous induction runs downwards from a degree where the terms vanish.
Projectivity of the terms in degrees `≥ i` and of the homology objects above `i` suffices for
projectivity of the cycles in degree `i`. The splitting of the cycles requires projectivity of
both terms and homology in degrees `> i`
(`CochainComplex.isSplitMono_iCycles_of_projective_homology_gt`). If the
terms and homology are projective in every degree, the complex is homotopy equivalent to its
homology complex.

When only the cycles split off, the projection `r ≫ π` onto the complex `K.homologyComplex` of
homology objects (`HomologicalComplex.toHomologyComplex`) is still a chain map inducing
isomorphisms on homology (`HomologicalComplex.isIso_homologyMap_toHomologyComplex`), although it
need not be a homotopy equivalence.  This is the situation for complexes of free abelian groups,
and it is what splits the Künneth short exact sequence.  This part only needs a category with zero
morphisms and homology for `K`, rather than an abelian category.  Dually, when only the homology
splits off the cycles, for instance when the homology objects are projective, the inclusion
`s ≫ ι` of the complex of homology objects (`HomologicalComplex.fromHomologyComplex`) is a chain
map inducing the identity on homology
(`HomologicalComplex.XIsoHomologyOfDEqZero_hom_homologyMap_fromHomologyComplex`).

The construction is the classical splitting.  Choose a retraction `r : Kᵢ ⟶ Zᵢ` of the inclusion
`ι : Zᵢ ⟶ Kᵢ` and a section `s : Hᵢ ⟶ Zᵢ` of the projection `π : Zᵢ ⟶ Hᵢ`.  The chain maps are
`s ≫ ι : Hᵢ ⟶ Kᵢ` and `r ≫ π : Kᵢ ⟶ Hᵢ`, and their composite on `H` is the identity.  For a
relation `j → i` of the shape, the differential `Kⱼ ⟶ Kᵢ` corestricts to an epimorphism onto the
boundaries `Bᵢ = ker π` with kernel `Zⱼ`, so it is the cokernel of `Zⱼ ⟶ Kⱼ`.  The idempotent
`𝟙 - r ≫ ι` of `Kⱼ` kills `Zⱼ` and therefore factors through `Bᵢ`; the resulting map `Bᵢ ⟶ Kⱼ`
inverts the differential on the complement of the cycles.  Precomposing it with the
`Bᵢ`-component `r ≫ (𝟙 - π ≫ s)` of `Kᵢ` gives the homotopy `h : Kᵢ ⟶ Kⱼ`, with
`𝟙 - (r ≫ π) ≫ (s ≫ ι) = d h + h d`.

## Main results

* `HomologicalComplex.homotopyEquivHomologyComplex` and
  `HomologicalComplex.exists_homotopyEquiv_d_eq_zero`: a complex whose cycles split off and whose
  homology splits off its cycles is homotopy equivalent to a complex with zero differentials,
  through `HomologicalComplex.toHomologyComplex` and `HomologicalComplex.fromHomologyComplex`.
* `HomologicalComplex.isSplitEpi_homologyπ_of_projective`: the projection onto a projective
  homology object splits.
* `HomologicalComplex.isSplitMono_iCycles_of_projective`: the cycles split off a term whose
  quotient by them is projective.
* `HomologicalComplex.projective_kernel_homologyπ` and
  `HomologicalComplex.isSplitMono_iCycles_of_projective_kernel_homologyπ`: the boundaries are
  projective when the cycles and the homology are, and the cycles `Zᵢ` split off `Kᵢ` when the
  boundaries `Bⱼ` of the next degree are projective.
* `HomologicalComplex.Acyclic.isSplitMono_iCycles` and
  `HomologicalComplex.Acyclic.nonempty_homotopy_id_zero_of_projective_cycles`: in an acyclic
  complex the cycles split off once those of the next degree are projective, and an acyclic
  complex whose cycles are projective is contractible.
* `ChainComplex.projective_cycles_of_projective_homology_lt` and
  `ChainComplex.isSplitMono_iCycles_of_projective_homology_lt`: for a chain complex indexed by `ℕ`
  with projective terms whose homology is projective below degree `n`, the cycles in degree `n`
  are projective and split off; `ChainComplex.projective_cycles_of_projective_homology` and
  `ChainComplex.isSplitMono_iCycles_of_projective_homology` are the case of projective homology in
  every degree.
* `CochainComplex.projective_cycles_of_projective_homology_gt` and
  `CochainComplex.isSplitMono_iCycles_of_projective_homology`, together with
  `CochainComplex.nonempty_homotopyEquiv_homologyComplex_of_projective`: a bounded above
  integer-indexed cochain complex of projectives with projective homology has projective
  cycles that split off the terms and is homotopy equivalent to its homology complex.
* `HomotopyEquiv.ofQuasiIso`: a quasi-isomorphism between two such complexes is a homotopy
  equivalence.
* `HomologicalComplex.quasiIso_iff_homotopyEquivalences`: between two such complexes, the
  quasi-isomorphisms are exactly the homotopy equivalences.
* `HomologicalComplex.homologyComplex`, `HomologicalComplex.toHomologyComplex` and
  `HomologicalComplex.isIso_homologyMap_toHomologyComplex`: the complex of homology objects, and
  the projection onto it when the cycles split off, a quasi-isomorphism.
* `HomologicalComplex.fromHomologyComplex` and `HomologicalComplex.exists_hom_homologyComplex`:
  when the homology splits off the cycles, the inclusion of the complex of homology objects, a
  quasi-isomorphism inducing the identity on homology.
* `HomologicalComplex.exists_quasiIso_graded_of_homologyIso`: in the same situation, the
  quasi-isomorphism from the complex with zero differential whose terms are given objects
  isomorphic to the homology.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 1.4 (split complexes).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] {ι : Type*} {c : ComplexShape ι}

section HasZeroMorphisms

variable [HasZeroMorphisms C] (K : HomologicalComplex C c)

/-- The projection from the cycles onto a projective homology object is a split epimorphism.
This only requires homology in degree `i`, in a category with zero morphisms. -/
instance isSplitEpi_homologyπ_of_projective (i : ι) [K.HasHomology i]
    [Projective (K.homology i)] : IsSplitEpi (K.homologyπ i) :=
  ⟨⟨Projective.factorThru (𝟙 _) (K.homologyπ i), Projective.factorThru_comp _ _⟩⟩

/-- The cycles of a projective term are projective when they split off the term. -/
lemma projective_cycles_of_isSplitMono (i : ι) [K.HasHomology i] [Projective (K.X i)]
    [IsSplitMono (K.iCycles i)] : Projective (K.cycles i) :=
  Retract.projective ⟨K.iCycles i, retraction _, IsSplitMono.id _⟩

/-! ### The complex of homology objects -/

variable [∀ i, K.HasHomology i]

/-- The complex with the homology objects of `K` as terms and zero differentials. -/
abbrev homologyComplex : HomologicalComplex C c :=
  graded c fun i ↦ K.homology i

section FromHomologyComplex

variable [∀ i, IsSplitEpi (K.homologyπ i)]

/-- The inclusion `s ≫ ι : Hᵢ ⟶ Kᵢ` of the complex of homology objects, where `s` is the chosen
section of the projection `π : Zᵢ ⟶ Hᵢ` of the cycles onto the homology; it is a chain map since
it lands in the cycles.  It depends on the choice of `s`, so it need not be natural in `K`. -/
def fromHomologyComplex : K.homologyComplex ⟶ K :=
  K.fromGraded fun i ↦ section_ (K.homologyπ i)

/-- The components of the inclusion of the complex of homology objects. -/
@[simp]
lemma fromHomologyComplex_f (i : ι) :
    K.fromHomologyComplex.f i = section_ (K.homologyπ i) ≫ K.iCycles i :=
  (rfl)

/-- The inclusion of the complex of homology objects induces the identity on homology, once the
homology of `K.homologyComplex` in degree `i` is identified with its term `Hᵢ`. -/
@[reassoc]
lemma XIsoHomologyOfDEqZero_hom_homologyMap_fromHomologyComplex (i : ι) :
    (K.homologyComplex.XIsoHomologyOfDEqZero i (by simp) (by simp)).hom ≫
      homologyMap K.fromHomologyComplex i = 𝟙 (K.homology i) := by
  rw [fromHomologyComplex, XIsoHomologyOfDEqZero_hom_homologyMap_fromGraded, IsSplitEpi.id]

/-- The inclusion of the complex of homology objects is a quasi-isomorphism. -/
instance quasiIso_fromHomologyComplex : QuasiIso K.fromHomologyComplex :=
  K.quasiIso_fromGraded _ fun i ↦ by
    rw [IsSplitEpi.id]
    infer_instance

/-- If the projections of the cycles onto the homology split and the homology objects are isomorphic
to objects `X i`, the complex receives a quasi-isomorphism from the complex with terms `X i` and
zero differential. With the homology of that complex identified with its terms, it induces the
inverses `(e i).inv : X i ⟶ K.homology i` of the given isomorphisms. -/
theorem exists_quasiIso_graded_of_homologyIso {X : ι → C} (e : ∀ i, K.homology i ≅ X i) :
    ∃ s : graded c X ⟶ K, QuasiIso s ∧ ∀ i,
      ((graded c X).XIsoHomologyOfDEqZero i (by simp) (by simp)).hom ≫ homologyMap s i =
        (e i).inv := by
  have he (i : ι) : ((e i).inv ≫ section_ (K.homologyπ i)) ≫ K.homologyπ i = (e i).inv := by
    rw [Category.assoc, IsSplitEpi.id, Category.comp_id]
  refine ⟨K.fromGraded fun i ↦ (e i).inv ≫ section_ (K.homologyπ i),
    K.quasiIso_fromGraded _ fun i ↦ by rw [he]; infer_instance, fun i ↦ ?_⟩
  rw [XIsoHomologyOfDEqZero_hom_homologyMap_fromGraded, he]

/-- If the projections of the cycles onto the homology split, the complex receives a map from the
complex of its homology objects that induces the identity on homology.  No boundedness is
assumed, and only zero morphisms are needed.  The splitting exists when the homology objects are
projective (`HomologicalComplex.isSplitEpi_homologyπ_of_projective`). -/
theorem exists_hom_homologyComplex :
    ∃ f : K.homologyComplex ⟶ K, ∀ i,
      (K.homologyComplex.XIsoHomologyOfDEqZero i (by simp) (by simp)).hom ≫
        homologyMap f i = 𝟙 (K.homology i) := by
  obtain ⟨f, -, hf⟩ := K.exists_quasiIso_graded_of_homologyIso fun i ↦ Iso.refl (K.homology i)
  -- `K.homologyComplex` is `graded c` of the homology objects by definition.
  exact ⟨f, fun i ↦ (hf i).trans (Iso.refl_inv _)⟩

end FromHomologyComplex

variable [∀ i, IsSplitMono (K.iCycles i)]

/-- The differential into `Kᵢ` followed by the retraction `r : Kᵢ ⟶ Zᵢ` is the corestriction of
the differential to the cycles. -/
@[reassoc]
private lemma d_retraction (j i : ι) : K.d j i ≫ retraction (K.iCycles i) = K.toCycles j i := by
  simp [← K.toCycles_i_assoc]

attribute [local simp] d_retraction d_retraction_assoc

/-- The projection `r ≫ π : Kᵢ ⟶ Hᵢ` onto the complex of homology objects, where `r` is the
chosen retraction of the inclusion of the cycles; it is a chain map since boundaries have zero
homology class.  It depends on the choice of `r`, so it need not be natural in `K`. -/
def toHomologyComplex : K ⟶ K.homologyComplex where
  f i := retraction (K.iCycles i) ≫ K.homologyπ i
  comm' i j _ := by simp [homologyComplex]

/-- The components of the projection onto the complex of homology objects. -/
@[simp]
lemma toHomologyComplex_f (i : ι) :
    K.toHomologyComplex.f i = retraction (K.iCycles i) ≫ K.homologyπ i :=
  (rfl)

/-- On the cycles, the projection onto the complex of homology objects is the projection onto
homology. -/
@[reassoc]
lemma iCycles_toHomologyComplex_f (i : ι) :
    K.iCycles i ≫ K.toHomologyComplex.f i = K.homologyπ i :=
  IsSplitMono.id_assoc _ _

/-- The projection onto the complex of homology objects induces isomorphisms on homology. -/
instance isIso_homologyMap_toHomologyComplex (i : ι) :
    IsIso (homologyMap K.toHomologyComplex i) := by
  have := K.homologyComplex.isIso_iCycles i (c.next i) rfl (by simp)
  have := K.homologyComplex.isIso_homologyπ (c.prev i) i rfl (by simp)
  -- the homology of `K.homologyComplex` is its term, through `π⁻¹ ≫ ι`, and the induced map
  -- followed by this identification is the identity
  have h : homologyMap K.toHomologyComplex i ≫ inv (K.homologyComplex.homologyπ i) ≫
      K.homologyComplex.iCycles i = 𝟙 (K.homology i) := by
    refine (cancel_epi (K.homologyπ i)).1 ?_
    rw [homologyπ_naturality_assoc, IsIso.hom_inv_id_assoc, cyclesMap_i]
    exact (iCycles_toHomologyComplex_f K i).trans (Category.comp_id _).symm
  have : IsIso (homologyMap K.toHomologyComplex i ≫ inv (K.homologyComplex.homologyπ i) ≫
      K.homologyComplex.iCycles i) := by
    rw [h]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right _ (inv (K.homologyComplex.homologyπ i) ≫
    K.homologyComplex.iCycles i)

/-- The projection onto the complex of homology objects is a quasi-isomorphism. -/
instance quasiIso_toHomologyComplex : QuasiIso K.toHomologyComplex where
  quasiIsoAt i := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    infer_instance

section

variable [∀ i, IsSplitEpi (K.homologyπ i)]

/-- The projection onto the complex of homology objects retracts the inclusion of it. -/
@[reassoc (attr := simp)]
lemma fromHomologyComplex_toHomologyComplex :
    K.fromHomologyComplex ≫ K.toHomologyComplex = 𝟙 _ := by
  ext i
  simp

end

end HasZeroMorphisms

/-- The inclusion of the cycles is a split monomorphism when the quotient of the term by its cycles
is projective. This only requires homology in degree `i` and the displayed cokernel in a
preadditive category. -/
instance isSplitMono_iCycles_of_projective [Preadditive C]
    (K : HomologicalComplex C c) (i : ι) [K.HasHomology i] [HasCokernel (K.iCycles i)]
    [Projective (cokernel (K.iCycles i))] : IsSplitMono (K.iCycles i) := by
  let π := cokernel.π (K.iCycles i)
  let s := Projective.factorThru (𝟙 _) π
  have hs : s ≫ π = 𝟙 _ := Projective.factorThru_comp _ _
  let δ := cokernel.desc (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _)
  have hδ : π ≫ δ = K.d i (c.next i) := cokernel.π_desc _ _ _
  -- The complementary projection lands in the kernel of the outgoing differential.
  let r := K.liftCycles (𝟙 _ - π ≫ s) (c.next i) rfl (by
    simp [Preadditive.sub_comp, ← hδ, Category.assoc, reassoc_of% hs])
  refine .mk' ⟨r, ?_⟩
  rw [← cancel_mono (K.iCycles i), Category.assoc, K.liftCycles_i]
  simp [Preadditive.comp_sub, π]

/-- The boundaries `Bᵢ = ker (Zᵢ ⟶ Hᵢ)` are projective when the cycles `Zᵢ` and the homology `Hᵢ`
are: the projection of the cycles onto projective homology splits, so the boundaries are a retract
of the cycles. This only requires homology in degree `i` and the displayed kernel in a
preadditive category. -/
lemma projective_kernel_homologyπ [Preadditive C] (K : HomologicalComplex C c) (i : ι)
    [K.HasHomology i] [HasKernel (K.homologyπ i)] [Projective (K.cycles i)]
    [Projective (K.homology i)] : Projective (kernel (K.homologyπ i)) :=
  let b := binaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel (K.homologyπ i))
  Retract.projective (Y := K.cycles i) ⟨b.inl, b.fst, b.inl_fst⟩

section Abelian

variable [Abelian C] (K : HomologicalComplex C c)

/-- The differential embeds the quotient of a term by its cycles into the next term. -/
instance mono_cokernelDesc_iCycles (i : ι) :
    Mono (cokernel.desc (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _)) :=
  (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _))
    (K.cyclesIsKernel i (c.next i) rfl)).mono_cokernelDesc

/-- For a relation `i → j` of the shape, the inclusion of the cycles `Zᵢ ⟶ Kᵢ` is a split
monomorphism when the boundaries `Bⱼ = ker (Zⱼ ⟶ Hⱼ)` are projective, since the differential
corestricts to a cokernel `Kᵢ ⟶ Bⱼ` of that inclusion. -/
lemma isSplitMono_iCycles_of_projective_kernel_homologyπ {i j : ι} (hij : c.Rel i j)
    [Projective (kernel (K.homologyπ j))] : IsSplitMono (K.iCycles i) :=
  have := K.epi_toBoundaries hij
  -- `0 ⟶ Zᵢ ⟶ Kᵢ ⟶ Bⱼ ⟶ 0` is short exact with projective quotient, hence split
  have hS : (ShortComplex.mk _ _ (K.iCycles_toBoundaries i j)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (K.toBoundariesIsCokernel hij) }
  .mk' ⟨hS.splittingOfProjective.r, hS.splittingOfProjective.f_r⟩

variable [∀ i, IsSplitMono (K.iCycles i)]

attribute [local simp] d_retraction d_retraction_assoc

namespace Split

/-! ### Inverting the differential on the complement of the cycles -/

/-- For a relation `j → i` of the shape, the map `Bᵢ ⟶ Kⱼ` through which the projection
`𝟙 - r ≫ ι` of `Kⱼ` onto the complement of the cycles factors. -/
private def fromBoundaries {j i : ι} (hji : c.Rel j i) : kernel (K.homologyπ i) ⟶ K.X j :=
  (CokernelCofork.IsColimit.desc' (K.toBoundariesIsCokernel hji)
    (𝟙 _ - retraction (K.iCycles j) ≫ K.iCycles j) (by simp [Preadditive.comp_sub])).val

private lemma toBoundaries_fromBoundaries {j i : ι} (hji : c.Rel j i) :
    K.toBoundaries j i ≫ fromBoundaries K hji = 𝟙 _ - retraction (K.iCycles j) ≫ K.iCycles j :=
  (CokernelCofork.IsColimit.desc' (K.toBoundariesIsCokernel hji) _ _).property

/-- The map `Bᵢ ⟶ Kⱼ` is a section of the differential: followed by the differential it is the
inclusion of the boundaries. -/
private lemma fromBoundaries_d {j i : ι} (hji : c.Rel j i) :
    fromBoundaries K hji ≫ K.d j i = kernel.ι _ ≫ K.iCycles i := by
  have := K.epi_toBoundaries hji
  rw [← cancel_epi (K.toBoundaries j i), reassoc_of% toBoundaries_fromBoundaries K hji]
  simp [Preadditive.sub_comp]

/-! ### The homotopy -/

variable [∀ i, IsSplitEpi (K.homologyπ i)]

/-- The component `r ≫ (𝟙 - π ≫ s) : Kᵢ ⟶ Bᵢ` of `Kᵢ` in the boundaries. -/
private def boundaryPart (i : ι) : K.X i ⟶ kernel (K.homologyπ i) :=
  kernel.lift _ (retraction (K.iCycles i) ≫ (𝟙 _ - K.homologyπ i ≫ section_ (K.homologyπ i)))
    (by simp [Preadditive.sub_comp])

/-- The differential into `Kᵢ`, followed by the boundary component, is the corestriction of the
differential to the boundaries. -/
private lemma d_boundaryPart (j i : ι) : K.d j i ≫ boundaryPart K i = K.toBoundaries j i := by
  rw [← cancel_mono (kernel.ι _)]
  simp [boundaryPart, Preadditive.comp_sub]

/-- The homotopy `Kᵢ ⟶ Kⱼ` for a relation `j → i` of the shape. -/
private def htpy (i j : ι) (hji : c.Rel j i) : K.X i ⟶ K.X j :=
  boundaryPart K i ≫ fromBoundaries K hji

/-- `h ≫ d` is the boundary component `r ≫ (𝟙 - π ≫ s) ≫ ι` of `Kᵢ`. -/
private lemma htpy_d {i j : ι} (hji : c.Rel j i) :
    htpy K i j hji ≫ K.d j i =
      retraction (K.iCycles i) ≫ (𝟙 _ - K.homologyπ i ≫ section_ (K.homologyπ i)) ≫
        K.iCycles i := by
  simp [htpy, fromBoundaries_d, boundaryPart]

/-- `d ≫ h` is the projection `𝟙 - r ≫ ι` onto the complement of the cycles. -/
private lemma d_htpy {i k : ι} (hik : c.Rel i k) :
    K.d i k ≫ htpy K k i hik = 𝟙 _ - retraction (K.iCycles i) ≫ K.iCycles i := by
  rw [htpy, reassoc_of% d_boundaryPart K i k, toBoundaries_fromBoundaries]

/-- The identity of `K` minus the idempotent `toHomologyComplex ≫ fromHomologyComplex` is
`d h + h d`.  The term `d h` is the component of `Kᵢ` in the complement of the cycles, which
vanishes when no differential leaves `i`, and `h d` is the component in the boundaries, which
vanishes when no differential arrives. -/
private lemma id_sub_toHomologyComplex_fromHomologyComplex :
    𝟙 K - K.toHomologyComplex ≫ K.fromHomologyComplex = Homotopy.nullHomotopicMap' (htpy K) := by
  ext i
  -- with no differential out of `i`, all of `Kᵢ` is cycles, so `r ≫ ι = 𝟙`
  have hZ (hn : ∀ l, ¬c.Rel i l) : retraction (K.iCycles i) ≫ K.iCycles i = 𝟙 _ := by
    have := K.isIso_iCycles i (c.next i) rfl (K.shape _ _ (hn _))
    rw [IsIso.eq_inv_of_hom_inv_id (IsSplitMono.id (K.iCycles i)), IsIso.inv_hom_id]
  -- with no differential into `i`, the cycles are the homology, so `π ≫ s = 𝟙`
  have hB (hp : ∀ l, ¬c.Rel l i) : K.homologyπ i ≫ section_ (K.homologyπ i) = 𝟙 _ := by
    have := K.isIso_homologyπ (c.prev i) i rfl (K.shape _ _ (hp _))
    rw [IsIso.eq_inv_of_inv_hom_id (IsSplitEpi.id (K.homologyπ i)), IsIso.hom_inv_id]
  simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, HomologicalComplex.comp_f,
    toHomologyComplex_f, fromHomologyComplex_f, Category.assoc]
  by_cases hn : c.Rel i (c.next i) <;> by_cases hp : c.Rel (c.prev i) i
  · rw [Homotopy.nullHomotopicMap'_f hp hn, d_htpy, htpy_d]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc]
    abel
  · have hp' : ∀ l, ¬c.Rel l i := fun l hl ↦ hp (by rwa [c.prev_eq' hl])
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right hn hp', d_htpy, reassoc_of% hB hp']
  · have hn' : ∀ l, ¬c.Rel i l := fun l hl ↦ hn (by rwa [c.next_eq' hl])
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left hp hn', htpy_d, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.id_comp, hZ hn', Category.assoc]
  · have hp' : ∀ l, ¬c.Rel l i := fun l hl ↦ hp (by rwa [c.prev_eq' hl])
    have hn' : ∀ l, ¬c.Rel i l := fun l hl ↦ hn (by rwa [c.next_eq' hl])
    rw [Homotopy.nullHomotopicMap'_f_eq_zero hn' hp', reassoc_of% hB hp', hZ hn', sub_self]

end Split

variable [∀ i, IsSplitEpi (K.homologyπ i)]

open Split in
/-- The homotopy equivalence between `K` and the complex of its homology objects with zero
differentials, given by the projection `K.toHomologyComplex` and the inclusion
`K.fromHomologyComplex`. -/
def homotopyEquivHomologyComplex : HomotopyEquiv K K.homologyComplex where
  hom := K.toHomologyComplex
  inv := K.fromHomologyComplex
  homotopyHomInvId :=
    (Homotopy.equivSubZero.symm
      ((Homotopy.ofEq (id_sub_toHomologyComplex_fromHomologyComplex K)).trans
        (Homotopy.nullHomotopy' (htpy K)))).symm
  homotopyInvHomId := Homotopy.ofEq K.fromHomologyComplex_toHomologyComplex

/-- The homotopy equivalence with the complex of homology objects is the projection onto it. -/
@[simp]
lemma homotopyEquivHomologyComplex_hom : K.homotopyEquivHomologyComplex.hom = K.toHomologyComplex :=
  (rfl)

/-- The homotopy inverse of the homotopy equivalence with the complex of homology objects is the
inclusion of it. -/
@[simp]
lemma homotopyEquivHomologyComplex_inv :
    K.homotopyEquivHomologyComplex.inv = K.fromHomologyComplex :=
  (rfl)

/-- A complex in an abelian category whose cycles split off its terms and whose homology splits off
its cycles is chain homotopy equivalent to a complex with zero differentials.  This applies to
every complex of semisimple modules, for instance of vector spaces over a division ring.  The terms
of such a complex are its homology, so by `HomotopyEquiv.toHomologyIso` they are the homology of
`K`. -/
theorem exists_homotopyEquiv_d_eq_zero :
    ∃ L : HomologicalComplex C c, (∀ i j, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L) :=
  ⟨K.homologyComplex, fun _ _ ↦ rfl, ⟨K.homotopyEquivHomologyComplex⟩⟩

end Abelian

namespace Acyclic

variable [Abelian C] {K : HomologicalComplex C c} (hK : K.Acyclic)
include hK

/-- In an acyclic complex, the cycles `Zᵢ` split off the term `Kᵢ` once the cycles of the next
degree are projective. -/
lemma isSplitMono_iCycles (i : ι) [Projective (K.cycles (c.next i))] :
    IsSplitMono (K.iCycles i) := by
  by_cases hi : c.Rel i (c.next i)
  · have := (hK (c.next i)).isIso_kernel_ι_homologyπ
    have : Projective (kernel (K.homologyπ (c.next i))) :=
      Projective.of_iso (asIso (kernel.ι (K.homologyπ (c.next i)))).symm inferInstance
    exact K.isSplitMono_iCycles_of_projective_kernel_homologyπ hi
  · have := K.isIso_iCycles i (c.next i) rfl (K.shape _ _ hi)
    exact .mk' ⟨inv (K.iCycles i), IsIso.hom_inv_id _⟩

/-- An acyclic complex whose cycles are projective is contractible: the cycles split off the
terms, and the complex is homotopy equivalent to its homology, which vanishes. -/
theorem nonempty_homotopy_id_zero_of_projective_cycles (hZ : ∀ i, Projective (K.cycles i)) :
    Nonempty (Homotopy (𝟙 K) 0) := by
  have (i : ι) : IsSplitMono (K.iCycles i) := hK.isSplitMono_iCycles i
  have (i : ι) : IsSplitEpi (K.homologyπ i) :=
    ⟨⟨0, (hK i).isZero_homology.eq_of_src _ _⟩⟩
  obtain ⟨L, hL, ⟨e⟩⟩ := K.exists_homotopyEquiv_d_eq_zero
  -- The terms of `L` are its homology objects, which vanish because `K` is acyclic.
  have hLX (i : ι) : IsZero (L.X i) :=
    ((hK i).isZero_homology.of_iso (e.toHomologyIso i).symm).of_iso
      (L.XIsoHomologyOfDEqZero i (hL _ _) (hL _ _))
  refine ⟨e.homotopyHomInvId.symm.trans (Homotopy.ofEq ?_)⟩
  ext i
  simp [(hLX i).eq_zero_of_tgt (e.hom.f i)]

end Acyclic

end HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

/-- The cycles in degree `i` of a bounded above cochain complex are projective if the terms in
degrees `≥ i` and the homology in degrees `> i` are projective. -/
theorem projective_cycles_of_projective_homology_gt (b : ℤ) [K.IsStrictlyLE b] (i : ℤ)
    (hP : ∀ j ≥ i, Projective (K.X j)) (h : ∀ j > i, Projective (K.homology j)) :
    Projective (K.cycles i) := by
  revert hP h
  refine Int.inductionOn' i (b + 1) ?_ ?_ ?_
  · intro _ _
    exact ((K.isZero_of_isStrictlyLE b (b + 1) (by omega)).of_mono
      (K.iCycles (b + 1))).projective
  · intro i hi _ _ _
    exact ((K.isZero_of_isStrictlyLE b (i + 1) (by omega)).of_mono
      (K.iCycles (i + 1))).projective
  · intro i _ ih hP h
    have : Projective (K.cycles i) := ih (fun j hj ↦ hP j (by omega)) (fun j hj ↦ h j (by omega))
    have := h i (by omega)
    have := K.projective_kernel_homologyπ i
    have := K.isSplitMono_iCycles_of_projective_kernel_homologyπ
      (ComplexShape.up_mk (i - 1) i (by omega))
    have := hP (i - 1) le_rfl
    exact K.projective_cycles_of_isSplitMono (i - 1)

/-- The cycles in degree `i` of a bounded above cochain complex split off its term if the terms
and the homology in degrees `> i` are projective. -/
theorem isSplitMono_iCycles_of_projective_homology_gt (b : ℤ) [K.IsStrictlyLE b] (i : ℤ)
    (hP : ∀ j > i, Projective (K.X j)) (h : ∀ j > i, Projective (K.homology j)) :
    IsSplitMono (K.iCycles i) := by
  have := K.projective_cycles_of_projective_homology_gt b (i + 1)
    (fun j hj ↦ hP j (by omega)) (fun j hj ↦ h j (by omega))
  have := h (i + 1) (by omega)
  have := K.projective_kernel_homologyπ (i + 1)
  exact K.isSplitMono_iCycles_of_projective_kernel_homologyπ (j := i + 1) rfl

variable [∀ i, Projective (K.X i)] [∀ i, Projective (K.homology i)]

/-- In a bounded above cochain complex with projective terms and homology, the cycles split off
the terms in every degree. -/
theorem isSplitMono_iCycles_of_projective_homology (b : ℤ) [K.IsStrictlyLE b] (i : ℤ) :
    IsSplitMono (K.iCycles i) :=
  K.isSplitMono_iCycles_of_projective_homology_gt b i (fun _ _ ↦ inferInstance)
    (fun _ _ ↦ inferInstance)

/-- A bounded above cochain complex with projective terms and homology is homotopy equivalent to
the complex of its homology objects with zero differentials. -/
theorem nonempty_homotopyEquiv_homologyComplex_of_projective (b : ℤ) [K.IsStrictlyLE b] :
    Nonempty (HomotopyEquiv K K.homologyComplex) := by
  have (i : ℤ) : IsSplitMono (K.iCycles i) := K.isSplitMono_iCycles_of_projective_homology b i
  exact ⟨K.homotopyEquivHomologyComplex⟩

end CochainComplex

namespace ChainComplex

/-! ### Chain complexes of projective objects with projective homology -/

variable {C : Type*} [Category* C] [Abelian C] (K : ChainComplex C ℕ) [∀ n, Projective (K.X n)]

/-- In a chain complex indexed by `ℕ` with projective terms, the cycles in degree `n` are
projective when the homology objects below degree `n` are projective. -/
theorem projective_cycles_of_projective_homology_lt (n : ℕ)
    (h : ∀ j < n, Projective (K.homology j)) : Projective (K.cycles n) := by
  induction n with
  | zero =>
    -- no differential leaves degree `0`, so all of `K₀` is cycles
    exact Projective.of_iso K.cycles₀Iso.symm inferInstance
  | succ n ih =>
    -- by the induction hypothesis `ih`, the boundaries `Bₙ` are a retract of the projective `Zₙ`,
    -- so `0 ⟶ Zₙ₊₁ ⟶ Kₙ₊₁ ⟶ Bₙ ⟶ 0` splits and `Zₙ₊₁` is a retract of `Kₙ₊₁`
    have := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    have := K.projective_kernel_homologyπ n
    have := K.isSplitMono_iCycles_of_projective_kernel_homologyπ (i := n + 1) (j := n) rfl
    exact K.projective_cycles_of_isSplitMono (n + 1)

/-- In a chain complex indexed by `ℕ` with projective terms, the cycles in degree `n` split off
the term when the homology objects below degree `n` are projective. -/
theorem isSplitMono_iCycles_of_projective_homology_lt (n : ℕ)
    (h : ∀ j < n, Projective (K.homology j)) : IsSplitMono (K.iCycles n) := by
  cases n with
  | zero => exact IsSplitMono.of_iso _
  | succ n =>
    have := K.projective_cycles_of_projective_homology_lt n fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    have := K.projective_kernel_homologyπ n
    exact K.isSplitMono_iCycles_of_projective_kernel_homologyπ (j := n) rfl

variable [∀ n, Projective (K.homology n)]

/-- In a chain complex indexed by `ℕ` whose terms and homology objects are all projective, the
cycles are projective in every degree. -/
theorem projective_cycles_of_projective_homology (n : ℕ) : Projective (K.cycles n) :=
  K.projective_cycles_of_projective_homology_lt n fun _ _ ↦ inferInstance

/-- In a chain complex indexed by `ℕ` whose terms and homology objects are all projective, the
cycles split off the terms in every degree.  Since the homology then also splits off the cycles
(`HomologicalComplex.isSplitEpi_homologyπ_of_projective`), such a complex is homotopy equivalent
to its homology with zero differentials (`HomologicalComplex.exists_homotopyEquiv_d_eq_zero`). -/
theorem isSplitMono_iCycles_of_projective_homology (n : ℕ) : IsSplitMono (K.iCycles n) :=
  K.isSplitMono_iCycles_of_projective_homology_lt n fun _ _ ↦ inferInstance

end ChainComplex

namespace HomologicalComplex

/-! ### Quasi-isomorphisms of split complexes -/

section QuasiIso

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c} [∀ i, IsSplitMono (K.iCycles i)]
  [∀ i, IsSplitEpi (K.homologyπ i)] [∀ i, IsSplitMono (L.iCycles i)]
  [∀ i, IsSplitEpi (L.homologyπ i)] (f : K ⟶ L)

/-- The map `G = e_K⁻¹ ≫ f ≫ e_L` between the complexes of homology objects, through the homotopy
equivalences `e_K` and `e_L` of `K` and `L` with their homology. -/
private def homologyComplexMap : K.homologyComplex ⟶ L.homologyComplex :=
  K.fromHomologyComplex ≫ f ≫ L.toHomologyComplex

/-- For a quasi-isomorphism `f`, the map `G` is a quasi-isomorphism between complexes with zero
differentials, hence an isomorphism. -/
private instance isIso_homologyComplexMap [QuasiIso f] : IsIso (homologyComplexMap f) :=
  have : QuasiIso (homologyComplexMap f) := by rw [homologyComplexMap]; infer_instance
  isIso_of_quasiIso_of_d_eq_zero _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `f` is homotopic to `e_K ≫ G ≫ e_L⁻¹`, since `e_K ≫ e_K⁻¹` and `e_L ≫ e_L⁻¹` are homotopic to
the identities. -/
private def homotopyHomologyComplexMap :
    Homotopy (K.toHomologyComplex ≫ homologyComplexMap f ≫ L.fromHomologyComplex) f :=
  (Homotopy.ofEq (by simp [homologyComplexMap])).trans
    ((K.homotopyEquivHomologyComplex.homotopyHomInvId.compRight _).trans
      ((Homotopy.ofEq (Category.id_comp _)).trans
        ((L.homotopyEquivHomologyComplex.homotopyHomInvId.compLeft f).trans
          (Homotopy.ofEq (Category.comp_id f)))))

/-- **A quasi-isomorphism of split complexes is a homotopy equivalence.**  Let `f : K ⟶ L` be a
quasi-isomorphism between complexes in an abelian category whose cycles split off their terms and
whose homology splits off their cycles, for instance complexes of vector spaces over a division
ring (see `TauCeti.Algebra.Homology.Semisimple`).  This is a homotopy equivalence with underlying
morphism `f` (`HomotopyEquiv.ofQuasiIso_hom`), together with a chosen homotopy inverse and chosen
homotopies. -/
def _root_.HomotopyEquiv.ofQuasiIso [QuasiIso f] : HomotopyEquiv K L :=
  -- `K ≃ H(K) ≅ H(L) ≃ L`, with the middle isomorphism `G`, and `f` is homotopic to the composite
  ((K.homotopyEquivHomologyComplex.trans
    ((HomotopyEquiv.ofIso (asIso (homologyComplexMap f))).trans
      L.homotopyEquivHomologyComplex.symm))).copy (homotopyHomologyComplexMap f)

/-- The homotopy equivalence `HomotopyEquiv.ofQuasiIso f` has underlying morphism `f`. -/
@[simp]
theorem _root_.HomotopyEquiv.ofQuasiIso_hom [QuasiIso f] : (HomotopyEquiv.ofQuasiIso f).hom = f :=
  (rfl)

/-- A morphism of complexes whose cycles split off their terms and whose homology splits off their
cycles, such as complexes of vector spaces over a division ring, is a quasi-isomorphism exactly
when it is a homotopy equivalence. -/
theorem quasiIso_iff_homotopyEquivalences : QuasiIso f ↔ homotopyEquivalences C c f :=
  ⟨fun _ ↦ ⟨.ofQuasiIso f, HomotopyEquiv.ofQuasiIso_hom f⟩,
    fun hf ↦ homotopyEquivalences_le_quasiIso _ _ _ hf⟩

end QuasiIso

end HomologicalComplex
