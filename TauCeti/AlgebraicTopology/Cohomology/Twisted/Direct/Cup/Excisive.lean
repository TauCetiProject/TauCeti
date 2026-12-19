/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.MayerVietoris
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Relative cup products of excisive couples with values in local systems

Let `U` and `V` be subsets of a space `X`, `L`, `K` and `N` local systems of modules over a
commutative ring `R` on `X`, and `μ : L ⊗ K ⟶ N` a pairing. The cup product
(`TauCeti.LocalCoefficientSystem.cupCochain`) of a cochain vanishing on the singular simplices of
`U` with a cochain vanishing on those of `V` vanishes on every simplex lying in `U` or in `V`: such
a simplex has its front face in `U` or its back face in `V`. It need not vanish on the simplices of
`U ∪ V` meeting both sets outside their intersection, so it is not a relative cochain of
`(X, U ∪ V)`.

The cochains of `X` vanishing on the simplices of `U` and on those of `V`
(`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`) are the kernel of the restriction
of cochains to `U ∪ V` followed by the restriction to the cochains of `U ∪ V` subordinate to its
cover by the traces of `U` and `V` (`TauCeti.LocalCoefficientSystem.smallCochainComplex`). A
cochain of `X` lies in it exactly when it restricts to zero on `U` and on `V`
(`TauCeti.LocalCoefficientSystem.exists_smallRelativeCochainComplexι_f_apply_eq_iff`).

**The small-cochain comparison.** When `U` and `V` are open in `U ∪ V`, the inclusion of the
relative cochains of `(X, U ∪ V)` into these cochains is a quasi-isomorphism
(`TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative`). The two complexes
are the kernels of two surjections out of the cochains of `X`: the restriction to `U ∪ V`, and that
restriction followed by the restriction to the cochains subordinate to the cover. The second step
is a quasi-isomorphism by the small-cochain theorem
(`TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmall`), so by the five lemma for the
long exact cohomology sequences so is the map of kernels.

**The relative cup product.** Composing the cup product of cochains with the inverse of the
comparison on cohomology gives

`Hᵖ(X, U; L) × H^q(X, V; K) ⟶ Hⁿ(X, U ∪ V; N)`

for `p + q = n` (`TauCeti.LocalCoefficientSystem.directRelativeCup`), characterized by its image
under the comparison (`TauCeti.LocalCoefficientSystem.homologyMap_directRelativeCup`). Under
`Hⁿ(X, U ∪ V; N) ⟶ Hⁿ(X; N)` it is the cup product of the images of the two classes
(`TauCeti.LocalCoefficientSystem.directCohomologyπ_directRelativeCup`). Hence, when `U` and `V`
cover `X`, classes restricting to zero on `U` and on `V` have zero cup product
(`TauCeti.LocalCoefficientSystem.cup_eq_zero_of_union_eq_univ`), the relative cohomology of
`(X, X)` being zero.

These are the local-coefficient forms of the constant-coefficient relative cup product of an
excisive couple (`TopCat.singularRelativeCup`) and its consequences. Relative cohomology with
values in a local system, such as the cohomology of a base pair with values in the local system of
fibre cohomology of a fibration, pairs through them along the unions of subspaces of a filtration.

## Main definitions

* `TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`: the cochains vanishing on the
  simplices of `U` and of `V`.
* `TauCeti.LocalCoefficientSystem.directCochainComplexToSmallRelative`: the inclusion of the
  relative cochains of `(X, U ∪ V)` into them.
* `TauCeti.LocalCoefficientSystem.directRelativeCup`: the relative cup product
  `Hᵖ(X, U; L) × H^q(X, V; K) ⟶ Hⁿ(X, U ∪ V; N)`.

## Main results

* `TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative`: the small-cochain
  comparison for subsets open in their union.
* `TauCeti.LocalCoefficientSystem.directCohomologyπ_directRelativeCup`: the relative cup product
  in absolute cohomology.
* `TauCeti.LocalCoefficientSystem.cup_eq_zero_of_union_eq_univ`: classes vanishing on the two sets
  of an open cover have zero cup product.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2 (the relative cup product
  `Hᵖ(X, A) × H^q(X, B) ⟶ H^(p+q)(X, A ∪ B)` for open `A` and `B`, through the cochains vanishing
  on the chains of `A` and of `B`) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u v w w₁

namespace TauCeti.LocalCoefficientSystem

section SmallRelative

variable {R : Type u} [Ring R] {X : TopCat.{v}}
  (L : LocalCoefficientSystem.{u, v, max v w} R X) (U V : Set X)

/-- The restriction of cochains of `X` with values in `L` to `U ∪ V`, followed by the restriction to
the cochains of `U ∪ V` subordinate to its cover by the traces of `U` and `V`. -/
def unionCochainComplexToSmall :
    L.cochainComplex ⟶ smallCochainComplex ((pullback (X := TopCat.of ↥(U ∪ V))
      (ContinuousMap.subtypeVal (U ∪ V))).obj L) ((↑) ⁻¹' U) ((↑) ⁻¹' V) :=
  cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) L ≫
    cochainComplexToSmall
      ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L) _ _

/-- The restriction to `U ∪ V` followed by the restriction to the cochains subordinate to the cover
is the pair of restrictions to the traces of `U` and of `V`. -/
@[reassoc (attr := simp)]
lemma unionCochainComplexToSmall_smallCochainComplexι :
    unionCochainComplexToSmall L U V ≫ smallCochainComplexι _ _ _ =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) L ≫
        biprod.lift (cochainComplexPullback
            (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' U : Set ↥(U ∪ V))))
            ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L))
          (cochainComplexPullback
            (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' V : Set ↥(U ∪ V))))
            ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L)) := by
  rw [unionCochainComplexToSmall, Category.assoc, cochainComplexToSmall_smallCochainComplexι]

instance epi_unionCochainComplexToSmall : Epi (unionCochainComplexToSmall L U V) := by
  have : Mono (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have : Epi (cochainComplexToSmall ((pullback (X := TopCat.of ↥(U ∪ V))
      (ContinuousMap.subtypeVal (U ∪ V))).obj L) ((↑) ⁻¹' U) ((↑) ⁻¹' V)) :=
    HomologicalComplex.epi_of_epi_f _ fun n ↦
      (ModuleCat.epi_iff_surjective _).2 (cochainComplexToSmall_f_surjective _ _ _ n)
  exact epi_comp _ _

/-- **The cochains of `X` vanishing on the simplices of `U` and of `V`**, with values in `L`: the
kernel of the restriction to `U ∪ V` followed by the restriction to the cochains subordinate to
the cover of `U ∪ V` by the traces of `U` and `V`. Its elements are the cochains restricting to
zero on `U` and on `V`
(`TauCeti.LocalCoefficientSystem.exists_smallRelativeCochainComplexι_f_apply_eq_iff`). -/
def smallRelativeCochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  kernel (unionCochainComplexToSmall L U V)

/-- The inclusion of the cochains vanishing on the simplices of `U` and of `V` into the cochains of
`X`. -/
def smallRelativeCochainComplexι : smallRelativeCochainComplex L U V ⟶ L.cochainComplex :=
  kernel.ι _

instance mono_smallRelativeCochainComplexι : Mono (smallRelativeCochainComplexι L U V) :=
  inferInstanceAs (Mono (kernel.ι _))

/-- The cochains vanishing on the simplices of `U` and of `V` restrict to zero on the cochains of
`U ∪ V` subordinate to the cover. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexι_unionCochainComplexToSmall :
    smallRelativeCochainComplexι L U V ≫ unionCochainComplexToSmall L U V = 0 :=
  kernel.condition _

/-- The cochain sequence of the cochains vanishing on the simplices of `U` and of `V`, the cochains
of `X`, and the cochains of `U ∪ V` subordinate to the cover. -/
abbrev smallRelativeCochainShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (smallRelativeCochainComplexι_unionCochainComplexToSmall L U V)

/-- The cochain sequence of the cochains vanishing on the simplices of `U` and of `V`, the cochains
of `X`, and the cochains of `U ∪ V` subordinate to the cover is short exact. -/
lemma shortExact_smallRelativeCochainShortComplex :
    (smallRelativeCochainShortComplex L U V).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)

/-- The inclusion of the cochains vanishing on the simplices of `U` and of `V` into the cochains of
`X` is injective in every degree. -/
theorem smallRelativeCochainComplexι_f_injective (n : ℕ) :
    Function.Injective ((smallRelativeCochainComplexι L U V).f n).hom :=
  (ModuleCat.mono_iff_injective _).1
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (shortExact_smallRelativeCochainShortComplex L U V) n).mono_f

/-- A cochain of `X` restricts to zero on the cochains of `U ∪ V` subordinate to the cover exactly
when it restricts to zero on `U` and on `V`. -/
private lemma unionCochainComplexToSmall_f_eq_zero_iff (n : ℕ) (c : L.cochainComplex.X n) :
    (unionCochainComplexToSmall L U V).f n c = 0 ↔
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L).f n c = 0 ∧
        (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L).f n c = 0 := by
  rw [cochainComplexPullback_f_eq_zero_iff_of_subset L (Set.subset_union_left : U ⊆ U ∪ V),
    cochainComplexPullback_f_eq_zero_iff_of_subset L (Set.subset_union_right : V ⊆ U ∪ V)]
  -- The two components of the restriction to the cochains subordinate to the cover are the
  -- restrictions to the traces of `U` and `V`.
  have m₁ : unionCochainComplexToSmall L U V ≫ smallCochainComplexι _ _ _ ≫ biprod.fst =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) L ≫
        cochainComplexPullback
          (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' U : Set ↥(U ∪ V))))
          ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L) := by
    rw [unionCochainComplexToSmall_smallCochainComplexι_assoc]
    exact congrArg (_ ≫ ·) (biprod.lift_fst _ _)
  have m₂ : unionCochainComplexToSmall L U V ≫ smallCochainComplexι _ _ _ ≫ biprod.snd =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) L ≫
        cochainComplexPullback
          (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' V : Set ↥(U ∪ V))))
          ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L) := by
    rw [unionCochainComplexToSmall_smallCochainComplexι_assoc]
    exact congrArg (_ ≫ ·) (biprod.lift_snd _ _)
  have e₁ := congrArg (fun φ ↦ φ.f n c) m₁
  have e₂ := congrArg (fun φ ↦ φ.f n c) m₂
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at e₁ e₂
  rw [← e₁, ← e₂]
  refine ⟨fun h ↦ by simp [h], fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hι : Mono ((smallCochainComplexι ((pullback (X := TopCat.of ↥(U ∪ V))
      (ContinuousMap.subtypeVal (U ∪ V))).obj L) ((↑) ⁻¹' U) ((↑) ⁻¹' V)).f n) := inferInstance
  refine (ModuleCat.mono_iff_injective _).1 hι
    ((HomologicalComplex.biprod_inl_fst_add_inr_snd_f_apply _).symm.trans ?_)
  rw [h₁, h₂, map_zero, map_zero, add_zero, map_zero]

/-- **The cochains vanishing on the simplices of `U` and of `V`**: a cochain of `X` with values in
`L` comes from `TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex` exactly when it
restricts to zero on `U` and on `V`. -/
theorem exists_smallRelativeCochainComplexι_f_apply_eq_iff (n : ℕ) (c : L.cochainComplex.X n) :
    (∃ c', (smallRelativeCochainComplexι L U V).f n c' = c) ↔
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L).f n c = 0 ∧
        (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L).f n c = 0 := by
  rw [← unionCochainComplexToSmall_f_eq_zero_iff]
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨c', rfl⟩
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
      smallRelativeCochainComplexι_unionCochainComplexToSmall]
    simp
  · have h := (ShortComplex.moduleCat_exact_iff _).1
      (((HomologicalComplex.exact_iff_degreewise_exact _).1
        (shortExact_smallRelativeCochainShortComplex L U V).exact) n)
    simp only [ShortComplex.map_f, ShortComplex.map_g, HomologicalComplex.eval_map] at h
    exact h c hc

/-- The relative cochains of `(X, U ∪ V)` vanish on the simplices of `U` and of `V`. -/
@[reassoc (attr := simp)]
lemma directCochainComplexι_unionCochainComplexToSmall :
    (TopPair.ofSubset (U ∪ V)).directCochainComplexι L ≫ unionCochainComplexToSmall L U V = 0 := by
  rw [unionCochainComplexToSmall]
  exact (TopPair.directCochainComplexι_comp_cochainComplexPullback_assoc
    (TopPair.ofSubset (U ∪ V)) L _).trans zero_comp

/-- **The inclusion of the relative cochains of `(X, U ∪ V)`** into the cochains vanishing on the
simplices of `U` and of `V`. -/
def directCochainComplexToSmallRelative :
    (TopPair.ofSubset (U ∪ V)).directCochainComplex L ⟶ smallRelativeCochainComplex L U V :=
  kernel.lift _ _ (directCochainComplexι_unionCochainComplexToSmall L U V)

/-- In the cochains of `X`, the inclusion of the relative cochains of `(X, U ∪ V)` into the
cochains vanishing on the simplices of `U` and of `V` is the identity. -/
@[reassoc (attr := simp)]
lemma directCochainComplexToSmallRelative_smallRelativeCochainComplexι :
    directCochainComplexToSmallRelative L U V ≫ smallRelativeCochainComplexι L U V =
      (TopPair.ofSubset (U ∪ V)).directCochainComplexι L :=
  kernel.lift_ι _ _ _

/-- The map from the cochain sequence of the pair `(X, U ∪ V)` to that of the cochains vanishing on
the simplices of `U` and of `V`: the inclusion of kernels, the identity of the cochains of `X`, and
the restriction of the cochains of `U ∪ V` to those subordinate to the cover. -/
private def directSmallRelativeShortComplexHom :
    (TopPair.ofSubset (U ∪ V)).directCochainComplexShortComplex L ⟶
      smallRelativeCochainShortComplex L U V where
  τ₁ := directCochainComplexToSmallRelative L U V
  τ₂ := 𝟙 _
  τ₃ := cochainComplexToSmall _ _ _
  comm₁₂ := by
    simp only [directCochainComplexToSmallRelative_smallRelativeCochainComplexι, Category.comp_id]
  comm₂₃ := by
    -- The subspace of `(X, U ∪ V)` is included by `ContinuousMap.subtypeVal (U ∪ V)`, by
    -- definition, so both composites are `unionCochainComplexToSmall`.
    exact Category.id_comp _

end SmallRelative

section QuasiIso

/- The ground ring lies in a universe `max v w₁` containing that of the points of `X`, and the
fibres of `L` in a universe containing that of the ground ring, as the small-cochain theorem
requires; this is the form in which the cup products below use the comparison. -/
variable {R : Type (max v w₁)} [Ring R] {X : TopCat.{v}}
  (L : LocalCoefficientSystem.{max v w₁, v, max v w₁ w} R X) {U V : Set X}

/-- **The small-cochain comparison for subsets open in their union**: if `U` and `V` are open in
`U ∪ V`, the inclusion of the relative cochains of `(X, U ∪ V)` with values in `L` into the cochains
vanishing on the simplices of `U` and of `V` is a quasi-isomorphism. -/
theorem quasiIso_directCochainComplexToSmallRelative
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) :
    QuasiIso (directCochainComplexToSmallRelative.{max v w₁, v, max w₁ w} L U V) := by
  have hcov : ((↑) ⁻¹' U : Set ↥(U ∪ V)) ∪ (↑) ⁻¹' V = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ x.property
  have := quasiIso_cochainComplexToSmall.{max v w₁, v, w}
    ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L) hU hV hcov
  exact HomologicalComplex.HomologySequence.quasiIso_τ₁
    (directSmallRelativeShortComplexHom.{max v w₁, v, max w₁ w} L U V)
    (TopPair.shortExact_directCochainComplexShortComplex.{max v w₁, v, max w₁ w}
      (TopPair.ofSubset (U ∪ V)) L)
    (shortExact_smallRelativeCochainShortComplex.{max v w₁, v, max w₁ w} L U V)
    (inferInstanceAs (QuasiIso (𝟙 _))) this

end QuasiIso

section Cup

variable {R : Type (max v w)} [CommRing R] {X : TopCat.{v}}
  {L K N : LocalCoefficientSystem.{max v w, v, max v w} R X} (μ : L ⊗ K ⟶ N) (U V : Set X)

/-- The cup product of a cochain vanishing on the simplices of `U` with a cochain vanishing on those
of `V` vanishes on the simplices of `U` and on those of `V`. -/
private lemma cupCochain_mem_range_smallRelativeCochainComplexι (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    cupCochain μ p q n h ((((TopPair.ofSubset U).directCochainComplexι L).f p).hom a)
        ((((TopPair.ofSubset V).directCochainComplexι K).f q).hom b) ∈
      LinearMap.range ((smallRelativeCochainComplexι N U V).f n).hom := by
  -- The subspace of `(X, U)` is included by `ContinuousMap.subtypeVal U`, by definition, and
  -- likewise for `V`.
  have ha : (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L).f p
      ((((TopPair.ofSubset U).directCochainComplexι L).f p).hom a) = 0 :=
    ((TopPair.ofSubset U).exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback L p
      _).1 ⟨a, rfl⟩
  have hb : (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) K).f q
      ((((TopPair.ofSubset V).directCochainComplexι K).f q).hom b) = 0 :=
    ((TopPair.ofSubset V).exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback K q
      _).1 ⟨b, rfl⟩
  refine (exists_smallRelativeCochainComplexι_f_apply_eq_iff N U V n _).2 ⟨?_, ?_⟩
  · rw [cochainComplexPullback_f_cupCochain, ha, map_zero, LinearMap.zero_apply]
  · rw [cochainComplexPullback_f_cupCochain, hb, map_zero]

/-- **The cup product of a cochain vanishing on `U` with a cochain vanishing on `V`**, as a cochain
vanishing on the simplices of `U` and of `V`: `C^p(X, U; L) × C^q(X, V; K) ⟶ C^n_{U,V}(X; N)` for
`p + q = n`, through `μ : L ⊗ K ⟶ N`. In the cochains of `X` it is the cup product
(`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexι_f_directRelativeCupCochain`). -/
def directRelativeCupCochain (p q n : ℕ) (h : p + q = n) :
    ((TopPair.ofSubset U).directCochainComplex L).X p →ₗ[R]
      ((TopPair.ofSubset V).directCochainComplex K).X q →ₗ[R]
        (smallRelativeCochainComplex N U V).X n :=
  LinearMap.codRestrict₂
    ((cupCochain μ p q n h).compl₁₂ (((TopPair.ofSubset U).directCochainComplexι L).f p).hom
      (((TopPair.ofSubset V).directCochainComplexι K).f q).hom)
    ((smallRelativeCochainComplexι N U V).f n).hom
    (smallRelativeCochainComplexι_f_injective N U V n)
    (cupCochain_mem_range_smallRelativeCochainComplexι μ U V p q n h)

/-- In the cochains of `X`, the cup product of a cochain vanishing on `U` with a cochain vanishing
on `V` is the cup product. -/
@[simp]
lemma smallRelativeCochainComplexι_f_directRelativeCupCochain (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    ((smallRelativeCochainComplexι N U V).f n).hom (directRelativeCupCochain μ U V p q n h a b) =
      cupCochain μ p q n h ((((TopPair.ofSubset U).directCochainComplexι L).f p).hom a)
        ((((TopPair.ofSubset V).directCochainComplexι K).f q).hom b) :=
  LinearMap.codRestrict₂_apply _ _ _ _ a b

/-- **The Leibniz rule for the cup product of a cochain vanishing on `U` with a cochain vanishing on
`V`**: `δ(a ⌣ b) = δa ⌣ b + (-1)^p a ⌣ δb` for `a` of degree `p`. -/
theorem d_directRelativeCupCochain (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    ((smallRelativeCochainComplex N U V).d n (n + 1)).hom
        (directRelativeCupCochain μ U V p q n h a b) =
      directRelativeCupCochain μ U V (p + 1) q (n + 1)
          ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((((TopPair.ofSubset U).directCochainComplex L).d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • directRelativeCupCochain μ U V p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((((TopPair.ofSubset V).directCochainComplex K).d q (q + 1)).hom b) := by
  refine smallRelativeCochainComplexι_f_injective N U V (n + 1) ?_
  -- The inclusions commute with the differentials; then use the absolute Leibniz rule.
  simp only [map_add, map_zsmul, smallRelativeCochainComplexι_f_directRelativeCupCochain,
    ← Hom.comm_apply, d_cupCochain]

variable {U V}

/-- **The relative cup product of subsets open in their union** with values in local systems,
`Hᵖ(X, U; L) × H^q(X, V; K) ⟶ Hⁿ(X, U ∪ V; N)` for `p + q = n`, through a pairing
`μ : L ⊗ K ⟶ N`: the cup product of representing cocycles, which vanishes on the simplices of `U`
and of `V`, followed by the inverse of the small-cochain comparison
(`TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative`) on cohomology. -/
def directRelativeCup (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset U).directCohomology L p →ₗ[R]
      (TopPair.ofSubset V).directCohomology K q →ₗ[R]
        (TopPair.ofSubset (U ∪ V)).directCohomology N n :=
  have : QuasiIso (directCochainComplexToSmallRelative.{max v w, v, w} N U V) :=
    quasiIso_directCochainComplexToSmallRelative.{v, w, w} N hU hV
  (TauCeti.CochainComplex.moduleCatHomologyMap₂ (directRelativeCupCochain μ U V)
    (d_directRelativeCupCochain μ U V) p q n h).compr₂
      (inv (homologyMap (directCochainComplexToSmallRelative.{max v w, v, w} N U V) n)).hom

/-- The relative cup product is characterized by its image under the small-cochain comparison: the
class of the cup product of representing cocycles, as a cocycle vanishing on the simplices of `U`
and of `V`. -/
@[simp]
lemma homologyMap_directRelativeCup (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset U).directCohomology L p)
    (y : (TopPair.ofSubset V).directCohomology K q) :
    (homologyMap (directCochainComplexToSmallRelative.{max v w, v, w} N U V) n).hom
        (directRelativeCup μ hU hV p q n h x y) =
      TauCeti.CochainComplex.moduleCatHomologyMap₂ (directRelativeCupCochain μ U V)
        (d_directRelativeCupCochain μ U V) p q n h x y := by
  have : QuasiIso (directCochainComplexToSmallRelative.{max v w, v, w} N U V) :=
    quasiIso_directCochainComplexToSmallRelative.{v, w, w} N hU hV
  simp [directRelativeCup]

/-- **The relative cup product in absolute cohomology**: the image in `Hⁿ(X; N)` of the relative
cup product of `x ∈ Hᵖ(X, U; L)` and `y ∈ H^q(X, V; K)` is the cup product of the images of `x` in
`Hᵖ(X; L)` and of `y` in `H^q(X; K)`. -/
@[simp]
theorem directCohomologyπ_directRelativeCup (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset U).directCohomology L p)
    (y : (TopPair.ofSubset V).directCohomology K q) :
    ((TopPair.ofSubset (U ∪ V)).directCohomologyπ N n).hom
        (directRelativeCup μ hU hV p q n h x y) =
      cup μ p q n h (((TopPair.ofSubset U).directCohomologyπ L p).hom x)
        (((TopPair.ofSubset V).directCohomologyπ K q).hom y) := by
  -- The map to absolute cohomology factors through the small-cochain comparison.
  rw [TopPair.directCohomologyπ, ← directCochainComplexToSmallRelative_smallRelativeCochainComplexι,
    homologyMap_comp, ModuleCat.comp_apply, homologyMap_directRelativeCup,
    cup_eq_moduleCatHomologyMap₂]
  exact TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (smallRelativeCochainComplexι_f_directRelativeCupCochain μ U V) p q n h x y

/-- The cup product of a class of `Hᵖ(X; L)` coming from `Hᵖ(X, U; L)` and a class of `H^q(X; K)`
coming from `H^q(X, V; K)`, for subsets `U` and `V` open in `U ∪ V`, comes from `Hⁿ(X, U ∪ V; N)`:
it is the image of their relative cup product. -/
theorem cup_mem_range_directCohomologyπ (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) {p q n : ℕ} (h : p + q = n) {α : L.cohomology p}
    {β : K.cohomology q} (hα : α ∈ Set.range ((TopPair.ofSubset U).directCohomologyπ L p).hom)
    (hβ : β ∈ Set.range ((TopPair.ofSubset V).directCohomologyπ K q).hom) :
    cup μ p q n h α β ∈ Set.range ((TopPair.ofSubset (U ∪ V)).directCohomologyπ N n).hom := by
  obtain ⟨x, rfl⟩ := hα
  obtain ⟨y, rfl⟩ := hβ
  exact ⟨_, directCohomologyπ_directRelativeCup μ hU hV p q n h x y⟩

/-- **Classes vanishing on the two sets of an open cover have zero cup product.** If
`α ∈ Hᵖ(X; L)` restricts to `0` on an open set `U` and `β ∈ H^q(X; K)` restricts to `0` on an open
set `V`, with `U ∪ V = X`, then `α ⌣ β = 0`: by the long exact sequences of the pairs, `α` and `β`
come from `Hᵖ(X, U; L)` and `H^q(X, V; K)`, so `α ⌣ β` comes from `Hⁿ(X, U ∪ V; N) = Hⁿ(X, X; N)`,
whose image in `Hⁿ(X; N)` is `0`. -/
theorem cup_eq_zero_of_union_eq_univ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {p q n : ℕ} (h : p + q = n) {α : L.cohomology p} {β : K.cohomology q}
    (hα : (cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L p).hom α = 0)
    (hβ : (cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) K q).hom β = 0) :
    cup μ p q n h α β = 0 :=
  TopPair.eq_zero_of_mem_range_directCohomologyπ_ofSubset_univ hUV
    (cup_mem_range_directCohomologyπ μ (hU.preimage continuous_subtypeVal)
      (hV.preimage continuous_subtypeVal) h
      ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
        ((TopPair.ofSubset U).directCohomology_exact_space L p) hα)
      ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
        ((TopPair.ofSubset V).directCohomology_exact_space K q) hβ))

end Cup

end TauCeti.LocalCoefficientSystem
