/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Excision
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Cochains relative to a family of subsets, with values in a local system

Let `L` be a local coefficient system on a space `X` and `U` a family of subsets of `X`. The
cochains of `X` with values in `L` which restrict to zero on every member of `U` form a complex
`TauCeti.LocalCoefficientSystem.familyRelativeCochainComplex`. For two subsets it is the complex
`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`
(`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexIsoFamilyRelative`). It contains the
relative cochains of `(X, ⋃ᵢ Uᵢ)`, which vanish on all the singular simplices of the union, also
those lying in no single member
(`TauCeti.LocalCoefficientSystem.directCochainComplexToFamilyRelative`).

This inclusion is a quasi-isomorphism as soon as the family is excisive for twisted chains: if for
every point `x` of `X` the twisted chains subordinate to `U` include into those supported in
`⋃ᵢ Uᵢ` by a quasi-isomorphism, with coefficients in the system of path classes ending at `x`
(`TauCeti.LocalCoefficientSystem.pathClassSystem`), then the inclusion of relative cochains is a
quasi-isomorphism for every `L`
(`TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToFamilyRelative_of_quasiIso`). The
subsets need not be open, and nothing is assumed on the fibres of `L`.

The proof uses the small path-class chains `P(U)`
(`TauCeti.LocalCoefficientSystem.smallPathChainComplex`), a complex of projective functors on the
fundamental groupoid which is a degreewise retract of all path-class chains. The cochains of `X`
with values in `L` are the maps from all path-class chains to `L`, and those relative to `U` are the
maps vanishing on `P(U)`, so there is a short exact sequence

`0 ⟶ C*(X, U; L) ⟶ C*(X; L) ⟶ Hom(P(U), L) ⟶ 0`

of complexes of abelian groups. The sequence for the single subset `⋃ᵢ Uᵢ` maps to that for `U`. On
the third terms the map is `Hom(-, L)` of a quasi-isomorphism between complexes of projectives, so
it is a quasi-isomorphism, and then so is the map on the first terms.

## Main definitions and results

* `TauCeti.LocalCoefficientSystem.familyRelativeCochainComplex`: the cochains restricting to zero on
  every member of a family.
* `TauCeti.LocalCoefficientSystem.directCochainComplexToFamilyRelative`: the inclusion of the
  relative cochains of `(X, ⋃ᵢ Uᵢ)` into them.
* `TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexIsoFamilyRelative`: for two subsets,
  the cochains relative to the family are those vanishing on the simplices of each.
* `TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToFamilyRelative_of_quasiIso`: it is
  a quasi-isomorphism for families which are excisive for twisted chains.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2, relative cup
  products, and Section 3.H, local coefficients.
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 5, Section 6, the relative cup
  product of an excisive couple.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}}

section Complex

variable (L : LocalCoefficientSystem.{u, v, max v w} R X) {ι : Type*} (U : ι → Set X)

/-- The cochains of `X` with values in `L` restricting to zero on every member of the family `U`,
in degree `n`. -/
private def familyRelativeCochains (n : ℕ) : Submodule R (L.cochainComplex.X n) :=
  ⨅ i, LinearMap.ker
    ((cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n).hom

/-- A cochain is relative to the family `U` when it restricts to zero on every member. -/
private lemma mem_familyRelativeCochains_iff {n : ℕ} {c : L.cochainComplex.X n} :
    c ∈ familyRelativeCochains L U n ↔
      ∀ i, (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n c =
        0 := by
  simp only [familyRelativeCochains, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The differential preserves the cochains relative to a family. -/
private lemma d_mem_familyRelativeCochains {n : ℕ} (m : ℕ) {c : L.cochainComplex.X n}
    (hc : c ∈ familyRelativeCochains L U n) :
    L.cochainComplex.d n m c ∈ familyRelativeCochains L U m := by
  rw [mem_familyRelativeCochains_iff] at hc ⊢
  intro i
  rw [← HomologicalComplex.Hom.comm_apply, hc i, map_zero]

/-- **The cochains of `X` relative to a family of subsets**, with values in `L`: the cochains
restricting to zero on every member of `U`, that is vanishing on every singular simplex lying in a
member. -/
def familyRelativeCochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ where
  X n := ModuleCat.of R (familyRelativeCochains L U n)
  d n m := ModuleCat.ofHom <| (L.cochainComplex.d n m).hom.restrict
    fun _ hc ↦ d_mem_familyRelativeCochains L U m hc
  shape n m h := ModuleCat.hom_ext <| LinearMap.ext fun c ↦ Subtype.ext <|
    congrArg (fun f ↦ f.hom c.val) (L.cochainComplex.shape n m h)
  d_comp_d' n m k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun c ↦ Subtype.ext <|
    L.cochainComplex.d_comp_d_apply n m k c.val

/-- The inclusion of the cochains relative to a family into the cochains of `X`. -/
def familyRelativeCochainComplexι : familyRelativeCochainComplex L U ⟶ L.cochainComplex where
  f n := ModuleCat.ofHom (familyRelativeCochains L U n).subtype

/-- The inclusion of the cochains relative to a family into the cochains of `X` is injective in
every degree. -/
lemma familyRelativeCochainComplexι_f_injective (n : ℕ) :
    Function.Injective ((familyRelativeCochainComplexι L U).f n) :=
  Subtype.val_injective

instance mono_familyRelativeCochainComplexι : Mono (familyRelativeCochainComplexι L U) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    (ModuleCat.mono_iff_injective _).2 (familyRelativeCochainComplexι_f_injective L U n)

/-- A cochain of `X` with values in `L` comes from a cochain relative to the family `U` exactly when
it restricts to zero on every member. -/
theorem exists_familyRelativeCochainComplexι_f_apply_eq_iff (n : ℕ) (c : L.cochainComplex.X n) :
    (∃ c', (familyRelativeCochainComplexι L U).f n c' = c) ↔
      ∀ i, (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n c =
        0 := by
  rw [← mem_familyRelativeCochains_iff]
  exact ⟨fun ⟨c', hc'⟩ ↦ hc' ▸ c'.property, fun hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩

variable {L U} in
/-- A morphism into the cochains of `X` whose restriction to every member of `U` is zero lifts to
the cochains relative to `U`. -/
def familyRelativeCochainComplexLift {C : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (f : C ⟶ L.cochainComplex)
    (hf : ∀ i, f ≫ cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L = 0) :
    C ⟶ familyRelativeCochainComplex L U where
  f n := ModuleCat.ofHom <| (f.f n).hom.codRestrict _ fun x ↦
    (mem_familyRelativeCochains_iff L U).2 fun i ↦ by
      rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, hf i]
      simp
  comm' n m _ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
    HomologicalComplex.Hom.comm_apply f n m x

variable {L U} in
/-- The lift to the cochains relative to `U`, read in the cochains of `X`, is the original
morphism. -/
@[reassoc (attr := simp)]
lemma familyRelativeCochainComplexLift_ι {C : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (f : C ⟶ L.cochainComplex)
    (hf : ∀ i, f ≫ cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L = 0) :
    familyRelativeCochainComplexLift f hf ≫ familyRelativeCochainComplexι L U = f := (rfl)

/-- The relative cochains of `(X, ⋃ᵢ Uᵢ)` restrict to zero on every `Uᵢ`. -/
lemma directCochainComplexι_comp_cochainComplexPullback_of_iUnion (i : ι) :
    (TopPair.ofSubset (⋃ i, U i)).directCochainComplexι L ≫
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L = 0 := by
  rw [← cochainComplexPullback_comp_subsetCochainComplexPullback L (Set.subset_iUnion U i)]
  exact (TopPair.directCochainComplexι_comp_cochainComplexPullback_assoc
    (TopPair.ofSubset (⋃ i, U i)) L _).trans zero_comp

/-- **The inclusion of the relative cochains of `(X, ⋃ᵢ Uᵢ)`** into the cochains relative to the
family `U`. -/
def directCochainComplexToFamilyRelative :
    (TopPair.ofSubset (⋃ i, U i)).directCochainComplex L ⟶ familyRelativeCochainComplex L U :=
  familyRelativeCochainComplexLift _
    (directCochainComplexι_comp_cochainComplexPullback_of_iUnion L U)

/-- In the cochains of `X`, the inclusion of the relative cochains of `(X, ⋃ᵢ Uᵢ)` into the cochains
relative to the family `U` is the identity. -/
@[reassoc (attr := simp)]
lemma directCochainComplexToFamilyRelative_ι :
    directCochainComplexToFamilyRelative L U ≫ familyRelativeCochainComplexι L U =
      (TopPair.ofSubset (⋃ i, U i)).directCochainComplexι L :=
  familyRelativeCochainComplexLift_ι _ _

end Complex

section Pair

variable (L : LocalCoefficientSystem.{u, v, max v w} R X) (U : Bool → Set X)

/-- The cochains vanishing on the simplices of `U false` and of `U true` restrict to zero on each
member of `U`. -/
private lemma smallRelativeCochainComplexι_comp_cochainComplexPullback (b : Bool) :
    smallRelativeCochainComplexι.{u, v, w} L (U false) (U true) ≫
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U b))) L = 0 := by
  ext n c : 3
  have h := (exists_smallRelativeCochainComplexι_f_apply_eq_iff.{u, v, w} L (U false) (U true) n
    _).1 ⟨c, rfl⟩
  cases b
  exacts [h.1, h.2]

/-- For a family `U` of two subsets, the cochains vanishing on the simplices of `U false` and of
`U true` are the cochains relative to `U`. -/
def smallRelativeCochainComplexIsoFamilyRelative :
    smallRelativeCochainComplex.{u, v, w} L (U false) (U true) ≅
      familyRelativeCochainComplex.{u, v, w} L U where
  hom := familyRelativeCochainComplexLift _
    (smallRelativeCochainComplexι_comp_cochainComplexPullback.{u, v, w} L U)
  inv := smallRelativeCochainComplexLift (familyRelativeCochainComplexι.{u, v, w} L U) <| by
    ext n c : 3
    have h := (exists_familyRelativeCochainComplexι_f_apply_eq_iff.{u, v, w} L U n _).1 ⟨c, rfl⟩
    obtain ⟨c', hc'⟩ := (exists_smallRelativeCochainComplexι_f_apply_eq_iff.{u, v, w} L (U false)
      (U true) n _).2 ⟨h false, h true⟩
    rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, ← hc',
      ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
      smallRelativeCochainComplexι_unionCochainComplexToSmall]
    simp
  hom_inv_id := by simp [← cancel_mono (smallRelativeCochainComplexι L (U false) (U true))]
  inv_hom_id := by simp [← cancel_mono (familyRelativeCochainComplexι L U)]

/-- The comparison for two subsets is the identity of the underlying cochains of `X`. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexIsoFamilyRelative_hom_ι :
    (smallRelativeCochainComplexIsoFamilyRelative.{u, v, w} L U).hom ≫
        familyRelativeCochainComplexι.{u, v, w} L U =
      smallRelativeCochainComplexι.{u, v, w} L (U false) (U true) :=
  familyRelativeCochainComplexLift_ι _
    (smallRelativeCochainComplexι_comp_cochainComplexPullback.{u, v, w} L U)

/-- For two subsets, the relative cochains of the union compare by a quasi-isomorphism with the
cochains vanishing on the simplices of each exactly when they do so with the cochains relative to
the family. -/
lemma quasiIso_directCochainComplexToSmallRelative_iff_family :
    QuasiIso (directCochainComplexToSmallRelative.{u, v, w} L (U false) (U true)) ↔
      QuasiIso (directCochainComplexToFamilyRelative.{u, v, w} L U) := by
  have key {S : Set X} (hS : ⋃ i, U i = S)
      (f : (TopPair.ofSubset S).directCochainComplex.{u, v, w} L ⟶
        smallRelativeCochainComplex.{u, v, w} L (U false) (U true))
      (hf : f ≫ smallRelativeCochainComplexι L _ _ =
        (TopPair.ofSubset S).directCochainComplexι.{u, v, w} L) :
      QuasiIso f ↔ QuasiIso (directCochainComplexToFamilyRelative.{u, v, w} L U) := by
    subst hS
    have h : f ≫ (smallRelativeCochainComplexIsoFamilyRelative.{u, v, w} L U).hom =
        directCochainComplexToFamilyRelative L U := by
      simp [← cancel_mono (familyRelativeCochainComplexι L U), hf]
    rw [← h, quasiIso_iff_comp_right]
  exact key (by ext; simp) _ (by simp)

end Pair

section QuasiIso

variable (L : LocalCoefficientSystem.{u, v, max u v w} R X) {ι : Type*} (U : ι → Set X)

/-- A map out of the path-class chains is zero exactly when its cochain is. -/
private lemma pathChainHomCochain_eq_zero_iff {Y : TopCat.{v}}
    (F : FundamentalGroupoid Y ⥤ FundamentalGroupoid X) {n : ℕ}
    (φ : (pathChainComplex.{u, v, w} (R := R) F).X n ⟶ L) :
    pathChainHomCochain F L φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ pathChainComplex_X_hom_ext fun σ ↦ ?_, ?_⟩
  · rw [← cochainComplexEval_pathChainHomCochain, h]
    simp
  · rintro rfl
    refine cochainComplex_ext _ fun σ ↦ ?_
    rw [cochainComplexEval_pathChainHomCochain]
    simp

/-- The restriction `C*(X; L) ⟶ Hom(P(U), L)` of the cochains of `X`, read as maps out of the
path-class chains, to the path-class chains subordinate to `U`. -/
private def cochainsToSmallPathChainHom :
    (forgetCochains R).obj L.cochainComplex ⟶
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).obj
        (Opposite.op (smallPathChainComplex.{u, v, w} (R := R) U)) :=
  (pathChainHomIsoX.{u, v, w} L).inv ≫
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map (smallPathChainι.{u, v, w} U).op

/-- A cochain of `X` restricts to zero on the path-class chains subordinate to `U` exactly when it
restricts to zero on every member of `U`. -/
private lemma cochainsToSmallPathChainHom_f_eq_zero_iff {n : ℕ} (c : L.cochainComplex.X n) :
    (cochainsToSmallPathChainHom.{u, v, w} L U).f n c = 0 ↔
      ∀ i, (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n c =
        0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X))).X n ⟶ L,
    φ = (pathChainHomIsoX.{u, v, w} L).inv.f n c := ⟨_, rfl⟩
  have hc : pathChainHomCochain (𝟭 _) L φ = c := by
    rw [hφ, ← pathChainHomIsoX_hom_f_apply]
    exact congrArg (fun f ↦ f.f n c) (pathChainHomIsoX.{u, v, w} L).inv_hom_id
  have hr : (cochainsToSmallPathChainHom.{u, v, w} L U).f n c = 0 ↔
      (smallPathChainι U).f n ≫ φ = 0 := by
    rw [hφ]
    -- `Hom(-, L)` takes the inclusion of the small path-class chains to precomposition with it.
    exact iff_of_eq (congrArg (· = 0)
      (TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply ℤ L (smallPathChainι U).op n _))
  have hi (i : ι) : (subspaceSmallPathChainMap U i).f n ≫ (smallPathChainι U).f n ≫ φ = 0 ↔
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n c = 0 := by
    rw [← hc, ← pathChainHomCochain_smallPathChainι_subspaceSmallPathChainMap]
    exact (pathChainHomCochain_eq_zero_iff L _ _).symm
  simp only [hr, ← hi]
  exact ⟨fun h i ↦ by rw [h, comp_zero], smallPathChainComplex_X_hom_eq_zero_of_subspace⟩

/-- Restriction to the path-class chains subordinate to `U` is surjective, since these are a
degreewise retract of all path-class chains. -/
private lemma epi_cochainsToSmallPathChainHom :
    Epi (cochainsToSmallPathChainHom.{u, v, w} L U) := by
  have : Epi ((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map
      (smallPathChainι.{u, v, w} (R := R) U).op) :=
    HomologicalComplex.epi_of_epi_f _ fun n ↦ (ModuleCat.epi_iff_surjective _).2 fun ψ ↦
      ⟨smallPathChainRetraction U n ≫ ψ,
        smallPathChainι_f_comp_smallPathChainRetraction_assoc U n ψ⟩
  exact epi_comp' inferInstance this

variable {L U} in
/-- A complex `K` of cochains of `X` consisting of those restricting to zero on every member of `U`
gives a short exact sequence `0 ⟶ K ⟶ C*(X; L) ⟶ Hom(P(U), L) ⟶ 0`. -/
private lemma shortExact_cochainsToSmallPathChainHom
    {K : CochainComplex (ModuleCat.{max u v w} R) ℕ}
    (g : K ⟶ L.cochainComplex) (hg : ∀ n, Function.Injective (g.f n))
    (hK : ∀ n c, (∃ c', g.f n c' = c) ↔
      ∀ i, (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n c = 0) :
    ∃ h, (ShortComplex.mk ((forgetCochains R).map g)
      (cochainsToSmallPathChainHom.{u, v, w} L U) h).ShortExact := by
  refine ⟨?_, ?_⟩
  · refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    exact (cochainsToSmallPathChainHom_f_eq_zero_iff L U _).2 ((hK n _).1 ⟨c, rfl⟩)
  · have := epi_cochainsToSmallPathChainHom.{u, v, w} L U
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
    exact {
      exact := (ShortComplex.moduleCat_exact_iff _).2 fun c hc ↦
        (hK n c).2 ((cochainsToSmallPathChainHom_f_eq_zero_iff L U c).1 hc)
      mono_f := (ModuleCat.mono_iff_injective _).2 (hg n)
      epi_g := inferInstanceAs (Epi ((cochainsToSmallPathChainHom.{u, v, w} L U).f n)) }

/-- **Excisive families compute relative cohomology with local coefficients.** Let `U` be a family
of subsets of `X` such that, for every point `x`, the twisted chains subordinate to `U` include into
those supported in `⋃ᵢ Uᵢ` by a quasi-isomorphism, with coefficients in the system of path classes
ending at `x`. Then for every local system `L`, the inclusion of the relative cochains of
`(X, ⋃ᵢ Uᵢ)` with values in `L` into the cochains restricting to zero on every `Uᵢ` is a
quasi-isomorphism. -/
theorem quasiIso_directCochainComplexToFamilyRelative_of_quasiIso
    (h : ∀ x, QuasiIso (smallTwistedChainComplexInclusion (V := fun _ : Unit ↦ ⋃ i, U i)
      fun n ↦ smallTwistedChains_mono.{u, v, max u w}
        ((pathClassSystem.{u, v, w} (R := R)).obj x) U _ (fun _ ↦ ()) (Set.subset_iUnion U) n)) :
    QuasiIso (directCochainComplexToFamilyRelative.{u, v, max u w} L U) := by
  let r : smallPathChainComplex.{u, v, w} (R := R) U ⟶
      smallPathChainComplex.{u, v, w} (R := R) fun _ : Unit ↦ ⋃ i, U i :=
    smallPathChainInclusion fun x n ↦ smallTwistedChains_mono.{u, v, max u w}
      ((pathClassSystem.{u, v, w} (R := R)).obj x) U _ (fun _ ↦ ()) (Set.subset_iUnion U) n
  have hr : QuasiIso r := (quasiIso_smallPathChainInclusion_iff _).2 h
  have hr' := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective r ℤ L
  obtain ⟨w₁, h₁⟩ := shortExact_cochainsToSmallPathChainHom (U := fun _ : Unit ↦ ⋃ i, U i)
    ((TopPair.ofSubset (⋃ i, U i)).directCochainComplexι.{u, v, max u w} L)
    ((TopPair.ofSubset (⋃ i, U i)).directCochainComplexι_f_injective.{u, v, max u w} L) fun n c ↦ by
      rw [TopPair.exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback.{
        u, v, max u w}]
      exact (forall_const Unit).symm
  obtain ⟨w₂, h₂⟩ := shortExact_cochainsToSmallPathChainHom (U := U)
    (familyRelativeCochainComplexι.{u, v, max u w} L U)
    (familyRelativeCochainComplexι_f_injective.{u, v, max u w} L U)
    (exists_familyRelativeCochainComplexι_f_apply_eq_iff.{u, v, max u w} L U)
  let φ : ShortComplex.mk _ _ w₁ ⟶ ShortComplex.mk _ _ w₂ :=
    { τ₁ := (forgetCochains R).map (directCochainComplexToFamilyRelative.{u, v, max u w} L U)
      τ₂ := 𝟙 _
      τ₃ := (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map r.op
      comm₁₂ := by
        dsimp only
        rw [← Functor.map_comp, directCochainComplexToFamilyRelative_ι, Category.comp_id]
      comm₂₃ := by
        dsimp only [cochainsToSmallPathChainHom]
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp, ← op_comp,
          smallPathChainInclusion_smallPathChainι] }
  have key : QuasiIso φ.τ₁ := HomologicalComplex.HomologySequence.quasiIso_τ₁ φ h₁ h₂
    (inferInstanceAs (QuasiIso (𝟙 _))) hr'
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (algebraMap ℤ R))).1 key

end QuasiIso

end TauCeti.LocalCoefficientSystem
