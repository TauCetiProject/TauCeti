/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Basic

/-!
# Relative Alexander–Spanier cohomology and the exact sequence of a pair

Let `A` be a subspace of a topological space `X`. Restriction of functions from `X^{n+1}` to
`A^{n+1}` is the cochain map `C^*(X; M) ⟶ C^*(A; M)` induced by the inclusion
(`TauCeti.AlexanderSpanier.restriction`). It is surjective in every degree, since every function on
`A^{n+1}` extends by zero to `X^{n+1}`. Its kernel is the **relative Alexander–Spanier cochain
complex** `C^*(X, A; M)` (`TauCeti.AlexanderSpanier.relativeCochainComplex`): in degree `n` it
consists of the classes of the functions `φ : X^{n+1} → M` whose restriction to `A^{n+1}` is
locally zero on `A` (`TauCeti.AlexanderSpanier.mem_range_relativeCochainComplexι_f_iff`). When
`A` is closed, every relative cochain is the class of a function vanishing on all tuples of points
of `A`
(`TauCeti.AlexanderSpanier.exists_relativeCochainComplexι_f_eq_cochainClass_of_isClosed`). Its
cohomology is the **relative Alexander–Spanier cohomology** `H^n(X, A; M)`
(`TauCeti.AlexanderSpanier.relativeCohomology`).

The short exact sequence `0 ⟶ C^*(X, A; M) ⟶ C^*(X; M) ⟶ C^*(A; M) ⟶ 0`
(`TauCeti.AlexanderSpanier.shortExact_shortComplex`) gives the connecting morphism
`H^n(A; M) ⟶ H^{n+1}(X, A; M)` (`TauCeti.AlexanderSpanier.connectingHom`), computed on
cocycles by the coboundary of a lift (`TauCeti.AlexanderSpanier.connectingHom_homologyπ`), and the
**long exact sequence of the pair**

`⋯ ⟶ H^n(X, A; M) ⟶ H^n(X; M) ⟶ H^n(A; M) ⟶ H^{n+1}(X, A; M) ⟶ ⋯`,

exact at each of its three kinds of terms
(`TauCeti.AlexanderSpanier.exact_cohomologyMap_subtypeVal`,
`TauCeti.AlexanderSpanier.exact_connectingHom` and
`TauCeti.AlexanderSpanier.exact_relativeCohomologyMap`).
In particular a class which restricts to zero on `A` is represented by a function which is locally
zero on `A` (`TauCeti.AlexanderSpanier.exists_isLocallyZero_restrict_of_cohomologyMap_eq_zero`).
In degree zero the sequence starts with the injective map `H⁰(X, A; M) ⟶ H⁰(X; M)`
(`TauCeti.AlexanderSpanier.relativeCohomologyMap_zero_injective`), and over the empty subspace the
relative cochains are all cochains
(`TauCeti.AlexanderSpanier.isIso_relativeCochainComplexι_empty`), while over the whole space there
are none, so the cohomology of the pair `(X, X)` vanishes
(`TauCeti.AlexanderSpanier.subsingleton_relativeCohomology_univ`).

A **map of pairs** `f : (Y, B) → (X, A)`, a continuous map `f : Y → X` sending `B` into `A`, pulls
relative cochains back to relative cochains
(`TauCeti.AlexanderSpanier.relativeCochainComplexMap`), compatibly with the pullback of absolute
cochains along `f`
(`TauCeti.AlexanderSpanier.relativeCochainComplexMap_comp_relativeCochainComplexι`, elementwise
`TauCeti.AlexanderSpanier.relativeCochainComplexι_f_relativeCochainComplexMap_f_apply`) and
functorially in `f`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Section 6.4.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w u v

namespace TauCeti.AlexanderSpanier

variable (R : Type w) [Ring R] {X : Type u} [TopologicalSpace X] (M : Type v) [AddCommGroup M]
  [Module R M] (A : Set X)

/-- The **restriction** `C^*(X; M) ⟶ C^*(A; M)` of Alexander–Spanier cochains to a subspace `A`:
the pullback along the inclusion `A → X`. -/
abbrev restriction : cochainComplex R X M ⟶ cochainComplex R A M :=
  cochainComplexMap R M (ContinuousMap.subtypeVal A)

variable {R M A} in
/-- Restriction sends the class of `φ` to the class of its restriction to `A^{n+1}`. -/
lemma restriction_f_cochainClass (n : ℕ) (φ : (Fin (n + 1) → X) → M) :
    ((restriction R M A).f n).hom (cochainClass R X M n φ) =
      cochainClass R A M n fun y ↦ φ (Subtype.val ∘ y) :=
  cochainComplexMap_f_cochainClass _ n φ

/-- Restriction of Alexander–Spanier cochains to a subspace is surjective in every degree: a
function on `A^{n+1}` extends by zero to `X^{n+1}`. -/
lemma restriction_f_surjective (n : ℕ) : Function.Surjective ((restriction R M A).f n).hom := by
  classical
  intro c
  obtain ⟨φ, rfl⟩ := cochainClass_surjective n c
  refine ⟨cochainClass R X M n fun y ↦ if h : ∀ i, y i ∈ A then φ fun i ↦ ⟨y i, h i⟩ else 0, ?_⟩
  rw [restriction_f_cochainClass]
  congr 1
  funext y
  simp

instance : Epi (restriction R M A) :=
  HomologicalComplex.epi_of_epi_f _ fun n ↦
    (ModuleCat.epi_iff_surjective _).2 (restriction_f_surjective R M A n)

/-- The **relative Alexander–Spanier cochain complex** `C^*(X, A; M)`: the kernel of the
restriction `C^*(X; M) ⟶ C^*(A; M)`. -/
def relativeCochainComplex : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  kernel (restriction R M A)

/-- The inclusion `C^*(X, A; M) ⟶ C^*(X; M)` of the relative cochains. -/
def relativeCochainComplexι : relativeCochainComplex R M A ⟶ cochainComplex R X M :=
  kernel.ι (restriction R M A)

instance : Mono (relativeCochainComplexι R M A) :=
  inferInstanceAs (Mono (kernel.ι _))

@[reassoc (attr := simp)]
lemma relativeCochainComplexι_comp_restriction :
    relativeCochainComplexι R M A ≫ restriction R M A = 0 :=
  kernel.condition _

/-- Elementwise form of `relativeCochainComplexι_comp_restriction`: a relative cochain, viewed as
an absolute cochain, restricts to zero on `A`. -/
@[simp]
lemma restriction_f_relativeCochainComplexι_f_apply (n : ℕ)
    (c : (relativeCochainComplex R M A).X n) :
    ((restriction R M A).f n).hom (((relativeCochainComplexι R M A).f n).hom c) = 0 := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    relativeCochainComplexι_comp_restriction]
  simp

/-- The short complex of cochain complexes `C^*(X, A; M) ⟶ C^*(X; M) ⟶ C^*(A; M)`. -/
abbrev shortComplex : ShortComplex (CochainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk _ _ (relativeCochainComplexι_comp_restriction R M A)

/-- The sequence `0 ⟶ C^*(X, A; M) ⟶ C^*(X; M) ⟶ C^*(A; M) ⟶ 0` is short exact. -/
lemma shortExact_shortComplex : (shortComplex R M A).ShortExact :=
  .mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) inferInstance inferInstance

/-- In each degree, the relative cochains are exactly the cochains whose restriction to `A`
vanishes. -/
lemma range_relativeCochainComplexι_f (n : ℕ) :
    LinearMap.range ((relativeCochainComplexι R M A).f n).hom =
      LinearMap.ker ((restriction R M A).f n).hom := by
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (shortExact_shortComplex R M A) n
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 h.exact)

variable {R M A} in
/-- The class of `φ : X^{n+1} → M` is a relative cochain exactly when the restriction of `φ` to
`A^{n+1}` is locally zero on `A`. -/
lemma mem_range_relativeCochainComplexι_f_iff {n : ℕ} {φ : (Fin (n + 1) → X) → M} :
    cochainClass R X M n φ ∈ LinearMap.range ((relativeCochainComplexι R M A).f n).hom ↔
      IsLocallyZero fun y : Fin (n + 1) → A ↦ φ (Subtype.val ∘ y) := by
  rw [range_relativeCochainComplexι_f, LinearMap.mem_ker, restriction_f_cochainClass,
    cochainClass_eq_zero_iff]

variable {R M A} in
/-- For a closed subspace `A`, every relative cochain of `(X, A)` is the class of a function that
vanishes on all tuples of points of `A`. -/
lemma exists_relativeCochainComplexι_f_eq_cochainClass_of_isClosed (hA : IsClosed A) {n : ℕ}
    (c : (relativeCochainComplex R M A).X n) :
    ∃ φ : (Fin (n + 1) → X) → M,
      ((relativeCochainComplexι R M A).f n).hom c = cochainClass R X M n φ ∧
        ∀ x : Fin (n + 1) → X, (∀ i, x i ∈ A) → φ x = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := cochainClass_surjective (R := R) (M := M) n
    (((relativeCochainComplexι R M A).f n).hom c)
  have hloc : IsLocallyZero fun y : Fin (n + 1) → A ↦ φ (Subtype.val ∘ y) :=
    mem_range_relativeCochainComplexι_f_iff.1 (hφ ▸ LinearMap.mem_range_self _ c)
  refine ⟨fun x ↦ if ∀ i, x i ∈ A then 0 else φ x, ?_,
    fun x hx ↦ ite_eq_left_iff.2 fun h ↦ (h hx).elim⟩
  rw [← hφ, cochainClass_eq_cochainClass_iff]
  -- The difference is `φ` on tuples of points of `A` and zero elsewhere. Near a point of `A` it
  -- vanishes because `φ` is locally zero on `A`, and off `A` because `A` is closed.
  refine isLocallyZero_iff.2 fun y ↦ ?_
  by_cases hy : y ∈ A
  · obtain ⟨U, hU, hφU⟩ := isLocallyZero_iff.1 hloc ⟨y, hy⟩
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype A ⟨y, hy⟩ U).1 hU
    refine ⟨V, hV, fun x hx ↦ ?_⟩
    by_cases hxA : ∀ i, x i ∈ A
    · simpa [hxA, Function.comp_def] using hφU (fun i ↦ ⟨x i, hxA i⟩) fun i ↦ hVU (hx i)
    · simp [hxA]
  · refine ⟨Aᶜ, hA.isOpen_compl.mem_nhds hy, fun x hx ↦ ?_⟩
    simp [show ¬∀ i, x i ∈ A from fun h ↦ hx 0 (h 0)]

/-- The relative cochain inclusion is injective in every degree. -/
lemma relativeCochainComplexι_f_injective (n : ℕ) :
    Function.Injective ((relativeCochainComplexι R M A).f n).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- **Relative Alexander–Spanier cohomology** `H^n(X, A; M)`. -/
abbrev relativeCohomology (n : ℕ) : ModuleCat.{max u v} R :=
  (relativeCochainComplex R M A).homology n

/-- The map `H^n(X, A; M) ⟶ H^n(X; M)` induced by the inclusion of relative cochains. -/
abbrev relativeCohomologyMap (n : ℕ) : relativeCohomology R M A n ⟶ cohomology R X M n :=
  HomologicalComplex.homologyMap (relativeCochainComplexι R M A) n

/-- The **connecting morphism** `H^n(A; M) ⟶ H^{n+1}(X, A; M)` of the pair `(X, A)`. -/
def connectingHom (n : ℕ) : cohomology R A M n ⟶ relativeCohomology R M A (n + 1) :=
  (shortExact_shortComplex R M A).δ n (n + 1) (by simp)

/-- Restricting to `A` and then applying the connecting morphism is zero. -/
@[reassoc (attr := simp)]
lemma cohomologyMap_subtypeVal_comp_connectingHom (n : ℕ) :
    cohomologyMap R M (ContinuousMap.subtypeVal A) n ≫ connectingHom R M A n = 0 :=
  (shortExact_shortComplex R M A).comp_δ n (n + 1) (by simp)

/-- The map to `H^n(X; M)` followed by restriction to `A` is zero. -/
@[reassoc (attr := simp)]
lemma relativeCohomologyMap_comp_cohomologyMap_subtypeVal (n : ℕ) :
    relativeCohomologyMap R M A n ≫ cohomologyMap R M (ContinuousMap.subtypeVal A) n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, relativeCochainComplexι_comp_restriction,
    HomologicalComplex.homologyMap_zero]

/-- Elementwise form of `relativeCohomologyMap_comp_cohomologyMap_subtypeVal`: the image in
`H^n(X; M)` of a relative class restricts to zero on `A`. -/
@[simp]
lemma cohomologyMap_subtypeVal_relativeCohomologyMap_apply_eq_zero {n : ℕ}
    (b : relativeCohomology R M A n) :
    (cohomologyMap R M (ContinuousMap.subtypeVal A) n).hom
      ((relativeCohomologyMap R M A n).hom b) = 0 := by
  rw [← ConcreteCategory.comp_apply, relativeCohomologyMap_comp_cohomologyMap_subtypeVal]
  simp

/-- The connecting morphism followed by the map to `H^{n+1}(X; M)` is zero. -/
@[reassoc (attr := simp)]
lemma connectingHom_comp_relativeCohomologyMap (n : ℕ) :
    connectingHom R M A n ≫ relativeCohomologyMap R M A (n + 1) = 0 :=
  (shortExact_shortComplex R M A).δ_comp n (n + 1) (by simp)

variable {R M A} in
/-- The **connecting morphism on cocycles**. Let `z` be an `n`-cocycle on `A`, `x` an `n`-cochain on
`X` restricting to `z` (for instance an extension by zero, see `restriction_f_surjective`), and `z'`
a relative `(n + 1)`-cocycle whose image in `C^{n+1}(X; M)` is the coboundary of `x`. Then the
connecting morphism sends the class of `z` to the class of `z'`. -/
lemma connectingHom_homologyπ {n : ℕ} (z : (cochainComplex R A M).cycles n)
    (x : (cochainComplex R X M).X n)
    (hx : ((restriction R M A).f n).hom x = ((cochainComplex R A M).iCycles n).hom z)
    (z' : (relativeCochainComplex R M A).cycles (n + 1))
    (hz' : ((relativeCochainComplexι R M A).f (n + 1)).hom
        (((relativeCochainComplex R M A).iCycles (n + 1)).hom z') =
      ((cochainComplex R X M).d n (n + 1)).hom x) :
    (connectingHom R M A n).hom (((cochainComplex R A M).homologyπ n).hom z) =
      ((relativeCochainComplex R M A).homologyπ (n + 1)).hom z' :=
  (shortExact_shortComplex R M A).moduleCat_δ_homologyπ n (n + 1) (by simp) z x hx z' hz'

/-- **Exactness at `H^n(X; M)`** of the long exact sequence of the pair: the kernel of restriction
to `A` is the image of the relative cohomology. -/
theorem exact_cohomologyMap_subtypeVal (n : ℕ) :
    (ShortComplex.mk (relativeCohomologyMap R M A n)
      (cohomologyMap R M (ContinuousMap.subtypeVal A) n)
      (relativeCohomologyMap_comp_cohomologyMap_subtypeVal R M A n)).Exact :=
  (shortExact_shortComplex R M A).homology_exact₂ n

variable {R M A} in
/-- **Representatives vanishing on a subspace.** A class of `H^n(X; M)` which restricts to zero on
`A` is the class of a cocycle represented by a function which is locally zero on `A`: by exactness
of the sequence of the pair, it is the image of a relative class. -/
theorem exists_isLocallyZero_restrict_of_cohomologyMap_eq_zero {n : ℕ} (c : cohomology R X M n)
    (hc : (cohomologyMap R M (ContinuousMap.subtypeVal A) n).hom c = 0) :
    ∃ (z : (cochainComplex R X M).cycles n) (φ : (Fin (n + 1) → X) → M),
      ((cochainComplex R X M).homologyπ n).hom z = c ∧
        ((cochainComplex R X M).iCycles n).hom z = cochainClass R X M n φ ∧
          IsLocallyZero fun y : Fin (n + 1) → A ↦ φ (Subtype.val ∘ y) := by
  obtain ⟨r, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (exact_cohomologyMap_subtypeVal R M A n) c hc
  obtain ⟨z', rfl⟩ := (relativeCochainComplex R M A).moduleCat_homologyπ_surjective n r
  obtain ⟨φ, hφ⟩ := cochainClass_surjective (R := R) n (((cochainComplex R X M).iCycles n).hom
    ((HomologicalComplex.cyclesMap (relativeCochainComplexι R M A) n).hom z'))
  refine ⟨_, φ, (HomologicalComplex.moduleCat_homologyMap_homologyπ _ n z').symm, hφ.symm, ?_⟩
  rw [← mem_range_relativeCochainComplexι_f_iff (R := R), hφ,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  exact LinearMap.mem_range_self _ _

/-- **Exactness at `H^n(A; M)`** of the long exact sequence of the pair: the kernel of the
connecting morphism is the image of restriction from `X`. -/
theorem exact_connectingHom (n : ℕ) :
    (ShortComplex.mk (cohomologyMap R M (ContinuousMap.subtypeVal A) n) (connectingHom R M A n)
      (cohomologyMap_subtypeVal_comp_connectingHom R M A n)).Exact :=
  (shortExact_shortComplex R M A).homology_exact₃ n (n + 1) (by simp)

/-- **Exactness at `H^{n+1}(X, A; M)`** of the long exact sequence of the pair: the kernel of the
map to `H^{n+1}(X; M)` is the image of the connecting morphism. -/
theorem exact_relativeCohomologyMap (n : ℕ) :
    (ShortComplex.mk (connectingHom R M A n) (relativeCohomologyMap R M A (n + 1))
      (connectingHom_comp_relativeCohomologyMap R M A n)).Exact :=
  (shortExact_shortComplex R M A).homology_exact₁ n (n + 1) (by simp)

/-- **Exactness at `H⁰(X, A; M)`**: the map `H⁰(X, A; M) ⟶ H⁰(X; M)` is injective, i.e. the long
exact sequence of the pair starts with `0 → H⁰(X, A; M)`. -/
theorem relativeCohomologyMap_zero_injective :
    Function.Injective (relativeCohomologyMap R M A 0).hom := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨z, rfl⟩ := (relativeCochainComplex R M A).moduleCat_homologyπ_surjective 0 c
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ] at hc
  have hz := (cochainComplex R X M).moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) _ hc
  rw [← (cochainComplex R X M).moduleCat_iCycles_injective 0 |>.eq_iff, map_zero,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hz
  have hz' : z = 0 := (relativeCochainComplex R M A).moduleCat_iCycles_injective 0 <| by
    rw [map_zero]
    exact relativeCochainComplexι_f_injective R M A 0 (by rw [hz, map_zero])
  rw [hz', map_zero]

/-- Over the empty subspace, the relative cochain inclusion `C^*(X, ∅; M) ⟶ C^*(X; M)` is an
isomorphism: there are no tuples of points of `∅`, so every cochain restricts to zero on it. -/
instance isIso_relativeCochainComplexι_empty : IsIso (relativeCochainComplexι R M (∅ : Set X)) := by
  have (n : ℕ) : IsIso ((relativeCochainComplexι R M (∅ : Set X)).f n) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨relativeCochainComplexι_f_injective R M _ n,
      fun c ↦ ?_⟩
    rw [← LinearMap.mem_range, range_relativeCochainComplexι_f, LinearMap.mem_ker]
    obtain ⟨φ, hφ⟩ := cochainClass_surjective (R := R) (M := M) n
      (((restriction R M (∅ : Set X)).f n).hom c)
    rw [← hφ, show φ = 0 from funext fun y ↦ ((y 0).property : _ ∈ (∅ : Set X)).elim, map_zero]
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Over the whole space there are no nonzero relative cochains: `C^n(X, X; M) = 0`. -/
lemma subsingleton_relativeCochainComplex_X_univ (n : ℕ) :
    Subsingleton ((relativeCochainComplex R M (Set.univ : Set X)).X n) := by
  have h (c : (relativeCochainComplex R M (Set.univ : Set X)).X n) :
      ((relativeCochainComplexι R M _).f n).hom c = 0 := by
    obtain ⟨φ, hφ⟩ := cochainClass_surjective (R := R) (M := M) n
      (((relativeCochainComplexι R M (Set.univ : Set X)).f n).hom c)
    have hmem :=
      LinearMap.mem_range_self ((relativeCochainComplexι R M (Set.univ : Set X)).f n).hom c
    rw [← hφ, mem_range_relativeCochainComplexι_f_iff] at hmem
    rw [← hφ, cochainClass_eq_zero_iff]
    -- Pull the locally zero restriction back along `X → univ`.
    exact hmem.comp_continuous (f := fun x : X ↦ (⟨x, Set.mem_univ x⟩ : (Set.univ : Set X)))
      (by fun_prop)
  exact ⟨fun c c' ↦ relativeCochainComplexι_f_injective R M _ n (by rw [h, h])⟩

/-- **The cohomology of the pair `(X, X)` vanishes** in every degree. -/
theorem subsingleton_relativeCohomology_univ (n : ℕ) :
    Subsingleton (relativeCohomology R M (Set.univ : Set X) n) := by
  have := subsingleton_relativeCochainComplex_X_univ R M (X := X) n
  have : Subsingleton ((relativeCochainComplex R M (Set.univ : Set X)).cycles n) :=
    (HomologicalComplex.moduleCat_iCycles_injective _ n).subsingleton
  exact (HomologicalComplex.moduleCat_homologyπ_surjective _ n).subsingleton

section MapOfPairs

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (B : Set Y) (C : Set Z)

/-- The cochain map `C^*(X, A; M) ⟶ C^*(Y, B; M)` induced by a **map of pairs**
`f : (Y, B) → (X, A)`: the pullback of cochains along `f`, which sends relative cochains of
`(X, A)` to relative cochains of `(Y, B)` since it commutes with restriction to `B` and to `A`. -/
def relativeCochainComplexMap (f : C(Y, X)) (hf : Set.MapsTo f B A) :
    relativeCochainComplex R M A ⟶ relativeCochainComplex R M B :=
  kernel.map (restriction R M A) (restriction R M B) (cochainComplexMap R M f)
    (cochainComplexMap R M ⟨hf.restrict f B A, f.continuous.restrict hf⟩) (by
      simp only [restriction, ← cochainComplexMap_comp]
      congr 1)

/-- The pullback of relative cochains along a map of pairs is the pullback of the underlying
absolute cochains. -/
@[reassoc (attr := simp)]
lemma relativeCochainComplexMap_comp_relativeCochainComplexι (f : C(Y, X))
    (hf : Set.MapsTo f B A) :
    relativeCochainComplexMap R M A B f hf ≫ relativeCochainComplexι R M B =
      relativeCochainComplexι R M A ≫ cochainComplexMap R M f :=
  kernel.lift_ι _ _ _

/-- Elementwise form of `relativeCochainComplexMap_comp_relativeCochainComplexι`: a relative cochain
pulled back along a map of pairs, viewed as an absolute cochain, is the pullback of the underlying
absolute cochain. -/
@[simp]
lemma relativeCochainComplexι_f_relativeCochainComplexMap_f_apply (f : C(Y, X))
    (hf : Set.MapsTo f B A) (n : ℕ) (c : (relativeCochainComplex R M A).X n) :
    ((relativeCochainComplexι R M B).f n).hom
        (((relativeCochainComplexMap R M A B f hf).f n).hom c) =
      ((cochainComplexMap R M f).f n).hom (((relativeCochainComplexι R M A).f n).hom c) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, relativeCochainComplexMap_comp_relativeCochainComplexι]

/-- The pullback of relative cochains along the identity map of pairs is the identity. -/
@[simp]
lemma relativeCochainComplexMap_id (h : Set.MapsTo (ContinuousMap.id X) A A) :
    relativeCochainComplexMap R M A A (ContinuousMap.id X) h = 𝟙 _ := by
  rw [← cancel_mono (relativeCochainComplexι R M A),
    relativeCochainComplexMap_comp_relativeCochainComplexι, cochainComplexMap_id,
    Category.comp_id, Category.id_comp]

/-- The pullback of relative cochains along a composite of maps of pairs is the composite of the
pullbacks, in the opposite order. -/
lemma relativeCochainComplexMap_comp (f : C(Y, X)) (hf : Set.MapsTo f B A) (g : C(Z, Y))
    (hg : Set.MapsTo g C B) :
    relativeCochainComplexMap R M A C (f.comp g) (hf.comp hg) =
      relativeCochainComplexMap R M A B f hf ≫ relativeCochainComplexMap R M B C g hg := by
  simp [← cancel_mono (relativeCochainComplexι R M C), cochainComplexMap_comp]

end MapOfPairs

end TauCeti.AlexanderSpanier
