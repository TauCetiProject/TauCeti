/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Singular.Twisted.Relative
public import TauCeti.Logic.Function.Extend

/-!
# Relative singular cochains with values in a local system

Let `(X, A)` be a topological pair and `L` a local coefficient system of `R`-modules on `X`. A
singular cochain of `X` with values in `L` (`TauCeti.LocalCoefficientSystem.cochainComplex`)
assigns to every singular simplex `σ` of `X` an element of the fibre of `L` at the initial vertex
of `σ`. Restricting it to the simplices of `A` gives a cochain of `A` with values in the
restriction `L|A` (`TopPair.subspaceSystem`). The **relative cochains** of `(X, A)` with values in
`L` are the kernel of this restriction (`TopPair.cochainComplex`): the cochains of `X` that vanish
on every simplex of `A` (`TopPair.exists_cochainComplexι_f_apply_eq_iff`).

Since `A ⊆ X` is an embedding, the simplices of `A` are among those of `X`, and every cochain of `A`
extends to `X` by zero on the other simplices; restriction is therefore surjective in every degree
(`TopPair.surjective_cochainComplexPullback_f`). So the sequence

`0 ⟶ C*(X, A; L) ⟶ C*(X; L) ⟶ C*(A; L|A) ⟶ 0`

is short exact (`TopPair.shortExact_cochainComplexShortComplex`), with no hypothesis on the fibres
of `L`, and its long exact cohomology sequence is the long exact sequence of the pair
`⋯ ⟶ Hⁿ(X, A; L) ⟶ Hⁿ(X; L) ⟶ Hⁿ(A; L|A) ⟶ Hⁿ⁺¹(X, A; L) ⟶ ⋯`
(`TopPair.cohomologyδ`, `TopPair.cohomology_exact_relative`, `TopPair.cohomology_exact_space` and
`TopPair.cohomology_exact_subspace`). All of it is natural in the local coefficient system
(`TopPair.cohomologyδ_naturality_coefficient`).

Unlike `TopPair.twistedCochainComplex`, which applies `Hom(-, M)` to the relative twisted chains
and so has coefficients in the dual of `L`, the cochains here take values in `L` itself. These are
the cochains whose cohomology is the cohomology `H^p(B; ℋ)` of a base with values in a local system
`ℋ`, such as the fibre cohomology of a fibration; relative cohomology of skeletal pairs gives the
cellular cochains with values in a local system
(`TauCeti.twistedCellularCochainComplex`).

## Main declarations

* `TopPair.cochainComplex`: the relative singular cochain complex of a pair with values in `L`.
* `TopPair.cochainComplexι`: its inclusion into the cochains of the ambient space.
* `TopPair.cochainComplexCoefficientMap`: change of local coefficient system.
* `TopPair.shortExact_cochainComplexShortComplex`: the cochain sequence of the pair is short exact.
* `TopPair.cohomology`, `TopPair.cohomologyπ` and `TopPair.cohomologyδ`: relative cohomology, the
  map to absolute cohomology and the connecting morphism of the pair.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H, for cohomology with local coefficients and its
  long exact sequence of a pair.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem
open scoped Simplicial

universe u v w

namespace TopPair

variable {R : Type u} [Ring R] (P : TopPair.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)

/-- Restriction of cochains from the ambient space of a pair to its subspace is surjective in every
degree: a cochain on the simplices of the subspace extends by zero to the other simplices. -/
theorem surjective_cochainComplexPullback_f (n : ℕ) :
    Function.Surjective ((cochainComplexPullback P.map L).f n) := by
  intro c
  obtain ⟨g, hg⟩ := ((mono_iff_injective ((TopCat.toSSet.map P.map).app (Opposite.op ⦋n⦌))).1
    inferInstance).surjective_pi_comp_right (G := fun τ ↦ L.obj (initialVertex τ)) 0
    ((cochainComplexXIso _ n).hom c)
  refine ⟨(cochainComplexXIso L n).inv g, cochainComplex_ext _ fun σ ↦ ?_⟩
  rw [cochainComplexPullback_eval, cochainComplexXIso_inv_eval]
  exact (congrFun hg σ).trans (cochainComplexXIso_hom_apply _ n c σ)

instance epi_cochainComplexPullback : Epi (cochainComplexPullback P.map L) :=
  HomologicalComplex.epi_of_epi_f _ fun n ↦
    (ModuleCat.epi_iff_surjective _).2 (P.surjective_cochainComplexPullback_f L n)

/-- The relative singular cochain complex of a topological pair `(X, A)` with values in a local
coefficient system `L` on `X`: the kernel of the restriction of cochains from `X` to `A`. -/
def cochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  kernel (cochainComplexPullback P.map L)

/-- The inclusion of the relative cochains of a pair into the cochains of its ambient space. -/
def cochainComplexι : P.cochainComplex L ⟶ L.cochainComplex :=
  kernel.ι _

instance mono_cochainComplexι : Mono (P.cochainComplexι L) :=
  inferInstanceAs (Mono (kernel.ι _))

/-- Relative cochains restrict to zero on the subspace. -/
@[reassoc (attr := simp)]
lemma cochainComplexι_comp_cochainComplexPullback :
    P.cochainComplexι L ≫ cochainComplexPullback P.map L = 0 :=
  kernel.condition _

/-- The relative cochains are the kernel of the restriction to the subspace. -/
def isLimitKernelForkCochainComplexι :
    IsLimit (KernelFork.ofι _ (P.cochainComplexι_comp_cochainComplexPullback L)) :=
  kernelIsKernel _

/-- The cochain sequence `C*(X, A; L) ⟶ C*(X; L) ⟶ C*(A; L|A)` of a topological pair. -/
abbrev cochainComplexShortComplex : ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (P.cochainComplexι_comp_cochainComplexPullback L)

/-- The cochain sequence `0 ⟶ C*(X, A; L) ⟶ C*(X; L) ⟶ C*(A; L|A) ⟶ 0` of a topological pair is
short exact. -/
lemma shortExact_cochainComplexShortComplex : (P.cochainComplexShortComplex L).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (P.isLimitKernelForkCochainComplexι L)

/-- **Relative cochains are the cochains vanishing on the subspace**: a cochain of `X` with values
in `L` comes from a relative cochain of `(X, A)` exactly when it vanishes on every simplex of
`A`. -/
theorem exists_cochainComplexι_f_apply_eq_iff (n : ℕ) (c : L.cochainComplex.X n) :
    (∃ c', (P.cochainComplexι L).f n c' = c) ↔
      ∀ σ : (TopCat.toSSet.obj P.snd) _⦋n⦌,
        cochainComplexEval L n ((TopCat.toSSet.map P.map).app _ σ) c = 0 := by
  have h := (ShortComplex.moduleCat_exact_iff _).1
    (((HomologicalComplex.exact_iff_degreewise_exact _).1
      (P.shortExact_cochainComplexShortComplex L).exact) n)
  refine ⟨?_, fun hc ↦ h c ?_⟩
  · rintro ⟨c', rfl⟩ σ
    have h0 : (cochainComplexPullback P.map L).f n ((P.cochainComplexι L).f n c') = 0 := by
      rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
        cochainComplexι_comp_cochainComplexPullback]
      simp
    have := congrArg (cochainComplexEval (P.subspaceSystem L) n σ) h0
    rwa [cochainComplexPullback_eval, map_zero] at this
  · simp only [ShortComplex.map_g, HomologicalComplex.eval_map]
    refine cochainComplex_ext _ fun σ ↦ ?_
    rw [cochainComplexPullback_eval, hc σ]
    exact (cochainComplexEval (P.subspaceSystem L) n σ).map_zero.symm

/-- The relative singular cohomology of a topological pair `(X, A)` in degree `n`, with values in
a local coefficient system on `X`. -/
abbrev cohomology (n : ℕ) : ModuleCat.{max v w} R :=
  (P.cochainComplex L).homology n

/-- The map `Hⁿ(X, A; L) ⟶ Hⁿ(X; L)` from relative to absolute cohomology with values in `L`. -/
abbrev cohomologyπ (n : ℕ) : P.cohomology L n ⟶ L.cohomology n :=
  HomologicalComplex.homologyMap (P.cochainComplexι L) n

/-- The connecting morphism `Hⁿ(A; L|A) ⟶ Hᵐ(X, A; L)` of the long exact sequence of a topological
pair, where `n + 1 = m`. -/
abbrev cohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    (P.subspaceSystem L).cohomology n ⟶ P.cohomology L m :=
  (P.shortExact_cochainComplexShortComplex L).δ n m (by simpa)

@[reassoc (attr := simp)]
lemma cohomologyπ_comp_cohomologyPullback (n : ℕ) :
    P.cohomologyπ L n ≫ cohomologyPullback P.map L n = 0 := by
  rw [cohomologyPullback_eq, ← HomologicalComplex.homologyMap_comp,
    cochainComplexι_comp_cochainComplexPullback, HomologicalComplex.homologyMap_zero]

@[reassoc (attr := simp)]
lemma cohomologyPullback_comp_cohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    cohomologyPullback P.map L n ≫ P.cohomologyδ L n m h = 0 := by
  rw [cohomologyPullback_eq]
  exact (P.shortExact_cochainComplexShortComplex L).comp_δ n m (by simpa)

@[reassoc (attr := simp)]
lemma cohomologyδ_comp_cohomologyπ (n m : ℕ) (h : n + 1 = m := by lia) :
    P.cohomologyδ L n m h ≫ P.cohomologyπ L m = 0 :=
  (P.shortExact_cochainComplexShortComplex L).δ_comp n m (by simpa)

/-- Exactness at relative cohomology: `Hⁿ(A; L|A) ⟶ Hᵐ(X, A; L) ⟶ Hᵐ(X; L)` is exact for
`n + 1 = m`. -/
lemma cohomology_exact_relative (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (P.cohomologyδ_comp_cohomologyπ L n m h)).Exact :=
  (P.shortExact_cochainComplexShortComplex L).homology_exact₁ n m (by simpa)

/-- Exactness at absolute cohomology: `Hⁿ(X, A; L) ⟶ Hⁿ(X; L) ⟶ Hⁿ(A; L|A)` is exact. -/
lemma cohomology_exact_space (n : ℕ) :
    (ShortComplex.mk _ _ (P.cohomologyπ_comp_cohomologyPullback L n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((P.shortExact_cochainComplexShortComplex L).homology_exact₂ n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
    (by simp [cohomologyPullback_eq])

/-- Exactness at the cohomology of the subspace: `Hⁿ(X; L) ⟶ Hⁿ(A; L|A) ⟶ Hᵐ(X, A; L)` is exact
for `n + 1 = m`. -/
lemma cohomology_exact_subspace (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (P.cohomologyPullback_comp_cohomologyδ L n m h)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((P.shortExact_cochainComplexShortComplex L).homology_exact₃ n m (by simpa))
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [cohomologyPullback_eq]) (by simp)

/-- The map from relative to absolute cohomology is a monomorphism in degree zero. -/
instance mono_cohomologyπ_zero : Mono (P.cohomologyπ L 0) := by
  let _ : Mono ((P.cochainComplexι L).f 0) :=
    Functor.map_mono (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) 0) _
  exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 fun i h ↦ by
    rw [ComplexShape.up_Rel] at h
    omega

section Coefficients

variable {L} {K J : LocalCoefficientSystem.{u, v, max v w} R P.fst}

/-- The cochain map on relative cochains induced by a morphism of local coefficient systems. -/
def cochainComplexCoefficientMap (η : L ⟶ K) : P.cochainComplex L ⟶ P.cochainComplex K :=
  kernel.map _ _ (LocalCoefficientSystem.cochainComplexCoefficientMap η)
    (LocalCoefficientSystem.cochainComplexCoefficientMap
      ((LocalCoefficientSystem.pullback P.map.hom).map η))
    (cochainComplexPullback_coefficient_naturality P.map L η).symm

/-- Change of coefficients on relative cochains is change of coefficients on the cochains of the
ambient space. -/
@[reassoc (attr := simp)]
lemma cochainComplexCoefficientMap_comp_cochainComplexι (η : L ⟶ K) :
    P.cochainComplexCoefficientMap η ≫ P.cochainComplexι K =
      P.cochainComplexι L ≫ LocalCoefficientSystem.cochainComplexCoefficientMap η :=
  kernel.lift_ι _ _ _

@[simp]
lemma cochainComplexCoefficientMap_id (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    P.cochainComplexCoefficientMap (𝟙 L) = 𝟙 _ := by
  rw [← cancel_mono (P.cochainComplexι L), cochainComplexCoefficientMap_comp_cochainComplexι,
    LocalCoefficientSystem.cochainComplexCoefficientMap_id, Category.comp_id, Category.id_comp]

@[reassoc]
lemma cochainComplexCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) :
    P.cochainComplexCoefficientMap (η ≫ θ) =
      P.cochainComplexCoefficientMap η ≫ P.cochainComplexCoefficientMap θ := by
  rw [← cancel_mono (P.cochainComplexι J), cochainComplexCoefficientMap_comp_cochainComplexι,
    Category.assoc, cochainComplexCoefficientMap_comp_cochainComplexι,
    cochainComplexCoefficientMap_comp_cochainComplexι_assoc,
    LocalCoefficientSystem.cochainComplexCoefficientMap_comp]

/-- The morphism between the cochain sequences of a pair induced by a morphism of local coefficient
systems. -/
def cochainComplexShortComplexCoefficientMap (η : L ⟶ K) :
    P.cochainComplexShortComplex L ⟶ P.cochainComplexShortComplex K where
  τ₁ := P.cochainComplexCoefficientMap η
  τ₂ := LocalCoefficientSystem.cochainComplexCoefficientMap η
  τ₃ := LocalCoefficientSystem.cochainComplexCoefficientMap
    ((LocalCoefficientSystem.pullback P.map.hom).map η)
  comm₁₂ := P.cochainComplexCoefficientMap_comp_cochainComplexι η
  comm₂₃ := cochainComplexPullback_coefficient_naturality P.map L η

/-- The map on relative cohomology with values in a local system induced by a morphism of local
coefficient systems. -/
abbrev cohomologyCoefficientMap (η : L ⟶ K) (n : ℕ) : P.cohomology L n ⟶ P.cohomology K n :=
  HomologicalComplex.homologyMap (P.cochainComplexCoefficientMap η) n

/-- The map from relative to absolute cohomology is natural in the local coefficient system. -/
@[reassoc]
lemma cohomologyCoefficientMap_comp_cohomologyπ (η : L ⟶ K) (n : ℕ) :
    P.cohomologyCoefficientMap η n ≫ P.cohomologyπ K n =
      P.cohomologyπ L n ≫ LocalCoefficientSystem.cohomologyCoefficientMap η n := by
  rw [LocalCoefficientSystem.cohomologyCoefficientMap_eq, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, cochainComplexCoefficientMap_comp_cochainComplexι]

/-- The connecting morphism of a pair is natural in the local coefficient system. -/
@[reassoc]
lemma cohomologyδ_naturality_coefficient (η : L ⟶ K) (n m : ℕ) (h : n + 1 = m := by lia) :
    P.cohomologyδ L n m h ≫ P.cohomologyCoefficientMap η m =
      LocalCoefficientSystem.cohomologyCoefficientMap
          ((LocalCoefficientSystem.pullback P.map.hom).map η) n ≫ P.cohomologyδ K n m h := by
  rw [LocalCoefficientSystem.cohomologyCoefficientMap_eq]
  exact HomologicalComplex.HomologySequence.δ_naturality
    (P.cochainComplexShortComplexCoefficientMap η) (P.shortExact_cochainComplexShortComplex L)
    (P.shortExact_cochainComplexShortComplex K) n m (by simpa)

end Coefficients

end TopPair
