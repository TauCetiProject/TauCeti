/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.Singular.Relative
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Reduced connecting morphism for relative singular homology

For every topological pair `(X, A)`, the connecting morphism `Hₖ₊₁(X, A) ⟶ Hₖ(A)` of the long
exact sequence lands in the reduced homology of `A`. In degree zero, this follows because the
connecting morphism is killed by the map to `H₀(X)`, which commutes with augmentation.
The resulting morphism `TopPair.reducedSingularHomologyδ` is natural in maps of pairs and is an
isomorphism when the reduced homology of `X` vanishes in degrees `k` and `k + 1`. When it is an
isomorphism, a self-map of the pair acts by an integer on `Hₖ₊₁(X, A)` exactly when it does on the
reduced homology of `A` (`TopPair.singularHomologyMap_succ_eq_smul_iff`). It is natural in
the coefficients (`TopPair.reducedSingularHomologyδ_coefficient_naturality`).  Dually, the
quotient map `Hₖ₊₁(X) ⟶ Hₖ₊₁(X, A)` is an isomorphism when the reduced homology of `A` vanishes in
degrees `k` and `k + 1` (`TopPair.isIso_singularHomologyπ`). In degree zero, the class of a point
of the subspace vanishes in relative homology
(`TopPair.singularHomology₀Section_comp_singularHomologyπ`).

The **reduced long exact sequence** is

`⋯ ⟶ Hₖ₊₁(X, A) ⟶ H~ₖ(A) ⟶ H~ₖ(X) ⟶ Hₖ(X, A) ⟶ ⋯`.

Its first morphism is `TopPair.reducedSingularHomologyδ` and its last one
`TopPair.reducedSingularHomologyπ`; exactness at the three terms is
`TopPair.reducedSingularHomology_exact_subspace`, `TopPair.reducedSingularHomology_exact_space` and
`TopPair.reducedSingularHomology_exact_relative`. If `A` is nonempty, the sequence ends with an
epimorphism `H~₀(X) ⟶ H₀(X, A)`. So if the maps `H~ₖ(A) ⟶ H~ₖ(X)` are monomorphisms, the maps
`H~ₖ(X) ⟶ Hₖ(X, A)` are epimorphisms in every degree (`TopPair.epi_reducedSingularHomologyπ`), and
if `A` is acyclic they are isomorphisms (`TopPair.isIso_reducedSingularHomologyπ`).

Coefficients are an object of an abelian category with coproducts; the vanishing of the class of
a point of the subspace only needs a preadditive category with coproducts and homology.

The construction follows Hatcher, *Algebraic Topology*, Section 2.1, on the reduced long exact
sequence of a pair.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TopPair

open TauCeti

section

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (P : TopPair.{w}) (R : C)

/-- A map of topological pairs carries the relative class of a point to the class of its image. -/
@[reassoc]
lemma singularHomology₀Section_singularHomologyMap {Q : TopPair.{w}} (f : P ⟶ Q)
    (x : P.fst) (y : Q.fst) (hxy : Hom.fst f x = y) :
    (singularHomology₀Section R x ≫ P.singularHomologyπ R 0) ≫
        TopPair.singularHomologyMap f R 0 =
      singularHomology₀Section R y ≫ Q.singularHomologyπ R 0 := by
  -- The singular-functor and simplicial homology objects are only definitionally equal after
  -- unfolding. Rewriting `Category.assoc` at implicit transparency cannot type-check these
  -- composites; the following terms elaborate with the required common homology object.
  have h := singularHomology₀Section_naturality R (Hom.fst f) x =≫ Q.singularHomologyπ R 0
  exact (Category.assoc _ _ _).trans
    ((singularHomology₀Section R x ≫= (singularHomologyπ_naturality f R 0).symm).trans
      ((Category.assoc _ _ _).symm.trans (h.trans
        (congrArg (fun y ↦ singularHomology₀Section R y ≫ Q.singularHomologyπ R 0) hxy))))

/-- The class of a point of the subspace vanishes in relative homology, since it comes from
zeroth homology of the subspace. -/
@[simp, reassoc]
lemma singularHomology₀Section_comp_singularHomologyπ (y : P.snd) :
    singularHomology₀Section R (P.map y) ≫ P.singularHomologyπ R 0 = 0 := by
  -- The two presentations of ambient homology agree only up to unfolding, so the composites
  -- are reassociated by terms.
  have h := singularHomology₀Section_naturality R P.map y =≫ P.singularHomologyπ R 0
  exact h.symm.trans ((Category.assoc _ _ _).trans ((singularHomology₀Section R y ≫=
    P.homologyMap_comp_singularHomologyπ R 0).trans comp_zero))

end

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (P : TopPair.{w}) (R : A)

/-- The connecting morphism `Hₖ₊₁(X, A) ⟶ Hₖ(A)` of a topological pair, with its target written as
the singular homology of the subspace, the form in which reduced homology is defined. -/
private abbrev δ (k : ℕ) :
    P.singularHomology R (k + 1) ⟶ ((AlgebraicTopology.singularHomologyFunctor A k).obj R).obj
      P.snd :=
  P.singularHomologyδ R (k + 1) k

/-- The connecting morphism of a topological pair followed by the augmentation of the subspace
vanishes, since the augmentation of the subspace factors through the zeroth homology of the
ambient space. -/
private lemma δ_comp_singularHomology₀ε : δ P R 0 ≫ P.snd.singularHomology₀ε R = 0 := by
  rw [← singularHomologyMap_singularHomology₀ε R P.map, ← Category.assoc]
  exact (P.singularHomologyδ_comp R 1 0 =≫ _).trans zero_comp

/-- The connecting morphism `Hₖ₊₁(X, A) ⟶ H~ₖ(A)` of a topological pair `(X, A)`, into the reduced
singular homology of the subspace.  It lifts the connecting morphism of the long exact sequence
of the pair through the inclusion of reduced into ordinary homology
(`TopPair.reducedSingularHomologyδ_comp_ι`). -/
def reducedSingularHomologyδ : (k : ℕ) →
    P.singularHomology R (k + 1) ⟶ (reducedSingularHomologyFunctor R k).obj P.snd
  | 0 => kernel.lift _ (δ P R 0) (δ_comp_singularHomology₀ε P R) ≫
      eqToHom (reducedSingularHomologyFunctor_zero_obj R P.snd).symm
  | k + 1 => δ P R (k + 1) ≫ (reducedSingularHomologySuccIso R k).inv.app P.snd

/-- The reduced connecting morphism followed by the inclusion of reduced into ordinary homology
is the connecting morphism of the long exact sequence of the pair. -/
@[reassoc (attr := simp)]
lemma reducedSingularHomologyδ_comp_ι (k : ℕ) :
    P.reducedSingularHomologyδ R k ≫ (reducedSingularHomologyι R k).app P.snd =
      P.singularHomologyδ R (k + 1) k := by
  cases k with
  | zero => simp [reducedSingularHomologyδ]
  | succ k => simp [reducedSingularHomologyδ, ← reducedSingularHomologySuccIso_hom]

/-- **Naturality of the reduced connecting morphism** under maps of topological pairs. -/
@[reassoc]
lemma reducedSingularHomologyδ_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (k : ℕ) :
    P.reducedSingularHomologyδ R k ≫ (reducedSingularHomologyFunctor R k).map (Hom.snd f) =
      TopPair.singularHomologyMap f R (k + 1) ≫ P'.reducedSingularHomologyδ R k := by
  rw [← cancel_mono ((reducedSingularHomologyι R k).app P'.snd), Category.assoc,
    (reducedSingularHomologyι R k).naturality, reducedSingularHomologyδ_comp_ι_assoc,
    Category.assoc, reducedSingularHomologyδ_comp_ι]
  exact P.singularHomologyδ_naturality R f (k + 1) k

variable {P} in
/-- If the reduced connecting morphism `Hₖ₊₁(X, A) ⟶ H~ₖ(A)` of a pair is an isomorphism, for
instance because `X` is contractible, then a self-map of the pair acts on `Hₖ₊₁(X, A)` by an
integer `s` exactly when its restriction to `A` acts on `H~ₖ(A)` by `s`. -/
theorem singularHomologyMap_succ_eq_smul_iff (g : P ⟶ P) (s : ℤ) (k : ℕ)
    [IsIso (P.reducedSingularHomologyδ R k)] :
    TopPair.singularHomologyMap g R (k + 1) = s • 𝟙 _ ↔
      (reducedSingularHomologyFunctor R k).map (Hom.snd g) = s • 𝟙 _ := by
  rw [← cancel_mono (P.reducedSingularHomologyδ R k), ← reducedSingularHomologyδ_naturality,
    ← cancel_epi (P.reducedSingularHomologyδ R k), Preadditive.zsmul_comp, Category.id_comp,
    Preadditive.comp_zsmul, Category.comp_id]

/-- **Degree-zero relative homology of a path-connected space vanishes** relative to a nonempty
subspace: every point of `X` is homologous to a point of `A`, so `H₀(A) ⟶ H₀(X)` is onto. -/
theorem isZero_singularHomology_zero [PathConnectedSpace P.fst] [Nonempty P.snd] :
    IsZero (P.singularHomology R 0) := by
  -- Through the augmentation `H₀(X) ≅ R`, the map `H₀(A) ⟶ H₀(X)` becomes the augmentation of
  -- `A`, which the class of a point of `A` splits.
  have hε : Epi ((AlgebraicTopology.singularHomologyFunctor A 0 |>.obj R).map P.map ≫
      P.fst.singularHomology₀ε R) := by
    rw [singularHomologyMap_singularHomology₀ε]
    exact (IsSplitEpi.mk' ⟨_, singularHomology₀Section_singularHomology₀ε R
      (Classical.arbitrary P.snd)⟩).epi
  have : Epi ((AlgebraicTopology.singularHomologyFunctor A 0 |>.obj R).map P.map) :=
    (epi_comp_iff_of_isIso _ _).mp hε
  have h0 : P.singularHomologyπ R 0 = 0 := (P.singularHomology_exact_space R 0).epi_f_iff.1 this
  have hπ : Epi (P.singularHomologyπ R 0) := inferInstance
  rw [h0] at hπ
  exact IsZero.of_epi_zero ((toSSetPair.obj P).right.homology R 0) _

/-- **The connecting morphism vanishes when the subspace has no reduced homology**: if the reduced
homology of `A` vanishes in degree `m`, then `Hₘ(A) ⟶ Hₘ(X)` is a monomorphism, so the connecting
morphism `Hₙ(X, A) ⟶ Hₘ(A)`, `m + 1 = n`, is zero. -/
theorem singularHomologyδ_eq_zero_of_isZero {n m : ℕ}
    (h₀ : IsZero ((reducedSingularHomologyFunctor R m).obj P.snd)) (h : m + 1 = n := by lia) :
    P.singularHomologyδ R n m h = 0 :=
  -- `TopCat.Hom.mono_singularHomologyMap_of_isZero` is stated with `singularHomologyFunctor`, whose
  -- map is `SSet.homologyMap` of the singular simplicial sets by definition.
  (P.map.mono_singularHomologyMap_of_isZero R h₀).right_cancellation _ _
    ((P.singularHomologyδ_comp R n m h).trans zero_comp.symm)

/-- **The quotient map to relative homology is an isomorphism when the subspace is acyclic in the
adjacent degrees**: if the reduced homology of `A` vanishes in degrees `k` and `k + 1`, then
`Hₖ₊₁(X) ⟶ Hₖ₊₁(X, A)` is an isomorphism.  This applies when `A` is contractible, for instance a
point. -/
theorem isIso_singularHomologyπ {k : ℕ}
    (h₁ : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj P.snd))
    (h₀ : IsZero ((reducedSingularHomologyFunctor R k).obj P.snd)) :
    IsIso (P.singularHomologyπ R (k + 1)) := by
  -- In the long exact sequence `Hₖ₊₁(A) ⟶ Hₖ₊₁(X) ⟶ Hₖ₊₁(X, A) ⟶ Hₖ(A) ⟶ Hₖ(X)`, the first
  -- object vanishes and the last map is a monomorphism, so the connecting morphism vanishes.
  have hA : IsZero ((toSSetPair.obj P).left.homology R (k + 1)) :=
    h₁.of_iso ((reducedSingularHomologySuccIso R k).app P.snd).symm
  have : Mono (P.singularHomologyπ R (k + 1)) :=
    (P.singularHomology_exact_space R (k + 1)).mono_g (hA.eq_of_src _ _)
  have : Epi (P.singularHomologyπ R (k + 1)) :=
    (P.singularHomology_exact_relative R (k + 1) k).epi_f
      (P.singularHomologyδ_eq_zero_of_isZero R h₀)
  exact isIso_of_mono_of_epi _

section Exact

/-- The morphism `Hₖ(X) ⟶ Hₖ(X, A)`, with its source written as the singular homology of the
ambient space, the form in which reduced homology is defined. -/
private abbrev π (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A k).obj R).obj P.fst ⟶ P.singularHomology R k :=
  P.singularHomologyπ R k

private theorem map_comp_π (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A k).obj R).map P.map ≫ P.π R k = 0 :=
  P.homologyMap_comp_singularHomologyπ R k

private theorem π_comp_δ (k : ℕ) : P.π R (k + 1) ≫ P.δ R k = 0 :=
  P.singularHomologyπ_comp_singularHomologyδ R (k + 1) k

private theorem δ_comp_map (k : ℕ) :
    P.δ R k ≫ ((AlgebraicTopology.singularHomologyFunctor A k).obj R).map P.map = 0 :=
  P.singularHomologyδ_comp R (k + 1) k

private theorem reducedSingularHomologyδ_comp_ι' (k : ℕ) :
    P.reducedSingularHomologyδ R k ≫ (reducedSingularHomologyι R k).app P.snd = P.δ R k :=
  P.reducedSingularHomologyδ_comp_ι R k

/-- The morphism `H~ₖ(X) ⟶ Hₖ(X, A)` from the reduced homology of the ambient space of a pair to
the relative homology. -/
def reducedSingularHomologyπ (k : ℕ) :
    (reducedSingularHomologyFunctor R k).obj P.fst ⟶ P.singularHomology R k :=
  (reducedSingularHomologyι R k).app P.fst ≫ P.π R k

theorem reducedSingularHomologyπ_def (k : ℕ) : P.reducedSingularHomologyπ R k =
    (reducedSingularHomologyι R k).app P.fst ≫ P.singularHomologyπ R k := (rfl)

/-- Naturality of `H~ₖ(X) ⟶ Hₖ(X, A)` in the pair. -/
@[reassoc]
theorem reducedSingularHomologyπ_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (k : ℕ) :
    P.reducedSingularHomologyπ R k ≫ TopPair.singularHomologyMap f R k =
      (reducedSingularHomologyFunctor R k).map (Hom.fst f) ≫ P'.reducedSingularHomologyπ R k := by
  have h : P.π R k ≫ TopPair.singularHomologyMap f R k =
      ((AlgebraicTopology.singularHomologyFunctor A k).obj R).map (Hom.fst f) ≫ P'.π R k :=
    (singularHomologyπ_naturality f R k).symm
  simp [reducedSingularHomologyπ, h]

@[reassoc (attr := simp)]
theorem reducedSingularHomologyFunctor_map_comp_π (k : ℕ) :
    (reducedSingularHomologyFunctor R k).map P.map ≫ P.reducedSingularHomologyπ R k = 0 := by
  simp [reducedSingularHomologyπ, map_comp_π]

@[reassoc (attr := simp)]
theorem reducedSingularHomologyπ_comp_reducedSingularHomologyδ (k : ℕ) :
    P.reducedSingularHomologyπ R (k + 1) ≫ P.reducedSingularHomologyδ R k = 0 := by
  rw [← cancel_mono ((reducedSingularHomologyι R k).app P.snd), Category.assoc,
    reducedSingularHomologyδ_comp_ι', reducedSingularHomologyπ, Category.assoc, π_comp_δ, comp_zero,
    zero_comp]

@[reassoc (attr := simp)]
theorem reducedSingularHomologyδ_comp_map (k : ℕ) :
    P.reducedSingularHomologyδ R k ≫ (reducedSingularHomologyFunctor R k).map P.map = 0 := by
  rw [← cancel_mono ((reducedSingularHomologyι R k).app P.fst), Category.assoc,
    (reducedSingularHomologyι R k).naturality, ← Category.assoc, reducedSingularHomologyδ_comp_ι',
    δ_comp_map, zero_comp]

/-- **The reduced sequence of a pair is exact at `H~ₖ(X)`.** -/
theorem reducedSingularHomology_exact_space (k : ℕ) :
    (ShortComplex.mk _ _ (P.reducedSingularHomologyFunctor_map_comp_π R k)).Exact := by
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun T x hx ↦ ?_
  have hS : (ShortComplex.mk _ _ (P.map_comp_π R k)).Exact := P.singularHomology_exact_space R k
  obtain ⟨T', p, hp, y, hy⟩ := hS.exact_up_to_refinements
    (x ≫ (reducedSingularHomologyι R k).app P.fst) ((Category.assoc _ _ _).trans hx)
  dsimp only at x hy
  exact ⟨T', p, hp, (isPullback_reducedSingularHomologyι R P.map k).lift (p ≫ x) y (by simp [← hy]),
    by simp⟩

/-- **The reduced sequence of a pair is exact at `H~ₖ(A)`.** -/
theorem reducedSingularHomology_exact_subspace (k : ℕ) :
    (ShortComplex.mk _ _ (P.reducedSingularHomologyδ_comp_map R k)).Exact := by
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun T x hx ↦ ?_
  have hS : (ShortComplex.mk _ _ (P.δ_comp_map R k)).Exact :=
    P.singularHomology_exact_subspace R (k + 1) k
  dsimp only at x hx
  obtain ⟨T', p, hp, y, hy⟩ := hS.exact_up_to_refinements
    (x ≫ (reducedSingularHomologyι R k).app P.snd)
    (by rw [Category.assoc, ← (reducedSingularHomologyι R k).naturality, reassoc_of% hx, zero_comp])
  refine ⟨T', p, hp, y, ?_⟩
  rw [← cancel_mono ((reducedSingularHomologyι R k).app P.snd)]
  simpa [reducedSingularHomologyδ_comp_ι'] using hy

/-- **The reduced sequence of a pair is exact at `Hₖ₊₁(X, A)`.** -/
theorem reducedSingularHomology_exact_relative (k : ℕ) :
    (ShortComplex.mk _ _ (P.reducedSingularHomologyπ_comp_reducedSingularHomologyδ R k)).Exact := by
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun T x hx ↦ ?_
  have hS : (ShortComplex.mk _ _ (P.π_comp_δ R k)).Exact :=
    P.singularHomology_exact_relative R (k + 1) k
  dsimp only at x hx
  have hx' : x ≫ P.δ R k = 0 := by
    rw [← reducedSingularHomologyδ_comp_ι', reassoc_of% hx, zero_comp]
  obtain ⟨T', p, hp, y, hy⟩ := hS.exact_up_to_refinements x hx'
  refine ⟨T', p, hp, y ≫ (reducedSingularHomologySuccIso R k).inv.app P.fst, hy.trans ?_⟩
  simp [reducedSingularHomologyπ, ← reducedSingularHomologySuccIso_hom]

/-- **The reduced connecting morphism is an isomorphism when the ambient space is acyclic in the
adjacent degrees**: if the reduced homology of `X` vanishes in degrees `k` and `k + 1`, then
`Hₖ₊₁(X, A) ⟶ H~ₖ(A)` is an isomorphism. -/
theorem isIso_reducedSingularHomologyδ {k : ℕ}
    (h₁ : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj P.fst))
    (h₀ : IsZero ((reducedSingularHomologyFunctor R k).obj P.fst)) :
    IsIso (P.reducedSingularHomologyδ R k) := by
  have : Mono (P.reducedSingularHomologyδ R k) :=
    (P.reducedSingularHomology_exact_relative R k).mono_g (h₁.eq_of_src _ _)
  have : Epi (P.reducedSingularHomologyδ R k) :=
    (P.reducedSingularHomology_exact_subspace R k).epi_f (h₀.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Every class of `H₀(X, A)` comes from the reduced homology of `X` when `A` is nonempty: subtract
a multiple of the class of a point of `A`. -/
instance epi_reducedSingularHomologyπ_zero [Nonempty P.snd] :
    Epi (P.reducedSingularHomologyπ R 0) := by
  let a := Classical.arbitrary P.snd
  let s := singularHomology₀Section R (P.map a)
  have hs : s ≫ P.π R 0 = 0 := P.singularHomology₀Section_comp_singularHomologyπ R a
  let r : ((AlgebraicTopology.singularHomologyFunctor A 0).obj R).obj P.fst ⟶
      (reducedSingularHomologyFunctor R 0).obj P.fst :=
    kernel.lift _ (𝟙 _ - P.fst.singularHomology₀ε R ≫ s) (by simp [s]) ≫
      eqToHom (reducedSingularHomologyFunctor_zero_obj R P.fst).symm
  have hr : r ≫ P.reducedSingularHomologyπ R 0 = P.π R 0 := by
    simp [r, reducedSingularHomologyπ, hs]
  have : Epi (P.π R 0) := inferInstanceAs (Epi (P.singularHomologyπ R 0))
  exact epi_of_epi_fac hr

/-- **The map `H~ₖ(X) ⟶ Hₖ(X, A)` is an epimorphism if `A` is nonempty and the map `H~ⱼ(A) ⟶ H~ⱼ(X)`
in the degree `j` below `k` is a monomorphism**: the connecting morphism vanishes. -/
theorem epi_reducedSingularHomologyπ [Nonempty P.snd] {k : ℕ}
    (h : ∀ j, j + 1 = k → Mono ((reducedSingularHomologyFunctor R j).map P.map)) :
    Epi (P.reducedSingularHomologyπ R k) := by
  cases k with
  | zero => infer_instance
  | succ k =>
    have := h k rfl
    exact (P.reducedSingularHomology_exact_relative R k).epi_f
      ((cancel_mono ((reducedSingularHomologyFunctor R k).map P.map)).1 (by simp))

/-- **Reduced homology is the homology relative to an acyclic subspace**, for instance relative to
a point: if `A` is nonempty and its reduced homology vanishes in degree `k` and in the degree below
`k`, then `H~ₖ(X) ⟶ Hₖ(X, A)` is an isomorphism. -/
theorem isIso_reducedSingularHomologyπ [Nonempty P.snd] {k : ℕ}
    (h₁ : IsZero ((reducedSingularHomologyFunctor R k).obj P.snd))
    (h₀ : ∀ j, j + 1 = k → IsZero ((reducedSingularHomologyFunctor R j).obj P.snd)) :
    IsIso (P.reducedSingularHomologyπ R k) := by
  have : Mono (P.reducedSingularHomologyπ R k) :=
    (P.reducedSingularHomology_exact_space R k).mono_g (h₁.eq_of_src _ _)
  have := P.epi_reducedSingularHomologyπ R fun j hj ↦ ⟨fun _ _ _ ↦ (h₀ j hj).eq_of_tgt _ _⟩
  exact isIso_of_mono_of_epi _

end Exact

end TopPair

/-- **The reduced connecting morphism `Hₖ₊₁(X, A) ⟶ H~ₖ(A)` of a topological pair is natural in the
coefficients.** -/
@[reassoc]
lemma TopPair.reducedSingularHomologyδ_coefficient_naturality {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] {R R' : C} (φ : R ⟶ R') (P : TopPair.{w}) (k : ℕ) :
    P.reducedSingularHomologyδ R k ≫
        (TauCeti.reducedSingularHomologyCoefficientMap φ k).app P.snd =
      P.singularHomologyCoefficientMap φ (k + 1) ≫ P.reducedSingularHomologyδ R' k := by
  rw [← cancel_mono ((TauCeti.reducedSingularHomologyι R' k).app P.snd)]
  simp only [Category.assoc, TauCeti.reducedSingularHomologyCoefficientMap_app_comp_ι,
    reducedSingularHomologyδ_comp_ι_assoc, reducedSingularHomologyδ_comp_ι]
  exact singularHomologyδ_coefficient_naturality φ P (k + 1) k rfl
