/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.Bifunctor.Homotopy
public import TauCeti.Algebra.Homology.Homotopy.JointlyEpi
public import TauCeti.AlgebraicTopology.SimplicialObject.Shuffle
public import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber

/-!
# The Eilenberg–Zilber theorem for simplicial objects

Let `C` be a preadditive monoidal category with coproducts, preserved by tensoring on either side
(for instance `ModuleCat k`), and let `A` and `B` be simplicial objects in `C`. The
Alexander–Whitney map from the alternating face map complex of the degreewise tensor product `A ⊗ B`
to the tensor product of the alternating face map complexes of `A` and `B`, and the shuffle map
back, are mutually inverse chain homotopy equivalences
(`CategoryTheory.SimplicialObject.eilenbergZilberHomotopyEquiv`). In particular the shuffle map is a
quasi-isomorphism. No flatness or projectivity of the terms of `A` and `B` is needed.

The theorem for simplicial sets (`SSet.eilenbergZilberHomotopyEquiv`) is the case in which `A` and
`B` are free on the simplices of simplicial sets. The general case follows from it. The
alternating face map complex of `A` is covered by the chains of the standard simplices `Δ[p]` with
coefficients in `A _⦋p⦌` (`CategoryTheory.SimplicialObject.evalChains`), the Alexander–Whitney and
shuffle maps are compatible with these covers, and the homotopies for `Δ[p]` and `Δ[q]` descend,
since they are natural in the simplicial sets and in the coefficients.

## Main definitions and results

* `CategoryTheory.SimplicialObject.evalProdChains_alexanderWhitney`: the Alexander–Whitney maps of
  `A` and `B` and of the standard simplices are compatible.
* `CategoryTheory.SimplicialObject.alexanderWhitneyShuffleHomotopy`: the Alexander–Whitney map
  followed by the shuffle map is chain homotopic to the identity. Its components are determined by
  `CategoryTheory.SimplicialObject.evalProdChains_f_alexanderWhitneyShuffleHomotopy_hom`.
* `CategoryTheory.SimplicialObject.shuffleAlexanderWhitneyHomotopy`: the shuffle map followed by the
  Alexander–Whitney map is chain homotopic to the identity. Its components are determined by
  `SimplicialObject.evalChains_tensorHom_evalChains_f_shuffleAlexanderWhitneyHomotopy_hom`.
* `CategoryTheory.SimplicialObject.eilenbergZilberHomotopyEquiv`: the Eilenberg–Zilber theorem.
* `CategoryTheory.SimplicialObject.quasiIso_shuffle`: the shuffle map is a quasi-isomorphism.
* `CategoryTheory.SimplicialObject.quasiIso_whiskerLeft_alexanderWhitney`: so is the
  Alexander–Whitney map tensored with a complex on the left.
* `SimplicialObject.homologyMap_shuffle_comp_homologyMap_alexanderWhitney`: on homology, the shuffle
  map followed by the Alexander–Whitney map is the identity.

## References

* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953).
* A. Dold and D. Puppe, *Homologie nicht-additiver Funktoren. Anwendungen*, Ann. Inst. Fourier 11
  (1961).
* C. Weibel, *An Introduction to Homological Algebra*, Section 8.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Opposite HomologicalComplex SSet

open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C] [MonoidalCategory C]
  [MonoidalPreadditive C] (A B : SimplicialObject C)

/-- The Alexander–Whitney map of `A` and `B` restricts along
`CategoryTheory.SimplicialObject.evalProdChains` to the Alexander–Whitney map of the simplicial sets
`Δ[p]` and `Δ[q]`. -/
@[reassoc]
lemma evalProdChains_alexanderWhitney (p q : ℕ) :
    evalProdChains A B p q ≫ alexanderWhitney A B =
      SSet.alexanderWhitney Δ[p] Δ[q] (A _⦋p⦌) (B _⦋q⦌) ≫
        (evalChains A p ⊗ₘ evalChains B q) := by
  ext n x
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιChainComplex_evalProdChains_f_assoc,
    alexanderWhitney_f, ιChainComplex_alexanderWhitney_f_assoc, Preadditive.sum_comp]
  refine (Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Category.assoc, ι_tensorHom_f, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    ιChainComplex_evalChains_f, ιChainComplex_evalChains_f, stdSimplex.map_apply,
    stdSimplex.map_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, op_comp, op_comp,
    Quiver.Hom.op_unop, Quiver.Hom.op_unop, Functor.map_comp, Functor.map_comp]

/-- The diagonal simplex of `Δ[n] × Δ[n]`, whose summand is a section of
`CategoryTheory.SimplicialObject.evalProdChains A B n n` in degree `n`. -/
private def diag (n : ℕ) : ((Δ[n] : SSet.{0}) ⊗ Δ[n]) _⦋n⦌ :=
  (SSet.yonedaEquiv (𝟙 _), SSet.yonedaEquiv (𝟙 _))

omit [MonoidalPreadditive C] in
@[reassoc]
private lemma ιChainComplex_diag_evalProdChains (n : ℕ) :
    ((Δ[n] : SSet.{0}) ⊗ Δ[n]).ιChainComplex (diag n) ≫ (evalProdChains A B n n).f n =
      𝟙 (A _⦋n⦌ ⊗ B _⦋n⦌) := by
  rw [ιChainComplex_evalProdChains_f, diag, stdSimplex.objEquiv_yonedaEquiv_id, op_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id]

variable [∀ (X : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorRight X)]

/-- The homotopy `shuffle ∘ AW ≃ id` on `A _⦋i⦌ ⊗ B _⦋i⦌`: the value of the homotopy for
`Δ[i] × Δ[i]` on the diagonal simplex. -/
private def prodHom (i j : ℕ) : A _⦋i⦌ ⊗ B _⦋i⦌ ⟶ A _⦋j⦌ ⊗ B _⦋j⦌ :=
  ((Δ[i] : SSet.{0}) ⊗ Δ[i]).ιChainComplex (diag i) ≫
    (SSet.alexanderWhitneyShuffleHomotopy Δ[i] Δ[i] (A _⦋i⦌) (B _⦋i⦌)).hom i j ≫
      (evalProdChains A B i i).f j

private lemma evalProdChains_f_prodHom (p q i j : ℕ) :
    (evalProdChains A B p q).f i ≫ prodHom A B i j =
      (SSet.alexanderWhitneyShuffleHomotopy Δ[p] Δ[q] (A _⦋p⦌) (B _⦋q⦌)).hom i j ≫
        (evalProdChains A B p q).f j := by
  ext x
  -- the simplex `x` is the image of the diagonal simplex under the map of standard simplices given
  -- by its two components
  have hx : (stdSimplex.{0}.map (stdSimplex.objEquiv x.1) ⊗ₘ
      stdSimplex.map (stdSimplex.objEquiv x.2)).app (op ⦋i⦌) (diag i) = x :=
    Prod.ext (yonedaEquiv_symm_app_id x.1) (yonedaEquiv_symm_app_id x.2)
  rw [ιChainComplex_evalProdChains_f_assoc, prodHom,
    ← ιChainComplex_chainComplexFunctor_map_app_f_assoc,
    alexanderWhitneyShuffleHomotopy_hom_coefficient_naturality_assoc, ← HomologicalComplex.comp_f,
    ← chainComplexMap_evalProdChains, HomologicalComplex.comp_f,
    ← alexanderWhitneyShuffleHomotopy_hom_naturality_assoc, ι_chainComplexMap_f_assoc]
  exact congrArg (fun y ↦ ιChainComplex _ y ≫ _) hx

/-- **The Eilenberg–Zilber homotopy** `shuffle ∘ AW ≃ id` for simplicial objects: the
Alexander–Whitney map followed by the shuffle map is chain homotopic to the identity. -/
def alexanderWhitneyShuffleHomotopy :
    Homotopy (alexanderWhitney A B ≫ shuffle A B) (𝟙 _) :=
  Homotopy.ofJointlyEpi (S := ℕ × ℕ) (fun s ↦ evalProdChains A B s.1 s.2)
    (fun s ↦ evalProdChains A B s.1 s.2)
    (fun i j u v huv ↦ by
      have h := congrArg (((Δ[i] : SSet.{0}) ⊗ Δ[i]).ιChainComplex (diag i) ≫ ·) (huv (i, i))
      simp only [ιChainComplex_diag_evalProdChains_assoc] at h
      exact h)
    (fun s ↦ SSet.alexanderWhitneyShuffleHomotopy Δ[s.1] Δ[s.2] (A _⦋s.1⦌) (B _⦋s.2⦌))
    (prodHom A B) (fun s ↦ evalProdChains_f_prodHom A B s.1 s.2)
    (fun s ↦ by rw [evalProdChains_alexanderWhitney_assoc, evalChains_tensorHom_evalChains_shuffle,
      Category.assoc])
    (fun s ↦ by rw [Category.comp_id, Category.id_comp])

/-- The homotopy `CategoryTheory.SimplicialObject.alexanderWhitneyShuffleHomotopy` restricts along
`CategoryTheory.SimplicialObject.evalProdChains` to the homotopy
`SSet.alexanderWhitneyShuffleHomotopy` of the simplicial sets `Δ[p]` and `Δ[q]`. -/
@[reassoc]
lemma evalProdChains_f_alexanderWhitneyShuffleHomotopy_hom (p q i j : ℕ) :
    (evalProdChains A B p q).f i ≫ (alexanderWhitneyShuffleHomotopy A B).hom i j =
      (SSet.alexanderWhitneyShuffleHomotopy Δ[p] Δ[q] (A _⦋p⦌) (B _⦋q⦌)).hom i j ≫
        (evalProdChains A B p q).f j := by
  rw [alexanderWhitneyShuffleHomotopy, Homotopy.ofJointlyEpi_hom, evalProdChains_f_prodHom]

/-- The homotopy `AW ∘ shuffle ≃ id` in degree `i`: on `A _⦋p⦌ ⊗ B _⦋q⦌` it is the value of the
homotopy for `Δ[p]` and `Δ[q]` on the pair of top simplices. -/
private def tensorProdHom (i j : ℕ) :
    ((alternatingFaceMapComplex C).obj A ⊗ (alternatingFaceMapComplex C).obj B).X i ⟶
      ((alternatingFaceMapComplex C).obj A ⊗ (alternatingFaceMapComplex C).obj B).X j :=
  mapBifunctorDesc fun p q h ↦
    ((Δ[p] : SSet.{0}).ιChainComplex (SSet.yonedaEquiv (𝟙 _)) ⊗ₘ
        (Δ[q] : SSet.{0}).ιChainComplex (SSet.yonedaEquiv (𝟙 _))) ≫ ιTensorObj _ _ p q i h ≫
      (SSet.shuffleAlexanderWhitneyHomotopy Δ[p] Δ[q] (A _⦋p⦌) (B _⦋q⦌)).hom i j ≫
        (evalChains A p ⊗ₘ evalChains B q).f j

private lemma ιTensorObj_tensorProdHom (p q i j : ℕ) (h : p + q = i) :
    ιTensorObj ((alternatingFaceMapComplex C).obj A) ((alternatingFaceMapComplex C).obj B)
        p q i h ≫ tensorProdHom A B i j =
      ((Δ[p] : SSet.{0}).ιChainComplex (SSet.yonedaEquiv (𝟙 _)) ⊗ₘ
          (Δ[q] : SSet.{0}).ιChainComplex (SSet.yonedaEquiv (𝟙 _))) ≫ ιTensorObj _ _ p q i h ≫
        (SSet.shuffleAlexanderWhitneyHomotopy Δ[p] Δ[q] (A _⦋p⦌) (B _⦋q⦌)).hom i j ≫
          (evalChains A p ⊗ₘ evalChains B q).f j :=
  ι_mapBifunctorDesc _ _ _ _

/-- The value of the homotopy for simplicial sets on a pair of simplices is natural in the
simplicial sets. -/
@[reassoc]
private lemma ιChainComplex_app_shuffleAlexanderWhitneyHomotopy_hom {K K' L L' : SSet.{0}} (R S : C)
    (f : K ⟶ K') (g : L ⟶ L') {r s i : ℕ} (j : ℕ) (h : r + s = i) (x : K _⦋r⦌) (y : L _⦋s⦌) :
    (K'.ιChainComplex (f.app _ x) ⊗ₘ L'.ιChainComplex (g.app _ y)) ≫
        ιTensorObj (K'.chainComplex R) (L'.chainComplex S) r s i h ≫
          (SSet.shuffleAlexanderWhitneyHomotopy K' L' R S).hom i j =
      (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) r s i h ≫
          (SSet.shuffleAlexanderWhitneyHomotopy K L R S).hom i j ≫
            (chainComplexMap f R ⊗ₘ chainComplexMap g S).f j := by
  rw [← shuffleAlexanderWhitneyHomotopy_hom_naturality, ι_tensorHom_f_assoc,
    tensorHom_comp_tensorHom_assoc, ι_chainComplexMap_f, ι_chainComplexMap_f]

/-- The value of the homotopy for simplicial sets on a pair of simplices is natural in the
coefficients. -/
@[reassoc]
private lemma tensorHom_comp_ιChainComplex_shuffleAlexanderWhitneyHomotopy_hom (K L : SSet.{0})
    {R R' S S' : C} (u : R ⟶ R') (v : S ⟶ S') {r s i : ℕ} (j : ℕ) (h : r + s = i) (x : K _⦋r⦌)
    (y : L _⦋s⦌) :
    (u ⊗ₘ v) ≫ (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R') (L.chainComplex S') r s i h ≫
          (SSet.shuffleAlexanderWhitneyHomotopy K L R' S').hom i j =
      (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) r s i h ≫
          (SSet.shuffleAlexanderWhitneyHomotopy K L R S).hom i j ≫
            (((chainComplexFunctor C).map u).app K ⊗ₘ
              ((chainComplexFunctor C).map v).app L).f j := by
  rw [← shuffleAlexanderWhitneyHomotopy_hom_coefficient_naturality, ι_tensorHom_f_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    ιChainComplex_chainComplexFunctor_map_app_f, ιChainComplex_chainComplexFunctor_map_app_f]

private lemma evalChains_tensorHom_evalChains_f_tensorProdHom (p q i j : ℕ) :
    (evalChains.{0} A p ⊗ₘ evalChains.{0} B q).f i ≫ tensorProdHom A B i j =
      (SSet.shuffleAlexanderWhitneyHomotopy Δ[p] Δ[q] (A _⦋p⦌) (B _⦋q⦌)).hom i j ≫
        (evalChains A p ⊗ₘ evalChains B q).f j := by
  refine mapBifunctor.hom_ext fun r s (h : r + s = i) ↦ tensorChainComplexX_hom_ext fun x y ↦ ?_
  have hx : (stdSimplex.{0}.map (stdSimplex.objEquiv x)).app (op ⦋r⦌)
      (SSet.yonedaEquiv (𝟙 _)) = x :=
    yonedaEquiv_symm_app_id x
  have hy : (stdSimplex.{0}.map (stdSimplex.objEquiv y)).app (op ⦋s⦌)
      (SSet.yonedaEquiv (𝟙 _)) = y :=
    yonedaEquiv_symm_app_id y
  rw [ι_tensorHom_f_assoc, tensorHom_comp_tensorHom_assoc, ιChainComplex_evalChains_f,
    ιChainComplex_evalChains_f, ιTensorObj_tensorProdHom]
  -- not a rewrite, since the terms of the alternating face map complexes of `A` and `B` are the
  -- terms of `A` and `B` only by definition
  refine (tensorHom_comp_ιChainComplex_shuffleAlexanderWhitneyHomotopy_hom_assoc _ _ _ _ j h _ _
    _).trans ?_
  rw [← HomologicalComplex.comp_f, tensorHom_comp_tensorHom, ← chainComplexMap_evalChains,
    ← chainComplexMap_evalChains, ← tensorHom_comp_tensorHom, HomologicalComplex.comp_f,
    ← ιChainComplex_app_shuffleAlexanderWhitneyHomotopy_hom_assoc, hx, hy]

/-- **The Eilenberg–Zilber homotopy** `AW ∘ shuffle ≃ id` for simplicial objects: the shuffle map
followed by the Alexander–Whitney map is chain homotopic to the identity. -/
def shuffleAlexanderWhitneyHomotopy :
    Homotopy (shuffle A B ≫ alexanderWhitney A B) (𝟙 _) :=
  Homotopy.ofJointlyEpi (S := ℕ × ℕ) (fun s ↦ evalChains A s.1 ⊗ₘ evalChains B s.2)
    (fun s ↦ evalChains A s.1 ⊗ₘ evalChains B s.2)
    (fun _ _ _ _ huv ↦ evalChains_tensorHom_evalChains_f_hom_ext fun p q ↦ huv (p, q))
    (fun s ↦ SSet.shuffleAlexanderWhitneyHomotopy Δ[s.1] Δ[s.2] (A _⦋s.1⦌) (B _⦋s.2⦌))
    (tensorProdHom A B) (fun s ↦ evalChains_tensorHom_evalChains_f_tensorProdHom A B s.1 s.2)
    (fun s ↦ by rw [evalChains_tensorHom_evalChains_shuffle_assoc, evalProdChains_alexanderWhitney,
      Category.assoc])
    (fun s ↦ by rw [Category.comp_id, Category.id_comp])

/-- The homotopy `CategoryTheory.SimplicialObject.shuffleAlexanderWhitneyHomotopy` restricts along
`CategoryTheory.SimplicialObject.evalChains` to the homotopy `SSet.shuffleAlexanderWhitneyHomotopy`
of the simplicial sets `Δ[p]` and `Δ[q]`. -/
@[reassoc]
lemma evalChains_tensorHom_evalChains_f_shuffleAlexanderWhitneyHomotopy_hom (p q i j : ℕ) :
    (evalChains.{0} A p ⊗ₘ evalChains.{0} B q).f i ≫
        (shuffleAlexanderWhitneyHomotopy A B).hom i j =
      (SSet.shuffleAlexanderWhitneyHomotopy Δ[p] Δ[q] (A _⦋p⦌) (B _⦋q⦌)).hom i j ≫
        (evalChains A p ⊗ₘ evalChains B q).f j := by
  rw [shuffleAlexanderWhitneyHomotopy, Homotopy.ofJointlyEpi_hom,
    evalChains_tensorHom_evalChains_f_tensorProdHom]

/-- **The Eilenberg–Zilber theorem for simplicial objects**: the Alexander–Whitney map from the
alternating face map complex of `A ⊗ B` to the tensor product of the alternating face map complexes
of `A` and `B` is a chain homotopy equivalence, with homotopy inverse the shuffle map. -/
def eilenbergZilberHomotopyEquiv :
    HomotopyEquiv ((alternatingFaceMapComplex C).obj (A ⊗ B))
      ((alternatingFaceMapComplex C).obj A ⊗ (alternatingFaceMapComplex C).obj B) where
  hom := alexanderWhitney A B
  inv := shuffle A B
  homotopyHomInvId := alexanderWhitneyShuffleHomotopy A B
  homotopyInvHomId := shuffleAlexanderWhitneyHomotopy A B

@[simp]
lemma eilenbergZilberHomotopyEquiv_hom :
    (eilenbergZilberHomotopyEquiv A B).hom = alexanderWhitney A B :=
  (rfl)

@[simp]
lemma eilenbergZilberHomotopyEquiv_inv :
    (eilenbergZilberHomotopyEquiv A B).inv = shuffle A B :=
  (rfl)

/-- The shuffle map of simplicial objects is a quasi-isomorphism. -/
instance quasiIso_shuffle [CategoryWithHomology C] : QuasiIso (shuffle A B) := by
  rw [← eilenbergZilberHomotopyEquiv_inv]
  infer_instance

/-- The Alexander–Whitney map of simplicial objects is a quasi-isomorphism. -/
instance quasiIso_alexanderWhitney [CategoryWithHomology C] : QuasiIso (alexanderWhitney A B) := by
  rw [← eilenbergZilberHomotopyEquiv_hom]
  infer_instance

/-- The Alexander–Whitney map, tensored with a complex on the left, is a quasi-isomorphism. -/
instance quasiIso_whiskerLeft_alexanderWhitney [CategoryWithHomology C] (K : ChainComplex C ℕ) :
    QuasiIso (K ◁ alexanderWhitney A B) := by
  let e := HomotopyEquiv.mapBifunctor (curriedTensor C) (ComplexShape.down ℕ)
    (HomotopyEquiv.refl K) (eilenbergZilberHomotopyEquiv A B)
  have he : e.hom = K ◁ alexanderWhitney A B := by simp [e, whiskerLeft_eq_mapBifunctorMap]
  rw [← he]
  infer_instance

/-- On homology, the shuffle map followed by the Alexander–Whitney map is the identity. -/
@[reassoc (attr := simp)]
lemma homologyMap_shuffle_comp_homologyMap_alexanderWhitney [CategoryWithHomology C] (n : ℕ) :
    homologyMap (shuffle A B) n ≫ homologyMap (alexanderWhitney A B) n = 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_comp, (shuffleAlexanderWhitneyHomotopy A B).homologyMap_eq,
    HomologicalComplex.homologyMap_id]

end CategoryTheory.SimplicialObject
