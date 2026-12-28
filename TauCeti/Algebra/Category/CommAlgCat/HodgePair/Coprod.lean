/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.DirectSum.Module
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.CategoryTheory.Yoneda.Cofan

/-!
# Coproducts of Hodge pairs

The coproduct of Hodge pairs `(A, A^ι)` and `(B, B^κ)` over a commutative ring `k` is
`(A ⊗[k] B, (A ⊗[k] B)^(ι ⊕ₗ κ))`: a pair of morphisms `(A, A^ι) ⟶ P` and `(B, B^κ) ⟶ P` is the
same as one morphism out of it. In terms of the functors of points, `coprod P Q` corepresents the
product of the functors corepresented by `P` and by `Q`.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.coprod P Q`: the coproduct Hodge pair, with the inclusions
  `TauCeti.CommAlgCat.HodgePair.inl` and `TauCeti.CommAlgCat.HodgePair.inr`, and their values on
  algebras and on basis vectors (`inl_alg_hom_apply`, `inl_mod_single`, `inr_alg_hom_apply`,
  `inr_mod_single`).
* `TauCeti.CommAlgCat.HodgePair.coprodDesc f g`: the morphism out of the coproduct with
  components `f` and `g` (`inl_coprodDesc`, `inr_coprodDesc`), and the extensionality lemma
  `TauCeti.CommAlgCat.HodgePair.coprod_hom_ext`.
* `TauCeti.CommAlgCat.HodgePair.isColimitCoprod P Q`: `coprod P Q` is the coproduct of `P` and `Q`
  in the category of Hodge pairs, with `isColimitCoprod_desc`.
* `TauCeti.CommAlgCat.HodgePair.coprodCorepresentableBy P Q`: `coprod P Q` corepresents
  `coyoneda.obj (op P) ⨯ coyoneda.obj (op Q)`, with `coprodCorepresentableBy_homEquiv` and
  `coprodCorepresentableBy_homEquiv_symm`.
* `TauCeti.CommAlgCat.HodgePair.formsProd P Q b`: the map `⨁_j ⋀P ⟶ ⋀(coprod P Q)` of products
  with the forms `b j` on `Q` (`formsProd_of`).
* `TauCeti.CommAlgCat.HodgePair.formsProd_bijective`: if `b` is a `k`-basis of the forms on `Q`,
  every form on `coprod P Q` is, in exactly one way, a sum of products of forms on `P` with the
  forms `b j`.

## Provenance

Adapted from `New.Variety.coprodTest`, `New.Variety.coprodInl`, `New.Variety.coprodInr` and
`New.Variety.bijective_pointMap_coprod`, and from the forms part of
`New.Variety.exists_basis_forms_lerayHirsch`, in `src/Lib/Cohomology/Hodge/Kunneth.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory DirectSum Limits Opposite TensorProduct

universe u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k]

/-- The coproduct `(A ⊗[k] B, (A ⊗[k] B)^(ι ⊕ₗ κ))` of the Hodge pairs `(A, A^ι)` and
`(B, B^κ)`. -/
@[expose] noncomputable def coprod (P Q : HodgePair k) : HodgePair k where
  baseAlg := _root_.CommAlgCat.of k (P.baseAlg ⊗[k] Q.baseAlg)
  Index := P.Index ⊕ₗ Q.Index

variable (P Q : HodgePair k)

/-- The algebra of `coprod P Q` is the tensor product of the algebras of `P` and `Q`. -/
@[simp]
theorem coprod_baseAlg :
    (coprod P Q).baseAlg = _root_.CommAlgCat.of k (P.baseAlg ⊗[k] Q.baseAlg) :=
  (rfl)

/-- The index set of `coprod P Q` is the lexicographic sum of the index sets of `P` and `Q`. -/
@[simp]
theorem coprod_Index : (coprod P Q).Index = (P.Index ⊕ₗ Q.Index) :=
  (rfl)

/-- On algebras, the inclusion `A ⟶ A ⊗[k] B`, `a ↦ a ⊗ 1`. -/
private noncomputable abbrev inlAlg : P.baseAlg ⟶ (coprod P Q).baseAlg :=
  _root_.CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := P.baseAlg)
    (B := Q.baseAlg))

/-- On algebras, the inclusion `B ⟶ A ⊗[k] B`, `b ↦ 1 ⊗ b`. -/
private noncomputable abbrev inrAlg : Q.baseAlg ⟶ (coprod P Q).baseAlg :=
  _root_.CommAlgCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := P.baseAlg)
    (B := Q.baseAlg))

/-- The inclusion `(A, A^ι) ⟶ (A ⊗[k] B, (A ⊗[k] B)^(ι ⊕ₗ κ))`: `a ↦ a ⊗ 1` on algebras and
`e_i ↦ e_(inl i)` on basis vectors. -/
noncomputable def inl : P ⟶ coprod P Q :=
  ⟨inlAlg P Q, ((Pi.basisFun P.baseAlg P.Index).semilinearMapEquivFun (coprod P Q).baseAlg
      ((inlAlg P Q).hom : P.baseAlg →+* (coprod P Q).baseAlg)).symm
      fun i ↦ Pi.single (toLex (Sum.inl i)) 1⟩

/-- The inclusion `(B, B^κ) ⟶ (A ⊗[k] B, (A ⊗[k] B)^(ι ⊕ₗ κ))`: `b ↦ 1 ⊗ b` on algebras and
`e_i ↦ e_(inr i)` on basis vectors. -/
noncomputable def inr : Q ⟶ coprod P Q :=
  ⟨inrAlg P Q, ((Pi.basisFun Q.baseAlg Q.Index).semilinearMapEquivFun (coprod P Q).baseAlg
      ((inrAlg P Q).hom : Q.baseAlg →+* (coprod P Q).baseAlg)).symm
      fun i ↦ Pi.single (toLex (Sum.inr i)) 1⟩

/-- On algebras, `inl P Q` is `a ↦ a ⊗ 1`. -/
@[simp]
theorem inl_alg_hom_apply (a : P.baseAlg) :
    (inl P Q).alg.hom a = (a ⊗ₜ[k] 1 : P.baseAlg ⊗[k] Q.baseAlg) :=
  (rfl)

/-- On algebras, `inr P Q` is `b ↦ 1 ⊗ b`. -/
@[simp]
theorem inr_alg_hom_apply (b : Q.baseAlg) :
    (inr P Q).alg.hom b = ((1 : P.baseAlg) ⊗ₜ[k] b : P.baseAlg ⊗[k] Q.baseAlg) :=
  (rfl)

/-- `inl P Q` sends the basis vector `e_i` to `e_(inl i)`. -/
@[simp]
theorem inl_mod_single (i : P.Index) :
    (inl P Q).mod (Pi.single i 1) =
      Pi.single (M := fun _ : (coprod P Q).Index ↦ (coprod P Q).baseAlg) (toLex (Sum.inl i)) 1 :=
  (congrArg (inl P Q).mod (Pi.basisFun_apply P.baseAlg P.Index i).symm).trans
    ((Pi.basisFun P.baseAlg P.Index).semilinearMapEquivFun_symm_apply_basis _ _ _ i)

/-- `inr P Q` sends the basis vector `e_i` to `e_(inr i)`. -/
@[simp]
theorem inr_mod_single (i : Q.Index) :
    (inr P Q).mod (Pi.single i 1) =
      Pi.single (M := fun _ : (coprod P Q).Index ↦ (coprod P Q).baseAlg) (toLex (Sum.inr i)) 1 :=
  (congrArg (inr P Q).mod (Pi.basisFun_apply Q.baseAlg Q.Index i).symm).trans
    ((Pi.basisFun Q.baseAlg Q.Index).semilinearMapEquivFun_symm_apply_basis _ _ _ i)

section Desc

variable {P Q} {R : HodgePair k}

/-- On algebras, the product map `A ⊗[k] B ⟶ C`, `a ⊗ b ↦ f a * g b`, of the components of
`f : P ⟶ R` and `g : Q ⟶ R`. -/
private noncomputable abbrev coprodDescAlg (f : P ⟶ R) (g : Q ⟶ R) :
    (coprod P Q).baseAlg ⟶ R.baseAlg :=
  _root_.CommAlgCat.ofHom (Algebra.TensorProduct.productMap f.alg.hom g.alg.hom)

/-- The morphism out of `coprod P Q` with components `f : P ⟶ R` and `g : Q ⟶ R`: the product
map `a ⊗ b ↦ f a * g b` on algebras, and `e_(inl i) ↦ f e_i`, `e_(inr i) ↦ g e_i` on basis
vectors. -/
noncomputable def coprodDesc (f : P ⟶ R) (g : Q ⟶ R) : coprod P Q ⟶ R :=
  ⟨coprodDescAlg f g, ((Pi.basisFun (coprod P Q).baseAlg (coprod P Q).Index).semilinearMapEquivFun
      R.baseAlg ((coprodDescAlg f g).hom : (coprod P Q).baseAlg →+* R.baseAlg)).symm
      fun j ↦ Sum.elim (fun i ↦ f.mod (Pi.single i 1)) (fun i ↦ g.mod (Pi.single i 1)) (ofLex j)⟩

/-- On algebras, `coprodDesc f g` sends `a ⊗ b` to `f a * g b`. -/
@[simp]
theorem coprodDesc_alg_hom_tmul (f : P ⟶ R) (g : Q ⟶ R) (a : P.baseAlg) (b : Q.baseAlg) :
    (coprodDesc f g).alg.hom (a ⊗ₜ[k] b : P.baseAlg ⊗[k] Q.baseAlg) = f.alg.hom a * g.alg.hom b :=
  (rfl)

/-- `coprodDesc f g` sends the basis vector `e_j` to `f e_i` if `j = inl i` and to `g e_i` if
`j = inr i`. -/
@[simp]
theorem coprodDesc_mod_single (f : P ⟶ R) (g : Q ⟶ R) (j : (coprod P Q).Index) :
    (coprodDesc f g).mod (Pi.single j 1) =
      Sum.elim (fun i ↦ f.mod (Pi.single i 1)) (fun i ↦ g.mod (Pi.single i 1)) (ofLex j) :=
  (congrArg (coprodDesc f g).mod
      (Pi.basisFun_apply (coprod P Q).baseAlg (coprod P Q).Index j).symm).trans
    ((Pi.basisFun _ _).semilinearMapEquivFun_symm_apply_basis _ _ _ j)

/-- `coprodDesc f g` sends the basis vector `e_(inl i)` to `f e_i`. -/
@[simp]
theorem coprodDesc_mod_single_inl (f : P ⟶ R) (g : Q ⟶ R) (i : P.Index) :
    (coprodDesc f g).mod (Pi.single (M := fun _ : (coprod P Q).Index ↦ (coprod P Q).baseAlg)
      (toLex (Sum.inl i)) 1) = f.mod (Pi.single i 1) :=
  (coprodDesc_mod_single f g _).trans (Sum.elim_inl _ _ i)

/-- `coprodDesc f g` sends the basis vector `e_(inr i)` to `g e_i`. -/
@[simp]
theorem coprodDesc_mod_single_inr (f : P ⟶ R) (g : Q ⟶ R) (i : Q.Index) :
    (coprodDesc f g).mod (Pi.single (M := fun _ : (coprod P Q).Index ↦ (coprod P Q).baseAlg)
      (toLex (Sum.inr i)) 1) = g.mod (Pi.single i 1) :=
  (coprodDesc_mod_single f g _).trans (Sum.elim_inr _ _ i)

@[reassoc (attr := simp)]
theorem inl_coprodDesc (f : P ⟶ R) (g : Q ⟶ R) : inl P Q ≫ coprodDesc f g = f := by
  refine hom_ext (_root_.CommAlgCat.hom_ext (AlgHom.ext fun a ↦ ?_)) fun i ↦ ?_
  · rw [comp_alg, _root_.CommAlgCat.hom_comp, AlgHom.comp_apply, inl_alg_hom_apply,
      coprodDesc_alg_hom_tmul, map_one, mul_one]
  · rw [comp_mod_apply, inl_mod_single, coprodDesc_mod_single_inl]

@[reassoc (attr := simp)]
theorem inr_coprodDesc (f : P ⟶ R) (g : Q ⟶ R) : inr P Q ≫ coprodDesc f g = g := by
  refine hom_ext (_root_.CommAlgCat.hom_ext (AlgHom.ext fun a ↦ ?_)) fun i ↦ ?_
  · rw [comp_alg, _root_.CommAlgCat.hom_comp, AlgHom.comp_apply, inr_alg_hom_apply,
      coprodDesc_alg_hom_tmul, map_one, one_mul]
  · rw [comp_mod_apply, inr_mod_single, coprodDesc_mod_single_inr]

/-- Two morphisms out of `coprod P Q` agree if they agree after `inl P Q` and after `inr P Q`. -/
@[ext]
theorem coprod_hom_ext {φ ψ : coprod P Q ⟶ R} (h₁ : inl P Q ≫ φ = inl P Q ≫ ψ)
    (h₂ : inr P Q ≫ φ = inr P Q ≫ ψ) : φ = ψ := by
  -- `Algebra.TensorProduct.ext` applies because the algebra of `coprod P Q` is, by definition,
  -- `P.baseAlg ⊗[k] Q.baseAlg`
  refine hom_ext (_root_.CommAlgCat.hom_ext (Algebra.TensorProduct.ext
    (AlgHom.ext fun a ↦ ?_) (AlgHom.ext fun b ↦ ?_))) fun j ↦ ?_
  · have h := congrArg (fun h ↦ h.alg.hom a) h₁
    simp only [comp_alg, _root_.CommAlgCat.hom_comp, AlgHom.comp_apply, inl_alg_hom_apply] at h
    exact h
  · have h := congrArg (fun h ↦ h.alg.hom b) h₂
    simp only [comp_alg, _root_.CommAlgCat.hom_comp, AlgHom.comp_apply, inr_alg_hom_apply] at h
    exact h
  · -- the index set of `coprod P Q` is, by definition, `P.Index ⊕ₗ Q.Index`
    obtain ⟨i | i, rfl⟩ := (toLex : P.Index ⊕ Q.Index ≃ P.Index ⊕ₗ Q.Index).surjective j
    · have h := congrArg (fun h ↦ h.mod (Pi.single i 1)) h₁
      rw [comp_mod_apply, comp_mod_apply, inl_mod_single] at h
      exact h
    · have h := congrArg (fun h ↦ h.mod (Pi.single i 1)) h₂
      rw [comp_mod_apply, comp_mod_apply, inr_mod_single] at h
      exact h

end Desc

/-- `coprod P Q`, with the inclusions `inl P Q` and `inr P Q`, is the coproduct of `P` and `Q` in
the category of Hodge pairs. -/
noncomputable def isColimitCoprod : IsColimit (BinaryCofan.mk (inl P Q) (inr P Q)) :=
  BinaryCofan.isColimitMk (fun s ↦ coprodDesc s.inl s.inr) (fun _ ↦ inl_coprodDesc _ _)
    (fun _ ↦ inr_coprodDesc _ _) fun _ _ h₁ h₂ ↦ coprod_hom_ext
      (h₁.trans (inl_coprodDesc _ _).symm) (h₂.trans (inr_coprodDesc _ _).symm)

variable {P Q} in
/-- The morphism out of `coprod P Q` given by its universal property is `coprodDesc f g`. -/
@[simp]
theorem isColimitCoprod_desc {R : HodgePair k} (f : P ⟶ R) (g : Q ⟶ R) :
    BinaryCofan.IsColimit.desc (isColimitCoprod P Q) f g = coprodDesc f g :=
  (rfl)

/-- `coprod P Q` corepresents the product of the functors corepresented by `P` and `Q`: a
morphism `φ : coprod P Q ⟶ R` corresponds to the pair `(inl P Q ≫ φ, inr P Q ≫ φ)`. -/
noncomputable def coprodCorepresentableBy :
    (coyoneda.obj (op P) ⨯ coyoneda.obj (op Q)).CorepresentableBy (coprod P Q) :=
  .binaryCofan (.coyoneda (op P)) (.coyoneda (op Q)) _ (isColimitCoprod P Q)

/-- The corepresentation sends `φ : coprod P Q ⟶ R` to the pair `(inl P Q ≫ φ, inr P Q ≫ φ)`. -/
@[simp]
theorem coprodCorepresentableBy_homEquiv {R : HodgePair k} (φ : coprod P Q ⟶ R) :
    (coprodCorepresentableBy P Q).homEquiv φ =
      FunctorToTypes.prodMk (F := coyoneda.obj (op P)) (G := coyoneda.obj (op Q))
        (inl P Q ≫ φ) (inr P Q ≫ φ) :=
  Functor.CorepresentableBy.binaryCofan_homEquiv_apply _ _ _ (isColimitCoprod P Q) φ

variable {P Q} in
/-- The inverse of the corepresentation sends the pair `(f, g)` to `coprodDesc f g`. -/
@[simp]
theorem coprodCorepresentableBy_homEquiv_symm {R : HodgePair k} (f : P ⟶ R) (g : Q ⟶ R) :
    (coprodCorepresentableBy P Q).homEquiv.symm
      (FunctorToTypes.prodMk (F := coyoneda.obj (op P)) (G := coyoneda.obj (op Q)) f g) =
        coprodDesc f g := by
  rw [Equiv.symm_apply_eq, coprodCorepresentableBy_homEquiv, inl_coprodDesc, inr_coprodDesc]

section Forms

/-! ### Forms on a coproduct -/

/-- The inclusion `P.Index ↪o (coprod P Q).Index`. -/
private noncomputable def inlEmb : P.Index ↪o (coprod P Q).Index :=
  OrderEmbedding.ofStrictMono (fun i ↦ toLex (Sum.inl i)) fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.2 h

/-- The inclusion `Q.Index ↪o (coprod P Q).Index`. -/
private noncomputable def inrEmb : Q.Index ↪o (coprod P Q).Index :=
  OrderEmbedding.ofStrictMono (fun i ↦ toLex (Sum.inr i)) fun _ _ h ↦ Sum.Lex.inr_lt_inr_iff.2 h

/-- As a finset of `P.Index ⊕ Q.Index`, the image of `S` under `inlEmb P Q` is its image under
`Sum.inl`. This is `rfl`: `(coprod P Q).Index` is `P.Index ⊕ₗ Q.Index`, `Lex` is a type synonym, and
`inlEmb P Q` is `Sum.inl` followed by the identity `toLex`. -/
private lemma map_inlEmb (S : Finset P.Index) : S.map (inlEmb P Q).toEmbedding =
    (S.map Function.Embedding.inl : Finset (P.Index ⊕ Q.Index)) :=
  rfl

/-- As a finset of `P.Index ⊕ Q.Index`, the image of `T` under `inrEmb P Q` is its image under
`Sum.inr`. This is `rfl` for the same reasons as `map_inlEmb`. -/
private lemma map_inrEmb (T : Finset Q.Index) : T.map (inrEmb P Q).toEmbedding =
    (T.map Function.Embedding.inr : Finset (P.Index ⊕ Q.Index)) :=
  rfl

/-- Up to a sign, the product of a basis form of `P` carried along `inl P Q` and a basis form of
`Q` carried along `inr P Q` is the basis form of `coprod P Q` indexed by the disjoint sum. -/
private lemma exists_semilinearMap_inl_mul_inr (S : Finset P.Index) (T : Finset Q.Index) :
    ∃ ε : ℤˣ, ExteriorAlgebra.semilinearMap (inl P Q).mod
        ((Pi.basisFun P.baseAlg P.Index).ExteriorAlgebra S) *
      ExteriorAlgebra.semilinearMap (inr P Q).mod
        ((Pi.basisFun Q.baseAlg Q.Index).ExteriorAlgebra T) =
      ε • (Pi.basisFun (coprod P Q).baseAlg (coprod P Q).Index).ExteriorAlgebra (S.disjSum T) := by
  rw [semilinearMap_mod_basis (inl P Q) (inlEmb P Q) (inl_mod_single P Q),
    semilinearMap_mod_basis (inr P Q) (inrEmb P Q) (inr_mod_single P Q)]
  have h : Disjoint (S.map (inlEmb P Q).toEmbedding) (T.map (inrEmb P Q).toEmbedding) := by
    rw [map_inlEmb, map_inrEmb]
    exact Finset.disjoint_map_inl_map_inr S T
  have h_union : (S.map (inlEmb P Q).toEmbedding).disjUnion (T.map (inrEmb P Q).toEmbedding) h =
      S.disjSum T := by
    simp only [map_inlEmb, map_inrEmb]
    exact Finset.map_inl_disjUnion_map_inr S T
  rw [← h_union]
  exact ⟨_, ExteriorAlgebra.basis_mul_of_disjoint (I := (coprod P Q).Index) _ ⟨_, rfl⟩
    ⟨_, rfl⟩ h⟩

/-- The `k`-linear map `⋀X ⟶ ⋀Y` of functoriality along a morphism `f : X ⟶ Y`. -/
private noncomputable def formsMap {X Y : HodgePair k} (f : X ⟶ Y) :
    ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) →ₗ[k]
      ExteriorAlgebra Y.baseAlg (Y.Index → Y.baseAlg) :=
  (exteriorAlg.map f).hom.toLinearMap

private lemma formsMap_apply {X Y : HodgePair k} (f : X ⟶ Y)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    formsMap f x = ExteriorAlgebra.semilinearMap f.mod x :=
  exteriorAlg_map_hom_apply f x

/-- The products of the basis forms of `P` and of `Q` are a basis of the forms on `coprod P Q` over
its algebra: up to signs, they are the basis forms of `coprod P Q`. -/
private lemma exists_basis_mul : ∃ B : Module.Basis (Finset P.Index × Finset Q.Index)
    (coprod P Q).baseAlg
    (ExteriorAlgebra (coprod P Q).baseAlg ((coprod P Q).Index → (coprod P Q).baseAlg)),
    ∀ S T, B (S, T) = ExteriorAlgebra.semilinearMap (inl P Q).mod
        ((Pi.basisFun P.baseAlg P.Index).ExteriorAlgebra S) *
      ExteriorAlgebra.semilinearMap (inr P Q).mod
        ((Pi.basisFun Q.baseAlg Q.Index).ExteriorAlgebra T) := by
  choose ε hε using exists_semilinearMap_inl_mul_inr P Q
  -- `(coprod P Q).Index` is `P.Index ⊕ₗ Q.Index`, a type synonym of `P.Index ⊕ Q.Index`, by
  -- definition, so `Finset.sumEquiv` applies to its finsets
  let σ : Finset (coprod P Q).Index ≃ Finset P.Index × Finset Q.Index := Finset.sumEquiv.toEquiv
  have hσ (S : Finset P.Index) (T : Finset Q.Index) : σ.symm (S, T) = S.disjSum T :=
    Finset.sumEquiv_symm_apply (S, T)
  refine ⟨((Pi.basisFun (coprod P Q).baseAlg (coprod P Q).Index).ExteriorAlgebra.reindex
    σ).unitsSMul fun x ↦ Units.map (Int.castRingHom _).toMonoidHom (ε x.1 x.2), fun S T ↦ ?_⟩
  rw [hε, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, hσ, Units.smul_def,
    Units.smul_def, Units.coe_map]
  -- a unit of `ℤ` acts through its image in the algebra
  exact Int.cast_smul_eq_zsmul _ _ _

/-- The product map `⋀P ⊗[k] ⋀Q ⟶ ⋀(coprod P Q)`, `x ⊗ y ↦ inl_* x * inr_* y`, is bijective: in
the wedge bases it is `(⨁_S A) ⊗[k] (⨁_T B) ≅ ⨁_(S, T) A ⊗[k] B`. -/
private lemma lift_mul_bijective : Function.Bijective (TensorProduct.lift
    ((LinearMap.mul k _).compl₁₂ (formsMap (inl P Q)) (formsMap (inr P Q)))) := by
  obtain ⟨B, hB⟩ := exists_basis_mul P Q
  let bP := (Pi.basisFun P.baseAlg P.Index).ExteriorAlgebra
  let bQ := (Pi.basisFun Q.baseAlg Q.Index).ExteriorAlgebra
  let e₁ := TensorProduct.congr (bP.repr.restrictScalars k) (bQ.repr.restrictScalars k) ≪≫ₗ
    finsuppTensorFinsupp k k P.baseAlg Q.baseAlg _ _
  let e₂ := B.repr.symm.restrictScalars k
  let e := e₁ ≪≫ₗ e₂
  -- the value of `e₁` on the product of the forms `a • e_S` and `b • e_T`
  have he₁ (S : Finset P.Index) (T : Finset Q.Index) (a : P.baseAlg) (b : Q.baseAlg) :
      e₁ (bP.repr.symm (Finsupp.single S a) ⊗ₜ bQ.repr.symm (Finsupp.single T b)) =
        Finsupp.single (S, T) (a ⊗ₜ b) := by
    simp only [e₁, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply, finsuppTensorFinsupp_single]
  suffices h : TensorProduct.lift ((LinearMap.mul k _).compl₁₂ (formsMap (inl P Q))
      (formsMap (inr P Q))) = e.toLinearMap from h ▸ e.bijective
  refine TensorProduct.ext' fun x y ↦ ?_
  obtain ⟨u, rfl⟩ := bP.repr.symm.surjective x
  obtain ⟨v, rfl⟩ := bQ.repr.symm.surjective y
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | single S a =>
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add v₁ v₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    | single T b =>
      refine Eq.trans ?_ ((congrArg e₂ (he₁ S T a b)).trans (B.repr_symm_single _ _)).symm
      rw [hB, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        formsMap_apply, formsMap_apply, bP.repr_symm_single, bQ.repr_symm_single,
        ExteriorAlgebra.semilinearMap_smul, ExteriorAlgebra.semilinearMap_smul, smul_mul_smul_comm]
      -- the scalars: `(a ⊗ 1) * (1 ⊗ b) = a ⊗ b`
      exact congrArg (· • _) ((Algebra.TensorProduct.tmul_mul_tmul a 1 1 b).trans
        (by rw [mul_one, one_mul]))

/-- The `k`-linear map `⨁_j ⋀P ⟶ ⋀(coprod P Q)` sending `x` in the summand `j` to the product of
`x`, carried along `inl P Q`, with `b j`, carried along `inr P Q`. -/
noncomputable def formsProd {J : Type*} [DecidableEq J]
    (b : J → ExteriorAlgebra Q.baseAlg (Q.Index → Q.baseAlg)) :
    (⨁ _ : J, ExteriorAlgebra P.baseAlg (P.Index → P.baseAlg)) →ₗ[k]
      ExteriorAlgebra (coprod P Q).baseAlg ((coprod P Q).Index → (coprod P Q).baseAlg) :=
  DirectSum.toModule k J _ fun j ↦
    (LinearMap.mulRight k (ExteriorAlgebra.semilinearMap (inr P Q).mod (b j))).comp
      (formsMap (inl P Q))

/-- `formsProd P Q b` sends `x` in the summand `j` to `inl_* x * inr_* (b j)`. -/
@[simp]
theorem formsProd_of {J : Type*} [DecidableEq J]
    (b : J → ExteriorAlgebra Q.baseAlg (Q.Index → Q.baseAlg)) (j : J)
    (x : ExteriorAlgebra P.baseAlg (P.Index → P.baseAlg)) :
    formsProd P Q b (DirectSum.of _ j x) =
      ExteriorAlgebra.semilinearMap (inl P Q).mod x *
        ExteriorAlgebra.semilinearMap (inr P Q).mod (b j) := by
  rw [formsProd, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearMap.mulRight_apply, formsMap_apply]

/-- **Forms on a coproduct.** If `b` is a `k`-basis of the forms on `Q`, the forms on `coprod P Q`
are, through `formsProd`, the sums of products of forms on `P` with the forms `b j`, each in one
way. -/
theorem formsProd_bijective {J : Type*} [DecidableEq J]
    (b : Module.Basis J k (ExteriorAlgebra Q.baseAlg (Q.Index → Q.baseAlg))) :
    Function.Bijective (formsProd P Q b) := by
  let e := (finsuppLEquivDirectSum k (ExteriorAlgebra P.baseAlg (P.Index → P.baseAlg)) J).symm ≪≫ₗ
    (TensorProduct.equivFinsuppOfBasisRight b).symm
  have h : formsProd P Q b = (TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      (formsMap (inl P Q)) (formsMap (inr P Q)))).comp e.toLinearMap := by
    refine DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun x ↦ ?_
    have he : e (DirectSum.lof k J _ j x) = x ⊗ₜ b j := by
      rw [← finsuppLEquivDirectSum_single, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        TensorProduct.equivFinsuppOfBasisRight_symm_apply,
        Finsupp.sum_single_index (TensorProduct.zero_tmul _ (b j))]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, he, DirectSum.lof_eq_of, formsProd_of, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply', formsMap_apply, formsMap_apply]
  rw [h, LinearMap.coe_comp]
  exact (lift_mul_bijective P Q).comp e.bijective

end Forms

end TauCeti.CommAlgCat.HodgePair
