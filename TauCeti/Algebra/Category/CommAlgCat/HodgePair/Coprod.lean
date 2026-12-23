/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.DirectSum.Module
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basis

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
* `TauCeti.CommAlgCat.HodgePair.coprodCorepresentableBy P Q`: `coprod P Q` corepresents
  `coyoneda.obj (op P) ⨯ coyoneda.obj (op Q)`, with `coprodCorepresentableBy_homEquiv`.
* `TauCeti.CommAlgCat.HodgePair.formsBasis X`: over a field `K`, the `K`-basis `aᵢ • e_S` of the
  forms `⋀_A A^ι` built from a `K`-basis `a` of `A` and the wedge basis `e_S`.
* `TauCeti.CommAlgCat.HodgePair.bijective_formsProd`: over a field, every form on `coprod P Q` is,
  in exactly one way, a sum of products of a form on `P` with a form of the basis
  `formsBasis Q` of the forms on `Q` (`TauCeti.CommAlgCat.HodgePair.formsProd`).

## Provenance

Adapted from `New.Variety.coprodTest`, `New.Variety.coprodInl`, `New.Variety.coprodInr` and
`New.Variety.bijective_pointMap_coprod`, and from the forms part of
`New.Variety.exists_basis_forms_lerayHirsch`, in `src/Lib/Cohomology/Hodge/Kunneth.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Limits Opposite TensorProduct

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
noncomputable abbrev inlAlg : P.baseAlg ⟶ (coprod P Q).baseAlg :=
  _root_.CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := P.baseAlg)
    (B := Q.baseAlg))

/-- On algebras, the inclusion `B ⟶ A ⊗[k] B`, `b ↦ 1 ⊗ b`. -/
noncomputable abbrev inrAlg : Q.baseAlg ⟶ (coprod P Q).baseAlg :=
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
theorem inl_mod_single (i : P.Index) :
    (inl P Q).mod (Pi.single i 1) = Pi.single (toLex (Sum.inl i)) 1 :=
  (congrArg (inl P Q).mod (Pi.basisFun_apply P.baseAlg P.Index i).symm).trans
    ((Pi.basisFun P.baseAlg P.Index).semilinearMapEquivFun_symm_apply_basis _ _ _ i)

/-- `inr P Q` sends the basis vector `e_i` to `e_(inr i)`. -/
theorem inr_mod_single (i : Q.Index) :
    (inr P Q).mod (Pi.single i 1) = Pi.single (toLex (Sum.inr i)) 1 :=
  (congrArg (inr P Q).mod (Pi.basisFun_apply Q.baseAlg Q.Index i).symm).trans
    ((Pi.basisFun Q.baseAlg Q.Index).semilinearMapEquivFun_symm_apply_basis _ _ _ i)

section Desc

variable {P Q} {R : HodgePair k}

/-- On algebras, the product map `A ⊗[k] B ⟶ C`, `a ⊗ b ↦ f a * g b`, of the components of
`f : P ⟶ R` and `g : Q ⟶ R`. -/
noncomputable abbrev coprodDescAlg (f : P ⟶ R) (g : Q ⟶ R) : (coprod P Q).baseAlg ⟶ R.baseAlg :=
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
theorem coprodDesc_mod_single (f : P ⟶ R) (g : Q ⟶ R) (j : (coprod P Q).Index) :
    (coprodDesc f g).mod (Pi.single j 1) =
      Sum.elim (fun i ↦ f.mod (Pi.single i 1)) (fun i ↦ g.mod (Pi.single i 1)) (ofLex j) :=
  (congrArg (coprodDesc f g).mod
      (Pi.basisFun_apply (coprod P Q).baseAlg (coprod P Q).Index j).symm).trans
    ((Pi.basisFun _ _).semilinearMapEquivFun_symm_apply_basis _ _ _ j)

@[reassoc (attr := simp)]
theorem inl_coprodDesc (f : P ⟶ R) (g : Q ⟶ R) : inl P Q ≫ coprodDesc f g = f := by
  refine hom_ext (_root_.CommAlgCat.hom_ext ?_) fun i ↦ ?_
  · exact Algebra.TensorProduct.productMap_left f.alg.hom g.alg.hom
  · rw [comp_mod_apply, inl_mod_single]
    exact coprodDesc_mod_single f g (toLex (Sum.inl i))

@[reassoc (attr := simp)]
theorem inr_coprodDesc (f : P ⟶ R) (g : Q ⟶ R) : inr P Q ≫ coprodDesc f g = g := by
  refine hom_ext (_root_.CommAlgCat.hom_ext ?_) fun i ↦ ?_
  · exact Algebra.TensorProduct.productMap_right f.alg.hom g.alg.hom
  · rw [comp_mod_apply, inr_mod_single]
    exact coprodDesc_mod_single f g (toLex (Sum.inr i))

/-- Two morphisms out of `coprod P Q` agree if they agree after `inl P Q` and after `inr P Q`. -/
theorem coprod_hom_ext {φ ψ : coprod P Q ⟶ R} (h₁ : inl P Q ≫ φ = inl P Q ≫ ψ)
    (h₂ : inr P Q ≫ φ = inr P Q ≫ ψ) : φ = ψ := by
  refine hom_ext (_root_.CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_)) fun j ↦ ?_
  · exact congrArg (fun h ↦ h.alg.hom) h₁
  · exact congrArg (fun h ↦ h.alg.hom) h₂
  · rcases j with i | i
    · have h := congrArg (fun h ↦ h.mod (Pi.single i 1)) h₁
      simp only [comp_mod_apply, inl_mod_single] at h
      exact h
    · have h := congrArg (fun h ↦ h.mod (Pi.single i 1)) h₂
      simp only [comp_mod_apply, inr_mod_single] at h
      exact h

end Desc

/-- `coprod P Q` corepresents the product of the functors corepresented by `P` and `Q`: a
morphism `φ : coprod P Q ⟶ R` corresponds to the pair `(inl P Q ≫ φ, inr P Q ≫ φ)`. -/
noncomputable def coprodCorepresentableBy :
    (coyoneda.obj (op P) ⨯ coyoneda.obj (op Q)).CorepresentableBy (coprod P Q) where
  homEquiv {R} :=
    { toFun φ := FunctorToTypes.prodMk (F := coyoneda.obj (op P)) (G := coyoneda.obj (op Q))
        (inl P Q ≫ φ) (inr P Q ≫ φ)
      invFun z := coprodDesc ((Limits.prod.fst (X := coyoneda.obj (op P))).app R z)
        ((Limits.prod.snd (X := coyoneda.obj (op P))).app R z)
      left_inv φ := coprod_hom_ext
        (by rw [inl_coprodDesc]; exact FunctorToTypes.prodMk_fst _ _)
        (by rw [inr_coprodDesc]; exact FunctorToTypes.prodMk_snd _ _)
      right_inv z := FunctorToTypes.prod_ext' _ _ _ _ _
        ((FunctorToTypes.prodMk_fst _ _).trans (inl_coprodDesc _ _))
        ((FunctorToTypes.prodMk_snd _ _).trans (inr_coprodDesc _ _)) }
  homEquiv_comp φ g := by
    dsimp only [Equiv.coe_fn_mk]
    refine FunctorToTypes.prod_ext' _ _ _ _ _ ?_ ?_
    · refine (FunctorToTypes.prodMk_fst _ _).trans <| (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φ) (FunctorToTypes.prodMk_fst (F := coyoneda.obj (op P))
          (G := coyoneda.obj (op Q)) (inl P Q ≫ g) (inr P Q ≫ g)).symm).trans ?_)
      exact (NatTrans.naturality_apply
        (Limits.prod.fst (X := coyoneda.obj (op P)) (Y := coyoneda.obj (op Q))) φ _).symm
    · refine (FunctorToTypes.prodMk_snd _ _).trans <| (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φ) (FunctorToTypes.prodMk_snd (F := coyoneda.obj (op P))
          (G := coyoneda.obj (op Q)) (inl P Q ≫ g) (inr P Q ≫ g)).symm).trans ?_)
      exact (NatTrans.naturality_apply
        (Limits.prod.snd (X := coyoneda.obj (op P)) (Y := coyoneda.obj (op Q))) φ _).symm

/-- The corepresentation sends `φ : coprod P Q ⟶ R` to the pair `(inl P Q ≫ φ, inr P Q ≫ φ)`. -/
theorem coprodCorepresentableBy_homEquiv {R : HodgePair k} (φ : coprod P Q ⟶ R) :
    (coprodCorepresentableBy P Q).homEquiv φ =
      FunctorToTypes.prodMk (F := coyoneda.obj (op P)) (G := coyoneda.obj (op Q))
        (inl P Q ≫ φ) (inr P Q ≫ φ) :=
  (rfl)

section Forms

/-! ### Forms on a coproduct -/

/-- The inclusion `P.Index ↪o (coprod P Q).Index`. -/
private noncomputable def inlEmb : P.Index ↪o (coprod P Q).Index :=
  OrderEmbedding.ofStrictMono (fun i ↦ toLex (Sum.inl i)) fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.2 h

/-- The inclusion `Q.Index ↪o (coprod P Q).Index`. -/
private noncomputable def inrEmb : Q.Index ↪o (coprod P Q).Index :=
  OrderEmbedding.ofStrictMono (fun i ↦ toLex (Sum.inr i)) fun _ _ h ↦ Sum.Lex.inr_lt_inr_iff.2 h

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
  have h : Disjoint (S.map (inlEmb P Q).toEmbedding) (T.map (inrEmb P Q).toEmbedding) :=
    Finset.disjoint_map_inl_map_inr S T
  -- the disjoint union of the two images is the disjoint sum, by definition of `Finset.disjSum`
  have h_union : (S.map (inlEmb P Q).toEmbedding).disjUnion (T.map (inrEmb P Q).toEmbedding) h =
      S.disjSum T := rfl
  rw [← h_union]
  exact ⟨_, ExteriorAlgebra.basis_mul_of_disjoint (I := (coprod P Q).Index) _ ⟨_, rfl⟩
    ⟨_, rfl⟩ h⟩

end Forms

section Field

open DirectSum

variable {K : Type u} [Field K]

/-- The `K`-basis `a_i • e_S` of the forms `⋀_A A^ι` on a Hodge pair `X = (A, A^ι)` over a field
`K`, built from a `K`-basis `a` of `A` and the wedge basis `e_S` of `⋀_A A^ι` over `A`. -/
noncomputable def formsBasis (X : HodgePair K) :
    Module.Basis (Module.Basis.ofVectorSpaceIndex K X.baseAlg × Finset X.Index) K
      (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :=
  (Module.Basis.ofVectorSpace K X.baseAlg).smulTower (Pi.basisFun X.baseAlg X.Index).ExteriorAlgebra

variable (P Q : HodgePair K)

/-- The `K`-linear map `⨁_j ⋀P ⟶ ⋀(coprod P Q)` sending `x` in the summand `j` to the product of
`x`, carried along `inl P Q`, with `b j`, carried along `inr P Q`. -/
noncomputable def formsProd {J : Type*} [DecidableEq J]
    (b : J → ExteriorAlgebra Q.baseAlg (Q.Index → Q.baseAlg)) :
    (⨁ _ : J, ExteriorAlgebra P.baseAlg (P.Index → P.baseAlg)) →ₗ[K]
      ExteriorAlgebra (coprod P Q).baseAlg ((coprod P Q).Index → (coprod P Q).baseAlg) :=
  DirectSum.toModule K J _ fun j ↦
    { toFun x := ExteriorAlgebra.semilinearMap (inl P Q).mod x *
        ExteriorAlgebra.semilinearMap (inr P Q).mod (b j)
      map_add' x y := by rw [map_add, add_mul]
      map_smul' r x := by
        -- `inl P Q` is a map of `K`-algebras, so it fixes the scalars from `K`
        rw [← algebraMap_smul P.baseAlg r x, ExteriorAlgebra.semilinearMap_smul, RingHom.id_apply,
          smul_mul_assoc, ← algebraMap_smul (coprod P Q).baseAlg r]
        exact congrArg (· • _) ((inl P Q).alg.hom.commutes r) }

/-- `formsProd P Q b` sends `x` in the summand `j` to `inl_* x * inr_* (b j)`. -/
theorem formsProd_lof {J : Type*} [DecidableEq J]
    (b : J → ExteriorAlgebra Q.baseAlg (Q.Index → Q.baseAlg)) (j : J)
    (x : ExteriorAlgebra P.baseAlg (P.Index → P.baseAlg)) :
    formsProd P Q b (DirectSum.lof K J _ j x) =
      ExteriorAlgebra.semilinearMap (inl P Q).mod x *
        ExteriorAlgebra.semilinearMap (inr P Q).mod (b j) := by
  unfold formsProd
  rw [DirectSum.toModule_lof]
  -- the summand map is a bundled linear map whose underlying function is the product above
  rfl

open scoped Classical in
/-- **Forms on a coproduct.** Over a field `K`, the forms on `coprod P Q` are, through
`formsProd`, the sums of products of forms on `P` with the basis `formsBasis Q` of the forms on
`Q`, each in one way. -/
theorem bijective_formsProd : Function.Bijective (formsProd P Q (formsBasis Q)) := by
  classical
  choose ε hε using exists_semilinearMap_inl_mul_inr P Q
  -- index the `K`-basis of `⨁_j ⋀P` by `(j, (i', S))` and that of `⋀(coprod P Q)` by
  -- `((i', i), U)`, using the tensor product basis of `A ⊗[K] B`
  let B₁ := (Finsupp.basis fun _ : Module.Basis.ofVectorSpaceIndex K Q.baseAlg × Finset Q.Index ↦
    formsBasis P).map (finsuppLEquivDirectSum K _ _)
  let a : Module.Basis _ K (coprod P Q).baseAlg :=
    (Module.Basis.ofVectorSpace K P.baseAlg).tensorProduct (Module.Basis.ofVectorSpace K Q.baseAlg)
  let B₂ := a.smulTower (Pi.basisFun (coprod P Q).baseAlg (coprod P Q).Index).ExteriorAlgebra
  let σ : (Σ _ : Module.Basis.ofVectorSpaceIndex K Q.baseAlg × Finset Q.Index,
      Module.Basis.ofVectorSpaceIndex K P.baseAlg × Finset P.Index) ≃
      (Module.Basis.ofVectorSpaceIndex K P.baseAlg × Module.Basis.ofVectorSpaceIndex K Q.baseAlg) ×
        Finset (coprod P Q).Index :=
    { toFun x := ((x.2.1, x.1.1), x.2.2.disjSum x.1.2)
      invFun y := ⟨(y.1.2, y.2.toRight), (y.1.1, y.2.toLeft)⟩
      left_inv := by rintro ⟨⟨i, T⟩, i', S⟩; simp
      right_inv := by rintro ⟨⟨i', i⟩, U⟩; exact Prod.ext rfl Finset.toLeft_disjSum_toRight }
  let w : (Module.Basis.ofVectorSpaceIndex K P.baseAlg ×
      Module.Basis.ofVectorSpaceIndex K Q.baseAlg) × Finset (coprod P Q).Index → Kˣ :=
    fun y ↦ Units.map (Int.castRingHom K).toMonoidHom (ε (σ.symm y).2.2 (σ.symm y).1.2)
  suffices h : formsProd P Q (formsBasis Q) = (B₁.equiv (B₂.unitsSMul w) σ).toLinearMap by
    rw [h]
    exact (B₁.equiv (B₂.unitsSMul w) σ).bijective
  refine B₁.ext fun ⟨⟨i, T⟩, i', S⟩ ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
  simp only [B₁, B₂, a, w, σ, Module.Basis.map_apply, Finsupp.coe_basis,
    finsuppLEquivDirectSum_single, formsProd_lof, formsBasis, Module.Basis.smulTower_apply,
    ExteriorAlgebra.semilinearMap_smul, smul_mul_smul_comm, hε, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk]
  rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]
  -- `S.disjSum T` is a finset of `P.Index ⊕ Q.Index` read in `(coprod P Q).Index`, so `rw` cannot
  -- see through the basis vector it indexes: take the value of the basis by `congrArg`, then
  -- generalize the basis vector
  refine Eq.trans ?_ (congrArg (_ • ·) (Module.Basis.smulTower_apply _ _ ((i', i), _)).symm)
  dsimp only
  generalize (Pi.basisFun (coprod P Q).baseAlg (coprod P Q).Index).ExteriorAlgebra (S.disjSum T) = e
  -- the scalars: `(a ⊗ 1) * (1 ⊗ b) = a ⊗ b`, which is the tensor product basis vector
  have hxy : ((inl P Q).alg.hom (Module.Basis.ofVectorSpace K P.baseAlg i') *
      (inr P Q).alg.hom (Module.Basis.ofVectorSpace K Q.baseAlg i) : (coprod P Q).baseAlg) =
      a (i', i) :=
    ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])).trans
      (Module.Basis.tensorProduct_apply _ _ _ _).symm
  -- the sign: a unit of `ℤ` acts through its image in `K`
  have hu (v : ExteriorAlgebra (coprod P Q).baseAlg ((coprod P Q).Index → (coprod P Q).baseAlg)) :
      Units.map (Int.castRingHom K).toMonoidHom (ε S T) • v = ε S T • v := by
    rw [Units.smul_def, Units.smul_def, Units.coe_map]
    exact Int.cast_smul_eq_zsmul K _ v
  exact (congrArg (· • (ε S T • e)) hxy).trans ((smul_comm _ _ _).trans (hu _).symm)

end Field

end TauCeti.CommAlgCat.HodgePair
