/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Basic
public import TauCeti.LinearAlgebra.RootSystem.Pi
import TauCeti.LinearAlgebra.Pi.Prod
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.WeightAction
import TauCeti.Logic.Equiv.Sigma

/-!
# The product of a root pairing with a torus

Let `P` be a root pairing on `M` and `N`, and let `T` and `T'` be modules in perfect duality. The
product of `P` with the torus `(T, T')` is the root pairing on `M × T` and `N × T'`, paired by
`⟨(x, a), (y, b)⟩ = ⟨x, y⟩ + ⟨a, b⟩`, whose roots and coroots are those of `P` in the first factor.

If `P` is the root datum of a split reductive group `G`, and `T` and `T'` are the character and
cocharacter lattices of a split torus `S`, this is the root datum of `G × S`.

## Main definitions

* `RootPairing.prodTorus`: the product of a root pairing with a torus.
* `RootPairing.prodTorusInl` and `RootPairing.prodTorusFst`: the morphisms from `P` to the product
  and back, given on weights by `x ↦ (x, 0)` and by the first projection.
* `RootPairing.Hom.prodTorus`: the morphism to a product with a torus given by a morphism `f` and by
  a linear map to `T` which kills the roots. On weights it is `x ↦ (f x, g x)`.
* `RootPairing.Equiv.prodTorus`: the equivalence of products given by an equivalence of root
  pairings and a linear isomorphism of the tori.
* `RootPairing.piOptionEquivProdTorus`: an orthogonal sum with one factor without roots, as the
  product of the sum of the other factors with a torus.
* `RootPairing.Base.prodTorus`: a base of `P` as a base of the product.

## Main results

* `RootPairing.Hom.eq_prodTorus`: every morphism to a product with a torus is of this form.
* `RootPairing.mem_corootKer_prodTorus`: a weight of the product is killed by every coroot exactly
  when its first component is.
* `RootPairing.isReduced_prodTorus` and `RootPairing.isValuedIn_prodTorus`: the product is reduced,
  or has its pairings in a subring, if this holds for `P`.

## References

* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §6.
-/

public section

open Function Set

namespace RootPairing

variable {ι ι₂ R M N M₂ N₂ T T' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']

/-- **The product of a root pairing with a torus**, that is with a pair of modules `(T, T')` in
perfect duality: the roots and coroots are those of `P`, in the first factor. -/
def prodTorus (P : RootPairing ι R M N) (p : T →ₗ[R] T' →ₗ[R] R) [p.IsPerfPair] :
    RootPairing ι R (M × T) (N × T') where
  toLinearMap := P.toLinearMap.compl₁₂ (.fst R M T) (.fst R N T') +
    p.compl₁₂ (.snd R M T) (.snd R N T')
  root := P.root.trans ⟨LinearMap.inl R M T, LinearMap.inl_injective⟩
  coroot := P.coroot.trans ⟨LinearMap.inl R N T', LinearMap.inl_injective⟩
  root_coroot_two i := by simp
  reflectionPerm := P.reflectionPerm
  reflectionPerm_root i j := by simp [reflection_apply]
  reflectionPerm_coroot i j := by simp [coreflection_apply]

variable (P : RootPairing ι R M N) (p : T →ₗ[R] T' →ₗ[R] R) [p.IsPerfPair]

@[simp]
theorem prodTorus_toLinearMap_apply (x : M × T) (y : N × T') :
    (P.prodTorus p).toLinearMap x y = P.toLinearMap x.1 y.1 + p x.2 y.2 :=
  (rfl)

@[simp]
theorem prodTorus_root (i : ι) : (P.prodTorus p).root i = (P.root i, 0) :=
  (rfl)

@[simp]
theorem prodTorus_coroot (i : ι) : (P.prodTorus p).coroot i = (P.coroot i, 0) :=
  (rfl)

@[simp]
theorem prodTorus_reflectionPerm : (P.prodTorus p).reflectionPerm = P.reflectionPerm :=
  (rfl)

/-- The dual of the product with a torus is the product of the dual with the dual torus. -/
@[simp]
theorem flip_prodTorus : (P.prodTorus p).flip = P.flip.prodTorus p.flip :=
  (rfl)

/-- The morphism from `P` to its product with a torus, given on weights by `x ↦ (x, 0)` and on
coweights by the first projection. -/
def prodTorusInl : P.Hom (P.prodTorus p) where
  weightMap := .inl R M T
  coweightMap := .fst R N T'
  indexEquiv := .refl ι
  weight_coweight_transpose := by ext <;> simp
  root_weightMap := by ext <;> simp
  coroot_coweightMap := by ext; simp

@[simp]
theorem prodTorusInl_weightMap : (P.prodTorusInl p).weightMap = .inl R M T :=
  (rfl)

@[simp]
theorem prodTorusInl_coweightMap : (P.prodTorusInl p).coweightMap = .fst R N T' :=
  (rfl)

@[simp]
theorem prodTorusInl_indexEquiv : (P.prodTorusInl p).indexEquiv = .refl ι :=
  (rfl)

/-- The morphism from the product of `P` with a torus to `P`, given on weights by the first
projection and on coweights by `y ↦ (y, 0)`. -/
def prodTorusFst : (P.prodTorus p).Hom P where
  weightMap := .fst R M T
  coweightMap := .inl R N T'
  indexEquiv := .refl ι
  weight_coweight_transpose := by ext <;> simp
  root_weightMap := by ext; simp
  coroot_coweightMap := by ext <;> simp

@[simp]
theorem prodTorusFst_weightMap : (P.prodTorusFst p).weightMap = .fst R M T :=
  (rfl)

@[simp]
theorem prodTorusFst_coweightMap : (P.prodTorusFst p).coweightMap = .inl R N T' :=
  (rfl)

@[simp]
theorem prodTorusFst_indexEquiv : (P.prodTorusFst p).indexEquiv = .refl ι :=
  (rfl)

/-- The morphisms from `P` to its product with a torus and back compose to the identity. -/
@[simp]
theorem prodTorusFst_comp_prodTorusInl : (P.prodTorusFst p).comp (P.prodTorusInl p) = .id P := by
  ext <;> simp

/-- The roots and coroots of the product with a torus pair as those of `P`. -/
@[simp]
theorem prodTorus_pairing (i j : ι) : (P.prodTorus p).pairing i j = P.pairing i j := by
  simp [← root_coroot_eq_pairing]

/-- A weight of the product with a torus is killed by every coroot exactly when its first component
is. -/
@[simp↓]
theorem mem_corootKer_prodTorus {x : M × T} :
    x ∈ (P.prodTorus p).corootKer ↔ x.1 ∈ P.corootKer :=
  ((P.prodTorusFst p).weightMap_mem_corootKer_iff).symm

/-- The product of a reduced root pairing with a torus is reduced. -/
instance isReduced_prodTorus [P.IsReduced] : (P.prodTorus p).IsReduced :=
  (P.prodTorusFst p).isReduced_source

/-- If the pairings of `P` lie in a coefficient ring `S`, then so do those of its product with a
torus. -/
instance isValuedIn_prodTorus (S : Type*) [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.prodTorus p).IsValuedIn S :=
  (P.prodTorusFst p).isValuedIn_source S

@[simp]
theorem prodTorus_pairingIn (S : Type*) [CommRing S] [Algebra S R] [P.IsValuedIn S] (i j : ι) :
    (P.prodTorus p).pairingIn S i j = P.pairingIn S i j :=
  (P.prodTorusInl p).pairingIn_indexEquiv S i j

/-! ### Morphisms to a product with a torus -/

namespace Hom

variable {P} {Q : RootPairing ι₂ R M₂ N₂} (f : P.Hom Q) (g : M →ₗ[R] T) (g' : T' →ₗ[R] N)
  (hg : ∀ x t, p (g x) t = P.toLinearMap x (g' t)) (hroot : ∀ i, g (P.root i) = 0)

/-- The morphism to the product of `Q` with a torus given by a morphism `f : P → Q` and by a linear
map `g : M → T` which kills the roots and has a transpose `g' : T' → N`. On weights it is
`x ↦ (f x, g x)`, and on coweights it is `(y, t) ↦ f y + g' t`. -/
def prodTorus : P.Hom (Q.prodTorus p) where
  weightMap := f.weightMap.prod g
  coweightMap := f.coweightMap.coprod g'
  indexEquiv := f.indexEquiv
  weight_coweight_transpose := by
    ext y x
    · simpa using LinearMap.congr_fun (f.weight_coweight_transpose_apply P Q y) x
    · simp [hg]
  root_weightMap := by ext i <;> simp [hroot, Hom.root_weightMap_apply]
  coroot_coweightMap := by ext i; simp [Hom.coroot_coweightMap_apply]

@[simp]
theorem prodTorus_weightMap : (f.prodTorus p g g' hg hroot).weightMap = f.weightMap.prod g :=
  (rfl)

@[simp]
theorem prodTorus_coweightMap :
    (f.prodTorus p g g' hg hroot).coweightMap = f.coweightMap.coprod g' :=
  (rfl)

@[simp]
theorem prodTorus_indexEquiv : (f.prodTorus p g g' hg hroot).indexEquiv = f.indexEquiv :=
  (rfl)

/-- The morphism to the product with a torus given by `f` and `g` has first component `f`. -/
@[simp]
theorem prodTorusFst_comp_prodTorus :
    (Q.prodTorusFst p).comp (f.prodTorus p g g' hg hroot) = f := by
  ext <;> simp

/-- Every morphism to a product with a torus is given by its first component and its component in
the torus. -/
theorem eq_prodTorus (h : P.Hom (Q.prodTorus p)) :
    h = ((Q.prodTorusFst p).comp h).prodTorus p (.snd R M₂ T ∘ₗ h.weightMap)
      (h.coweightMap ∘ₗ .inr R N₂ T')
      (fun x t ↦ by
        simpa using LinearMap.congr_fun (h.weight_coweight_transpose_apply P _ (0, t)) x)
      (fun i ↦ by simp [h.root_weightMap_apply]) := by
  ext <;> simp

end Hom

/-! ### Equivalences -/

namespace Equiv

variable {P} {Q : RootPairing ι₂ R M₂ N₂} {U U' : Type*} [AddCommGroup U] [Module R U]
  [AddCommGroup U'] [Module R U'] (e : P.Equiv Q) (q : U →ₗ[R] U' →ₗ[R] R) [q.IsPerfPair]
  (f : T ≃ₗ[R] U)

/-- **An equivalence of root pairings and an isomorphism of tori** give an equivalence of the
products. The isomorphism of tori is given by the isomorphism `f` of their characters. -/
noncomputable def prodTorus : (P.prodTorus p).Equiv (Q.prodTorus q) :=
  ofWeightEquiv _ _ (e.weightEquiv.prodCongr f) e.indexEquiv
    (fun i ↦ by simpa using e.toHom.root_weightMap_apply _ _ i)
    (fun i x ↦ by simpa [coroot'] using e.toHom.coroot'_weightMap i x.1)

@[simp]
theorem prodTorus_weightEquiv :
    (e.prodTorus p q f).weightEquiv = e.weightEquiv.prodCongr f :=
  weightEquiv_ofWeightEquiv ..

@[simp]
theorem prodTorus_weightMap_apply (x : M × T) :
    (e.prodTorus p q f).weightMap x = (e.weightMap x.1, f x.2) := by
  rw [← weightEquiv_apply, prodTorus_weightEquiv, LinearEquiv.prodCongr_apply, weightEquiv_apply]

/-- On coweights, the equivalence of products acts by `e` on the first component and by the
transpose of `f` on the second. -/
@[simp]
theorem prodTorus_coweightMap_apply (y : N₂ × U') :
    (e.prodTorus p q f).coweightMap y =
      (e.coweightMap y.1, p.flip.toPerfPair.symm (q.flip y.2 ∘ₗ f.toLinearMap)) := by
  refine (P.prodTorus p).flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
  have h := (e.prodTorus p q f).toLinearMap_weightEquiv x y
  have he := e.toLinearMap_weightEquiv x.1 y.1
  simp_all

@[simp]
theorem prodTorus_indexEquiv : (e.prodTorus p q f).indexEquiv = e.indexEquiv :=
  indexEquiv_ofWeightEquiv ..

variable (P) in
/-- The identities of a root pairing and of a torus give the identity of the product. -/
@[simp]
theorem prodTorus_id : (Equiv.id P).prodTorus p p (.refl R T) = Equiv.id (P.prodTorus p) :=
  weightEquiv_injective <| LinearEquiv.ext fun x ↦ by simp

/-- The equivalence given by the inverses of an equivalence of root pairings and of an isomorphism
of tori is the inverse of the equivalence of the products. -/
@[simp]
theorem prodTorus_symm :
    (Equiv.symm _ _ e).prodTorus q p f.symm = Equiv.symm _ _ (e.prodTorus p q f) :=
  weightEquiv_injective <| LinearEquiv.ext fun x ↦ by simp

/-- The equivalence given by composites of equivalences of root pairings and of isomorphisms of tori
is the composite of the equivalences of the products. This is not a simp lemma: the pairing `q` of
the torus in the middle does not occur on its left-hand side. -/
theorem prodTorus_comp {ι₃ M₃ N₃ V V' : Type*} [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃]
    [Module R N₃] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    {S : RootPairing ι₃ R M₃ N₃} (s : V →ₗ[R] V' →ₗ[R] R) [s.IsPerfPair] (g : Q.Equiv S)
    (f' : U ≃ₗ[R] V) :
    (Equiv.comp g e).prodTorus p s (f.trans f') =
      Equiv.comp (g.prodTorus q s f') (e.prodTorus p q f) :=
  weightEquiv_injective <| LinearEquiv.ext fun x ↦ by simp

end Equiv

/-! ### Orthogonal sums with a torus as one factor -/

section PiOption

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [NeZero (2 : R)] {ι M N : Option κ → Type*}
  [∀ o, AddCommGroup (M o)] [∀ o, Module R (M o)] [∀ o, AddCommGroup (N o)] [∀ o, Module R (N o)]
  (P : ∀ o, RootPairing (ι o) R (M o) (N o)) [IsEmpty (ι none)]
  (q : M none →ₗ[R] T' →ₗ[R] R) [q.IsPerfPair]

/-- **An orthogonal sum with a factor without roots** is the product of the orthogonal sum of the
other factors with a torus. The factor without roots has the index `none`. Its coweights may be
replaced by any module `T'` in perfect pairing `q` with its weights. -/
noncomputable def piOptionEquivProdTorus :
    (pi P).Equiv ((pi fun k ↦ P (some k)).prodTorus q) :=
  Equiv.ofWeightEquiv _ _
    ((LinearEquiv.piOptionEquivProd R).trans (LinearEquiv.prodComm R (M none) _))
    (_root_.Equiv.sigmaOptionEquivOfSome ι ‹_›)
    (by
      rintro ⟨_ | k, i⟩
      · exact isEmptyElim i
      · simp [LinearEquiv.piOptionEquivProd_single_some, -LinearEquiv.piOptionEquivProd_apply])
    (by
      rintro ⟨_ | k, i⟩ x
      · exact isEmptyElim i
      · simp [coroot'])

@[simp]
theorem piOptionEquivProdTorus_weightMap_apply (x : ∀ o, M o) :
    (piOptionEquivProdTorus P q).weightMap x = (fun k ↦ x (some k), x none) := by
  rw [← Equiv.weightEquiv_apply, piOptionEquivProdTorus, Equiv.weightEquiv_ofWeightEquiv]
  simp

/-- On coweights, the component at `some k` is unchanged. -/
@[simp]
theorem piOptionEquivProdTorus_coweightMap_apply_some (y : (∀ k, N (some k)) × T') (k : κ) :
    (piOptionEquivProdTorus P q).coweightMap y (some k) = y.1 k := by
  refine (P (some k)).flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
  have h := (piOptionEquivProdTorus P q).toLinearMap_weightEquiv (Pi.single (some k) x) y
  have hx : (fun l ↦ (Pi.single (some k) x : ∀ o, M o) (some l)) = Pi.single k x := by
    simpa using LinearEquiv.piOptionEquivProd_single_some R k x
  rw [Equiv.weightEquiv_apply, piOptionEquivProdTorus_weightMap_apply, hx] at h
  simpa using h.symm

/-- On coweights, the component at `none` is the coweight of the factor without roots which has the
same pairing with every weight. -/
@[simp]
theorem piOptionEquivProdTorus_coweightMap_apply_none (y : (∀ k, N (some k)) × T') :
    (piOptionEquivProdTorus P q).coweightMap y none =
      (P none).flip.toPerfPair.symm (q.flip y.2) := by
  refine (P none).flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
  have h := (piOptionEquivProdTorus P q).toLinearMap_weightEquiv (Pi.single none x) y
  simp_all

@[simp]
theorem piOptionEquivProdTorus_indexEquiv_mk (k : κ) (i : ι (some k)) :
    (piOptionEquivProdTorus P q).indexEquiv ⟨some k, i⟩ = ⟨k, i⟩ := by
  rw [piOptionEquivProdTorus, Equiv.indexEquiv_ofWeightEquiv,
    _root_.Equiv.sigmaOptionEquivOfSome_mk_some]

end PiOption

/-! ### Bases -/

variable {P}

/-- A base of `P` is a base of the product of `P` with a torus. -/
def Base.prodTorus (b : P.Base) : (P.prodTorus p).Base where
  support := b.support
  linearIndepOn_root := LinearIndependent.map' b.linearIndepOn_root (LinearMap.inl R M T)
    (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)
  linearIndepOn_coroot := LinearIndependent.map' b.linearIndepOn_coroot (LinearMap.inl R N T')
    (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)
  root_mem_or_neg_mem i := by
    have h : (P.prodTorus p).root '' b.support = (P.root '' b.support) ×ˢ {0} := by
      simp [prod_singleton, image_image]
    rw [h, AddSubmonoid.closure_prod_zero]
    simpa [AddSubmonoid.mem_prod] using b.root_mem_or_neg_mem i
  coroot_mem_or_neg_mem i := by
    have h : (P.prodTorus p).coroot '' b.support = (P.coroot '' b.support) ×ˢ {0} := by
      simp [prod_singleton, image_image]
    rw [h, AddSubmonoid.closure_prod_zero]
    simpa [AddSubmonoid.mem_prod] using b.coroot_mem_or_neg_mem i

@[simp]
theorem Base.prodTorus_support (b : P.Base) : (b.prodTorus p).support = b.support :=
  (rfl)

end RootPairing
