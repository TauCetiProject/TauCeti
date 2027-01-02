/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Singular chains with coefficients in a ring, on elements

For a ring `k`, the simplicial singular chain complex with coefficients in `k` is the complex of
`k`-modules whose `n`-chains are the formal `k`-combinations of singular `n`-simplices.  This file
gives the element-level interface to it: the chain `simplexChain σ a` of a simplex with a
coefficient, the extensionality of linear maps out of the chains (and, for coefficients in a ring
isomorphic to `ℤ`, of additive maps), the linear map with prescribed values on simplices, the
push-forward and the boundary of a simplex, the inclusion of the chains of a subcomplex of the
singular simplicial set, the chains of points, paths and maps from standard simplices
(`TauCeti.pointChain`, `TauCeti.pathChain`, `TauCeti.simplexMapChain`), and the augmentation, the
sum of the coefficients of a `0`-chain, natural and vanishing on boundaries.

## Main definitions

* `TauCeti.singularChains k`: the simplicial singular chain complex functor with coefficients in
  the ring `k`.
* `TauCeti.simplexChain σ a`: the chain of a singular simplex `σ` with coefficient `a`.
* `TauCeti.chainsDesc f`: the linear map out of the singular `n`-chains with the given values on
  singular simplices.
* `TauCeti.singularAugment k X`: the augmentation of the simplicial singular chains.
* `ContinuousMap.singularHomologyMap`: the induced linear map on singular homology.
* `TauCeti.singularChainsAugmentation k X`: the augmentation, as a chain map to `k` in degree `0`.

## Main results

* `TauCeti.singularHomologyFunctor_obj_obj`: singular homology with coefficients in `k` is the
  homology of `singularChains k`.
* `ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`: the induced linear map is
  the map of the singular homology functor.
* `TauCeti.flat_singularChains_X`: the singular chain modules over a commutative ring are flat.
* `TauCeti.quasiIso_singularChains_map_iff`: a map is a quasi-isomorphism on singular chains
  exactly when it is an isomorphism on singular homology in every degree.
* `TauCeti.subsingleton_singularChains_homology_iff_of_isIso`: a homology isomorphism identifies
  the vanishing of the homology of the chains of its source and target.
* `TauCeti.singularChains_linearMap_ext`, `TauCeti.singularChains_addMonoidHom_ext`: linear maps,
  and additive maps out of the chains with coefficients in a ring isomorphic to `ℤ`, are
  determined on simplices.
* `TauCeti.singularChains_d_simplexChain`: the boundary of a simplex.
* `TauCeti.singularAugment_map`, `TauCeti.singularAugment_d`: the augmentation is natural and
  vanishes on boundaries.
* `ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map`: singular homology maps are the
  homology maps of the singular simplicial sets.
* `ContinuousMap.singularHomologyMap_iterate`: the iterates of a self-map act on singular homology
  by the powers of its action.
* `Homeomorph.singularHomologyMap_symm_apply_apply`,
  `Homeomorph.singularHomologyMap_apply_symm_apply`: the maps induced by a homeomorphism and by its
  inverse are mutually inverse.
* `Homeomorph.isOfFinAddOrder_singularHomologyMap_iff`: a homeomorphism preserves and reflects
  finite order of singular homology classes.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

universe u

namespace TauCeti

variable (k : Type u) [Ring k]

/-- The **simplicial singular chain complex** functor with coefficients in the ring `k`. -/
abbrev singularChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)

/-- The singular chain modules `Cₙ(X; R)` with coefficients in a commutative ring `R` are flat
`R`-modules (`SSet.flat_chainComplex_X`). -/
instance flat_singularChains_X (R : Type u) [CommRing R] (X : TopCat.{u}) (n : ℕ) :
    Module.Flat R (((singularChains R).obj X).X n) :=
  SSet.flat_chainComplex_X (TopCat.toSSet.obj X) (ModuleCat.of R R) n

/-- Singular homology with coefficients in `k` is, by definition, the homology of the simplicial
singular chains `singularChains k`. -/
theorem singularHomologyFunctor_obj_obj (X : TopCat.{u}) (i : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj X =
      ((singularChains k).obj X).homology i :=
  rfl

/-- A map induces a quasi-isomorphism of singular chains with coefficients in `k` exactly when it
induces an isomorphism on singular homology with coefficients in `k` in every degree. -/
theorem quasiIso_singularChains_map_iff {X Y : TopCat.{u}} (f : X ⟶ Y) :
    QuasiIso ((singularChains k).map f) ↔
      ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map f) :=
  -- As in `singularHomologyFunctor_obj_obj`, singular homology is by definition the homology of
  -- the singular chains.
  (quasiIso_iff _).trans (forall_congr' fun n ↦ quasiIsoAt_iff_isIso_homologyMap _ n)

/-- A map inducing an isomorphism on singular homology with coefficients in `k` in degree `i`
identifies the vanishing of the degree-`i` homology of the chains of its source and target. -/
theorem subsingleton_singularChains_homology_iff_of_isIso {X Y : TopCat.{u}} (f : X ⟶ Y) (i : ℕ)
    [IsIso (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).map f)] :
    Subsingleton (((singularChains k).obj X).homology i) ↔
      Subsingleton (((singularChains k).obj Y).homology i) := by
  rw [← singularHomologyFunctor_obj_obj, ← singularHomologyFunctor_obj_obj]
  exact (asIso (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).map f))
    |>.toLinearEquiv.toEquiv.subsingleton_congr

section Singular

variable {k}

/-- The chain of a singular simplex, with coefficient `a`. -/
abbrev simplexChain {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    ((singularChains k).obj X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) σ a

/-- Linear maps out of simplicial singular chains agree when they agree on simplices. -/
theorem singularChains_linearMap_ext {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module k V] {L L' : ((singularChains k).obj X).X n →ₗ[k] V}
    (h : ∀ σ, L (simplexChain σ 1) = L' (simplexChain σ 1)) : L = L' := by
  have : ModuleCat.ofHom L = ModuleCat.ofHom L' := by
    refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact h σ
  exact congrArg ModuleCat.Hom.hom this

/-- The chain of a simplex with coefficient `a` is `a` times the chain of the simplex. -/
theorem simplexChain_eq_smul {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    simplexChain σ a = a • simplexChain σ 1 := by
  calc simplexChain σ a = simplexChain σ (a • (1 : k)) := by rw [smul_eq_mul, mul_one]
    _ = a • simplexChain σ 1 := map_smul _ a 1

/-- Pushing the chain of a simplex forward along a continuous map gives the chain of the
pushed-forward simplex, with the same coefficient. -/
-- Not a simp lemma: `TauCeti.singularChainComplexFunctor_obj_map` rewrites the chain map inside
-- the left-hand side first, so the `simpNF` linter rejects it.
theorem singularChains_map_f_simplexChain {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    ((singularChains k).map f).f n (simplexChain σ a) =
      simplexChain ((TopCat.toSSet.map f).app _ σ) a := by
  -- `singularChains k` is defined through `TopCat.toSSet`; its map on chains is, by definition,
  -- the simplicial chain map of `TopCat.toSSet.map f`, on which `ι_chainComplexMap_f` applies.
  change (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k)).f n
    ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) σ a) =
      (TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of k k) _ a
  rw [← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f]

/-- The linear map out of the singular `n`-chains with the given values on singular simplices. -/
def chainsDesc {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
    (f : (TopCat.toSSet.obj X) _⦋n⦌ → V) : ((singularChains k).obj X).X n →ₗ[k] V :=
  (Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (fun s ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V (f s)))).hom

/-- The linear map with given values on simplices takes the chain of a simplex with coefficient
`a` to `a` times the value on the simplex. -/
@[simp]
theorem chainsDesc_simplexChain {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module k V] (f : (TopCat.toSSet.obj X) _⦋n⦌ → V) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    chainsDesc f (simplexChain s a) = a • f s := by
  have h := Cofan.IsColimit.fac
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (fun s ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V (f s))) s
  simp only [SSet.chainComplexXCofan, Cofan.inj, Cofan.mk_ι_app] at h
  exact congrArg (fun g ↦ g.hom a) h

/-- The linear map with given values on simplices takes the chain of a simplex to the value on
the simplex. -/
theorem chainsDesc_simplexChain_one {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module k V] (f : (TopCat.toSSet.obj X) _⦋n⦌ → V) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    chainsDesc f (simplexChain s (1 : k)) = f s := by
  rw [chainsDesc_simplexChain, one_smul]

end Singular

/-- Additive maps out of the singular chains with coefficients in a ring `R` isomorphic to `ℤ`
agree when they agree on simplices. -/
theorem singularChains_addMonoidHom_ext {R : Type u} [Ring R] (e : R ≃+* ℤ) {X : TopCat.{u}}
    {n : ℕ} {V : Type*} [AddCommGroup V] {f g : ((singularChains R).obj X).X n →+ V}
    (h : ∀ s, f (simplexChain s 1) = g (simplexChain s 1)) : f = g := by
  -- Scalars of `R` act on the chains as the integers `e r`.
  have hsmul (r : R) (c : ((singularChains R).obj X).X n) : r • c = e r • c := by
    rw [← Int.cast_smul_eq_zsmul R, ← map_intCast e.symm, Int.cast_id, RingEquiv.symm_apply_apply]
  -- So the chains on which `f` and `g` agree form an `R`-submodule, which contains the simplices.
  let S : Submodule R (((singularChains R).obj X).X n) :=
    { carrier := {c | f c = g c}
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun r {c} hc ↦ by
        simp only [Set.mem_ofPred_eq] at hc ⊢
        rw [hsmul, map_zsmul, map_zsmul, hc] }
  have : S.mkQ = 0 := singularChains_linearMap_ext fun s ↦ by
    rw [Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact h s
  exact AddMonoidHom.ext fun c ↦ (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun this c)

/-- The augmentation of the simplicial singular chains: the sum of the coefficients. -/
def singularAugment (X : TopCat.{u}) : ((singularChains k).obj X).X 0 →ₗ[k] k :=
  chainsDesc fun _ ↦ (1 : k)

variable {k} in
/-- The augmentation of the chain of a `0`-simplex with coefficient `a` is `a`. -/
@[simp]
theorem singularAugment_simplexChain (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋0⦌)
    (a : k) : singularAugment k X (simplexChain σ a) = a := by
  rw [singularAugment, chainsDesc_simplexChain, smul_eq_mul, mul_one]

variable {k}

/-- The augmentation of the simplicial singular chains is natural. -/
-- Not a simp lemma: `TauCeti.singularChainComplexFunctor_obj_map` rewrites the chain map inside
-- the left-hand side first, so the `simpNF` linter rejects it.
theorem singularAugment_map {X Y : TopCat.{u}} (f : X ⟶ Y) (x : ((singularChains k).obj X).X 0) :
    singularAugment k Y (((singularChains k).map f).f 0 x) = singularAugment k X x := by
  have := singularChains_linearMap_ext
    (L := singularAugment k Y ∘ₗ (((singularChains k).map f).f 0).hom)
    (L' := singularAugment k X) fun σ ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, singularChains_map_f_simplexChain,
        singularAugment_simplexChain]
  exact LinearMap.congr_fun this x

/-- The inclusion of the chains of a subcomplex of the singular simplicial set sends the chain of
a simplex of the subcomplex to the chain of the same singular simplex. -/
theorem chainComplexMap_ι_f_ιChainComplex {X : TopCat.{u}} (A : (TopCat.toSSet.obj X).Subcomplex)
    {n : ℕ} (σ : (A : SSet.{u}) _⦋n⦌) (a : k) :
    ((SSet.chainComplexMap A.ι (ModuleCat.of k k)).f n).hom
        (((A : SSet.{u}).ιChainComplex (R := ModuleCat.of k k) σ).hom a) =
      simplexChain σ.val a := by
  rw [← ConcreteCategory.comp_apply, SSet.ι_chainComplexMap_f]
  -- `simplexChain` is `ιChainComplex` of the singular simplicial set, and the inclusion of the
  -- subcomplex sends `σ` to `σ.val`.
  rfl

/-- The boundary of a singular simplex is the alternating sum of its faces. -/
@[simp]
theorem singularChains_d_simplexChain {X : TopCat.{u}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (a : k) :
    ((singularChains k).obj X).d (n + 1) n (simplexChain σ a) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • simplexChain ((TopCat.toSSet.obj X).δ i σ) a :=
  -- `simplexChain` is by definition `ιChainComplex` of the singular simplicial set.
  SSet.ιChainComplex_d_apply _ (ModuleCat.of k k) σ a

/-- The augmentation of the simplicial singular chains vanishes on boundaries. -/
@[simp]
theorem singularAugment_d (X : TopCat.{u}) (x : ((singularChains k).obj X).X 1) :
    singularAugment k X (((singularChains k).obj X).d 1 0 x) = 0 := by
  have := singularChains_linearMap_ext
    (L := singularAugment k X ∘ₗ (((singularChains k).obj X).d 1 0).hom) (L' := 0) fun σ ↦ by
      rw [LinearMap.comp_apply, singularChains_d_simplexChain, map_sum]
      simp [Fin.sum_univ_succ, singularAugment_simplexChain]
  exact LinearMap.congr_fun this x

variable (k) in
/-- The augmentation of the simplicial singular chains, as a chain map to the coefficient ring
placed in degree `0`. -/
def singularChainsAugmentation (X : TopCat.{u}) :
    (singularChains k).obj X ⟶ (ChainComplex.single₀ (ModuleCat.{u} k)).obj (ModuleCat.of k k) :=
  (((singularChains k).obj X).toSingle₀Equiv _).symm
    ⟨ModuleCat.ofHom (singularAugment k X), by ext x; exact singularAugment_d X x⟩

variable (k) in
/-- In degree `0` the augmentation chain map is the augmentation. -/
@[simp]
theorem singularChainsAugmentation_f_zero (X : TopCat.{u}) :
    (singularChainsAugmentation k X).f 0 = ModuleCat.ofHom (singularAugment k X) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

section Paths

open unitInterval

variable (k)

/-- The chain of the singular `0`-simplex at a point. -/
abbrev pointChain {X : TopCat.{u}} (p : X) : ((singularChains k).obj X).X 0 :=
  simplexChain (TopCat.toSSetObj₀Equiv.symm p) 1

/-- The chain of the singular `1`-simplex of a map from the unit interval
(`TauCeti.TopCat.simplex₁`). -/
abbrev pathChain {X : TopCat.{u}} (g : C(I, X)) : ((singularChains k).obj X).X 1 :=
  simplexChain (TopCat.simplex₁ g) 1

/-- The chain of the singular `n`-simplex of a map from the standard `n`-simplex. -/
abbrev simplexMapChain {X : TopCat.{u}} {n : ℕ} (f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    ((singularChains k).obj X).X n :=
  simplexChain ((X.toSSetObjEquiv (.op ⦋n⦌)).symm f) 1

variable {k}

/-- The boundary of the chain of a path is the difference of the chains of its endpoints. -/
theorem singularChains_d_pathChain {X : TopCat.{u}} (g : C(I, X)) :
    ((singularChains k).obj X).d 1 0 (pathChain k g) =
      pointChain k (g 1) - pointChain k (g 0) := by
  rw [singularChains_d_simplexChain (n := 0), Fin.sum_univ_two, TopCat.δ_zero_simplex₁,
    TopCat.δ_one_simplex₁]
  simp [sub_eq_add_neg]

/-- The boundary of the chain of a `Path` from `x` to `y` is the chain of `y` minus that of `x`. -/
theorem singularChains_d_pathChain_toContinuousMap {X : TopCat.{u}} {x y : X} (β : Path x y) :
    ((singularChains k).obj X).d 1 0 (pathChain k β.toContinuousMap) =
      pointChain k y - pointChain k x := by
  rw [singularChains_d_pathChain, Path.coe_toContinuousMap, β.source, β.target]

/-- Pushing the chain of a path forward along a continuous map gives the chain of the composite. -/
-- Not a simp lemma: `TauCeti.singularChainComplexFunctor_obj_map` rewrites the chain map inside
-- the left-hand side first, so the `simpNF` linter rejects it.
theorem singularChains_map_f_pathChain {X Y : TopCat.{u}} (f : X ⟶ Y) (g : C(I, X)) :
    ((singularChains k).map f).f 1 (pathChain k g) =
      pathChain k ((ConcreteCategory.hom f).comp g) := by
  rw [singularChains_map_f_simplexChain, TopCat.toSSet_map_app_simplex₁]

end Paths

end TauCeti

namespace ContinuousMap

open TauCeti

variable (k : Type u) [Ring k] (n : ℕ)

/-- The map induced on degree-`n` singular homology with coefficients in `k` by a continuous
map. -/
abbrev singularHomologyMap {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) :
    ((singularChains k).obj (TopCat.of Y)).homology n →ₗ[k]
      ((singularChains k).obj (TopCat.of Z)).homology n :=
  (HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom g)) n).hom

/-- The map induced on singular homology by a continuous map `g` is the map of the singular
homology functor on `TopCat.ofHom g`. -/
theorem singularHomologyMap_eq_singularHomologyFunctor_map {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) :
    singularHomologyMap k n g =
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
        (TopCat.ofHom g)).hom :=
  rfl

variable {k n} in
/-- The map induced on singular homology by a continuous map `g` is bijective exactly when the
singular homology functor sends `g` to an isomorphism. -/
theorem bijective_singularHomologyMap_iff {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) :
    Function.Bijective (singularHomologyMap k n g) ↔
      IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
        (TopCat.ofHom g)) := by
  rw [singularHomologyMap_eq_singularHomologyFunctor_map]
  exact (ConcreteCategory.isIso_iff_bijective _).symm

variable {k n} in
/-- The map induced on singular homology by a continuous map is the map induced on the homology of
the singular simplicial sets: `singularChains k` is by definition the simplicial chain complex of
`TopCat.toSSet`. This identifies results stated for the homology of `TopCat.toSSet` with
singular homology. -/
theorem singularHomologyMap_eq_homologyMap_toSSet_map {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) :
    singularHomologyMap k n g =
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom g)) (ModuleCat.of k k) n).hom :=
  rfl

variable {k n} in
/-- The identity map induces the identity on singular homology. -/
-- Not a simp lemma: `ContinuousMap.singularHomologyMap_id'` rewrites the map itself, so the
-- `simpNF` linter rejects it.
theorem singularHomologyMap_id {Y : Type u} [TopologicalSpace Y] (x) :
    singularHomologyMap k n (ContinuousMap.id Y) x = x := by
  rw [singularHomologyMap, TopCat.ofHom_id, CategoryTheory.Functor.map_id,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id, LinearMap.id_apply]

variable {k n} in
/-- Singular homology respects composition of continuous maps. -/
theorem singularHomologyMap_comp {Y Z W : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] (g : C(Z, W)) (g' : C(Y, Z)) (x) :
    singularHomologyMap k n (g.comp g') x =
      singularHomologyMap k n g (singularHomologyMap k n g' x) := by
  simp only [singularHomologyMap, TopCat.ofHom_comp, Functor.map_comp,
    HomologicalComplex.homologyMap_comp]
  -- The composite of linear maps applied to `x` is the iterated application by definition.
  rfl

variable {k n} in
/-- The identity map induces the identity linear map on singular homology. -/
@[simp]
theorem singularHomologyMap_id' {Y : Type u} [TopologicalSpace Y] :
    singularHomologyMap k n (ContinuousMap.id Y) = LinearMap.id :=
  LinearMap.ext singularHomologyMap_id

variable {k n} in
/-- Singular homology respects composition of continuous maps, as a composite of linear maps. -/
theorem singularHomologyMap_comp' {Y Z W : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] (g : C(Z, W)) (g' : C(Y, Z)) :
    singularHomologyMap k n (g.comp g') = singularHomologyMap k n g ∘ₗ singularHomologyMap k n g' :=
  LinearMap.ext (singularHomologyMap_comp g g')

variable {k n} in
/-- The `m`-th iterate of a self-map acts on singular homology by the `m`-th power of the action of
the map. -/
theorem singularHomologyMap_iterate {Y : Type u} [TopologicalSpace Y] (f : C(Y, Y)) (m : ℕ) :
    singularHomologyMap k n ⟨f^[m], f.continuous.iterate m⟩ = singularHomologyMap k n f ^ m := by
  induction m with
  | zero => exact singularHomologyMap_id'
  | succ m ih =>
    have h : (⟨f^[m + 1], f.continuous.iterate (m + 1)⟩ : C(Y, Y)) =
        (⟨f^[m], f.continuous.iterate m⟩ : C(Y, Y)).comp f :=
      ContinuousMap.ext fun _ ↦ Function.iterate_succ_apply _ _ _
    rw [h, singularHomologyMap_comp', ih, pow_succ, Module.End.mul_eq_comp]

end ContinuousMap

namespace Homeomorph

open TauCeti

variable {k : Type u} [Ring k] {n : ℕ} {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map induced on singular homology by the inverse of a homeomorphism `e` undoes the map
induced by `e`. -/
@[simp]
theorem singularHomologyMap_symm_apply_apply (e : Y ≃ₜ Z)
    (x : ((singularChains k).obj (TopCat.of Y)).homology n) :
    ContinuousMap.singularHomologyMap k n e.symm.toContinuousMap
      (ContinuousMap.singularHomologyMap k n e.toContinuousMap x) = x := by
  rw [← ContinuousMap.singularHomologyMap_comp, symm_comp_toContinuousMap,
    ContinuousMap.singularHomologyMap_id]

/-- The map induced on singular homology by a homeomorphism `e` undoes the map induced by its
inverse. -/
@[simp]
theorem singularHomologyMap_apply_symm_apply (e : Y ≃ₜ Z)
    (z : ((singularChains k).obj (TopCat.of Z)).homology n) :
    ContinuousMap.singularHomologyMap k n e.toContinuousMap
      (ContinuousMap.singularHomologyMap k n e.symm.toContinuousMap z) = z := by
  rw [← ContinuousMap.singularHomologyMap_comp, toContinuousMap_comp_symm,
    ContinuousMap.singularHomologyMap_id]

/-- A class of singular homology has finite order exactly when its image under a homeomorphism
does. -/
theorem isOfFinAddOrder_singularHomologyMap_iff (e : Y ≃ₜ Z)
    {x : ((singularChains k).obj (TopCat.of Y)).homology n} :
    IsOfFinAddOrder (ContinuousMap.singularHomologyMap k n e.toContinuousMap x) ↔
      IsOfFinAddOrder x :=
  Function.Injective.isOfFinAddOrder_iff
    (f := (ContinuousMap.singularHomologyMap k n e.toContinuousMap).toAddMonoidHom)
    (Function.LeftInverse.injective e.singularHomologyMap_symm_apply_apply)

end Homeomorph
