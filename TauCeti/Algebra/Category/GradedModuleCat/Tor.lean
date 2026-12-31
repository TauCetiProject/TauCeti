/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.GradedObject
public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Grading.Basic
public import TauCeti.Algebra.Module.GradedModule.Opposite
import TauCeti.Algebra.Homology.Additive
import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp

/-!
# Bigraded `Tor` of graded modules

Let `A` be a graded algebra over a commutative ring `k`, and let `K` be a graded right `A`-module.
For a graded left `A`-module `M`, the tensor product `K ⊗_A M` is graded by total degree, and the
derived functors of `K ⊗_A -` on graded modules give the bigraded groups `Tor_{s,t}^A(K, M)`, the
degree-`t` piece of the `s`-th derived functor. This file compares them with the groups `Tor_s^A`
of the underlying modules: forgetting the internal grading of `Tor_s` gives `Tor_s` of the
underlying module (`TauCeti.GradedModuleCat.gradedTorCompToModuleCatIso`). Consequently, a graded
map induces isomorphisms `Tor_{s,t}^A(K, L) ≅ Tor_{s,t}^A(K, M)` for all `t` if and only if it
induces an isomorphism `Tor_s^A(K, L) ≅ Tor_s^A(K, M)` of ungraded modules
(`TauCeti.GradedModuleCat.forall_isIso_toGradedObjectFunctor_map_gradedTor_map_iff`).

The main example is `K = 𝔽_p` over the mod `p` Steenrod algebra `A`. There the `𝔽_p`-linear dual
of `Tor_{s,t}^A(𝔽_p, M)` is `Ext_A^{s,t}(M, 𝔽_p)`, the group `Ext_A^s` of graded modules from `M` to
`𝔽_p` placed in degree `t`. When `M` is the cohomology of a spectrum, these `Ext` groups form the
`E₂`-term of the Adams spectral sequence. This duality is not formalized here.

## Main definitions

* `TauCeti.GradedModuleCat.gradedTensor`: the functor `K ⊗_A -` from graded `A`-modules to
  graded `k`-modules.
* `TauCeti.GradedModuleCat.gradedTor`: its left derived functors, the bigraded `Tor`.
* `TauCeti.GradedModuleCat.gradedTorZeroIso`: `Tor_0` is `K ⊗_A -`, as `K ⊗_A -` is right exact.

## Main results

* `TauCeti.GradedModuleCat.gradedTorCompToModuleCatIso`: forgetting the internal grading of the
  bigraded `Tor` gives `Tor` of the underlying modules.
* `TauCeti.GradedModuleCat.gradedTorCompToModuleCatIso_hom_app_projectiveResolution`: this
  comparison on a projective resolution of a graded module and the underlying resolution.
* `TauCeti.GradedModuleCat.gradedTorCompToModuleCatIso_zero_hom_comp_fromBalancedTorZero`: in
  degree zero it is the comparison of the graded and ungraded tensor products.
* `TauCeti.GradedModuleCat.isIso_gradedTor_map_iff`: a graded map induces an isomorphism on the
  bigraded `Tor_s` if and only if it does so on `Tor_s` of the underlying modules.
* `TauCeti.GradedModuleCat.forall_isIso_toGradedObjectFunctor_map_gradedTor_map_iff`: the same
  holds in each internal degree `t`.

## Implementation notes

The internal grading of `K ⊗_A M` is the total-degree grading of the balanced tensor product
(`TauCeti.BalancedTensorProduct.grading`). A right module on which the homogeneous elements of
nonzero degree act by zero, such as `𝔽_p` over the Steenrod algebra, is graded by placing it in
degree zero (`TauCeti.gradedSMul_trivialGrading_of_smul_eq_zero`). The comparison with the
ungraded groups holds because forgetting the grading is exact and carries projective graded modules
to projective modules (`TauCeti.GradedModuleCat.preservesProjectiveObjects_toModuleCat`), so that
it carries projective resolutions to projective resolutions.

The bimodule action `TauCeti.GradedModuleCat.bimoduleModuleTensor` would also give `K ⊗_A M`, but
it needs `K` as a graded module over an enveloping algebra. Here `K` is an object of
`ModuleCat Aᵐᵒᵖ`, as in `TauCeti.BalancedTor`, together with an internal grading `G`, so that the
underlying module of `K ⊗_A M` is the value of `TauCeti.BalancedTensorProduct.functor`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Theorem 2.7.2, p. 58, for `Tor` as the
  derived functor of the tensor product.
* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Section 1, for the bigraded groups `Tor_{s,t}`.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory MulOpposite

universe v uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  (K : ModuleCat.{max uA v} Aᵐᵒᵖ)

attribute [local instance] BalancedTensorProduct.moduleRight
  BalancedTensorProduct.isScalarTower_moduleRight

/- Here `k` acts on `K` through `A`. -/
variable (G : InternalGrading k K ℤ)
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece G.piece]

/-- The balanced tensor product `K ⊗_A M` of `K`, graded by `G`, and a graded module `M`, graded
by total degree. -/
abbrev gradedTensorObj (M : GradedModuleCat.{max uA v} 𝒜) :
    GradedModuleCat.{max uA v} (trivialGrading k k) :=
  ofInternalGrading (BalancedTensorProduct.grading (𝒜 := 𝒜) G M.grading)

/-- Homogeneous elements `x` of degree `p` and `m` of degree `t` give a homogeneous pure tensor
`x ⊗ m` of degree `p + t` in `K ⊗_A M`. -/
theorem tmul_mem_gradedTensorObj {M : GradedModuleCat.{max uA v} 𝒜} {p t : ℤ} {x : K} {m : M}
    (hx : x ∈ G.piece p) (hm : m ∈ M.grading.piece t) :
    BalancedTensorProduct.tmul k A x m ∈ (gradedTensorObj K G M).grading.piece (p + t) := by
  simpa using BalancedTensorProduct.tmul_mem_grading (𝒜 := 𝒜) G M.grading hx hm

/-- The map `K ⊗_A M ⟶ K ⊗_A N` induced by a graded map `M ⟶ N`: the left tensor product
`BalancedTensorProduct.lTensor` of `K` with `f`. -/
def gradedTensorMap {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) :
    gradedTensorObj K G M ⟶ gradedTensorObj K G N :=
  ofHom (BalancedTensorProduct.lTensor k K f.hom) <| by
    rw [BalancedTensorProduct.lTensor_eq_map]
    simpa using BalancedTensorProduct.isHomogeneous_map (𝒜 := 𝒜) G M.grading G N.grading
      LinearMap.id (f.hom.restrictScalars k) (fun _ _ ↦ rfl) (fun a m ↦ f.hom.map_smul a m)
      (r := 0) (s := 0) (LinearMap.isHomogeneous_id _)
      (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by simpa using map_mem f hx)

/-- The linear map underlying `gradedTensorMap K G f` is `BalancedTensorProduct.lTensor k K f`. -/
theorem hom_gradedTensorMap {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) :
    (gradedTensorMap K G f).hom = BalancedTensorProduct.lTensor k K f.hom :=
  (rfl)

/-- The map induced by `f` sends `x ⊗ m` to `x ⊗ f m`. -/
@[simp]
theorem gradedTensorMap_tmul {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) (x : K)
    (m : M) :
    (gradedTensorMap K G f).hom (BalancedTensorProduct.tmul k A x m) =
      BalancedTensorProduct.tmul k A x (f.hom m) := by
  rw [hom_gradedTensorMap, BalancedTensorProduct.lTensor_tmul]

/-- **The graded tensor product `K ⊗_A -`.** For a right `A`-module `K` with a compatible grading
`G`, the functor sending a graded `A`-module `M` to `K ⊗_A M`, graded by total degree. -/
@[expose]
def gradedTensor :
    GradedModuleCat.{max uA v} 𝒜 ⥤ GradedModuleCat.{max uA v} (trivialGrading k k) where
  obj := gradedTensorObj K G
  map := gradedTensorMap K G
  map_id M := hom_ext <| by
    rw [hom_gradedTensorMap, hom_id, hom_id, BalancedTensorProduct.lTensor_id]
  map_comp f g := hom_ext <| by
    rw [hom_comp, hom_gradedTensorMap, hom_gradedTensorMap, hom_gradedTensorMap, hom_comp,
      BalancedTensorProduct.lTensor_comp]

/-- The graded tensor product `K ⊗_A -` sends `M` to `gradedTensorObj K G M`. -/
@[simp]
theorem gradedTensor_obj (M : GradedModuleCat.{max uA v} 𝒜) :
    (gradedTensor K G).obj M = gradedTensorObj K G M :=
  (rfl)

/-- The graded tensor product `K ⊗_A -` sends `f` to `gradedTensorMap K G f`. -/
@[simp]
theorem gradedTensor_map {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) :
    (gradedTensor K G).map f = gradedTensorMap K G f :=
  (rfl)

/-- Forgetting the grading of `K ⊗_A M` gives the balanced tensor product of `K` and the
underlying module of `M`. -/
def gradedTensorCompToModuleCatIso :
    gradedTensor (𝒜 := 𝒜) K G ⋙ toModuleCat ≅
      toModuleCat ⋙ (BalancedTensorProduct.functor k A).obj K :=
  (NatIso.ofComponents (fun M ↦ BalancedTensorProduct.tensorObjIsoOfLinearEquiv k
      (LinearEquiv.refl _ K) (LinearEquiv.refl A M : toModuleCat.obj M ≃ₗ[A] M))
    fun {M N} (f : M ⟶ N) ↦
      -- `(gradedTensor K G ⋙ toModuleCat).map f` is `toModuleCat.map (gradedTensorMap K G f)`
      -- by `Functor.comp_map` and `gradedTensor_map`, both `rfl`.
      (BalancedTensorProduct.tensorObjIsoOfLinearEquiv_hom_naturality k _ _ _ _
        (f := LinearMap.id) (f' := f.hom) (fun _ ↦ rfl) fun _ ↦ rfl).trans <|
        congrArg (_ ≫ ·) <| Eq.symm <| (toModuleCat_map (gradedTensorMap K G f)).trans <| by
          rw [hom_gradedTensorMap, BalancedTensorProduct.lTensor_eq_map]
          -- The two sides differ only in `LinearMap.id` versus its restriction of scalars to `k`.
          rfl).symm

/-- The comparison `gradedTensorCompToModuleCatIso` sends `x ⊗ m` to `x ⊗ m`. -/
theorem gradedTensorCompToModuleCatIso_hom_app_tmul (M : GradedModuleCat.{max uA v} 𝒜) (x : K)
    (m : M) :
    letI := BalancedTensorProduct.moduleRight k K
    letI := BalancedTensorProduct.moduleLeft k (toModuleCat.obj M)
    (gradedTensorCompToModuleCatIso K G).hom.app M (BalancedTensorProduct.tmul k A x m) =
      BalancedTensorProduct.tmul (N := toModuleCat.obj M) k A x m :=
  -- `(gradedTensorCompToModuleCatIso K G).hom.app M` is the inverse of the identification
  -- `BalancedTensorProduct.tensorObjIsoOfLinearEquiv` of the identity equivalences.
  BalancedTensorProduct.tensorObjIsoOfLinearEquiv_inv_tmul k (Y := toModuleCat.obj M)
    (LinearEquiv.refl _ K) (LinearEquiv.refl A M) x m

/-- The inverse of `gradedTensorCompToModuleCatIso` sends `x ⊗ m` to `x ⊗ m`. -/
theorem gradedTensorCompToModuleCatIso_inv_app_tmul (M : GradedModuleCat.{max uA v} 𝒜) (x : K)
    (m : M) :
    letI := BalancedTensorProduct.moduleRight k K
    letI := BalancedTensorProduct.moduleLeft k (toModuleCat.obj M)
    (gradedTensorCompToModuleCatIso K G).inv.app M
        (BalancedTensorProduct.tmul (N := toModuleCat.obj M) k A x m) =
      BalancedTensorProduct.tmul k A x m :=
  -- `(gradedTensorCompToModuleCatIso K G).inv.app M` is the identification
  -- `BalancedTensorProduct.tensorObjIsoOfLinearEquiv` of the identity equivalences.
  BalancedTensorProduct.tensorObjIsoOfLinearEquiv_hom_tmul k (Y := toModuleCat.obj M)
    (LinearEquiv.refl _ K) (LinearEquiv.refl A M) x m

/-- The graded tensor product `K ⊗_A -` is additive, as it is after forgetting the grading. -/
instance : (gradedTensor (𝒜 := 𝒜) K G).Additive :=
  haveI : (gradedTensor (𝒜 := 𝒜) K G ⋙ toModuleCat).Additive :=
    Functor.additive_of_iso (gradedTensorCompToModuleCatIso (𝒜 := 𝒜) K G).symm
  Functor.additive_of_comp_faithful _ toModuleCat

/-- The graded tensor product `K ⊗_A -` is right exact, as it is after forgetting the grading. -/
instance : Limits.PreservesFiniteColimits (gradedTensor (𝒜 := 𝒜) K G) :=
  haveI : Limits.PreservesFiniteColimits (gradedTensor (𝒜 := 𝒜) K G ⋙ toModuleCat) :=
    Limits.preservesFiniteColimits_of_natIso (gradedTensorCompToModuleCatIso (𝒜 := 𝒜) K G).symm
  haveI := Limits.reflectsFiniteColimits_of_reflectsIsomorphisms
    (toModuleCat.{max uA v} (𝒜 := trivialGrading k k))
  Limits.preservesFiniteColimits_of_reflects_of_preserves _ toModuleCat.{max uA v}

/-- **The bigraded `Tor`.** For a right `A`-module `K` with a compatible grading `G`, the `n`-th
left derived functor of `K ⊗_A -` on graded `A`-modules. Its degree-`t` piece at `M` is
`Tor_{n,t}^A(K, M)`. On a projective resolution `P` of `M` it is computed by
`P.isoLeftDerivedObj (gradedTensor K G) n`. -/
@[expose]
def gradedTor (n : ℕ) :
    GradedModuleCat.{max uA v} 𝒜 ⥤ GradedModuleCat.{max uA v} (trivialGrading k k) :=
  (gradedTensor (𝒜 := 𝒜) K G).leftDerived n

/-- The bigraded `Tor_n` is the `n`-th left derived functor of `K ⊗_A -`. -/
theorem gradedTor_def (n : ℕ) :
    gradedTor (𝒜 := 𝒜) K G n = (gradedTensor (𝒜 := 𝒜) K G).leftDerived n :=
  (rfl)

instance (n : ℕ) : (gradedTor (𝒜 := 𝒜) K G n).Additive :=
  inferInstanceAs ((gradedTensor (𝒜 := 𝒜) K G).leftDerived n).Additive

/-- **`Tor_0` is the tensor product.** As `K ⊗_A -` is right exact, the bigraded `Tor_0^A(K, -)`
is `K ⊗_A -`. -/
def gradedTorZeroIso : gradedTor (𝒜 := 𝒜) K G 0 ≅ gradedTensor (𝒜 := 𝒜) K G :=
  (gradedTensor (𝒜 := 𝒜) K G).leftDerivedZeroIsoSelf

/-- The isomorphism `gradedTorZeroIso` is the canonical map from the zeroth left derived functor
of `K ⊗_A -` to `K ⊗_A -`. -/
theorem gradedTorZeroIso_hom :
    (gradedTorZeroIso (𝒜 := 𝒜) K G).hom = (gradedTensor (𝒜 := 𝒜) K G).fromLeftDerivedZero :=
  Functor.leftDerivedZeroIsoSelf_hom _

/-- Positive-degree bigraded `Tor` vanishes on projective graded modules. -/
theorem isZero_gradedTor_succ_of_projective (M : GradedModuleCat.{max uA v} 𝒜) [Projective M]
    (n : ℕ) : Limits.IsZero ((gradedTor (𝒜 := 𝒜) K G (n + 1)).obj M) :=
  (gradedTensor (𝒜 := 𝒜) K G).isZero_leftDerived_obj_projective_succ n M

/-- **Bigraded `Tor` and ungraded `Tor`.** Forgetting the internal grading of the bigraded
`Tor_n^A(K, M)` gives `Tor_n^A(K, M)` of the underlying module of `M`. -/
def gradedTorCompToModuleCatIso (n : ℕ) :
    gradedTor (𝒜 := 𝒜) K G n ⋙ toModuleCat ≅ toModuleCat ⋙ (BalancedTor.{max uA v} k A n).obj K :=
  Functor.leftDerivedCompIso _ toModuleCat _ (gradedTensorCompToModuleCatIso (𝒜 := 𝒜) K G) n ≪≫
    (Functor.leftDerivedPrecompIso toModuleCat (Iso.refl _) n).symm

/-- The two factors of `gradedTorCompToModuleCatIso`: compare the derived functor of `K ⊗_A -` on
graded modules with that of its composite with the forgetful functor, and the latter with
`Tor_n^A(K, -)` on underlying modules. -/
private theorem gradedTorCompToModuleCatIso_hom (n : ℕ) :
    (gradedTorCompToModuleCatIso (𝒜 := 𝒜) K G n).hom =
      (Functor.leftDerivedCompIso (gradedTensor K G) toModuleCat
        (toModuleCat ⋙ (BalancedTensorProduct.functor.{max uA v} k A).obj K)
        (gradedTensorCompToModuleCatIso K G) n).hom ≫
      (Functor.leftDerivedPrecompIso (F := (BalancedTensorProduct.functor.{max uA v} k A).obj K)
        toModuleCat (Iso.refl _) n).inv :=
  rfl

/-- **The comparison of bigraded and ungraded `Tor` on a projective resolution.** For a projective
resolution `P` of a graded module `M`, compute `Tor_n^A(K, M)` of the graded modules by `P`, and of
the underlying modules by the underlying resolution of `P`. Then `gradedTorCompToModuleCatIso` is
the identification of the homology of `K ⊗_A P`, with its grading forgotten, with the homology of
the complex of underlying modules, induced by `gradedTensorCompToModuleCatIso`. -/
theorem gradedTorCompToModuleCatIso_hom_app_projectiveResolution (n : ℕ)
    {M : GradedModuleCat.{max uA v} 𝒜} (P : ProjectiveResolution M) :
    (gradedTorCompToModuleCatIso K G n).hom.app M ≫
        ((toModuleCat.mapProjectiveResolution P).isoLeftDerivedObj
          ((BalancedTensorProduct.functor k A).obj K) n).hom =
      toModuleCat.map (P.isoLeftDerivedObj (gradedTensor K G) n).hom ≫
        (toModuleCat.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app
          (((gradedTensor K G).mapHomologicalComplex (.down ℕ)).obj P.complex) ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (gradedTensorCompToModuleCatIso K G)
            (.down ℕ)).hom.app P.complex) n := by
  let G' := toModuleCat (𝒜 := 𝒜) ⋙ (BalancedTensorProduct.functor.{max uA v} k A).obj K
  let e := Functor.leftDerivedPrecompIso toModuleCat (Iso.refl G') n
  -- For the identity comparison, `leftDerivedPrecompIso` identifies the two homology computations.
  have h : e.hom.app M ≫ (P.isoLeftDerivedObj G' n).hom =
      ((toModuleCat.mapProjectiveResolution P).isoLeftDerivedObj
        ((BalancedTensorProduct.functor k A).obj K) n).hom := by
    refine (Functor.leftDerivedPrecompIso_hom_app_projectiveResolution (Iso.refl G') n P).trans ?_
    rw [Functor.mapHomologicalComplexCompIso_refl_hom_app, HomologicalComplex.homologyMap_id]
    -- `rw` cannot remove the identity: its object is written with a composite of
    -- `Functor.mapHomologicalComplex`, and the target of the isomorphism before it with the complex
    -- of `Functor.mapProjectiveResolution`. The two agree by `Functor.comp_obj` and unfolding.
    exact Category.comp_id _
  rw [gradedTorCompToModuleCatIso_hom, NatTrans.comp_app]
  -- `rw` cannot reassociate here: the outer composite is typed by `gradedTor K G n` and
  -- `(BalancedTor k A n).obj K`, which unfold to the left derived functors in the inner one.
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Iso.inv_comp_eq (e.app M)).2 h.symm)).trans ?_)
  exact Functor.leftDerivedCompIso_hom_app_projectiveResolution _ _ _ _ n P

/-- In degree zero, the comparison `gradedTorCompToModuleCatIso` of bigraded and ungraded `Tor` is
the comparison `gradedTensorCompToModuleCatIso` of tensor products, under the canonical maps from
`Tor_0` to the tensor product. -/
theorem gradedTorCompToModuleCatIso_zero_hom_comp_fromBalancedTorZero :
    (gradedTorCompToModuleCatIso (𝒜 := 𝒜) K G 0).hom ≫
        Functor.whiskerLeft toModuleCat ((fromBalancedTorZero.{max uA v} k A).app K) =
      Functor.whiskerRight (gradedTorZeroIso K G).hom toModuleCat ≫
        (gradedTensorCompToModuleCatIso K G).hom := by
  let G' := toModuleCat (𝒜 := 𝒜) ⋙ (BalancedTensorProduct.functor.{max uA v} k A).obj K
  have h := Functor.leftDerivedPrecompIso_zero_hom_comp_fromLeftDerivedZero (Iso.refl G')
  rw [gradedTorCompToModuleCatIso_hom, gradedTorZeroIso_hom, fromBalancedTorZero_app]
  -- As above, the outer composite is typed by `gradedTor K G 0` and `(BalancedTor k A 0).obj K`,
  -- which unfold to the left derived functors in the inner one.
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
    (Functor.leftDerivedCompIso_zero_hom_comp_fromLeftDerivedZero _ toModuleCat G'
      (gradedTensorCompToModuleCatIso K G)))
  rw [Iso.refl_hom, Category.comp_id] at h
  exact (Iso.inv_comp_eq _).2 h.symm

/-- **Isomorphisms on bigraded `Tor`.** A graded map induces an isomorphism on the bigraded
`Tor_n^A(K, -)` if and only if it induces an isomorphism on `Tor_n^A(K, -)` of the underlying
modules. -/
theorem isIso_gradedTor_map_iff {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) (n : ℕ) :
    IsIso ((gradedTor K G n).map f) ↔
      IsIso (((BalancedTor.{max uA v} k A n).obj K).map (toModuleCat.map f)) :=
  (isIso_iff_of_reflects_iso _ toModuleCat).symm.trans
    (NatIso.isIso_map_iff (gradedTorCompToModuleCatIso (𝒜 := 𝒜) K G n) f)

/-- **Isomorphisms on `Tor_{n,t}`.** A graded map induces isomorphisms
`Tor_{n,t}^A(K, M) ≅ Tor_{n,t}^A(K, N)` in every internal degree `t` if and only if it induces an
isomorphism on `Tor_n^A(K, -)` of the underlying modules. -/
theorem forall_isIso_toGradedObjectFunctor_map_gradedTor_map_iff
    {M N : GradedModuleCat.{max uA v} 𝒜} (f : M ⟶ N) (n : ℕ) :
    (∀ t, IsIso ((toGradedObjectFunctor.map ((gradedTor K G n).map f)) t)) ↔
      IsIso (((BalancedTor.{max uA v} k A n).obj K).map (toModuleCat.map f)) := by
  rw [← isIso_gradedTor_map_iff K G]
  refine ⟨fun h ↦ ?_, fun _ _ ↦ inferInstance⟩
  have := GradedObject.isIso_of_isIso_apply _ (hf := h)
  exact isIso_of_reflects_iso _ toGradedObjectFunctor

end TauCeti.GradedModuleCat
