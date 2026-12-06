/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange

/-!
# Intertwiners under free scalar extension

Let `ρ` and `σ` be representations of a monoid `G` over a commutative ring `K`, with `ρ` finitely
generated over the group algebra `K[G]`, and let `L` be a commutative `K`-algebra that is free as
a `K`-module (for instance any field extension of a field `K`). Then scalar extension commutes
with the space of intertwining maps:

```text
L ⊗[K] Hom_G(V, W) ≃ Hom_G(L ⊗[K] V, L ⊗[K] W)
```

(`Representation.intertwiningMapBaseChangeEquivOfFree`). The monoid `G` need not be finite, `V`
need not be finitely generated over `K`, and `W` is arbitrary. Fix a `K`-basis `(bᵢ)` of `L`. An
`L`-linear intertwiner `F : L ⊗ V → L ⊗ W` is determined by the vectors `F (1 ⊗ v)`, and the
`i`-th coordinate `fᵢ v` of `F (1 ⊗ v)` in the decomposition `L ⊗ W = ⊕ᵢ bᵢ ⊗ W` is an
intertwiner `fᵢ : V → W`, because the group acts on these coordinates. Only finitely many `fᵢ`
are nonzero, since an intertwiner is determined by its values on finitely many generators, and
`F` is the image of `∑ bᵢ ⊗ fᵢ`. Over a field this is Colmez–Dospinescu–Nizioł's base change of
`Hom` for finitely generated group-algebra modules.

Over a field `K`, the dimension of every intertwiner space whose source is finitely generated over
`K[G]` is therefore unchanged by any nonzero commutative `K`-algebra `L`
(`Representation.finrank_intertwiningMap_baseChange`).

## Main results

* `Representation.intertwiningMapBaseChangeEquivOfFree`: free scalar extension commutes with
  intertwiner spaces out of a finitely generated representation, for any monoid, with
  `intertwiningMapBaseChangeEquivOfFree_tmul` and
  `intertwiningMapBaseChangeEquivOfFree_symm_baseChange`.
* `Representation.finrank_intertwiningMap_baseChange`: over a field, the dimension of the
  intertwiner space from a finitely generated representation is unchanged by scalar extension.

## References

* P. Colmez, G. Dospinescu, and W. Nizioł, *Factorisation de la cohomologie étale p-adique
  de la tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.6, p. 12.
-/

public section

open TensorProduct

open scoped MonoidAlgebra

namespace Representation

section Intertwiner

variable {K L G V W : Type*} [CommRing K] [CommRing L] [Algebra K L] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The `L`-linear extension of `f ↦ L ⊗ f` to `L ⊗[K] Hom_K(V, W)`, restricted to the
intertwiners. -/
private noncomputable def intertwiningMapBaseChangeLinearMap (ρ : Representation K G V)
    (σ : Representation K G W) :
    L ⊗[K] IntertwiningMap ρ σ →ₗ[L] L ⊗[K] V →ₗ[L] L ⊗[K] W :=
  (LinearMap.baseChangeHom K L V W ∘ₗ IntertwiningMap.toLinearMapl ρ σ).liftBaseChange L

private theorem intertwiningMapBaseChangeLinearMap_tmul (ρ : Representation K G V)
    (σ : Representation K G W) (a : L) (f : IntertwiningMap ρ σ) :
    intertwiningMapBaseChangeLinearMap ρ σ (a ⊗ₜ[K] f) = a • f.toLinearMap.baseChange L := by
  simp [intertwiningMapBaseChangeLinearMap]

/-- Scalar extension of intertwining maps, `a ⊗ f ↦ a • (L ⊗ f)`, as an `L`-linear map. -/
private noncomputable def intertwiningMapBaseChangeHom (ρ : Representation K G V)
    (σ : Representation K G W) :
    L ⊗[K] IntertwiningMap ρ σ →ₗ[L] IntertwiningMap (baseChange L ρ) (baseChange L σ) where
  toFun x :=
    { toLinearMap := intertwiningMapBaseChangeLinearMap ρ σ x
      isIntertwining' g := by
        induction x using TensorProduct.inductionOn with
        | tmul a f =>
          rw [intertwiningMapBaseChangeLinearMap_tmul, LinearMap.smul_comp, LinearMap.comp_smul,
            ← IntertwiningMap.toLinearMap_baseChange f L]
          exact congrArg (a • ·) ((f.baseChange L).isIntertwining' g)
        | add x y hx hy => rw [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy] }
  map_add' x y := IntertwiningMap.ext (map_add _ x y)
  map_smul' a x := IntertwiningMap.ext (map_smul _ a x)

private theorem toLinearMap_intertwiningMapBaseChangeHom (ρ : Representation K G V)
    (σ : Representation K G W) (x : L ⊗[K] IntertwiningMap ρ σ) :
    (intertwiningMapBaseChangeHom ρ σ x).toLinearMap = intertwiningMapBaseChangeLinearMap ρ σ x :=
  rfl

/-- In a `K`-basis `b` of `L`, the `i`-th coordinate of the image of `1 ⊗ v` under the
intertwiner attached to `x` is the `i`-th coordinate of `x`, evaluated at `v`. -/
private theorem equivFinsuppOfBasisLeft_intertwiningMapBaseChangeHom_one_tmul {ι : Type*}
    [DecidableEq ι] (b : Module.Basis ι K L) (ρ : Representation K G V) (σ : Representation K G W)
    (x : L ⊗[K] IntertwiningMap ρ σ) (v : V) (i : ι) :
    equivFinsuppOfBasisLeft b (intertwiningMapBaseChangeHom ρ σ x (1 ⊗ₜ[K] v)) i =
      equivFinsuppOfBasisLeft b x i v := by
  induction x using TensorProduct.inductionOn with
  | tmul a f =>
    rw [← IntertwiningMap.toLinearMap_apply, toLinearMap_intertwiningMapBaseChangeHom,
      intertwiningMapBaseChangeLinearMap_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      smul_tmul', smul_eq_mul, mul_one, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, IntertwiningMap.smul_apply,
      IntertwiningMap.coe_toLinearMap]
  | add x y hx hy => simp [hx, hy]

/-- The `i`-th coordinate, in a `K`-basis `b` of `L`, of an intertwiner `F : L ⊗ V → L ⊗ W`
restricted to `V`: the intertwiner `v ↦ (F (1 ⊗ v))ᵢ`. -/
private noncomputable def coordIntertwiningMap {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι K L) {ρ : Representation K G V} {σ : Representation K G W}
    (F : IntertwiningMap (baseChange L ρ) (baseChange L σ)) (i : ι) : IntertwiningMap ρ σ where
  toLinearMap := Finsupp.lapply i ∘ₗ (equivFinsuppOfBasisLeft b).toLinearMap ∘ₗ
    F.toLinearMap.restrictScalars K ∘ₗ TensorProduct.mk K L V 1
  isIntertwining' g := by
    ext v
    have h := congrArg (fun y ↦ equivFinsuppOfBasisLeft b y i)
      (IntertwiningMap.isIntertwining _ _ F g (1 ⊗ₜ[K] v))
    simp only [baseChange_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_eq_lTensor,
      Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply] at h
    simpa using h

private theorem coordIntertwiningMap_apply {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι K L) {ρ : Representation K G V} {σ : Representation K G W}
    (F : IntertwiningMap (baseChange L ρ) (baseChange L σ)) (i : ι) (v : V) :
    coordIntertwiningMap b F i v = equivFinsuppOfBasisLeft b (F (1 ⊗ₜ[K] v)) i :=
  rfl

/-- If `ρ` is finitely generated over `K[G]`, only finitely many coordinates of an intertwiner
`L ⊗ V → L ⊗ W` are nonzero: each coordinate is determined by its values on a finite generating
family. -/
private theorem finite_support_coordIntertwiningMap {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι K L) {ρ : Representation K G V} {σ : Representation K G W}
    [Module.Finite K[G] ρ.asModule] (F : IntertwiningMap (baseChange L ρ) (baseChange L σ)) :
    (Function.support (coordIntertwiningMap b F)).Finite := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := K[G]) (M := ρ.asModule)
  refine (Finset.univ.biUnion fun j ↦
    (equivFinsuppOfBasisLeft b (F (1 ⊗ₜ[K] ρ.asModuleEquiv (s j)))).support).finite_toSet.subset
    fun i hi ↦ ?_
  contrapose hi
  simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
    Finset.mem_coe, Finsupp.mem_support_iff, not_exists, not_not] at hi
  rw [Function.notMem_support, ← (IntertwiningMap.equivLinearMapAsModule ρ σ).map_eq_zero_iff]
  exact LinearMap.ext_on_range hs fun j ↦ hi j

private theorem intertwiningMapBaseChangeHom_bijective [Module.Free K L]
    (ρ : Representation K G V) (σ : Representation K G W) [Module.Finite K[G] ρ.asModule] :
    Function.Bijective (intertwiningMapBaseChangeHom (L := L) ρ σ) := by
  classical
  let b := Module.Free.chooseBasis K L
  -- Both directions compare coordinates in the basis `b` (`equivFinsuppOfBasisLeft`).
  refine ⟨fun x y hxy ↦ (equivFinsuppOfBasisLeft b).injective <| Finsupp.ext fun i ↦
    IntertwiningMap.ext <| LinearMap.ext fun v ↦ ?_, fun F ↦ ?_⟩
  · simp only [IntertwiningMap.coe_toLinearMap,
      ← equivFinsuppOfBasisLeft_intertwiningMapBaseChangeHom_one_tmul, hxy]
  · let c := Finsupp.ofSupportFinite _ (finite_support_coordIntertwiningMap b F)
    refine ⟨(equivFinsuppOfBasisLeft b).symm c, IntertwiningMap.ext <|
      TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_⟩
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    refine congrArg (a • ·) ((equivFinsuppOfBasisLeft b).injective <| Finsupp.ext fun i ↦ ?_)
    rw [IntertwiningMap.coe_toLinearMap, IntertwiningMap.coe_toLinearMap,
      equivFinsuppOfBasisLeft_intertwiningMapBaseChangeHom_one_tmul, LinearEquiv.apply_symm_apply,
      Finsupp.ofSupportFinite_coe, coordIntertwiningMap_apply]

/-- **Free scalar extension commutes with intertwiner spaces.** For representations `ρ` and `σ`
of a monoid over a commutative ring `K`, with `ρ` finitely generated over the group algebra
`K[G]`, and a commutative `K`-algebra `L` that is free over `K`, the map `a ⊗ f ↦ a • (L ⊗ f)`
identifies `L ⊗[K] Hom_G(ρ, σ)` with the intertwining maps between the base changes. The monoid
need not be finite, and the target `σ` is arbitrary. -/
noncomputable def intertwiningMapBaseChangeEquivOfFree [Module.Free K L]
    (ρ : Representation K G V) (σ : Representation K G W) [Module.Finite K[G] ρ.asModule] :
    L ⊗[K] IntertwiningMap ρ σ ≃ₗ[L] IntertwiningMap (baseChange L ρ) (baseChange L σ) :=
  LinearEquiv.ofBijective _ (intertwiningMapBaseChangeHom_bijective ρ σ)

/-- Scalar extension of the intertwiner space sends a pure tensor to the corresponding scalar
multiple of the base-changed intertwining map. -/
@[simp]
theorem intertwiningMapBaseChangeEquivOfFree_tmul [Module.Free K L] (ρ : Representation K G V)
    (σ : Representation K G W) [Module.Finite K[G] ρ.asModule] (a : L) (f : IntertwiningMap ρ σ) :
    intertwiningMapBaseChangeEquivOfFree ρ σ (a ⊗ₜ[K] f) = a • f.baseChange L :=
  IntertwiningMap.ext <| by
    rw [intertwiningMapBaseChangeEquivOfFree, LinearEquiv.ofBijective_apply,
      toLinearMap_intertwiningMapBaseChangeHom, intertwiningMapBaseChangeLinearMap_tmul,
      IntertwiningMap.toLinearMap_smul, IntertwiningMap.toLinearMap_baseChange]

/-- The inverse of the scalar extension of the intertwiner space sends a base-changed intertwining
map to its canonical pure tensor. -/
@[simp]
theorem intertwiningMapBaseChangeEquivOfFree_symm_baseChange [Module.Free K L]
    (ρ : Representation K G V) (σ : Representation K G W) [Module.Finite K[G] ρ.asModule]
    (f : IntertwiningMap ρ σ) :
    (intertwiningMapBaseChangeEquivOfFree ρ σ).symm (f.baseChange L) = 1 ⊗ₜ[K] f := by
  rw [LinearEquiv.symm_apply_eq, intertwiningMapBaseChangeEquivOfFree_tmul, one_smul]

end Intertwiner

section Field

variable {K L G V W : Type*} [Field K] [CommRing L] [Nontrivial L] [Algebra K L] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **Intertwiner dimensions are unchanged by scalar extension.** For representations of any
monoid over a field `K`, with source finitely generated over `K[G]`, and a nonzero commutative
`K`-algebra `L`, the intertwiner space of the base changes has the same dimension over `L` as the
original one over `K`. -/
theorem finrank_intertwiningMap_baseChange (ρ : Representation K G V)
    (σ : Representation K G W) [Module.Finite K[G] ρ.asModule] :
    Module.finrank L (IntertwiningMap (baseChange L ρ) (baseChange L σ)) =
      Module.finrank K (IntertwiningMap ρ σ) := by
  rw [← (intertwiningMapBaseChangeEquivOfFree ρ σ).finrank_eq, Module.finrank_baseChange]

end Field

end Representation
