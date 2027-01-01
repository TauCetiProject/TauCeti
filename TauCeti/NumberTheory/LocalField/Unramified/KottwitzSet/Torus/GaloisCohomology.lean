/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NewtonKernel
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NormCoinvariants
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.GaloisCohomology
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.GroupTheory.Finiteness

/-!
# The Galois cohomology of a torus inside `B(T)`

Let `E` be a nonarchimedean local field, `E^{ur}` its maximal unramified extension, and `T` a torus
over `E`, which may be ramified. Every class of the Galois cohomology group `H¹(E, T)` is
unramified, that is, inflation

`H¹(Gal(E^{ur}/E), T(E^{ur})) → H¹(E, T)`

is an isomorphism (`TauCeti.TorusCommHopfAlgCat.unramifiedH1MulEquivGaloisH1`). Its inverse,
followed by the evaluation of a cocycle at the arithmetic Frobenius, is a homomorphism

`H¹(E, T) → B(T)`

to Kottwitz's group of `σ`-conjugacy classes. It is injective, and its image is the set of classes
with trivial Newton point, which is the torsion subgroup of `B(T)`. Under the isomorphism of `B(T)`
with the coinvariants of the Galois group on the cocharacters of `T`, this is the torsion subgroup
of a finitely generated group. So `H¹(E, T)` is finite.

For a homomorphism from `T` to an affine group `G`, the results on the kernel of
`H¹(E, T) → H¹(E, G)` assume that the action of `Gal(E^{ur}/E)` on the discrete group `G(E^{ur})` is
continuous. This holds if `G` is of finite type.

## Main definitions

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `galoisH1ToKottwitzSet`: the homomorphism from `H¹(E, T)` to `B(T)`.
* `galoisH1MulEquivTorsion`: the isomorphism of `H¹(E, T)` with the torsion subgroup of `B(T)`.
* `galoisH1MulEquivTorsionCoinvariants`: the isomorphism of `H¹(E, T)` with the torsion subgroup of
  the coinvariants of the Galois group on the cocharacters of `T`.

## Main results

* `galoisH1ToKottwitzSet_infl`: the map to `B(T)` on an inflated class is the evaluation at the
  Frobenius.
* `galoisH1ToKottwitzSet_injective`: the map to `B(T)` is injective.
* `range_galoisH1ToKottwitzSet`: the image of the map to `B(T)` is the Newton kernel, and
  `range_galoisH1ToKottwitzSet_eq_torsion`: it is the torsion subgroup.
* `mapDomain_galoisH1ToKottwitzSet`: the map to `B(T)` is natural in `T`.
* `image_galoisH1ToKottwitzSet_setOf_map_eq_one`: for a closed subgroup `T` of an affine group `G`,
  the kernel of `H¹(E, T) → H¹(E, G)` maps onto the fibre of `B(T) → B(G)` over the class of `1`.
* `setOf_mapDomain_eq_mk_one_eq_torsion`: if `H¹(E, G)` is trivial, this fibre is the torsion
  subgroup of `B(T)`.
* `H¹(E, T)` is finite. This is an instance.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§1–2.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §1.3.3.
* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), §3.2.
-/

public section

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

variable (T : TorusCommHopfAlgCat.{u} E)

/-- **From the Galois cohomology of a torus to `B(T)`.** The homomorphism `H¹(E, T) → B(T)` sends
the inflation of the class of a cocycle `c` of `Gal(E^{ur}/E)` to the `σ`-conjugacy class of the
value of `c` at the arithmetic Frobenius. -/
noncomputable def galoisH1ToKottwitzSet : GaloisH1 E T.obj →* KottwitzSet E T.obj :=
  (nonabelianH1ToKottwitzSetHom E T.obj).comp T.unramifiedH1MulEquivGaloisH1.symm.toMonoidHom

/-- The map to `B(T)` is the inverse of the inflation isomorphism followed by the evaluation of a
cocycle at the arithmetic Frobenius. -/
theorem galoisH1ToKottwitzSet_apply (x : GaloisH1 E T.obj) :
    galoisH1ToKottwitzSet T x =
      nonabelianH1ToKottwitzSet E T.obj (T.unramifiedH1MulEquivGaloisH1.symm x) := by
  simp [galoisH1ToKottwitzSet]

/-- The map to `B(T)` on an inflated class, for any embedding of `E^{ur}` into the separable closure
of `E`. -/
@[simp]
theorem galoisH1ToKottwitzSet_infl (τ : Unramified E →ₐ[E] SeparableClosure E)
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E T.obj (Unramified E))) :
    galoisH1ToKottwitzSet T (GaloisPoints.infl T.obj τ x) =
      nonabelianH1ToKottwitzSet E T.obj x := by
  simp [galoisH1ToKottwitzSet_apply]

/-- **`H¹(E, T) → B(T)` is injective** for a torus `T`. -/
theorem galoisH1ToKottwitzSet_injective : Function.Injective (galoisH1ToKottwitzSet T) := by
  rw [funext (galoisH1ToKottwitzSet_apply T)]
  exact (nonabelianH1ToKottwitzSet_injective E T.obj).comp (MulEquiv.injective _)

/-- **The image of `H¹(E, T)` in `B(T)`** is the set of classes with trivial Newton morphism. See
Kottwitz, *B(G) for all local and global fields*, §1.3.3. -/
theorem range_galoisH1ToKottwitzSet :
    Set.range (galoisH1ToKottwitzSet T) = KottwitzSet.newtonKernel E T.obj := by
  rw [← range_nonabelianH1ToKottwitzSet, funext (galoisH1ToKottwitzSet_apply T)]
  exact T.unramifiedH1MulEquivGaloisH1.symm.surjective.range_comp _

/-- The image of `H¹(E, T)` in `B(T)` is the torsion subgroup. -/
theorem range_galoisH1ToKottwitzSet_eq_torsion :
    (galoisH1ToKottwitzSet T).range = CommGroup.torsion (KottwitzSet E T.obj) := by
  rw [← range_nonabelianH1ToKottwitzSetHom]
  exact MonoidHom.range_comp_of_surjective _ _ T.unramifiedH1MulEquivGaloisH1.symm.surjective

/-- **The Galois cohomology of a torus is the torsion of `B(T)`.** The isomorphism is the map
`galoisH1ToKottwitzSet`. -/
noncomputable def galoisH1MulEquivTorsion :
    GaloisH1 E T.obj ≃* CommGroup.torsion (KottwitzSet E T.obj) :=
  T.unramifiedH1MulEquivGaloisH1.symm.trans (nonabelianH1MulEquivTorsion E T.obj)

@[simp]
theorem coe_galoisH1MulEquivTorsion_apply (x : GaloisH1 E T.obj) :
    (galoisH1MulEquivTorsion T x : KottwitzSet E T.obj) = galoisH1ToKottwitzSet T x := by
  simp [galoisH1MulEquivTorsion, galoisH1ToKottwitzSet_apply]

@[simp]
theorem galoisH1ToKottwitzSet_galoisH1MulEquivTorsion_symm
    (x : CommGroup.torsion (KottwitzSet E T.obj)) :
    galoisH1ToKottwitzSet T ((galoisH1MulEquivTorsion T).symm x) = x := by
  rw [← coe_galoisH1MulEquivTorsion_apply, MulEquiv.apply_symm_apply]

/-- **Naturality in the torus.** A homomorphism `T' → T` of tori over `E`, given by a morphism `φ`
of coordinate rings, commutes with the maps from Galois cohomology to `B(T')` and `B(T)`. -/
theorem mapDomain_galoisH1ToKottwitzSet {T T' : TorusCommHopfAlgCat.{u} E}
    (φ : T.obj →ₐc[E] T'.obj) (x : GaloisH1 E T'.obj) :
    AlgHom.TwistedConjClasses.mapDomain _ φ (galoisH1ToKottwitzSet T' x) =
      galoisH1ToKottwitzSet T (GaloisH1.map φ x) := by
  obtain ⟨x, rfl⟩ := T'.unramifiedH1MulEquivGaloisH1.surjective x
  simp [TorusCommHopfAlgCat.map_unramifiedH1MulEquivGaloisH1, galoisH1ToKottwitzSet_apply,
    mapDomain_nonabelianH1ToKottwitzSet]

section Fiber

variable {T} {H : Type*} [Semiring H] [HopfAlgebra E H] (φ : H →ₐc[E] T.obj)

/-- The statement of `mapDomain_galoisH1ToKottwitzSet_eq_mk_one_iff`, if the comparison map of `G`
is injective. -/
private theorem mapDomain_galoisH1ToKottwitzSet_eq_mk_one_iff_of_injective
    (hinj : Function.Injective (nonabelianH1ToKottwitzSet E H)) {z : GaloisH1 E T.obj} :
    AlgHom.TwistedConjClasses.mapDomain _ φ (galoisH1ToKottwitzSet T z) = .mk _ 1 ↔
      GaloisH1.map φ z = 1 := by
  obtain ⟨z, rfl⟩ := T.unramifiedH1MulEquivGaloisH1.surjective z
  have τ : Unramified E →ₐ[E] SeparableClosure E := IsSepClosed.lift
  rw [T.unramifiedH1MulEquivGaloisH1_apply τ, galoisH1ToKottwitzSet_infl,
    mapDomain_nonabelianH1ToKottwitzSet, ← nonabelianH1ToKottwitzSet_one, hinj.eq_iff,
    GaloisH1.map_def, GaloisPoints.map_infl, GaloisPoints.infl_eq_one_iff]

variable {φ} in
/-- The statement of `image_galoisH1ToKottwitzSet_setOf_map_eq_one`, if the comparison map of `G`
is injective. -/
private theorem image_galoisH1ToKottwitzSet_setOf_map_eq_one_of_injective
    (hinj : Function.Injective (nonabelianH1ToKottwitzSet E H)) (hφ : Function.Surjective φ) :
    galoisH1ToKottwitzSet T '' {z | GaloisH1.map φ z = 1} =
      {c | AlgHom.TwistedConjClasses.mapDomain _ φ c = .mk _ 1} := by
  ext c
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact (mapDomain_galoisH1ToKottwitzSet_eq_mk_one_iff_of_injective φ hinj).2 hz
  · have hc' : c ∈ KottwitzSet.newtonKernel E T.obj := by
      rw [← KottwitzSet.mapDomain_mem_newtonKernel_iff hφ, Set.mem_ofPred.1 hc,
        ← nonabelianH1ToKottwitzSet_one]
      exact nonabelianH1ToKottwitzSet_mem_newtonKernel _
    rw [← range_galoisH1ToKottwitzSet] at hc'
    obtain ⟨z, rfl⟩ := hc'
    exact ⟨z, (mapDomain_galoisH1ToKottwitzSet_eq_mk_one_iff_of_injective φ hinj).1 hc, rfl⟩

/-- **The kernel of `H¹(E, T) → H¹(E, G)` inside `B(T)`.** Let `T → G` be a homomorphism from a
torus to an affine group, given by a morphism `φ` of coordinate rings. The Galois action on
`G(E^{ur})` is assumed to be continuous, which holds if `G` is of finite type. A class in `H¹(E, T)`
becomes trivial in `H¹(E, G)` exactly when its image in `B(T)` maps to the class of `1` in
`B(G)`. -/
theorem mapDomain_galoisH1ToKottwitzSet_eq_mk_one_iff
    [ContinuousSMul Gal(Unramified E/E) (GaloisPoints E H (Unramified E))]
    {z : GaloisH1 E T.obj} :
    AlgHom.TwistedConjClasses.mapDomain _ φ (galoisH1ToKottwitzSet T z) = .mk _ 1 ↔
      GaloisH1.map φ z = 1 :=
  mapDomain_galoisH1ToKottwitzSet_eq_mk_one_iff_of_injective φ
    (nonabelianH1ToKottwitzSet_injective E H)

variable {φ}

/-- **The fibre of `B(T) → B(G)` over the class of `1`**, for a closed subgroup `T` of `G` that is a
torus, is the image of the kernel of `H¹(E, T) → H¹(E, G)`. A homomorphism `T → G` with a nontrivial
kernel can have a larger fibre: for `G = 1` it is all of `B(T)`. The Galois action on `G(E^{ur})` is
assumed to be continuous, which holds if `G` is of finite type. -/
theorem image_galoisH1ToKottwitzSet_setOf_map_eq_one
    [ContinuousSMul Gal(Unramified E/E) (GaloisPoints E H (Unramified E))]
    (hφ : Function.Surjective φ) :
    galoisH1ToKottwitzSet T '' {z | GaloisH1.map φ z = 1} =
      {c | AlgHom.TwistedConjClasses.mapDomain _ φ c = .mk _ 1} :=
  image_galoisH1ToKottwitzSet_setOf_map_eq_one_of_injective
    (nonabelianH1ToKottwitzSet_injective E H) hφ

/-- If `H¹(E, G)` is trivial, for instance for `G = SL_n`, the fibre of `B(T) → B(G)` over the class
of `1` is the torsion subgroup of `B(T)`, for every closed subgroup `T` of `G` that is a torus. -/
theorem setOf_mapDomain_eq_mk_one_eq_torsion [Subsingleton (GaloisH1 E H)]
    (hφ : Function.Surjective φ) :
    {c | AlgHom.TwistedConjClasses.mapDomain _ φ c = .mk _ 1} =
      (CommGroup.torsion (KottwitzSet E T.obj) : Set (KottwitzSet E T.obj)) := by
  have τ : Unramified E →ₐ[E] SeparableClosure E := IsSepClosed.lift
  have := (GaloisPoints.infl_injective H τ).subsingleton
  rw [← image_galoisH1ToKottwitzSet_setOf_map_eq_one_of_injective
      (Function.injective_of_subsingleton _) hφ,
    ← range_galoisH1ToKottwitzSet_eq_torsion, MonoidHom.coe_range, ← Set.image_univ]
  exact congrArg _ (Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _)

end Fiber

section Coinvariants

open Representation TauCeti.MultiplicativeType

/-- **The group `H¹(E, T)` is finite** for a torus `T`, in every characteristic. -/
instance : Finite (GaloisH1 E T.obj) := by
  obtain ⟨M, _, ⟨e⟩⟩ := T.exists_nonempty_kottwitzSet_mulEquiv_coinvariants
  have : AddGroup.FG (cocharacterRepresentation E M T.obj).Coinvariants :=
    Module.Finite.iff_addGroup_fg.1 (Coinvariants.instFinite _)
  have : Group.FG (KottwitzSet E T.obj) := (isMulFG_congr e).2 inferInstance
  have := TauCeti.CommGroup.finite_torsion_of_fg (KottwitzSet E T.obj)
  exact .of_equiv _ (galoisH1MulEquivTorsion T).symm.toEquiv

variable {T} {M L : Type u} [Field M] [Algebra E M] [Normal E M] [FiniteDimensional E M]
  [Field L] [Algebra E L] [Algebra (Breve E) L] [IsScalarTower E (Breve E) L]
  [FiniteDimensional (Breve E) L] [IsGalois (Breve E) L] [Algebra M L] [IsScalarTower E M L]
  (hsplit : SplitsOver E M T.obj)
  (hφ : ∃ φ : L ≃ₐ[E] L, ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))

/-- **The Galois cohomology of a torus is the torsion of the coinvariants of its cocharacters.** Let
the torus `T` split over the finite normal extension `M` of `E`. The map from `H¹(E, T)` to `B(T)`,
followed by the Kottwitz map, is an isomorphism onto the torsion subgroup of the coinvariants of
`Gal(M/E)` on the cocharacters of `T` over `M`. The Kottwitz map `torusNormKottwitzMulEquiv` is
computed in a finite Galois extension `L` of `Breve E` that contains `M` and to which Frobenius
extends. -/
noncomputable def galoisH1MulEquivTorsionCoinvariants :
    GaloisH1 E T.obj ≃*
      CommGroup.torsion (Multiplicative (cocharacterRepresentation E M T.obj).Coinvariants) :=
  (galoisH1MulEquivTorsion T).trans <|
    Subgroup.congrOfMapEq (torusNormKottwitzMulEquiv hsplit hφ)
      (torusNormKottwitzMulEquiv hsplit hφ).map_torsion

/-- The isomorphism is the Kottwitz map of the class in `B(T)`. -/
@[simp]
theorem coe_galoisH1MulEquivTorsionCoinvariants_apply (x : GaloisH1 E T.obj) :
    (galoisH1MulEquivTorsionCoinvariants hsplit hφ x : Multiplicative _) =
      torusNormKottwitzMulEquiv hsplit hφ (galoisH1ToKottwitzSet T x) := by
  simp [galoisH1MulEquivTorsionCoinvariants]

/-- The class in `H¹(E, T)` of a torsion element `x` of the coinvariants maps to `x`. -/
@[simp]
theorem torusNormKottwitzMulEquiv_galoisH1MulEquivTorsionCoinvariants_symm
    (x : CommGroup.torsion (Multiplicative (cocharacterRepresentation E M T.obj).Coinvariants)) :
    torusNormKottwitzMulEquiv hsplit hφ
      (galoisH1ToKottwitzSet T ((galoisH1MulEquivTorsionCoinvariants hsplit hφ).symm x)) = x := by
  rw [← coe_galoisH1MulEquivTorsionCoinvariants_apply, MulEquiv.apply_symm_apply]

end Coinvariants

end TauCeti.MaxUnramifiedCompletion
