/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
import TauCeti.Algebra.AlgebraicGroup.Smooth.Points
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.FormalLifting.Basic
import TauCeti.GroupTheory.CrossedCocycle.FiniteGroup

/-!
# Smoothness of the scheme of crossed cocycles of a finite group

Let `G = Spec H` be a formally smooth affine group over a commutative ring `k`, and let a finite
group `Γ` act on `G` by automorphisms. Assume that the order of `Γ` is a unit in `k`. This file
proves that the scheme of crossed cocycles of `Γ` with values in `G` is formally smooth over `k`. It
also proves that the orbit map `g ↦ g • c` of each crossed cocycle `c` over `k` is formally smooth.

The proof compares the points of `G` over `A` and `B` for a homomorphism `f : A → B` whose kernel
`I` has square zero. The kernel of `G(A) → G(B)` is the additive group of the linear maps from the
cotangent space at the identity to `I`. The order of `Γ` is invertible on it, so that `H¹` and `H²`
of `Γ` with values in it vanish. For Langlands parameters `Γ` is a finite quotient of wild inertia,
a `p`-group, and `p` is invertible in `k`.

## Main results

* `TauCeti.CrossedCocycle.exists_mem_congruenceSubgroup_smul_eq_of_map_eq`: rigidity. Two crossed
  cocycles over `A` with the same image over `B` differ by a point that is `1` modulo `I`.
* `TauCeti.CrossedCocycle.exists_map_mapValue_eq_of_surjective`: lifting of crossed cocycles.
* `TauCeti.CrossedCocycle.exists_mapValue_eq_and_smul_eq_of_surjective`: lifting of gauge
  transformations.
* `CategoryTheory.Functor.CorepresentableBy.formallySmooth_of_crossedCocycle`: the scheme of
  crossed cocycles is formally smooth.
* `CategoryTheory.Functor.CorepresentableBy.formallySmooth_crossedCocycleOrbitHom`: the orbit
  maps are formally smooth.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §2 and §3.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open CategoryTheory

namespace TauCeti

namespace CrossedCocycle

open TauCeti.HopfAlgebra TauCeti.CommHopfAlgCat

universe u v

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type*} [Group Γ]
  [Finite Γ] {ρ : Γ →* Aut H} {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {f : A →ₐ[k] B} (hI : RingHom.ker (f : A →+* B) ^ 2 = ⊥) (hΓ : IsUnit (Nat.card Γ : A))

omit [Finite Γ] in
include hI in
private theorem isMulCommutative_ker_mapValue :
    IsMulCommutative (AlgHom.mapValue (H := H) f).ker := by
  rw [ker_mapValue_eq_congruenceSubgroup]
  exact isMulCommutative_congruenceSubgroup (by rw [← pow_two, hI])

omit [Group Γ] [Finite Γ] in
include hI hΓ in
private theorem bijective_pow_ker_mapValue :
    Function.Bijective fun x : (AlgHom.mapValue (H := H) f).ker ↦ x ^ Nat.card Γ := by
  rw [ker_mapValue_eq_congruenceSubgroup]
  exact bijective_pow_congruenceSubgroup_of_isUnit (by rw [← pow_two, hI]) hΓ

include hI hΓ

/-- **Rigidity of crossed cocycles of a finite group.** Let the kernel of `f : A → B` have square
zero, and let the order of `Γ` be a unit in `A`. Then two crossed cocycles with values in `G(A)` and
the same image in `G(B)` differ by the gauge action of a point of `G(A)` that is congruent to `1`
modulo the kernel of `f`. -/
theorem exists_mem_congruenceSubgroup_smul_eq_of_map_eq {c c' : CrossedCocycle (pointsAction ρ A)}
    (h : c.map _ (mapValue_pointsAction ρ f) = c'.map _ (mapValue_pointsAction ρ f)) :
    ∃ g ∈ congruenceSubgroup k H (RingHom.ker (f : A →+* B)), g • c = c' := by
  have := isMulCommutative_ker_mapValue (H := H) hI
  rw [← ker_mapValue_eq_congruenceSubgroup]
  exact exists_mem_ker_smul_eq_of_map_eq _ (bijective_pow_ker_mapValue hI hΓ) h

variable [Algebra.FormallySmooth k H] (hf : Function.Surjective f)

include hf

/-- **Lifting of crossed cocycles of a finite group.** Let `f : A → B` be surjective with a kernel
of square zero, and let the order of `Γ` be a unit in `A`. If `G` is formally smooth, then each
crossed cocycle with values in `G(B)` is the image of a crossed cocycle with values in `G(A)`. -/
theorem exists_map_mapValue_eq_of_surjective (c : CrossedCocycle (pointsAction ρ B)) :
    ∃ c' : CrossedCocycle (pointsAction ρ A), c'.map _ (mapValue_pointsAction ρ f) = c :=
  have := isMulCommutative_ker_mapValue (H := H) hI
  exists_map_eq_of_bijective_pow _ (bijective_pow_ker_mapValue hI hΓ)
    (AlgHom.mapValue_surjective_of_formallySmooth hf ⟨2, hI⟩) c

/-- **Lifting of gauge transformations.** Let `f : A → B` be surjective with a kernel of square
zero, and let the order of `Γ` be a unit in `A`. If `G` is formally smooth, then each point of
`G(B)` that carries the image of `c` to the image of `c'` lifts to a point of `G(A)` that carries
`c` to `c'`. -/
theorem exists_mapValue_eq_and_smul_eq_of_surjective {c c' : CrossedCocycle (pointsAction ρ A)}
    {g : WithConv (H →ₐ[k] B)}
    (h : g • c.map _ (mapValue_pointsAction ρ f) = c'.map _ (mapValue_pointsAction ρ f)) :
    ∃ g' : WithConv (H →ₐ[k] A), AlgHom.mapValue f g' = g ∧ g' • c = c' := by
  have := isMulCommutative_ker_mapValue (H := H) hI
  exact exists_apply_eq_and_smul_eq_of_bijective_pow _ (bijective_pow_ker_mapValue hI hΓ)
    (AlgHom.mapValue_surjective_of_formallySmooth hf ⟨2, hI⟩) h

end CrossedCocycle

end TauCeti

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti TauCeti.CommHopfAlgCat WithConv

universe u v w

section Scheme

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type w} [Group Γ]
  [Finite Γ] {ρ : Γ →* Aut H} {A : CommAlgCat.{max u w} k}
  (e : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun S ↦ pointsAction ρ S)
    fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x).CorepresentableBy A)
  [Algebra.FormallySmooth k H] (hΓ : IsUnit (Nat.card Γ : k))

include e hΓ in
/-- **The scheme of crossed cocycles of a finite group is formally smooth.** Let `G` be a formally
smooth affine group over `k` with an action of a finite group `Γ`, and let the order of `Γ` be a
unit in `k`. If `A` represents the crossed cocycles of `Γ` with values in `G`, then `A` is formally
smooth over `k`. -/
theorem formallySmooth_of_crossedCocycle : Algebra.FormallySmooth k A := by
  refine .of_comp_surjective fun B _ _ I hI p ↦ ?_
  have hB : IsUnit (Nat.card Γ : B) := by simpa using hΓ.map (algebraMap k B)
  obtain ⟨c, hc⟩ := CrossedCocycle.exists_map_mapValue_eq_of_surjective
    (f := Ideal.Quotient.mkₐ k I) (by rwa [Ideal.Quotient.mkₐ_ker]) hB
    (Ideal.Quotient.mkₐ_surjective k I)
    (e.homEquiv (Y := .of k (B ⧸ I)) (CommAlgCat.ofHom p))
  refine ⟨((e.homEquiv (Y := .of k B)).symm c).hom, ?_⟩
  have h : (e.homEquiv (Y := .of k B)).symm c ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) =
      CommAlgCat.ofHom p :=
    (e.homEquiv_symm_comp (Y := .of k B) c _).trans
      ((Equiv.symm_apply_eq (e.homEquiv (Y := .of k (B ⧸ I)))).2 hc)
  exact congrArg CommAlgCat.Hom.hom h

end Scheme

section OrbitMap

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type*} [Group Γ]
  [Finite Γ] {ρ : Γ →* Aut H} {A : CommAlgCat.{v} k}
  (e : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun S ↦ pointsAction ρ S)
    fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x).CorepresentableBy A)
  [Algebra.FormallySmooth k H] (hΓ : IsUnit (Nat.card Γ : k))

include hΓ in
/-- **The orbit maps of crossed cocycles of a finite group are formally smooth.** Let `G` be a
formally smooth affine group over `k` with an action of a finite group `Γ`, and let the order of `Γ`
be a unit in `k`. Then the orbit map of each crossed cocycle `c` with values in `G(k)` is formally
smooth. -/
theorem formallySmooth_crossedCocycleOrbitHom (c : CrossedCocycle (pointsAction ρ k)) :
    (e.crossedCocycleOrbitHom c : A →+* H).FormallySmooth := by
  algebraize [(e.crossedCocycleOrbitHom c : A →+* H)]
  have : IsScalarTower k A H := .of_algHom (e.crossedCocycleOrbitHom c)
  -- `algebraize` defines the algebra structure of `H` by the orbit map.
  have hφ : IsScalarTower.toAlgHom k A H = e.crossedCocycleOrbitHom c := AlgHom.ext fun _ ↦ rfl
  refine (FunctorOfPoints.formallySmooth_yoneda_map_iff (R := k) (B := .of k H)).mp
    ((FunctorOfPoints.formallySmooth_def _).mpr fun B I hI ↦
      (FunctorOfPoints.liftingMap_yoneda_map_surjective_iff _ B I).mpr ?_)
  rw [hφ]
  intro q g hqg
  have hB : IsUnit (Nat.card Γ : B) := by simpa using hΓ.map (algebraMap k B)
  -- The point `g` carries `c` to the reduction of the crossed cocycle of `q`.
  obtain ⟨g', hg', h⟩ := CrossedCocycle.exists_mapValue_eq_and_smul_eq_of_surjective
    (f := (CommAlgCat.quotientMk I).hom)
    (by rwa [CommAlgCat.hom_quotientMk, Ideal.Quotient.mkₐ_ker]) hB
    (by simpa using Ideal.Quotient.mkₐ_surjective k I) (c := mapCocycle c B) (c' := e.homEquiv q)
    (g := toConv g.hom) (by
      refine (congrArg (fun y : CrossedCocycle (pointsAction ρ (B ⧸ I)) ↦ toConv g.hom • y)
        (map_mapCocycle c (CommAlgCat.quotientMk I).hom)).trans ?_
      exact (e.homEquiv_ofHom_crossedCocycleOrbitHom_comp c g).symm.trans <|
        (congrArg e.homEquiv hqg.symm).trans (e.homEquiv_comp (CommAlgCat.quotientMk I) q))
  exact ⟨CommAlgCat.ofHom g'.ofConv,
    e.homEquiv.injective ((e.homEquiv_ofHom_crossedCocycleOrbitHom_comp c _).trans h),
    CommAlgCat.hom_ext (congrArg ofConv ((AlgHom.mapValue_apply _ _).symm.trans hg'))⟩

end OrbitMap

end CategoryTheory.Functor.CorepresentableBy
