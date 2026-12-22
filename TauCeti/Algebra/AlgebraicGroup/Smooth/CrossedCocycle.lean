/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.GroupTheory.CrossedCocycle.Functor
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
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

## Main definitions

* `TauCeti.crossedCocycleFunctor.orbitHom`: the homomorphism of coordinate rings of the orbit map.

## Main results

* `TauCeti.CrossedCocycle.exists_mem_congruenceSubgroup_smul_eq_of_map_eq`: rigidity. Two crossed
  cocycles over `A` with the same image over `B` differ by a point that is `1` modulo `I`.
* `TauCeti.CrossedCocycle.exists_map_mapValue_eq_of_surjective`: lifting of crossed cocycles.
* `TauCeti.CrossedCocycle.exists_mapValue_eq_and_smul_eq_of_surjective`: lifting of gauge
  transformations.
* `TauCeti.crossedCocycleFunctor.formallySmooth_of_corepresentableBy`: the scheme of crossed
  cocycles is formally smooth.
* `TauCeti.crossedCocycleFunctor.formallySmooth_orbitHom`: the orbit maps are formally smooth.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §2 and §3.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open CategoryTheory

namespace TauCeti

namespace CrossedCocycle

open TauCeti.HopfAlgebra TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*} [Group Γ]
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

omit hΓ [Finite Γ] in
include hf in
private theorem mapValue_surjective_of_ker_sq : Function.Surjective (AlgHom.mapValue (H := H) f) :=
  AlgHom.mapValue_surjective fun x ↦ ⟨Algebra.FormallySmooth.liftOfSurjective x f hf ⟨2, hI⟩,
    Algebra.FormallySmooth.comp_liftOfSurjective x f hf ⟨2, hI⟩⟩

include hf

/-- **Lifting of crossed cocycles of a finite group.** Let `f : A → B` be surjective with a kernel
of square zero, and let the order of `Γ` be a unit in `A`. If `G` is formally smooth, then each
crossed cocycle with values in `G(B)` is the image of a crossed cocycle with values in `G(A)`. -/
theorem exists_map_mapValue_eq_of_surjective (c : CrossedCocycle (pointsAction ρ B)) :
    ∃ c' : CrossedCocycle (pointsAction ρ A), c'.map _ (mapValue_pointsAction ρ f) = c :=
  have := isMulCommutative_ker_mapValue (H := H) hI
  exists_map_eq_of_bijective_pow _ (bijective_pow_ker_mapValue hI hΓ)
    (mapValue_surjective_of_ker_sq hI hf) c

/-- **Lifting of gauge transformations.** Let `f : A → B` be surjective with a kernel of square
zero, and let the order of `Γ` be a unit in `A`. If `G` is formally smooth, then each point of
`G(B)` that carries the image of `c` to the image of `c'` lifts to a point of `G(A)` that carries
`c` to `c'`. -/
theorem exists_mapValue_eq_and_smul_eq_of_surjective {c c' : CrossedCocycle (pointsAction ρ A)}
    {g : WithConv (H →ₐ[k] B)}
    (h : g • c.map _ (mapValue_pointsAction ρ f) = c'.map _ (mapValue_pointsAction ρ f)) :
    ∃ g' : WithConv (H →ₐ[k] A), AlgHom.mapValue f g' = g ∧ g' • c = c' := by
  obtain ⟨g₁, rfl⟩ := mapValue_surjective_of_ker_sq (H := H) hI hf g
  rw [← map_smul] at h
  obtain ⟨g₂, hg₂, h₂⟩ := exists_mem_congruenceSubgroup_smul_eq_of_map_eq hI hΓ h
  rw [← ker_mapValue_eq_congruenceSubgroup, MonoidHom.mem_ker] at hg₂
  exact ⟨g₂ * g₁, by rw [map_mul, hg₂, one_mul], by rw [mul_smul, h₂]⟩

end CrossedCocycle

namespace crossedCocycleFunctor

open TauCeti.HopfAlgebra TauCeti.CommHopfAlgCat WithConv

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*} [Group Γ]
  {ρ : Γ →* Aut H} {A : CommAlgCat.{u} k}
  (e : (crossedCocycleFunctor (pointsFunctor (R := k) (H := H)) (fun S ↦ pointsAction ρ S)
    fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x).CorepresentableBy A)

/-- The coordinate ring of the orbit map `g ↦ g • c` of a crossed cocycle `c` with values in `G(k)`.
It is the homomorphism from the coordinate ring `A` of the scheme of crossed cocycles to `H` that
classifies the gauge transform of `c` by the universal point of `G`. -/
noncomputable def orbitHom (c : CrossedCocycle (pointsAction ρ k)) : A →ₐ[k] H :=
  ((e.homEquiv (Y := .of k H)).symm (toConv (AlgHom.id k H) • mapCocycle c H)).hom

/-- The scalar extension of a crossed cocycle with values in `G(k)` is natural in the algebra. -/
private theorem map_mapCocycle (c : CrossedCocycle (pointsAction ρ k)) {B C : Type u} [CommRing B]
    [Algebra k B] [CommRing C] [Algebra k C] (f : B →ₐ[k] C) :
    (mapCocycle c B).map (AlgHom.mapValue f) (mapValue_pointsAction ρ f) = mapCocycle c C := by
  refine CrossedCocycle.ext fun γ ↦ ?_
  rw [CrossedCocycle.map_apply, mapCocycle_apply, mapCocycle_apply, AlgHom.mapValue_mapValue,
    Subsingleton.elim (f.comp (Algebra.ofId k B)) (Algebra.ofId k C)]

/-- The orbit map sends a point `g` of `G(S)` to the crossed cocycle `g • c`. -/
theorem homEquiv_comp_orbitHom (c : CrossedCocycle (pointsAction ρ k)) {S : CommAlgCat.{u} k}
    (g : H →ₐ[k] S) :
    e.homEquiv (CommAlgCat.ofHom (g.comp (orbitHom e c))) = toConv g • mapCocycle c S := by
  have h : CommAlgCat.ofHom (g.comp (orbitHom e c)) =
      (e.homEquiv (Y := .of k H)).symm (toConv (AlgHom.id k H) • mapCocycle c H) ≫
        CommAlgCat.ofHom g := by
    rw [orbitHom, CommAlgCat.ofHom_comp, CommAlgCat.ofHom_hom]
  have hg : AlgHom.mapValue g (toConv (AlgHom.id k H)) = toConv g := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id]
  -- The value of the functor at `f` is `CrossedCocycle.map`, by definition of the functor.
  refine (congrArg e.homEquiv h).trans <| ((Equiv.eq_symm_apply (e.homEquiv (Y := S))).1
    (e.homEquiv_symm_comp (Y := .of k H) _ (CommAlgCat.ofHom g))).trans ?_
  exact (CrossedCocycle.map_smul (AlgHom.mapValue g) (mapValue_pointsAction ρ g)
    (toConv (AlgHom.id k H)) (mapCocycle c H)).trans <|
      congrArg₂ (fun (x : WithConv (H →ₐ[k] S)) (y : CrossedCocycle (pointsAction ρ S)) ↦ x • y)
        hg (map_mapCocycle c g)

variable [Finite Γ] [Algebra.FormallySmooth k H] (hΓ : IsUnit (Nat.card Γ : k))

include hΓ

include e in
/-- **The scheme of crossed cocycles of a finite group is formally smooth.** Let `G` be a formally
smooth affine group over `k` with an action of a finite group `Γ`, and let the order of `Γ` be a
unit in `k`. If `A` represents the crossed cocycles of `Γ` with values in `G`, then `A` is formally
smooth over `k`. -/
theorem formallySmooth_of_corepresentableBy : Algebra.FormallySmooth k A := by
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

/-- **The orbit maps of crossed cocycles of a finite group are formally smooth.** Let `G` be a
formally smooth affine group over `k` with an action of a finite group `Γ`, and let the order of `Γ`
be a unit in `k`. Then the orbit map of each crossed cocycle `c` with values in `G(k)` is formally
smooth. -/
theorem formallySmooth_orbitHom (c : CrossedCocycle (pointsAction ρ k)) :
    (orbitHom e c : A →+* H).FormallySmooth := by
  algebraize [(orbitHom e c : A →+* H)]
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI p ↦ ?_
  let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k A H := .of_algebraMap_eq fun r ↦ ((orbitHom e c).commutes r).symm
  have hB : IsUnit (Nat.card Γ : B) := by simpa using hΓ.map (algebraMap k B)
  let q : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let g : H →ₐ[k] B ⧸ I := p.restrictScalars k
  -- The point `g` carries `c` to the reduction of the crossed cocycle of `q`.
  have hg : g.comp (orbitHom e c) = (Ideal.Quotient.mkₐ k I).comp q :=
    AlgHom.ext fun a ↦ p.commutes a
  obtain ⟨g', hg', h⟩ := CrossedCocycle.exists_mapValue_eq_and_smul_eq_of_surjective
    (f := Ideal.Quotient.mkₐ k I) (by rwa [Ideal.Quotient.mkₐ_ker]) hB
    (Ideal.Quotient.mkₐ_surjective k I) (c := mapCocycle c B)
    (c' := e.homEquiv (Y := .of k B) (CommAlgCat.ofHom q)) (g := toConv g) (by
      have h₁ := homEquiv_comp_orbitHom e c (S := .of k (B ⧸ I)) g
      have h₂ : CommAlgCat.ofHom (g.comp (orbitHom e c)) =
          CommAlgCat.ofHom q ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) := by
        rw [hg, CommAlgCat.ofHom_comp]
      refine (congrArg (fun y : CrossedCocycle (pointsAction ρ (B ⧸ I)) ↦ toConv g • y)
        (map_mapCocycle c (Ideal.Quotient.mkₐ k I))).trans ?_
      exact h₁.symm.trans <| (congrArg e.homEquiv h₂).trans <|
        e.homEquiv_comp (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)) (CommAlgCat.ofHom q))
  have hq : g'.ofConv.comp (orbitHom e c) = q := by
    have h₂ := (homEquiv_comp_orbitHom e c (S := .of k B) g'.ofConv).trans h
    exact congrArg CommAlgCat.Hom.hom (e.homEquiv.injective h₂)
  refine ⟨{ (g'.ofConv : H →+* B) with commutes' := fun a ↦ DFunLike.congr_fun hq a },
    AlgHom.ext fun x ↦ ?_⟩
  exact DFunLike.congr_fun
    (congrArg WithConv.ofConv ((AlgHom.mapValue_apply _ _).symm.trans hg')) x

end crossedCocycleFunctor

end TauCeti
