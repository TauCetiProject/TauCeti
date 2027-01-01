/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Reductive.Isogeny
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.MonoidAlgebra.Finite
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.FiniteKernel
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Isogenies and split maximal tori

Let `f : G → G'` be an isogeny of affine groups over a commutative ring, and let `T` be a split
maximal torus of `G` which is its own centralizer on geometric points. If `f` restricts to a
homomorphism from `T` to a split torus `T'` in `G'`, then `T'` is a split maximal torus of `G'`. For
the proof, let `g` be a geometric point of `G` such that `f g` centralizes `T'`. The geometric
points of `T` form a divisible group and the kernel of `f` is finite, so `g` centralizes `T`
(`MonoidHom.commute_of_commute_map_of_isRootableBy`), and `g` is in `T`.

Over a nonzero ring, if `T` and `T'` have the same rank, then the homomorphism `T → T'` is injective
on characters.

Over a field of characteristic zero, let `G' → G` be an isogeny from a connected group to a
reductive group. It induces an isomorphism of Lie algebras, so the Lie algebra does not see its
kernel. A maximal torus does: the kernel is central, hence contained in every maximal torus of `G'`.
This file proves that the isogeny is an isomorphism as soon as the inclusion of a split maximal
torus `T → G` lifts to a homomorphism `T → G'`.

## Main declarations

* `TauCeti.SplitMaximalTorus.ofIsogeny`: the split maximal torus `T'` of `G'`.
* `TauCeti.CommHopfAlgCat.IsIsogeny.injective_of_mapDomainBialgHom_comp_eq`: the injectivity on
  characters, for a split torus `T'` which need not be maximal.
* `TauCeti.CommHopfAlgCat.IsIsogeny.isIso_of_comp_eq_coordinateMap`: in characteristic zero, an
  isogeny from a connected group to a reductive group is an isomorphism if a split maximal torus
  lifts along it.

## References

* B. Conrad, *Reductive group schemes*, §3.3.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 17 (centralizers of maximal tori) and 23
  (isogenies of reductive groups).
-/

public section

open CategoryTheory

universe u

namespace TauCeti

section OfIsogeny

variable {R : Type u} [CommRing R] {H K : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  {f : K ⟶ H} {r n : ℕ} (T : SplitMaximalTorus R H r)
  (hcent : ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k] (g : WithConv (H →ₐ[R] k)),
    (∀ t, Commute (T.coordinateMap.hom.mapDomain t) g) →
      g ∈ (T.coordinateMap.hom.mapDomain (A := k)).range)
  (hf : CommHopfAlgCat.IsIsogeny f)
  (π : K ⟶ (DiagonalizableGroup.coordinateRing R
    (SplitTorus.characterGroup (ULift.{u} (Fin n)))).obj) (hπ : Function.Surjective π.hom)
  (p : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
  (h : (MonoidAlgebra.mapDomainBialgHom R p).comp π.hom = T.coordinateMap.hom.comp f.hom)

include hcent hf h in
/-- The image of the torus `T` under the isogeny is its own centralizer on geometric points. -/
private theorem mem_range_mapDomain_of_isIsogeny (k : Type u) [Field k] [Algebra R k]
    [IsAlgClosed k] (x : WithConv (K →ₐ[R] k)) (hx : ∀ t, Commute (π.hom.mapDomain t) x) :
    x ∈ (π.hom.mapDomain (A := k)).range := by
  have hpt (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] k)) :
      f.hom.mapDomain (T.coordinateMap.hom.mapDomain t) =
        π.hom.mapDomain ((MonoidAlgebra.mapDomainBialgHom R p).mapDomain t) := by
    simp only [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, h]
  obtain ⟨g, rfl⟩ : ∃ g, f.hom.mapDomain g = x := by
    obtain ⟨g, hg⟩ := hf.mapPointsFunctor_app_surjective k x
    exact ⟨g, (BialgHom.mapDomain_apply _ _).trans
      ((CommHopfAlgCat.Hom.mapPointsFunctor_app_apply f (CommAlgCat.of R k) g).symm.trans hg)⟩
  have := BialgHom.finite_ker_mapDomain (K := k) hf.finite
  -- The points of `T` form the divisible group `(kˣ)ʳ`.
  let θ : (ULift.{u} (Fin r) → kˣ) →* WithConv (H →ₐ[R] k) :=
    T.coordinateMap.hom.mapDomain.comp (SplitTorus.pointsMulEquiv (R := R)).symm.toMonoidHom
  obtain ⟨t, rfl⟩ := hcent k g fun t ↦ by
    have hθ := MonoidHom.commute_of_commute_map_of_isRootableBy (F := f.hom.mapDomain) θ
      (g := g) (fun a ↦ hpt _ ▸ (hx _).symm) (SplitTorus.pointsMulEquiv t)
    simpa [θ] using hθ.symm
  exact ⟨_, (hpt t).symm⟩

variable [Algebra.FiniteType R K]

/-- **The image of a split maximal torus under an isogeny.** Let `f : G → G'` be an isogeny, and let
`T` be a split maximal torus of `G` which is its own centralizer on the points over every
algebraically closed field. Let `T'` be a split torus in `G'`, given by the restriction of functions
`π`, such that `f` restricts to a homomorphism `T → T'`, given by the homomorphism `p` of
characters. Then `T'` is a split maximal torus of `G'`. -/
noncomputable def SplitMaximalTorus.ofIsogeny : SplitMaximalTorus R K n :=
  .ofCentralizer π hπ (mem_range_mapDomain_of_isIsogeny T hcent hf π p h)

/-- The image of a split maximal torus under an isogeny is given by the restriction of functions
that defines it. -/
@[simp]
theorem SplitMaximalTorus.ofIsogeny_coordinateMap :
    (T.ofIsogeny hcent hf π hπ p h).coordinateMap = π :=
  ofCentralizer_coordinateMap _ _ _

/-- The isogeny `f` restricts to the homomorphism `T → T'` given by `p`, for `T'` the split maximal
torus `SplitMaximalTorus.ofIsogeny`. -/
theorem SplitMaximalTorus.mapDomainBialgHom_comp_ofIsogeny_coordinateMap :
    (MonoidAlgebra.mapDomainBialgHom R p).comp
      (T.ofIsogeny hcent hf π hπ p h).coordinateMap.hom = T.coordinateMap.hom.comp f.hom := by
  rw [ofIsogeny_coordinateMap, h]

end OfIsogeny

/-- Let an isogeny `G → G'` over a nonzero ring restrict to a homomorphism `T → T'`, where `T` is a
closed subgroup of `G`, and where `T` and `T'` are split tori of the same rank, with characters `X`
and `X'`. Then the homomorphism is injective on characters, because its cokernel on characters is
finite. -/
theorem CommHopfAlgCat.IsIsogeny.injective_of_mapDomainBialgHom_comp_eq {R : Type u} [CommRing R]
    [Nontrivial R] {H K : _root_.CommHopfAlgCat.{u} R} {f : K ⟶ H}
    (hf : CommHopfAlgCat.IsIsogeny f) {X X' : Type*} [AddCommGroup X] [AddCommGroup X']
    [Module.Finite ℤ X] [Module.Free ℤ X'] [Module.Finite ℤ X']
    (hrank : Module.finrank ℤ X' = Module.finrank ℤ X)
    {π : H →ₐc[R] MonoidAlgebra R (Multiplicative X)} (hπ : Function.Surjective π)
    {π' : K →ₐc[R] MonoidAlgebra R (Multiplicative X')} {p : Multiplicative X' →* Multiplicative X}
    (h : (MonoidAlgebra.mapDomainBialgHom R p).comp π' = π.comp f.hom) : Function.Injective p := by
  have hq : (MonoidAlgebra.mapDomainBialgHom R p).toAlgHom.Finite := by
    refine .of_comp_finite (f := π'.toAlgHom) ?_
    rw [← BialgHom.comp_toAlgHom, h, BialgHom.comp_toAlgHom]
    exact .comp (.of_surjective _ hπ) hf.finite
  have hp := (MonoidAlgebra.mapDomainRingHom_finite_iff_finite_quotient R p).mp
    (MonoidAlgebra.mapDomainBialgHom_toRingHom R p ▸ hq)
  -- Write `p` as a `ℤ`-linear map between the additive groups of characters.
  obtain ⟨p, rfl⟩ := AddMonoidHom.toMultiplicative.surjective p
  obtain ⟨p, rfl⟩ : ∃ q : X' →ₗ[ℤ] X, q.toAddMonoidHom = p :=
    ⟨p.toIntLinearMap, AddMonoidHom.ext fun x ↦ congrFun p.coe_toIntLinearMap x⟩
  refine (AddMonoidHom.toMultiplicative_injective_iff _).mpr ?_
  rw [LinearMap.toAddMonoidHom_coe]
  exact LinearMap.injective_of_finiteIndex_range
    (LinearMap.finite_quotient_range_toMultiplicative_iff.mp hp) hrank

end TauCeti

namespace TauCeti.CommHopfAlgCat.IsIsogeny

variable {k : Type u} [Field k] [CharZero k] {K C : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k K] {r : ℕ} {f : K ⟶ C}
  {τ : C ⟶ (DiagonalizableGroup.coordinateRing k
    (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj}

/-- The lifted torus contains every closed central subgroup of `Spec C`. -/
private theorem kerOfSurjective_le_of_isCentral (hf : IsIsogeny f)
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (T : SplitMaximalTorus k K r) (hC : geometricallyConnectedCommHopfAlgProperty k C)
    (hτ : f ≫ τ = T.coordinateMap) (hτs : Function.Surjective τ.hom) {I : HopfIdeal k C}
    (hI : I.IsCentral) : HopfIdeal.kerOfSurjective τ.hom hτs ≤ I := by
  have := hf.finiteType_target
  have hCr : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k C) :=
    (reductiveCommHopfAlgProperty_iff_of_isIsogeny (Q := FiniteTypeCommHopfAlgCat.of k K)
      (G := FiniteTypeCommHopfAlgCat.of k C) f hf hC).mp hK
  have := hK.smooth
  have := hCr.smooth
  have := hC.connectedSpace
  have hker := hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  have hcomp : τ.hom.comp f.hom = T.coordinateMap.hom := by
    rw [← _root_.CommHopfAlgCat.hom_comp, hτ]
  refine BialgHom.kerOfSurjective_le_of_isCentral hτs (fun y hy ↦ ?_) hI
  -- The image of `y` in `Lie(Spec K)` has weight zero, so it is tangent to `T`.
  have hy' : Derivation.dualCotangentMap f.hom y ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
    rw [← hcomp, ← hf.map_dualCotangentMap_adjointWeightSpace hker]
    exact Submodule.mem_map_of_mem hy
  have hT := (T.mem_adjointWeightSpace_one_iff hK).mp hy'
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap, T.lieSubalgebra_definingIdeal,
    LieHom.mem_range, ← hcomp] at hT
  obtain ⟨e, he⟩ := hT
  rw [derivationCompLieHom_comp, LieHom.comp_apply, ← derivationCompLieHom_apply] at he
  rw [BialgHom.lieSubalgebra_kerOfSurjective]
  exact ⟨e, (hf.derivationCompLieHom_bijective_of_etaleKernel hker).injective he⟩

/-- **An isogeny along which a split maximal torus lifts is an isomorphism.** In characteristic
zero, let `Spec C → Spec K` be an isogeny from a connected group to a reductive group with split
maximal torus `T`. If the inclusion of `T` factors through `Spec C`, then the isogeny is an
isomorphism. -/
theorem isIso_of_comp_eq_coordinateMap (hf : IsIsogeny f)
    (hK : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K))
    (T : SplitMaximalTorus k K r) (hC : geometricallyConnectedCommHopfAlgProperty k C)
    (hτ : f ≫ τ = T.coordinateMap) : IsIso f := by
  have hτs : Function.Surjective τ.hom := .of_comp (g := f.hom) <| by
    rw [← BialgHom.coe_comp, ← _root_.CommHopfAlgCat.hom_comp, hτ]
    exact T.surjective
  have hker := hf.kerOfSurjective_le_of_isCentral hK T hC hτ hτs
    (hf.isCentralIsogeny_of_charZero hC).isCentral_kernelHopfIdeal
  exact hf.isIso_of_kerOfSurjective_le_kernelHopfIdeal hτs (hτ ▸ T.surjective) hker

end TauCeti.CommHopfAlgCat.IsIsogeny
