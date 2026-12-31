/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PointsHom
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Transporter
import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.Rigidity
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Specialization
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Rigidity of homomorphisms from a diagonalizable group

Let `k` be an algebraically closed field, `G = Spec H` an affine group of finite type over `k`, and
`D(X)` the diagonalizable group over `k` with character group `X`. A homomorphism
`ν : D(X)_R → G_R` over a `k`-algebra `R` is a family of homomorphisms with base `Spec R`. If
`Spec R` is connected, then the family is constant up to conjugation: for two homomorphisms
`s, t : R → K` to an algebraically closed field, one element of `G(K)` conjugates the homomorphisms
`D(X)(K) → G(K)` given by `s` and `t`.

The proof reduces to finite groups. As `G` is of finite type, `ν` factors through `D(M)` for a
finitely generated subgroup `M` of `X`, so that `X` can be taken finitely generated. Then the
torsion points of `D(X)` over `k` of order invertible in `k` are dense, and each finite set of them
lies in a finite subgroup of invertible order. The homomorphisms from such a finite group form one
orbit on each connected component of their moduli space, so the two members of the family are
conjugate on it. As `H` is Noetherian, one element of `G(K)` works for all torsion points, and then
for all points by density.

As a consequence, each homomorphism `D(X) → G` over an algebraically closed extension `K` of `k` is
conjugate to one over `k`, in the sense of `K`-points: it is defined over a finitely generated
`k`-subalgebra `A` of `K`, whose spectrum is connected and has a `k`-point. Diagonalizable closed
subgroups are the case of closed embeddings.

If `X` has `p`-torsion for the characteristic `p` of `k`, then `D(X)` is not reduced, and the
statements about `K`-points here are weaker than the ones about homomorphisms of group schemes.

## Main results

* `TauCeti.DiagonalizableGroup.exists_forall_mul_pointsHomOfBaseChange_mul_inv_eq`: the members of
  a family of homomorphisms `D(X) → G` with a connected base are conjugate.
* `TauCeti.DiagonalizableGroup.exists_forall_mul_mapDomain_mul_inv_eq`: a homomorphism `D(X) → G`
  over `K` is conjugate on `K`-points to one over `k`, which is a closed embedding if the first is.

## References

* M. Demazure, A. Grothendieck, *SGA 3*, Exposé IX, §3 (lifting and conjugacy of homomorphisms from
  groups of multiplicative type) and §4 (density of the torsion points).
* B. Conrad, *Reductive Group Schemes* (2014), Appendix B.
-/

public section

open WithConv CategoryTheory
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

universe u

variable {k H R K : Type u} {X : Type*} [Field k] [IsAlgClosed k] [CommRing H]
  [_root_.HopfAlgebra k H] [CommGroup X] [CommRing R] [Algebra k R] [Field K]
  [Algebra k K]

/-- If `g ∈ G(K)` conjugates the members `s` and `t` of the family `ν` at the torsion points of
`D(X)` over `k` of order invertible in `k`, then it does so at all points of `D(X)` over `K`. The
two sides at the universal point of `D(X)` differ by an element of `K[X]` which vanishes at the
torsion points. -/
private theorem forall_mul_pointsHomOfBaseChange_mul_inv_eq [IsMulFG X]
    (ν : R ⊗[k] H →ₐc[R] MonoidAlgebra R X)
    (s t : R →ₐ[k] K) (g : WithConv (H →ₐ[k] K))
    (hg : ∀ z : WithConv (MonoidAlgebra k X →ₐ[k] k), (orderOf z : k) ≠ 0 →
      g * pointsHomOfBaseChange ν s (AlgHom.mapValue (Algebra.ofId k K) z) * g⁻¹ =
        pointsHomOfBaseChange ν t (AlgHom.mapValue (Algebra.ofId k K) z))
    (z : WithConv (MonoidAlgebra k X →ₐ[k] K)) :
    g * pointsHomOfBaseChange ν s z * g⁻¹ = pointsHomOfBaseChange ν t z := by
  -- The universal point of `D(X)` over `K`, and its specialization at a point `z`.
  let i : K →ₐ[k] MonoidAlgebra K X := IsScalarTower.toAlgHom k K _
  let univ : WithConv (MonoidAlgebra k X →ₐ[k] MonoidAlgebra K X) :=
    toConv (MonoidAlgebra.mapAlgHom X (Algebra.ofId k K))
  let ev (z : WithConv (MonoidAlgebra k X →ₐ[k] K)) : MonoidAlgebra K X →ₐ[K] K :=
    MonoidAlgebra.lift K K X ((Units.coeHom K).comp (charOfPoint z.ofConv))
  have hev (z) : ((ev z).restrictScalars k).comp i = AlgHom.id k K :=
    AlgHom.ext fun a ↦ (ev z).commutes a
  have huniv (z) : AlgHom.mapValue ((ev z).restrictScalars k) univ = z := by
    ext x
    simp [univ, ev]
  have hs (z) (r : R →ₐ[k] K) : AlgHom.mapValue ((ev z).restrictScalars k)
      (pointsHomOfBaseChange ν (i.comp r) univ) = pointsHomOfBaseChange ν r z := by
    rw [mapValue_pointsHomOfBaseChange, huniv, ← AlgHom.comp_assoc, hev, AlgHom.id_comp]
  have hgi (z) : AlgHom.mapValue ((ev z).restrictScalars k) (AlgHom.mapValue i g) = g := by
    rw [AlgHom.mapValue_mapValue, hev, AlgHom.mapValue_id, MonoidHom.id_apply]
  refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
  let a : MonoidAlgebra K X := (AlgHom.mapValue i g * pointsHomOfBaseChange ν (i.comp s) univ *
    (AlgHom.mapValue i g)⁻¹).ofConv h - (pointsHomOfBaseChange ν (i.comp t) univ).ofConv h
  have hof (z) (y : WithConv (H →ₐ[k] MonoidAlgebra K X)) :
      ev z (y.ofConv h) = (AlgHom.mapValue ((ev z).restrictScalars k) y).ofConv h := by simp
  have ha (z) : ev z a = (g * pointsHomOfBaseChange ν s z * g⁻¹).ofConv h -
      (pointsHomOfBaseChange ν t z).ofConv h := by
    simp only [a, map_sub, hof, map_mul, map_inv, hgi, hs]
  rw [← sub_eq_zero, ← ha]
  refine MonoidAlgebra.lift_eq_zero_of_forall_natCast_orderOf_ne_zero (k := k) (fun χ hχ ↦ ?_) _
  have h0 := ha (AlgHom.mapValue (Algebra.ofId k K) (toConv (point χ)))
  have hχ' : (orderOf (toConv (point χ) : WithConv (MonoidAlgebra k X →ₐ[k] k)) : k) ≠ 0 := by
    rwa [← pointsMulEquiv_symm_apply, MulEquiv.orderOf_eq (pointsMulEquiv (R := k) (A := k)).symm χ]
  -- The specialization at the point of `χ` is the evaluation at the character `χ`.
  have hevχ : ev (AlgHom.mapValue (Algebra.ofId k K) (toConv (point χ))) = MonoidAlgebra.lift K K X
      (((algebraMap k K : k →* K).comp (Units.coeHom k)).comp χ) := by
    simp only [ev]
    exact congrArg (MonoidAlgebra.lift K K X) (MonoidHom.ext fun x ↦ by simp)
  rwa [hg _ hχ', sub_self, hevχ] at h0

/-- The case of a finitely generated group `X` of
`exists_forall_mul_pointsHomOfBaseChange_mul_inv_eq`. -/
private theorem exists_forall_mul_pointsHomOfBaseChange_mul_inv_eq_of_isMulFG
    [Algebra.FiniteType k H] [IsMulFG X]
    [ConnectedSpace (PrimeSpectrum R)] [IsAlgClosed K] (ν : R ⊗[k] H →ₐc[R] MonoidAlgebra R X)
    (s t : R →ₐ[k] K) :
    ∃ g : WithConv (H →ₐ[k] K), ∀ z,
      g * pointsHomOfBaseChange ν s z * g⁻¹ = pointsHomOfBaseChange ν t z := by
  -- `T` is the set of the torsion points of `D(X)` over `k` of order invertible in `k`.
  let T := {z : WithConv (MonoidAlgebra k X →ₐ[k] k) // (orderOf z : k) ≠ 0}
  let c := AlgHom.mapValue (H := MonoidAlgebra k X) (Algebra.ofId k K)
  let b := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K)
  -- Each finite part of `T` is contained in the image of a finite group of invertible order.
  have hfin (S : Finset T) : ∃ g : WithConv (H →ₐ[k] K), ∀ z ∈ S,
      g * pointsHomOfBaseChange ν s (c z.val) * g⁻¹ = pointsHomOfBaseChange ν t (c z.val) := by
    classical
    let Γ := ∀ z : S, Subgroup.zpowers z.val.val
    let θ : Γ →* WithConv (MonoidAlgebra k X →ₐ[k] k) :=
      MonoidHom.noncommPiCoprod (fun z ↦ (Subgroup.zpowers z.val.val).subtype)
        fun _ _ _ _ _ ↦ Commute.all _ _
    have hΓ : (Nat.card Γ : k) ≠ 0 := by
      rw [Nat.card_pi, Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.2 fun z _ ↦ by
        rw [Nat.card_zpowers]
        exact z.val.property
    obtain ⟨g, hg⟩ := HopfAlgebra.exists_forall_mul_mapValue_mul_inv_eq hΓ
      ((pointsHomOfBaseChange ν (AlgHom.id k R)).comp
        ((AlgHom.mapValue (Algebra.ofId k R)).comp θ)) s t
    refine ⟨g, fun z hz ↦ ?_⟩
    have hθ : θ (Pi.mulSingle ⟨z, hz⟩ ⟨z.val, Subgroup.mem_zpowers _⟩) = z.val :=
      MonoidHom.noncommPiCoprod_mulSingle _ _ _
    have h := hg (Pi.mulSingle ⟨z, hz⟩ ⟨z.val, Subgroup.mem_zpowers _⟩)
    simpa only [MonoidHom.comp_apply, hθ, mapValue_pointsHomOfBaseChange, AlgHom.comp_id,
      AlgHom.mapValue_mapValue_ofId] using h
  have : Algebra.FiniteType K (K ⊗[k] H) := inferInstance
  obtain ⟨g, hg⟩ := HopfAlgebra.exists_forall_mul_mul_inv_eq (K := K) (H := K ⊗[k] H)
    (g := fun z : T ↦ b (pointsHomOfBaseChange ν s (c z.val)))
    (g' := fun z : T ↦ b (pointsHomOfBaseChange ν t (c z.val))) fun S ↦ by
      obtain ⟨g, hg⟩ := hfin S
      refine ⟨K, inferInstance, inferInstance, inferInstance, b g, fun z hz ↦ ?_⟩
      rw [Algebra.ofId_self, AlgHom.mapValue_id]
      simp only [MonoidHom.id_apply, ← map_mul, ← map_inv, hg z hz]
  refine ⟨b.symm g, forall_mul_pointsHomOfBaseChange_mul_inv_eq ν s t _ fun z hz ↦ ?_⟩
  exact b.injective (by simpa only [map_mul, map_inv, b.apply_symm_apply] using hg ⟨z, hz⟩)

/-- **Rigidity of homomorphisms from a diagonalizable group.** Let `G = Spec H` be an affine
group of finite type over an algebraically closed field `k`, let `X` be a commutative group, and let
`ν : D(X)_R → G_R` be a homomorphism over a `k`-algebra `R` with connected spectrum. Then the
homomorphisms `D(X)(K) → G(K)` given by `ν` at two points `s` and `t` of `Spec R` with values in an
algebraically closed field `K` are conjugate by an element of `G(K)`. -/
theorem exists_forall_mul_pointsHomOfBaseChange_mul_inv_eq [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum R)] [IsAlgClosed K] (ν : R ⊗[k] H →ₐc[R] MonoidAlgebra R X)
    (s t : R →ₐ[k] K) :
    ∃ g : WithConv (H →ₐ[k] K), ∀ z,
      g * pointsHomOfBaseChange ν s z * g⁻¹ = pointsHomOfBaseChange ν t z := by
  -- The homomorphism `ν` factors through `D(M)` for a finitely generated subgroup `M` of `X`.
  obtain ⟨M, hM, ν', rfl⟩ := ν.exists_fg_mapDomainBialgHom_comp_eq
  have : IsMulFG M := Group.fg_iff_monoid_fg.mp ((Group.fg_iff_subgroup_fg M).mpr hM)
  obtain ⟨g, hg⟩ := exists_forall_mul_pointsHomOfBaseChange_mul_inv_eq_of_isMulFG ν' s t
  exact ⟨g, fun z ↦ by simp only [pointsHomOfBaseChange_mapDomainBialgHom_comp, hg]⟩

/-- The case of a closed embedding of `exists_forall_mul_mapDomain_mul_inv_eq`. -/
private theorem exists_surjective_forall_mul_mapDomain_mul_inv_eq [IsAlgClosed K] {X : Type u}
    [CommGroup X] [Algebra.FiniteType k H] (φ : K ⊗[k] H →ₐc[K] MonoidAlgebra K X)
    (hφ : Function.Surjective φ) :
    ∃ (ψ : H →ₐc[k] MonoidAlgebra k X) (g : WithConv (H →ₐ[k] K)), Function.Surjective ψ ∧
      ∀ z, g * BialgHom.mapDomain ψ z * g⁻¹ = pointsHomOfBaseChange φ (AlgHom.id k K) z := by
  -- The coordinate ring `K[X]` is a quotient of `K ⊗[k] H`, so that `X` is finitely generated.
  have : Algebra.FiniteType K (MonoidAlgebra K X) := .of_surjective φ.toAlgHom hφ
  have : IsMulFG X := MonoidAlgebra.fg_of_finiteType (R := K)
  let G := FGCommGrpCat.of X
  let H' := _root_.CommHopfAlgCat.of k H
  let Φ : CommHopfAlgCat.baseChange (K := K) H' ⟶ (coordinateRing K G).obj :=
    _root_.CommHopfAlgCat.ofHom φ
  -- The homomorphism is defined over a finitely generated subalgebra `A` of `K`.
  obtain ⟨A, hA, φA, hφA, hΦ⟩ := exists_fg_subalgebra_descent Φ
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.mp hA
  -- Specialize along a `k`-point `s` of `A`.
  obtain ⟨s⟩ := nonempty_algHom (k := k) (K := k) (A := A)
  let ψ := (specialization s φA).hom
  obtain ⟨g, hg⟩ := exists_forall_mul_pointsHomOfBaseChange_mul_inv_eq φA.hom
    ((Algebra.ofId k K).comp s) A.val
  refine ⟨ψ, g, specialization_hom_surjective s (hφA hφ), fun z ↦ ?_⟩
  -- The coefficients of `φ` and of `ψ` are the images of those of `φA` in `K` and in `k`.
  have hφ' (h : H) : φ (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom X A.val (φA.hom (1 ⊗ₜ h)) := by
    have hval : IsScalarTower.toAlgHom k A K = A.val := AlgHom.ext A.algebraMap_apply
    have h' := baseChangeTowerIso_inv_comp_baseChangeMap_comp_hom_one_tmul (K := K) φA h
    rwa [hΦ, hval, _root_.CommHopfAlgCat.hom_ofHom] at h'
  have hψ (h : H) : ψ.monoidAlgebraBaseChange k (1 ⊗ₜ h) =
      MonoidAlgebra.mapAlgHom X s (φA.hom (1 ⊗ₜ h)) := by
    rw [BialgHom.monoidAlgebraBaseChange_tmul, one_smul, Algebra.ofId_self,
      MonoidAlgebra.mapAlgHom_id, AlgHom.id_apply]
    exact specialization_hom_apply s φA h
  rw [pointsHomOfBaseChange_eq_of_forall_eq_mapAlgHom _ _ _ hφ', AlgHom.id_comp, ← hg,
    ← pointsHomOfBaseChange_eq_of_forall_eq_mapAlgHom _ _ _ hψ,
    pointsHomOfBaseChange_monoidAlgebraBaseChange]

/-- **Homomorphisms from a diagonalizable group are conjugate on points to homomorphisms over the
smaller field.** Let `K` be an algebraically closed extension of an algebraically closed field `k`,
let `G` be an affine group of finite type over `k`, and let `X` be a commutative group. For each
homomorphism `D(X)_K → G_K` over `K` there are a homomorphism `D(X) → G` over `k` and an element of
`G(K)` that conjugates the second homomorphism `D(X)(K) → G(K)` to the first. If the homomorphism
over `K` is a closed embedding, then so is the one over `k`: a diagonalizable closed subgroup over
`K` is conjugate on `K`-points to one over `k`. If `X` has torsion of order the characteristic of
`k`, this is weaker than conjugacy of the two homomorphisms of group schemes. -/
theorem exists_forall_mul_mapDomain_mul_inv_eq [IsAlgClosed K] {X : Type u} [CommGroup X]
    [Algebra.FiniteType k H] (φ : K ⊗[k] H →ₐc[K] MonoidAlgebra K X) :
    ∃ (ψ : H →ₐc[k] MonoidAlgebra k X) (g : WithConv (H →ₐ[k] K)),
      (Function.Surjective φ → Function.Surjective ψ) ∧
      ∀ z, g * BialgHom.mapDomain ψ z * g⁻¹ = pointsHomOfBaseChange φ (AlgHom.id k K) z := by
  -- The homomorphism is a quotient map `D(X) → D(M)` followed by a closed embedding.
  obtain ⟨M, φ', hφ', rfl⟩ := φ.exists_surjective_mapDomainBialgHom_comp_eq
  obtain ⟨ψ, g, hψ, hg⟩ := exists_surjective_forall_mul_mapDomain_mul_inv_eq φ' hφ'
  refine ⟨(MonoidAlgebra.mapDomainBialgHom k M.subtype).comp ψ, g, fun hφ ↦ ?_, fun z ↦ ?_⟩
  · rw [BialgHom.coe_comp] at hφ ⊢
    exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
      (MonoidAlgebra.surjective_of_mapDomainBialgHom_surjective hφ.of_comp)).comp hψ
  · rw [pointsHomOfBaseChange_mapDomainBialgHom_comp, ← hg, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply]

end TauCeti.DiagonalizableGroup
