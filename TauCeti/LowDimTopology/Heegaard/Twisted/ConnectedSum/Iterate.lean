/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Homology
public import TauCeti.LowDimTopology.Heegaard.Twisted.ConnectedSum
import TauCeti.LinearAlgebra.Pi

/-!
# The twisted hat homology of a `k`-fold connected sum with `S¹ × S²`

The `k`-fold connected sum `Y # (S¹ × S²) # ⋯ # (S¹ × S²)` has the Heegaard diagram
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere r₀ k`, obtained from a pointed diagram of
`Y` by taking the connected sum with the genus-one diagram of `S¹ × S²` `k` times in the region
`r₀`. This file computes its twisted hat homology, with coefficients in the group ring
`R_k = 𝔽₂[Π_k]` of its periodic domains `Π_k`, from that of the original diagram, with
coefficients in `R = 𝔽₂[Π]`.

**Coefficients.** Each connected sum adds one periodic domain, the sphere class `B₁ - B₂` of its
two bigons. So the periodic domains of the `k`-fold sum are `Π × ℤᵏ`
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSpherePeriodicDomainsEquiv`): the `i`-th
coordinate of `ℤᵏ` counts the multiples of the sphere class of the `i`-th sum. The group ring `R_k`
is thus `R` with `k` Laurent variables `t₁, …, t_k` adjoined. The ring map
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedRetraction` `ε_k : R_k → R`
forgets the coordinates in `ℤᵏ`
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedRetraction_single_equiv`): it is
the identity on the group ring of the periodic domains of `Y` and the augmentation `tᵢ ↦ 1` on
the free factors.

**Homology.** By `TauCeti.HeegaardRegionSystem.twistedHatDifferential_sumCircleTimesSphere_single`,
each connected sum tensors the twisted hat complex with the Koszul complex of `1 + tᵢ`, and by
`TauCeti.HeegaardRegionSystem.homologyMap_sumCircleTimesSphereTwistedProjection_bijective` this does
not change the twisted homology. The hypotheses of that comparison are inherited by the connected
sum: `r₀` keeps a basepoint
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereRegion_mem_range_basepoint`), and the
sum stays nice (`TauCeti.HeegaardRegionSystem.isNice_iterateSumCircleTimesSphere_iff`) and weakly
admissible (`TauCeti.HeegaardRegionSystem.weaklyAdmissible_iterateSumCircleTimesSphere_iff`). So
the comparison iterates. Suppose that `r₀` contains a basepoint, that the original diagram is nice
and weakly admissible, and that its twisted hat differential squares to zero. Then:

* the twisted hat differential of the `k`-fold sum squares to zero
  (`HeegaardRegionSystem.twistedHatDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero`);
* the projection `c ↦ (y ↦ ε_k (c (y, q, …, q)))`, reading the coefficient at the generator with
  every new point equal to `q`
  (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedProjection_apply`), is a chain
  map inducing a bijection on twisted homology
  (`HeegaardRegionSystem.homologyMap_iterateSumCircleTimesSphereTwistedProjection_bijective`);
* hence the twisted homology of the `k`-fold sum is that of the original diagram
  (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedHomologyEquiv`), with `R_k`
  acting through `ε_k`
  (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedHomologyEquiv_smul`), so that
  each `1 + tᵢ` acts by zero
  (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_one_add_single_smul_eq_zero`).

For a diagram of a rational homology sphere, which has no periodic domains, `R` is the group ring
of the trivial group, a copy of `𝔽₂`, and the group ring `𝔽₂[t₁^{±1}, …, t_k^{±1}]` of the
`k`-fold sum acts on its twisted homology through the augmentation. As in the single sum, the
vanishing of the square of the original twisted differential is assumed, and the identification of
periodic domains with second homology and of counted domains with holomorphic disks is not
formalized here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSpherePeriodicDomainsEquiv`: the periodic
  domains of the `k`-fold connected sum are `Π × ℤᵏ`.
* `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedRetraction`: the ring map
  `ε_k : R_k → R` forgetting the sphere classes.
* `TauCeti.HeegaardRegionSystem.ReferenceDomains.iterateSumCircleTimesSphere`: the reference
  domains of the `k`-fold sum induced by reference domains of the original diagram.
* `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedProjection`: the projection
  `c ↦ (y ↦ ε_k (c (y, q, …, q)))`.
* `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedHomologyEquiv`: the
  identification of twisted homologies.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §8 (Floer homology with twisted
  coefficients, and the twisted Floer homology of connected sums with `S¹ × S²`).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §10 (the auxiliary connected sums `Y # (b - 1)(S¹ × S²)` and their twisted coefficients).
-/

public section

open Function MonoidAlgebra

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section PeriodicDomain

variable (r₀ : Region)

/-- The periodic domains of the `k`-fold connected sum with `S¹ × S²` in `r₀` are those of the
original diagram times `ℤᵏ`: the pair `(Q, a)` goes to the extension of `Q` over the bigons of all
the sums, plus `aᵢ` times the sphere class `B₁ - B₂` of the `i`-th sum. It iterates
`TauCeti.HeegaardRegionSystem.sumCircleTimesSpherePeriodicDomainsEquiv`, the last coordinate of
`ℤᵏ⁺¹` belonging to the last sum. -/
noncomputable def iterateSumCircleTimesSpherePeriodicDomainsEquiv :
    ∀ k, H.periodicDomains × (Fin k → ℤ) ≃+ (H.iterateSumCircleTimesSphere r₀ k).periodicDomains
  | 0 => AddEquiv.prodUnique
  | k + 1 => ((AddEquiv.prodCongr (AddEquiv.refl _)
      (LinearEquiv.piFinSnoc ℤ fun _ => ℤ).toAddEquiv).trans AddEquiv.prodAssoc.symm).trans
      ((AddEquiv.prodCongr (iterateSumCircleTimesSpherePeriodicDomainsEquiv k)
        (AddEquiv.refl ℤ)).trans
        ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSpherePeriodicDomainsEquiv
          (iterateSumCircleTimesSphereRegion r₀ k)))

/-- The periodic domains of the `0`-fold connected sum are those of the original diagram. -/
@[simp]
theorem iterateSumCircleTimesSpherePeriodicDomainsEquiv_zero_apply
    (c : H.periodicDomains × (Fin 0 → ℤ)) :
    H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ 0 c = c.1 :=
  AddEquiv.prodUnique_apply c

/-- The periodic domain of the `(k + 1)`-fold connected sum attached to `(Q, a)` is that of the
connected sum of the `k`-fold one attached to the periodic domain of the `k`-fold sum given by
`(Q, Fin.init a)` and to the last coordinate of `a`. -/
theorem iterateSumCircleTimesSpherePeriodicDomainsEquiv_succ_apply (k : ℕ)
    (c : H.periodicDomains × (Fin (k + 1) → ℤ)) :
    H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ (k + 1) c =
      (H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSpherePeriodicDomainsEquiv
        (iterateSumCircleTimesSphereRegion r₀ k)
        (H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ k (c.1, Fin.init c.2),
          c.2 (Fin.last k)) := by
  -- Unfold one step of the recursion; the result lands in the periodic domains of the connected sum
  -- of the `k`-fold sum, which are those of the `(k + 1)`-fold sum only up to unfolding.
  have h : H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ (k + 1) c =
      (H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSpherePeriodicDomainsEquiv
        (iterateSumCircleTimesSphereRegion r₀ k)
        (AddEquiv.prodCongr (H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ k)
          (AddEquiv.refl ℤ) (AddEquiv.prodAssoc.symm (AddEquiv.prodCongr (AddEquiv.refl _)
            (LinearEquiv.piFinSnoc ℤ fun _ => ℤ).toAddEquiv c))) :=
    (rfl)
  rw [h]
  congr 1
  simp [AddEquiv.prodCongr]

/-- The periodic domain of the original diagram underlying a periodic domain `P` of the
`(k + 1)`-fold connected sum is that underlying the periodic domain of the `k`-fold sum obtained by
splitting off the multiple of the sphere class of the last sum. -/
theorem iterateSumCircleTimesSpherePeriodicDomainsEquiv_succ_symm_apply_fst (k : ℕ)
    (P : (H.iterateSumCircleTimesSphere r₀ (k + 1)).periodicDomains) :
    ((H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ (k + 1)).symm P).1 =
      ((H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ k).symm
        (((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSpherePeriodicDomainsEquiv
          (iterateSumCircleTimesSphereRegion r₀ k)).symm P).1).1 := by
  obtain ⟨c, rfl⟩ := (H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ (k + 1)).surjective P
  rw [AddEquiv.symm_apply_apply, iterateSumCircleTimesSpherePeriodicDomainsEquiv_succ_apply,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end PeriodicDomain

section Retraction

variable (r₀ : Region)

/-- The ring map `ε_k` from the group ring of the periodic domains of the `k`-fold connected sum
with `S¹ × S²` in `r₀` to that of the original diagram, composed of the retractions
`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereTwistedRetraction` of the individual sums. It
forgets the multiples of the sphere classes
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedRetraction_single_equiv`). -/
noncomputable def iterateSumCircleTimesSphereTwistedRetraction :
    ∀ k, MonoidAlgebra (ZMod 2)
        (Multiplicative (H.iterateSumCircleTimesSphere r₀ k).periodicDomains) →+*
      MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)
  | 0 => RingHom.id _
  | k + 1 => (iterateSumCircleTimesSphereTwistedRetraction k).comp
      ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereTwistedRetraction
        (iterateSumCircleTimesSphereRegion r₀ k))

/-- The retraction of the `0`-fold connected sum is the identity. -/
theorem iterateSumCircleTimesSphereTwistedRetraction_zero :
    H.iterateSumCircleTimesSphereTwistedRetraction r₀ 0 = RingHom.id _ :=
  (rfl)

/-- The retraction of the `(k + 1)`-fold connected sum is the retraction of the last sum followed
by that of the `k`-fold one. -/
theorem iterateSumCircleTimesSphereTwistedRetraction_succ (k : ℕ) :
    H.iterateSumCircleTimesSphereTwistedRetraction r₀ (k + 1) =
      (H.iterateSumCircleTimesSphereTwistedRetraction r₀ k).comp
        ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereTwistedRetraction
          (iterateSumCircleTimesSphereRegion r₀ k)) :=
  (rfl)

/-- The retraction of the `(k + 1)`-fold connected sum applied to `a` is that of the `k`-fold one
applied to the retraction of `a` along the last sum. -/
theorem iterateSumCircleTimesSphereTwistedRetraction_succ_apply (k : ℕ)
    (a : MonoidAlgebra (ZMod 2)
      (Multiplicative (H.iterateSumCircleTimesSphere r₀ (k + 1)).periodicDomains)) :
    H.iterateSumCircleTimesSphereTwistedRetraction r₀ (k + 1) a =
      H.iterateSumCircleTimesSphereTwistedRetraction r₀ k
        ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereTwistedRetraction
          (iterateSumCircleTimesSphereRegion r₀ k) a) :=
  (rfl)

/-- The retraction of the `0`-fold connected sum is the identity. -/
@[simp]
theorem iterateSumCircleTimesSphereTwistedRetraction_zero_apply
    (a : MonoidAlgebra (ZMod 2)
      (Multiplicative (H.iterateSumCircleTimesSphere r₀ 0).periodicDomains)) :
    H.iterateSumCircleTimesSphereTwistedRetraction r₀ 0 a = a :=
  (rfl)

/-- The retraction sends the monomial `t^P` to the monomial of the periodic domain of the original
diagram underlying `P`. -/
theorem iterateSumCircleTimesSphereTwistedRetraction_single :
    ∀ (k : ℕ) (P : (H.iterateSumCircleTimesSphere r₀ k).periodicDomains) (a : ZMod 2),
      H.iterateSumCircleTimesSphereTwistedRetraction r₀ k (single (Multiplicative.ofAdd P) a) =
        single (Multiplicative.ofAdd
          ((H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ k).symm P).1) a
  | 0, P, a => by
    obtain ⟨c, rfl⟩ := (H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ 0).surjective P
    rw [iterateSumCircleTimesSphereTwistedRetraction_zero_apply, AddEquiv.symm_apply_apply,
      iterateSumCircleTimesSpherePeriodicDomainsEquiv_zero_apply]
    -- The two sides differ only in the type of periodic domains in which `c.1` is read: those of
    -- the `0`-fold sum, which is the original diagram by definition.
    rfl
  | k + 1, P, a => by
    rw [iterateSumCircleTimesSphereTwistedRetraction_succ_apply,
      iterateSumCircleTimesSpherePeriodicDomainsEquiv_succ_symm_apply_fst]
    exact (congrArg _
      ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereTwistedRetraction_single
        (iterateSumCircleTimesSphereRegion r₀ k) P a)).trans
        (iterateSumCircleTimesSphereTwistedRetraction_single k _ a)

/-- **The retraction forgets the sphere classes.** It sends the monomial of the periodic domain
attached to `(Q, a)` to the monomial `t^Q`: it is the identity on the group ring of the periodic
domains of the original diagram and the augmentation `tᵢ ↦ 1` on the free factors `ℤᵏ`. -/
@[simp]
theorem iterateSumCircleTimesSphereTwistedRetraction_single_equiv (k : ℕ)
    (c : H.periodicDomains × (Fin k → ℤ)) (a : ZMod 2) :
    H.iterateSumCircleTimesSphereTwistedRetraction r₀ k
        (single (Multiplicative.ofAdd (H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ k c))
          a) =
      single (Multiplicative.ofAdd c.1) a := by
  rw [iterateSumCircleTimesSphereTwistedRetraction_single, AddEquiv.symm_apply_apply]

/-- The retraction kills the Koszul coefficient `1 + tᵢ` of the `i`-th sum, where `tᵢ` is the
monomial of its sphere class. -/
@[simp]
theorem iterateSumCircleTimesSphereTwistedRetraction_one_add_single (k : ℕ) (i : Fin k) :
    H.iterateSumCircleTimesSphereTwistedRetraction r₀ k
      (1 + single (Multiplicative.ofAdd
        (H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ k (0, Pi.single i 1))) 1) = 0 := by
  simp [← one_def, ZModModule.add_self]

end Retraction

section ReferenceDomains

variable {H}

/-- The reference domains of the `k`-fold connected sum with `S¹ × S²` in `r₀` induced by
reference domains of the original diagram, by iterating
`TauCeti.HeegaardRegionSystem.ReferenceDomains.sumCircleTimesSphere`. -/
noncomputable def ReferenceDomains.iterateSumCircleTimesSphere (r : H.ReferenceDomains)
    (r₀ : Region) : ∀ k, (H.iterateSumCircleTimesSphere r₀ k).ReferenceDomains
  | 0 => r
  | k + 1 => (ReferenceDomains.iterateSumCircleTimesSphere r r₀ k).sumCircleTimesSphere
      (iterateSumCircleTimesSphereRegion r₀ k)

variable (r : H.ReferenceDomains) (r₀ : Region)

/-- The reference domains of the `0`-fold connected sum are the original ones. -/
@[simp]
theorem ReferenceDomains.iterateSumCircleTimesSphere_zero :
    r.iterateSumCircleTimesSphere r₀ 0 = r :=
  (rfl)

/-- The reference domains of the `(k + 1)`-fold connected sum are those induced on the connected
sum of the `k`-fold one by its reference domains. -/
theorem ReferenceDomains.iterateSumCircleTimesSphere_succ (k : ℕ) :
    r.iterateSumCircleTimesSphere r₀ (k + 1) =
      (r.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphere
        (iterateSumCircleTimesSphereRegion r₀ k) :=
  (rfl)

/-- The reference generator of `(x, ε)` is `(x₀, p, …, p)` for the reference generator `x₀` of
`x`. -/
@[simp]
theorem ReferenceDomains.iterateSumCircleTimesSphere_base :
    ∀ (k : ℕ) (x : H.Generator) (ε : Fin k → Fin 2),
      (r.iterateSumCircleTimesSphere r₀ k).base (H.iterateSumCircleTimesSphereGenerator r₀ x k ε) =
        H.iterateSumCircleTimesSphereGenerator r₀ (r.base x) k 0
  | 0, x, ε => by
    rw [iterateSumCircleTimesSphere_zero, iterateSumCircleTimesSphereGenerator_zero,
      iterateSumCircleTimesSphereGenerator_zero]
  | k + 1, x, ε => by
    rw [iterateSumCircleTimesSphere_succ, iterateSumCircleTimesSphereGenerator_succ,
      ReferenceDomains.sumCircleTimesSphere_base, iterateSumCircleTimesSphere_base k,
      iterateSumCircleTimesSphereGenerator_succ]
    -- `Fin.init 0` and `0 (Fin.last k)` are `0` by definition of `Fin.init` and of the zero tuple.
    rfl

end ReferenceDomains

section Homology

variable [Fintype Point] (r₀ : Region)

/-- The chain map from the twisted hat complex of the `k`-fold connected sum with `S¹ × S²` in
`r₀` to that of the original diagram: it reads the coefficient at the generator `(y, q, …, q)`, all
of whose new points are `q`, and sets the sphere classes to `1` in it,
`c ↦ (y ↦ ε_k (c (y, q, …, q)))`. It is semilinear along the retraction `ε_k`, and it is the
composite of the projections
`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereTwistedProjection` of the individual sums
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedProjection_succ_apply`). -/
noncomputable def iterateSumCircleTimesSphereTwistedProjection (k : ℕ) :
    ((H.iterateSumCircleTimesSphere r₀ k).Generator →₀
      MonoidAlgebra (ZMod 2) (Multiplicative (H.iterateSumCircleTimesSphere r₀ k).periodicDomains))
        →ₛₗ[H.iterateSumCircleTimesSphereTwistedRetraction r₀ k]
      H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) where
  toFun c := Finsupp.equivFunOnFinite.symm fun y =>
    H.iterateSumCircleTimesSphereTwistedRetraction r₀ k
      (c (H.iterateSumCircleTimesSphereGenerator r₀ y k 1))
  map_add' c c' := by ext; simp
  map_smul' a c := by ext; simp

/-- The projection reads the coefficient at `(y, q, …, q)`, with the sphere classes set to `1`. -/
@[simp]
theorem iterateSumCircleTimesSphereTwistedProjection_apply (k : ℕ)
    (c : (H.iterateSumCircleTimesSphere r₀ k).Generator →₀
      MonoidAlgebra (ZMod 2) (Multiplicative (H.iterateSumCircleTimesSphere r₀ k).periodicDomains))
    (y : H.Generator) :
    H.iterateSumCircleTimesSphereTwistedProjection r₀ k c y =
      H.iterateSumCircleTimesSphereTwistedRetraction r₀ k
        (c (H.iterateSumCircleTimesSphereGenerator r₀ y k 1)) := by
  simp [iterateSumCircleTimesSphereTwistedProjection]

/-- The projection of the `0`-fold connected sum is the identity. -/
theorem iterateSumCircleTimesSphereTwistedProjection_zero_apply
    (c : (H.iterateSumCircleTimesSphere r₀ 0).Generator →₀
      MonoidAlgebra (ZMod 2)
        (Multiplicative (H.iterateSumCircleTimesSphere r₀ 0).periodicDomains)) :
    H.iterateSumCircleTimesSphereTwistedProjection r₀ 0 c = c := by
  refine Finsupp.ext fun y => ?_
  rw [iterateSumCircleTimesSphereTwistedProjection_apply,
    iterateSumCircleTimesSphereTwistedRetraction_zero_apply,
    iterateSumCircleTimesSphereGenerator_zero]
  -- Both sides are `c y`, read in the group ring of the periodic domains of the `0`-fold sum and of
  -- the original diagram, which are the same by definition.
  rfl

/-- The projection of the `(k + 1)`-fold connected sum is the projection of the last sum followed
by that of the `k`-fold one. -/
theorem iterateSumCircleTimesSphereTwistedProjection_succ_apply (k : ℕ)
    (c : (H.iterateSumCircleTimesSphere r₀ (k + 1)).Generator →₀
      MonoidAlgebra (ZMod 2)
        (Multiplicative (H.iterateSumCircleTimesSphere r₀ (k + 1)).periodicDomains)) :
    H.iterateSumCircleTimesSphereTwistedProjection r₀ (k + 1) c =
      H.iterateSumCircleTimesSphereTwistedProjection r₀ k
        ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereTwistedProjection
          (iterateSumCircleTimesSphereRegion r₀ k) c) := by
  refine Finsupp.ext fun y => ?_
  rw [iterateSumCircleTimesSphereTwistedProjection_apply,
    iterateSumCircleTimesSphereTwistedProjection_apply,
    iterateSumCircleTimesSphereTwistedRetraction_succ_apply,
    iterateSumCircleTimesSphereGenerator_succ]
  exact congrArg _ ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereTwistedProjection_apply
    (iterateSumCircleTimesSphereRegion r₀ k) c _).symm

variable [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} (r : H.ReferenceDomains)
  {r₀} (hr₀ : r₀ ∈ Set.range H.basepoint) (hN : H.IsNice χ) (hW : H.WeaklyAdmissible)

include hr₀ hN hW in
/-- **The projection is a chain map.** In a weakly admissible nice diagram and for a region `r₀`
containing a basepoint, the projection `c ↦ (y ↦ ε_k (c (y, q, …, q)))` intertwines the twisted hat
differential of the `k`-fold connected sum with `S¹ × S²` with that of the original diagram. -/
theorem iterateSumCircleTimesSphereTwistedProjection_comp_twistedHatDifferential :
    ∀ k, H.iterateSumCircleTimesSphereTwistedProjection r₀ k ∘ₛₗ
        (H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
          (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k) =
      H.twistedHatDifferential r χ ∘ₛₗ H.iterateSumCircleTimesSphereTwistedProjection r₀ k
  | 0 => LinearMap.ext fun c => by
    simp only [LinearMap.comp_apply, iterateSumCircleTimesSphereTwistedProjection_zero_apply,
      iterateSumCircleTimesSphereEuler_zero, ReferenceDomains.iterateSumCircleTimesSphere_zero]
    -- The `0`-fold sum is the original diagram by definition.
    rfl
  | k + 1 => LinearMap.ext fun c => by
    have hstep := LinearMap.congr_fun
      (sumCircleTimesSphereTwistedProjection_comp_twistedHatDifferential
        (H.iterateSumCircleTimesSphere r₀ k) (r.iterateSumCircleTimesSphere r₀ k)
        (H.iterateSumCircleTimesSphereRegion_mem_range_basepoint hr₀ k)
        ((isNice_iterateSumCircleTimesSphere_iff hr₀ k).mpr hN)
        ((H.weaklyAdmissible_iterateSumCircleTimesSphere_iff r₀ k).mpr hW)) c
    have hk := LinearMap.congr_fun
      (iterateSumCircleTimesSphereTwistedProjection_comp_twistedHatDifferential k)
      ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereTwistedProjection
        (iterateSumCircleTimesSphereRegion r₀ k) c)
    simp only [LinearMap.comp_apply] at hstep hk ⊢
    rw [iterateSumCircleTimesSphereTwistedProjection_succ_apply,
      iterateSumCircleTimesSphereTwistedProjection_succ_apply, ← hk,
      iterateSumCircleTimesSphereEuler_succ, ReferenceDomains.iterateSumCircleTimesSphere_succ]
    exact congrArg _ hstep

include hr₀ hN hW in
/-- **The twisted hat differential of the `k`-fold connected sum with `S¹ × S²` squares to zero**
if that of the original diagram does, in a weakly admissible nice diagram and for a region `r₀`
containing a basepoint. -/
theorem twistedHatDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0) :
    ∀ k, (H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
        (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k) ∘ₗ
      (H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
        (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k) = 0
  | 0 => by
    rw [iterateSumCircleTimesSphereEuler_zero, ReferenceDomains.iterateSumCircleTimesSphere_zero]
    exact hd
  | k + 1 => by
    rw [iterateSumCircleTimesSphereEuler_succ, ReferenceDomains.iterateSumCircleTimesSphere_succ]
    exact twistedHatDifferential_sumCircleTimesSphere_comp_self_eq_zero
      (H.iterateSumCircleTimesSphere r₀ k) (r.iterateSumCircleTimesSphere r₀ k)
      (H.iterateSumCircleTimesSphereRegion_mem_range_basepoint hr₀ k)
      ((isNice_iterateSumCircleTimesSphere_iff hr₀ k).mpr hN)
      ((H.weaklyAdmissible_iterateSumCircleTimesSphere_iff r₀ k).mpr hW)
      (twistedHatDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero hd k)

include hr₀ hN hW in
/-- The bijectivity on homology of the projection, for any proofs that the twisted differential of
the `k`-fold connected sum squares to zero and that the projection is a chain map. Quantifying over
these proofs lets the induction rewrite the region Euler characteristics and reference domains of
the `(k + 1)`-fold sum into those of a single connected sum. -/
private theorem homologyMap_iterateSumCircleTimesSphereTwistedProjection_bijective_aux
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0) :
    ∀ k (hdk : (H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
          (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k) ∘ₗ
        (H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
          (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k) = 0)
      (hfk : H.iterateSumCircleTimesSphereTwistedProjection r₀ k ∘ₛₗ
          (H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
            (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k) =
        H.twistedHatDifferential r χ ∘ₛₗ H.iterateSumCircleTimesSphereTwistedProjection r₀ k),
      Bijective (LinearMap.homologyMap (H.iterateSumCircleTimesSphereTwistedProjection r₀ k)
        hdk hd hfk)
  | 0 => by
    rw [iterateSumCircleTimesSphereEuler_zero, ReferenceDomains.iterateSumCircleTimesSphere_zero]
    intro hdk hfk
    -- The projection of the `0`-fold sum is the identity, so it induces the identity on homology.
    have hid : ∀ z, LinearMap.homologyMap (H.iterateSumCircleTimesSphereTwistedProjection r₀ 0)
        hdk hd hfk z = z := by
      intro z
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      simp only [LinearMap.homologyMap_mk, iterateSumCircleTimesSphereTwistedProjection_zero_apply]
      -- The two cycles are `z`, as elements of the kernel of the same differential.
      rfl
    exact ⟨fun a b h => by rwa [hid, hid] at h, fun b => ⟨b, hid b⟩⟩
  | k + 1 => by
    rw [iterateSumCircleTimesSphereEuler_succ, ReferenceDomains.iterateSumCircleTimesSphere_succ]
    intro hdk hfk
    have hd' := H.twistedHatDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero r hr₀ hN hW
      hd k
    have hr := H.iterateSumCircleTimesSphereRegion_mem_range_basepoint hr₀ k
    have hNk := (isNice_iterateSumCircleTimesSphere_iff hr₀ k).mpr hN
    have hWk := (H.weaklyAdmissible_iterateSumCircleTimesSphere_iff r₀ k).mpr hW
    -- The projection of the `(k + 1)`-fold sum factors through the projection of the last sum,
    -- which induces a bijection on homology.
    have hcomp : ⇑(LinearMap.homologyMap (H.iterateSumCircleTimesSphereTwistedProjection r₀ (k + 1))
          hdk hd hfk) =
        ⇑(LinearMap.homologyMap (H.iterateSumCircleTimesSphereTwistedProjection r₀ k) hd' hd
          (H.iterateSumCircleTimesSphereTwistedProjection_comp_twistedHatDifferential r hr₀ hN hW
            k)) ∘
        ⇑(LinearMap.homologyMap
          ((H.iterateSumCircleTimesSphere r₀ k).sumCircleTimesSphereTwistedProjection
            (iterateSumCircleTimesSphereRegion r₀ k))
          (twistedHatDifferential_sumCircleTimesSphere_comp_self_eq_zero _ _ hr hNk hWk hd') hd'
          (sumCircleTimesSphereTwistedProjection_comp_twistedHatDifferential _ _ hr hNk hWk)) := by
      funext z
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      simp only [LinearMap.homologyMap_mk, iterateSumCircleTimesSphereTwistedProjection_succ_apply]
      -- The class `[z]` lives in the homology of the `(k + 1)`-fold sum, which is that of the
      -- connected sum of the `k`-fold one only up to unfolding, so the induced map of the last
      -- projection is evaluated on it by unification rather than by rewriting.
      refine Eq.symm ((congrArg _ (LinearMap.homologyMap_mk _ _ _ _ z)).trans ?_)
      exact LinearMap.homologyMap_mk _ _ _ _ _
    rw [hcomp]
    exact (homologyMap_iterateSumCircleTimesSphereTwistedProjection_bijective_aux hd k _ _).comp
      (homologyMap_sumCircleTimesSphereTwistedProjection_bijective _ _ hr hNk hWk hd')

include hr₀ hN hW in
/-- **The `k`-fold connected sum with `S¹ × S²` does not change the twisted homology.** Suppose
that `r₀` contains a basepoint, that the diagram is nice and weakly admissible, and that its
twisted hat differential squares to zero. Then the projection
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedProjection` induces a bijection
from the twisted homology of the `k`-fold connected sum with `S¹ × S²` onto that of the original
diagram. -/
theorem homologyMap_iterateSumCircleTimesSphereTwistedProjection_bijective
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0) (k : ℕ) :
    Bijective (LinearMap.homologyMap (H.iterateSumCircleTimesSphereTwistedProjection r₀ k)
      (H.twistedHatDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero r hr₀ hN hW hd k) hd
      (H.iterateSumCircleTimesSphereTwistedProjection_comp_twistedHatDifferential r hr₀ hN hW k)) :=
  H.homologyMap_iterateSumCircleTimesSphereTwistedProjection_bijective_aux r hr₀ hN hW hd k _ _

/-- **The twisted homology of a `k`-fold connected sum with `S¹ × S²`.** In a weakly admissible
nice diagram whose twisted hat differential squares to zero, and for a region `r₀` containing a
basepoint, the twisted homology of the `k`-fold connected sum with `S¹ × S²` in `r₀` is that of the
original diagram, through the map induced by
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedProjection`. The group ring of the
periodic domains of the `k`-fold sum acts through the retraction `ε_k`
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereTwistedHomologyEquiv_smul`). -/
noncomputable def iterateSumCircleTimesSphereTwistedHomologyEquiv
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0) (k : ℕ) :
    ((H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
        (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k)).homology
        (H.twistedHatDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero r hr₀ hN hW hd k) ≃+
      (H.twistedHatDifferential r χ).homology hd :=
  AddEquiv.ofBijective _
    (H.homologyMap_iterateSumCircleTimesSphereTwistedProjection_bijective r hr₀ hN hW hd k)

/-- The equivalence sends the class of a cycle `c` to the class of its projection
`y ↦ ε_k (c (y, q, …, q))`. -/
@[simp]
theorem iterateSumCircleTimesSphereTwistedHomologyEquiv_mk
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0) (k : ℕ)
    (c : LinearMap.ker ((H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
      (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k))) :
    H.iterateSumCircleTimesSphereTwistedHomologyEquiv r hr₀ hN hW hd k (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨H.iterateSumCircleTimesSphereTwistedProjection r₀ k c,
        LinearMap.map_mem_ker_of_comp_eq _
          (H.iterateSumCircleTimesSphereTwistedProjection_comp_twistedHatDifferential r hr₀ hN hW k)
          c.property⟩ := by
  rw [iterateSumCircleTimesSphereTwistedHomologyEquiv, AddEquiv.ofBijective_apply]
  exact LinearMap.homologyMap_mk _ _ _ _ c

/-- **The coefficients act through the retraction.** An element `a` of the group ring of the
periodic domains of the `k`-fold connected sum with `S¹ × S²` acts on its twisted homology as its
retraction `ε_k a` acts on the twisted homology of the original diagram. -/
theorem iterateSumCircleTimesSphereTwistedHomologyEquiv_smul
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0) (k : ℕ)
    (a : MonoidAlgebra (ZMod 2)
      (Multiplicative (H.iterateSumCircleTimesSphere r₀ k).periodicDomains))
    (z : ((H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
        (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k)).homology
        (H.twistedHatDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero r hr₀ hN hW hd k)) :
    H.iterateSumCircleTimesSphereTwistedHomologyEquiv r hr₀ hN hW hd k (a • z) =
      H.iterateSumCircleTimesSphereTwistedRetraction r₀ k a •
        H.iterateSumCircleTimesSphereTwistedHomologyEquiv r hr₀ hN hW hd k z :=
  map_smulₛₗ (LinearMap.homologyMap (H.iterateSumCircleTimesSphereTwistedProjection r₀ k) _ hd
    (H.iterateSumCircleTimesSphereTwistedProjection_comp_twistedHatDifferential r hr₀ hN hW k)) a z

/-- **Each `1 + tᵢ` annihilates the twisted homology of a `k`-fold connected sum with
`S¹ × S²`**, where `tᵢ` is the monomial of the sphere class of the `i`-th sum: the classes of the
spheres `S²` act trivially. -/
theorem iterateSumCircleTimesSphere_one_add_single_smul_eq_zero
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0) {k : ℕ} (i : Fin k)
    (z : ((H.iterateSumCircleTimesSphere r₀ k).twistedHatDifferential
        (r.iterateSumCircleTimesSphere r₀ k) (iterateSumCircleTimesSphereEuler χ r₀ k)).homology
        (H.twistedHatDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero r hr₀ hN hW hd k)) :
    (1 + single (Multiplicative.ofAdd
        (H.iterateSumCircleTimesSpherePeriodicDomainsEquiv r₀ k (0, Pi.single i 1)))
        (1 : ZMod 2)) • z = 0 := by
  apply (H.iterateSumCircleTimesSphereTwistedHomologyEquiv r hr₀ hN hW hd k).injective
  rw [iterateSumCircleTimesSphereTwistedHomologyEquiv_smul,
    iterateSumCircleTimesSphereTwistedRetraction_one_add_single, zero_smul, map_zero]

end Homology

end HeegaardRegionSystem

end TauCeti
