/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.JoinBasepoints
public import TauCeti.LowDimTopology.Heegaard.Twisted.Basic

/-!
# The twisted hat complex of the joined singly pointed diagram

Let `H` be a Heegaard diagram with basepoints `z₁, …, z_b`, for instance a balanced diagram of a
closed `3`-manifold `Y`, and let `H.joinBasepoints` be the singly pointed diagram obtained by
joining the regions containing basepoints into one region, as by attaching tubes between them
(`TauCeti.HeegaardRegionSystem.joinBasepoints`). On a geometric diagram the latter is a diagram of
`Y_b = Y # (S¹ × S²) # ⋯ # (S¹ × S²)`, with `b - 1` copies of `S¹ × S²`. The two diagrams have the
same generators and the same hat differential
(`TauCeti.HeegaardRegionSystem.hatDifferential_joinBasepoints`). This file shows that they also
have the same *twisted* hat complex (`TauCeti.HeegaardRegionSystem.twistedHatDifferential`), over
the group rings of their periodic domains: the twisted complex of the multipointed diagram, in
which every counted domain is labelled by a periodic domain avoiding all the basepoints, is the
twisted complex of the singly pointed diagram of `Y_b`.

**Coefficients.** Pulling back along the relabelling of regions identifies the periodic domains of
the joined diagram with those of `H`
(`TauCeti.HeegaardRegionSystem.joinBasepointsPeriodicDomainsEquiv`); on a geometric diagram both
groups are `H₂(Y_b; ℤ)`, which is not formalized here. The induced ring isomorphism
`TauCeti.HeegaardRegionSystem.joinBasepointsTwistedRingEquiv` sends the monomial `t^P` of a
periodic domain `P` of `H` to the monomial of the periodic domain of the joined diagram whose
pullback is `P`. It commutes with the augmentations `t^P ↦ 1`
(`TauCeti.HeegaardRegionSystem.augmentation_joinBasepointsTwistedRingEquiv`), which reduce the two
twisted hat differentials to the common hat differential.

**Reference domains.** Reference domains `D_x` of `H` avoid every basepoint, so each `D_x` is
constant, equal to `0`, on the regions that are joined, and it is the pullback of a domain of the
joined diagram vanishing at the joined region. These are reference domains of the joined diagram
with the same reference generators
(`TauCeti.HeegaardRegionSystem.ReferenceDomains.joinBasepoints`). The domains counted by the two
hat differentials correspond by pullback, and the pullback of the label of a counted domain of the
joined diagram is the label of its pullback
(`TauCeti.HeegaardRegionSystem.ReferenceDomains.joinBasepoints_label_comp_joinRegion`). Hence the
twisted coefficients correspond under the ring isomorphism
(`TauCeti.HeegaardRegionSystem.twistedHatCoefficient_joinBasepoints`), and the identity on
generators, with coefficients carried by the ring isomorphism
(`TauCeti.HeegaardRegionSystem.joinBasepointsTwistedChainEquiv`), intertwines the twisted hat
differentials
(`TauCeti.HeegaardRegionSystem.joinBasepointsTwistedChainEquiv_comp_twistedHatDifferential`).
Any other reference data of the joined diagram give an isomorphic twisted homology by
`TauCeti.HeegaardRegionSystem.twistedHatHomologyEquiv`.

The Euler characteristics `χ'` of the joined regions are arbitrary on the joined region, as long as
they agree with those of `H` on the other regions; in particular they may be
`TauCeti.HeegaardRegionSystem.joinedEuler`. As elsewhere, the vanishing of the square of the twisted
differential is a hypothesis wherever homology is formed, and it holds for the joined diagram
exactly when it holds for `H`
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_joinBasepoints_comp_self_eq_zero_iff`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.joinBasepointsTwistedRingEquiv`: the identification of the group
  rings of periodic domains.
* `TauCeti.HeegaardRegionSystem.ReferenceDomains.joinBasepoints`: the induced reference domains of
  the joined diagram.
* `TauCeti.HeegaardRegionSystem.joinBasepointsTwistedChainEquiv`: the semilinear identification of
  the twisted chain modules.
* `TauCeti.HeegaardRegionSystem.joinBasepointsTwistedHomologyEquiv`: the induced identification of
  twisted homologies.

## Main results

* `TauCeti.HeegaardRegionSystem.augmentation_joinBasepointsTwistedRingEquiv`: the identification
  of the group rings commutes with the augmentations.
* `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_joinBasepoints`: the twisted coefficients of
  the joined diagram are those of `H`.
* `TauCeti.HeegaardRegionSystem.joinBasepointsTwistedChainEquiv_comp_twistedHatDifferential`: the
  identification of chains intertwines the twisted hat differentials.
* `TauCeti.HeegaardRegionSystem.twistedHatDifferential_joinBasepoints_comp_self_eq_zero_iff`: one
  twisted differential squares to zero exactly when the other does.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §§9–10
  (the twisted complex of a diagram with several basepoints, and its comparison with the diagram
  of `Y # (S¹ × S²) # ⋯ # (S¹ × S²)`).
-/

public section

open MonoidAlgebra Function

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint) [Nonempty Basepoint]

section Ring

/-- The identification of the group ring of the periodic domains of `H` with that of the joined
diagram `H.joinBasepoints`, induced by the pullback of periodic domains along the relabelling of
regions (`TauCeti.HeegaardRegionSystem.joinBasepointsPeriodicDomainsEquiv`): the monomial `t^P`
goes to the monomial of the periodic domain of the joined diagram whose pullback is `P`. -/
noncomputable def joinBasepointsTwistedRingEquiv :
    MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) ≃+*
      MonoidAlgebra (ZMod 2) (Multiplicative H.joinBasepoints.periodicDomains) :=
  mapDomainRingEquiv (ZMod 2) (AddEquiv.toMultiplicative H.joinBasepointsPeriodicDomainsEquiv.symm)

/-- The identification sends the monomial `t^P` to the monomial of the periodic domain of the
joined diagram corresponding to `P`. -/
@[simp]
theorem joinBasepointsTwistedRingEquiv_single (P : H.periodicDomains) (a : ZMod 2) :
    H.joinBasepointsTwistedRingEquiv (single (Multiplicative.ofAdd P) a) =
      single (Multiplicative.ofAdd (H.joinBasepointsPeriodicDomainsEquiv.symm P)) a := by
  simp [joinBasepointsTwistedRingEquiv]

/-- The inverse identification sends the monomial of a periodic domain of the joined diagram to
the monomial of its pullback. -/
@[simp]
theorem joinBasepointsTwistedRingEquiv_symm_single (P : H.joinBasepoints.periodicDomains)
    (a : ZMod 2) :
    H.joinBasepointsTwistedRingEquiv.symm (single (Multiplicative.ofAdd P) a) =
      single (Multiplicative.ofAdd (H.joinBasepointsPeriodicDomainsEquiv P)) a := by
  rw [RingEquiv.symm_apply_eq, joinBasepointsTwistedRingEquiv_single, AddEquiv.symm_apply_apply]

/-- The identification sends the monomial `t^P` to the monomial `t^{P'}` of any periodic domain
`P'` of the joined diagram whose pullback along the relabelling of regions is `P`. -/
theorem joinBasepointsTwistedRingEquiv_single_of_comp_eq {P : H.periodicDomains}
    {P' : H.joinBasepoints.periodicDomains}
    (h : (P' : H.JoinedRegion → ℤ) ∘ H.joinRegion = P) (a : ZMod 2) :
    H.joinBasepointsTwistedRingEquiv (single (Multiplicative.ofAdd P) a) =
      single (Multiplicative.ofAdd P') a := by
  rw [← RingEquiv.eq_symm_apply, joinBasepointsTwistedRingEquiv_symm_single]
  exact congr(single (Multiplicative.ofAdd
    $(Subtype.ext (by rw [coe_joinBasepointsPeriodicDomainsEquiv_apply, h]))) a)

/-- The identification commutes with the augmentations `t^P ↦ 1` of the two group rings. -/
@[simp]
theorem augmentation_joinBasepointsTwistedRingEquiv
    (a : MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    augmentation (ZMod 2) _ (H.joinBasepointsTwistedRingEquiv a) = augmentation (ZMod 2) _ a :=
  augmentation_mapDomainRingEquiv (ZMod 2) _ a

/-- The identification of group rings and its inverse form a pair of inverse ring maps, so that
the twisted chain modules can be compared by semilinear equivalences along it. -/
instance : RingHomInvPair
    (H.joinBasepointsTwistedRingEquiv :
      MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
        MonoidAlgebra (ZMod 2) (Multiplicative H.joinBasepoints.periodicDomains))
    (H.joinBasepointsTwistedRingEquiv.symm :
      MonoidAlgebra (ZMod 2) (Multiplicative H.joinBasepoints.periodicDomains) →+*
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :=
  .of_ringEquiv _

/-- The inverse of the identification of group rings and the identification form a pair of
inverse ring maps. -/
instance : RingHomInvPair
    (H.joinBasepointsTwistedRingEquiv.symm :
      MonoidAlgebra (ZMod 2) (Multiplicative H.joinBasepoints.periodicDomains) →+*
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains))
    (H.joinBasepointsTwistedRingEquiv :
      MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
        MonoidAlgebra (ZMod 2) (Multiplicative H.joinBasepoints.periodicDomains)) :=
  .of_ringEquiv_symm _

end Ring

namespace ReferenceDomains

variable {H}

omit [Nonempty Basepoint] in
/-- A domain avoiding the basepoints of `H` is the pullback of its reading on the joined regions
with multiplicity `0` at the joined region. -/
private theorem elim_comp_joinRegion {D : Region → ℤ} (hD : ∀ z, D (H.basepoint z) = 0) :
    (fun s : H.JoinedRegion => s.elim 0 fun s => D s) ∘ H.joinRegion = D := by
  funext r
  by_cases hr : r ∈ Set.range H.basepoint
  · obtain ⟨z, rfl⟩ := hr
    simp [hD z]
  · simp [H.joinRegion_of_notMem hr]

/-- The reference domains of the joined diagram induced by reference domains `D_x` of `H`: the
reference generators are the same, and the reference domain of `x` is `D_x` on the regions
containing no basepoint and `0` on the joined region, so that its pullback is `D_x`. -/
noncomputable def joinBasepoints (r : H.ReferenceDomains) : H.joinBasepoints.ReferenceDomains where
  base := r.base
  domain x s := s.elim 0 fun s => r.domain x s
  isDomainBetween_domain x := by
    rw [isDomainBetween_mapRegion_iff, elim_comp_joinRegion (r.domain_basepoint x)]
    exact r.isDomainBetween_domain x
  domain_basepoint _ _ := rfl
  base_eq_base hD hz :=
    r.base_eq_base ((H.isDomainBetween_mapRegion_iff _ _).mp hD) fun z => by simpa using hz ()

variable (r : H.ReferenceDomains)

/-- The reference generators of the joined diagram are those of `H`. -/
@[simp]
theorem joinBasepoints_base : r.joinBasepoints.base = r.base := by
  simp [joinBasepoints]

/-- On a region containing no basepoint, the reference domain of the joined diagram is that of
`H`. -/
@[simp]
theorem joinBasepoints_domain_some (x : H.Generator)
    (s : {r : Region // r ∉ Set.range H.basepoint}) :
    r.joinBasepoints.domain x (some s) = r.domain x s := by
  simp [joinBasepoints]

/-- The reference domains of the joined diagram vanish at the joined region. -/
@[simp]
theorem joinBasepoints_domain_none (x : H.Generator) : r.joinBasepoints.domain x none = 0 := by
  simp [joinBasepoints]

/-- The pullback of the reference domain of `x` in the joined diagram is the reference domain of
`x` in `H`. -/
@[simp]
theorem joinBasepoints_domain_comp_joinRegion (x : H.Generator) :
    r.joinBasepoints.domain x ∘ H.joinRegion = r.domain x := by
  unfold joinBasepoints
  exact elim_comp_joinRegion (r.domain_basepoint x)

/-- The pullback of the label of a domain `D` of the joined diagram is the label of the pullback
of `D` in `H`. -/
@[simp]
theorem joinBasepoints_label_comp_joinRegion (x y : H.Generator) (D : H.JoinedRegion → ℤ) :
    r.joinBasepoints.label x y D ∘ H.joinRegion = r.label x y (D ∘ H.joinRegion) := by
  rw [label_def, label_def, ← joinBasepoints_domain_comp_joinRegion r x,
    ← joinBasepoints_domain_comp_joinRegion r y]
  rfl

end ReferenceDomains

section Hat

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {χ' : H.JoinedRegion → ℤ}

/-- The domains counted by the hat differential of the joined diagram correspond to those of `H`,
by pullback along the relabelling of regions. -/
private noncomputable def hatDomainsJoinEquiv (hχ' : ∀ s, χ' (some s) = χ s)
    (x y : H.Generator) : H.joinBasepoints.hatDomains χ' x y ≃ H.hatDomains χ x y :=
  Equiv.ofBijective
    (fun D => ⟨D.val ∘ H.joinRegion,
      (Set.ext_iff.1 (H.hatDomains_joinBasepoints hχ' x y) D.val).1 D.property⟩)
    ⟨fun _ _ h => Subtype.ext <|
        H.joinRegion_surjective.injective_comp_right (congrArg Subtype.val h),
      fun D => by
        have hD := mem_hatDomains_iff.1 D.property
        obtain ⟨D', hD'⟩ := (H.exists_comp_joinRegion_eq_iff (D := D.val)).2 fun z z' => by
          rw [hD.2.1 z, hD.2.1 z']
        refine ⟨⟨D', (Set.ext_iff.1 (H.hatDomains_joinBasepoints hχ' x y) D').2 ?_⟩,
          Subtype.ext hD'⟩
        rw [Set.mem_preimage, hD']
        exact D.property⟩

variable {H}

/-- **The twisted coefficients of the joined diagram.** The twisted coefficient of the joined
diagram from `x` to `y`, for the induced reference domains and Euler characteristics `χ'` of the
joined regions agreeing with `χ` on the regions containing no basepoint, is the twisted coefficient
of `H` from `x` to `y`, under the identification of the group rings. -/
theorem twistedHatCoefficient_joinBasepoints (r : H.ReferenceDomains)
    (hχ' : ∀ s, χ' (some s) = χ s) (x y : H.Generator) :
    H.joinBasepoints.twistedHatCoefficient r.joinBasepoints χ' x y =
      H.joinBasepointsTwistedRingEquiv (H.twistedHatCoefficient r χ x y) := by
  rw [twistedHatCoefficient_def, twistedHatCoefficient_def, AddEquivClass.map_finsum,
    ← finsum_comp_equiv (H.hatDomainsJoinEquiv hχ' x y)]
  refine finsum_congr fun D => ?_
  exact (H.joinBasepointsTwistedRingEquiv_single_of_comp_eq
    (r.joinBasepoints_label_comp_joinRegion x y D) 1).symm

end Hat

section Differential

/-- The identification of the twisted chain module of `H` with that of the joined diagram: the
generators are the same, and the coefficients are carried along the identification of the group
rings `TauCeti.HeegaardRegionSystem.joinBasepointsTwistedRingEquiv`. It is semilinear along that
identification. -/
noncomputable def joinBasepointsTwistedChainEquiv :
    (H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) ≃ₛₗ[
      (H.joinBasepointsTwistedRingEquiv :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
        MonoidAlgebra (ZMod 2) (Multiplicative H.joinBasepoints.periodicDomains))]
      H.joinBasepoints.Generator →₀
        MonoidAlgebra (ZMod 2) (Multiplicative H.joinBasepoints.periodicDomains) :=
  Finsupp.mapRange.linearEquiv H.joinBasepointsTwistedRingEquiv.toSemilinearEquiv

/-- The identification sends `a x` to `σ(a) x`. -/
@[simp]
theorem joinBasepointsTwistedChainEquiv_single (x : H.Generator)
    (a : MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    H.joinBasepointsTwistedChainEquiv (Finsupp.single x a) =
      Finsupp.single x (H.joinBasepointsTwistedRingEquiv a) := by
  simp [joinBasepointsTwistedChainEquiv]

/-- The coefficient of `x` in the image of a chain is the image of the coefficient of `x`. -/
@[simp]
theorem joinBasepointsTwistedChainEquiv_apply
    (c : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains))
    (x : H.Generator) :
    H.joinBasepointsTwistedChainEquiv c x = H.joinBasepointsTwistedRingEquiv (c x) := by
  simp [joinBasepointsTwistedChainEquiv]

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {χ' : H.JoinedRegion → ℤ} {r : H.ReferenceDomains}

/-- **The twisted hat complex of the joined diagram.** Under the identification of chains
`TauCeti.HeegaardRegionSystem.joinBasepointsTwistedChainEquiv`, the twisted hat differential of
the joined diagram, for the induced reference domains and Euler characteristics `χ'` of the joined
regions agreeing with `χ` on the regions containing no basepoint, is that of `H`. -/
theorem joinBasepointsTwistedChainEquiv_comp_twistedHatDifferential
    (hχ' : ∀ s, χ' (some s) = χ s) :
    H.joinBasepointsTwistedChainEquiv.toLinearMap ∘ₛₗ H.twistedHatDifferential r χ =
      H.joinBasepoints.twistedHatDifferential r.joinBasepoints χ' ∘ₛₗ
        H.joinBasepointsTwistedChainEquiv.toLinearMap := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun y => ?_
  simp [twistedHatCoefficient_joinBasepoints r hχ']

/-- The twisted hat differential of the joined diagram, for the induced reference domains, squares
to zero exactly when that of `H` does. -/
theorem twistedHatDifferential_joinBasepoints_comp_self_eq_zero_iff
    (hχ' : ∀ s, χ' (some s) = χ s) :
    H.joinBasepoints.twistedHatDifferential r.joinBasepoints χ' ∘ₗ
        H.joinBasepoints.twistedHatDifferential r.joinBasepoints χ' = 0 ↔
      H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0 :=
  H.joinBasepointsTwistedChainEquiv.comp_self_eq_zero_iff_of_comp_eq
    (H.joinBasepointsTwistedChainEquiv_comp_twistedHatDifferential hχ')

end Differential

section Homology

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {χ' : H.JoinedRegion → ℤ} {r : H.ReferenceDomains}

/-- **The twisted homology of the joined diagram.** When the twisted hat differential of `H`
squares to zero, the identification of chains
`TauCeti.HeegaardRegionSystem.joinBasepointsTwistedChainEquiv` induces an isomorphism from its
twisted homology onto that of the joined diagram, for the induced reference domains and Euler
characteristics `χ'` of the joined regions agreeing with `χ` on the regions containing no
basepoint, semilinear along the identification of the group rings. -/
noncomputable def joinBasepointsTwistedHomologyEquiv (hχ' : ∀ s, χ' (some s) = χ s)
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0) :
    (H.twistedHatDifferential r χ).homology hd ≃ₛₗ[
      (H.joinBasepointsTwistedRingEquiv :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
        MonoidAlgebra (ZMod 2) (Multiplicative H.joinBasepoints.periodicDomains))]
      (H.joinBasepoints.twistedHatDifferential r.joinBasepoints χ').homology
        ((H.twistedHatDifferential_joinBasepoints_comp_self_eq_zero_iff hχ').mpr hd) :=
  H.joinBasepointsTwistedChainEquiv.homologyEquiv hd _
    (H.joinBasepointsTwistedChainEquiv_comp_twistedHatDifferential hχ')

/-- The isomorphism of twisted homologies sends the class of a cycle `z` to the class of its image
under the identification of chains. -/
@[simp]
theorem joinBasepointsTwistedHomologyEquiv_mk (hχ' : ∀ s, χ' (some s) = χ s)
    (hd : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0)
    (z : LinearMap.ker (H.twistedHatDifferential r χ)) :
    H.joinBasepointsTwistedHomologyEquiv hχ' hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.joinBasepointsTwistedChainEquiv z,
        LinearMap.map_mem_ker_of_comp_eq H.joinBasepointsTwistedChainEquiv.toLinearMap
          (H.joinBasepointsTwistedChainEquiv_comp_twistedHatDifferential hχ') z.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ hd _ _ z

end Homology

end HeegaardRegionSystem

end TauCeti
