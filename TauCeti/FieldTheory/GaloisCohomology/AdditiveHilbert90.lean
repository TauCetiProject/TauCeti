/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Colimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.TraceHomotopy
import TauCeti.RingTheory.Invariant.Free

/-!
# The additive Hilbert 90

For a Galois extension `L/K`, finite or infinite, the first continuous cohomology of `Gal(L/K)`
with coefficients in the additive group of `L`, carrying the discrete topology, vanishes:

```text
H¹(Gal(L/K), L) = 0.
```

For a separable closure this is `H¹(G_K, Kˢ) = 0`. It is the additive companion of Hilbert 90,
`H¹(G_K, (Kˢ)ˣ) = 0` (`TauCeti/FieldTheory/GaloisCohomology/Hilbert90.lean`). The two vanishing
theorems, in their form for explicit locally constant cocycles, are the inputs to the vanishing of
the first Galois cohomology of the admissible changes of variables `(u, r, s, t)` of Weierstrass
equations: the scaling `u` is a unit, and the changes with `u = 1` are built from three copies of
the additive group, one for each of `r`, `s` and `t`. That vanishing, which lets a Galois cocycle of
changes of variables descend a Weierstrass equation, is
`WeierstrassCurve.VariableChange.exists_eq_mul_map_inv`.

The finite case holds for every semilinear representation `V` of a finite group `G` that acts
faithfully on a field `L`. Such an action on `L` is free, so some `α : L` has `∑_τ τ • α = 1`. For a
`1`-cocycle `f : G → V`, the trace homotopy `x = -∑_τ (τ • α) • f τ`
(`TauCeti.ContCohomology.traceHomotopy`) satisfies `σ • x - x = f σ`. The infinite case for `V = L`
passes to finite layers, exactly as for Hilbert 90: every continuous class is inflated from a
finite quotient `Gal(L/K) ⧸ U`, which is the Galois group of the finite Galois subextension fixed
by `U`.

## Main results

* `TauCeti.isCoboundary₁_of_isCocycle₁_of_faithfulSMul`: for a finite group acting faithfully on a
  field `L`, every `1`-cocycle with values in a semilinear representation is a coboundary.
* `TauCeti.isCoboundary₁_of_isCocycle₁_of_aut`: for a finite extension `L/K`, every `1`-cocycle
  `Gal(L/K) → L` is a coboundary.
* `TauCeti.H1ofAutUnique`: for a finite extension `L/K`, `H¹(Gal(L/K), L) = 0` in Mathlib's group
  cohomology.
* `TauCeti.isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_forcedDiscrete`: the additive
  Hilbert 90 at a finite layer `Gal(L/K) ⧸ U`, with coefficients in `L^U`.
* `TauCeti.subsingleton_H1_forcedDiscrete`: `H¹(Gal(L/K), L) = 0` for any Galois `L/K`.
* `TauCeti.isCoboundary₁_of_isCocycle₁_of_isLocallyConstant`: the same for an explicit locally
  constant cocycle `Gal(L/K) → L`.
* `TauCeti.subsingleton_H1_forcedDiscrete_separableClosure` and `TauCeti.additiveHilbert90`:
  `H¹(G_K, Kˢ) = 0`, for the explicit and for Mathlib's canonical continuous cohomology.

## References

* J.-P. Serre, *Local Fields*, X, §1, Proposition 1.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VI, §1.
-/

public section

namespace TauCeti

open ContCohomology groupCohomology
open CategoryTheory

section FiniteExtension

/-- **The additive Hilbert 90 for semilinear representations.** Let a finite group `G` act
faithfully on a field `L`, and semilinearly on an `L`-vector space `V` of any dimension. Every
function `f : G → V` satisfying the `1`-cocycle condition `f (σ τ) = σ • f τ + f σ` is a
coboundary: there is `x : V` with `σ • x - x = f σ` for every `σ`. -/
theorem isCoboundary₁_of_isCocycle₁_of_faithfulSMul {G : Type*} (L : Type*) {V : Type*} [Group G]
    [Finite G] [Field L] [MulSemiringAction G L] [FaithfulSMul G L] [AddCommGroup V] [Module L V]
    [DistribMulAction G V] [SMulDistribClass G L V] {f : G → V} (hf : IsCocycle₁ f) :
    IsCoboundary₁ f := by
  let := Fintype.ofFinite G
  -- The action on the field `L` is free, so some `α : L` has trace one.
  obtain ⟨α, hα⟩ := MulSemiringAction.exists_sum_smul_eq_one (G := G) (A := L) fun g hg ↦ by
    obtain ⟨a, ha⟩ : ∃ a : L, g • a ≠ a := by
      by_contra! h
      exact hg (eq_of_smul_eq_smul fun a : L ↦ by rw [h, one_smul])
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨a, rfl⟩) (sub_ne_zero.2 ha).isUnit
  exact ⟨traceHomotopy α f, fun σ ↦
    (d0_apply _ σ).symm.trans (congrFun (d0_traceHomotopy_of_isCocycle₁ hα hf) σ)⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The additive Hilbert 90 for a finite extension.** For a finite extension `L/K`, every
function `f : Gal(L/K) → L` satisfying the `1`-cocycle condition `f (σ τ) = σ (f τ) + f σ` is a
coboundary: there is `x : L` with `σ x - x = f σ` for every `σ`. No separability is assumed: the
group is the group of all automorphisms of `L/K`. -/
theorem isCoboundary₁_of_isCocycle₁_of_aut (f : Gal(L/K) → L) (hf : IsCocycle₁ f) :
    IsCoboundary₁ f :=
  have : SMulDistribClass Gal(L/K) L L := ⟨fun g r m ↦ smul_mul' g r m⟩
  isCoboundary₁_of_isCocycle₁_of_faithfulSMul L hf

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The additive Hilbert 90 for a finite extension**, in Mathlib's group cohomology: the first
group cohomology `H¹(Gal(L/K), L)` of the automorphism group of a finite extension `L/K`, acting on
the additive group of `L`, is trivial. -/
noncomputable instance H1ofAutUnique : Unique (H1 (Rep.ofAlgebraAut K L)) where
  default := 0
  uniq := fun a => H1_induction_on a fun x => (H1π_eq_zero_iff _).2 <| by
    refine (coboundariesOfIsCoboundary₁ ?_).property
    exact isCoboundary₁_of_isCocycle₁_of_aut x.val (isCocycle₁_of_mem_cocycles₁ _ x.property)

end FiniteExtension

section Galois

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable [IsGalois K L]

/-- **The additive Hilbert 90 at a finite layer of a Galois extension.** For an open normal
subgroup `U` of `Gal(L/K)`, every `1`-cocycle of the finite group `Gal(L/K) ⧸ U` with values in the
invariants `L^U` is a coboundary. No continuity is assumed: the quotient is finite, and this is the
finite-level vanishing of `H¹(Gal(L/K) ⧸ U, L^U)`. -/
theorem isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_forcedDiscrete
    (U : OpenNormalSubgroup Gal(L/K))
    {f : Gal(L/K) ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)}
    (hf : IsCocycle₁ f) : IsCoboundary₁ f := by
  -- The fixed field `F` of `U` is finite Galois over `K`, with group `Gal(L/K) ⧸ U`.
  let H : ClosedSubgroup Gal(L/K) := ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  let F := IntermediateField.fixedField U.toSubgroup
  have : FiniteDimensional K F := by
    refine (InfiniteGalois.isOpen_iff_finite F).1 ?_
    rw [InfiniteGalois.fixingSubgroup_fixedField H]
    exact U.isOpen
  let e : Gal(L/K) ⧸ U.toSubgroup ≃* Gal(F/K) := InfiniteGalois.normalAutEquivQuotient H
  have he (σ : Gal(L/K)) (x : F) : ((e σ x : F) : L) = σ x := by
    rw [InfiniteGalois.normalAutEquivQuotient_apply]
    exact AlgEquiv.restrictNormal_commutes σ F x
  -- An element of `L` fixed by `U` lies in `F`.
  let ψ := ForcedDiscrete.addEquivSymmHom (G := Gal(L/K)) L
  have hmem (m : FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)) :
      ψ m ∈ F := by
    rw [← ψ.coe_fixedPointsMap U.toSubgroup m]
    refine (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ ↦ ?_
    simpa only [Subgroup.smul_def, AlgEquiv.smul_def] using
      (ψ.fixedPointsMap U.toSubgroup m).property ⟨σ, hσ⟩
  -- The cocycle `f`, transported to `Gal(F/K) → F`.
  let g : Gal(F/K) → F := fun τ => ⟨_, hmem (f (e.symm τ))⟩
  have hg_apply (q : Gal(L/K) ⧸ U.toSubgroup) :
      ((g (e q) : F) : L) = ψ (f q) := by
    simp [g]
  have hg : IsCocycle₁ g := by
    intro τ₁ τ₂
    obtain ⟨q₁, rfl⟩ := e.surjective τ₁
    obtain ⟨q₂, rfl⟩ := e.surjective τ₂
    obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    refine Subtype.ext ?_
    rw [← map_mul, hg_apply, hf]
    simp [AlgEquiv.smul_def, hg_apply, he, map_smul]
  -- The finite additive Hilbert 90 for `F/K` gives `β`, which read in `L` is the `U`-invariant.
  obtain ⟨β, hβ⟩ := isCoboundary₁_of_isCocycle₁_of_aut g hg
  refine ⟨⟨ForcedDiscrete.addEquiv L (β : L), fun σ => ?_⟩, fun q => ?_⟩
  · simpa [Subgroup.smul_def] using
      (IntermediateField.mem_fixedField_iff _ _).1 β.property σ σ.property
  · obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    refine Subtype.ext ?_
    have hψ : ψ (f (QuotientGroup.mk σ)) = (ForcedDiscrete.addEquiv L).symm (f _) :=
      ForcedDiscrete.addEquivSymmHom_apply L _
    rw [← (ForcedDiscrete.addEquiv L).apply_symm_apply (f _), ← hψ, ← hg_apply, ← hβ]
    simp [AlgEquiv.smul_def, he]

/-- **The additive Hilbert 90 for a Galois extension** `L/K`, finite or not: the continuous
`H¹(Gal(L/K), L)` vanishes, the additive group of `L` carrying the discrete topology. Every class
is inflated from a finite layer, where it vanishes by
`TauCeti.isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_forcedDiscrete`. -/
theorem subsingleton_H1_forcedDiscrete : Subsingleton (H1 Gal(L/K) (ForcedDiscrete L)) :=
  subsingleton_H1_of_forall_openNormalSubgroup fun U => subsingleton_of_forall_eq 0 fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      exact H1pi_eq_zero_iff.2 (mem_B1_iff.2
        (isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_forcedDiscrete U
          (mem_Z1_iff.1 z.property).2))

/-- **The additive Hilbert 90 for explicit cocycles.** For a Galois extension `L/K`, finite or
not, every locally constant `1`-cocycle `f : Gal(L/K) → L`, that is
`f (σ * τ) = σ (f τ) + f σ`, is a coboundary: `f σ = σ x - x` for some `x : L`. -/
theorem isCoboundary₁_of_isCocycle₁_of_isLocallyConstant {f : Gal(L/K) → L}
    (hf : IsCocycle₁ f) (hc : IsLocallyConstant f) : IsCoboundary₁ f := by
  have := subsingleton_H1_forcedDiscrete (K := K) (L := L)
  have hz : ForcedDiscrete.addEquiv L ∘ f ∈ Z1 Gal(L/K) (ForcedDiscrete L) := by
    refine mem_Z1_iff.2 ⟨(hc.comp _).continuous, fun σ τ ↦ ?_⟩
    simp only [Function.comp_apply, hf σ τ, map_add, ForcedDiscrete.smul_addEquiv]
  obtain ⟨x, hx⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 (Subsingleton.elim (H1pi _ _ ⟨_, hz⟩) 0))
  obtain ⟨y, rfl⟩ := (ForcedDiscrete.addEquiv L).surjective x
  refine ⟨y, fun σ ↦ (ForcedDiscrete.addEquiv L).injective ?_⟩
  rw [map_sub, ← ForcedDiscrete.smul_addEquiv]
  exact hx σ

end Galois

variable (K : Type*) [Field K]

/-- **The additive Hilbert 90 for the absolute Galois group**: `H¹(G_K, Kˢ) = 0`. -/
instance subsingleton_H1_forcedDiscrete_separableClosure :
    Subsingleton (H1 (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K))) :=
  subsingleton_H1_forcedDiscrete

/-- **The additive Hilbert 90 for the absolute Galois group**, stated for Mathlib's canonical
continuous cohomology: `H¹(G_K, Kˢ) = 0`. -/
theorem additiveHilbert90 :
    Limits.IsZero (continuousCohomology 1
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K)))) :=
  isZero_continuousCohomology_one_of_subsingleton _ _

end TauCeti
