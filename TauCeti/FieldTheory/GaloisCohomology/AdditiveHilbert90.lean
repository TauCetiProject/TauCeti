/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import TauCeti.FieldTheory.Fixed
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Colimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.TraceHomotopy
import TauCeti.RingTheory.Invariant.Free

/-!
# The additive Hilbert 90

For a Galois extension `L/K`, finite or infinite, the first and second continuous cohomology of
`Gal(L/K)` with coefficients in the additive group of `L`, carrying the discrete topology, vanish:

```text
H¹(Gal(L/K), L) = 0,   H²(Gal(L/K), L) = 0.
```

More generally they vanish with coefficients in any `L`-vector space `V`, of any dimension, with a
semilinear action of `Gal(L/K)` that is continuous for the discrete topology on `V`, that is,
`σ • (a • v) = σ a • σ • v` and every vector has an open stabilizer:

```text
H¹(Gal(L/K), V) = 0,   H²(Gal(L/K), V) = 0.
```

Such coefficients arise by twisting. If `Gal(L/K)` acts on `L ⊗[K] V₀` through `L`, and a
continuous cocycle `c` takes values in a group acting `L`-linearly on it, then the twisted action
`v ↦ c σ (σ • v)` is again semilinear with open stabilizers. So the vanishing applies to the
twisted forms of vector groups, such as the successive quotients of a split unipotent group
twisted by a cocycle of a group acting linearly on these quotients.

For a separable closure these are `H¹(G_K, Kˢ) = 0` and `H²(G_K, Kˢ) = 0`. The first is the
additive companion of Hilbert 90, `H¹(G_K, (Kˢ)ˣ) = 0`
(`TauCeti/FieldTheory/GaloisCohomology/Hilbert90.lean`). Hilbert 90 and its additive companion, in
their form for explicit locally constant cocycles, are the inputs to the vanishing of
the first Galois cohomology of the admissible changes of variables `(u, r, s, t)` of Weierstrass
equations: the scaling `u` is a unit, and the changes with `u = 1` are built from three copies of
the additive group, one for each of `r`, `s` and `t`. That vanishing, which lets a Galois cocycle of
changes of variables descend a Weierstrass equation, is
`WeierstrassCurve.VariableChange.exists_eq_mul_map_inv`.

The finite case holds for every semilinear representation `V` of a finite group `G` that acts
faithfully on a field `L`. Such an action on `L` is free, so some `α : L` has `∑_τ τ • α = 1`. For a
`1`-cocycle `f : G → V`, the trace homotopy `x = -∑_τ (τ • α) • f τ`
(`TauCeti.ContCohomology.traceHomotopy`) satisfies `σ • x - x = f σ`. The infinite case passes to
finite layers, exactly as for Hilbert 90: every continuous class is inflated from a finite quotient
`Gal(L/K) ⧸ U`, with coefficients in the fixed vectors `V^U`. These form a vector space over the
fixed field `L^U`, on which `Gal(L/K) ⧸ U` acts semilinearly, and faithfully on `L^U` because the
open subgroup `U` is the fixing subgroup of `L^U`. So the finite case applies.

The same argument one degree up, with the degree-two trace homotopy
`c ↦ (σ ↦ ∑_τ ((σ τ) • α) • c (σ, τ))` (`TauCeti.ContCohomology.traceHomotopy₂`), kills
`H²(Gal(L/K), V)`. In characteristic `p` this vanishing, with the additive Hilbert 90 and the
Artin–Schreier sequence `0 → 𝔽_p → Kˢ → Kˢ → 0`, gives `H²(G_K, 𝔽_p) = 0`
(`TauCeti.subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP`).

## Main results

* `TauCeti.isCoboundary₁_of_isCocycle₁_of_faithfulSMul`: for a finite group acting faithfully on a
  field `L`, every `1`-cocycle with values in a semilinear representation is a coboundary.
* `TauCeti.isCoboundary₁_of_isCocycle₁_of_aut`: for a finite extension `L/K`, every `1`-cocycle
  `Gal(L/K) → L` is a coboundary.
* `TauCeti.H1ofAutUnique`: for a finite extension `L/K`, `H¹(Gal(L/K), L) = 0` in Mathlib's group
  cohomology.
* `TauCeti.faithfulSMul_quotient_fixedPointsSubfield`: `Gal(L/K) ⧸ U` acts faithfully on the
  fixed field `L^U` of an open normal subgroup `U`.
* `TauCeti.isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_of_smulDistribClass`: the
  additive Hilbert 90 at a finite layer `Gal(L/K) ⧸ U`, with coefficients in the fixed vectors
  `V^U` of a semilinear representation.
* `TauCeti.subsingleton_H1_of_smulDistribClass`: `H¹(Gal(L/K), V) = 0` for any Galois `L/K` and
  any discrete semilinear representation `V`.
* `TauCeti.subsingleton_H1_forcedDiscrete`: `H¹(Gal(L/K), L) = 0` for any Galois `L/K`.
* `TauCeti.isCoboundary₁_of_isCocycle₁_of_isLocallyConstant`: the same for an explicit locally
  constant cocycle `Gal(L/K) → L`.
* `TauCeti.subsingleton_H1_forcedDiscrete_separableClosure` and `TauCeti.additiveHilbert90`:
  `H¹(G_K, Kˢ) = 0`, for the explicit and for Mathlib's canonical continuous cohomology.
* `TauCeti.isCoboundary₂_of_isCocycle₂_of_faithfulSMul` and
  `TauCeti.isCoboundary₂_of_isCocycle₂_of_aut`: the degree-two counterparts of the finite case.
* `TauCeti.isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_of_smulDistribClass` and
  `TauCeti.subsingleton_H2_of_smulDistribClass`: `H²(Gal(L/K), V) = 0` at a finite layer and for
  any Galois `L/K`, with `TauCeti.subsingleton_H2_forcedDiscrete` its case `V = L` and
  `TauCeti.subsingleton_H2_forcedDiscrete_separableClosure` its case `H²(G_K, Kˢ) = 0`.

## References

* J.-P. Serre, *Local Fields*, X, §1, Proposition 1.
* J.-P. Serre, *Galois Cohomology*, III, §2.1, for the twisted forms of split unipotent groups.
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
  obtain ⟨α, hα⟩ := MulSemiringAction.exists_sum_smul_eq_one_of_faithfulSMul G L
  exact ⟨traceHomotopy α f, fun σ ↦
    (d0_apply _ σ).symm.trans (congrFun (d0_traceHomotopy_of_isCocycle₁ hα hf) σ)⟩

/-- **The vanishing of `H²` for semilinear representations.** Let a finite group `G` act faithfully
on a field `L`, and semilinearly on an `L`-vector space `V` of any dimension. Every function
`f : G × G → V` satisfying the `2`-cocycle condition is a coboundary: there is `x : G → V` with
`σ • x τ - x (σ τ) + x σ = f (σ, τ)` for all `σ`, `τ`. -/
theorem isCoboundary₂_of_isCocycle₂_of_faithfulSMul {G : Type*} (L : Type*) {V : Type*} [Group G]
    [Finite G] [Field L] [MulSemiringAction G L] [FaithfulSMul G L] [AddCommGroup V] [Module L V]
    [DistribMulAction G V] [SMulDistribClass G L V] {f : G × G → V} (hf : IsCocycle₂ f) :
    IsCoboundary₂ f := by
  let := Fintype.ofFinite G
  obtain ⟨α, hα⟩ := MulSemiringAction.exists_sum_smul_eq_one_of_faithfulSMul G L
  exact ⟨traceHomotopy₂ α f, fun σ τ ↦
    (d1_apply _ σ τ).symm.trans (congrFun (d1_traceHomotopy₂_of_isCocycle₂ hα hf) (σ, τ))⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The additive Hilbert 90 for a finite extension.** For a finite extension `L/K`, every
function `f : Gal(L/K) → L` satisfying the `1`-cocycle condition `f (σ τ) = σ (f τ) + f σ` is a
coboundary: there is `x : L` with `σ x - x = f σ` for every `σ`. No separability is assumed: the
group is the group of all automorphisms of `L/K`. -/
theorem isCoboundary₁_of_isCocycle₁_of_aut (f : Gal(L/K) → L) (hf : IsCocycle₁ f) :
    IsCoboundary₁ f :=
  have : SMulDistribClass Gal(L/K) L L := ⟨fun g r m ↦ smul_mul' g r m⟩
  isCoboundary₁_of_isCocycle₁_of_faithfulSMul L hf

/-- **The vanishing of `H²` for a finite extension.** For a finite extension `L/K`, every function
`f : Gal(L/K) × Gal(L/K) → L` satisfying the `2`-cocycle condition is a coboundary. No
separability is assumed: the group is the group of all automorphisms of `L/K`. -/
theorem isCoboundary₂_of_isCocycle₂_of_aut (f : Gal(L/K) × Gal(L/K) → L) (hf : IsCocycle₂ f) :
    IsCoboundary₂ f :=
  have : SMulDistribClass Gal(L/K) L L := ⟨fun g r m ↦ smul_mul' g r m⟩
  isCoboundary₂_of_isCocycle₂_of_faithfulSMul L hf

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

/-! ### Semilinear representations

Let `V` be an `L`-vector space of any dimension with a semilinear action of `Gal(L/K)`. For an
open normal subgroup `U`, the fixed vectors `V^U` are a vector space over the fixed field `L^U`,
on which the finite group `Gal(L/K) ⧸ U` acts semilinearly
(`Subgroup.smulDistribClass_quotient_fixedPoints`) and, by the Galois correspondence, faithfully on
`L^U`. -/

/-- **The quotient of `Gal(L/K)` by an open normal subgroup `U` acts faithfully on the fixed field
of `U`.** An automorphism fixing `L^U` pointwise lies in `U`: an open subgroup is the fixing
subgroup of its fixed field. No assumption is made on the extension `L/K`. -/
instance faithfulSMul_quotient_fixedPointsSubfield (U : OpenNormalSubgroup Gal(L/K)) :
    FaithfulSMul (Gal(L/K) ⧸ U.toSubgroup) (FixedPoints.subfield U.toSubgroup L) where
  eq_of_smul_eq_smul {q₁ q₂} h := by
    induction q₁ using QuotientGroup.induction_on with | H σ₁ =>
    induction q₂ using QuotientGroup.induction_on with | H σ₂ =>
    rw [QuotientGroup.eq]
    refine (IntermediateField.fixingSubgroup_fixedField_of_isOpen U.isOpen).le
      ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_)
    have hx' : x ∈ FixedPoints.subfield U.toSubgroup L := fun u ↦
      (IntermediateField.mem_fixedField_iff _ _).1 hx u u.property
    have h₁₂ : σ₁ x = σ₂ x := by
      simpa using congrArg Subtype.val (h ⟨x, hx'⟩)
    rw [AlgEquiv.mul_apply, ← h₁₂, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

variable {V : Type*} [AddCommGroup V] [Module L V] [DistribMulAction Gal(L/K) V]
  [SMulDistribClass Gal(L/K) L V]

/-- **The additive Hilbert 90 for a semilinear representation at a finite layer.** For an open
normal subgroup `U` of `Gal(L/K)` and a semilinear representation `V` of `Gal(L/K)`, every
`1`-cocycle of the finite group `Gal(L/K) ⧸ U` with values in the fixed vectors `V^U` is a
coboundary. No continuity is assumed, and the extension `L/K` is arbitrary. -/
theorem isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_of_smulDistribClass
    (U : OpenNormalSubgroup Gal(L/K))
    {f : Gal(L/K) ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup V}
    (hf : IsCocycle₁ f) : IsCoboundary₁ f := by
  -- An open subgroup contains the fixing subgroup of a finite subextension, so it has finite index.
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K L _).mp (U.isOpen.mem_nhds U.one_mem)
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_le hE
  have : Finite (Gal(L/K) ⧸ U.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  exact isCoboundary₁_of_isCocycle₁_of_faithfulSMul (FixedPoints.subfield U.toSubgroup L) hf

/-- **The vanishing of `H²` for a semilinear representation at a finite layer.** For an open
normal subgroup `U` of `Gal(L/K)` and a semilinear representation `V` of `Gal(L/K)`, every
`2`-cocycle of the finite group `Gal(L/K) ⧸ U` with values in the fixed vectors `V^U` is a
coboundary. The extension `L/K` is arbitrary. -/
theorem isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_of_smulDistribClass
    (U : OpenNormalSubgroup Gal(L/K))
    {f : (Gal(L/K) ⧸ U.toSubgroup) × (Gal(L/K) ⧸ U.toSubgroup) →
      FixedPoints.addSubgroup U.toSubgroup V}
    (hf : IsCocycle₂ f) : IsCoboundary₂ f := by
  -- An open subgroup contains the fixing subgroup of a finite subextension, so it has finite index.
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K L _).mp (U.isOpen.mem_nhds U.one_mem)
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_le hE
  have : Finite (Gal(L/K) ⧸ U.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  exact isCoboundary₂_of_isCocycle₂_of_faithfulSMul (FixedPoints.subfield U.toSubgroup L) hf

variable [IsGalois K L] [TopologicalSpace V] [DiscreteTopology V] [ContinuousSMul Gal(L/K) V]

/-- **The additive Hilbert 90 for a discrete semilinear representation.** For a Galois extension
`L/K`, finite or not, and an `L`-vector space `V` of any dimension, with a semilinear action of
`Gal(L/K)` which is continuous for the discrete topology on `V`, the continuous
`H¹(Gal(L/K), V)` vanishes. The case `V = L` is `TauCeti.subsingleton_H1_forcedDiscrete`. -/
theorem subsingleton_H1_of_smulDistribClass : Subsingleton (H1 Gal(L/K) V) :=
  subsingleton_H1_of_forall_openNormalSubgroup fun U ↦ subsingleton_of_forall_eq 0 fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      exact H1pi_eq_zero_iff.2 (mem_B1_iff.2
        (isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_of_smulDistribClass U
          (mem_Z1_iff.1 z.property).2))

/-- **The vanishing of `H²` for a discrete semilinear representation.** For a Galois extension
`L/K`, finite or not, and an `L`-vector space `V` of any dimension, with a semilinear action of
`Gal(L/K)` which is continuous for the discrete topology on `V`, the continuous
`H²(Gal(L/K), V)` vanishes. The case `V = L` is `TauCeti.subsingleton_H2_forcedDiscrete`. -/
theorem subsingleton_H2_of_smulDistribClass : Subsingleton (H2 Gal(L/K) V) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨U, y, rfl⟩ := exists_explicitInfl2_eq x
  have : DiscreteTopology (Gal(L/K) ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨b, hb⟩ := isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_of_smulDistribClass U
      (mem_Z2_iff.1 z.property).2
    rw [H2pi_eq_zero_iff.2 (mem_B2_iff'.2 ⟨b, continuous_of_discreteTopology, hb⟩), map_zero]

/-! ### The additive group of `L`

The field `L` is a semilinear representation of `Gal(L/K)` over itself, and its stabilizers are
open. -/

/-- The `L`-vector space structure of `L` on `ForcedDiscrete L`. -/
private local instance : Module L (ForcedDiscrete L) := inferInstanceAs (Module L L)

/-- The action of `Gal(L/K)` on `ForcedDiscrete L` is semilinear. Both actions on
`ForcedDiscrete L` are those on `L`, transferred by `inferInstanceAs`, so semilinearity is
multiplicativity of the automorphisms of `L`. -/
private local instance : SMulDistribClass Gal(L/K) L (ForcedDiscrete L) :=
  ⟨fun σ r (m : L) ↦ smul_mul' σ r m⟩

/-- **The additive Hilbert 90 for a Galois extension** `L/K`, finite or not: the continuous
`H¹(Gal(L/K), L)` vanishes, the additive group of `L` carrying the discrete topology. -/
theorem subsingleton_H1_forcedDiscrete : Subsingleton (H1 Gal(L/K) (ForcedDiscrete L)) :=
  subsingleton_H1_of_smulDistribClass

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

/-- **The vanishing of `H²` for a Galois extension** `L/K`, finite or not: the continuous
`H²(Gal(L/K), L)` vanishes, the additive group of `L` carrying the discrete topology. -/
theorem subsingleton_H2_forcedDiscrete : Subsingleton (H2 Gal(L/K) (ForcedDiscrete L)) :=
  subsingleton_H2_of_smulDistribClass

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

/-- **The vanishing of `H²` for the absolute Galois group**: `H²(G_K, Kˢ) = 0`. -/
instance subsingleton_H2_forcedDiscrete_separableClosure :
    Subsingleton (H2 (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K))) :=
  subsingleton_H2_forcedDiscrete

end TauCeti
