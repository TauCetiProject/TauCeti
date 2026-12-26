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

The same argument one degree up, with the degree-two trace homotopy
`c ↦ (σ ↦ ∑_τ ((σ τ) • α) • c (σ, τ))` (`TauCeti.ContCohomology.traceHomotopy₂`), kills
`H²(Gal(L/K), L)`. In characteristic `p` this vanishing, with the additive Hilbert 90 and the
Artin–Schreier sequence `0 → 𝔽_p → Kˢ → Kˢ → 0`, gives `H²(G_K, 𝔽_p) = 0`
(`TauCeti.subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP`).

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
* `TauCeti.isCoboundary₂_of_isCocycle₂_of_faithfulSMul` and
  `TauCeti.isCoboundary₂_of_isCocycle₂_of_aut`: the degree-two counterparts of the finite case.
* `TauCeti.isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_forcedDiscrete` and
  `TauCeti.subsingleton_H2_forcedDiscrete`: `H²(Gal(L/K), L) = 0` at a finite layer and for any
  Galois `L/K`, with `TauCeti.subsingleton_H2_forcedDiscrete_separableClosure` its case
  `H²(G_K, Kˢ) = 0`.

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

variable [IsGalois K L]

/-! ### Finite layers

For an open normal subgroup `U` of `Gal(L/K)`, the fixed field `L^U` is finite Galois over `K`
with group `Gal(L/K) ⧸ U`, and the `U`-invariants of the discrete module `L` are its additive
group. These identifications carry the finite-layer cocycles to cocycles of a finite extension. -/

/-- The fixed field of an open subgroup of `Gal(L/K)` is finite over `K`. -/
private theorem finiteDimensional_fixedField (U : OpenNormalSubgroup Gal(L/K)) :
    FiniteDimensional K (IntermediateField.fixedField U.toSubgroup) := by
  refine (InfiniteGalois.isOpen_iff_finite _).1 ?_
  rw [InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩]
  exact U.isOpen

/-- The finite quotient `Gal(L/K) ⧸ U` is the Galois group of the fixed field `L^U`. -/
private noncomputable def quotientMulEquiv (U : OpenNormalSubgroup Gal(L/K)) :
    Gal(L/K) ⧸ U.toSubgroup ≃* Gal(IntermediateField.fixedField U.toSubgroup/K) :=
  InfiniteGalois.normalAutEquivQuotient ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩

/-- The class of `σ` acts on the fixed field `L^U` as `σ` does. -/
private theorem coe_quotientMulEquiv_apply (U : OpenNormalSubgroup Gal(L/K)) (σ : Gal(L/K))
    (x : IntermediateField.fixedField U.toSubgroup) :
    ((quotientMulEquiv U σ x : IntermediateField.fixedField U.toSubgroup) : L) = σ x := by
  rw [quotientMulEquiv, InfiniteGalois.normalAutEquivQuotient_apply]
  exact AlgEquiv.restrictNormal_commutes σ _ x

/-- The `U`-invariants of the discrete module `L` are the additive group of the fixed field. -/
private noncomputable def fixedPointsAddEquiv (U : OpenNormalSubgroup Gal(L/K)) :
    FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L) ≃+
      IntermediateField.fixedField U.toSubgroup where
  toFun m := ⟨(ForcedDiscrete.addEquiv L).symm m, (IntermediateField.mem_fixedField_iff _ _).2
    fun σ hσ ↦ by
      have h := congrArg (ForcedDiscrete.addEquivSymmHom (G := Gal(L/K)) L) (m.property ⟨σ, hσ⟩)
      rwa [Subgroup.smul_def, map_smul, ForcedDiscrete.addEquivSymmHom_apply, AlgEquiv.smul_def]
        at h⟩
  invFun x := ⟨ForcedDiscrete.addEquiv L x, fun σ ↦ by
    rw [Subgroup.smul_def, ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def,
      (IntermediateField.mem_fixedField_iff _ _).1 x.property σ σ.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The identification of the `U`-invariants with the fixed field intertwines the actions of
`Gal(L/K) ⧸ U` and of `Gal(L^U/K)`. -/
private theorem fixedPointsAddEquiv_smul (U : OpenNormalSubgroup Gal(L/K))
    (q : Gal(L/K) ⧸ U.toSubgroup) (m : FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)) :
    fixedPointsAddEquiv U (q • m) = quotientMulEquiv U q • fixedPointsAddEquiv U m := by
  induction q using QuotientGroup.induction_on with
  | H σ =>
    refine Subtype.ext ?_
    rw [AlgEquiv.smul_def, coe_quotientMulEquiv_apply, coe_quotient_smul_fixedPoints_addSubgroup]
    have h := map_smul (ForcedDiscrete.addEquivSymmHom (G := Gal(L/K)) L) σ (m : ForcedDiscrete L)
    simp only [ForcedDiscrete.addEquivSymmHom_apply, AlgEquiv.smul_def] at h
    exact h.symm

/-- **The additive Hilbert 90 at a finite layer of a Galois extension.** For an open normal
subgroup `U` of `Gal(L/K)`, every `1`-cocycle of the finite group `Gal(L/K) ⧸ U` with values in the
invariants `L^U` is a coboundary. No continuity is assumed: the quotient is finite, and this is the
finite-level vanishing of `H¹(Gal(L/K) ⧸ U, L^U)`. -/
theorem isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_forcedDiscrete
    (U : OpenNormalSubgroup Gal(L/K))
    {f : Gal(L/K) ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)}
    (hf : IsCocycle₁ f) : IsCoboundary₁ f := by
  have := finiteDimensional_fixedField U
  have hφ := fixedPointsAddEquiv_smul U
  set φ := fixedPointsAddEquiv U
  set e := quotientMulEquiv U
  -- The cocycle `f`, transported to the finite extension `L^U / K`.
  obtain ⟨β, hβ⟩ := isCoboundary₁_of_isCocycle₁_of_aut (fun τ ↦ φ (f (e.symm τ))) fun τ₁ τ₂ ↦ by
    obtain ⟨q₁, rfl⟩ := e.surjective τ₁
    obtain ⟨q₂, rfl⟩ := e.surjective τ₂
    simp only [← map_mul, e.symm_apply_apply]
    rw [hf, map_add, hφ]
  refine ⟨φ.symm β, fun q ↦ φ.injective ?_⟩
  rw [map_sub, hφ, φ.apply_symm_apply]
  simpa only [e.symm_apply_apply] using hβ (e q)

/-- **The vanishing of `H²` at a finite layer of a Galois extension.** For an open normal subgroup
`U` of `Gal(L/K)`, every `2`-cocycle of the finite group `Gal(L/K) ⧸ U` with values in the
invariants `L^U` is a coboundary. -/
theorem isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_forcedDiscrete
    (U : OpenNormalSubgroup Gal(L/K))
    {f : (Gal(L/K) ⧸ U.toSubgroup) × (Gal(L/K) ⧸ U.toSubgroup) →
      FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)}
    (hf : IsCocycle₂ f) : IsCoboundary₂ f := by
  have := finiteDimensional_fixedField U
  have hφ := fixedPointsAddEquiv_smul U
  set φ := fixedPointsAddEquiv U
  set e := quotientMulEquiv U
  -- The cocycle `f`, transported to the finite extension `L^U / K`.
  obtain ⟨β, hβ⟩ := isCoboundary₂_of_isCocycle₂_of_aut (fun τ ↦ φ (f (e.symm τ.1, e.symm τ.2)))
    fun τ₁ τ₂ τ₃ ↦ by
      obtain ⟨q₁, rfl⟩ := e.surjective τ₁
      obtain ⟨q₂, rfl⟩ := e.surjective τ₂
      obtain ⟨q₃, rfl⟩ := e.surjective τ₃
      simp only [← map_mul, e.symm_apply_apply]
      rw [← map_add, hf q₁ q₂ q₃, map_add, hφ]
  refine ⟨fun q ↦ φ.symm (β (e q)), fun q₁ q₂ ↦ φ.injective ?_⟩
  rw [map_add, map_sub, hφ, φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply, map_mul]
  simpa only [e.symm_apply_apply] using hβ (e q₁) (e q₂)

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

/-- **The vanishing of `H²` for a Galois extension** `L/K`, finite or not: the continuous
`H²(Gal(L/K), L)` vanishes, the additive group of `L` carrying the discrete topology. Every class
is inflated from a finite layer, where it vanishes by
`TauCeti.isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_forcedDiscrete`. -/
theorem subsingleton_H2_forcedDiscrete : Subsingleton (H2 Gal(L/K) (ForcedDiscrete L)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨U, y, rfl⟩ := exists_explicitInfl2_eq x
  have : DiscreteTopology (Gal(L/K) ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨b, hb⟩ := isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_forcedDiscrete U
      (mem_Z2_iff.1 z.property).2
    rw [H2pi_eq_zero_iff.2 (mem_B2_iff'.2 ⟨b, continuous_of_discreteTopology, hb⟩), map_zero]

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
