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
H¹(Gal(L/K), L) = 0,    H²(Gal(L/K), L) = 0.
```

For a separable closure this is `H¹(G_K, Kˢ) = 0` and `H²(G_K, Kˢ) = 0`. They are the additive
companions of Hilbert 90, `H¹(G_K, (Kˢ)ˣ) = 0`
(`TauCeti/FieldTheory/GaloisCohomology/Hilbert90.lean`). The two degree-one vanishing theorems,
in their form for explicit locally constant cocycles, are the inputs to the vanishing of the first
Galois cohomology of the admissible changes of variables `(u, r, s, t)` of Weierstrass equations:
the scaling `u` is a unit, and the changes with `u = 1` are built from three copies of the additive
group, one for each of `r`, `s` and `t`. That vanishing, which lets a Galois cocycle of changes of
variables descend a Weierstrass equation, is
`WeierstrassCurve.VariableChange.exists_eq_mul_map_inv`. The degree-two vanishing supplies the
vanishing of `H²(G_K, ℤ/p)` in characteristic `p` via the Artin–Schreier sequence.

The finite case holds for every semilinear representation `V` of a finite group `G` that acts
faithfully on a field `L`. Such an action on `L` is free, so some `α : L` has `∑_τ τ • α = 1`. For a
`1`-cocycle `f : G → V`, the trace homotopy `x = -∑_τ (τ • α) • f τ`
(`TauCeti.ContCohomology.traceHomotopy`) satisfies `σ • x - x = f σ`; for a `2`-cocycle
`f : G × G → V`, the cochain `c g = ∑_τ ((g * τ) • α) • f (g, τ)` satisfies
`g • c h - c (g * h) + c g = f (g, h)`. The infinite case for `V = L` passes to finite layers,
exactly as for Hilbert 90: every continuous class is inflated from a finite quotient `Gal(L/K) ⧸ U`,
which is the Galois group of the finite Galois subextension fixed by `U`.

## Main results

* `TauCeti.isCoboundary₁_of_isCocycle₁_of_faithfulSMul`: for a finite group acting faithfully on a
  field `L`, every `1`-cocycle with values in a semilinear representation is a coboundary.
* `TauCeti.isCoboundary₂_of_isCocycle₂_of_faithfulSMul`: the degree-two counterpart.
* `TauCeti.isCoboundary₁_of_isCocycle₁_of_aut` and
  `TauCeti.isCoboundary₂_of_isCocycle₂_of_aut`: for a finite extension `L/K`, every `1`-cocycle
  or `2`-cocycle of `Gal(L/K)` with values in `L` is a coboundary.
* `TauCeti.H1ofAutUnique`: for a finite extension `L/K`, `H¹(Gal(L/K), L) = 0` in Mathlib's group
  cohomology.
* `TauCeti.isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_forcedDiscrete` and
  `TauCeti.isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_forcedDiscrete`: the additive
  Hilbert 90 at a finite layer `Gal(L/K) ⧸ U`, with coefficients in `L^U`.
* `TauCeti.subsingleton_H1_forcedDiscrete` and `TauCeti.subsingleton_H2_forcedDiscrete`:
  `H¹(Gal(L/K), L) = 0` and `H²(Gal(L/K), L) = 0` for any Galois `L/K`.
* `TauCeti.isCoboundary₁_of_isCocycle₁_of_isLocallyConstant`: the same for an explicit locally
  constant cocycle `Gal(L/K) → L`.
* `TauCeti.subsingleton_H1_forcedDiscrete_separableClosure`,
  `TauCeti.subsingleton_H2_forcedDiscrete_separableClosure` and `TauCeti.additiveHilbert90`:
  `H¹(G_K, Kˢ) = 0` and `H²(G_K, Kˢ) = 0`, for the explicit and for Mathlib's canonical
  continuous cohomology.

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

/-- **The additive Hilbert 90 in degree two for semilinear representations.** Let a finite group
`G` act faithfully on a field `L`, and semilinearly on an `L`-vector space `V` of any dimension.
Every function `f : G × G → V` satisfying the `2`-cocycle condition
`f (g * h, k) + f (g, h) = g • f (h, k) + f (g, h * k)` is a coboundary: there is `c : G → V` with
`g • c h - c (g * h) + c g = f (g, h)` for every `g, h`. -/
theorem isCoboundary₂_of_isCocycle₂_of_faithfulSMul {G : Type*} (L : Type*) {V : Type*} [Group G]
    [Finite G] [Field L] [MulSemiringAction G L] [FaithfulSMul G L] [AddCommGroup V] [Module L V]
    [DistribMulAction G V] [SMulDistribClass G L V] {f : G × G → V} (hf : IsCocycle₂ f) :
    IsCoboundary₂ f := by
  let := Fintype.ofFinite G
  obtain ⟨α, hα⟩ := MulSemiringAction.exists_sum_smul_eq_one_of_faithfulSMul G L
  refine ⟨fun g ↦ ∑ τ : G, ((g * τ) • α) • f (g, τ), fun g h ↦ ?_⟩
  dsimp only
  have hreindex : ∑ τ : G, ((g * τ) • α) • f (g, τ) =
      ∑ τ : G, ((g * h * τ) • α) • f (g, h * τ) :=
    (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun τ ↦ by
      simp only [Equiv.coe_mulLeft, mul_assoc]).symm
  have hsum_one : ∑ τ : G, (g * h * τ) • α = 1 :=
    (Fintype.sum_equiv (Equiv.mulLeft (g * h)) _ _ fun τ ↦ rfl).trans hα
  rw [Finset.smul_sum, hreindex, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hterm (τ : G) :
      g • (((h * τ) • α) • f (h, τ)) - ((g * h * τ) • α) • f (g * h, τ) +
        ((g * h * τ) • α) • f (g, h * τ) = ((g * h * τ) • α) • f (g, h) := by
    rw [smul_distrib_smul, ← mul_smul, ← mul_assoc, ← smul_sub, ← smul_add]
    congr 1
    have hcoc := hf g h τ
    exact eq_of_sub_eq_zero (by
      calc g • f (h, τ) - f (g * h, τ) + f (g, h * τ) - f (g, h)
          = (g • f (h, τ) + f (g, h * τ)) - (f (g * h, τ) + f (g, h)) := by abel
        _ = 0 := sub_eq_zero.2 hcoc.symm)
  simp_rw [hterm, ← Finset.sum_smul, hsum_one, one_smul]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The additive Hilbert 90 for a finite extension.** For a finite extension `L/K`, every
function `f : Gal(L/K) → L` satisfying the `1`-cocycle condition `f (σ τ) = σ (f τ) + f σ` is a
coboundary: there is `x : L` with `σ x - x = f σ` for every `σ`. No separability is assumed: the
group is the group of all automorphisms of `L/K`. -/
theorem isCoboundary₁_of_isCocycle₁_of_aut (f : Gal(L/K) → L) (hf : IsCocycle₁ f) :
    IsCoboundary₁ f :=
  have : SMulDistribClass Gal(L/K) L L := ⟨fun g r m ↦ smul_mul' g r m⟩
  isCoboundary₁_of_isCocycle₁_of_faithfulSMul L hf

/-- **The additive Hilbert 90 in degree two for a finite extension.** For a finite extension `L/K`,
every `2`-cocycle `f : Gal(L/K) × Gal(L/K) → L` is a coboundary. No separability is assumed: the
group is the group of all automorphisms of `L/K`. -/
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

private theorem finiteDimensional_fixedField_openNormalSubgroup
    (U : OpenNormalSubgroup Gal(L/K)) :
    FiniteDimensional K (IntermediateField.fixedField U.toSubgroup) :=
  (InfiniteGalois.isOpen_iff_finite _).1 <|
    (InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩).symm ▸
      U.isOpen

private theorem normalAutEquivQuotient_mk_apply (U : OpenNormalSubgroup Gal(L/K))
    (σ : Gal(L/K)) (x : IntermediateField.fixedField U.toSubgroup) :
    ((InfiniteGalois.normalAutEquivQuotient ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
        (QuotientGroup.mk σ) x : IntermediateField.fixedField U.toSubgroup) : L) = σ x := by
  rw [InfiniteGalois.normalAutEquivQuotient_apply]
  exact AlgEquiv.restrictNormal_commutes σ _ x

omit [IsGalois K L] in
private theorem mem_fixedField_addEquivSymmHom (U : OpenNormalSubgroup Gal(L/K))
    (m : FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)) :
    ForcedDiscrete.addEquivSymmHom (G := Gal(L/K)) L m ∈
      IntermediateField.fixedField U.toSubgroup := by
  let ψ := ForcedDiscrete.addEquivSymmHom (G := Gal(L/K)) L
  rw [← ψ.coe_fixedPointsMap U.toSubgroup m]
  refine (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ ↦ ?_
  simpa only [Subgroup.smul_def, AlgEquiv.smul_def] using
    (ψ.fixedPointsMap U.toSubgroup m).property ⟨σ, hσ⟩

/-- **The additive Hilbert 90 at a finite layer of a Galois extension.** For an open normal
subgroup `U` of `Gal(L/K)`, every `1`-cocycle of the finite group `Gal(L/K) ⧸ U` with values in the
invariants `L^U` is a coboundary. No continuity is assumed: the quotient is finite, and this is the
finite-level vanishing of `H¹(Gal(L/K) ⧸ U, L^U)`. -/
theorem isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints_forcedDiscrete
    (U : OpenNormalSubgroup Gal(L/K))
    {f : Gal(L/K) ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)}
    (hf : IsCocycle₁ f) : IsCoboundary₁ f := by
  -- The fixed field `F` of `U` is finite Galois over `K`, with group `Gal(L/K) ⧸ U`.
  let F := IntermediateField.fixedField U.toSubgroup
  have : FiniteDimensional K F := finiteDimensional_fixedField_openNormalSubgroup U
  let e : Gal(L/K) ⧸ U.toSubgroup ≃* Gal(F/K) :=
    InfiniteGalois.normalAutEquivQuotient ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  have he (σ : Gal(L/K)) (x : F) : ((e σ x : F) : L) = σ x :=
    normalAutEquivQuotient_mk_apply U σ x
  let ψ := ForcedDiscrete.addEquivSymmHom (G := Gal(L/K)) L
  -- The cocycle `f`, transported to `Gal(F/K) → F`.
  let g : Gal(F/K) → F := fun τ => ⟨_, mem_fixedField_addEquivSymmHom U (f (e.symm τ))⟩
  have hg_apply (q : Gal(L/K) ⧸ U.toSubgroup) :
      ((g (e q) : F) : L) = ψ (f q) := by
    simp [g, ψ]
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

/-- **The additive Hilbert 90 in degree two at a finite layer of a Galois extension.** For an open
normal subgroup `U` of `Gal(L/K)`, every `2`-cocycle of the finite group `Gal(L/K) ⧸ U` with values
in the invariants `L^U` is a coboundary. -/
theorem isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_forcedDiscrete
    (U : OpenNormalSubgroup Gal(L/K))
    {f : (Gal(L/K) ⧸ U.toSubgroup) × (Gal(L/K) ⧸ U.toSubgroup) →
      FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)}
    (hf : IsCocycle₂ f) : IsCoboundary₂ f := by
  let F := IntermediateField.fixedField U.toSubgroup
  have : FiniteDimensional K F := finiteDimensional_fixedField_openNormalSubgroup U
  let e : Gal(L/K) ⧸ U.toSubgroup ≃* Gal(F/K) :=
    InfiniteGalois.normalAutEquivQuotient ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  have he (σ : Gal(L/K)) (x : F) : ((e σ x : F) : L) = σ x :=
    normalAutEquivQuotient_mk_apply U σ x
  let ψ := ForcedDiscrete.addEquivSymmHom (G := Gal(L/K)) L
  let g : Gal(F/K) × Gal(F/K) → F :=
    fun q ↦ ⟨_, mem_fixedField_addEquivSymmHom U (f (e.symm q.1, e.symm q.2))⟩
  have hg_apply (q₁ q₂ : Gal(L/K) ⧸ U.toSubgroup) :
      ((g (e q₁, e q₂) : F) : L) = ψ (f (q₁, q₂)) := by simp [g, ψ]
  have hg : IsCocycle₂ g := fun τ₁ τ₂ τ₃ ↦ by
    obtain ⟨q₁, rfl⟩ := e.surjective τ₁
    obtain ⟨q₂, rfl⟩ := e.surjective τ₂
    obtain ⟨q₃, rfl⟩ := e.surjective τ₃
    obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    refine Subtype.ext ?_
    have hcoc := congrArg (fun x : FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L) ↦
      ψ x) (hf (QuotientGroup.mk σ₁) q₂ q₃)
    simp only [AddSubgroup.coe_add, map_add] at hcoc
    have hsm : ψ (((QuotientGroup.mk σ₁ : Gal(L/K) ⧸ U.toSubgroup) • f (q₂, q₃) :
        FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)).val) = σ₁ (ψ (f (q₂, q₃))) :=
      (ψ.map_smul σ₁ (f (q₂, q₃)).val).trans (AlgEquiv.smul_def σ₁ _)
    rw [hsm] at hcoc
    simpa only [← map_mul, IntermediateField.coe_add, hg_apply, AlgEquiv.smul_def, he] using hcoc
  obtain ⟨c, hc⟩ := isCoboundary₂_of_isCocycle₂_of_aut g hg
  refine ⟨fun q ↦ ⟨ForcedDiscrete.addEquiv L (c (e q) : L), fun σ ↦ ?_⟩, fun q₁ q₂ ↦ ?_⟩
  · simpa [Subgroup.smul_def] using
      (IntermediateField.mem_fixedField_iff _ _).1 (c (e q)).property σ σ.property
  · obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    refine Subtype.ext ?_
    rw [← (ForcedDiscrete.addEquiv L).apply_symm_apply (f _),
      ← ForcedDiscrete.addEquivSymmHom_apply (G := Gal(L/K)) L _, ← hg_apply, ← hc]
    simp [AlgEquiv.smul_def, he, map_mul]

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

/-- **The additive Hilbert 90 in degree two for a Galois extension** `L/K`, finite or not: the
continuous `H²(Gal(L/K), L)` vanishes, the additive group of `L` carrying the discrete topology.
Every class is inflated from a finite layer, where it vanishes by
`TauCeti.isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_forcedDiscrete`. -/
theorem subsingleton_H2_forcedDiscrete : Subsingleton (H2 Gal(L/K) (ForcedDiscrete L)) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨U, y, rfl⟩ := exists_explicitInfl2_eq x
    have hy : y = 0 := by
      induction y using QuotientAddGroup.induction_on with
      | H z =>
        refine H2pi_eq_zero_iff.2 (mem_B2_iff'.2 ?_)
        obtain ⟨c, hc⟩ := isCoboundary₂_of_isCocycle₂_of_quotient_to_fixedPoints_forcedDiscrete U
          (mem_Z2_iff.1 z.property).2
        exact ⟨c, continuous_of_discreteTopology, hc⟩
    rw [hy, map_zero]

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

/-- **The additive Hilbert 90 in degree two for the absolute Galois group**: `H²(G_K, Kˢ) = 0`. -/
instance subsingleton_H2_forcedDiscrete_separableClosure :
    Subsingleton (H2 (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K))) :=
  subsingleton_H2_forcedDiscrete

/-- **The additive Hilbert 90 for the absolute Galois group**, stated for Mathlib's canonical
continuous cohomology: `H¹(G_K, Kˢ) = 0`. -/
theorem additiveHilbert90 :
    Limits.IsZero (continuousCohomology 1
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K)))) :=
  isZero_continuousCohomology_one_of_subsingleton _ _

end TauCeti
