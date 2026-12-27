/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Abelian
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.HighestWeight
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.Basic

/-!
# The simple type-1 modules `L(λ)`

Let `k` be a field and `q ∈ kˣ` arbitrary. For a weight `λ` let `L(λ)` be the quotient of the Weyl
module `Δ(λ)` over the specialized integral form `U_k` by its Jacobson radical. For `λ` dominant
the radical is the largest proper submodule of `Δ(λ)`, so `L(λ)` is the unique simple quotient of
`Δ(λ)`. It is the only simple type-1 module with a highest-weight vector of weight `λ`, and
for `λ` dominant `L(λ) ≅ L(μ)` only if `λ = μ`.

If `L(λ)` is finite-dimensional, for instance if `Δ(λ)` is, it is a simple object of the category
`Rep_q(G)` of finite-dimensional type-1 modules, whose simple objects are the simple `U_k`-modules
in it.

It is not proved here that the highest weight of a finite-dimensional simple type-1 module is
dominant, so that every such module is some `L(λ)`. The description of `L(λ)` as the image of a map
from `Δ(λ)` to the dual Weyl module is not proved here either.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.simpleModule`: the module `L(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.simpleObject`: `L(λ)` as an object of
  `Rep_q(G)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isSimpleModule_simpleModule`: `L(λ)` is simple for `λ`
  dominant.
* `TauCeti.QuantizedEnvelopingAlgebra.eq_jacobson_weylModule_of_isCoatom`: every maximal submodule
  of `Δ(λ)` is the radical, so `Δ(λ)` has no simple quotient other than `L(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.existsUnique_linearEquiv_simpleModule`:
  a simple type-1 module with a highest-weight vector `m` of weight `λ` is isomorphic to `L(λ)`, by
  exactly one isomorphism that maps `m` to the image of `1 ⊗ v_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.nonempty_simpleModule_linearEquiv_iff`: `L(λ) ≅ L(μ)` if and
  only if `λ = μ`, for `λ` dominant.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.simple_iff_isSimpleModule`: the simple
  objects of `Rep_q(G)` are the simple `U_k`-modules in it.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open CategoryTheory LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section Module

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {lam mu : X}

variable (D k lam) in
/-- **The module `L(λ)`**: the quotient of `Δ(λ)` by its Jacobson radical, which for `λ` dominant is
the largest proper submodule of `Δ(λ)`. For the other `λ` both modules are zero. -/
abbrev simpleModule : Type _ :=
  weylModule D k lam ⧸ Module.jacobson (IntegralFormBaseChange D k) (weylModule D k lam)

variable (D k lam) in
/-- The image in `L(λ)` of the highest vector `1 ⊗ v_λ` of `Δ(λ)`. -/
noncomputable def simpleModuleHighestVector : simpleModule D k lam :=
  Submodule.Quotient.mk (weylModuleHighestVector D k lam)

theorem simpleModuleHighestVector_def :
    simpleModuleHighestVector D k lam =
      Submodule.Quotient.mk (weylModuleHighestVector D k lam) :=
  (rfl)

/-- `L(λ) = 0` for `λ` not dominant. -/
theorem subsingleton_simpleModule_of_not_isDominant (hlam : ¬ D.IsDominant lam) :
    Subsingleton (simpleModule D k lam) :=
  have := subsingleton_weylModule_of_not_isDominant (k := k) hlam
  (Submodule.mkQ_surjective _).subsingleton

variable [DecidableEq X]

variable (k) in
/-- For `λ` dominant, `1 ⊗ v_λ` is a highest-weight vector of `Δ(λ)`. -/
theorem isHighestWeightVector_weylModuleHighestVector (hlam : D.IsDominant lam) :
    IsHighestWeightVector D (weylModuleGrading D k lam).piece lam
      (weylModuleHighestVector D k lam) :=
  ⟨weylModuleHighestVector_mem_weylModuleGrading_piece,
    specializedDividedE_succ_smul_weylModuleHighestVector_eq_zero,
    weylModuleHighestVector_ne_zero hlam⟩

variable (D k lam) in
/-- The weight grading of `L(λ)`, by the images of the weight spaces of `Δ(λ)`. -/
noncomputable def simpleModuleGrading : InternalGrading k (simpleModule D k lam) X :=
  (weylModuleGrading D k lam).quotient _ (satisfiesWeightLaws_weylModule.isHomogeneous_submodule _)

/-- The weight space `L(λ)_μ` is the image of `Δ(λ)_μ`. -/
theorem simpleModuleGrading_piece (mu : X) : (simpleModuleGrading D k lam).piece mu =
    ((weylModuleGrading D k lam).piece mu).map
      ((Module.jacobson (IntegralFormBaseChange D k) (weylModule D k lam)).mkQ.restrictScalars k) :=
  InternalGrading.quotient_piece _ _ _ mu

/-- `L(λ)` is type-1. -/
theorem satisfiesWeightLaws_simpleModule :
    SatisfiesWeightLaws D (simpleModule D k lam) (simpleModuleGrading D k lam).piece :=
  satisfiesWeightLaws_weylModule.quotient _ _

omit [DecidableEq X] in
/-- **Every maximal submodule of `Δ(λ)` is the Jacobson radical.** So `Δ(λ)` has no simple quotient
other than `L(λ)`. -/
theorem eq_jacobson_weylModule_of_isCoatom
    {N : Submodule (IntegralFormBaseChange D k) (weylModule D k lam)} (hN : IsCoatom N) :
    N = Module.jacobson (IntegralFormBaseChange D k) (weylModule D k lam) := by
  classical
  have hlam : D.IsDominant lam := by
    by_contra hlam
    have := subsingleton_weylModule_of_not_isDominant (k := k) hlam
    exact hN.1 (Subsingleton.elim _ _)
  exact (isHighestWeightVector_weylModuleHighestVector k hlam).eq_jacobson_of_isCoatom
    satisfiesWeightLaws_weylModule span_weylModuleHighestVector hN

omit [DecidableEq X] in
variable (k) in
/-- **`L(λ)` is simple** for `λ` dominant. -/
theorem isSimpleModule_simpleModule (hlam : D.IsDominant lam) :
    IsSimpleModule (IntegralFormBaseChange D k) (simpleModule D k lam) := by
  classical
  exact (isHighestWeightVector_weylModuleHighestVector k hlam).isSimpleModule_quotient_jacobson
    satisfiesWeightLaws_weylModule span_weylModuleHighestVector

variable (k) in
/-- For `λ` dominant, the image of `1 ⊗ v_λ` is a highest-weight vector of `L(λ)`. -/
theorem isHighestWeightVector_simpleModuleHighestVector (hlam : D.IsDominant lam) :
    IsHighestWeightVector D (simpleModuleGrading D k lam).piece lam
      (simpleModuleHighestVector D k lam) :=
  (isHighestWeightVector_weylModuleHighestVector k hlam).quotient_mk_jacobson
    satisfiesWeightLaws_weylModule span_weylModuleHighestVector

/-- **A simple type-1 module `M` with a highest-weight vector `m` of dominant weight `λ` is
isomorphic to `L(λ)`**: exactly one isomorphism maps `m` to the image of `1 ⊗ v_λ`. The module need
not be finite-dimensional. -/
theorem IsHighestWeightVector.existsUnique_linearEquiv_simpleModule {M : Type*} [AddCommGroup M]
    [Module k M] [Module (IntegralFormBaseChange D k) M]
    [IsScalarTower k (IntegralFormBaseChange D k) M]
    [IsSimpleModule (IntegralFormBaseChange D k) M] {G : InternalGrading k M X} {m : M}
    (hm : IsHighestWeightVector D G.piece lam m) (hlam : D.IsDominant lam)
    (h : SatisfiesWeightLaws D M G.piece) :
    ∃! e : M ≃ₗ[IntegralFormBaseChange D k] simpleModule D k lam,
      e m = simpleModuleHighestVector D k lam :=
  have := isSimpleModule_simpleModule k hlam
  hm.existsUnique_linearEquiv (isHighestWeightVector_simpleModuleHighestVector k hlam) h
    satisfiesWeightLaws_simpleModule

omit [DecidableEq X] in
variable (k) in
/-- **`L(λ) ≅ L(μ)` if and only if `λ = μ`**, for `λ` dominant and any `μ`. -/
theorem nonempty_simpleModule_linearEquiv_iff (hlam : D.IsDominant lam) :
    Nonempty (simpleModule D k lam ≃ₗ[IntegralFormBaseChange D k] simpleModule D k mu) ↔
      lam = mu := by
  classical
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨LinearEquiv.refl _ _⟩⟩
  have hv := isHighestWeightVector_simpleModuleHighestVector k hlam
  have hmu : D.IsDominant mu := by
    by_contra hmu
    have := subsingleton_simpleModule_of_not_isDominant (k := k) hmu
    exact hv.ne_zero (e.injective (Subsingleton.elim _ _))
  have := isSimpleModule_simpleModule k hmu
  have hv' := hv.map satisfiesWeightLaws_simpleModule satisfiesWeightLaws_simpleModule
    e.toLinearMap (e.map_ne_zero_iff.mpr hv.ne_zero)
  have hw := isHighestWeightVector_simpleModuleHighestVector k hmu
  exact hv'.weight_unique hw satisfiesWeightLaws_simpleModule hv'.span_eq_top hw.span_eq_top

end Module

noncomputable section Category

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] {D : CartanDatum ι X Y} {k : Type u} [Field k] [Algebra ℤ[T;T⁻¹] k]

namespace TypeOneModuleCat

/-- **An object of `Rep_q(G)` is simple exactly when it is a simple `U_k`-module.** -/
theorem simple_iff_isSimpleModule (M : TypeOneModuleCat D k) :
    Simple M ↔ IsSimpleModule (IntegralFormBaseChange D k) M.obj := by
  refine ⟨fun hM => ?_, fun hM => ⟨fun {L} f hf => ⟨fun hiso h0 => ?_, fun hne => ?_⟩⟩⟩
  · have hnt : Nontrivial M.obj := by
      by_contra hs
      rw [not_nontrivial_iff_subsingleton] at hs
      refine Simple.not_isZero M ((Limits.IsZero.iff_id_eq_zero M).mpr ?_)
      ext x
      exact Subsingleton.elim _ _
    refine { exists_pair_ne := exists_pair_ne _, eq_bot_or_eq_top := fun N => ?_ }
    have : Module.Finite k N :=
      Module.Finite.of_injective (N.subtype.restrictScalars k) Subtype.val_injective
    let L : TypeOneModuleCat D k := ⟨FiniteHopfModuleCat.of N,
      (M.satisfiesWeightLaws_grading.submodule N
        (M.satisfiesWeightLaws_grading.isHomogeneous_submodule N)).isTypeOne⟩
    let i : L ⟶ M := ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom N.subtype))
    have hi : Mono i := (mono_iff_injective i).mpr Subtype.val_injective
    by_cases h0 : i = 0
    · refine .inl ((Submodule.eq_bot_iff N).mpr fun x hx => ?_)
      exact congrArg (fun f : L ⟶ M => f.hom.hom.hom ⟨x, hx⟩) h0
    · have := isIso_of_mono_of_ne_zero h0
      have hs := (epi_iff_surjective i).mp inferInstance
      refine .inr (eq_top_iff.mpr fun x _ => ?_)
      obtain ⟨y, rfl⟩ := hs x
      exact y.property
  · have := IsSimpleModule.nontrivial (IntegralFormBaseChange D k) M.obj
    obtain ⟨x, hx⟩ := exists_ne (0 : M.obj)
    obtain ⟨y, hy⟩ := (epi_iff_surjective f).mp inferInstance x
    rw [h0] at hy
    exact hx hy.symm
  · have : Epi f := (epi_iff_surjective f).mpr <| LinearMap.surjective_of_ne_zero fun h0 =>
      hne (by ext x; exact LinearMap.congr_fun h0 x)
    exact isIso_of_mono_of_epi f

/-- Two objects of `Rep_q(G)` are isomorphic exactly when they are isomorphic as `U_k`-modules. -/
theorem nonempty_iso_iff (M N : TypeOneModuleCat D k) :
    Nonempty (M ≅ N) ↔ Nonempty (M.obj ≃ₗ[IntegralFormBaseChange D k] N.obj) :=
  ⟨fun ⟨e⟩ => ⟨FiniteHopfModuleCat.isoToLinearEquiv
      ((FiniteHopfModuleCat.isTypeOne D k).ι.mapIso e)⟩,
    fun ⟨e⟩ => ⟨(FiniteHopfModuleCat.isTypeOne D k).isoMk e.toFiniteHopfModuleCatIso⟩⟩

variable (D k) in
/-- **The object `L(λ)` of `Rep_q(G)`**, when `L(λ)` is finite-dimensional, for instance when
`Δ(λ)` is. Its carrier is a copy of `L(λ)` in the universe of `k`. -/
def simpleObject (lam : X) [Module.Finite k (simpleModule D k lam)] : TypeOneModuleCat D k :=
  ⟨FiniteHopfModuleCat.ofShrink k (IntegralFormBaseChange D k) (simpleModule D k lam),
    satisfiesWeightLaws_simpleModule.isTypeOne.of_linearEquiv
      (FiniteHopfModuleCat.ofShrinkEquiv k (IntegralFormBaseChange D k)
        (simpleModule D k lam)).symm⟩

variable (D k) in
/-- The underlying module of the object `L(λ)` is the module `L(λ)`. -/
def simpleObjectEquiv (lam : X) [Module.Finite k (simpleModule D k lam)] :
    (simpleObject D k lam).obj ≃ₗ[IntegralFormBaseChange D k] simpleModule D k lam :=
  FiniteHopfModuleCat.ofShrinkEquiv k (IntegralFormBaseChange D k) (simpleModule D k lam)

variable (k) in
/-- `L(λ)` is a simple object of `Rep_q(G)` if `λ` is dominant and `L(λ)` finite-dimensional. -/
theorem simple_simpleObject {lam : X} [Module.Finite k (simpleModule D k lam)]
    (hlam : D.IsDominant lam) : Simple (simpleObject D k lam) :=
  have := isSimpleModule_simpleModule k hlam
  (simple_iff_isSimpleModule _).mpr (IsSimpleModule.congr (simpleObjectEquiv D k lam))

variable (k) in
/-- The objects `L(λ)` and `L(μ)` of `Rep_q(G)` are isomorphic if and only if `λ = μ`, for `λ`
dominant and `L(λ)` and `L(μ)` finite-dimensional. -/
theorem nonempty_simpleObject_iso_iff {lam mu : X} [Module.Finite k (simpleModule D k lam)]
    [Module.Finite k (simpleModule D k mu)] (hlam : D.IsDominant lam) :
    Nonempty (simpleObject D k lam ≅ simpleObject D k mu) ↔ lam = mu := by
  rw [nonempty_iso_iff, ← nonempty_simpleModule_linearEquiv_iff k hlam]
  exact ⟨fun ⟨e⟩ => ⟨(simpleObjectEquiv D k lam).symm.trans (e.trans (simpleObjectEquiv D k mu))⟩,
    fun ⟨e⟩ => ⟨(simpleObjectEquiv D k lam).trans (e.trans (simpleObjectEquiv D k mu).symm)⟩⟩

end TypeOneModuleCat

end Category

end QuantizedEnvelopingAlgebra

end TauCeti
