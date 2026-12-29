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
`Δ(λ)`. For `λ` dominant, it is the only simple type-1 module with a highest-weight vector of weight
`λ`, and `L(λ) ≅ L(μ)` only if `λ = μ`. For the other `λ` both `Δ(λ)` and `L(λ)` are zero.

For `λ` dominant, if `L(λ)` is finite-dimensional, for instance if `Δ(λ)` is, it is a simple object
of the category `Rep_q(G)` of finite-dimensional type-1 modules, whose simple objects are the simple
`U_k`-modules in it (`TypeOneModuleCat.simple_iff_isSimpleModule`).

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
* `IsCoatom.eq_jacobson_weylModule`: every maximal submodule of `Δ(λ)` is the radical.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_linearEquiv_simpleModule_of_surjective`: `L(λ)`
  is the only simple quotient of `Δ(λ)`. Every surjection from `Δ(λ)` to a simple module is the
  quotient map to `L(λ)`, up to exactly one isomorphism.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.existsUnique_linearEquiv_simpleModule`:
  a simple type-1 module with a highest-weight vector `m` of dominant weight `λ` is isomorphic to
  `L(λ)`, by exactly one isomorphism that maps `m` to the image of `1 ⊗ v_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.primitiveVectors_le_span` and
  `TauCeti.QuantizedEnvelopingAlgebra.primitiveVectors_simpleModule_le_span`: every primitive vector
  of a simple type-1 module with a highest-weight vector `a` is a multiple of `a`; the case of
  `L(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.nonempty_simpleModule_linearEquiv_iff`: `L(λ) ≅ L(μ)` if and
  only if `λ = μ`, for `λ` dominant.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.simple_simpleObject`: a finite-dimensional
  `L(λ)`, for `λ` dominant, is a simple object of `Rep_q(G)`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104 (1991),
  1--59: §1.20 and Proposition 1.22 for the Weyl modules, Corollary 6.2 and Proposition 6.3 for the
  simple modules and their highest weights, and the proof of Corollary 7.4 for `L(λ)` as the
  quotient of `H^N(w₀ · λ)` by its unique maximal submodule.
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

/-- The quotient map `Δ(λ) → L(λ)` maps the generator to the generator. -/
@[simp]
theorem mk_weylModuleHighestVector :
    (Submodule.Quotient.mk (weylModuleHighestVector D k lam) : simpleModule D k lam) =
      simpleModuleHighestVector D k lam :=
  (rfl)

/-- **The image of `1 ⊗ v_λ` generates `L(λ)`** as a `U_k`-module. -/
@[simp]
theorem span_simpleModuleHighestVector :
    Submodule.span (IntegralFormBaseChange D k) {simpleModuleHighestVector D k lam} = ⊤ := by
  rw [← mk_weylModuleHighestVector, ← Submodule.mkQ_apply, ← Set.image_singleton,
    ← Submodule.map_span, span_weylModuleHighestVector, Submodule.map_top, Submodule.range_mkQ]

/-- `Eᵢ^(r)` kills the generator of `L(λ)` for `r > 0`. -/
@[simp]
theorem specializedDividedE_succ_smul_simpleModuleHighestVector_eq_zero (i : ι) (r : ℕ) :
    specializedDividedE D k i (r + 1) • simpleModuleHighestVector D k lam = 0 := by
  rw [← mk_weylModuleHighestVector, ← Submodule.Quotient.mk_smul,
    specializedDividedE_succ_smul_weylModuleHighestVector_eq_zero, Submodule.Quotient.mk_zero]

/-- A `U_k`-linear map out of `L(λ)` is determined by the image of the generator. -/
@[ext high]
theorem simpleModule_hom_ext {M : Type*} [AddCommGroup M] [Module (IntegralFormBaseChange D k) M]
    {f g : simpleModule D k lam →ₗ[IntegralFormBaseChange D k] M}
    (h : f (simpleModuleHighestVector D k lam) = g (simpleModuleHighestVector D k lam)) : f = g :=
  LinearMap.ext_on span_simpleModuleHighestVector (Set.eqOn_singleton.mpr h)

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

/-- The generator of `L(λ)` has weight `λ`. -/
@[simp]
theorem simpleModuleHighestVector_mem_simpleModuleGrading_piece :
    simpleModuleHighestVector D k lam ∈ (simpleModuleGrading D k lam).piece lam := by
  rw [simpleModuleGrading_piece]
  exact Submodule.mem_map_of_mem weylModuleHighestVector_mem_weylModuleGrading_piece

/-- `L(λ)` is type-1. -/
theorem satisfiesWeightLaws_simpleModule :
    SatisfiesWeightLaws D (simpleModule D k lam) (simpleModuleGrading D k lam).piece :=
  satisfiesWeightLaws_weylModule.quotient _ _

omit [DecidableEq X] in
/-- **Every maximal submodule of `Δ(λ)` is the Jacobson radical.** -/
theorem _root_.IsCoatom.eq_jacobson_weylModule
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
/-- The kernel of a surjection from `Δ(λ)` to a simple module is the Jacobson radical. -/
theorem ker_eq_jacobson_weylModule_of_surjective {S : Type*} [AddCommGroup S]
    [Module (IntegralFormBaseChange D k) S] [IsSimpleModule (IntegralFormBaseChange D k) S]
    {f : weylModule D k lam →ₗ[IntegralFormBaseChange D k] S} (hf : Function.Surjective f) :
    LinearMap.ker f = Module.jacobson (IntegralFormBaseChange D k) (weylModule D k lam) :=
  (f.isCoatom_ker_of_surjective hf).eq_jacobson_weylModule

omit [DecidableEq X] in
/-- **`L(λ)` is the only simple quotient of `Δ(λ)`**: for a surjection `f` from `Δ(λ)` to a simple
module `S` there is exactly one isomorphism `S ≅ L(λ)` whose composite with `f` is the quotient
map. -/
theorem existsUnique_linearEquiv_simpleModule_of_surjective {S : Type*} [AddCommGroup S]
    [Module (IntegralFormBaseChange D k) S] [IsSimpleModule (IntegralFormBaseChange D k) S]
    {f : weylModule D k lam →ₗ[IntegralFormBaseChange D k] S} (hf : Function.Surjective f) :
    ∃! e : S ≃ₗ[IntegralFormBaseChange D k] simpleModule D k lam,
      e.toLinearMap ∘ₗ f =
        (Module.jacobson (IntegralFormBaseChange D k) (weylModule D k lam)).mkQ := by
  let e := (f.quotKerEquivOfSurjective hf).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_eq_jacobson_weylModule_of_surjective hf))
  have he : e.toLinearMap ∘ₗ f =
      (Module.jacobson (IntegralFormBaseChange D k) (weylModule D k lam)).mkQ := by
    ext
    simp [e]
  exact ⟨e, he, fun e' he' => LinearEquiv.toLinearMap_injective <|
    (LinearMap.cancel_right hf).mp (he'.trans he.symm)⟩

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

omit [DecidableEq X] in
/-- The generator of `L(λ)` is not zero, for `λ` dominant. -/
theorem simpleModuleHighestVector_ne_zero (hlam : D.IsDominant lam) :
    simpleModuleHighestVector D k lam ≠ 0 := by
  classical
  exact (isHighestWeightVector_simpleModuleHighestVector k hlam).ne_zero

omit [DecidableEq X] in
/-- `L(λ) ≠ 0` for `λ` dominant. -/
theorem nontrivial_simpleModule (hlam : D.IsDominant lam) : Nontrivial (simpleModule D k lam) :=
  ⟨_, 0, simpleModuleHighestVector_ne_zero hlam⟩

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

/-- If a highest-weight vector `a` of weight `λ` generates the type-1 module `M`, the primitive
vectors of weight `λ` are the multiples of `a`. -/
theorem IsHighestWeightVector.primitiveVectors_eq_span {M : Type*} [AddCommGroup M] [Module k M]
    [Module (IntegralFormBaseChange D k) M] [IsScalarTower k (IntegralFormBaseChange D k) M]
    {G : InternalGrading k M X} {a : M} (ha : IsHighestWeightVector D G.piece lam a)
    (h : SatisfiesWeightLaws D M G.piece)
    (hgen : Submodule.span (IntegralFormBaseChange D k) {a} = ⊤) :
    primitiveVectors D G lam = Submodule.span k {a} := by
  refine le_antisymm (fun m hm => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (mem_primitiveVectors.2 ⟨ha.mem, ha.dividedE_succ_smul⟩))
  rw [← ha.piece_eq_span h hgen]
  exact (mem_primitiveVectors.1 hm).1

/-- **Every primitive vector of a simple type-1 module** with a highest-weight vector `a` is a
multiple of `a`. -/
theorem IsHighestWeightVector.primitiveVectors_le_span {M : Type*} [AddCommGroup M] [Module k M]
    [Module (IntegralFormBaseChange D k) M] [IsScalarTower k (IntegralFormBaseChange D k) M]
    [IsSimpleModule (IntegralFormBaseChange D k) M] {G : InternalGrading k M X} {a : M}
    (ha : IsHighestWeightVector D G.piece lam a) (h : SatisfiesWeightLaws D M G.piece) (mu : X) :
    primitiveVectors D G mu ≤ Submodule.span k {a} := by
  intro m hm
  obtain rfl | hm0 := eq_or_ne m 0
  · exact zero_mem _
  have hm' : IsHighestWeightVector D G.piece mu m :=
    ⟨(mem_primitiveVectors.1 hm).1, (mem_primitiveVectors.1 hm).2, hm0⟩
  rwa [← ha.primitiveVectors_eq_span h ha.span_eq_top,
    ha.weight_unique hm' h ha.span_eq_top hm'.span_eq_top]

variable (k) in
/-- **Every primitive vector of `L(λ)`** is a multiple of the image of `1 ⊗ v_λ`. For `λ` not
dominant, `L(λ) = 0`. -/
theorem primitiveVectors_simpleModule_le_span (lam mu : X) :
    primitiveVectors D (simpleModuleGrading D k lam) mu ≤
      Submodule.span k {simpleModuleHighestVector D k lam} := by
  by_cases hlam : D.IsDominant lam
  · have := isSimpleModule_simpleModule k hlam
    exact (isHighestWeightVector_simpleModuleHighestVector k hlam).primitiveVectors_le_span
      satisfiesWeightLaws_simpleModule mu
  · have := subsingleton_simpleModule_of_not_isDominant (k := k) hlam
    exact fun m _ => Subsingleton.elim 0 m ▸ zero_mem _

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
