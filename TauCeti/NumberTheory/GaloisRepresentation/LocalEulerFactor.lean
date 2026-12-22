/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Hom
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Charpoly.Smul
import TauCeti.RepresentationTheory.BaseChange.Invariants

/-!
# Local Euler factors of Galois representations

Let `K` be a nonarchimedean local field with absolute Galois group `G_K` and inertia subgroup
`I_K`, and let `ρ` be a continuous representation of `G_K` on a finite-dimensional vector space
`V` over a field `k`. As `I_K` is normal, `G_K` acts on the inertia invariants `V^{I_K}`, through
an unramified representation. The **local Euler factor** of `ρ` is
`L(ρ, X) = det(1 - X ρ(F) | V^{I_K})`,
where `F` is a geometric Frobenius lift, the inverse of an arithmetic one. It does not depend on
the lift.

The normalization is geometric: if inertia acts trivially on the line of a character `χ`, then
`L(χ, X) = 1 - χ(F) X`, so the `ℓ`-adic cyclotomic character has `L(ω, X) = 1 - q⁻¹ X`, where an
arithmetic lift would give `1 - q X`.

The factor is multiplicative in an exact sequence `0 → V' → V → V'' → 0` when `V^{I_K} → V''^{I_K}`
is surjective, for instance when inertia acts on `V` through a finite set of operators whose
cardinality is invertible in `k`. It is not multiplicative in general: a nonsplit extension of the
trivial character by itself on which inertia acts nontrivially has factor `1 - X`, not `(1 - X)²`.

## Main definitions

* `TauCeti.ContinuousRep.inertiaInvariants`: the submodule fixed by inertia.
* `TauCeti.ContinuousRep.inertiaInvariantsRep`: the representation of `G_K` on it.
* `TauCeti.ContinuousRep.localEulerFactor`: the polynomial `det(1 - X ρ(F) | V^{I_K})`.

## Main results

* `TauCeti.ContinuousRep.localEulerFactor_eq_reverse_charpoly`: independence of the lift.
* `TauCeti.ContinuousRep.IsUnramified.localEulerFactor_eq`: for unramified `ρ` the factor is
  the reversed geometric Frobenius polynomial.
* `TauCeti.ContinuousRep.localEulerFactor_prod`,
  `TauCeti.ContinuousRep.localEulerFactor_eq_mul_of_exact`,
  `TauCeti.ContinuousRep.localEulerFactor_eq_mul_of_exact_of_finite`: multiplicativity.
* `TauCeti.ContinuousRep.Iso.localEulerFactor_eq`: invariance under isomorphism.
* `TauCeti.ContinuousRep.localEulerFactor_baseChange`: extension of the coefficient field.
* `TauCeti.ContinuousRep.localEulerFactor_twist`: `L(V(χ), X) = L(V, χ(F) X)` for unramified `χ`.
* `TauCeti.ContinuousRep.localEulerFactor_ofCharacter`,
  `TauCeti.ContinuousRep.localEulerFactor_ofCharacter_of_not_isUnramified`: characters.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions `L`*, 3.5.1 and 8.12.
-/

public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace TauCeti.ContinuousRep

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

section InertiaInvariants

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [AddCommGroup N] [Module A N] [TopologicalSpace N]
  (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A M)
  {σ : ContinuousRep (Field.absoluteGaloisGroup K) A N}

/-- The submodule `M^{I_K}` of vectors fixed by the inertia subgroup. -/
def inertiaInvariants : Submodule A M :=
  Representation.invariants (ρ.toRepresentation.comp (inertiaSubgroup K).subtype)

variable {ρ} in
/-- A vector lies in `ρ.inertiaInvariants` exactly when inertia fixes it. -/
@[simp]
theorem mem_inertiaInvariants_iff {x : M} :
    x ∈ ρ.inertiaInvariants ↔ ∀ τ ∈ inertiaSubgroup K, ρ τ x = x := by
  rw [inertiaInvariants, Representation.mem_invariants]
  exact ⟨fun h τ hτ ↦ h ⟨τ, hτ⟩, fun h τ ↦ h τ τ.2⟩

/-- The whole Galois group preserves the inertia invariants, as inertia is normal. -/
theorem apply_mem_inertiaInvariants (g : Field.absoluteGaloisGroup K) {x : M}
    (hx : x ∈ ρ.inertiaInvariants) : ρ g x ∈ ρ.inertiaInvariants := by
  rw [mem_inertiaInvariants_iff] at hx ⊢
  intro τ hτ
  have h : τ * g = g * (g⁻¹ * τ * g) := by group
  rw [← mul_apply_eq_comp, ← map_mul, h, map_mul, mul_apply_eq_comp,
    hx _ (by simpa using (inertiaSubgroup_normal K).conj_mem τ hτ g⁻¹)]

/-- The continuous representation of `G_K` on the inertia invariants `M^{I_K}`. -/
def inertiaInvariantsRep :
    ContinuousRep (Field.absoluteGaloisGroup K) A ρ.inertiaInvariants :=
  ρ.subrepresentation ρ.inertiaInvariants fun g _ ↦ ρ.apply_mem_inertiaInvariants g

@[simp]
theorem coe_inertiaInvariantsRep_apply (g : Field.absoluteGaloisGroup K)
    (x : ρ.inertiaInvariants) : (ρ.inertiaInvariantsRep g x : M) = ρ g x :=
  ρ.coe_subrepresentation_apply _ _ g x

/-- The representation on the inertia invariants is unramified. -/
theorem isUnramified_inertiaInvariantsRep : ρ.inertiaInvariantsRep.IsUnramified :=
  isUnramified_iff.2 fun τ hτ ↦ LinearMap.ext fun x ↦ Subtype.ext <|
    (ρ.coe_inertiaInvariantsRep_apply τ x).trans (mem_inertiaInvariants_iff.1 x.2 τ hτ)

variable {ρ}

/-- A representation is unramified exactly when every vector is fixed by inertia. -/
theorem inertiaInvariants_eq_top_iff : ρ.inertiaInvariants = ⊤ ↔ ρ.IsUnramified := by
  simp only [Submodule.eq_top_iff', mem_inertiaInvariants_iff, isUnramified_iff,
    LinearMap.ext_iff, one_apply_eq_self]
  exact ⟨fun h τ hτ x ↦ h x τ hτ, fun h x τ hτ ↦ h τ hτ x⟩

/-- A morphism of representations sends inertia invariants to inertia invariants. -/
theorem Hom.apply_mem_inertiaInvariants (f : Hom ρ σ) {x : M} (hx : x ∈ ρ.inertiaInvariants) :
    f x ∈ σ.inertiaInvariants := by
  rw [mem_inertiaInvariants_iff] at hx ⊢
  intro τ hτ
  rw [← f.isIntertwining, hx τ hτ]

/-- An isomorphism of representations identifies their inertia invariants. -/
theorem Iso.apply_mem_inertiaInvariants_iff (e : Iso ρ σ) {x : M} :
    e x ∈ σ.inertiaInvariants ↔ x ∈ ρ.inertiaInvariants := by
  simp only [mem_inertiaInvariants_iff, ← e.isIntertwining, EmbeddingLike.apply_eq_iff_eq]

/-- An unramified twist does not change the inertia invariants. -/
theorem inertiaInvariants_twist [TopologicalSpace A] [ContinuousSMul A M]
    {χ : Field.absoluteGaloisGroup K →ₜ* Aˣ} (hχ : ∀ τ ∈ inertiaSubgroup K, χ τ = 1) :
    (ρ.twist χ).inertiaInvariants = ρ.inertiaInvariants := by
  ext x
  simp only [mem_inertiaInvariants_iff, twist_apply]
  exact forall₂_congr fun τ hτ ↦ by rw [hχ τ hτ, Units.val_one, one_smul]

end InertiaInvariants

variable {k V V' V'' : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [TopologicalSpace V] [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
  [TopologicalSpace V'] [AddCommGroup V''] [Module k V''] [FiniteDimensional k V'']
  [TopologicalSpace V'']
  {ρ : ContinuousRep (Field.absoluteGaloisGroup K) k V}
  {ρ' : ContinuousRep (Field.absoluteGaloisGroup K) k V'}
  {ρ'' : ContinuousRep (Field.absoluteGaloisGroup K) k V''}

variable (ρ) in
/-- **The local Euler factor** `L(ρ, X) = det(1 - X ρ(F) | V^{I_K})` of a continuous
representation of `G_K`, for a geometric Frobenius lift `F`: the reverse of the geometric
Frobenius polynomial of the representation on the inertia invariants. -/
def localEulerFactor : k[X] :=
  ρ.inertiaInvariantsRep.frobCharpolyGeom.reverse

variable (ρ) in
/-- The definition of the local Euler factor. -/
theorem localEulerFactor_def :
    ρ.localEulerFactor = ρ.inertiaInvariantsRep.frobCharpolyGeom.reverse :=
  (rfl)

/-- **Independence of the Frobenius lift.** For every arithmetic Frobenius lift `Φ`, the local
Euler factor is `det(1 - X ρ(Φ⁻¹) | V^{I_K})`, the reverse of the characteristic polynomial of
`ρ(Φ⁻¹)` on the inertia invariants. -/
theorem localEulerFactor_eq_reverse_charpoly {Φ : Field.absoluteGaloisGroup K}
    (hΦ : IsArithFrobeniusLift K Φ) :
    ρ.localEulerFactor = (ρ.inertiaInvariantsRep Φ⁻¹).charpoly.reverse := by
  rw [localEulerFactor_def, frobCharpolyGeom_eq_charpoly ρ.isUnramified_inertiaInvariantsRep hΦ]

/-- The local Euler factor has constant term `1`. -/
@[simp]
theorem coeff_zero_localEulerFactor : ρ.localEulerFactor.coeff 0 = 1 := by
  rw [localEulerFactor_def, coeff_zero_reverse, frobCharpolyGeom_monic]

/-- The local Euler factor is nonzero. -/
theorem localEulerFactor_ne_zero : ρ.localEulerFactor ≠ 0 := fun h ↦ by
  simpa [h] using ρ.coeff_zero_localEulerFactor

/-- The degree of the local Euler factor is the dimension of the inertia invariants. -/
theorem natDegree_localEulerFactor :
    ρ.localEulerFactor.natDegree = Module.finrank k ρ.inertiaInvariants := by
  have h : IsUnit (LinearMap.det (ρ.inertiaInvariantsRep (arithFrobLift K)⁻¹)) := by
    refine IsUnit.of_mul_eq_one (LinearMap.det (ρ.inertiaInvariantsRep (arithFrobLift K))) ?_
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  have h0 : ρ.inertiaInvariantsRep.frobCharpolyGeom.coeff 0 ≠ 0 := fun h' ↦ h.ne_zero <| by
    rw [LinearMap.det_eq_sign_charpoly_coeff, ← frobCharpolyGeom_def, h', mul_zero]
  rw [localEulerFactor_def, reverse_natDegree, natTrailingDegree_eq_zero.2 (.inr h0), Nat.sub_zero,
    natDegree_frobCharpolyGeom]

/-- **The unramified case.** The local Euler factor of an unramified representation is the reverse
`det(1 - X ρ(F))` of its geometric Frobenius polynomial. -/
theorem IsUnramified.localEulerFactor_eq (h : ρ.IsUnramified) :
    ρ.localEulerFactor = ρ.frobCharpolyGeom.reverse := by
  let e : ρ.inertiaInvariants ≃ₗ[k] V := LinearEquiv.ofTop _ (inertiaInvariants_eq_top_iff.2 h)
  rw [localEulerFactor_def, frobCharpolyGeom_def, frobCharpolyGeom_def, ← e.charpoly_conj]
  congr 2
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective v
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  exact ρ.coe_inertiaInvariantsRep_apply _ x

/-- **Isomorphic representations have the same local Euler factor.** -/
theorem Iso.localEulerFactor_eq (e : Iso ρ ρ') : ρ.localEulerFactor = ρ'.localEulerFactor := by
  let f : ρ.inertiaInvariants ≃ₗ[k] ρ'.inertiaInvariants :=
    e.toRepresentationEquiv.toLinearEquiv.ofSubmodules _ _ <| by
      ext y
      rw [Submodule.mem_map_equiv]
      rw [← e.apply_mem_inertiaInvariants_iff]
      exact iff_of_eq (congrArg (· ∈ _) (e.toRepresentationEquiv.toLinearEquiv.apply_symm_apply y))
  rw [localEulerFactor_def, localEulerFactor_def, frobCharpolyGeom_def, frobCharpolyGeom_def,
    ← f.charpoly_conj]
  congr 2
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨x, rfl⟩ := f.surjective v
  rw [LinearEquiv.conj_apply_apply, f.symm_apply_apply]
  refine Subtype.ext ?_
  rw [coe_inertiaInvariantsRep_apply]
  exact (congrArg e (ρ.coe_inertiaInvariantsRep_apply _ x)).trans (e.isIntertwining _ _)

/-- **Multiplicativity in exact sequences.** For an exact sequence `0 → V' → V → V'' → 0` of
representations such that every inertia invariant of `V''` lifts to one of `V`,
`L(V, X) = L(V', X) L(V'', X)`. -/
theorem localEulerFactor_eq_mul_of_exact (f : Hom ρ' ρ) (g : Hom ρ ρ'')
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : ∀ y ∈ ρ''.inertiaInvariants, ∃ x ∈ ρ.inertiaInvariants, g x = y) :
    ρ.localEulerFactor = ρ'.localEulerFactor * ρ''.localEulerFactor := by
  let i : ρ'.inertiaInvariants →ₗ[k] ρ.inertiaInvariants :=
    f.toLinearMap.restrict fun _ ↦ f.apply_mem_inertiaInvariants
  let π : ρ.inertiaInvariants →ₗ[k] ρ''.inertiaInvariants :=
    g.toLinearMap.restrict fun _ ↦ g.apply_mem_inertiaInvariants
  have hi (x) : (i x : V) = f x := rfl
  have hπ (x) : (π x : V'') = g x := rfl
  simp only [localEulerFactor_def, frobCharpolyGeom_def, ← reverse_mul_of_domain]
  congr 1
  refine LinearMap.charpoly_eq_mul_of_exact (i := i) (π := π)
    (fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h))) (fun y ↦ ?_) (fun x ↦ ?_)
    (LinearMap.ext fun x ↦ Subtype.ext ?_) (LinearMap.ext fun x ↦ Subtype.ext ?_)
  · obtain ⟨x, hx, hxy⟩ := hg y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := (hfg x).1 (congrArg Subtype.val h)
      refine ⟨⟨y, mem_inertiaInvariants_iff.2 fun τ hτ ↦ hf ?_⟩, Subtype.ext hy⟩
      rw [f.isIntertwining, hy, mem_inertiaInvariants_iff.1 x.2 τ hτ]
    · rintro ⟨y, rfl⟩
      exact Subtype.ext ((hfg _).2 ⟨y, rfl⟩)
  · simp only [LinearMap.comp_apply, coe_inertiaInvariantsRep_apply, hi, f.isIntertwining]
  · simp only [LinearMap.comp_apply, coe_inertiaInvariantsRep_apply, hπ, g.isIntertwining]

/-- **Multiplicativity when inertia has finite image of invertible order.** If inertia acts on `V`
through a finite set of operators whose cardinality is nonzero in `k`, for instance through a
finite quotient in characteristic zero, then the local Euler factor is multiplicative in every
exact sequence `0 → V' → V → V'' → 0`: averaging lifts inertia invariants. -/
theorem localEulerFactor_eq_mul_of_exact_of_finite (f : Hom ρ' ρ) (g : Hom ρ ρ'')
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hfin : (ρ '' (inertiaSubgroup K : Set (Field.absoluteGaloisGroup K))).Finite)
    (hcard : ((ρ '' (inertiaSubgroup K : Set (Field.absoluteGaloisGroup K))).ncard : k) ≠ 0) :
    ρ.localEulerFactor = ρ'.localEulerFactor * ρ''.localEulerFactor := by
  refine localEulerFactor_eq_mul_of_exact f g hf hfg fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hg y
  let S : Finset (Module.End k V) := hfin.toFinset
  have hS {T : Module.End k V} : T ∈ S ↔ ∃ τ ∈ inertiaSubgroup K, ρ τ = T := by simp [S]
  have hcard' : (S.card : k) ≠ 0 := by rwa [← Set.ncard_eq_toFinset_card _ hfin]
  refine ⟨(S.card : k)⁻¹ • ∑ T ∈ S, T x, mem_inertiaInvariants_iff.2 fun τ hτ ↦ ?_, ?_⟩
  · -- Left multiplication by `ρ τ` permutes the operators.
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_bij' (fun T _ ↦ ρ τ * T) (fun T _ ↦ ρ τ⁻¹ * T) (fun T hT ↦ ?_)
      (fun T hT ↦ ?_) (fun T _ ↦ ?_) (fun T _ ↦ ?_) fun T _ ↦ rfl
    · obtain ⟨υ, hυ, rfl⟩ := hS.1 hT
      exact hS.2 ⟨τ * υ, mul_mem hτ hυ, map_mul ρ τ υ⟩
    · obtain ⟨υ, hυ, rfl⟩ := hS.1 hT
      exact hS.2 ⟨τ⁻¹ * υ, mul_mem (inv_mem hτ) hυ, map_mul ρ τ⁻¹ υ⟩
    · rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  · have h : ∀ T ∈ S, g (T x) = g x := fun T hT ↦ by
      obtain ⟨υ, hυ, rfl⟩ := hS.1 hT
      rw [g.isIntertwining, mem_inertiaInvariants_iff.1 hy υ hυ]
    rw [map_smul, map_sum, Finset.sum_congr rfl h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, inv_mul_cancel₀ hcard', one_smul]

/-- **Direct sums.** `L(V ⊕ V', X) = L(V, X) L(V', X)`. -/
@[simp]
theorem localEulerFactor_prod :
    (ρ.prod ρ').localEulerFactor = ρ.localEulerFactor * ρ'.localEulerFactor := by
  let f : Hom ρ (ρ.prod ρ') := .ofContinuousLinearMap (.inl k V V') fun g x ↦ by simp
  let g : Hom (ρ.prod ρ') ρ' := .ofContinuousLinearMap (.snd k V V') fun g x ↦ by simp
  have hf (x : V) : f x = (x, 0) := Hom.ofContinuousLinearMap_apply _ _ x
  have hg (x : V × V') : g x = x.2 := Hom.ofContinuousLinearMap_apply _ _ x
  refine localEulerFactor_eq_mul_of_exact f g (fun x y h ↦ ?_) (fun x ↦ ?_)
    fun y hy ↦ ⟨(0, y), ?_, hg _⟩
  · simpa [hf] using h
  · simp only [hf, hg, Set.mem_range, Prod.ext_iff, exists_eq_left, eq_comm]
  · rw [mem_inertiaInvariants_iff] at hy ⊢
    intro τ hτ
    simp [hy τ hτ]

/-- If only the zero vector is fixed by inertia, then the local Euler factor is `1`. -/
theorem localEulerFactor_eq_one_of_inertiaInvariants_eq_bot (h : ρ.inertiaInvariants = ⊥) :
    ρ.localEulerFactor = 1 := by
  have hd : ρ.localEulerFactor.natDegree = 0 := by
    rw [natDegree_localEulerFactor, h, finrank_bot]
  rw [eq_C_of_natDegree_eq_zero hd, coeff_zero_localEulerFactor, map_one]

/-- The local Euler factor of the zero space is `1`. -/
theorem localEulerFactor_eq_one_of_subsingleton [Subsingleton V] : ρ.localEulerFactor = 1 := by
  exact localEulerFactor_eq_one_of_inertiaInvariants_eq_bot (Subsingleton.elim _ _)

/-- The local Euler factor of a trivial representation of dimension `d` is `(1 - X)^d`. -/
@[simp]
theorem localEulerFactor_trivial :
    (trivial (Field.absoluteGaloisGroup K) k V).localEulerFactor =
      (1 - X) ^ Module.finrank k V := by
  rw [(isUnramified_trivial K k V).localEulerFactor_eq, frobCharpolyGeom_trivial,
    reverse_X_sub_one_pow]

section Twist

variable [TopologicalSpace k]

/-- **Unramified twists.** If `χ` is unramified, then `L(V(χ), X) = L(V, χ(F) X)` for a geometric
Frobenius lift `F`, the inverse of an arithmetic lift `Φ`. -/
theorem localEulerFactor_twist [ContinuousSMul k V] {χ : Field.absoluteGaloisGroup K →ₜ* kˣ}
    (hχ : ∀ τ ∈ inertiaSubgroup K, χ τ = 1) {Φ : Field.absoluteGaloisGroup K}
    (hΦ : IsArithFrobeniusLift K Φ) :
    (ρ.twist χ).localEulerFactor = ρ.localEulerFactor.comp (C (χ Φ⁻¹ : k) * X) := by
  rw [localEulerFactor_eq_reverse_charpoly hΦ, localEulerFactor_eq_reverse_charpoly hΦ,
    ← LinearMap.reverse_charpoly_smul,
    ← (LinearEquiv.ofEq _ _ (ρ.inertiaInvariants_twist hχ)).charpoly_conj]
  congr 2
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.coe_ofEq_apply, coe_inertiaInvariantsRep_apply,
    twist_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, LinearMap.smul_apply,
    Submodule.coe_smul, coe_inertiaInvariantsRep_apply]

variable [ContinuousMul k]

/-- **Unramified characters.** If `χ` is unramified, then `L(χ, X) = 1 - χ(F) X` for a geometric
Frobenius lift `F`, the inverse of an arithmetic lift `Φ`. -/
theorem localEulerFactor_ofCharacter {χ : Field.absoluteGaloisGroup K →ₜ* kˣ}
    (hχ : ∀ τ ∈ inertiaSubgroup K, χ τ = 1) {Φ : Field.absoluteGaloisGroup K}
    (hΦ : IsArithFrobeniusLift K Φ) :
    (ofCharacter χ).localEulerFactor = 1 - C (χ Φ⁻¹ : k) * X := by
  rw [((isUnramified_ofCharacter_iff χ).2 hχ).localEulerFactor_eq,
    frobCharpolyGeom_eq_charpoly ((isUnramified_ofCharacter_iff χ).2 hχ) hΦ,
    charpoly_ofCharacter_apply]
  simpa using reverse_X_sub_C_pow (χ Φ⁻¹ : k) 1

/-- **Ramified characters** have local Euler factor `1`. -/
theorem localEulerFactor_ofCharacter_of_not_isUnramified
    {χ : Field.absoluteGaloisGroup K →ₜ* kˣ} (hχ : ¬ (ofCharacter χ).IsUnramified) :
    (ofCharacter χ).localEulerFactor = 1 := by
  refine localEulerFactor_eq_one_of_inertiaInvariants_eq_bot ?_
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ by_contra fun hx0 ↦ hχ ?_
  refine (isUnramified_ofCharacter_iff χ).2 fun τ hτ ↦ Units.ext ?_
  have h := mem_inertiaInvariants_iff.1 hx τ hτ
  rw [ofCharacter_apply] at h
  exact mul_right_cancel₀ hx0 (h.trans (one_mul x).symm)

end Twist

/-- **Extension of the coefficient field.** For a field extension `L / k`, the local Euler factor
of `L ⊗ V` is the image of that of `V`. -/
theorem localEulerFactor_baseChange [TopologicalSpace k] [IsModuleTopology k V] (L : Type*)
    [Field L] [TopologicalSpace L] [IsTopologicalSemiring L] [Algebra k L] [ContinuousSMul k L]
    [TopologicalSpace (L ⊗[k] V)] [IsModuleTopology L (L ⊗[k] V)] :
    (ρ.baseChange L).localEulerFactor = ρ.localEulerFactor.map (algebraMap k L) := by
  let r : Representation k (inertiaSubgroup K) V :=
    ρ.toRepresentation.comp (inertiaSubgroup K).subtype
  have hr : (Representation.baseChange L r).invariants = (ρ.baseChange L).inertiaInvariants := by
    rw [inertiaInvariants, toRepresentation_baseChange, Representation.baseChange_comp]
  let e : L ⊗[k] ρ.inertiaInvariants ≃ₗ[L] (ρ.baseChange L).inertiaInvariants :=
    r.invariantsBaseChangeEquivOfFree.trans (.ofEq _ _ hr)
  have he (x : L ⊗[k] ρ.inertiaInvariants) :
      (e x : L ⊗[k] V) = ρ.inertiaInvariants.subtype.lTensor L x :=
    r.coe_invariantsBaseChangeEquivOfFree x
  have : Module.Free L (ρ.baseChange L).inertiaInvariants := .of_equiv e
  have : Module.Finite L (ρ.baseChange L).inertiaInvariants := .equiv e
  have hconj : e.conj ((ρ.inertiaInvariantsRep (arithFrobLift K)⁻¹).baseChange L) =
      (ρ.baseChange L).inertiaInvariantsRep (arithFrobLift K)⁻¹ := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    refine Subtype.ext ?_
    rw [coe_inertiaInvariantsRep_apply, he, he, baseChange_apply]
    induction x using TensorProduct.inductionOn with
    | tmul a x => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [localEulerFactor_def, localEulerFactor_def, frobCharpolyGeom_def, frobCharpolyGeom_def,
    ← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange,
    reverse_map_of_isUnit_leadingCoeff (by simp [(LinearMap.charpoly_monic _).leadingCoeff])]

end TauCeti.ContinuousRep
