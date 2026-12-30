/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Unramified
public import TauCeti.NumberTheory.LocalField.Tame.Cohomology
public import TauCeti.RepresentationTheory.OfGL.UpperUnipotent

/-!
# The tangent line of the unipotent-inertia condition

Let `K` be a nonarchimedean local field with residue characteristic `ℓ`, let `k` be a commutative
ring in which `2` is a unit, and let `ρ : G_K → GL₂(k)` be trivial on wild inertia and send a tame
generator `τ` of inertia to a conjugate of `U = [[1, 1], [0, 1]]`. Let `M` be a discrete
`G_K`-module without `ℓ`-torsion, identified with the trace-zero adjoint `ad⁰ ρ` by an equivariant
additive isomorphism `ψ`. A continuous cocycle `c` with values in `M` gives the first-order lift
`(1 + ε c(τ)) ρ(τ)` of `ρ(τ)`. This file proves that the class of `c` is unramified exactly when
this lift still satisfies `(ρ(τ) - 1) ^ 2 = 0`, the condition defining
`TauCeti.Deformation.unipotentInertiaProblem` on the Iwasawa group. Thus the tangent
line `L_v` of this condition, read on `G_K`, is `H¹_ur(K, ad⁰ ρ)`. Under local Tate duality over a
finite extension of `ℚ_ℓ`, for `ad⁰ ρ` finite of order prime to `ℓ` and killed by `n ≠ 0`, the
annihilator of `L_v` in `H¹(K, Hom(ad⁰ ρ, μₙ))` is therefore the unramified subgroup, and under
any equivariant identification `M ≅ Hom(M, μₙ)` the line `L_v` is its own annihilator.

The proof that `L_v = H¹_ur` conjugates `ρ(τ)` to `U` and evaluates at the tame generator: a
cocycle that is trivial on wild inertia is determined on inertia by its value at `τ`
(`TauCeti.TameCohomology.mem_unramifiedH1_iff_evalCoinvariants_eq_zero`), and, since `2` is a unit,
the image of `Ad(U) - 1` on trace-zero matrices is the upper triangular ones, which are also the
trace-zero `Q` with `((1 + ε Q) U - 1) ^ 2 = 0`. This is the comparison with the full inertia group
in continuous cohomology left open by the discrete form in
`TauCeti.DualNumberLift.sub_one_sq_eq_zero_iff_resNatTrans_app_constDetEquivH1_eq_zero`.

## Main definitions

* `TauCeti.unipotentInertiaDualH1`: for any `ρ`, the group `L_v^⊥`, the annihilator in
  `H¹(K, Hom(M, μₙ))` of the cocycles whose first-order lifts have characteristic polynomial
  `(X - 1) ^ 2` on all of inertia.

## Main results

* `TauCeti.absoluteGaloisGroupRestrictEquiv_smul_eq_self_of_mem_ker`: the kernel of `ρ` acts
  trivially on `M ≅ ad⁰ ρ`.
* `TauCeti.mem_unramifiedH1_iff_apply_one_zero_eq_zero`: if `ρ(τ) = U`, a class is unramified
  exactly when the lower left entry of its cocycle at `τ` vanishes.
* `TauCeti.mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero`: `L_v = H¹_ur(K, ad⁰ ρ)`.
* `TauCeti.mem_unramifiedH1_iff_forall_charpoly_firstOrderMatrix_eq`: the same, with `L_v` given by
  the characteristic polynomials of all inertia elements.
* `TauCeti.explicitCoeff1_precomp_mem_unipotentInertiaDualH1`: `L_v^⊥` is functorial for the
  equivariant maps that preserve the condition on first-order lifts.
* `TauCeti.mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero_of_sub_one_sq_eq_zero`:
  the annihilator of `L_v` under local Tate duality is the unramified subgroup.
* `TauCeti.unipotentInertiaDualH1_eq_unramifiedH1`: the same for the group `L_v^⊥`.
* `TauCeti.firstOrderMatrix_sub_one_sq_eq_zero_iff_forall_dualityMap1_eq_zero`: under an
  equivariant bijection `M ≅ Hom(M, μₙ)`, the line `L_v` is its own annihilator.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemmas 3.1 and 3.2.
* J. S. Milne, *Arithmetic Duality Theorems*, second edition, Theorem I.2.6.
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti.ContCohomology
open scoped DualNumber ValuativeRel

namespace TauCeti

variable {k : Type*} [CommRing k]

section Tangent

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k} {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
  (hw : wildInertiaSubgroup K ≤ ρ.ker) (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
  (h2 : IsUnit (2 : k)) {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DiscreteTopology M] [ContinuousSMul (AbsoluteGaloisGroup K) M] in
include hψ in
/-- The kernel of `ρ` acts trivially on `M ≅ ad⁰ ρ`, for the action of `Gal(Kˢ/K)` read through
`TauCeti.absoluteGaloisGroupRestrictEquiv`. -/
theorem absoluteGaloisGroupRestrictEquiv_smul_eq_self_of_mem_ker
    {g : Field.absoluteGaloisGroup K} (hg : g ∈ ρ.ker) (m : M) :
    absoluteGaloisGroupRestrictEquiv K g • m = m :=
  -- `hψ` is equivariance for this action of `Field.absoluteGaloisGroup K` by definition.
  let : SMul (Field.absoluteGaloisGroup K) M := .comp M (absoluteGaloisGroupRestrictEquiv K)
  smul_eq_self_of_mem_ker_of_adZeroRepresentation ψ.injective hψ hg m

include hψ hw hM h2 hτ

/-- **Unramified classes of `ad⁰ ρ` at a transvection.** If `ρ` is trivial on wild inertia and
sends a tame generator `τ` to `U = [[1, 1], [0, 1]]`, `2` is a unit in `k`, and `M ≅ ad⁰ ρ` has no
residue characteristic torsion, then the class of a cocycle `c` is unramified exactly when the
lower left entry of `c(τ)` vanishes. -/
theorem mem_unramifiedH1_iff_apply_one_zero_eq_zero (hρτ : ρ τ = upperRightHom 1)
    (c : Z1 (AbsoluteGaloisGroup K) M) :
    (c : H1 (AbsoluteGaloisGroup K) M) ∈ unramifiedH1 K M ↔
      (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K))) :
          Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
  rw [TameCohomology.mem_unramifiedH1_iff_evalCoinvariants_eq_zero
      (fun _ hg ↦ absoluteGaloisGroupRestrictEquiv_smul_eq_self_of_mem_ker hψ (hw hg)) hM τ hτ,
    H1.evalCoinvariants_mk_eq_zero_iff,
    ← mem_range_adZeroRepresentation_sub_one_iff_of_upperRightHom ρ hρτ h2]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨ψ m, by rw [← hm, map_sub, hψ, LinearMap.sub_apply, one_apply_eq_self]⟩
  · rintro ⟨X, hX⟩
    refine ⟨ψ.symm X, ψ.injective ?_⟩
    rw [map_sub, hψ, ψ.apply_symm_apply, ← hX, LinearMap.sub_apply, one_apply_eq_self]

/-- **The tangent line of the unipotent-inertia condition is the unramified line** (`L_v =
H¹_ur(K, ad⁰ ρ)`). If `ρ` is trivial on wild inertia and sends a tame generator `τ` to a conjugate
of `U = [[1, 1], [0, 1]]`, `2` is a unit in `k`, and `M ≅ ad⁰ ρ` has no residue characteristic
torsion, then the class of a cocycle `c` is unramified exactly when the first-order lift
`(1 + ε c(τ)) ρ(τ)` of `ρ(τ)` still satisfies the condition `(ρ(τ) - 1) ^ 2 = 0`. -/
theorem mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero
    (hρτ : IsConj (ρ τ) (upperRightHom 1)) (c : Z1 (AbsoluteGaloisGroup K) M) :
    (c : H1 (AbsoluteGaloisGroup K) M) ∈ unramifiedH1 K M ↔
      ((firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
          Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 := by
  -- Replace `ρ` by its conjugate by `P`, which sends `τ` to `U`.
  obtain ⟨P, hP⟩ := isConj_iff.1 hρτ
  have hw' : wildInertiaSubgroup K ≤
      ((MulAut.conj P : GL (Fin 2) k →* GL (Fin 2) k).comp ρ).ker := by
    rwa [MonoidHom.ker_comp_of_injective _ _ (MulAut.conj P).injective]
  let ψ' := ψ.trans (adZeroConjEquiv ρ P).toLinearEquiv.toAddEquiv
  have hψ' (m : M) : ψ' m = adZeroConjEquiv ρ P (ψ m) := by simp [ψ', -adZeroConjEquiv_apply]
  have htr (X : LinearMap.ker (traceLinearMap (Fin 2) k k)) :
      trace (X : Matrix (Fin 2) (Fin 2) k) = 0 := by
    rw [← traceLinearMap_apply (Fin 2) k k, LinearMap.mem_ker.1 X.property]
  rw [mem_unramifiedH1_iff_apply_one_zero_eq_zero (ψ := ψ')
    (fun σ m ↦ by rw [hψ', hψ', hψ, adZeroConjEquiv_adZeroRepresentation]) hw' hM h2 hτ hP, hψ',
    adZeroConjEquiv_apply, coe_adZeroConjMap_apply, RingHom.coe_id, Matrix.map_id]
  -- The condition on the first-order lift is invariant under conjugation by `P` as well.
  rw [← firstOrderMatrix_conj_sub_one_sq_eq_zero_iff P, MulAut.conj_apply, hP,
    firstOrderMatrix_upperRightHom_sub_one_sq_eq_zero_iff, trace_innerAut]
  simp only [htr, and_true]

open Polynomial in
/-- **The tangent line of the unipotent-inertia condition, without a choice of tame generator.** If
`ρ` is trivial on wild inertia, sends a tame generator `τ` to a conjugate of `U = [[1, 1], [0, 1]]`
and has characteristic polynomial `(X - 1) ^ 2` on inertia, `2` is a unit in `k`, and `M ≅ ad⁰ ρ`
has no residue characteristic torsion, then the class of a cocycle `c` is unramified exactly when
the first-order lift `(1 + ε c) ρ` has characteristic polynomial `(X - 1) ^ 2` on inertia. -/
theorem mem_unramifiedH1_iff_forall_charpoly_firstOrderMatrix_eq
    (hρτ : IsConj (ρ τ) (upperRightHom 1))
    (hchar : ∀ σ ∈ inertiaSubgroup K, (ρ σ : Matrix (Fin 2) (Fin 2) k).charpoly = (X - 1) ^ 2)
    (c : Z1 (AbsoluteGaloisGroup K) M) :
    (c : H1 (AbsoluteGaloisGroup K) M) ∈ unramifiedH1 K M ↔
      ∀ σ ∈ inertiaSubgroup K, (firstOrderMatrix (ρ σ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K σ))) : Matrix (Fin 2) (Fin 2) k[ε]).charpoly =
          (X - 1) ^ 2 := by
  refine ⟨fun hur σ hσ ↦ ?_, fun hlift ↦ ?_⟩
  · -- On inertia `c` is the coboundary of some `m`, so the lift is `ρ` conjugated by `1 + ε ψ m`.
    rw [mem_unramifiedH1_iff, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hur
    obtain ⟨m, hm⟩ := hur
    have hcm : ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K σ)) =
        adZeroRepresentation ρ σ (ψ m) - ψ m := by
      rw [← hψ, ← map_sub]
      simpa [cocyclesMap1_apply] using congrArg ψ (hm ⟨_,
        absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.2 hσ⟩).symm
    have hval : (ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K σ)) :
        Matrix (Fin 2) (Fin 2) k) = GeneralLinearGroup.innerAut (ρ σ) (ψ m) - ψ m := by
      simp [hcm, adRepresentation_apply, GeneralLinearGroup.innerAut_apply]
    rw [hval, charpoly_firstOrderMatrix_innerAut_sub, hchar σ hσ]
    simp
  · -- At the tame generator, the characteristic polynomial gives `(ρ(τ) - 1) ^ 2 = 0`.
    refine (mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hψ hw hM h2 hτ hρτ c).2 ?_
    simpa only [hlift τ τ.property, map_pow, map_sub, aeval_X, map_one] using
      aeval_self_charpoly (firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
          Matrix (Fin 2) (Fin 2) k[ε])

end Tangent

section Annihilator

open Polynomial

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (n : ℕ) (ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [actM : DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  [Finite M] (ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k))

/-- **The annihilator `L_v^⊥` of the unipotent-inertia tangent space.** Let `M` be a finite discrete
`G_K`-module identified with `ad⁰ ρ` by `ψ`. This is the group of the classes of
`H¹(K, Hom(M, μₙ))` that pair to zero, under the cup product into `H²(K, μₙ)`, with every cocycle
`c` whose first-order lift `(1 + ε c) ρ` has characteristic polynomial `(X - 1) ^ 2` at every
inertia element. -/
noncomputable def unipotentInertiaDualH1 : AddSubgroup (H1 (AbsoluteGaloisGroup K)
    (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) :=
  ⨅ (c : Z1 (AbsoluteGaloisGroup K) M)
    (_ : ∀ σ ∈ inertiaSubgroup K, (firstOrderMatrix (ρ σ) (ψ ((c : AbsoluteGaloisGroup K → M)
      (absoluteGaloisGroupRestrictEquiv K σ))) : Matrix (Fin 2) (Fin 2) k[ε]).charpoly =
        (X - 1) ^ 2),
    (dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) c).ker

variable {n ρ ψ} in
/-- A class lies in `L_v^⊥` exactly when it pairs to zero with every cocycle whose first-order lift
has characteristic polynomial `(X - 1) ^ 2` on inertia. -/
@[simp]
theorem mem_unipotentInertiaDualH1_iff {y : H1 (AbsoluteGaloisGroup K)
    (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))} :
    y ∈ unipotentInertiaDualH1 n ρ ψ ↔ ∀ c : Z1 (AbsoluteGaloisGroup K) M,
      (∀ σ ∈ inertiaSubgroup K, (firstOrderMatrix (ρ σ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K σ))) : Matrix (Fin 2) (Fin 2) k[ε]).charpoly =
          (X - 1) ^ 2) →
        dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) c y = 0 := by
  simp only [unipotentInertiaDualH1, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

variable {n ρ ψ} in
/-- **Functoriality of `L_v^⊥`.** Let `A : M → M'` be an equivariant map from `M ≅ ad⁰ ρ` to
`M' ≅ ad⁰ ρ'` that preserves the condition on first-order lifts: if `(1 + ε X) ρ(σ)` has
characteristic polynomial `(X - 1) ^ 2`, for `σ` in inertia and `X` the matrix of `m`, then so does
`(1 + ε X') ρ'(σ)`, for `X'` the matrix of `A m`. Then precomposition with `A` maps the annihilator
in `H¹(K, Hom(M', μₙ))` to the annihilator in `H¹(K, Hom(M, μₙ))`. -/
theorem explicitCoeff1_precomp_mem_unipotentInertiaDualH1
    {ρ' : Field.absoluteGaloisGroup K →* GL (Fin 2) k} {M' : Type} [AddCommGroup M']
    [TopologicalSpace M'] [DiscreteTopology M']
    [actM' : DistribMulAction (AbsoluteGaloisGroup K) M']
    [ContinuousSMul (AbsoluteGaloisGroup K) M'] [Finite M']
    {ψ' : M' ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)} (A : M →+[AbsoluteGaloisGroup K] M')
    (hA : ∀ σ ∈ inertiaSubgroup K, ∀ m,
      (firstOrderMatrix (ρ σ) (ψ m) : Matrix (Fin 2) (Fin 2) k[ε]).charpoly = (X - 1) ^ 2 →
        (firstOrderMatrix (ρ' σ) (ψ' (A m)) : Matrix (Fin 2) (Fin 2) k[ε]).charpoly = (X - 1) ^ 2)
    {y : H1 (AbsoluteGaloisGroup K) (InternalHom (AbsoluteGaloisGroup K) M' (KummerCoeff K n))}
    (hy : y ∈ unipotentInertiaDualH1 n ρ' ψ') :
    explicitCoeff1 (AbsoluteGaloisGroup K) _ (InternalHom.precomp (AbsoluteGaloisGroup K) A)
      continuous_of_discreteTopology y ∈ unipotentInertiaDualH1 n ρ ψ := by
  refine mem_unipotentInertiaDualH1_iff.2 fun c hc ↦ ?_
  -- The image of the class of `c` under `A` is the class of the cocycle `A ∘ c`.
  obtain ⟨c', hc', hval⟩ : ∃ c' : Z1 (AbsoluteGaloisGroup K) M',
      explicitCoeff1 (AbsoluteGaloisGroup K) M A continuous_of_discreteTopology c = c' ∧
        ∀ g, (c' : AbsoluteGaloisGroup K → M') g = A ((c : AbsoluteGaloisGroup K → M) g) :=
    ⟨_, explicitCoeff1_mk .., cocyclesMap1_apply _ _ _ _ _ _ _ _ c⟩
  rw [← dualityMap1_explicitCoeff1, hc']
  refine mem_unipotentInertiaDualH1_iff.1 hy c' fun σ hσ ↦ ?_
  rw [hval]
  exact hA σ hσ _ (hc σ hσ)

end Annihilator

section Duality

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k} (ℓ : ℕ) [Fact ℓ.Prime]
  [FinitePadicExtension K ℓ] {n : ℕ} [NeZero n] {M : Type}
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  [Finite M] {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}

omit [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M] [Finite M] in
/-- A module of order prime to `ℓ` has no residue characteristic torsion, since multiplication by
`ℓ` is then bijective. -/
private theorem eq_zero_of_ringChar_nsmul_eq_zero (hℓM : ¬ ℓ ∣ Nat.card M) (m : M)
    (hm : ringChar 𝓀[K] • m = 0) : m = 0 := by
  have := charP_residueField K ℓ
  rw [ringChar.eq 𝓀[K] ℓ, ← nsmul_zero ℓ] at hm
  exact (Nat.Coprime.nsmul_right_bijective
    ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.2 hℓM).symm).injective hm

/-- **The annihilator of the tangent line.** Over a finite extension `K` of `ℚ_ℓ`, let `ρ` be
trivial on wild inertia and send a tame generator `τ` to a conjugate of `U = [[1, 1], [0, 1]]`, let
`2` be a unit in `k`, and let `M ≅ ad⁰ ρ` be finite of order prime to `ℓ` and killed by `n ≠ 0`. A
class in `H¹(K, Hom(M, μₙ))` is unramified exactly when it pairs to zero under local Tate duality
with every class whose first-order lift at `τ` satisfies `(ρ(τ) - 1) ^ 2 = 0`. -/
theorem mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero_of_sub_one_sq_eq_zero
    (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
      ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
    (hw : wildInertiaSubgroup K ≤ ρ.ker) (h2 : IsUnit (2 : k)) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (hρτ : IsConj (ρ τ) (upperRightHom 1)) (hℓM : ¬ ℓ ∣ Nat.card M) (hnM : ∀ m : M, n • m = 0)
    (y : H1 (AbsoluteGaloisGroup K) (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) :
    y ∈ unramifiedH1 K (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)) ↔
      ∀ c : Z1 (AbsoluteGaloisGroup K) M,
        ((firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
          (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
            Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 →
          dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) c y = 0 := by
  have hM := eq_zero_of_ringChar_nsmul_eq_zero (K := K) ℓ hℓM
  rw [ClassFieldTheory.mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero ℓ hℓM hnM]
  refine ⟨fun h c hc ↦ h _
    ((mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hψ hw hM h2 hτ hρτ c).2 hc),
    fun h x hx ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H c => exact h c ((mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hψ hw hM h2 hτ
      hρτ c).1 hx)

/-- **`L_v^⊥` is the unramified subgroup.** Over a finite extension `K` of `ℚ_ℓ`, let `ρ` be trivial
on wild inertia, send a tame generator `τ` to a conjugate of `U = [[1, 1], [0, 1]]` and have
characteristic polynomial `(X - 1) ^ 2` on inertia, let `2` be a unit in `k`, and let `M ≅ ad⁰ ρ` be
finite of order prime to `ℓ` and killed by `n ≠ 0`. The annihilator of the unipotent-inertia tangent
space, defined by the characteristic polynomials of all inertia elements, is
`H¹_ur(K, Hom(M, μₙ))`. -/
theorem unipotentInertiaDualH1_eq_unramifiedH1
    (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
      ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
    (hw : wildInertiaSubgroup K ≤ ρ.ker) (h2 : IsUnit (2 : k)) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (hρτ : IsConj (ρ τ) (upperRightHom 1))
    (hchar : ∀ σ ∈ inertiaSubgroup K,
      (ρ σ : Matrix (Fin 2) (Fin 2) k).charpoly = (Polynomial.X - 1) ^ 2)
    (hℓM : ¬ ℓ ∣ Nat.card M) (hnM : ∀ m : M, n • m = 0) :
    unipotentInertiaDualH1 n ρ ψ =
      unramifiedH1 K (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)) := by
  have hM := eq_zero_of_ringChar_nsmul_eq_zero (K := K) ℓ hℓM
  ext y
  rw [mem_unipotentInertiaDualH1_iff,
    mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero_of_sub_one_sq_eq_zero ℓ hψ hw h2 hτ
      hρτ hℓM hnM]
  -- Both conditions on a cocycle say that its class is unramified.
  refine forall_congr' fun c ↦ ?_
  rw [← mem_unramifiedH1_iff_forall_charpoly_firstOrderMatrix_eq hψ hw hM h2 hτ hρτ hchar,
    mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hψ hw hM h2 hτ hρτ]

/-- **The tangent line is its own annihilator** under a Kummer self-duality of `ad⁰ ρ`. Over a
finite extension `K` of `ℚ_ℓ`, let `ρ` be trivial on wild inertia and send a tame generator `τ` to a
conjugate of `U = [[1, 1], [0, 1]]`, let `2` be a unit in `k`, and let `M ≅ ad⁰ ρ` be finite of
order prime to `ℓ` and killed by `n ≠ 0`. For an equivariant bijection `d : M → Hom(M, μₙ)`, a
cocycle `c` lies in the tangent line `L_v`, that is the first-order lift `(1 + ε c(τ)) ρ(τ)`
satisfies `(ρ(τ) - 1) ^ 2 = 0`, exactly when its image under `d` pairs to zero under local Tate
duality with every cocycle in `L_v`. -/
theorem firstOrderMatrix_sub_one_sq_eq_zero_iff_forall_dualityMap1_eq_zero
    (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
      ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
    (hw : wildInertiaSubgroup K ≤ ρ.ker) (h2 : IsUnit (2 : k)) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (hρτ : IsConj (ρ τ) (upperRightHom 1)) (hℓM : ¬ ℓ ∣ Nat.card M) (hnM : ∀ m : M, n • m = 0)
    (d : M →+[AbsoluteGaloisGroup K] InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))
    (hd : Function.Bijective d) (c : Z1 (AbsoluteGaloisGroup K) M) :
    ((firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
          Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 ↔
      ∀ c' : Z1 (AbsoluteGaloisGroup K) M,
        ((firstOrderMatrix (ρ τ) (ψ ((c' : AbsoluteGaloisGroup K → M)
          (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
            Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 →
          dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) c'
            (explicitCoeff1 (AbsoluteGaloisGroup K) M d continuous_of_discreteTopology c) = 0 := by
  rw [← mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hψ hw
      (eq_zero_of_ringChar_nsmul_eq_zero (K := K) ℓ hℓM) h2 hτ hρτ c,
    ← d.explicitCoeff1_mem_unramifiedH1_iff hd,
    mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero_of_sub_one_sq_eq_zero ℓ hψ hw h2 hτ
      hρτ hℓM hnM]

end Duality

end TauCeti
