/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.AdZeroDual
public import TauCeti.NumberTheory.GaloisRepresentation.Protected.Tangent
import Mathlib.Algebra.Algebra.ZMod
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem

/-!
# Local duality at a protected place

Let `K` be a nonarchimedean local field of residue characteristic `ℓ` (a finite extension of `ℚ_ℓ`
where exact annihilation and the Euler characteristic formula are used), let `k` be a finite field
of characteristic `p ≠ ℓ` in which `2 ≠ 0`, and let `ρ : G_K → GL₂(k)` be locally constant and
protected, that is, with nontrivial unipotent inertia image. Let `M` be a discrete `G_K`-module
identified with the trace-zero adjoint `ad⁰ ρ` by an equivariant additive isomorphism `ψ`, and let
`L_v ⊆ H¹(K, M)` be the tangent line of the unipotent-inertia condition: the classes of the cocycles
`c` whose first-order lift `(1 + ε c(τ)) ρ(τ)` still satisfies `(ρ(τ) - 1) ^ 2 = 0`, for a tame
generator `τ` of inertia.

Local Tate duality pairs `H¹(K, M)` with `H¹(K, Hom(M, μ_p))`, and the annihilator `L_v^⊥` of
`L_v` is the unramified subgroup `H¹_ur(K, Hom(M, μ_p))`, without assuming that `K` contains the
`p`-th roots of unity. This is the protected case of
`TauCeti.mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero_of_sub_one_sq_eq_zero`.

For a continuous homomorphism `φ : G_K → G` to a topological group `G` (for instance a global
Galois group) and a `G`-module playing the role of `M(1)`, a class of `H¹(G, M(1))` satisfies the
dual condition `L_v^⊥` along `φ` exactly when it vanishes on the image `φ(I_K)` of inertia
(`MonoidHom.IsProtectedAt.explicitRes1_map_eq_zero_iff_forall_dualityMap1_eq_zero`).

When `K` contains the `p`-th roots of unity, `M` is isomorphic to its Kummer dual
`Hom(M, μ_p) = M^∨(1)`, through the trace form (`TauCeti.adZeroKummerDual`). This file proves:

* under any such identification the line `L_v` is its own annihilator for local Tate duality.
  Since `L_v = H¹_ur(K, M)` and an equivariant isomorphism preserves unramified classes, this is
  the exact annihilation of the unramified subgroups under local Tate duality. It is the protected
  case of `TauCeti.firstOrderMatrix_sub_one_sq_eq_zero_iff_forall_dualityMap1_eq_zero`.
* the local cohomology of `M` has `#H⁰(K, M) = #H²(K, M) = #k` and `#H¹(K, M) = (#k) ^ 2`, that is
  `h⁰ = h² = 1` and `h¹ = 2` over `k`. The invariants are counted in
  `MonoidHom.IsProtectedAt.natCard_H0_eq_natCard_of_hasEnoughRootsOfUnity`; local duality and the
  self-duality of `M` give `#H²(K, M) = #H⁰(K, Hom(M, μ_p)) = #H⁰(K, M)`, and Tate's local Euler
  characteristic formula gives `#H¹ = #H⁰ · #H²`.

## Main definitions

* `TauCeti.unipotentInertiaDualH1`: the group `L_v^⊥`, the annihilator in `H¹(K, Hom(M, μ_p))` of
  the cocycles whose first-order lifts have characteristic polynomial `(X - 1) ^ 2` on all of
  inertia.

## Main results

* `MonoidHom.IsProtectedAt.unipotentInertiaDualH1_eq_unramifiedH1`:
  `L_v^⊥ = H¹_ur(K, Hom(M, μ_p))`.
* `MonoidHom.IsProtectedAt.mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero`:
  the same, with `L_v` tested at a tame generator.
* `TauCeti.explicitCoeff1_precomp_mem_unipotentInertiaDualH1`: `L_v^⊥` is functorial for the
  equivariant maps that preserve the condition on first-order lifts.
* `MonoidHom.IsProtectedAt.explicitRes1_map_eq_zero_iff_forall_dualityMap1_eq_zero`: the dual
  condition `L_v^⊥` along `φ : G_K → G` is vanishing on `φ(I_K)`.
* `MonoidHom.IsProtectedAt.firstOrderMatrix_sub_one_sq_eq_zero_iff_forall_dualityMap1_eq_zero`:
  `L_v` is its own annihilator under `M ≅ Hom(M, μ_p)`.
* `MonoidHom.IsProtectedAt.natCard_H2_eq_natCard_of_hasEnoughRootsOfUnity` and
  `MonoidHom.IsProtectedAt.natCard_H1_eq_natCard_sq_of_hasEnoughRootsOfUnity`: the sizes of `H²`
  and `H¹`; the size of `H⁰` is
  `MonoidHom.IsProtectedAt.natCard_H0_eq_natCard_of_hasEnoughRootsOfUnity`.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemmas 3.1 and 3.2.
* J. S. Milne, *Arithmetic Duality Theorems*, second edition, Theorems I.2.6 and I.2.8.
-/

public section

open Matrix Matrix.GeneralLinearGroup Polynomial TauCeti TauCeti.ContCohomology
open scoped DualNumber ValuativeRel

namespace TauCeti

section Annihilator

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) {k : Type*} [Field k] (ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  [Finite M] (ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k))

/-- **The annihilator `L_v^⊥` of the unipotent-inertia tangent space.** Let `M` be a finite discrete
`G_K`-module identified with `ad⁰ ρ` by `ψ`. This is the group of the classes of
`H¹(K, Hom(M, μ_p))` that pair to zero, under the cup product into `H²(K, μ_p)`, with every cocycle
`c` whose first-order lift `(1 + ε c) ρ` has characteristic polynomial `(X - 1) ^ 2` at every
inertia element. -/
noncomputable def unipotentInertiaDualH1 : AddSubgroup (H1 (AbsoluteGaloisGroup K)
    (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K p))) :=
  ⨅ (c : Z1 (AbsoluteGaloisGroup K) M)
    (_ : ∀ σ ∈ inertiaSubgroup K, (firstOrderMatrix (ρ σ) (ψ ((c : AbsoluteGaloisGroup K → M)
      (absoluteGaloisGroupRestrictEquiv K σ))) : Matrix (Fin 2) (Fin 2) k[ε]).charpoly =
        (X - 1) ^ 2),
    (dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K p) c).ker

variable {p ρ ψ} in
/-- A class lies in `L_v^⊥` exactly when it pairs to zero with every cocycle whose first-order lift
has characteristic polynomial `(X - 1) ^ 2` on inertia. -/
@[simp]
theorem mem_unipotentInertiaDualH1_iff {y : H1 (AbsoluteGaloisGroup K)
    (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K p))} :
    y ∈ unipotentInertiaDualH1 p ρ ψ ↔ ∀ c : Z1 (AbsoluteGaloisGroup K) M,
      (∀ σ ∈ inertiaSubgroup K, (firstOrderMatrix (ρ σ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K σ))) : Matrix (Fin 2) (Fin 2) k[ε]).charpoly =
          (X - 1) ^ 2) →
        dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K p) c y = 0 := by
  simp only [unipotentInertiaDualH1, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

variable {p ρ ψ} in
/-- **Functoriality of `L_v^⊥`.** Let `A : M → M'` be an equivariant map from `M ≅ ad⁰ ρ` to
`M' ≅ ad⁰ ρ'` that preserves the condition on first-order lifts: if `(1 + ε X) ρ(σ)` has
characteristic polynomial `(X - 1) ^ 2`, for `σ` in inertia and `X` the matrix of `m`, then so does
`(1 + ε X') ρ'(σ)`, for `X'` the matrix of `A m`. Then precomposition with `A` maps the annihilator
in `H¹(K, Hom(M', μ_p))` to the annihilator in `H¹(K, Hom(M, μ_p))`. -/
theorem explicitCoeff1_precomp_mem_unipotentInertiaDualH1
    {ρ' : Field.absoluteGaloisGroup K →* GL (Fin 2) k} {M' : Type} [AddCommGroup M']
    [TopologicalSpace M'] [DiscreteTopology M'] [DistribMulAction (AbsoluteGaloisGroup K) M']
    [ContinuousSMul (AbsoluteGaloisGroup K) M'] [Finite M']
    {ψ' : M' ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)} (A : M →+[AbsoluteGaloisGroup K] M')
    (hA : ∀ σ ∈ inertiaSubgroup K, ∀ m,
      (firstOrderMatrix (ρ σ) (ψ m) : Matrix (Fin 2) (Fin 2) k[ε]).charpoly = (X - 1) ^ 2 →
        (firstOrderMatrix (ρ' σ) (ψ' (A m)) : Matrix (Fin 2) (Fin 2) k[ε]).charpoly = (X - 1) ^ 2)
    {y : H1 (AbsoluteGaloisGroup K) (InternalHom (AbsoluteGaloisGroup K) M' (KummerCoeff K p))}
    (hy : y ∈ unipotentInertiaDualH1 p ρ' ψ') :
    explicitCoeff1 (AbsoluteGaloisGroup K) _ (InternalHom.precomp (AbsoluteGaloisGroup K) A)
      continuous_of_discreteTopology y ∈ unipotentInertiaDualH1 p ρ ψ := by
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

end TauCeti

namespace MonoidHom.IsProtectedAt

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (h : ρ.IsProtectedAt (inertiaSubgroup K)) (hc : IsLocallyConstant ρ)
  (hp : p.Coprime (ringChar 𝓀[K])) (h2 : (2 : k) ≠ 0)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))

omit [Fact p.Prime] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M] in
/-- `M ≅ ad⁰ ρ` is killed by the characteristic `p` of `k`. -/
private theorem nsmul_eq_zero (e : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)) (m : M) :
    p • m = 0 := by
  rw [← e.map_eq_zero_iff, map_nsmul]
  exact Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero k p) _

omit [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M] in
include h hc hp ψ in
/-- At a protected place the hypotheses of the tangent-line duality hold: `ρ(τ)` is conjugate to
`U = [[1, 1], [0, 1]]` for a tame generator `τ`, and `ℓ` does not divide `#M`. -/
private theorem isConj_and_not_dvd_natCard (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension K ℓ]
    [Finite M] {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) :
    IsConj (ρ τ) (upperRightHom 1) ∧ ¬ ℓ ∣ Nat.card M := by
  have := charP_residueField K ℓ
  have hℓp : ¬ ℓ ∣ p := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 (ringChar.eq 𝓀[K] ℓ ▸ hp.symm)
  exact ⟨(h.map_inertiaSubgroup_eq_zpowers_and_isConj hc hp
      (topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top hp hτ)).2,
    AddGroup.not_dvd_natCard_of_nsmul_eq_zero Fact.out hℓp (nsmul_eq_zero ψ)⟩

include h hc hp h2 hψ

/-- **The annihilator of the tangent line at a protected place is the unramified subgroup.** Let
`K` be a finite extension of `ℚ_ℓ`, let `ρ` be locally constant and protected over a field of
characteristic `p` prime to `ℓ` with `2 ≠ 0`, let `τ` be a tame generator and `M ≅ ad⁰ ρ` finite.
A class of `H¹(K, Hom(M, μ_p))` is unramified exactly when it pairs to zero under local Tate
duality with every cocycle `c` in the tangent line `L_v`, that is, whose first-order lift
`(1 + ε c(τ)) ρ(τ)` satisfies `(ρ(τ) - 1) ^ 2 = 0`. The field `K` need not contain the `p`-th roots
of unity. -/
theorem mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension K ℓ] [Finite M] {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (y : H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K p))) :
    y ∈ unramifiedH1 K (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K p)) ↔
      ∀ c : Z1 (AbsoluteGaloisGroup K) M,
        ((firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
          (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
            Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 →
          dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K p) c y = 0 := by
  -- A protected `ρ` is trivial on wild inertia and sends `τ` to a conjugate of `U`.
  obtain ⟨hρτ, hℓM⟩ := h.isConj_and_not_dvd_natCard hc hp (ψ := ψ) ℓ hτ
  exact mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero_of_sub_one_sq_eq_zero ℓ hψ
    (h.wildInertiaSubgroup_le_ker hc hp) (Ne.isUnit h2) hτ hρτ hℓM (nsmul_eq_zero ψ) y

/-- **`L_v^⊥` is the unramified subgroup at a protected place.** Let `K` be a finite extension of
`ℚ_ℓ`, let `ρ` be locally constant and protected over a field of characteristic `p` prime to `ℓ`
with `2 ≠ 0`, and let `M ≅ ad⁰ ρ` be finite. The annihilator of the unipotent-inertia tangent space,
defined by the characteristic polynomials of all inertia elements, is `H¹_ur(K, Hom(M, μ_p))`. -/
theorem unipotentInertiaDualH1_eq_unramifiedH1 (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension K ℓ]
    [Finite M] : unipotentInertiaDualH1 p ρ ψ =
      unramifiedH1 K (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K p)) := by
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  ext y
  rw [mem_unipotentInertiaDualH1_iff,
    h.mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero hc hp h2 hψ ℓ hτ]
  -- Both conditions on a cocycle say that its class is unramified.
  refine forall_congr' fun c ↦ ?_
  rw [← h.mem_unramifiedH1_iff_forall_charpoly_firstOrderMatrix_eq hc hp h2 hψ,
    h.mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hc hp h2 hτ hψ]

/-- **The tangent line at a protected place is its own annihilator** when `μ_p ⊂ K`. Let `K` be a
finite extension of `ℚ_ℓ`, let `ρ` be locally constant and protected over a field of
characteristic `p` prime to `ℓ` with `2 ≠ 0`, let `τ` be a tame generator and `M ≅ ad⁰ ρ`. For an
equivariant isomorphism `d : M ≅ Hom(M, μ_p)`, such as the trace-form duality
`TauCeti.adZeroKummerDual`, a cocycle `c` lies in the tangent line `L_v`, that is the first-order
lift `(1 + ε c(τ)) ρ(τ)` satisfies `(ρ(τ) - 1) ^ 2 = 0`, exactly when its image under `d` pairs to
zero under local Tate duality with every cocycle in `L_v`. -/
theorem firstOrderMatrix_sub_one_sq_eq_zero_iff_forall_dualityMap1_eq_zero
    (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension K ℓ] [Finite M] {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (d : M →+[AbsoluteGaloisGroup K] InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K p))
    (hd : Function.Bijective d) (c : Z1 (AbsoluteGaloisGroup K) M) :
    ((firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
          Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 ↔
      ∀ c' : Z1 (AbsoluteGaloisGroup K) M,
        ((firstOrderMatrix (ρ τ) (ψ ((c' : AbsoluteGaloisGroup K → M)
          (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
            Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 →
          dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K p) c'
            (explicitCoeff1 (AbsoluteGaloisGroup K) M d continuous_of_discreteTopology c) = 0 := by
  -- A protected `ρ` is trivial on wild inertia and sends `τ` to a conjugate of `U`.
  obtain ⟨hρτ, hℓM⟩ := h.isConj_and_not_dvd_natCard hc hp (ψ := ψ) ℓ hτ
  exact TauCeti.firstOrderMatrix_sub_one_sq_eq_zero_iff_forall_dualityMap1_eq_zero ℓ hψ
    (h.wildInertiaSubgroup_le_ker hc hp) (Ne.isUnit h2) hτ hρτ hℓM (nsmul_eq_zero ψ) d hd c

/-- **`H²` at a protected place when `μ_p ⊂ K`.** For `K` a nonarchimedean local field containing
the `p`-th roots of unity, `ρ` locally constant and protected over a finite field `k` of
characteristic `p` prime to the residue characteristic with `2 ≠ 0`, and `M ≅ ad⁰ ρ`, the group
`H²(K, M)` has `#k` elements. -/
theorem natCard_H2_eq_natCard_of_hasEnoughRootsOfUnity [Finite k] [HasEnoughRootsOfUnity K p] :
    Nat.card (H2 (AbsoluteGaloisGroup K) M) = Nat.card k := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  have := hζ.neZero'
  let := ZMod.algebra k p
  -- Local duality gives `#H²(K, M) = #H⁰(K, Hom(M, μ_p))`, and `M ≅ Hom(M, μ_p)`.
  have hd := adZeroKummerDual_bijective hψ hζ (by simpa using h2)
  rw [ClassFieldTheory.natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (p : K)).isUnit M
      (nsmul_eq_zero ψ),
    ← Nat.card_congr (Equiv.ofBijective _ (explicitCoeff0_bijective _ _ hd)),
    h.natCard_H0_eq_natCard_of_hasEnoughRootsOfUnity hc hp h2 hψ]

/-- **`H¹` at a protected place when `μ_p ⊂ K`.** For `K` a finite extension of `ℚ_ℓ` containing
the `p`-th roots of unity, `ρ` locally constant and protected over a finite field `k` of
characteristic `p` prime to `ℓ` with `2 ≠ 0`, and `M ≅ ad⁰ ρ`, the group `H¹(K, M)` has `(#k) ^ 2`
elements. -/
theorem natCard_H1_eq_natCard_sq_of_hasEnoughRootsOfUnity (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension K ℓ] [Finite k] [HasEnoughRootsOfUnity K p] :
    Nat.card (H1 (AbsoluteGaloisGroup K) M) = Nat.card k ^ 2 := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  have := charP_residueField K ℓ
  have hℓp : ¬ ℓ ∣ p := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 (ringChar.eq 𝓀[K] ℓ ▸ hp.symm)
  rw [ClassFieldTheory.natCard_H1_eq_natCard_H0_mul_natCard_H2_of_not_dvd_of_nsmul_eq_zero ℓ hℓp M
      (nsmul_eq_zero ψ),
    h.natCard_H0_eq_natCard_of_hasEnoughRootsOfUnity hc hp h2 hψ,
    h.natCard_H2_eq_natCard_of_hasEnoughRootsOfUnity hc hp h2 hψ, sq]

end MonoidHom.IsProtectedAt

namespace MonoidHom.IsProtectedAt

variable {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
  [CharP k p] {ρ : G →* GL (Fin 2) k}
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {φ : AbsoluteGaloisGroup K →ₜ* G}
  (h : (ρ.comp ((φ : AbsoluteGaloisGroup K →* G).comp
    (absoluteGaloisGroupRestrictEquiv K).toMonoidHom)).IsProtectedAt (inertiaSubgroup K))
  (hc : IsLocallyConstant (ρ.comp ((φ : AbsoluteGaloisGroup K →* G).comp
    (absoluteGaloisGroupRestrictEquiv K).toMonoidHom)))
  (hp : p.Coprime (ringChar 𝓀[K])) (h2 : (2 : k) ≠ 0)
  {Mv : Type} [AddCommGroup Mv] [TopologicalSpace Mv] [DiscreteTopology Mv]
  [DistribMulAction (AbsoluteGaloisGroup K) Mv] [ContinuousSMul (AbsoluteGaloisGroup K) Mv]
  {ψv : Mv ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψv : ∀ (σ : Field.absoluteGaloisGroup K) (m : Mv),
    ψv (absoluteGaloisGroupRestrictEquiv K σ • m) =
      adZeroRepresentation (ρ.comp ((φ : AbsoluteGaloisGroup K →* G).comp
        (absoluteGaloisGroupRestrictEquiv K).toMonoidHom)) σ (ψv m))
  {M : Type*} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul G M]
  {g : M →+ InternalHom (AbsoluteGaloisGroup K) Mv (KummerCoeff K p)} (hg : Function.Bijective g)
  (hgc : Continuous g) (hequiv : ∀ (σ : AbsoluteGaloisGroup K) (m : M), g (φ σ • m) = σ • g m)

include h hc hp h2 hψv hg

/-- **The dual condition at a protected place is vanishing on inertia.** Let `φ : G_K → G` be a
continuous homomorphism from the absolute Galois group of a finite extension `K` of `ℚ_ℓ`, and let
`ρ ∘ φ` be locally constant and protected over a field of characteristic `p` prime to `ℓ` with
`2 ≠ 0`. Let `M_v` be a finite `G_K`-module identified with `ad⁰ (ρ ∘ φ)` by `ψv`, `τ` a tame
generator, and `g : M → Hom(M_v, μ_p)` a continuous compatible bijection from a `G`-module `M`, so
that `M` plays the role of `M_v(1)`. A class of `H¹(G, M)` vanishes on the image `φ(I_K)` of
inertia exactly when its localization along `(φ, g)` satisfies the dual condition `L_v^⊥`: it pairs
to zero under local Tate duality with every cocycle `c` whose first-order lift
`(1 + ε c(τ)) ρ(φ τ)` satisfies `(ρ(φ τ) - 1) ^ 2 = 0`. -/
theorem explicitRes1_map_eq_zero_iff_forall_dualityMap1_eq_zero (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension K ℓ] [Finite Mv] {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) (x : H1 G M) :
    explicitRes1 G M ((separableClosureInertiaSubgroup K).map (φ : AbsoluteGaloisGroup K →* G))
        x = 0 ↔
      ∀ c : Z1 (AbsoluteGaloisGroup K) Mv,
        ((firstOrderMatrix (ρ.comp ((φ : AbsoluteGaloisGroup K →* G).comp
            (absoluteGaloisGroupRestrictEquiv K).toMonoidHom) τ)
          (ψv ((c : AbsoluteGaloisGroup K → Mv)
            (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
              Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 →
          dualityMap1 (AbsoluteGaloisGroup K) Mv (KummerCoeff K p) c
            (explicitMap1 G M (AbsoluteGaloisGroup K) _ φ g hgc hequiv x) = 0 := by
  rw [← φ.explicitMap1_mem_unramifiedH1_iff hg hgc hequiv]
  exact h.mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero hc hp h2 hψv ℓ hτ _

end MonoidHom.IsProtectedAt
