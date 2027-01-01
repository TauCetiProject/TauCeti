/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.SlopeTuple
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Basic
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Tower
import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Dominance
import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Existence.Basic

/-!
# Existence of weakly admissible conjugates and the dominance order

Let `G = Spec H` be an affine group over a field `E`, let `L / E` be a field extension with an
automorphism `σ` over `E` whose fixed field is `E` and which preserves a valuation `v` with values
in `ℤᵐ⁰`, and let `D(X) → G` be a homomorphism from a diagonalizable group. Let `b ∈ G(L)` be a
point whose Newton morphism is given by `ν : X → ℚ`, and let `μ : X → ℤ` be a cocharacter of `D(X)`.
Newton slopes and the Newton morphism are computed with respect to an element `ϖ` of `L` which is
fixed by `σ` and has additive valuation `1`, so the slope of an eigenvector is the additive
valuation of its eigenvalue.

By `TauCeti.IsWeaklyAdmissiblePair.dominates_slopeTuple`, if `b` forms a weakly admissible pair with
a conjugate of `μ` over an extension of `L`, then in every representation of `G` the tuple of the
slopes `ν x` of the weights `x` is at most the tuple of the `μ x` in the dominance order.

This file proves the converse, for the conjugate by a generic point of `G`. By
`TauCeti.isWeaklyAdmissiblePair_conjCocharacter_iff_of_injective` only eigenvectors have to be
considered. The valuation of an eigenvalue is a slope `ν x`, which is at least the smallest of the
`μ x` by dominance. A step of the filtration which is everything has an index at most the smallest
of the `μ x`.

If `G` is smooth and connected and `D(X)` is a closed subgroup with a root datum, as for a split
maximal torus of a connected reductive group, then for dominant `μ` and `ν` the condition says that
`μ - ν` is a nonnegative rational combination of simple coroots. This is the criterion for a period
domain to be nonempty. Here nonempty means that it has a point over some field extension of `L`, for
instance over the function field of `G_L`. Points over finite extensions of `L` are not considered.

## Main results

* `TauCeti.isWeaklyAdmissiblePair_conjCocharacter_iff_forall_dominates_slopeTuple`: the criterion
  for the conjugate by a generic point.
* `TauCeti.exists_isWeaklyAdmissiblePair_iff_forall_dominates_slopeTuple`: the existence of a weakly
  admissible conjugate, in terms of representations.
* `TauCeti.exists_isWeaklyAdmissiblePair_iff_exists_nonneg_eq_add_sum_coroot'`: the existence of a
  weakly admissible conjugate for groups with a root datum.

## References

* J.-M. Fontaine and M. Rapoport, *Existence de filtrations admissibles sur des isocristaux*,
  Bull. Soc. Math. France 133 (2005), 73–86.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open Module Multiplicative TauCeti WithConv
open scoped TensorProduct WithZero

attribute [local instance] Comodule.baseChange

namespace TauCeti

universe u

section Representation

variable {E : Type u} {L K H X : Type*} [Field E] [Field L] [Algebra E L] [Field K] [Algebra E K]
  [Algebra L K] [IsScalarTower E L K] [CommRing H] [HopfAlgebra E H] [AddCommGroup X]
  {v : Valuation L ℤᵐ⁰} {σ : L ≃ₐ[E] L} {b : WithConv (H →ₐ[E] L)} {ϖ : L}
  {π : H →ₐc[E] MonoidAlgebra E (Multiplicative X)} {ν : X →+ ℚ} {μ : X →+ ℤ}

/-- **Weak admissibility at a generic point and the dominance order.** Let `σ` be an automorphism of
`L` with fixed field `E` which preserves the valuation `v`. Let the Newton morphism of `b` be the
composite of `ν : X → ℚ` with `D(X) → G`, with respect to an element `ϖ` which is fixed by `σ` and
has additive valuation `1`. Let `μ : X → ℤ`, and let `g` be a point of `G` over `K` which is generic
over `L`. The point `b` and the conjugate of the cocharacter `μ` by `g` form a weakly admissible
pair if and only if, in every finite-dimensional representation of `G`, the slope tuple of `ν` lies
below that of `μ` in the dominance order. -/
theorem isWeaklyAdmissiblePair_conjCocharacter_iff_forall_dominates_slopeTuple
    (hv : ∀ x, v (σ x) = v x) (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
    (hvϖ : v ϖ = WithZero.exp (-1)) (hσϖ : (σ : L →ₐ[E] L) ϖ = ϖ)
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace ϖ))
    (hν : SlopeProtorus.newtonHom (v.ne_zero_iff.1 (hvϖ.trans_ne WithZero.exp_ne_zero)) hσϖ h =
      ((SlopeProtorus.toDiagonalizable E ν).comp π).monoidAlgebraBaseChange L)
    {g : WithConv (H →ₐ[E] K)}
    (hg : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := L) g).ofConv) :
    IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b
        (((π.cocharacter μ.toMultiplicative).baseChangeCocharacter K).conjCocharacter
          (AlgHom.baseChangePointsMulEquiv g)) ↔
      ∀ (V : Type u) [AddCommGroup V] [Module E V] [Comodule E H V] [FiniteDimensional E V],
        letI : Comodule E (MonoidAlgebra E (Multiplicative X)) V :=
          Comodule.Corestrict (M := V) π.toCoalgHom
        Dominates (Comodule.slopeTuple E (Multiplicative X) V ν.toMultiplicative)
          (Comodule.slopeTuple E (Multiplicative X) V
            ((Int.castAddHom ℚ).comp μ).toMultiplicative) := by
  refine ⟨fun hadm V ↦ hadm.dominates_slopeTuple hv hvϖ _ hσϖ h hν V, fun hdom ↦ ?_⟩
  rw [← (π.cocharacter μ.toMultiplicative).baseChangeCocharacter_baseChangeCocharacter K L]
  refine (isWeaklyAdmissiblePair_conjCocharacter_iff_of_injective hv hσ _ hg).2
    fun V _ _ _ _ i x c hi hx hc ↦ ?_
  obtain ⟨ι, _, e, wt, he⟩ := DiagonalizableGroup.exists_basis_mem_weightSpace V π.toCoalgHom
  have hN := SlopeProtorus.hasNewtonSlopes_of_newtonHom_eq _ hσϖ h hν e he
  have hF := BialgHom.hasFiltrationType_towerWeightFiltration_conjCocharacter (L := L) (K := L)
    (π.cocharacter μ.toMultiplicative) 1 e fun i ↦
      π.weightSpace_le_cocharacterWeightSpace_cocharacter V _ _ (he i)
  rw [BialgHom.conjCocharacter_one] at hF
  simp only [DiagonalizableGroup.pairing_def, AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd] at hF
  have hmaj := hdom V
  let : Comodule E (MonoidAlgebra E (Multiplicative X)) V :=
    Comodule.Corestrict (M := V) π.toCoalgHom
  simp only [DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace] at he
  rw [e.dominates_comoduleSlopeTuple_iff_majorizes he] at hmaj
  -- the valuation of `c` is a slope, which is at least `i` because all the `μ x` are
  obtain ⟨j, hj⟩ := hN.exists_eq_neg_log_of_eq_smul hv hvϖ hx hc
  have hle := hmaj.le_apply (c := (i : ℚ)) (fun k ↦ Int.cast_le.2 (hF.eq_top_iff.1 hi k)) j
  rw [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, hj] at hle
  exact_mod_cast hle

/-- **Existence of weakly admissible conjugates and the dominance order.** Let `σ` be an
automorphism of `L` with fixed field `E` which preserves the valuation `v`, and let `K` contain the
coordinate ring `L ⊗[E] H` of `G_L`. Let the Newton morphism of `b`, with respect to an element `ϖ`
which is fixed by `σ` and has additive valuation `1`, be the composite of `ν : X → ℚ` with `D(X) →
G`, and let `μ : X → ℤ`. Some conjugate of the cocharacter `μ` under `G(K)` forms a weakly
admissible pair with `b` if and only if, in every finite-dimensional representation of `G`, the
slope tuple of `ν` lies below that of `μ` in the dominance order. -/
theorem exists_isWeaklyAdmissiblePair_iff_forall_dominates_slopeTuple
    [Algebra (L ⊗[E] H) K] [IsScalarTower L (L ⊗[E] H) K] [FaithfulSMul (L ⊗[E] H) K]
    (hv : ∀ x, v (σ x) = v x) (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
    (hvϖ : v ϖ = WithZero.exp (-1)) (hσϖ : (σ : L →ₐ[E] L) ϖ = ϖ)
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace ϖ))
    (hν : SlopeProtorus.newtonHom (v.ne_zero_iff.1 (hvϖ.trans_ne WithZero.exp_ne_zero)) hσϖ h =
      ((SlopeProtorus.toDiagonalizable E ν).comp π).monoidAlgebraBaseChange L) :
    (∃ g : WithConv (K ⊗[E] H →ₐ[K] K), IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b
        (((π.cocharacter μ.toMultiplicative).baseChangeCocharacter K).conjCocharacter g)) ↔
      ∀ (V : Type u) [AddCommGroup V] [Module E V] [Comodule E H V] [FiniteDimensional E V],
        letI : Comodule E (MonoidAlgebra E (Multiplicative X)) V :=
          Comodule.Corestrict (M := V) π.toCoalgHom
        Dominates (Comodule.slopeTuple E (Multiplicative X) V ν.toMultiplicative)
          (Comodule.slopeTuple E (Multiplicative X) V
            ((Int.castAddHom ℚ).comp μ).toMultiplicative) := by
  refine ⟨fun ⟨g, hadm⟩ V ↦ hadm.dominates_slopeTuple hv hvϖ _ hσϖ h hν V, fun hdom ↦ ?_⟩
  obtain ⟨g, hg⟩ := AlgHom.exists_injective_baseChangePointsMulEquiv E L H K
  exact ⟨_, (isWeaklyAdmissiblePair_conjCocharacter_iff_forall_dominates_slopeTuple
    hv hσ hvϖ hσϖ h hν hg).2 hdom⟩

end Representation

section RootDatum

variable {E H X : Type u} [Field E] [CommRing H] [HopfAlgebra E H] [AddCommGroup X]
  [Algebra.Smooth E H] [ConnectedSpace (PrimeSpectrum H)]
  {π : H →ₐc[E] MonoidAlgebra E (Multiplicative X)}
  {L K : Type*} [Field L] [Algebra E L] [Field K] [Algebra E K] [Algebra L K] [IsScalarTower E L K]
  [Algebra (L ⊗[E] H) K] [IsScalarTower L (L ⊗[E] H) K] [FaithfulSMul (L ⊗[E] H) K]
  {v : Valuation L ℤᵐ⁰} {σ : L ≃ₐ[E] L} {b : WithConv (H →ₐ[E] L)} {ϖ : L} {ν : X →+ ℚ}
  {μ : X →+ ℤ}

/-- **Existence of weakly admissible conjugates for groups with a root datum.** Let `G` be smooth
and connected, and let `D(X)` be a closed diagonalizable subgroup whose nontrivial adjoint weights
are roots of a finite root datum `P` with weight lattice `X` and base `B`, the simple reflections of
which are induced by the Weyl group of `D(X)` in `G`. Let `σ` be an automorphism of `L` with fixed
field `E` which preserves the valuation `v`, and let `K` contain the coordinate ring `L ⊗[E] H` of
`G_L`. Let the Newton morphism of `b`, with respect to an element `ϖ` which is fixed by `σ` and has
additive valuation `1`, be the composite of `ν : X → ℚ` with `D(X) → G`, and let `ν` and `μ : X → ℤ`
be nonnegative on the simple roots. Some conjugate of the cocharacter `μ` under `G(K)` forms a
weakly admissible pair with `b` if and only if `μ - ν` is a nonnegative rational combination of
simple coroots. -/
theorem exists_isWeaklyAdmissiblePair_iff_exists_nonneg_eq_add_sum_coroot'
    (hv : ∀ x, v (σ x) = v x) (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
    (hvϖ : v ϖ = WithZero.exp (-1)) (hσϖ : (σ : L →ₐ[E] L) ϖ = ϖ)
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace ϖ))
    (hν : SlopeProtorus.newtonHom (v.ne_zero_iff.1 (hvϖ.trans_ne WithZero.exp_ne_zero)) hσϖ h =
      ((SlopeProtorus.toDiagonalizable E ν).comp π).monoidAlgebraBaseChange L)
    (hπ : Function.Surjective π) {ι Y : Type*} [Finite ι] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (B : P.Base)
    (hroots : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, ∃ i, P.root i = χ.toAdd)
    (hW : ∀ i ∈ B.support, ∃ w ∈ BialgHom.weylGroup π hπ,
      ∀ x : X, w (.ofAdd x) = .ofAdd (P.reflection i x))
    (hν0 : ∀ i ∈ B.support, 0 ≤ ν (P.root i)) (hμ0 : ∀ i ∈ B.support, 0 ≤ μ (P.root i)) :
    (∃ g : WithConv (K ⊗[E] H →ₐ[K] K), IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b
        (((π.cocharacter μ.toMultiplicative).baseChangeCocharacter K).conjCocharacter g)) ↔
      ∃ c : ι → ℚ, (∀ i ∈ B.support, 0 ≤ c i) ∧
        ∀ x, (μ x : ℚ) = ν x + ∑ i ∈ B.support, P.coroot' i x • c i :=
  (exists_isWeaklyAdmissiblePair_iff_forall_dominates_slopeTuple hv hσ hvϖ hσϖ h hν).trans
    (BialgHom.exists_nonneg_eq_add_sum_coroot'_iff_forall_dominates_slopeTuple
      (ν' := (Int.castAddHom ℚ).comp μ) hπ B hroots hW hν0 fun i hi ↦
        Int.cast_nonneg (hμ0 i hi)).symm

end RootDatum

end TauCeti
