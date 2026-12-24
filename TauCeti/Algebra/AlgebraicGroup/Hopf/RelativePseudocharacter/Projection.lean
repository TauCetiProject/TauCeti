/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.ComponentIdempotent
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RelativePseudocharacter.Basic

/-!
# Pseudocharacters with prescribed finite projection

Let `H` be an affine group over `O`, let `N → H` be a homomorphism of affine groups, and let
`π : H → Q` be a homomorphism to a finite constant monoid that is trivial on `N`. The main example
is `Q = H / H⁰` and `N = H⁰`. For `q ∈ Qⁿ` the indicator function `e_q` of the preimage of `q` in
`Hⁿ` is an idempotent in `O[Hⁿ]^N`.

For a homomorphism `η : Γ → Q`, a pseudocharacter `Θ` for conjugation by `N` has the projection `η`
when `Θₙ(e_q)(γ)` is `1` for `η(γ) = q` and `0` otherwise. A homomorphism `ρ : Γ → H(A)` has a
pseudocharacter with the projection `η` exactly when `π ∘ ρ = η`.

No reductivity, smoothness or surjectivity is necessary for these statements.

## Main declarations

* `TauCeti.HopfAlgebra.RelativePseudocharacter.HasProjection`: the condition on the projection.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.hasProjection_iff`: it is sufficient to test the
  idempotents in one variable.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.hasProjection_ofHom_iff`: the pseudocharacter of `ρ`
  has the projection `η` exactly when `π ∘ ρ = η`.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Definitions 2.3 and 3.1.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.3](https://arxiv.org/abs/2102.13459)
-/

public section

noncomputable section

open Function PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w

variable {O : Type u} {C : Type v} {N : Type w} [CommRing O] [CommSemiring C] [HopfAlgebra O C]
  [CommSemiring N] [Bialgebra O N] {Q : Type*} [Monoid Q] [Finite Q]
  {r : C →ₐc[O] N} {p : ConstantGroup.coordinateRing O Q →ₐc[O] C}
  (hp : ∀ x, r (p x) = algebraMap O N (Coalgebra.counit x))

namespace RelativePseudocharacter

variable {Γ Γ' A B : Type*} [MulOne Γ] [MulOne Γ'] [Semiring A] [Algebra O A] [Semiring B]
  [Algebra O B] [DecidableEq Q]

/-- The relative pseudocharacter `Θ` has the projection `η : Γ → Q` when `Θₙ(e_q)(γ)` is `1` for
`η(γ) = q` and `0` otherwise. -/
def HasProjection (Θ : RelativePseudocharacter r Γ A) (η : Γ →* Q) : Prop :=
  ∀ (n : ℕ) (q : Fin n → Q) (γ : Fin n → Γ),
    Θ.toAlgHom n (componentIdempotent hp q) γ = if η ∘ γ = q then 1 else 0

variable {hp} {Θ : RelativePseudocharacter r Γ A} {η η' : Γ →* Q}

theorem HasProjection.toAlgHom_componentIdempotent (h : Θ.HasProjection hp η) {n : ℕ}
    (q : Fin n → Q) (γ : Fin n → Γ) :
    Θ.toAlgHom n (componentIdempotent hp q) γ = if η ∘ γ = q then 1 else 0 :=
  h n q γ

/-- The projection is determined by the idempotents in one variable: it is sufficient that
`Θ₁(e_{η(γ)})(γ) = 1` for each `γ`. -/
theorem hasProjection_iff : Θ.HasProjection hp η ↔
    ∀ γ : Γ, Θ.toAlgHom 1 (componentIdempotent hp fun _ ↦ η γ) (fun _ ↦ γ) = 1 := by
  refine ⟨fun h γ ↦ (h 1 _ _).trans (ite_eq_left rfl), fun h n q γ ↦ ?_⟩
  have hone (g : Γ) (a : Q) :
      Θ.toAlgHom 1 (componentIdempotent hp fun _ ↦ a) (fun _ ↦ g) = if η g = a then 1 else 0 := by
    split_ifs with ha
    · exact ha ▸ h g
    · have := Fintype.ofFinite Q
      have hortho := (completeOrthogonalIdempotents_componentIdempotent (ι := Fin 1) hp).ortho
        (i := fun _ ↦ a) (j := fun _ ↦ η g) fun hq ↦ ha (congrFun hq 0).symm
      simpa [h g] using congrArg (fun f ↦ Θ.toAlgHom 1 f fun _ ↦ g) hortho
  -- The coefficients need not commute, so `map_prod` does not apply to the values.
  have hprod (s : Finset (Fin n)) :
      Θ.toAlgHom n (∏ i ∈ s,
          reindexInvariants (fun _ : Fin 1 ↦ i) (componentIdempotent hp fun _ ↦ q i)) γ =
        if ∀ i ∈ s, η (γ i) = q i then 1 else 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, map_mul, Pi.mul_apply, ih, toAlgHom_reindexInvariants,
        Function.comp_def, hone, ite_zero_mul_ite_zero, one_mul]
      simp only [Finset.forall_mem_insert]
  rw [componentIdempotent_eq_prod, hprod]
  simp only [Finset.mem_univ, true_implies, funext_iff, Function.comp_apply]

/-- Over a nontrivial algebra a relative pseudocharacter has at most one projection. -/
theorem HasProjection.unique [Nontrivial A] (h : Θ.HasProjection hp η)
    (h' : Θ.HasProjection hp η') : η = η' := by
  ext γ
  by_contra hne
  have h₀ := (h' 1 (fun _ ↦ η γ) fun _ ↦ γ).trans
    (ite_eq_right fun hq ↦ hne (congrFun hq 0).symm)
  exact one_ne_zero ((hasProjection_iff.mp h γ).symm.trans h₀)

/-- Change of coefficients preserves the projection. -/
theorem HasProjection.map (h : Θ.HasProjection hp η) (φ : A →ₐ[O] B) :
    (Θ.map φ).HasProjection hp η :=
  hasProjection_iff.mpr fun γ ↦ by rw [map_apply, hasProjection_iff.mp h γ, map_one]

/-- Restriction along `f : Γ' → Γ` changes the projection `η` to `η ∘ f`. -/
theorem HasProjection.comap (h : Θ.HasProjection hp η) (f : Γ' →* Γ) :
    (Θ.comap f).HasProjection hp (η.comp f) :=
  hasProjection_iff.mpr fun γ ↦ (comap_apply _ _ _ _).trans (hasProjection_iff.mp h (f γ))

/-- Restriction to a smaller algebra of invariant functions preserves the projection. -/
theorem HasProjection.restrict {N' : Type*} [CommSemiring N'] [Bialgebra O N'] {r' : C →ₐc[O] N'}
    {hp' : ∀ x, r' (p x) = algebraMap O N' (Coalgebra.counit x)}
    {Θ : RelativePseudocharacter r' Γ A} (h : Θ.HasProjection hp' η)
    (hr : ∀ n, tupleInvariantsAlong r (Fin n) ≤ tupleInvariantsAlong r' (Fin n)) :
    (Θ.restrict hr).HasProjection hp η := fun n q γ ↦ by
  rw [restrict_apply, inclusion_componentIdempotent hp hp']
  exact h n q γ

/-- When `Q` is trivial, for example for connected `H` and `Q = H / H⁰`, the condition on the
projection is always true. -/
@[simp]
theorem hasProjection_of_subsingleton [Subsingleton Q] (Θ : RelativePseudocharacter r Γ A)
    (η : Γ →* Q) : Θ.HasProjection hp η :=
  hasProjection_iff.mpr fun γ ↦ by
    have := Fintype.ofFinite Q
    have hsum := (completeOrthogonalIdempotents_componentIdempotent (ι := Fin 1) hp).complete
    rw [Fintype.sum_subsingleton _ fun _ ↦ η γ] at hsum
    rw [hsum, map_one, Pi.one_apply]

section CommSemiring

variable {A : Type*} [CommSemiring A] [Algebra O A]

/-- **The projection of a homomorphism.** The relative pseudocharacter of `ρ : Γ → H(A)` has the
projection `η` exactly when the composite of `ρ` with `H(A) → Q(A)` is the constant point `η`. -/
theorem hasProjection_ofHom_iff {ρ : Γ →* WithConv (C →ₐ[O] A)} :
    (ofHom r ρ).HasProjection hp η ↔
      (BialgHom.mapDomain p).comp ρ =
        ((AlgHom.mapValue (Algebra.ofId O A)).comp (ConstantGroup.toPoints O Q)).comp η := by
  refine ⟨fun h ↦ MonoidHom.ext fun γ ↦ WithConv.ofConv_injective <| AlgHom.ext fun x ↦ ?_,
    fun h ↦ hasProjection_iff.mpr fun γ ↦ ?_⟩
  · have := Fintype.ofFinite Q
    have hδ (a : Q) :
        (ρ γ).ofConv (p (ConstantGroup.delta O Q a)) = if η γ = a then 1 else 0 := by
      simpa [funext_iff] using h 1 (fun _ ↦ a) fun _ ↦ γ
    conv_lhs => rw [ConstantGroup.eq_sum_smul_delta O Q x]
    simp [hδ, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  · have hγ := congrArg (fun y ↦ y.ofConv (ConstantGroup.delta O Q (η γ))) (DFunLike.congr_fun h γ)
    simpa using hγ

end CommSemiring

end RelativePseudocharacter

end TauCeti.HopfAlgebra
