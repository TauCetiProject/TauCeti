/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Induction
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Dominant
public import TauCeti.LinearAlgebra.RootSystem.HalfIntegral.TestRoot

/-!
# Test representations of the dual group

Let `J` be an affine group over an algebraically closed field `k` with an embedding `ι : k → ℂ`, let
`N` be a connected closed subgroup of `J` with a maximal torus `T`, and let `P` be the root datum of
`(N, T)`, with a base `b`. The case to keep in mind is an L-group `J = N ⋊ Γ`. The *test
representations* of `J` are its adjoint representation and representations in which the fundamental
weights of the test roots of `b` (`RootPairing.Base.IsTestRoot`) occur. For `N` simple and simply
connected these are the standard representation of `SL_n` for `n` even, the standard representation
of `Sp_{2n}`, the spin representation of `Spin_{2n+1}`, one half-spin representation and the vector
representation of `Spin_{2n}`, the representation of dimension `56` of `E₇`, and none in the other
types.

This file proves that the test representations detect temperedness, under conditions satisfied by
the Satake parameters of generic unitary representations. Let `d` be the dominant real part of a
point `γ` of `J` (`TauCeti.DiagonalizableGroup.dominantRealPart`), and suppose that

* `-d` is a real part of the conjugacy class of `γ`, as for a hermitian representation;
* `d` is at most `1` on the simple roots, and does not take the value `1` on the positive roots.

If all eigenvalues of `γ` on the test representations have integral `ι`-weights, then `d = 0`. So
all eigenvalues of `γ` on all representations of `J` are `ι`-pure of weight `0`, by
`TauCeti.DiagonalizableGroup.HasConjRealPart.isIotaPure_zero`. The conditions on `d` are hypotheses
here; they are not derived from properties of a representation.

If `J = N ⋊ Γ` with `Γ` finite, then a test weight need not be fixed by `Γ`, and a representation of
`N` need not extend to `J`. Instead one takes a representation of `N ⋊ Δ`, for a subgroup `Δ` of
`Γ`, and induces it to `N ⋊ Γ`. This keeps the weights. For the dual group of a Weil restriction,
`Δ` is the stabilizer of one factor of `N`, acting through the projection to this factor.

The second condition on `d` involves all positive roots of `N`. If `Γ` flips the diagram of a factor
of type `A_{2n}`, then a condition on the roots of the subgroup of `N` fixed by `Γ` is weaker, and
does not suffice: the point of type `A₂` in `TauCeti.Examples.cartanMatrix_mulVec_A_two` is a
nonzero half-integral point fixed by the flip.

## Main results

* `TauCeti.DiagonalizableGroup.dominantRealPart_eq_zero_of_forall_exists_iotaWeight_eq_intCast`: the
  test representations of `J` detect that the dominant real part is `0`.
* `TauCeti.DiagonalizableGroup.dominantRealPart_eq_zero_of_forall_induced`: the case of a
  semidirect product `N ⋊ Γ` and induced representations.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5 and §6.12.
* A. Borel, *Automorphic L-functions*, §2 and §5, for the L-group and Weil restriction.
-/

public section

open WithConv BialgHom RootPairing CategoryTheory

namespace TauCeti.DiagonalizableGroup

open TauCeti.HopfAlgebra TauCeti.CommHopfAlgCat TauCeti.Comodule TauCeti.ConstantGroup

universe u v w

variable {k M : Type u} {I : Type v} {N : Type w} [Field k] [IsAlgClosed k]
  {K : FiniteTypeCommHopfAlgCat.{u, u} k} [ConnectedSpace (PrimeSpectrum K)]
  [AddCommGroup M] [AddCommGroup N] [Finite I] [DecidableEq I]
  [Module.Finite ℤ N]
  {P : RootDatum I M N} [P.IsReduced] {ι : k →+* ℂ} {q : ℝ}
  {π : K →ₐc[k] MonoidAlgebra k (Multiplicative M)} {hπ : Function.Surjective π}
  (hT : HopfIdeal.IsMaximalTorus k K.obj (HopfIdeal.kerOfSurjective π hπ))
  (b : P.Base)
  (hroots : Derivation.nontrivialAdjointWeights π =
    Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
  (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
    (RootPairing.Equiv.reflection P i) ∈ weylGroup π hπ)
  {ω : {i // b.IsTestRoot i} → M}
  (hω : ∀ i (j : b.support), P.coroot' j (ω i) = if j = i then 1 else 0)

include hT hroots hrefl hω

section General

variable {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] {f : H →ₐc[k] K} (hf : Function.Surjective f)
  {γ : WithConv (H →ₐ[k] k)} {A : Type*} {V : A → Type u} [∀ a, AddCommGroup (V a)]
  [∀ a, Module k (V a)] [∀ a, FiniteDimensional k (V a)] [∀ a, Comodule k H (V a)]

attribute [local instance] Derivation.adjointComodule

include hf

/-- **The test representations detect temperedness.** Let `d` be the dominant real part of the point
`γ` of `J`. Suppose that `-d` is also a real part of the conjugacy class of `γ` (`hneg`), that `d`
is at most `1` on the simple roots (`hle`), and that it does not take the value `1` on the positive
roots (`hne`). Let `V a` be representations of `J` such that the fundamental weight `ω i` of each
test root `i` occurs in one of them (`hωV`). If all eigenvalues of `γ` on the adjoint representation
of `J` and on the `V a` have integral `ι`-weights (`hadj`, `hV`), then `d = 0`. -/
theorem dominantRealPart_eq_zero_of_forall_exists_iotaWeight_eq_intCast
    (hneg : HasConjRealPart ι q f π γ (-dominantRealPart ι q f π b γ))
    (hle : ∀ i ∈ b.support, dominantRealPart ι q f π b γ (.ofMul (.ofAdd (P.root i))) ≤ 1)
    (hne : ∀ i, b.IsPos i → dominantRealPart ι q f π b γ (.ofMul (.ofAdd (P.root i))) ≠ 1)
    (hωV : ∀ i, ∃ a, weightSpace (V a) (π.comp f).toCoalgHom (.ofAdd (ω i)) ≠ ⊥)
    (hadj : ∀ μ, (basePointsRepresentation (R := k) (H := H)
      (Module.Dual k (Bialgebra.CotangentSpace k H)) γ).HasEigenvalue μ →
        ∃ n : ℤ, iotaWeight ι q μ = n)
    (hV : ∀ a μ, (basePointsRepresentation (R := k) (H := H) (V a) γ).HasEigenvalue μ →
      ∃ n : ℤ, iotaWeight ι q μ = n) :
    dominantRealPart ι q f π b γ = 0 := by
  have hdom := hasConjRealPart_dominantRealPart b hneg hrefl
  obtain ⟨w, hw⟩ := hneg.exists_weylGroup_dominantRealPart_smul hT hf b hroots hrefl
  set d := dominantRealPart ι q f π b γ
  have h0 : d.comp (AddEquiv.additiveMultiplicative M).symm.toAddMonoidHom = 0 := by
    refine b.eq_zero_of_forall_isTestRoot_halfIntegral hω (w := w)
      (fun i hi ↦ dominantRealPart_root_nonneg ι q f π b γ hi) hle hne hw (fun i _ ↦ ?_) fun i ↦ ?_
    · -- The roots are weights of the torus on the Lie algebra of `J`.
      refine hdom.forall_exists_iotaWeight_eq_intCast_iff.mp hadj (.ofAdd (P.root i)) ?_
      rw [← Derivation.adjointWeightSpace_eq_weightSpace]
      exact (Derivation.mem_nontrivialAdjointWeights.mp
        (f.nontrivialAdjointWeights_subset_comp_of_injective
          (f.dualCotangentMap_injective_of_surjective hf) π (hroots.ge ⟨i, rfl⟩))).2
    · obtain ⟨a, ha⟩ := hωV i
      exact hdom.forall_exists_iotaWeight_eq_intCast_iff.mp (hV a) _ ha
  exact AddMonoidHom.ext fun m ↦ DFunLike.congr_fun h0 m.toMul.toAdd

end General

section SemidirectProduct

variable {Γ : Type u} [Group Γ] [Finite Γ] {ρ : Γ →* Aut K.obj}
  {γ : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[k] k)} {A : Type*} {Δ : A → Type u}
  [∀ a, Group (Δ a)] [∀ a, Finite (Δ a)] {j : ∀ a, Δ a →* Γ} (hj : ∀ a, Function.Injective (j a))
  {V : A → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)] [∀ a, FiniteDimensional k (V a)]
  [∀ a, Comodule k (action (ρ.comp (j a))).coordinateHopfAlgebra (V a)]

attribute [local instance] Derivation.adjointComodule

include hj

/-- **Induced test representations detect temperedness.** Let the finite group `Γ` act on `N`, and
let `V a` be representations of `N ⋊ Δ a`, for subgroups `Δ a` of `Γ`, such that the fundamental
weight `ω i` of each test root `i` occurs in one of them (`hωV`). Let the dominant real part `d` of
the point `γ` of `N ⋊ Γ` satisfy the conditions of
`TauCeti.DiagonalizableGroup.dominantRealPart_eq_zero_of_forall_exists_iotaWeight_eq_intCast`. If
all eigenvalues of `γ` on the adjoint representation of `N ⋊ Γ` and on the representations induced
from the `V a` have integral `ι`-weights (`hadj`, `hV`), then `d = 0`. -/
theorem dominantRealPart_eq_zero_of_forall_induced
    (hneg : HasConjRealPart ι q (action ρ).coordinateInl.hom π γ
      (-dominantRealPart ι q (action ρ).coordinateInl.hom π b γ))
    (hle : ∀ i ∈ b.support, dominantRealPart ι q (action ρ).coordinateInl.hom π b γ
      (.ofMul (.ofAdd (P.root i))) ≤ 1)
    (hne : ∀ i, b.IsPos i → dominantRealPart ι q (action ρ).coordinateInl.hom π b γ
      (.ofMul (.ofAdd (P.root i))) ≠ 1)
    (hωV : ∀ i, ∃ a, weightSpace (V a)
      (π.comp (action (ρ.comp (j a))).coordinateInl.hom).toCoalgHom (.ofAdd (ω i)) ≠ ⊥)
    (hadj : ∀ μ, (basePointsRepresentation (R := k) (H := (action ρ).coordinateHopfAlgebra)
      (Module.Dual k (Bialgebra.CotangentSpace k (action ρ).coordinateHopfAlgebra))
        γ).HasEigenvalue μ → ∃ n : ℤ, iotaWeight ι q μ = n)
    (hV : ∀ a μ, (basePointsRepresentation (R := k) (H := (action ρ).coordinateHopfAlgebra)
      (induced (restrictActing ρ (j a)).hom.toCoalgHom (V a)) γ).HasEigenvalue μ →
        ∃ n : ℤ, iotaWeight ι q μ = n) :
    dominantRealPart ι q (action ρ).coordinateInl.hom π b γ = 0 := by
  have (a : A) := finite_induced_restrictActing ρ (hj a) (V a)
  refine dominantRealPart_eq_zero_of_forall_exists_iotaWeight_eq_intCast hT b hroots hrefl hω
    (action ρ).coordinateInl_surjective hneg hle hne (fun i ↦ ?_) hadj hV
  obtain ⟨a, ha⟩ := hωV i
  exact ⟨a, weightSpace_induced_restrictActing_ne_bot ρ (hj a) ha⟩

end SemidirectProduct

end TauCeti.DiagonalizableGroup
