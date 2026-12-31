/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.Algebra.Lie.Killing.DualBasis
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Lie.InvariantForm

-- Non-public: the enveloping-algebra dictionary appears only inside proofs.
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Lie.InvariantForm.DualBasis

/-!
# The Casimir element of a universal enveloping algebra

Let `L` be a finite-dimensional Lie algebra over a field `K` whose Killing form `κ` is
nondegenerate.  Choosing a basis `x₁, …, xₙ` of `L` and the basis `y₁, …, yₙ` dual to it under `κ`,
the **Casimir element** is

`Ω = ∑ᵢ xᵢ yᵢ ∈ U(L)`,

a distinguished element of the universal enveloping algebra.  In the classical setting of a split
semisimple Lie algebra in characteristic zero it is the source of Weyl's complete reducibility
theorem: it is central, so it acts on any module by a module endomorphism. On a finite-dimensional
irreducible highest weight module its scalar separates the trivial module from the others.
Those extra hypotheses are needed only for that application; centrality, the statement proved here,
needs nothing beyond a nondegenerate Killing form.

Two facts make `Ω` an invariant of `L` rather than of the chosen basis. They are developed in
`TauCeti.LinearAlgebra.BilinearForm.Dual.Basis` and `TauCeti.Algebra.Lie.InvariantForm.DualBasis`
and applied here to the Killing form, whose dual bases are in
`TauCeti.Algebra.Lie.Killing.DualBasis`.

* `Ω` does not depend on the basis.  The mechanism is `LinearMap.sum_apply_dualBasis_eq`:
  for *every* `K`-bilinear map `f` out of `L × L`, the value `∑ᵢ f xᵢ yᵢ` is the same for all
  bases, because expanding one basis in the other exchanges the two dual bases.  The Casimir
  element is the instance `f x y = x * y` in `U(L)`, so `TauCeti.casimirElement_eq_sum` computes
  it from any basis at all, and the chosen basis in the definition is immaterial.
* `Ω` is central (`TauCeti.casimirElement_mem_center`).  The same bilinear mechanism shows that
  the element `∑ᵢ xᵢ ⊗ yᵢ` is annihilated by the adjoint action of `L`; this is exactly the
  invariance `κ ⁅z, x⁆ y = -κ x ⁅z, y⁆` of the Killing form, summed.  Feeding it the commutator
  identity `ι z * ι x - ι x * ι z = ι ⁅z, x⁆` turns it into `ι z * Ω = Ω * ι z`, and the canonical
  Lie generators generate `U(L)` (`TauCeti.UniversalEnvelopingAlgebra.adjoin_range_ι`), so `Ω`
  commutes with everything.

Only nondegeneracy and invariance of the Killing form are used: `ι z * Ω = Ω * ι z` is the case of
the Killing form of `LinearMap.BilinForm.lieInvariant.commute_sum_map_mul_map_dualBasis`, which
holds for every nondegenerate invariant form. Centrality of the Casimir element of such a form is
`LinearMap.BilinForm.lieInvariant.sum_ι_mul_ι_dualBasis_mem_center`. There the form may live on a
Lie algebra over a subfield whose image spans, such as a real form of a complex Lie algebra.

## Main definitions

* `TauCeti.casimirElement`: the Casimir element of `U(L)`.

## Main results

* `TauCeti.casimirElement_eq_sum`: the Casimir element is `∑ᵢ xᵢ yᵢ` for **any** basis `x` of `L`
  and its Killing-dual basis `y`, so the basis chosen in the definition does not matter.
* `TauCeti.representation_casimirElement_apply_eq_zero_of_isTrivial`: the Casimir element acts by
  zero on a module with trivial Lie action.
* `TauCeti.ι_mul_casimirElement`: the Casimir element commutes with every canonical Lie generator.
* `TauCeti.representation_casimirElement_lie`: the Casimir operator of a module commutes with the
  Lie action.
* `TauCeti.map_representation_casimirElement`: a homomorphism of Lie modules intertwines the
  Casimir operators.
* `LinearMap.BilinForm.lieInvariant.sum_ι_mul_ι_dualBasis_mem_center`: the Casimir element of a
  nondegenerate invariant form is central.
* `TauCeti.casimirElement_mem_center`: **the Casimir element is central in `U(L)`.**

The other main statement about `casimirElement`, that it acts on a highest weight module of weight
`λ` by the scalar `⟨λ + ρ, λ + ρ⟩ - ⟨ρ, ρ⟩`, is not proved here but in
`TauCeti/Algebra/Lie/HighestWeight/Casimir.lean`, which is where the highest weight vectors and the
invariant form on weights that it is phrased in are available.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1--3*, Chapter I, §3, no. 7 ("Casimir
  element"), Proposition 11: given an invariant bilinear form whose restriction to an ideal `a` is
  nondegenerate, the element `c = Σᵢ eᵢ eᵢ'` built from a basis of `a` and the dual basis of `a`
  is independent of that basis and commutes with the whole Lie algebra.  Taking `a` to be all of
  `L` and the form to be the Killing form gives the two statements proved here; Bourbaki is
  strictly more general, since the form may be degenerate on `L` and the sum then runs over a basis
  of the proper ideal `a`, which is beyond the generality noted above.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §6.2, which builds
  the Casimir element of the trace form of a faithful representation of a semisimple Lie algebra;
  the Killing form is the case of the adjoint representation.
-/

public section

open Finset LieAlgebra LieModule UniversalEnvelopingAlgebra

-- Canonical generators map into the commutator Lie algebra of the enveloping algebra.
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The Casimir element of a nondegenerate invariant form is central.** The form `B` lives on a
Lie algebra `L` over a field `k`, and `j : L → 𝔤` is a homomorphism to a Lie algebra over a
`k`-algebra `K` whose image spans `𝔤`, for instance the inclusion of a real form of a complex Lie
algebra. Then `∑ᵢ j(xᵢ) j(yᵢ)` is central in `U(𝔤)`, for a basis `x` of `L` and its dual basis `y`
under `B`. -/
theorem LinearMap.BilinForm.lieInvariant.sum_ι_mul_ι_dualBasis_mem_center
    {k K L 𝔤 κ : Type*} [Field k] [CommRing K] [Algebra k K] [LieRing L] [LieAlgebra k L]
    [LieRing 𝔤] [LieAlgebra K 𝔤] [Module k 𝔤] [IsScalarTower k K 𝔤] [Fintype κ] [DecidableEq κ]
    {B : LinearMap.BilinForm k L} (hinv : B.lieInvariant L) (hB : B.Nondegenerate)
    {j : L →ₗ[k] 𝔤} (hj : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆)
    (hspan : Submodule.span K (Set.range j) = ⊤) (b : Module.Basis κ k L) :
    ∑ i, ι K (j (b i)) * ι K (j (B.dualBasis hB b i)) ∈
      Subalgebra.center K (UniversalEnvelopingAlgebra K 𝔤) := by
  let _ : Algebra k (UniversalEnvelopingAlgebra K 𝔤) := Algebra.compHom _ (algebraMap k K)
  have : IsScalarTower k K (UniversalEnvelopingAlgebra K 𝔤) := .of_algebraMap_eq' rfl
  let φ : L →ₗ⁅k⁆ UniversalEnvelopingAlgebra K 𝔤 :=
    { (ι K : 𝔤 →ₗ⁅K⁆ _).toLinearMap.restrictScalars k ∘ₗ j with
      map_lie' {x y} := by simp [hj] }
  have hφ (x : L) : φ x = ι K (j x) := rfl
  refine (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι K _).2 fun x ↦ ?_
  have hx : x ∈ Submodule.span K (Set.range j) := hspan ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    simpa only [hφ] using
      commute_iff_lie_eq.1 (hinv.commute_sum_map_mul_map_dualBasis hB φ b x).symm
  | zero => rw [map_zero, lie_zero]
  | add x y _ _ hx hy => rw [map_add, lie_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, lie_smul, hx, smul_zero]

namespace TauCeti

universe u v

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L]

/-! ### The Casimir element -/

variable [FiniteDimensional K L]

variable (K L) in
/-- Multiplying two canonical Lie generators of `U(L)`, as a `K`-bilinear map.  The Casimir element
is the value of this map on `∑ᵢ xᵢ ⊗ yᵢ`. -/
private noncomputable def genMul :
    L →ₗ[K] L →ₗ[K] UniversalEnvelopingAlgebra K L :=
  (LinearMap.mul K (UniversalEnvelopingAlgebra K L)).compl₁₂
    (ι K).toLinearMap (ι K).toLinearMap

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
private theorem genMul_apply (x y : L) : genMul K L x y = ι K x * ι K y := by
  simp only [genMul, LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LinearMap.mul_apply']

variable (K L) in
/-- **The Casimir element** `Ω = ∑ᵢ xᵢ yᵢ ∈ U(L)` of a Lie algebra with nondegenerate Killing
form, built from a basis `x` of `L` and the basis `y` dual to it under the Killing form.

The definition names a particular basis, but the element does not depend on it:
`TauCeti.casimirElement_eq_sum` evaluates `Ω` against an arbitrary basis. -/
noncomputable def casimirElement : UniversalEnvelopingAlgebra K L :=
  ∑ i, ι K (Module.finBasis K L i) * ι K (killingDualBasis (Module.finBasis K L) i)

/-- **The Casimir element is `∑ᵢ xᵢ yᵢ` for every basis `x` of `L`** and its Killing-dual basis
`y`, so the basis chosen in the definition is immaterial. -/
theorem casimirElement_eq_sum {ι' : Type*} [DecidableEq ι'] [Fintype ι']
    (b : Module.Basis ι' K L) :
    casimirElement K L = ∑ i, ι K (b i) * ι K (killingDualBasis b i) := by
  simp only [casimirElement, ← genMul_apply]
  exact (genMul K L).sum_apply_dualBasis_eq _ (Module.finBasis K L) b

/-- **The Casimir element acts by zero on a module with trivial action.** Every summand
`xᵢ yᵢ` of `Ω` acts by a double bracket, and brackets vanish. -/
@[simp]
theorem representation_casimirElement_apply_eq_zero_of_isTrivial
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [LieModule.IsTrivial L M] (m : M) :
    UniversalEnvelopingAlgebra.representation K L M (casimirElement K L) m = 0 := by
  classical
  rw [casimirElement_eq_sum (Module.finBasis K L), map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp, UniversalEnvelopingAlgebra.representation_ι,
    UniversalEnvelopingAlgebra.representation_ι]
  simp [trivial_lie_zero]

/-- **The Casimir element commutes with every canonical Lie generator.**  This is the
case of the Killing form of
`LinearMap.BilinForm.lieInvariant.commute_sum_map_mul_map_dualBasis`. -/
theorem ι_mul_casimirElement (z : L) :
    ι K z * casimirElement K L = casimirElement K L * ι K z := by
  rw [casimirElement]
  exact ((traceForm_lieInvariant K L L).commute_sum_map_mul_map_dualBasis _ (ι K) _ z).eq

variable (K L) in
/-- **The Casimir element is central in `U(L)`.** This is the case of the Killing form of
`LinearMap.BilinForm.lieInvariant.sum_ι_mul_ι_dualBasis_mem_center`. -/
theorem casimirElement_mem_center :
    casimirElement K L ∈ Subalgebra.center K (UniversalEnvelopingAlgebra K L) := by
  rw [casimirElement]
  simpa only [LinearMap.id_apply] using
    (traceForm_lieInvariant K L L).sum_ι_mul_ι_dualBasis_mem_center
      (IsKilling.killingForm_nondegenerate K L) (j := LinearMap.id) (by simp) (by simp)
      (Module.finBasis K L)

/-- **The Casimir element commutes with the Lie action.**  This is the centrality of the Casimir
element, read on a module: the Casimir operator of a module is a homomorphism of Lie modules. -/
@[simp]
theorem representation_casimirElement_lie
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (x : L) (m : M) :
    UniversalEnvelopingAlgebra.representation K L M (casimirElement K L) ⁅x, m⁆ =
      ⁅x, UniversalEnvelopingAlgebra.representation K L M (casimirElement K L) m⁆ :=
  UniversalEnvelopingAlgebra.representation_lie_of_mem_center K L M
    (casimirElement_mem_center K L) x m

/-- **The Casimir operator is natural in the module.**  A homomorphism of Lie modules intertwines
the two Casimir operators, being equivariant for the whole enveloping algebra.  This is
`TauCeti.UniversalEnvelopingAlgebra.map_representation`, which carries the `simp` attribute, at the
Casimir element. -/
theorem map_representation_casimirElement
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
    (f : M →ₗ⁅K,L⁆ N) (m : M) :
    f (UniversalEnvelopingAlgebra.representation K L M (casimirElement K L) m) =
      UniversalEnvelopingAlgebra.representation K L N (casimirElement K L) (f m) :=
  UniversalEnvelopingAlgebra.map_representation K L M N f (casimirElement K L) m

end TauCeti
