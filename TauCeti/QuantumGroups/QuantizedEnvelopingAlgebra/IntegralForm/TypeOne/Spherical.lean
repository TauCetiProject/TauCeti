/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Pivotal
public import TauCeti.QuantumGroups.RootOfUnity.QuantumDimension.Trace
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Trace

/-!
# The spherical category of type-1 modules

Let `Rep_q(G)` be the category of finite-dimensional type-1 modules over the specialized integral
form `U_k`, over a field `k` for which `U_k` is a Hopf algebra
(`IsIntegralFormTensorSeparated D k`), at any `q ∈ kˣ`. A coweight `y` with `⟨αᵢ, y⟩ = 2dᵢ` for
every simple root `αᵢ` gives it a pivotal structure (`TypeOneModuleCat.pivotalCategory`), for which
the left and right traces of `f : M ⟶ M` are the traces of `K_y f` and `K_(-y) f`.

The trace of `K_y f` depends only on the orbit of `y` under the Weyl group
(`SatisfiesWeightLaws.trace_specializedK_weylGroup_comp`). So the pivotal structure is spherical if
some element `u` of the Weyl group sends `y` to `-y`, and more generally if `q^⟨μ, uy + y⟩ = 1` for
every weight `μ`. In finite type the longest element sends `2ρ` to `-2ρ`, so `Rep_q(G)` is spherical
for `y = 2ρ`, at every `q`, roots of unity included. The quantum dimension of an object whose
character is the Weyl character `χ(λ)` is then the quantum Weyl dimension `d_λ(q)`. That the Weyl
module `Δ(λ)` has this character is not proved here.

The condition on `u` cannot be omitted. For the datum with `X = Y = ℤ` and no simple roots, every
`y` satisfies the condition on the simple roots. For `y = 1`, the one-dimensional module of weight
`1` has left dimension `q` and right dimension `q⁻¹`, which differ unless `q² = 1`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.sphericalCategory`: `Rep_q(G)` is spherical
  if `q^⟨μ, uy + y⟩ = 1` for some `u` in the Weyl group and all weights `μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.sphericalCategory_of_isFiniteType`:
  `Rep_q(G)` is spherical in finite type, for `y = 2ρ`.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.quantumDim_eq_smul_qWeylDimension`: an object
  of character `χ(λ)` has quantum dimension `d_λ(q)`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, Section 4.7.
* `TauCeti.QuantumGroups.UqSl2.Pivotal`: the rank-one precedent in this library, for all
  finite-dimensional `UqSl2 q`-modules over `ℂ`.
-/

public section

open CategoryTheory MonoidalCategory LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] {D : CartanDatum ι X Y} (k : Type u) [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k] {y : Y}

/-- **`Rep_q(G)` is spherical** for the pivotal structure of a coweight `y` with `⟨αᵢ, y⟩ = 2dᵢ` for
all `i`, if there is an element `u` of the Weyl group with `q^⟨μ, uy + y⟩ = 1` for every weight `μ`.
This holds in particular if `uy = -y`. -/
theorem sphericalCategory (hy : ∀ i, D.pairing (D.root i) y = 2 * D.symmetrizer i)
    (u : D.weylGroup)
    (hu : ∀ μ, laurentParameter k ^ D.pairing μ ((u : Y ≃ₗ[ℤ] Y) y + y) = 1) :
    letI := pivotalCategory k hy
    SphericalCategory (TypeOneModuleCat D k) := by
  let := pivotalCategory k hy
  refine ⟨fun {M} f => ?_⟩
  have h := M.satisfiesWeightLaws_grading
  rw [leftTrace_eq_smul hy, rightTrace_eq_smul hy, ← h.trace_specializedK_weylGroup_comp _ u,
    h.trace_specializedK_comp (h.isHomogeneous h _),
    h.trace_specializedK_comp (h.isHomogeneous h _)]
  refine congrArg (· • _) (finsum_congr fun μ => ?_)
  have hμ := hu μ
  rw [map_add, zpow_add₀ (laurentParameter_ne_zero k)] at hμ
  rw [map_neg, zpow_neg, eq_inv_of_mul_eq_one_left hμ]

/-- **`Rep_q(G)` is spherical in finite type**, at every `q ∈ kˣ`, for the pivotal structure of the
coweight `2ρ`. -/
theorem sphericalCategory_of_isFiniteType [Fintype ι] (hD : D.IsFiniteType) :
    letI := pivotalCategory k hD.isTwoRho_twoRho.pairing_root
    SphericalCategory (TypeOneModuleCat D k) :=
  sphericalCategory k _ hD.longestElement fun μ => by
    rw [hD.longestElement_twoRho, neg_add_cancel, map_zero, zpow_zero]

variable {k}

/-- In finite type, for the pivotal structure of the coweight `2ρ`, the quantum dimension of a
finite-dimensional type-1 module whose character is the Weyl character `χ(λ)` is the value `d_λ(q)`
of the quantum Weyl dimension. The character is a hypothesis: it is not proved here for the Weyl
module `Δ(λ)`. -/
theorem quantumDim_eq_smul_qWeylDimension [Fintype ι] (hD : D.IsFiniteType)
    {d : hD.toRealisation.idx → ℕ} (hd : hD.toRootPairing.IsSymmetrizer d)
    (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) {lam : X} (M : TypeOneModuleCat D k)
    (hχ : M.grading.formalCharacter = hD.toRootPairing.weylCharacter hD.base lam) :
    letI := pivotalCategory k hD.isTwoRho_twoRho.pairing_root
    haveI := sphericalCategory_of_isFiniteType k hD
    quantumDim M = algebraMap ℤ[T;T⁻¹] k (hD.toRootPairing.qWeylDimension hD.base d lam) •
      𝟙 (𝟙_ (TypeOneModuleCat D k)) := by
  let := pivotalCategory k hD.isTwoRho_twoRho.pairing_root
  have := sphericalCategory_of_isFiniteType k hD
  rw [quantumDim_eq_leftDim, leftDim_eq_smul hD.isTwoRho_twoRho.pairing_root,
    M.satisfiesWeightLaws_grading.trace_specializedK_twoRho_eq_qWeylDimension hD hd hs hχ]

end TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat
