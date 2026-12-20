/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.OneStrand
public import TauCeti.LowDimTopology.Bordered.Torus.TypeA
public import TauCeti.LowDimTopology.Bordered.Torus.TypeD
import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Maslov

/-!
# Gradings of the solid-torus modules over the torus algebra

The torus algebra is the summand with one strand of the algebra of the genus-one pointed matched
circle, whose points `0, 1, 2, 3` are matched as `{0, 2}` and `{1, 3}`; its chords are
`ρ₁ = (0 ↦ 1)`, `ρ₂ = (1 ↦ 2)`, `ρ₃ = (2 ↦ 3)`, `ρ₁₂ = (0 ↦ 2)`, `ρ₂₃ = (1 ↦ 3)` and
`ρ₁₂₃ = (0 ↦ 3)`. It is graded by the grading group `G = StrandGradingGroup (Fin 4)`
(`TauCeti.StrandsAlgebra.matchedSummandGradedPart`), with the central element `λ` and the
differential of degree `λ⁻¹`. This is the ambient extension in which all chord gradings lie; it
contains the group `G'(4)` of Lipshitz, Ozsváth and Thurston as its subgroup
`TauCeti.StrandGradingGroup.gPrime`. This file grades the type `D` structures of
`TauCeti.LowDimTopology.Bordered.Torus.TypeD` and the type `A` modules of
`TauCeti.LowDimTopology.Bordered.Torus.TypeA`, and reads off the gradings of their pairings.

A type `D` structure is graded by a `G`-set `T` through a map `gr` on its generators when each
arrow `x → y` labelled `a` has `gr(a) • gr y = λ⁻¹ • gr x`. Around a loop of arrows these
conditions say that an element of `G` fixes a grading, which is why the grading sets are `G`-sets
of cosets of cyclic subgroups of `G` rather than `G` itself:

* `δ¹ x = ρ₁₂ ⊗ x` is graded with `x` in any degree `t` fixed by `λ gr(ρ₁₂)`
  (`TauCeti.StrandsAlgebra.coeff_torusRho₁₂TypeD_mem_homogeneousMatrices`), and likewise
  `δ¹ y = ρ₂₃ ⊗ y` with `λ gr(ρ₂₃)`;
* its bounded model, with generators `y₁, x, y₂`, is graded by the same condition, with `x` in
  degree `t`, `y₁` in degree `gr(ρ₁)⁻¹ t` and `y₂` in degree `λ⁻¹ gr(ρ₁)⁻¹ t`
  (`TauCeti.StrandsAlgebra.torusBoundedRho₁₂Grading`);
* the chain `torusChainTypeD n`, whose arrows form one loop through `x, γ₀` and `x, γₙ, …, γ₀`, is
  graded with `x` in a degree `t` fixed by `gr(ρ₃) (λ gr(ρ₂₃))ⁿ gr(ρ₁)⁻¹`, and `γₗ` in degree
  `(λ gr(ρ₂₃))ˡ λ⁻¹ gr(ρ₁)⁻¹ t` (`TauCeti.StrandsAlgebra.torusChainGrading`).

The type `A` modules of solid tori are modules of three points
(`TauCeti.StrandsAlgebra.isGraded_threePointTypeA`): `torusRho₂Rho₁TypeA` is graded with its
generator in any degree `s₀` fixed by `λ gr(ρ₂) gr(ρ₁)`, and `torusRho₃Rho₂TypeA` with `λ gr(ρ₃)
gr(ρ₂)`. By `TauCeti.TypeDStructure.typeABoxDifferential_mem_boxGradedPart` the box tensor
products are then graded by the balanced product `S ×_G T` of the grading sets, with differential
of degree `λ⁻¹`, and the generator `x` of the type `D` structure, standing for `1 ⊗ x`, has degree
`⟦s₀, gr x⟧` (`TauCeti.single_mem_boxGradedPart_concentratedGradedPart`). The powers of `λ` act on
`S ×_G T`; the orbits play the role of the `Spinᶜ` structures of the closed manifold, and within
an orbit the exponent of `λ` is the relative Maslov grading. With the canonical grading sets, the
cosets of the cyclic subgroups above with the coset of `1` as base point:

* **`S¹ × S²`.** In the pairing of `torusRho₂Rho₁TypeA` with the bounded model of `δ¹ x = ρ₁₂ ⊗ x`,
  whose homology is free on `y₁` and `y₂`, the degree of `y₂` is `λ⁻¹` times that of `y₁`, and
  `λᵏ` fixes the degree of `y₁` only for `k = 0`
  (`TauCeti.StrandsAlgebra.zpow_smul_mk_torusBoundedRho₁₂Grading_eq_iff`). So the two generators
  lie in the same orbit, at relative Maslov grading exactly `1`, as for `HF̂(S¹ × S²)`.
* **`L(n + 1, 1)`.** In the pairing of `torusRho₂Rho₁TypeA` with `torusChainTypeD n`, whose
  homology is free on `γ₀, …, γₙ`, no power of `λ` carries the degree of `γₗ` to that of `γₗ'`
  for `l ≠ l'` (`TauCeti.StrandsAlgebra.eq_of_zpow_smul_mk_torusChainGrading_eq`): the `n + 1`
  generators lie in `n + 1` distinct orbits, as the generators of `HF̂(L(n + 1, 1))` lie in its
  `n + 1` `Spinᶜ` structures.

Both computations take boundaries in `G`: the boundary of an element of a coset of the cyclic
subgroup is a multiple of the boundary of its generator, and for `S¹ × S²` the Maslov components of
`gr(ρ₁) gr(ρ₁₂) gr(ρ₁)⁻¹ = λ gr(ρ₁₂)` and `λ gr(ρ₂) gr(ρ₁) = gr(ρ₁₂)` finish the argument. These
are computations with the algebraic modules and structures: identifying their gradings with the
`Spinᶜ` structures and Maslov gradings of the Floer homology of the glued manifolds is not part of
this file.

## Main definitions

* `TauCeti.StrandsAlgebra.torusBoundedRho₁₂Grading`: the grading of the bounded model of
  `δ¹ x = ρ₁₂ ⊗ x`.
* `TauCeti.StrandsAlgebra.torusChainGrading`: the grading of the chain `torusChainTypeD n`.

## Main results

* `TauCeti.StrandsAlgebra.oneStrandChord_mem_iSup`,
  `TauCeti.StrandsAlgebra.smul_oneStrandChord_mem_iSup`: a chord, or a multiple of it, is a
  coefficient of degree `λ⁻¹` between generators whose degrees it relates.
* `TauCeti.StrandsAlgebra.coeff_torusRho₁₂TypeD_mem_homogeneousMatrices`,
  `TauCeti.StrandsAlgebra.coeff_torusRho₂₃TypeD_mem_homogeneousMatrices`,
  `TauCeti.StrandsAlgebra.coeff_torusBoundedRho₁₂TypeD_mem_homogeneousMatrices`,
  `TauCeti.StrandsAlgebra.coeff_torusChainTypeD_mem_homogeneousMatrices`: the gradings of the type
  `D` structures.
* `TauCeti.StrandsAlgebra.isGraded_torusRho₂Rho₁TypeA`,
  `TauCeti.StrandsAlgebra.isGraded_torusRho₃Rho₂TypeA`: the gradings of the solid-torus type `A`
  modules.
* `TauCeti.StrandsAlgebra.zpow_smul_mk_torusBoundedRho₁₂Grading_eq_iff`: the generators of the
  pairing for `S¹ × S²` have relative Maslov grading `1`.
* `TauCeti.StrandsAlgebra.eq_of_zpow_smul_mk_torusChainGrading_eq`: the generators of the pairing
  for `L(n + 1, 1)` lie in `n + 1` distinct orbits of `λ`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by `G`-sets and of the box tensor product), §3.3 (the grading of the algebra) and
  §11.2 (the gradings of the solid-torus modules, by cosets of cyclic subgroups).
-/

public section

noncomputable section

namespace TauCeti

/-- The form `L` on the boundaries of the points `0, 1, 2, 3`, written out. -/
theorem StrandGradingGroup.linking_fin_four (δ δ' : Fin 4 → ℤ) :
    linking δ δ' = -((δ 0 : ℚ) * δ' 0 / 2) - δ 1 * (δ' 0 + δ' 1 / 2) -
      δ 2 * (δ' 0 + δ' 1 + δ' 2 / 2) - δ 3 * (δ' 0 + δ' 1 + δ' 2 + δ' 3 / 2) := by
  simp [linking_apply, pointMultiplicity_apply, Fin.sum_univ_four, Finset.sum_filter]
  ring

namespace StrandsAlgebra

open StrandDiagram StrandGradingGroup PointedMatchedCircle

variable {T : Type*} [MulAction (StrandGradingGroup (Fin 4)) T]

/-! ### Gradings of the type `D` structures -/

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- A chord of grading `g` with `g • t' = λ⁻¹ • t` is a coefficient of degree `λ⁻¹` from a
generator of degree `t` to one of degree `t'`. -/
theorem oneStrandChord_mem_iSup {u v : Fin 4} (h : u < v) {t t' : T}
    (ht : (single u v h.le).grading • t' = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t) :
    oneStrandChord R genusOne.pair h ∈
      ⨆ g : {g : StrandGradingGroup (Fin 4) //
          g • t' = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t},
        matchedSummandGradedPart R genusOne.pair 1 g.val :=
  Submodule.mem_iSup_of_mem ⟨_, ht⟩ (oneStrandChord_mem_matchedSummandGradedPart _ h)

/-- A multiple `c • ρ_uv` of a chord is a coefficient of degree `λ⁻¹` from a generator of degree
`t` to one of degree `t'` when `gr(ρ_uv) • t' = λ⁻¹ • t` holds as soon as `c ≠ 0`. -/
theorem smul_oneStrandChord_mem_iSup {u v : Fin 4} (h : u < v) {t t' : T} (c : R)
    (ht : c ≠ 0 →
      (single u v h.le).grading • t' = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t) :
    c • oneStrandChord R genusOne.pair h ∈
      ⨆ g : {g : StrandGradingGroup (Fin 4) //
          g • t' = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t},
        matchedSummandGradedPart R genusOne.pair 1 g.val := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ c (oneStrandChord_mem_iSup R h (ht hc))

end CommSemiring

variable (R : Type*) [CommRing R]

/-- A one-generator type `D` structure whose arrow is labelled by the chord `ρ_uv` is graded with
its generator in any degree `t` fixed by `λ gr(ρ_uv)`. -/
private theorem coeff_mem_homogeneousMatrices_of_eq_oneStrandChord
    {D : Matrix Unit Unit (matchedSummand R genusOne.pair 1)} {u v : Fin 4} (h : u < v)
    (hD : ∀ x y, D x y = oneStrandChord R genusOne.pair h) {t : T}
    (ht : (lambda * (single u v h.le).grading) • t = t) :
    D ∈ homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1) (fun _ ↦ t) (fun _ ↦ t)
      lambda⁻¹ := by
  refine mem_homogeneousMatrices_iff.2 fun x y ↦ ?_
  rw [hD]
  refine oneStrandChord_mem_iSup R _ ?_
  conv_rhs => rw [← ht]
  rw [smul_smul, inv_mul_cancel_left]

/-- **The grading of `δ¹ x = ρ₁₂ ⊗ x`**: it is graded with its generator in any degree `t`
fixed by `λ gr(ρ₁₂)`. -/
theorem coeff_torusRho₁₂TypeD_mem_homogeneousMatrices {t : T}
    (ht : (lambda * (single (0 : Fin 4) 2 (by decide)).grading) • t = t) :
    (torusRho₁₂TypeD R).coeff ∈
      homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1) (fun _ ↦ t) (fun _ ↦ t)
        lambda⁻¹ :=
  coeff_mem_homogeneousMatrices_of_eq_oneStrandChord R _ (torusRho₁₂TypeD_coeff R) ht

/-- **The grading of `δ¹ y = ρ₂₃ ⊗ y`**: it is graded with its generator in any degree `t`
fixed by `λ gr(ρ₂₃)`. -/
theorem coeff_torusRho₂₃TypeD_mem_homogeneousMatrices {t : T}
    (ht : (lambda * (single (1 : Fin 4) 3 (by decide)).grading) • t = t) :
    (torusRho₂₃TypeD R).coeff ∈
      homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1) (fun _ ↦ t) (fun _ ↦ t)
        lambda⁻¹ :=
  coeff_mem_homogeneousMatrices_of_eq_oneStrandChord R _ (torusRho₂₃TypeD_coeff R) ht

/-- The grading of the bounded model of `δ¹ x = ρ₁₂ ⊗ x`, with generators `y₁, x, y₂`: `x` in
degree `t`, `y₁` in degree `gr(ρ₁)⁻¹ t` and `y₂` in degree `λ⁻¹ gr(ρ₁)⁻¹ t`. -/
def torusBoundedRho₁₂Grading (t : T) : Fin 3 → T :=
  ![(single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t, t,
    (lambda⁻¹ : StrandGradingGroup (Fin 4)) • (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t]

@[simp]
theorem torusBoundedRho₁₂Grading_zero (t : T) :
    torusBoundedRho₁₂Grading t 0 = (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t :=
  (rfl)

@[simp]
theorem torusBoundedRho₁₂Grading_one (t : T) : torusBoundedRho₁₂Grading t 1 = t :=
  (rfl)

@[simp]
theorem torusBoundedRho₁₂Grading_two (t : T) :
    torusBoundedRho₁₂Grading t 2 =
      (lambda⁻¹ : StrandGradingGroup (Fin 4)) • (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t :=
  (rfl)

/-- **The grading of the bounded model** of `δ¹ x = ρ₁₂ ⊗ x`: when `λ gr(ρ₁₂)` fixes `t`, it is
graded by `torusBoundedRho₁₂Grading t`, as `δ¹ x = ρ₁₂ ⊗ x` is graded with `x` in degree `t`. -/
theorem coeff_torusBoundedRho₁₂TypeD_mem_homogeneousMatrices {t : T}
    (ht : (lambda * (single (0 : Fin 4) 2 (by decide)).grading) • t = t) :
    (torusBoundedRho₁₂TypeD R).coeff ∈
      homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1)
        (torusBoundedRho₁₂Grading t) (torusBoundedRho₁₂Grading t) lambda⁻¹ := by
  -- The arrow `y₁ → x` labelled `ρ₂`: `λ gr(ρ₁) gr(ρ₂)` fixes `t`.
  have h₂ : (single (1 : Fin 4) 2 (by decide)).grading • t =
      (lambda⁻¹ : StrandGradingGroup (Fin 4)) • (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t
      := by
    conv_rhs => rw [← ht]
    rw [grading_single_eq_mul (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2),
      mul_smul, mul_smul, ← smul_lambda_inv_smul_comm, inv_smul_smul, inv_smul_smul]
  -- The arrow `x → y₂` labelled `ρ₁`.
  have h₁ : (single (0 : Fin 4) 1 (by decide)).grading •
      (lambda⁻¹ : StrandGradingGroup (Fin 4)) • (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t =
        (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t := by
    rw [smul_lambda_inv_smul_comm, smul_inv_smul]
  refine mem_homogeneousMatrices_iff.2 fun x y ↦ ?_
  fin_cases x <;> fin_cases y <;>
    simp only [torusBoundedRho₁₂TypeD_coeff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  all_goals try exact zero_mem _
  · exact oneStrandChord_mem_iSup R _ h₂
  · -- The arrow `y₁ → y₂` labelled `ι₁`, of grading `1`.
    exact Submodule.mem_iSup_of_mem ⟨1, one_smul _ _⟩
      (oneStrandIdem_mem_matchedSummandGradedPart _ _)
  · exact oneStrandChord_mem_iSup R _ h₁

/-- The grading of the chain `torusChainTypeD n`: `x` in degree `t`, and `γₗ` in degree
`(λ gr(ρ₂₃))ˡ λ⁻¹ gr(ρ₁)⁻¹ t`. -/
def torusChainGrading (n : ℕ) (t : T) : Option (Fin (n + 1)) → T
  | none => t
  | some l => ((lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ (l : ℕ) *
      (lambda⁻¹ * (single (0 : Fin 4) 1 (by decide)).grading⁻¹)) • t

@[simp]
theorem torusChainGrading_none (n : ℕ) (t : T) : torusChainGrading n t none = t :=
  (rfl)

@[simp]
theorem torusChainGrading_some (n : ℕ) (t : T) (l : Fin (n + 1)) :
    torusChainGrading n t (some l) =
      ((lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ (l : ℕ) *
        (lambda⁻¹ * (single (0 : Fin 4) 1 (by decide)).grading⁻¹)) • t :=
  (rfl)

/-- **The grading of the chain** `torusChainTypeD n`: when `gr(ρ₃) (λ gr(ρ₂₃))ⁿ gr(ρ₁)⁻¹` fixes
`t`, it is graded by `torusChainGrading n t`. The condition closes the loop of arrows
`x → γₙ → ⋯ → γ₀` and `x → γ₀`. -/
theorem coeff_torusChainTypeD_mem_homogeneousMatrices (n : ℕ) {t : T}
    (ht : ((single (2 : Fin 4) 3 (by decide)).grading *
      (lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ n *
        (single (0 : Fin 4) 1 (by decide)).grading⁻¹) • t = t) :
    (torusChainTypeD R n).coeff ∈
      homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1)
        (torusChainGrading n t) (torusChainGrading n t) lambda⁻¹ := by
  refine mem_homogeneousMatrices_iff.2 fun x y ↦ ?_
  rcases x with _ | l <;> rcases y with _ | l'
  · rw [torusChainTypeD_coeff_none_right]
    exact zero_mem _
  · rw [torusChainTypeD_coeff_none_some]
    refine add_mem ?_ ?_ <;> split_ifs with hl
    · -- The arrow `x → γ₀` labelled `ρ₁`.
      refine oneStrandChord_mem_iSup R _ ?_
      rw [torusChainGrading_some, torusChainGrading_none, hl, Fin.val_zero, pow_zero, one_mul,
        mul_smul, smul_lambda_inv_smul_comm, smul_inv_smul]
    · exact zero_mem _
    · -- The arrow `x → γₙ` labelled `ρ₃`, which closes the loop.
      refine oneStrandChord_mem_iSup R _ ?_
      rw [torusChainGrading_some, torusChainGrading_none, hl, Fin.val_last]
      conv_rhs => rw [← ht]
      rw [mul_smul, mul_smul, smul_lambda_inv_smul_comm, smul_lambda_inv_smul_comm, mul_smul,
        mul_smul]
    · exact zero_mem _
  · rw [torusChainTypeD_coeff_none_right]
    exact zero_mem _
  · -- The arrow `γₗ'₊₁ → γₗ'` labelled `ρ₂₃`.
    rw [torusChainTypeD_coeff_some_some]
    split_ifs with hl
    · refine oneStrandChord_mem_iSup R _ ?_
      rw [torusChainGrading_some, torusChainGrading_some, hl, pow_succ', smul_smul, smul_smul,
        mul_assoc, mul_assoc, inv_mul_cancel_left]
    · exact zero_mem _

/-! ### Gradings of the solid-torus type `A` modules -/

variable {R} [CharP R 2] {S : Type*} [MulAction (StrandGradingGroup (Fin 4)) S]

/-- **The grading of the solid-torus module** with `m_{n+3}(x, ρ₂, ρ₁₂, …, ρ₁₂, ρ₁) = x`: it is
graded with its generator in any degree `s₀` fixed by `λ gr(ρ₂) gr(ρ₁)`. -/
theorem isGraded_torusRho₂Rho₁TypeA {s₀ : S}
    (hs₀ : (lambda * (single (1 : Fin 4) 2 (by decide)).grading *
      (single (0 : Fin 4) 1 (by decide)).grading) • s₀ = s₀) :
    (torusRho₂Rho₁TypeA R).IsGraded (matchedSummandGradedPart R genusOne.pair 1)
      (concentratedGradedPart R s₀) lambda⁻¹ := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA]
  exact isGraded_threePointTypeA hs₀

/-- **The grading of the solid-torus module** with `m_{n+3}(x, ρ₃, ρ₂₃, …, ρ₂₃, ρ₂) = x`: it is
graded with its generator in any degree `s₀` fixed by `λ gr(ρ₃) gr(ρ₂)`. -/
theorem isGraded_torusRho₃Rho₂TypeA {s₀ : S}
    (hs₀ : (lambda * (single (2 : Fin 4) 3 (by decide)).grading *
      (single (1 : Fin 4) 2 (by decide)).grading) • s₀ = s₀) :
    (torusRho₃Rho₂TypeA R).IsGraded (matchedSummandGradedPart R genusOne.pair 1)
      (concentratedGradedPart R s₀) lambda⁻¹ := by
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA]
  exact isGraded_threePointTypeA hs₀

/-- The powers of `c = λ gr(ρ₂) gr(ρ₁)`, the element whose fixed points grade the solid-torus
module `torusRho₂Rho₁TypeA`: `cʲ` has Maslov component `-j / 2` and boundary `j ([2] - [0])`. -/
theorem lambda_mul_grading_one_two_mul_grading_zero_one_zpow (j : ℤ) :
    ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 2 (by decide)).grading *
      (single (0 : Fin 4) 1 (by decide)).grading) ^ j =
        StrandGradingGroup.mk (-j / 2) (j • (Pi.single 2 1 - Pi.single 0 1)) := by
  rw [grading_single (by decide), grading_single (by decide)]
  ext i
  · simp [linking_fin_four]
    ring
  · fin_cases i <;> simp

/-! ### The gradings of the pairings -/

/-- **The pairing for `S¹ × S²` has relative Maslov grading `1`.** Grade `torusRho₂Rho₁TypeA` by
a set `S` and the bounded model of `δ¹ x = ρ₁₂ ⊗ x` by a set `T` in which the stabilizers of the
degrees `s₀` and `t` lie in the subgroups generated by `λ gr(ρ₂) gr(ρ₁)` and by `λ gr(ρ₁₂)`, as
for the canonical grading sets of cosets of these subgroups. The generators `y₁` and `y₂` of the
homology of the pairing have degrees `⟦s₀, gr y₁⟧` and `λ⁻¹ ⟦s₀, gr y₁⟧`; this theorem says that
`λᵏ` fixes the degree of `y₁` only for `k = 0`, so their relative Maslov grading is exactly `1`. -/
theorem zpow_smul_mk_torusBoundedRho₁₂Grading_eq_iff {s₀ : S} {t : T}
    (hs₀ : MulAction.stabilizer (StrandGradingGroup (Fin 4)) s₀ ≤ Subgroup.zpowers (lambda *
      (single (1 : Fin 4) 2 (by decide)).grading * (single (0 : Fin 4) 1 (by decide)).grading))
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers (lambda * (single (0 : Fin 4) 2 (by decide)).grading)) (k : ℤ) :
    (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^ k •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (torusBoundedRho₁₂Grading t 0) =
      BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (torusBoundedRho₁₂Grading t 0) ↔
        k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero, one_smul]⟩
  rw [torusBoundedRho₁₂Grading_zero] at h
  -- Some `ρ₁ λ⁻ᵏ (λ gr(ρ₂) ρ₁)ᵐ ρ₁⁻¹`, which fixes `t`, is a power `(λ ρ₁₂)ʲ`.
  obtain ⟨m, j, hj⟩ := BalancedProduct.exists_zpow_eq_of_center_smul_mk_eq hs₀ ht h
  rw [inv_inv, Subgroup.coe_zpow] at hj
  set ρ₁ := (single (0 : Fin 4) 1 (by decide)).grading
  set ρ₁₂ := (single (0 : Fin 4) 2 (by decide)).grading
  -- Since `λ gr(ρ₂) gr(ρ₁) = ρ₁₂` and `ρ₁ ρ₁₂ ρ₁⁻¹ = λ ρ₁₂`, this reads `(λ ρ₁₂)ʲ = λ⁻ᵏ (λ ρ₁₂)ᵐ`.
  have hconj : ρ₁ * ρ₁₂ * ρ₁⁻¹ = lambda * ρ₁₂ := by
    rw [grading_single_mul_grading_single_eq_lambda_mul (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2), mul_inv_cancel_right]
  rw [lambda_mul_grading_single_mul_grading_single (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2),
    (((commute_lambda ρ₁).zpow_left k).inv_left.symm).left_comm, ← mul_assoc ρ₁, ← conj_zpow,
    hconj] at hj
  have key : (lambda ^ k)⁻¹ = (lambda * ρ₁₂) ^ (j - m) := by
    rw [zpow_sub, hj, mul_inv_cancel_right]
  -- The boundaries at `2` give `j = m`, and then the Maslov components give `k = 0`.
  have hb : 0 = j - m := by
    simpa [ρ₁₂, grading_single] using congrArg (fun g ↦ g.boundary 2) key
  rw [← hb, zpow_zero, inv_eq_one, lambda_zpow] at key
  have hk : (k : ℚ) = 0 := by simpa using congrArg StrandGradingGroup.maslov key
  exact_mod_cast hk

/-- **The pairing for `L(n + 1, 1)` separates its generators into `n + 1` orbits.** Grade
`torusRho₂Rho₁TypeA` by a set `S` and the chain `torusChainTypeD n` by a set `T` in which the
stabilizers of the degrees `s₀` and `t` lie in the subgroups generated by `λ gr(ρ₂) gr(ρ₁)` and by
`gr(ρ₃) (λ gr(ρ₂₃))ⁿ gr(ρ₁)⁻¹`, as for the canonical grading sets of cosets of these subgroups.
If a power of `λ` carries the degree `⟦s₀, gr γₗ⟧` of the generator `γₗ` of the homology of the
pairing to the degree of `γₗ'`, then `l = l'`. -/
theorem eq_of_zpow_smul_mk_torusChainGrading_eq {n : ℕ} {s₀ : S} {t : T}
    (hs₀ : MulAction.stabilizer (StrandGradingGroup (Fin 4)) s₀ ≤ Subgroup.zpowers (lambda *
      (single (1 : Fin 4) 2 (by decide)).grading * (single (0 : Fin 4) 1 (by decide)).grading))
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers ((single (2 : Fin 4) 3 (by decide)).grading *
        (lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ n *
          (single (0 : Fin 4) 1 (by decide)).grading⁻¹))
    {l l' : Fin (n + 1)} {k : ℤ}
    (h : (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^ k •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (torusChainGrading n t (some l)) =
      BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (torusChainGrading n t (some l'))) :
    l = l' := by
  rw [torusChainGrading_some, torusChainGrading_some] at h
  set c := lambda * (single (1 : Fin 4) 2 (by decide)).grading *
    (single (0 : Fin 4) 1 (by decide)).grading
  set X : ℕ → StrandGradingGroup (Fin 4) := fun l ↦
    (lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ l *
      (lambda⁻¹ * (single (0 : Fin 4) 1 (by decide)).grading⁻¹) with hX
  -- Some `X l⁻¹ λ⁻ᵏ cᵐ X l'`, which fixes `t`, is a power of the generator of the stabilizer.
  -- Comparing the coefficients of `3` in the boundaries gives `l' - l = j (n + 1)`.
  obtain ⟨m, j, hj⟩ := BalancedProduct.exists_zpow_eq_of_center_smul_mk_eq hs₀ ht h
  rw [Subgroup.coe_zpow] at hj
  have hb : j * (1 + n) = -((l : ℕ) : ℤ) + (l' : ℕ) := by
    simpa [hX, c, grading_single] using congrArg (fun g ↦ g.boundary 3) hj
  have hl := l.isLt
  have hl' := l'.isLt
  obtain rfl : j = 0 := by
    rcases lt_trichotomy j 0 with hj | hj | hj
    · nlinarith
    · exact hj
    · nlinarith
  exact Fin.ext (by omega)

end StrandsAlgebra

end TauCeti
