/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.Drinfeld.Eisenstein
public import TauCeti.LinearAlgebra.Eigenspace.Action
public import TauCeti.RingTheory.AdjoinRoot.Pi
public import TauCeti.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.TensorProduct.Generators

import TauCeti.AlgebraicGeometry.LocalModel.Eisenstein.Polynomial
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Pi
import TauCeti.RingTheory.AdjoinRoot.QuotientSpan
import TauCeti.RingTheory.Flat.Rank.Basic
import TauCeti.RingTheory.Grassmannian.Range

/-!
# The Rapoport–Zink moduli problem of a division algebra, with a determinant condition

Let `F` be a finite extension of a nonarchimedean local field `F₀`, and let `D` be the maximal order
of the division algebra of invariant `1 / n` over `F`. Rapoport and Zink define, over the ring of
integers `R` of a large enough extension of `F₀`, a moduli problem of quotients of `D` as a module
over the ring of integers `Z` of `F₀`, by a rank condition and the Eisenstein conditions. This file
states the variant with a determinant condition in place of the rank condition, and proves that this
variant is represented by the base change along `φ₀ : B → R` of the Drinfeld local model of `D` over
the ring of integers `B` of `F`. It is not proved here that the two moduli problems agree.

## The setting

Only the following properties of the rings are used. The ring `B` is `W[X] ⧸ (Q)` for a `Z`-algebra
`W`, and `ϖ` is the class of `X`; in the case above `W` is the ring of integers of the maximal
unramified subextension of `F / F₀`, `ϖ` is a uniformizer of `F` and `Q` is its minimal polynomial.
A finite family of maps `ψ i : W → R` induces an isomorphism `R ⊗[Z] W ≃ (ι → R)`. This holds for
the embeddings of `W` if `W / Z` is a finite étale Galois extension and `R` is a `W`-algebra
(`TauCeti.Algebra.IsFiniteEtaleTorsor.bijective_productLeftAlgHom_pi`). The structure map
`φ₀ : B → R` restricts to `ψ i₀` on `W`. The algebra `D` over `B` has a presentation
`Π c = σ(c) Π`, `Π ^ n = π`, `D = B' ⊕ B' Π ⊕ ⋯ ⊕ B' Π ^ (n - 1)`
(`TauCeti.CyclicAlgebraPresentation`), where `B'` has rank `n` over `B`. The determinant condition
is imposed on a finite family `b` in `B'`, which generates `B'` as a `B`-algebra and has `1` in the
`Z`-span of its image in `D`.

The rank function of Rapoport and Zink enters through monic polynomials `a i` over `R`: in their
notation `a i` is the product of the linear factors `X - φ(ϖ)` over the embeddings `φ` of `F` which
extend `ψ i` and at which the rank function has the value `n`. Its value at `φ₀` is `1`, and it is
`0` at the remaining embeddings. What is used is that `a i` divides `ψ i (Q)` for `i ≠ i₀`, and that
`a i₀ * (X - φ₀(ϖ))` divides `ψ i₀ (Q)`.

## The moduli problem

Over an `R`-algebra `A` a point (`TauCeti.AlgebraicGeometry.IsRapoportZinkDetPoint`) is a submodule
`N` of `A ⊗[Z] D` stable under left multiplication by `D`, whose quotient `L` is finite projective
of rank `n + n ^ 2 * ∑ᶠ i, deg (a i)`, such that the elements `b k` have a prescribed determinant
polynomial on `L`, and such that, for the submodules `L i` of `L` on which `W` acts through `ψ i`,

* `a i (ϖ)` is zero on `L i` for `i ≠ i₀`;
* `(a i₀ * (X - φ₀(ϖ))) (ϖ)` is zero on `L i₀`;
* `⋀ ^ (n + 1) (a i₀ (ϖ))` is zero on `L i₀`.

The last three are the Eisenstein conditions of Rapoport and Zink. Their rank condition, on the
ranks of the summands of `L` for the embeddings of the maximal unramified subring of `B'`, is
replaced by the determinant condition; the equivalence of the two is not proved here. The
determinant polynomial is `TauCeti.AlgebraicGeometry.rapoportZinkDetPoly`, which is defined by the
determinants on the quotients of `D` and `B'` that the polynomials `a i` and `φ₀` give. No formula
for it as a product over the embeddings is proved here.

The proof applies `TauCeti.AlgebraicGeometry.eisensteinHomEquiv` to the Eisenstein pair in
`B ⊗[Z] R` which the polynomials `a i` define. The scheme is
`TauCeti.AlgebraicGeometry.eisensteinModel R h b` for the ring `B` itself, so that
`TauCeti.AlgebraicGeometry.flat_eisensteinModel_hom`,
`TauCeti.AlgebraicGeometry.geometricallyReduced_eisensteinModel_hom`,
`TauCeti.AlgebraicGeometry.smooth_pullback_snd_eisensteinModel_hom`,
`TauCeti.AlgebraicGeometry.isNormalScheme_eisensteinModel_left` and
`TauCeti.AlgebraicGeometry.isProjectiveOver_eisensteinModel_left` apply to it, under the
hypotheses stated there.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsRapoportZinkDetPoint`: the moduli problem with the determinant
  condition.
* `TauCeti.AlgebraicGeometry.rapoportZinkDetPoly`: the determinant polynomial in it.
* `TauCeti.AlgebraicGeometry.rapoportZinkEisensteinHomEquiv`: the `A`-points of the Eisenstein
  model of `(B ⊗[Z] R) ⊗[B] D` are the Eisenstein points of the pair in `B ⊗[Z] R`.
* `TauCeti.AlgebraicGeometry.rapoportZinkDetHomEquiv`: the `A`-points of the base change to `R` of
  the Drinfeld local model are the points of the moduli problem over `A`.

## Main results

* `TauCeti.AlgebraicGeometry.isEisensteinPair_rapoportZink`: the Eisenstein pair in `B ⊗[Z] R`.
* `TauCeti.AlgebraicGeometry.isEisensteinPoint_iff_isRapoportZinkDetPoint`: comparison of the moduli
  problem with that of the Eisenstein points.
* `TauCeti.AlgebraicGeometry.isEisensteinPoint_rapoportZink_iff`: the case of `B ⊗[Z] R`.
* `TauCeti.AlgebraicGeometry.IsRapoportZinkDetPoint.map`: the points are stable under base change.
* `TauCeti.AlgebraicGeometry.rapoportZinkDetHomEquiv_apply_of_comp`: naturality in `A`.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Definitions 3.3 and 3.8 and §5 of
  [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module.Grassmannian LinearMap
open Polynomial (X C aeval)
open scoped Module.Grassmannian Polynomial

namespace TauCeti.AlgebraicGeometry

section Definition

variable {Z W B B' D R : Type u} [CommRing Z] [CommRing W] [CommRing B] [CommRing B'] [CommRing R]
  [Ring D] [Algebra Z W] [Algebra Z R] [Algebra W B] [Algebra B B'] [Algebra B D] [Algebra Z D]
  {σ : B' →ₐ[B] B'} {π : B} {n : ℕ} {κ ι : Type*} [Fintype κ]
  (h : CyclicAlgebraPresentation σ π n D) (b : κ → B') (ϖ : B) [Algebra B R]
  (ψ : ι → W →ₐ[Z] R) (i₀ : ι) (a : ι → R[X]) (P : MvPolynomial κ R)
  {A : Type u} [CommRing A] [Algebra R A] [Algebra Z A] {d : ℕ}

/-- **The Rapoport–Zink moduli problem with a determinant condition.** A submodule `N` of
`A ⊗[Z] D` with projective quotient `L` of rank `d` is a point if it is stable under left
multiplication by `D`, the elements `b k` have the determinant polynomial `P` on `L`, and the
Eisenstein conditions hold. The latter are conditions on the polynomials `a i` in the action of `ϖ`
on the components of `L`, that is, the submodules on which `W` acts through `ψ i`.

The determinant condition stands in place of the rank condition of Rapoport and Zink. It is not
proved here that the two are equivalent, for any `P`.

The last condition is stated for `a i₀ (ϖ)` as a map from the component to `L`. If the maps `ψ i`
split `W` over `R`, then the component is a direct summand which is stable under `ϖ`, so this is
the same as the condition for the induced endomorphism of the component. -/
structure IsRapoportZinkDetPoint (N : G(d, A ⊗[Z] D; A)) : Prop where
  /-- `N` is stable under left multiplication by `D`. -/
  mem_invtSubmodule (x : D) :
    N.toSubmodule ∈ Module.End.invtSubmodule ((mulLeft Z x).baseChange A)
  /-- The family `b` has the determinant polynomial `P` on the quotient by `N`. -/
  quotientDetPoly_eq :
    quotientDetPoly N (fun k ↦ mulLeft Z (h.ι (b k))) (fun _ ↦ mem_invtSubmodule _) =
      MvPolynomial.map (algebraMap R A) P
  /-- `a i (ϖ)` is zero on the component of `ψ i` for `i ≠ i₀`. -/
  aeval_eq_zero (i : ι) (hi : i ≠ i₀) (l : (A ⊗[Z] D) ⧸ N.toSubmodule)
    (hl : l ∈ RingHom.actionEigenspace
      ((N.toSubmodule.quotientLmul mem_invtSubmodule : D →+* Module.End A _).comp
        ((algebraMap B D).comp (algebraMap W B))) ((algebraMap R A).comp (ψ i : W →+* R))) :
    aeval (N.toSubmodule.quotientLmul mem_invtSubmodule (algebraMap B D ϖ)) (a i) l = 0
  /-- `(a i₀ * (X - φ₀(ϖ))) (ϖ)` is zero on the component of `ψ i₀`. -/
  aeval_mul_eq_zero (l : (A ⊗[Z] D) ⧸ N.toSubmodule)
    (hl : l ∈ RingHom.actionEigenspace
      ((N.toSubmodule.quotientLmul mem_invtSubmodule : D →+* Module.End A _).comp
        ((algebraMap B D).comp (algebraMap W B))) ((algebraMap R A).comp (ψ i₀ : W →+* R))) :
    aeval (N.toSubmodule.quotientLmul mem_invtSubmodule (algebraMap B D ϖ))
      (a i₀ * (X - C (algebraMap B R ϖ))) l = 0
  /-- `⋀ ^ (n + 1)` of `a i₀ (ϖ)` is zero on the component of `ψ i₀`. -/
  exteriorPower_map_eq_zero : exteriorPower.map (n + 1)
    (aeval (N.toSubmodule.quotientLmul mem_invtSubmodule (algebraMap B D ϖ)) (a i₀) ∘ₗ
      (RingHom.actionEigenspace
        ((N.toSubmodule.quotientLmul mem_invtSubmodule : D →+* Module.End A _).comp
          ((algebraMap B D).comp (algebraMap W B)))
        ((algebraMap R A).comp (ψ i₀ : W →+* R))).subtype) = 0

end Definition

section Pushout

open Algebra.IsPushout (isBaseChange_includeRight)

variable {Z W B B' D R O : Type u} [CommRing Z] [CommRing W] [CommRing B] [CommRing B'] [CommRing R]
  [Ring D] [Algebra Z W] [Algebra Z R] [Algebra W B] [Algebra Z B] [IsScalarTower Z W B]
  [Algebra B B'] [Algebra B D] [Algebra Z D] [IsScalarTower Z B D]
  [Module.Finite B B'] [Module.Projective B B'] [CommRing O] [Algebra Z O] [Algebra R O]
  [Algebra B O] [IsScalarTower Z R O] [IsScalarTower Z B O] [Algebra.IsPushout Z R B O]
  {σ : B' →ₐ[B] B'} {π : B} {n : ℕ} {κ ι : Type*} [Fintype κ] [Finite ι]
  (h : CyclicAlgebraPresentation σ π n D) (b : κ → B') {Q : W[X]} (hB : IsAdjoinRoot B Q)
  [Algebra B R] {ψ : ι → W →ₐ[Z] R} {i₀ : ι} (a : ι → R[X])
  {A : Type u} [CommRing A] [Algebra R A] [Algebra Z A] [IsScalarTower Z R A] {r : ℕ}

/-- Let `O` be the pushout of `R` and `B = W[X] ⧸ (Q)` over `Z`, identified by `E` with the product
of the rings `R[X] ⧸ (ψ i Q)`, let `u` have the components `a i`, and let `v` have the component
`X - φ₀(ϖ)` at `i₀` and `1` elsewhere. For a stable submodule of `A ⊗[R] (O ⊗[B] D)`, the two
conditions on `u` and `v` in the definition of an Eisenstein point are equivalent to the Eisenstein
conditions of Rapoport and Zink on the corresponding submodule of `A ⊗[Z] D`. -/
theorem range_le_and_exteriorPower_map_eq_zero_iff_actionEigenspace
    (hψ : Function.Surjective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R))
      (AlgHom.pi ψ)))
    (E : O ≃ₐ[R] ∀ i, AdjoinRoot (Q.map (ψ i : W →+* R)))
    (halg : ∀ x, E (algebraMap B O x) = hB.toPiAdjoinRoot ψ x) {u v : O}
    (hu : ∀ i, E u i = AdjoinRoot.mk _ (a i))
    (hv₀ : E v i₀ = AdjoinRoot.mk _ (X - C (algebraMap B R hB.root))) (hv : ∀ i ≠ i₀, E v i = 1)
    {N : Submodule A (A ⊗[R] (O ⊗[B] D))} {N' : Submodule A (A ⊗[Z] D)}
    (hNN' : N.map ((isBaseChange_includeRight Z R B O D).cancelBaseChange A A).toLinearMap = N')
    (hN : ∀ x, N ∈ Module.End.invtSubmodule ((mulLeft R x).baseChange A))
    (hN' : ∀ x, N' ∈ Module.End.invtSubmodule ((mulLeft Z x).baseChange A)) (k : ℕ) :
    ((range ((Algebra.lsmul R R (O ⊗[B] D) (u * v)).baseChange A) ≤ N) ∧
      exteriorPower.map k (N.mapQ N
        ((Algebra.lsmul R R (O ⊗[B] D) u).baseChange A)
        ((Module.End.mem_invtSubmodule _).1
          (N.mem_invtSubmodule_baseChange_lsmul_iff u |>.2 (hN _)))) = 0) ↔
    (∀ i ≠ i₀, ∀ l ∈ RingHom.actionEigenspace ((N'.quotientLmul hN' : D →+* Module.End A _).comp
        ((algebraMap B D).comp (algebraMap W B))) ((algebraMap R A).comp (ψ i : W →+* R)),
      aeval (N'.quotientLmul hN' (algebraMap B D hB.root)) (a i) l = 0) ∧
    (∀ l ∈ RingHom.actionEigenspace ((N'.quotientLmul hN' : D →+* Module.End A _).comp
        ((algebraMap B D).comp (algebraMap W B))) ((algebraMap R A).comp (ψ i₀ : W →+* R)),
      aeval (N'.quotientLmul hN' (algebraMap B D hB.root))
        (a i₀ * (X - C (algebraMap B R hB.root))) l = 0) ∧
    exteriorPower.map k
      (aeval (N'.quotientLmul hN' (algebraMap B D hB.root)) (a i₀) ∘ₗ
        (RingHom.actionEigenspace ((N'.quotientLmul hN' : D →+* Module.End A _).comp
        ((algebraMap B D).comp (algebraMap W B)))
          ((algebraMap R A).comp (ψ i₀ : W →+* R))).subtype) = 0 := by
  classical
  -- the action of `O` on the quotient by `N'`
  let ρ : O →ₐ[R] Module.End A ((A ⊗[Z] D) ⧸ N') :=
    ((isBaseChange_includeRight Z R B O D).quotientLmul hNN' hN).comp
      (IsScalarTower.toAlgHom R O (O ⊗[B] D))
  have hρ₀ (y : O) : ρ y = (isBaseChange_includeRight Z R B O D).quotientLmul hNN' hN
      (algebraMap O (O ⊗[B] D) y) := by
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
  have hlsmul (y : O) :
      Algebra.lsmul R R (O ⊗[B] D) y = mulLeft R (algebraMap O (O ⊗[B] D) y) :=
    LinearMap.ext fun x ↦ Algebra.smul_def y x
  have hρ (x : B) : ρ (algebraMap B O x) = N'.quotientLmul hN' (algebraMap B D x) := by
    rw [← (isBaseChange_includeRight Z R B O D).quotientLmul_map hNN' hN hN']
    simp [ρ, ← IsScalarTower.algebraMap_apply]
  have hρ₁ (y : O) :
      range ((Algebra.lsmul R R (O ⊗[B] D) y).baseChange A) ≤ N ↔ ρ y = 0 := by
    rw [hlsmul, hρ₀, IsBaseChange.quotientLmul_eq_zero_iff]
  have hρ₂ (y : O) (hy : N ≤ N.comap ((Algebra.lsmul R R (O ⊗[B] D) y).baseChange A)) :
      exteriorPower.map k (N.mapQ N _ hy) = 0 ↔ exteriorPower.map k (ρ y) = 0 := by
    simp only [hlsmul]
    rw [← N.quotientLmul_apply hN, hρ₀, IsBaseChange.quotientLmul_apply, exteriorPower.map_conj,
      LinearEquiv.map_eq_zero_iff]
  let ρ' := ρ.comp E.symm.toAlgHom
  have hρ' (y : O) : ρ y = ρ' (E y) := by simp [ρ']
  have hW (w : W) : ((N'.quotientLmul hN' : D →+* Module.End A _).comp
      ((algebraMap B D).comp (algebraMap W B))) w = ρ' fun i ↦ algebraMap R _ (ψ i w) := by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, ← hρ, hρ', halg]
    congr 1
    ext i
    simp
  have hroot : ρ' (fun i ↦ .root _) =
      N'.quotientLmul hN' (algebraMap B D hB.root) := by
    rw [← hρ, hρ', halg]
    congr 1
    ext i
    simp
  -- the class of a polynomial `f` in the factor `i` is a component of `f` at the family of roots
  have hmk (f : R[X]) (i : ι) : AdjoinRoot.mk (Q.map (ψ i : W →+* R)) f =
      aeval (fun i ↦ AdjoinRoot.root (Q.map (ψ i : W →+* R))) f i := by
    rw [Polynomial.aeval_pi_apply₂, AdjoinRoot.aeval_eq]
  rw [← hroot, hρ₁, hρ₂, hρ', hρ', map_mul,
    ρ'.apply_mul_eq_zero_and_exteriorPower_map_eq_zero_iff_single _ hv]
  simp only [hu, hv₀, ← map_mul]
  simp only [hmk, ρ'.apply_single_eq_zero_iff_forall_mem_actionEigenspace hW hψ,
    ρ'.exteriorPower_map_apply_single_eq_zero_iff_actionEigenspace hW hψ,
    Polynomial.aeval_algHom_apply]

/-- **Comparison with the Eisenstein points.** Let `O` be the pushout of `R` and
`B = W[X] ⧸ (Q)` over `Z`, identified by `E` with the product of the rings `R[X] ⧸ (ψ i Q)`, and let
`(u, v)` be an Eisenstein pair in `O` with components `u i = a i`, `v i₀ = X - φ₀(ϖ)` and `v i = 1`
for `i ≠ i₀`. Then a submodule of `A ⊗[R] (O ⊗[B] D)` is an Eisenstein point if and only if the
corresponding submodule of `A ⊗[Z] D` is a point of the Rapoport–Zink moduli problem with the
determinant condition for the polynomial `TauCeti.AlgebraicGeometry.eisensteinDetPoly`. -/
theorem isEisensteinPoint_iff_isRapoportZinkDetPoint [Algebra O R]
    (hψ : Function.Surjective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R))
      (AlgHom.pi ψ)))
    (E : O ≃ₐ[R] ∀ i, AdjoinRoot (Q.map (ψ i : W →+* R)))
    (halg : ∀ x, E (algebraMap B O x) = hB.toPiAdjoinRoot ψ x) {u v : O}
    (hE : IsEisensteinPair R u v) (hu : ∀ i, E u i = AdjoinRoot.mk _ (a i))
    (hv₀ : E v i₀ = AdjoinRoot.mk _ (X - C (algebraMap B R hB.root))) (hv : ∀ i ≠ i₀, E v i = 1)
    (N : G(n + r, A ⊗[R] (O ⊗[B] D); A)) :
    IsEisensteinPoint hE (h.baseChange O) (fun k ↦ 1 ⊗ₜ b k) N ↔
      IsRapoportZinkDetPoint h b hB.root ψ i₀ a (eisensteinDetPoly hE (h.baseChange O)
        fun k ↦ 1 ⊗ₜ b k) ((isBaseChange_includeRight Z R B O D).grassmannianEquiv A N) := by
  set N' := (isBaseChange_includeRight Z R B O D).grassmannianEquiv A N
  have hNN' := ((isBaseChange_includeRight Z R B O D).toSubmodule_grassmannianEquiv N).symm
  have hstab := (isBaseChange_includeRight Z R B O D)
    |>.forall_map_cancelBaseChange_mem_invtSubmodule_iff N.toSubmodule
  rw [hNN'] at hstab
  have key hN hN' := range_le_and_exteriorPower_map_eq_zero_iff_actionEigenspace hB a hψ E halg
    hu hv₀ hv hNN' hN hN' (n + 1)
  have hdet hN hN' := (isBaseChange_includeRight Z R B O D).quotientDetPoly_grassmannianEquiv N
    (φ := fun k ↦ mulLeft Z (h.ι (b k))) (φ' := fun k ↦ mulLeft R (1 ⊗ₜ h.ι (b k)))
    (fun k ↦ by ext; simp) hN hN'
  constructor
  · intro H
    have hN' := hstab.2 H.mem_invtSubmodule
    obtain ⟨h₁, h₂, h₃⟩ :=
      (key H.mem_invtSubmodule hN').1 ⟨H.range_le, H.exteriorPower_map_eq_zero⟩
    refine ⟨hN', ?_, h₁, h₂, h₃⟩
    rw [hdet (fun _ ↦ H.mem_invtSubmodule _) (fun _ ↦ hN' _), ← H.quotientDetPoly_eq]
    simp
  · intro H
    have hN := hstab.1 H.mem_invtSubmodule
    obtain ⟨h₁, h₂⟩ := (key hN H.mem_invtSubmodule).2
      ⟨H.aeval_eq_zero, H.aeval_mul_eq_zero, H.exteriorPower_map_eq_zero⟩
    refine ⟨hN, ?_, h₁, h₂⟩
    rw [← H.quotientDetPoly_eq, hdet (fun _ ↦ hN _) (fun _ ↦ H.mem_invtSubmodule _)]
    simp

end Pushout

section Model

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {Z W B B' D R : Type u} [CommRing Z] [CommRing W] [CommRing B] [CommRing B'] [CommRing R]
  [Ring D] [Algebra Z W] [Algebra Z R] [Algebra W B] [Algebra Z B] [IsScalarTower Z W B]
  [Algebra B B'] [Algebra B D] [Algebra Z D] [IsScalarTower Z B D]
  [Module.Finite B B'] [Module.Projective B B'] [Algebra B R] [IsScalarTower Z B R]
  {σ : B' →ₐ[B] B'} {π : B} {n : ℕ} {κ ι : Type*} [Fintype κ] [Finite ι] [DecidableEq ι]
  (h : CyclicAlgebraPresentation σ π n D) (b : κ → B') {Q : W[X]} (hB : IsAdjoinRoot B Q)
  {ψ : ι → W →ₐ[Z] R}
  (hψ : Function.Bijective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R))
    (AlgHom.pi ψ)))
  {i₀ : ι} (hi₀ : ∀ w, algebraMap B R (algebraMap W B w) = ψ i₀ w)
  {a : ι → R[X]} (ha : ∀ i, (a i).Monic) (hdvd : ∀ i ≠ i₀, a i ∣ Q.map (ψ i : W →+* R))
  (hdvd₀ : a i₀ * (X - C (algebraMap B R hB.root)) ∣ Q.map (ψ i₀ : W →+* R))

-- The algebra structure of `R` over `B ⊗[Z] R` given by `x ⊗ r ↦ φ₀(x) r`. The priority is low
-- since the instance also applies to algebras over `B ⊗[Z] R` such as `(B ⊗[Z] R) ⊗[B] B'`.
attribute [local instance low] compositumTensorProductAlgebra
  isScalarTower_left_compositumTensorProductAlgebra
  isScalarTower_right_compositumTensorProductAlgebra

/-- The isomorphism of `B ⊗[Z] R` with the product of the rings `R[X] ⧸ (ψ i Q)`, for
`B = W[X] ⧸ (Q)` and maps `ψ i` which split `W` over `R`. -/
noncomputable def rapoportZinkSplitting :
    B ⊗[Z] R ≃ₐ[R] ∀ i, AdjoinRoot (Q.map (ψ i : W →+* R)) :=
  (Algebra.TensorProduct.commRight Z R B).symm.trans (hB.tensorAlgEquivPi hψ)

omit [Algebra B R] [IsScalarTower Z B R] [DecidableEq ι] in
/-- The isomorphism `TauCeti.AlgebraicGeometry.rapoportZinkSplitting` is
`x ⊗ r ↦ r • toPiAdjoinRoot ψ x`. -/
@[simp]
theorem rapoportZinkSplitting_tmul (x : B) (r : R) :
    rapoportZinkSplitting hB hψ (x ⊗ₜ r) = r • hB.toPiAdjoinRoot ψ x := by
  simp [rapoportZinkSplitting]

omit [Algebra B R] [IsScalarTower Z B R] [DecidableEq ι] in
/-- On `B` the isomorphism `TauCeti.AlgebraicGeometry.rapoportZinkSplitting` applies the maps `ψ i`
to the coefficients of polynomials. -/
theorem rapoportZinkSplitting_algebraMap (x : B) :
    rapoportZinkSplitting hB hψ (algebraMap B (B ⊗[Z] R) x) = hB.toPiAdjoinRoot ψ x := by
  simp [Algebra.TensorProduct.algebraMap_apply]

omit [DecidableEq ι] in
include hi₀ in
/-- Under `TauCeti.AlgebraicGeometry.rapoportZinkSplitting`, the structure map `B ⊗[Z] R → R` is the
evaluation of the component at `i₀` at the image `φ₀(ϖ)` of the root. -/
private theorem algebraMap_rapoportZink_eq_eval {y : B ⊗[Z] R} {f : R[X]}
    (hy : rapoportZinkSplitting hB hψ y i₀ = AdjoinRoot.mk _ f) :
    algebraMap (B ⊗[Z] R) R y = f.eval (algebraMap B R hB.root) := by
  have hmap (g : W[X]) : (g.map (ψ i₀ : W →+* R)).eval (algebraMap B R hB.root) =
      algebraMap B R (hB.map g) := by
    rw [Polynomial.eval_map, ← hB.aeval_root_eq_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext w
    simp [hi₀]
  let θ : AdjoinRoot (Q.map (ψ i₀ : W →+* R)) →+* R :=
    AdjoinRoot.lift (.id R) (algebraMap B R hB.root) <| by
      rw [Polynomial.eval₂_id, hmap, hB.map_self, map_zero]
  have hθ (g : R[X]) : θ (AdjoinRoot.mk _ g) = g.eval (algebraMap B R hB.root) := by
    simp [θ, AdjoinRoot.lift_mk, Polynomial.eval₂_id]
  rw [← hθ, ← hy]
  clear hy
  induction y with
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, map_add, hx, hy]
  | tmul x r =>
    obtain ⟨g, rfl⟩ := hB.map_surjective x
    have h : rapoportZinkSplitting hB hψ (hB.map g ⊗ₜ r) i₀ =
        AdjoinRoot.mk _ (C r * g.map (ψ i₀ : W →+* R)) := by
      simp [Algebra.smul_def]
    rw [h, hθ, Polynomial.eval_mul, Polynomial.eval_C, hmap,
      algebraMap_compositumTensorProductAlgebra_tmul, Algebra.algebraMap_self_apply, mul_comm]

omit [Module.Finite B B'] [Module.Projective B B'] [IsScalarTower Z B R] [DecidableEq ι] in
include hψ in
/-- **Base change of points.** If the maps `ψ i` split `W` over `R`, then the base change of a point
over `A` along a homomorphism `A → A'` is a point over `A'`. This holds for any polynomials `a i`
and `P` and any rank. -/
theorem IsRapoportZinkDetPoint.map {P : MvPolynomial κ R} {d : ℕ} {A A' : Type u} [CommRing A]
    [Algebra R A] [Algebra Z A] [IsScalarTower Z R A] [CommRing A'] [Algebra R A'] [Algebra Z A']
    [IsScalarTower Z R A'] {N : G(d, A ⊗[Z] D; A)}
    (hN : IsRapoportZinkDetPoint h b hB.root ψ i₀ a P N) (f : A →ₐ[R] A') :
    IsRapoportZinkDetPoint h b hB.root ψ i₀ a P
      (Module.Grassmannian.map (f.restrictScalars Z) N) := by
  classical
  let E := rapoportZinkSplitting hB hψ
  have hf := Algebra.IsPushout.isBaseChange_includeRight Z R B (B ⊗[Z] R) D
  -- the Eisenstein conditions in terms of the action of two elements of `B ⊗[Z] R`
  have key {C : Type u} [CommRing C] [Algebra R C] [Algebra Z C] [IsScalarTower Z R C]
      {N : Submodule C (C ⊗[R] ((B ⊗[Z] R) ⊗[B] D))} {N' : Submodule C (C ⊗[Z] D)} hNN' hN hN' :=
    range_le_and_exteriorPower_map_eq_zero_iff_actionEigenspace hB a hψ.surjective E
      (rapoportZinkSplitting_algebraMap hB hψ) (u := E.symm fun i ↦ AdjoinRoot.mk _ (a i))
      (v := E.symm (Pi.mulSingle i₀ (AdjoinRoot.mk _ (X - Polynomial.C (algebraMap B R hB.root)))))
      (i₀ := i₀) (by simp) (by simp) (fun i hi ↦ by simp [hi]) (A := C) (N := N) (N' := N')
      hNN' hN hN' (n + 1)
  obtain ⟨N, rfl⟩ := (hf.grassmannianEquiv A).surjective N
  have hstab := (hf.forall_map_cancelBaseChange_mem_invtSubmodule_iff N.toSubmodule).1
    (hf.toSubmodule_grassmannianEquiv N ▸ hN.mem_invtSubmodule)
  have hstab' (x : D) := mem_invtSubmodule_map (hN.mem_invtSubmodule x) (f.restrictScalars Z)
  obtain ⟨h₁, h₂⟩ := (key (hf.toSubmodule_grassmannianEquiv N).symm hstab hN.mem_invtSubmodule).2
    ⟨hN.aeval_eq_zero, hN.aeval_mul_eq_zero, hN.exteriorPower_map_eq_zero⟩
  obtain ⟨h₁', h₂', h₃'⟩ := (key (N := (Module.Grassmannian.map f N).toSubmodule)
    (by rw [← hf.toSubmodule_grassmannianEquiv, hf.grassmannianEquiv_map])
    (fun x ↦ mem_invtSubmodule_map (hstab x) f) hstab').1
      ⟨range_baseChange_le_map f _ h₁, exteriorPower_map_mapQ_map_eq_zero f
        ((Submodule.mem_invtSubmodule_baseChange_lsmul_iff _ _).2 (hstab _)) h₂⟩
  refine ⟨hstab', ?_, h₁', h₂', h₃'⟩
  rw [quotientDetPoly_map _ _ _ fun _ ↦ hN.mem_invtSubmodule _, hN.quotientDetPoly_eq,
    MvPolynomial.map_map, AlgHom.coe_restrictScalars, f.comp_algebraMap]

include hi₀ ha hdvd hdvd₀ in
/-- **The Eisenstein pair of a rank function.** Let the maps `ψ i` split `W` over `R`, let
`φ₀ : B → R` restrict to `ψ i₀` on `W`, and let the monic polynomials `a i` be such that `a i`
divides `ψ i (Q)` for `i ≠ i₀`, and `a i₀ * (X - φ₀(ϖ))` divides `ψ i₀ (Q)`. Under the isomorphism
of `B ⊗[Z] R` with the product of the rings `R[X] ⧸ (ψ i Q)`, the class of the family `a` and the
element with component `X - φ₀(ϖ)` at `i₀` and `1` elsewhere form an Eisenstein pair. -/
theorem isEisensteinPair_rapoportZink :
    IsEisensteinPair R ((rapoportZinkSplitting hB hψ).symm fun i ↦ AdjoinRoot.mk _ (a i))
      ((rapoportZinkSplitting hB hψ).symm
        (Pi.mulSingle i₀ (AdjoinRoot.mk _ (X - C (algebraMap B R hB.root))))) := by
  let E := rapoportZinkSplitting hB hψ
  let _ : Algebra (∀ i, AdjoinRoot (Q.map (ψ i : W →+* R))) R :=
    ((algebraMap (B ⊗[Z] R) R).comp (E.symm : _ →+* B ⊗[Z] R)).toAlgebra
  -- by definition of the algebra structure
  have hE (x) : algebraMap (B ⊗[Z] R) R (E.symm x) = algebraMap _ R x := rfl
  let q : ι → R[X] := Pi.mulSingle i₀ (X - C (algebraMap B R hB.root))
  have hq : (fun i ↦ AdjoinRoot.mk (Q.map (ψ i : W →+* R)) (q i)) =
      Pi.mulSingle i₀ (AdjoinRoot.mk _ (X - C (algebraMap B R hB.root))) := by
    ext i
    obtain rfl | hi := eq_or_ne i i₀ <;> simp [q, *]
  have hfac (i : ι) : q i * a i ∣ Q.map (ψ i : W →+* R) := by
    obtain rfl | hi := eq_or_ne i i₀
    · simpa [q, mul_comm] using hdvd₀
    · simpa [q, hi] using hdvd i hi
  choose c hc using hfac
  have := isEisensteinPair_adjoinRoot (i₀ := i₀) (x := algebraMap B R hB.root) hc (by simp [q])
    (fun i hi ↦ by simp [q, hi]) ha fun f ↦ ?_
  · rw [hq] at this
    exact this.of_algEquiv E.symm hE
  · rw [← hE]
    exact algebraMap_rapoportZink_eq_eval hB hψ hi₀ (by simp [E])

omit [Algebra Z D] [IsScalarTower Z B D] [Algebra B R] [IsScalarTower Z B R] [DecidableEq ι] in
include h ha in
/-- If `B'` has rank `n` over `B`, and the `a i` are monic divisors of `ψ i (Q)`, then the quotient
of `(B ⊗[Z] R) ⊗[B] D` by the class of the family `a` has rank `n ^ 2 * ∑ᶠ i, deg (a i)` over
`R`. -/
theorem rankAtStalk_rapoportZink_quotient_range_lsmul (hdvd' : ∀ i, a i ∣ Q.map (ψ i : W →+* R))
    (hn : ∀ q, Module.rankAtStalk (R := B) B' q = n) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (((B ⊗[Z] R) ⊗[B] D) ⧸ range (Algebra.lsmul R R
      ((B ⊗[Z] R) ⊗[B] D) ((rapoportZinkSplitting hB hψ).symm fun i ↦ AdjoinRoot.mk _ (a i)))) p =
        n ^ 2 * ∑ᶠ i, (a i).natDegree := by
  have : Nontrivial R := p.nontrivial
  have := h.moduleFinite
  have := h.moduleProjective
  have (i : ι) : Module.Finite R (AdjoinRoot (a i)) := (ha i).finite_adjoinRoot
  have (i : ι) : Module.Free R (AdjoinRoot (a i)) := (ha i).free_adjoinRoot
  -- the quotient of `B ⊗[Z] R` by the class of `a` is the product of the rings `R[X] ⧸ (a i)`
  let e : ((B ⊗[Z] R) ⧸ Ideal.span
      {(rapoportZinkSplitting hB hψ).symm fun i ↦ AdjoinRoot.mk _ (a i)}) ≃ₐ[R]
        ∀ i, AdjoinRoot (a i) :=
    (Ideal.quotientEquivAlg _ (Ideal.span {fun i ↦ AdjoinRoot.mk _ (a i)})
      (rapoportZinkSplitting hB hψ) (by simp [Ideal.map_span])).trans
        (AdjoinRoot.quotientSpanPiAlgEquiv R hdvd')
  have := Module.Finite.equiv e.symm.toLinearEquiv
  have := Module.Projective.of_equiv e.symm.toLinearEquiv
  have hD (q : PrimeSpectrum B) : Module.rankAtStalk (R := B) D q = n ^ 2 := by
    rw [Module.rankAtStalk_eq_of_equiv h.coord, Module.rankAtStalk_pi]
    simp [hn, finsum_eq_sum_of_fintype, sq]
  rw [TauCeti.Module.rankAtStalk_quotient_range_lsmul _ (n := n ^ 2) (fun q ↦ by
    rw [Module.rankAtStalk_baseChange, hD]), Module.rankAtStalk_eq_of_equiv e.toLinearEquiv,
    Module.rankAtStalk_pi]
  refine congrArg _ (finsum_congr fun i ↦ ?_)
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact (AdjoinRoot.isAdjoinRootMonic _ (ha i)).finrank

/-- The determinant polynomial in the variant of the Rapoport–Zink moduli problem which
`TauCeti.AlgebraicGeometry.eisensteinModel R h b` represents: the determinant polynomial over `R` of
the family `b` on the quotient of `(B ⊗[Z] R) ⊗[B] D` by the class of the family `a`, times the one
of `b` on `B'` with coefficients mapped to `R` by `φ₀`. A formula for it as a product over the
embeddings of the maximal unramified subring of `B'` is not proved here. -/
noncomputable def rapoportZinkDetPoly : MvPolynomial κ R :=
  eisensteinDetPoly (isEisensteinPair_rapoportZink hB hψ hi₀ ha hdvd hdvd₀)
    (h.baseChange (B ⊗[Z] R)) fun k ↦ 1 ⊗ₜ b k

omit [Algebra Z D] [IsScalarTower Z B D] in
/-- `TauCeti.AlgebraicGeometry.rapoportZinkDetPoly` is the determinant polynomial
`TauCeti.AlgebraicGeometry.eisensteinDetPoly` of the Eisenstein pair in `B ⊗[Z] R`. -/
theorem rapoportZinkDetPoly_def :
    rapoportZinkDetPoly h b hB hψ hi₀ ha hdvd hdvd₀ =
      eisensteinDetPoly (isEisensteinPair_rapoportZink hB hψ hi₀ ha hdvd hdvd₀)
        (h.baseChange (B ⊗[Z] R)) fun k ↦ 1 ⊗ₜ b k :=
  (rfl)

/-- The Eisenstein points of the pair in `B ⊗[Z] R` which the family `a` defines are the points of
the Rapoport–Zink moduli problem with the determinant condition for
`TauCeti.AlgebraicGeometry.rapoportZinkDetPoly`. -/
theorem isEisensteinPoint_rapoportZink_iff {r : ℕ} {A : Type u} [CommRing A] [Algebra R A]
    [Algebra Z A] [IsScalarTower Z R A] (N : G(n + r, A ⊗[R] ((B ⊗[Z] R) ⊗[B] D); A)) :
    IsEisensteinPoint (isEisensteinPair_rapoportZink hB hψ hi₀ ha hdvd hdvd₀)
        (h.baseChange (B ⊗[Z] R)) (fun k ↦ 1 ⊗ₜ b k) N ↔
      IsRapoportZinkDetPoint h b hB.root ψ i₀ a (rapoportZinkDetPoly h b hB hψ hi₀ ha hdvd hdvd₀)
        ((Algebra.IsPushout.isBaseChange_includeRight Z R B (B ⊗[Z] R) D).grassmannianEquiv
          A N) := by
  rw [rapoportZinkDetPoly_def]
  exact isEisensteinPoint_iff_isRapoportZinkDetPoint h b hB a hψ.surjective
    (rapoportZinkSplitting hB hψ) (rapoportZinkSplitting_algebraMap hB hψ) _ (by simp) (by simp)
    (fun i hi ↦ by simp [hi]) N

variable (hn : ∀ q, Module.rankAtStalk (R := B) B' q = n) (hb : Algebra.adjoin B (Set.range b) = ⊤)
  (hb₁ : 1 ∈ Submodule.span Z (Set.range fun k ↦ h.ι (b k)))

/-- The bijection `TauCeti.AlgebraicGeometry.eisensteinHomEquiv` for the Eisenstein pair in
`B ⊗[Z] R` which the family `a` defines: the points over `A` of the Eisenstein model of
`(B ⊗[Z] R) ⊗[B] D` are the Eisenstein points of this pair. -/
noncomputable def rapoportZinkEisensteinHomEquiv {A : Type u} [CommRing A] [Algebra R A] :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
        eisensteinModel R (h.baseChange (B ⊗[Z] R)) fun k ↦ 1 ⊗ₜ b k) ≃
      {N : G(n + n ^ 2 * ∑ᶠ i, (a i).natDegree, A ⊗[R] ((B ⊗[Z] R) ⊗[B] D); A) //
        IsEisensteinPoint (isEisensteinPair_rapoportZink hB hψ hi₀ ha hdvd hdvd₀)
          (h.baseChange (B ⊗[Z] R)) (fun k ↦ 1 ⊗ₜ b k) N} :=
  eisensteinHomEquiv (isEisensteinPair_rapoportZink hB hψ hi₀ ha hdvd hdvd₀)
    (h.baseChange (B ⊗[Z] R)) (fun k ↦ 1 ⊗ₜ b k)
    (rankAtStalk_rapoportZink_quotient_range_lsmul h hB hψ ha
      (fun i ↦ (eq_or_ne i i₀).elim (fun hi ↦ hi ▸ dvd_of_mul_right_dvd hdvd₀) (hdvd i)) hn)
    (Algebra.TensorProduct.adjoin_range_map_one_tmul_eq_top (f := AlgHom.id _ _)
      Function.surjective_id hb)
    (h.one_mem_span_range_baseChange_ι _ hb₁)

/-- `TauCeti.AlgebraicGeometry.rapoportZinkEisensteinHomEquiv` is the bijection
`TauCeti.AlgebraicGeometry.eisensteinHomEquiv` of the Eisenstein pair, for any proofs of the
hypotheses of the latter. -/
theorem rapoportZinkEisensteinHomEquiv_eq {A : Type u} [CommRing A] [Algebra R A]
    (hr : ∀ p, Module.rankAtStalk (R := R) (((B ⊗[Z] R) ⊗[B] D) ⧸ range (Algebra.lsmul R R
      ((B ⊗[Z] R) ⊗[B] D) ((rapoportZinkSplitting hB hψ).symm fun i ↦ AdjoinRoot.mk _ (a i)))) p =
        n ^ 2 * ∑ᶠ i, (a i).natDegree)
    (hb' : Algebra.adjoin (B ⊗[Z] R) (Set.range fun k ↦ (1 : B ⊗[Z] R) ⊗ₜ[B] b k) = ⊤)
    (hb₁' : 1 ∈ Submodule.span R
      (Set.range fun k ↦ (h.baseChange (B ⊗[Z] R)).ι (1 ⊗ₜ b k))) :
    rapoportZinkEisensteinHomEquiv (A := A) h b hB hψ hi₀ ha hdvd hdvd₀ hn hb hb₁ =
      eisensteinHomEquiv (isEisensteinPair_rapoportZink hB hψ hi₀ ha hdvd hdvd₀)
        (h.baseChange (B ⊗[Z] R)) (fun k ↦ 1 ⊗ₜ b k) hr hb' hb₁' :=
  (rfl)

/-- **The Rapoport–Zink moduli problem with a determinant condition is representable.** The points
over an `R`-algebra `A` of the base change along `φ₀ : B → R` of the Drinfeld local model of `D` are
the submodules of `A ⊗[Z] D` which satisfy the Eisenstein conditions of Rapoport and Zink and, in
place of their rank condition, the determinant condition for
`TauCeti.AlgebraicGeometry.rapoportZinkDetPoly`, which is imposed on the family `b` in `B'`. The
hypotheses are that the `ψ i` split `W` over `R` (`hψ`), that `φ₀` restricts to `ψ i₀` on `W`
(`hi₀`), that the `a i` are monic (`ha`) with the divisibilities `hdvd` and `hdvd₀` of
`TauCeti.AlgebraicGeometry.isEisensteinPair_rapoportZink`, that `B'` has rank `n` over `B` (`hn`),
that `b` generates `B'` as a `B`-algebra (`hb`), and that `1` is in the `Z`-span of the image of `b`
in `D` (`hb₁`). It is not proved here
that the determinant condition and the rank condition are equivalent. The bijection is natural in
`A` (`TauCeti.AlgebraicGeometry.rapoportZinkDetHomEquiv_apply_of_comp`). -/
noncomputable def rapoportZinkDetHomEquiv {A : Type u} [CommRing A] [Algebra R A] [Algebra Z A]
    [IsScalarTower Z R A] :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b) ≃
      {N : G(n + n ^ 2 * ∑ᶠ i, (a i).natDegree, A ⊗[Z] D; A) //
        IsRapoportZinkDetPoint h b hB.root ψ i₀ a
          (rapoportZinkDetPoly h b hB hψ hi₀ ha hdvd hdvd₀) N} :=
  (eisensteinModelBaseChangeIso h b (B ⊗[Z] R) R).symm.homToEquiv.trans <|
    (rapoportZinkEisensteinHomEquiv h b hB hψ hi₀ ha hdvd hdvd₀ hn hb hb₁).trans <|
    ((Algebra.IsPushout.isBaseChange_includeRight Z R B (B ⊗[Z] R) D).grassmannianEquiv
      A).subtypeEquiv <|
        isEisensteinPoint_rapoportZink_iff h b hB hψ hi₀ ha hdvd hdvd₀

/-- The submodule of `A ⊗[Z] D` of a morphism `g : Spec A → eisensteinModel R h b` is the image of
the Eisenstein point of `g` under `A ⊗[R] ((B ⊗[Z] R) ⊗[B] D) ≃ A ⊗[Z] D`. -/
theorem rapoportZinkDetHomEquiv_apply_val {A : Type u} [CommRing A] [Algebra R A] [Algebra Z A]
    [IsScalarTower Z R A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b) :
    (rapoportZinkDetHomEquiv h b hB hψ hi₀ ha hdvd hdvd₀ hn hb hb₁ g).val =
      (Algebra.IsPushout.isBaseChange_includeRight Z R B (B ⊗[Z] R) D).grassmannianEquiv A
        (rapoportZinkEisensteinHomEquiv h b hB hψ hi₀ ha hdvd hdvd₀ hn hb hb₁
          (g ≫ (eisensteinModelBaseChangeIso h b (B ⊗[Z] R) R).inv)).val :=
  (rfl)

/-- The bijection `TauCeti.AlgebraicGeometry.rapoportZinkDetHomEquiv` is natural in `A`. -/
theorem rapoportZinkDetHomEquiv_apply_of_comp {A A' : Type u} [CommRing A] [Algebra R A]
    [Algebra Z A] [IsScalarTower Z R A] [CommRing A'] [Algebra R A'] [Algebra Z A']
    [IsScalarTower Z R A'] (f : A →ₐ[R] A')
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A'))) ⟶ eisensteinModel R h b)
    (hg : Spec.map (CommRingCat.ofHom (f : A →+* A')) ≫ g.left = g'.left) :
    (rapoportZinkDetHomEquiv h b hB hψ hi₀ ha hdvd hdvd₀ hn hb hb₁ g').val =
      map (f.restrictScalars Z)
        (rapoportZinkDetHomEquiv h b hB hψ hi₀ ha hdvd hdvd₀ hn hb hb₁ g).val := by
  rw [rapoportZinkDetHomEquiv_apply_val, rapoportZinkDetHomEquiv_apply_val,
    ← IsBaseChange.grassmannianEquiv_map]
  congr 1
  rw [rapoportZinkEisensteinHomEquiv, rapoportZinkEisensteinHomEquiv]
  refine eisensteinHomEquiv_apply_of_comp _ _ _ _ _ _ f _ _ ?_
  rw [Over.comp_left, Over.comp_left, reassoc_of% hg]

end Model

end TauCeti.AlgebraicGeometry
